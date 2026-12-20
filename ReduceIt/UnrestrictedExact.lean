/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ReduceIt.TreewidthLune
import ReduceIt.UnrestrictedBounds

/-!
# Unrestricted Y-Δ / Δ-Y Exact Upper Bounds & Strict Treewidth-Preserving Edge Deletion

Standalone, zero-dependency Lean 4 (v4.23.0) formalization of:

1. **Strict Treewidth-Preserving Edge Deletion (`deg4_disjoint_edges_strict_tw_drop`)**:
   For every `k ≥ 3` and every finite simple graph `G` with `HasTreewidthLe G k` containing
   a degree-4 vertex `v` whose 4 distinct neighbors `{a, b, c, d}` contain two disjoint edges
   `ab` and `cd`:
   - Step 1: `G1 = deltaYGraph G v a b` satisfies `HasTreewidthLe G1 k`.
   - Step 2: `G2 = yDeltaGraph (swapNoneWith v G1) v c d` (a genuine degree-3 `Y-Δ` move at `v`)
     has exact adjacency `G.deleteEdge a b`, satisfies `HasTreewidthLe G2 k`, and has strictly
     fewer edges (`edgeCount G2 < edgeCount G`).

2. **Universal 2-Move Column-Peeling Upper Bound for `G_{3 × k}` (`grid3k_L_le`)**:
   `∀ k ≥ 3, CanReduceIn (grid3Graph k) (2 * k - 4)`.

3. **Universal 3-Move Rung-Peeling Upper Bound for `Prism_k` (`prism_L_le`)**:
   `∀ k ≥ 3, CanReduceIn (prismGraph k) (3 * k - 7)`.

4. **Base Case of 2-Terminal Equality (`tw2_edge_L2_zero`)**:
   Every finite graph `G` with `HasTreewidthLe G.toSimpleGraph 2` and `G.adj u v` admits a
   pure SP reduction sequence (0 `Y-Δ`/`Δ-Y` moves) leaving terminals `u, v` untouched and
   reducing `G` to `K₂` on `{u, v}`.
-/

set_option autoImplicit false

namespace ReduceIt.UnrestrictedExact

/-! ## Section 1: Strict Treewidth-Preserving Edge Deletion (`deg4_disjoint_edges_strict_tw_drop`) -/

section StrictTwDrop

open Classical
open TreewidthLune

/-- Delete the undirected edge `{a, b}` from a `SimpleGraph V`. -/
def deleteEdgeSimple {V : Type} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  adj x y := G.adj x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
  symm := by
    intro x y h
    refine ⟨G.symm h.1, fun h' => h.2 ?_⟩
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  loopless := fun h => G.loopless h.1

/-- Swap `none` and `some v` in `Option V`. -/
noncomputable def swapNoneFun {V : Type} (v : V) (o : Option V) : Option V :=
  match o with
  | none => some v
  | some x => if x = v then none else some x

private theorem swapNoneFun_invol {V : Type} (v : V) (o : Option V) :
    swapNoneFun v (swapNoneFun v o) = o := by
  cases o with
  | none => simp [swapNoneFun]
  | some x =>
      simp only [swapNoneFun]
      by_cases h : x = v
      · subst h; simp
      · simp [h]

/-- Relabel `G : SimpleGraph (Option V)` by swapping `none` with `some v`, so that
    vertex `some v` becomes `none` (ready for `yDeltaGraph`). -/
noncomputable def swapNoneWith {V : Type} (v : V) (G : SimpleGraph (Option V)) :
    SimpleGraph (Option V) where
  adj x y := G.adj (swapNoneFun v x) (swapNoneFun v y)
  symm h := G.symm h
  loopless h := G.loopless h

/-- `swapNoneWith v G` is isomorphic to `G`. -/
noncomputable def swapNoneWithIso {V : Type} (v : V) (G : SimpleGraph (Option V)) :
    TreewidthLune.GraphIso G (swapNoneWith v G) where
  toFun := swapNoneFun v
  invFun := swapNoneFun v
  left_inv := swapNoneFun_invol v
  right_inv := swapNoneFun_invol v
  map_adj x y := by
    simp only [swapNoneWith, swapNoneFun_invol]

/-- General (type-polymorphic) version of the strict treewidth-preserving 2-move edge deletion:
    1 `Δ-Y` on `(v, a, b)` followed by 1 `Y-Δ` at `v` (which now has degree 3 with neighbors `{w, c, d}`)
    produces `deleteEdgeSimple G a b` while keeping `HasTreewidthLe · k` at every step for all `k ≥ 3`. -/
theorem deg4_disjoint_edges_tw_drop_general {V : Type} (G : SimpleGraph V) {k : Nat}
    (hk : 3 ≤ k) (hG : HasTreewidthLe G k)
    (v a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hdeg4 : ∀ x : V, G.adj v x ↔ x = a ∨ x = b ∨ x = c ∨ x = d)
    (h_ab : G.adj a b) (h_cd : G.adj c d) :
    let G1 := deltaYGraph G v a b
    let G1' := swapNoneWith v G1
    let G2 := yDeltaGraph G1' v c d
    HasTreewidthLe G1 k ∧
    HasTreewidthLe G1' k ∧
    (∀ x : V, G1'.adj none (some x) ↔ x = v ∨ x = c ∨ x = d) ∧
    (∀ x y : V, G2.adj x y ↔ (deleteEdgeSimple G a b).adj x y) ∧
    HasTreewidthLe G2 k := by
  have hva : G.adj v a := (hdeg4 a).mpr (Or.inl rfl)
  have hvb : G.adj v b := (hdeg4 b).mpr (Or.inr (Or.inl rfl))
  have hvc : G.adj v c := (hdeg4 c).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hvd : G.adj v d := (hdeg4 d).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hne_va : v ≠ a := fun h => G.loopless (h ▸ hva)
  have hne_vb : v ≠ b := fun h => G.loopless (h ▸ hvb)
  have hne_vc : v ≠ c := fun h => G.loopless (h ▸ hvc)
  have hne_vd : v ≠ d := fun h => G.loopless (h ▸ hvd)
  have htri : G.IsTriangle v a b := ⟨hva, h_ab, G.symm hvb⟩
  -- Step 1: `G1 = deltaYGraph G v a b` has `tw ≤ k`
  have hG1 : HasTreewidthLe (deltaYGraph G v a b) k :=
    tw_le_of_deltaY hk hG htri
  have hG1' : HasTreewidthLe (swapNoneWith v (deltaYGraph G v a b)) k :=
    hasTreewidthLe_of_iso (swapNoneWithIso v (deltaYGraph G v a b)) hG1
  -- In `G1' = swapNoneWith v G1`, vertex `none` (which is `some v` in `G1`) has exact neighbors `{v, c, d}`
  have hnbr_v : ∀ x : V, (swapNoneWith v (deltaYGraph G v a b)).adj none (some x) ↔
      x = v ∨ x = c ∨ x = d := by
    intro x
    dsimp only [swapNoneWith, swapNoneFun]
    by_cases hxv : x = v
    · rw [hxv, if_pos rfl]
      dsimp only [deltaYGraph]
      exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    · rw [if_neg hxv]
      dsimp only [deltaYGraph]
      rw [hdeg4]
      constructor
      · rintro ⟨h1 | h2 | h3 | h4, hnot⟩
        · exact absurd (Or.inl ⟨rfl, h1⟩) hnot
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))))) hnot
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr h4)
      · rintro (h1 | h2 | h3)
        · exact absurd h1 hxv
        · subst h2
          refine ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => ?_⟩
          rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
          · exact hac h1.symm
          · exact hne_va h1
          · exact hne_va h1
          · exact hne_vb h1
          · exact hne_vc h1.symm
          · exact hbc h1.symm
        · subst h3
          refine ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => ?_⟩
          rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
          · exact had h1.symm
          · exact hne_va h1
          · exact hne_va h1
          · exact hne_vb h1
          · exact hne_vd h1.symm
          · exact hbd h1.symm
  -- Step 2: `G2 = yDeltaGraph G1' v c d` has the exact same adjacency as `deleteEdgeSimple G a b`
  have hadj_eq : ∀ x y : V,
      (yDeltaGraph (swapNoneWith v (deltaYGraph G v a b)) v c d).adj x y ↔
      (deleteEdgeSimple G a b).adj x y := by
    intro x y
    dsimp only [yDeltaGraph, deleteEdgeSimple, swapNoneWith, swapNoneFun]
    by_cases hxv : x = v
    · rw [hxv, if_pos rfl]
      by_cases hyv : y = v
      · rw [hyv, if_pos rfl]
        simp [deltaYGraph, G.loopless]
      · rw [if_neg hyv]
        dsimp only [deltaYGraph]
        rw [hdeg4]
        constructor
        · rintro ((h1 | h2 | h3) | ⟨hne, _, h1 | h2 | h3⟩)
          · exact absurd h1 hyv
          · exact ⟨Or.inl h2, fun h => by
              rcases h with ⟨h', _⟩ | ⟨h', _⟩
              · exact hne_va h'
              · exact hne_vb h'⟩
          · exact ⟨Or.inr (Or.inl h3), fun h => by
              rcases h with ⟨h', _⟩ | ⟨h', _⟩
              · exact hne_va h'
              · exact hne_vb h'⟩
          · exact absurd h1.symm hne
          · exact ⟨Or.inr (Or.inr (Or.inl h2)), fun h => by
              rcases h with ⟨h', _⟩ | ⟨h', _⟩
              · exact hne_va h'
              · exact hne_vb h'⟩
          · exact ⟨Or.inr (Or.inr (Or.inr h3)), fun h => by
              rcases h with ⟨h', _⟩ | ⟨h', _⟩
              · exact hne_va h'
              · exact hne_vb h'⟩
        · rintro ⟨h1 | h2 | h3 | h4, _⟩
          · exact Or.inl (Or.inr (Or.inl h1))
          · exact Or.inl (Or.inr (Or.inr h2))
          · exact Or.inr ⟨fun h => hne_vc (h.trans h3), Or.inl rfl, Or.inr (Or.inl h3)⟩
          · exact Or.inr ⟨fun h => hne_vd (h.trans h4), Or.inl rfl, Or.inr (Or.inr h4)⟩
    · rw [if_neg hxv]
      by_cases hyv : y = v
      · rw [hyv, if_pos rfl]
        dsimp only [deltaYGraph]
        constructor
        · rintro ((h1 | h2 | h3) | ⟨hne, h1 | h2 | h3, _⟩)
          · exact absurd h1 hxv
          · rw [h2]; exact ⟨G.symm hva, fun h => by
              rcases h with ⟨_, h'⟩ | ⟨_, h'⟩
              · exact hne_vb h'
              · exact hne_va h'⟩
          · rw [h3]; exact ⟨G.symm hvb, fun h => by
              rcases h with ⟨_, h'⟩ | ⟨_, h'⟩
              · exact hne_vb h'
              · exact hne_va h'⟩
          · exact absurd h1 hne
          · rw [h2]; exact ⟨G.symm hvc, fun h => by
              rcases h with ⟨_, h'⟩ | ⟨_, h'⟩
              · exact hne_vb h'
              · exact hne_va h'⟩
          · rw [h3]; exact ⟨G.symm hvd, fun h => by
              rcases h with ⟨_, h'⟩ | ⟨_, h'⟩
              · exact hne_vb h'
              · exact hne_va h'⟩
        · rintro ⟨hxy, _⟩
          have hyx : x = a ∨ x = b ∨ x = c ∨ x = d := (hdeg4 x).mp (G.symm hxy)
          rcases hyx with h1 | h2 | h3 | h4
          · exact Or.inl (Or.inr (Or.inl h1))
          · exact Or.inl (Or.inr (Or.inr h2))
          · exact Or.inr ⟨fun h => hne_vc (h.symm.trans h3), Or.inr (Or.inl h3), Or.inl rfl⟩
          · exact Or.inr ⟨fun h => hne_vd (h.symm.trans h4), Or.inr (Or.inr h4), Or.inl rfl⟩
      · rw [if_neg hyv]
        dsimp only [deltaYGraph]
        constructor
        · rintro (⟨hxy, hnot⟩ | ⟨hne, hx, hy⟩)
          · refine ⟨hxy, fun hab_eq => hnot ?_⟩
            rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · rcases hx with h1 | h2 | h3
            · exact absurd h1 hxv
            · rw [h2]
              rcases hy with hy1 | hy2 | hy3
              · exact absurd hy1 hyv
              · exact absurd (h2.trans hy2.symm) hne
              · rw [hy3]
                refine ⟨h_cd, fun hab_eq => ?_⟩
                rcases hab_eq with ⟨h', _⟩ | ⟨h', _⟩
                · exact hac h'.symm
                · exact hbc h'.symm
            · rw [h3]
              rcases hy with hy1 | hy2 | hy3
              · exact absurd hy1 hyv
              · rw [hy2]
                refine ⟨G.symm h_cd, fun hab_eq => ?_⟩
                rcases hab_eq with ⟨h', _⟩ | ⟨h', _⟩
                · exact had h'.symm
                · exact hbd h'.symm
              · exact absurd (h3.trans hy3.symm) hne
        · rintro ⟨hxy, hnot_ab⟩
          refine Or.inl ⟨hxy, fun htri_edge => ?_⟩
          rcases htri_edge with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hxv h1
          · exact hyv h2
          · exact hnot_ab (Or.inl ⟨h1, h2⟩)
          · exact hnot_ab (Or.inr ⟨h1, h2⟩)
          · exact hyv h2
          · exact hxv h1
  have hsub : (yDeltaGraph (swapNoneWith v (deltaYGraph G v a b)) v c d).IsSubgraph G :=
    fun x y hxy => ((hadj_eq x y).mp hxy).1
  have hG2 : HasTreewidthLe (yDeltaGraph (swapNoneWith v (deltaYGraph G v a b)) v c d) k :=
    hasTreewidthLe_of_subgraph hsub hG
  exact ⟨hG1, hG1', hnbr_v, hadj_eq, hG2⟩

/-- Number of undirected edges in a finite simple graph on `Fin n` (counting pairs `i < j`). -/
noncomputable def edgeCount {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  ((List.finRange n).map fun i =>
    ((List.finRange n).map fun j =>
      if i.val < j.val ∧ G.adj i j then 1 else 0).sum).sum

private theorem sum_map_le_of_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := h a (List.Mem.head _)
      have h2 := ih (fun x hx => h x (List.Mem.tail _ hx))
      omega

private theorem sum_map_lt_of_le_exists_lt {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x) (hlt : ∃ x ∈ l, f x < g x) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil =>
      rcases hlt with ⟨_, hm, _⟩
      cases hm
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases hlt with ⟨x, hx, hxlt⟩
      cases hx with
      | head =>
          have hrest := sum_map_le_of_le t f g (fun y hy => hle y (List.Mem.tail _ hy))
          omega
      | tail _ hmem =>
          have h1 := hle a (List.Mem.head _)
          have h2 := ih (fun y hy => hle y (List.Mem.tail _ hy)) ⟨x, hmem, hxlt⟩
          omega

private theorem mem_finRange' {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have hlen : (List.finRange n).length = n := List.length_finRange
  have hget : (List.finRange n)[i.val]'(by omega) = i := by
    simp [List.getElem_finRange]
  rw [← hget]
  exact List.getElem_mem (by omega)

private theorem edgeCount_lt_of_strict_subgraph {n : Nat} {G₁ G₂ : SimpleGraph (Fin n)}
    (hsub : G₁.IsSubgraph G₂) {u v : Fin n} (h2 : G₂.adj u v) (h1 : ¬ G₁.adj u v) :
    edgeCount G₁ < edgeCount G₂ := by
  have hne : u ≠ v := fun h => G₂.loopless (h ▸ h2)
  have hord : (u.val < v.val ∧ G₂.adj u v ∧ ¬ G₁.adj u v) ∨
              (v.val < u.val ∧ G₂.adj v u ∧ ¬ G₁.adj v u) := by
    by_cases hlt : u.val < v.val
    · exact Or.inl ⟨hlt, h2, h1⟩
    · have hgt : v.val < u.val := by
        have : u.val ≠ v.val := fun heq => hne (Fin.ext heq)
        omega
      exact Or.inr ⟨hgt, G₂.symm h2, fun h => h1 (G₁.symm h)⟩
  rcases hord with ⟨hlt, hadj2, hnot1⟩ | ⟨hlt, hadj2, hnot1⟩
  · unfold edgeCount
    apply sum_map_lt_of_le_exists_lt
    · intro i _
      apply sum_map_le_of_le
      intro j _
      split
      · rename_i hc
        have hc2 : i.val < j.val ∧ G₂.adj i j := ⟨hc.1, hsub i j hc.2⟩
        simp [hc2]
      · omega
    · refine ⟨u, mem_finRange' u, ?_⟩
      apply sum_map_lt_of_le_exists_lt
      · intro j _
        split
        · rename_i hc
          have hc2 : u.val < j.val ∧ G₂.adj u j := ⟨hc.1, hsub u j hc.2⟩
          simp [hc2]
        · omega
      · refine ⟨v, mem_finRange' v, ?_⟩
        simp [hlt, hadj2, hnot1]
  · unfold edgeCount
    apply sum_map_lt_of_le_exists_lt
    · intro i _
      apply sum_map_le_of_le
      intro j _
      split
      · rename_i hc
        have hc2 : i.val < j.val ∧ G₂.adj i j := ⟨hc.1, hsub i j hc.2⟩
        simp [hc2]
      · omega
    · refine ⟨v, mem_finRange' v, ?_⟩
      apply sum_map_lt_of_le_exists_lt
      · intro j _
        split
        · rename_i hc
          have hc2 : v.val < j.val ∧ G₂.adj v j := ⟨hc.1, hsub v j hc.2⟩
          simp [hc2]
        · omega
      · refine ⟨u, mem_finRange' u, ?_⟩
        simp [hlt, hadj2, hnot1]

/-- **Theorem 1 (`deg4_disjoint_edges_strict_tw_drop`)**:
    For ALL `k ≥ 3` and ALL finite simple graphs `G` on `Fin n` with `HasTreewidthLe G k`:
    if `v` has degree 4 with distinct neighbors `a, b, c, d` such that `G.adj a b` and `G.adj c d`,
    then 1 `Δ-Y` move on `(v, a, b)` followed by 1 `Y-Δ` move at `v` (which has exact degree 3
    with neighbors `{w, c, d}` in `G1`) yields a graph `G2` that:
    1. preserves `HasTreewidthLe · k` at BOTH intermediate `G1` and final `G2`,
    2. has the exact adjacency of `deleteEdgeSimple G a b`, and
    3. has strictly fewer edges: `edgeCount G2 < edgeCount G`. -/
theorem deg4_disjoint_edges_strict_tw_drop {n k : Nat} (G : SimpleGraph (Fin n))
    (hk : 3 ≤ k) (hG : HasTreewidthLe G k)
    (v a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hdeg4 : ∀ x : Fin n, G.adj v x ↔ x = a ∨ x = b ∨ x = c ∨ x = d)
    (h_ab : G.adj a b) (h_cd : G.adj c d) :
    let G1 := deltaYGraph G v a b
    let G1' := swapNoneWith v G1
    let G2 := yDeltaGraph G1' v c d
    HasTreewidthLe G1 k ∧
    HasTreewidthLe G2 k ∧
    (∀ x : Fin n, G1'.adj none (some x) ↔ x = v ∨ x = c ∨ x = d) ∧
    (∀ x y : Fin n, G2.adj x y ↔ (deleteEdgeSimple G a b).adj x y) ∧
    edgeCount G2 < edgeCount G := by
  have hgen := deg4_disjoint_edges_tw_drop_general G hk hG v a b c d
    hab hac had hbc hbd hcd hdeg4 h_ab h_cd
  rcases hgen with ⟨hG1, _, hnbr, hadj, hG2⟩
  refine ⟨hG1, hG2, hnbr, hadj, ?_⟩
  apply edgeCount_lt_of_strict_subgraph (fun x y hxy => ((hadj x y).mp hxy).1) h_ab
  intro h2ab
  exact ((hadj a b).mp h2ab).2 (Or.inl ⟨rfl, rfl⟩)

end StrictTwDrop

/-! ## Section 2: Universal 2-Move Column-Peeling Upper Bound for `G_{3 × k}` (`grid3k_L_le`) -/

section Grid3kUpper

open ReduceIt.OptimalYDelta

local macro "split_omega" : tactic =>
  `(tactic| (
    try simp only [true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, ↓reduceIte]
    repeat (first
      | omega
      | (split <;> (try simp only [true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, ↓reduceIte]) <;> try omega))))

private theorem pairwise_range_lt (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hb
    omega

/-- Edge predicate for the `3 × k` grid `G_{3 × k}` in column-major numbering:
    column `j` (`0 ≤ j < k`) has vertices `3*j` (top), `3*j+1` (mid), `3*j+2` (bot). -/
def grid3Edge (k x y : Nat) : Bool :=
  (x < 3 * k && y < 3 * k) &&
  ((x + 3 == y) || (y + 3 == x) ||
   (x + 1 == y && x % 3 != 2) || (y + 1 == x && y % 3 != 2))

private theorem grid3Edge_iff {k x y : Nat} :
    grid3Edge k x y = true ↔
      (x < 3 * k ∧ y < 3 * k) ∧
      (x + 3 = y ∨ y + 3 = x ∨ (x + 1 = y ∧ x % 3 ≠ 2) ∨ (y + 1 = x ∧ y % 3 ≠ 2)) := by
  unfold grid3Edge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
  constructor <;> intro h <;> omega

private theorem grid3Edge_symm (k x y : Nat) : grid3Edge k x y = grid3Edge k y x := by
  have hiff : grid3Edge k x y = true ↔ grid3Edge k y x = true := by
    rw [grid3Edge_iff, grid3Edge_iff]; constructor <;> intro h <;> omega
  cases h1 : grid3Edge k x y <;> cases h2 : grid3Edge k y x
  · rfl
  · exact absurd (hiff.mpr h2) (by simp [h1])
  · exact absurd (hiff.mp h1) (by simp [h2])
  · rfl

/-- The `3 × k` grid multigraph `G_{3 × k}` on vertices `0, 1, ..., 3*k - 1`. -/
def grid3Graph (k : Nat) : Multigraph where
  verts := List.range (3 * k)
  sorted := pairwise_range_lt (3 * k)
  mult x y := if grid3Edge k x y then 1 else 0
  symm x y := by rw [grid3Edge_symm]
  supported x y hpos := by
    have he : grid3Edge k x y = true := by
      cases h : grid3Edge k x y
      · simp [h] at hpos
      · rfl
    rw [grid3Edge_iff] at he
    simp only [List.mem_range]; omega

private theorem grid3Graph_mult_one {k x y : Nat} :
    (grid3Graph k).mult x y = 1 ↔ grid3Edge k x y = true := by
  simp only [grid3Graph]; cases grid3Edge k x y <;> simp

private theorem grid3Graph_mult_zero {k x y : Nat} :
    (grid3Graph k).mult x y = 0 ↔ grid3Edge k x y = false := by
  simp only [grid3Graph]; cases grid3Edge k x y <;> simp

/-- Capped `3 × m` grid (`m ≥ 1`): `grid3Graph m` on `0 .. 3*m - 1` plus apex vertex `3*m`
    adjacent to the rightmost column `{3*m - 3, 3*m - 2, 3*m - 1}`. -/
def grid3CapEdge (m x y : Nat) : Bool :=
  grid3Edge m x y ||
  (1 ≤ m &&
   ((x == 3 * m && 3 * m - 3 ≤ y && y < 3 * m) ||
    (y == 3 * m && 3 * m - 3 ≤ x && x < 3 * m)))

private theorem grid3CapEdge_iff {m x y : Nat} :
    grid3CapEdge m x y = true ↔
      grid3Edge m x y = true ∨
      (1 ≤ m ∧ ((x = 3 * m ∧ 3 * m - 3 ≤ y ∧ y < 3 * m) ∨
                (y = 3 * m ∧ 3 * m - 3 ≤ x ∧ x < 3 * m))) := by
  unfold grid3CapEdge
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨hm, ⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hm, Or.inl ⟨rfl, h1, h2⟩⟩
    · exact Or.inr ⟨hm, Or.inr ⟨rfl, h1, h2⟩⟩
  · rintro (h | ⟨hm, ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hm, Or.inl ⟨⟨rfl, h1⟩, h2⟩⟩
    · exact Or.inr ⟨hm, Or.inr ⟨⟨rfl, h1⟩, h2⟩⟩

private theorem grid3CapEdge_symm (m x y : Nat) : grid3CapEdge m x y = grid3CapEdge m y x := by
  have hiff : grid3CapEdge m x y = true ↔ grid3CapEdge m y x = true := by
    rw [grid3CapEdge_iff, grid3CapEdge_iff, grid3Edge_symm m x y]
    constructor <;> rintro (h | ⟨hm, h1 | h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hm, Or.inr h1⟩
    · exact Or.inr ⟨hm, Or.inl h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨hm, Or.inr h1⟩
    · exact Or.inr ⟨hm, Or.inl h2⟩
  cases h1 : grid3CapEdge m x y <;> cases h2 : grid3CapEdge m y x
  · rfl
  · exact absurd (hiff.mpr h2) (by simp [h1])
  · exact absurd (hiff.mp h1) (by simp [h2])
  · rfl

/-- The capped `3 × m` grid multigraph (`m ≥ 1`) on `0 .. 3*m`. -/
def grid3Cap (m : Nat) : Multigraph where
  verts := List.range (3 * m + 1)
  sorted := pairwise_range_lt (3 * m + 1)
  mult x y := if grid3CapEdge m x y then 1 else 0
  symm x y := by rw [grid3CapEdge_symm]
  supported x y hpos := by
    have he : grid3CapEdge m x y = true := by
      cases h : grid3CapEdge m x y
      · simp [h] at hpos
      · rfl
    rw [grid3CapEdge_iff] at he
    simp only [List.mem_range]
    rcases he with h | ⟨_, ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩⟩
    · rw [grid3Edge_iff] at h; omega
    · omega
    · omega

private theorem grid3Cap_mult_one {m x y : Nat} :
    (grid3Cap m).mult x y = 1 ↔ grid3CapEdge m x y = true := by
  simp only [grid3Cap]; cases grid3CapEdge m x y <;> simp

private theorem grid3Cap_mult_zero {m x y : Nat} :
    (grid3Cap m).mult x y = 0 ↔ grid3CapEdge m x y = false := by
  simp only [grid3Cap]; cases grid3CapEdge m x y <;> simp

/-- Base case `m = 1`: `grid3Cap 1` (`K₄ - e` on `{0, 1, 2, 3}`) reduces in 0 Y-Δ/Δ-Y moves. -/
private theorem grid3Cap_one_reduce : CanReduceIn (grid3Cap 1) 0 := by
  let G0 := grid3Cap 1
  have hs0 : G0.IsSeries 0 1 3 := by
    refine ⟨by simp [G0, grid3Cap], by omega, by omega, by omega, by decide, by decide, ?_⟩
    intro z hz1 hz3
    by_cases hlt : z < 4
    · have : z = 0 ∨ z = 2 := by omega
      rcases this with rfl | rfl <;> decide
    · exact G0.mult_eq_zero_of_not_mem_right (by simp [G0, grid3Cap]; omega)
  let G1 := G0.applySeries 0 1 3 hs0
  have hp1 : 2 ≤ G1.mult 1 3 := by
    simp only [G1, G0, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
      Multigraph.deleteEdge, grid3Cap]
    decide
  let G2 := G1.deleteEdge 1 3
  have hs2 : G2.IsSeries 2 1 3 := by
    refine ⟨by simp [G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
                Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap, mem_eraseSorted],
            by omega, by omega, by omega,
            by simp only [G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
                Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap]; decide,
            by simp only [G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
                Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap]; decide, ?_⟩
    intro z hz1 hz3
    by_cases hlt : z < 4
    · have : z = 0 ∨ z = 2 := by omega
      rcases this with rfl | rfl <;>
        (simp only [G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
          Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap]; decide)
    · exact G2.mult_eq_zero_of_not_mem_right
        (by simp [G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
          Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap, mem_eraseSorted]; omega)
  let G3 := G2.applySeries 2 1 3 hs2
  have hp3 : 2 ≤ G3.mult 1 3 := by
    simp only [G3, G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
      Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap]
    decide
  let G4 := G3.deleteEdge 1 3
  have hl4 : G4.IsLeaf 1 3 := by
    refine ⟨by simp [G4, G3, G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
                Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap, mem_eraseSorted],
            by omega,
            by simp only [G4, G3, G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
                Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap]; decide, ?_⟩
    intro z hz3
    by_cases hlt : z < 4
    · have : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      rcases this with rfl | rfl | rfl <;>
        (simp only [G4, G3, G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
          Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap]; decide)
    · exact G4.mult_eq_zero_of_not_mem_right
        (by simp [G4, G3, G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
          Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap, mem_eraseSorted]; omega)
  let G5 := G4.applyLeafDel 1 3 hl4
  have h5_zero : G5.numEdges = 0 := by
    rw [Multigraph.numEdges_eq_zero_iff]
    intro p q
    by_cases hp : p ∈ G5.verts
    · by_cases hq : q ∈ G5.verts
      · have hp3 : p = 3 := by
          simp only [G5, G4, G3, G2, G1, G0, Multigraph.applyLeafDel, Multigraph.applySeries,
            Multigraph.addEdge, Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap,
            mem_eraseSorted, List.mem_range] at hp; omega
        have hq3 : q = 3 := by
          simp only [G5, G4, G3, G2, G1, G0, Multigraph.applyLeafDel, Multigraph.applySeries,
            Multigraph.addEdge, Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap,
            mem_eraseSorted, List.mem_range] at hq; omega
        subst hp3; subst hq3
        simp only [G5, G4, G3, G2, G1, G0, Multigraph.applyLeafDel, Multigraph.applySeries,
          Multigraph.addEdge, Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Cap]
        decide
      · exact G5.mult_eq_zero_of_not_mem_right hq
    · exact G5.mult_eq_zero_of_not_mem_left hp
  exact .sp (.series G0 0 1 3 hs0)
    (.sp (.parallelMerge G1 1 3 (by omega) hp1)
      (.sp (.series G2 2 1 3 hs2)
        (.sp (.parallelMerge G3 1 3 (by omega) hp3)
          (.sp (.leafDel G4 1 3 hl4) (.done h5_zero)))))

/-- Two SP series moves turn `grid3Graph (m + 1)` into a graph isomorphic to `grid3Cap m` (`m ≥ 1`). -/
private theorem grid3Graph_to_grid3Cap {m c : Nat} (hm : 1 ≤ m)
    (h : CanReduceIn (grid3Cap m) c) : CanReduceIn (grid3Graph (m + 1)) c := by
  let G0 := grid3Graph (m + 1)
  have hs0 : G0.IsSeries (3 * m) (3 * m - 3) (3 * m + 1) := by
    refine ⟨by simp [G0, grid3Graph], by omega, by omega, by omega,
      by rw [grid3Graph_mult_one, grid3Edge_iff]; omega,
      by rw [grid3Graph_mult_one, grid3Edge_iff]; omega, ?_⟩
    intro z hz1 hz2
    rw [grid3Graph_mult_zero]
    cases he : grid3Edge (m + 1) (3 * m) z
    · rfl
    · rw [grid3Edge_iff] at he; omega
  let G1 := G0.applySeries (3 * m) (3 * m - 3) (3 * m + 1) hs0
  have hs1 : G1.IsSeries (3 * m + 2) (3 * m - 1) (3 * m + 1) := by
    refine ⟨by simp [G1, G0, Multigraph.applySeries, Multigraph.addEdge,
                Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Graph, mem_eraseSorted]; omega,
            by omega, by omega, by omega, ?_, ?_, ?_⟩
    · have hbase : G0.mult (3 * m + 2) (3 * m - 1) = 1 := by
        rw [grid3Graph_mult_one, grid3Edge_iff]; omega
      simp only [G1, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [hbase]; split_omega
    · have hbase : G0.mult (3 * m + 2) (3 * m + 1) = 1 := by
        rw [grid3Graph_mult_one, grid3Edge_iff]; omega
      simp only [G1, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [hbase]; split_omega
    · intro z hz1 hz2
      have hbase : G0.mult (3 * m + 2) z = 0 := by
        rw [grid3Graph_mult_zero]
        cases he : grid3Edge (m + 1) (3 * m + 2) z
        · rfl
        · rw [grid3Edge_iff] at he; omega
      simp only [G1, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [hbase]; split_omega
  let G2 := G1.applySeries (3 * m + 2) (3 * m - 1) (3 * m + 1) hs1
  -- Isomorphism `grid3Cap m ≅ G2`: maps `3*m ↦ 3*m + 1` and identity on `0 .. 3*m - 1`
  let f : Nat → Nat := fun x => if x = 3 * m then 3 * m + 1 else x
  let g : Nat → Nat := fun y => if y = 3 * m + 1 then 3 * m else y
  have hiso : GraphIso (grid3Cap m) G2 := {
    toFun := f
    invFun := g
    left_inv := fun x hx => by
      simp only [grid3Cap, List.mem_range] at hx
      simp only [f, g]
      by_cases h1 : x = 3 * m
      · simp [h1]
      · have h2 : x ≠ 3 * m + 1 := by omega
        simp [h1, h2]
    right_inv := fun y hy => by
      simp only [G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
        Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Graph, mem_eraseSorted,
        List.mem_range] at hy
      simp only [f, g]
      by_cases h1 : y = 3 * m + 1
      · simp [h1]
      · have h2 : y ≠ 3 * m := by omega
        simp [h1, h2]
    map_mem := fun x hx => by
      simp only [grid3Cap, List.mem_range] at hx
      simp only [G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
        Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Graph, mem_eraseSorted,
        List.mem_range, f]
      split <;> omega
    inv_mem := fun y hy => by
      simp only [G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
        Multigraph.deleteIsoVertex, Multigraph.deleteEdge, grid3Graph, mem_eraseSorted,
        List.mem_range] at hy
      simp only [grid3Cap, List.mem_range, g]
      split <;> omega
    map_mult := fun x hx y hy => by
      simp only [grid3Cap, List.mem_range] at hx hy
      simp only [G2, G1, G0, Multigraph.applySeries, Multigraph.addEdge,
        Multigraph.deleteIsoVertex, Multigraph.deleteEdge, f]
      by_cases hxm : x = 3 * m <;> by_cases hym : y = 3 * m
      · subst hxm; subst hym
        have h0 : (grid3Graph (m + 1)).mult (3 * m + 1) (3 * m + 1) = 0 := by
          rw [grid3Graph_mult_zero]; cases he : grid3Edge (m + 1) (3 * m + 1) (3 * m + 1)
          · rfl
          · rw [grid3Edge_iff] at he; omega
        have hc : (grid3Cap m).mult (3 * m) (3 * m) = 0 := by
          rw [grid3Cap_mult_zero]; cases he : grid3CapEdge m (3 * m) (3 * m)
          · rfl
          · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
            · rw [grid3Edge_iff] at h1; omega
            · omega
        simp [h0, hc]; omega
      · subst hxm
        simp only [↓reduceIte, hym]
        have hbase : (grid3Graph (m + 1)).mult (3 * m + 1) y = if y = 3 * m - 2 then 1 else 0 := by
          by_cases hy2 : y = 3 * m - 2
          · subst hy2; simp only [↓reduceIte]; rw [grid3Graph_mult_one, grid3Edge_iff]; omega
          · simp only [hy2, ↓reduceIte]; rw [grid3Graph_mult_zero]
            cases he : grid3Edge (m + 1) (3 * m + 1) y
            · rfl
            · rw [grid3Edge_iff] at he; omega
        have hcap : (grid3Cap m).mult (3 * m) y = if 3 * m - 3 ≤ y ∧ y < 3 * m then 1 else 0 := by
          by_cases hyr : 3 * m - 3 ≤ y ∧ y < 3 * m
          · rw [if_pos hyr, grid3Cap_mult_one, grid3CapEdge_iff]; right; omega
          · rw [if_neg hyr, grid3Cap_mult_zero]
            cases he : grid3CapEdge m (3 * m) y
            · rfl
            · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
              · rw [grid3Edge_iff] at h1; omega
              · omega
        rw [hbase, hcap]
        split_omega
      · subst hym
        simp only [↓reduceIte, hxm]
        have hbase : (grid3Graph (m + 1)).mult x (3 * m + 1) = if x = 3 * m - 2 then 1 else 0 := by
          by_cases hx2 : x = 3 * m - 2
          · subst hx2; rw [if_pos rfl, grid3Graph_mult_one, grid3Edge_iff]; omega
          · rw [if_neg hx2, grid3Graph_mult_zero]
            cases he : grid3Edge (m + 1) x (3 * m + 1)
            · rfl
            · rw [grid3Edge_iff] at he; omega
        have hcap : (grid3Cap m).mult x (3 * m) = if 3 * m - 3 ≤ x ∧ x < 3 * m then 1 else 0 := by
          by_cases hxr : 3 * m - 3 ≤ x ∧ x < 3 * m
          · rw [if_pos hxr, grid3Cap_mult_one, grid3CapEdge_iff]; right; omega
          · rw [if_neg hxr, grid3Cap_mult_zero]
            cases he : grid3CapEdge m x (3 * m)
            · rfl
            · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
              · rw [grid3Edge_iff] at h1; omega
              · omega
        rw [hbase, hcap]
        have hx1 : x ≠ 3 * m + 1 := by omega
        have hx2 : x ≠ 3 * m + 2 := by omega
        simp only [hx1, hx2, false_and, or_false, false_or, ↓reduceIte, Nat.sub_zero]
        split_omega
      · simp only [hxm, hym, ↓reduceIte]
        have heq : (grid3Graph (m + 1)).mult x y = (grid3Cap m).mult x y := by
          simp only [grid3Graph, grid3Cap]
          have hiff : grid3Edge (m + 1) x y = true ↔ grid3CapEdge m x y = true := by
            rw [grid3Edge_iff, grid3CapEdge_iff, grid3Edge_iff]
            constructor
            · intro h1; left; omega
            · rintro (h1 | h1) <;> omega
          cases h1 : grid3Edge (m + 1) x y <;> cases h2 : grid3CapEdge m x y
          · rfl
          · exact absurd (hiff.mpr h2) (by simp [h1])
          · exact absurd (hiff.mp h1) (by simp [h2])
          · rfl
        have hx1 : x ≠ 3 * m + 1 := by omega
        have hx2 : x ≠ 3 * m + 2 := by omega
        have hy1 : y ≠ 3 * m + 1 := by omega
        have hy2 : y ≠ 3 * m + 2 := by omega
        simp [hx1, hx2, hy1, hy2, heq]
  }
  exact .sp (.series G0 (3 * m) (3 * m - 3) (3 * m + 1) hs0)
    (.sp (.series G1 (3 * m + 2) (3 * m - 1) (3 * m + 1) hs1)
      (canReduceIn_of_iso ⟨hiso⟩ h))

set_option maxHeartbeats 800000 in
/-- 2-move column-peeling recurrence (`1 Y-Δ + 1 Δ-Y` + SP moves):
    `grid3Cap (m + 1)` reduces to `grid3Cap m` for every `m ≥ 1`. -/
private theorem grid3Cap_step {m c : Nat} (hm : 1 ≤ m)
    (h : CanReduceIn (grid3Cap m) c) : CanReduceIn (grid3Cap (m + 1)) (c + 2) := by
  let G0 := grid3Cap (m + 1)
  let x := 3 * m
  let y := 3 * m + 1
  let z := 3 * m + 2
  let b := 3 * m + 3
  -- Move 1: Y-Δ at `b = 3*m + 3` (neighbors `x, y, z`)
  have hw0 : G0.IsWye b x y z := by
    refine ⟨by simp [G0, grid3Cap, b]; omega, by omega, by omega, by omega,
      by omega, by omega, by omega,
      by rw [grid3Cap_mult_one, grid3CapEdge_iff]; right; omega,
      by rw [grid3Cap_mult_one, grid3CapEdge_iff]; right; omega,
      by rw [grid3Cap_mult_one, grid3CapEdge_iff]; right; omega, ?_⟩
    intro u hux huy huz
    rw [grid3Cap_mult_zero]
    cases he : grid3CapEdge (m + 1) b u
    · rfl
    · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
      · rw [grid3Edge_iff] at h1; omega
      · omega
  let G1 := G0.applyYDelta b x y z hw0
  -- Parallel merge `(x, y)` and `(y, z)`
  have hxy_base : G0.mult x y = 1 := by
    rw [grid3Cap_mult_one, grid3CapEdge_iff]; left; rw [grid3Edge_iff]; omega
  have hyz_base : G0.mult y z = 1 := by
    rw [grid3Cap_mult_one, grid3CapEdge_iff]; left; rw [grid3Edge_iff]; omega
  have hp1 : 2 ≤ G1.mult x y := by
    simp only [G1, Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
      Multigraph.deleteEdge]
    rw [hxy_base]; split_omega
  let G2 := G1.deleteEdge x y
  have hp2 : 2 ≤ G2.mult y z := by
    simp only [G2, G1, Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
      Multigraph.deleteEdge]
    rw [hyz_base]; split_omega
  let G3 := G2.deleteEdge y z
  -- Move 2: Δ-Y on triangle `(x, y, z)` adding fresh vertex `b = 3*m + 3`
  have htri3 : G3.IsTriangle x y z := by
    have hzx_base : G0.mult z x = 0 := by
      rw [grid3Cap_mult_zero]; cases he : grid3CapEdge (m + 1) z x
      · rfl
      · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
        · rw [grid3Edge_iff] at h1; omega
        · omega
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
    · simp only [G3, G2, G1, Multigraph.applyYDelta, Multigraph.addEdge,
        Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
      rw [hxy_base]; split_omega
    · simp only [G3, G2, G1, Multigraph.applyYDelta, Multigraph.addEdge,
        Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
      rw [hyz_base]; split_omega
    · simp only [G3, G2, G1, Multigraph.applyYDelta, Multigraph.addEdge,
        Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
      rw [hzx_base]; split_omega
  have hb_fresh : b ∉ G3.verts := by
    simp [G3, G2, G1, G0, Multigraph.applyYDelta, Multigraph.addEdge,
      Multigraph.deleteIsoVertex, Multigraph.deleteEdge, mem_eraseSorted]
  let G4 := G3.applyDeltaY x y z b htri3
  -- Helper: `G4.mult p q` simplified for `p, q ∈ G4.verts`
  have hG4_mult : ∀ p q : Nat,
      G4.mult p q =
        if p = b then (if q = x ∨ q = y ∨ q = z then 1 else 0)
        else if q = b then (if p = x ∨ p = y ∨ p = z then 1 else 0)
        else if (p = x ∧ q = y) ∨ (p = y ∧ q = x) ∨
                (p = y ∧ q = z) ∨ (p = z ∧ q = y) ∨
                (p = z ∧ q = x) ∨ (p = x ∧ q = z) then 0
        else G0.mult p q := by
    intro p q
    simp only [G4, G3, G2, G1, Multigraph.applyDeltaY, Multigraph.applyYDelta,
      Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
    by_cases hpb : p = b
    · subst hpb
      have h0 : G0.mult b q = if q = x ∨ q = y ∨ q = z then 1 else 0 := by
        by_cases hq : q = x ∨ q = y ∨ q = z
        · rw [if_pos hq, grid3Cap_mult_one, grid3CapEdge_iff]; right; omega
        · rw [if_neg hq, grid3Cap_mult_zero]
          cases he : grid3CapEdge (m + 1) b q
          · rfl
          · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
            · rw [grid3Edge_iff] at h1; omega
            · omega
      rw [h0]; split_omega
    · by_cases hqb : q = b
      · subst hqb
        have h0 : G0.mult p b = if p = x ∨ p = y ∨ p = z then 1 else 0 := by
          by_cases hp : p = x ∨ p = y ∨ p = z
          · rw [if_pos hp, grid3Cap_mult_one, grid3CapEdge_iff]; right; omega
          · rw [if_neg hp, grid3Cap_mult_zero]
            cases he : grid3CapEdge (m + 1) p b
            · rfl
            · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
              · rw [grid3Edge_iff] at h1; omega
              · omega
        rw [h0]; split_omega
      · simp only [hpb, hqb, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
        by_cases htri : (p = x ∧ q = y) ∨ (p = y ∧ q = x) ∨
                        (p = y ∧ q = z) ∨ (p = z ∧ q = y) ∨
                        (p = z ∧ q = x) ∨ (p = x ∧ q = z)
        · rw [if_pos htri]
          rcases htri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h0 : G0.mult x y = 1 := hxy_base
            rw [h0]; split_omega
          · have h0 : G0.mult y x = 1 := by rw [G0.symm]; exact hxy_base
            rw [h0]; split_omega
          · have h0 : G0.mult y z = 1 := hyz_base
            rw [h0]; split_omega
          · have h0 : G0.mult z y = 1 := by rw [G0.symm]; exact hyz_base
            rw [h0]; split_omega
          · have h0 : G0.mult z x = 0 := by
              rw [grid3Cap_mult_zero]; cases he : grid3CapEdge (m + 1) z x
              · rfl
              · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
                · rw [grid3Edge_iff] at h1; omega
                · omega
            rw [h0]; split_omega
          · have h0 : G0.mult x z = 0 := by
              rw [grid3Cap_mult_zero]; cases he : grid3CapEdge (m + 1) x z
              · rfl
              · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
                · rw [grid3Edge_iff] at h1; omega
                · omega
            rw [h0]; split_omega
        · rw [if_neg htri]
          have hxy' : ¬ ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) := fun h => by
            rcases h with h | h; exact htri (Or.inl h); exact htri (Or.inr (Or.inl h))
          have hyz' : ¬ ((p = y ∧ q = z) ∨ (p = z ∧ q = y)) := fun h => by
            rcases h with h | h; exact htri (Or.inr (Or.inr (Or.inl h))); exact htri (Or.inr (Or.inr (Or.inr (Or.inl h))))
          have hzx' : ¬ ((p = z ∧ q = x) ∨ (p = x ∧ q = z)) := fun h => by
            rcases h with h | h; exact htri (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact htri (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
          simp [hxy', hyz', hzx']
  have hG4_verts : ∀ u : Nat, u ∈ G4.verts ↔ u < 3 * (m + 1) + 1 := by
    intro u
    change u ∈ insertSorted b (eraseSorted b (List.range (3 * (m + 1) + 1))) ↔ _
    simp only [mem_insertSorted, mem_eraseSorted, List.mem_range]
    omega
  -- 3 SP series moves at `x`, `y`, `z`
  have hsx : G4.IsSeries x (3 * m - 3) b := by
    refine ⟨(hG4_verts x).mpr (by omega), by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [hG4_mult]
      have h0 : G0.mult x (3 * m - 3) = 1 := by
        rw [grid3Cap_mult_one, grid3CapEdge_iff]; left; rw [grid3Edge_iff]; omega
      split_omega
    · rw [hG4_mult]; split_omega
    · intro u hu1 hu2
      rw [hG4_mult]
      have h0 : G0.mult x u = 0 ∨ u = y := by
        by_cases huy : u = y
        · exact Or.inr huy
        · left; rw [grid3Cap_mult_zero]
          cases he : grid3CapEdge (m + 1) x u
          · rfl
          · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
            · rw [grid3Edge_iff] at h1; omega
            · omega
      split_omega
  let G5 := G4.applySeries x (3 * m - 3) b hsx
  have hsy : G5.IsSeries y (3 * m - 2) b := by
    refine ⟨by
        change y ∈ eraseSorted x G4.verts
        rw [mem_eraseSorted, hG4_verts]; omega,
            by omega, by omega, by omega, ?_, ?_, ?_⟩
    · simp only [G5, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [hG4_mult]
      have h0 : G0.mult y (3 * m - 2) = 1 := by
        rw [grid3Cap_mult_one, grid3CapEdge_iff]; left; rw [grid3Edge_iff]; omega
      split_omega
    · simp only [G5, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [hG4_mult]; split_omega
    · intro u hu1 hu2
      simp only [G5, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [hG4_mult]
      have h0 : G0.mult y u = 0 ∨ u = x ∨ u = z := by
        by_cases hux : u = x
        · exact Or.inr (Or.inl hux)
        · by_cases huz : u = z
          · exact Or.inr (Or.inr huz)
          · left; rw [grid3Cap_mult_zero]
            cases he : grid3CapEdge (m + 1) y u
            · rfl
            · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
              · rw [grid3Edge_iff] at h1; omega
              · omega
      have hyb : y ≠ b := by omega
      have hyx : y ≠ x := by omega
      have hy3 : y ≠ 3 * m - 3 := by omega
      simp only [hyb, hyx, hy3, hu2, false_and, and_false, or_self, or_false, false_or,
        ↓reduceIte, Nat.sub_zero, Nat.add_zero]
      split_omega
  let G6 := G5.applySeries y (3 * m - 2) b hsy
  have hsz : G6.IsSeries z (3 * m - 1) b := by
    refine ⟨by
        change z ∈ eraseSorted y (eraseSorted x G4.verts)
        simp only [mem_eraseSorted, hG4_verts]; omega,
            by omega, by omega, by omega, ?_, ?_, ?_⟩
    · simp only [G6, G5, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [hG4_mult]
      have h0 : G0.mult z (3 * m - 1) = 1 := by
        rw [grid3Cap_mult_one, grid3CapEdge_iff]; left; rw [grid3Edge_iff]; omega
      split_omega
    · simp only [G6, G5, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [hG4_mult]; split_omega
    · intro u hu1 hu2
      simp only [G6, G5, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [hG4_mult]
      have h0 : G0.mult z u = 0 ∨ u = y := by
        by_cases huy : u = y
        · exact Or.inr huy
        · left; rw [grid3Cap_mult_zero]
          cases he : grid3CapEdge (m + 1) z u
          · rfl
          · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
            · rw [grid3Edge_iff] at h1; omega
            · omega
      have hzb : z ≠ b := by omega
      have hzx : z ≠ x := by omega
      have hzy : z ≠ y := by omega
      have hz3 : z ≠ 3 * m - 3 := by omega
      have hz2 : z ≠ 3 * m - 2 := by omega
      simp only [hzb, hzx, hzy, hz3, hz2, hu2, false_and, and_false, or_self, or_false, false_or,
        ↓reduceIte, Nat.sub_zero, Nat.add_zero]
      split_omega
  let G7 := G6.applySeries z (3 * m - 1) b hsz
  have hG7_verts : ∀ u : Nat, u ∈ G7.verts ↔ u < 3 * m ∨ u = b := by
    intro u
    change u ∈ eraseSorted z (eraseSorted y (eraseSorted x G4.verts)) ↔ _
    simp only [mem_eraseSorted, hG4_verts]
    omega
  -- Isomorphism `grid3Cap m ≅ G7`: maps `3*m ↦ b = 3*m + 3`, identity on `0 .. 3*m - 1`
  let f : Nat → Nat := fun u => if u = 3 * m then b else u
  let g : Nat → Nat := fun u => if u = b then 3 * m else u
  have hiso : GraphIso (grid3Cap m) G7 := {
    toFun := f
    invFun := g
    left_inv := fun u hu => by
      simp only [grid3Cap, List.mem_range] at hu
      simp only [f, g]; split_omega
    right_inv := fun u hu => by
      rw [hG7_verts] at hu
      simp only [f, g]; split_omega
    map_mem := fun u hu => by
      simp only [grid3Cap, List.mem_range] at hu
      rw [hG7_verts]; simp only [f]; split_omega
    inv_mem := fun u hu => by
      rw [hG7_verts] at hu
      simp only [grid3Cap, List.mem_range, g]; split_omega
    map_mult := fun p hp q hq => by
      simp only [grid3Cap, List.mem_range] at hp hq
      simp only [G7, G6, G5, Multigraph.applySeries, Multigraph.addEdge,
        Multigraph.deleteIsoVertex, Multigraph.deleteEdge, f]
      rw [hG4_mult]
      by_cases hpm : p = 3 * m <;> by_cases hqm : q = 3 * m
      · subst hpm; subst hqm
        simp only [↓reduceIte]
        have hc : (grid3Cap m).mult (3 * m) (3 * m) = 0 := by
          rw [grid3Cap_mult_zero]; cases he : grid3CapEdge m (3 * m) (3 * m)
          · rfl
          · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
            · rw [grid3Edge_iff] at h1; omega
            · omega
        have hne : b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ b ≠ 3 * m - 3 ∧ b ≠ 3 * m - 2 ∧ b ≠ 3 * m - 1 := by omega
        simp [hc, hne]
      · subst hpm
        simp only [↓reduceIte, hqm]
        have hc : (grid3Cap m).mult (3 * m) q = if 3 * m - 3 ≤ q ∧ q < 3 * m then 1 else 0 := by
          by_cases hqr : 3 * m - 3 ≤ q ∧ q < 3 * m
          · rw [if_pos hqr, grid3Cap_mult_one, grid3CapEdge_iff]; right; omega
          · rw [if_neg hqr, grid3Cap_mult_zero]
            cases he : grid3CapEdge m (3 * m) q
            · rfl
            · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
              · rw [grid3Edge_iff] at h1; omega
              · omega
        have hne : b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ b ≠ 3 * m - 3 ∧ b ≠ 3 * m - 2 ∧ b ≠ 3 * m - 1 ∧
                   q ≠ x ∧ q ≠ y ∧ q ≠ z ∧ q ≠ b := by omega
        rw [hc]
        simp only [hne, true_and, false_and, and_false, or_self,
          ↓reduceIte, Nat.sub_zero]
        split_omega
      · subst hqm
        simp only [↓reduceIte, hpm]
        have hc : (grid3Cap m).mult p (3 * m) = if 3 * m - 3 ≤ p ∧ p < 3 * m then 1 else 0 := by
          by_cases hpr : 3 * m - 3 ≤ p ∧ p < 3 * m
          · rw [if_pos hpr, grid3Cap_mult_one, grid3CapEdge_iff]; right; omega
          · rw [if_neg hpr, grid3Cap_mult_zero]
            cases he : grid3CapEdge m p (3 * m)
            · rfl
            · rw [grid3CapEdge_iff] at he; rcases he with h1 | h1
              · rw [grid3Edge_iff] at h1; omega
              · omega
        have hne : b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ b ≠ 3 * m - 3 ∧ b ≠ 3 * m - 2 ∧ b ≠ 3 * m - 1 ∧
                   p ≠ x ∧ p ≠ y ∧ p ≠ z ∧ p ≠ b := by omega
        rw [hc]
        simp only [hne, and_true, and_false, or_self, or_false,
          ↓reduceIte, Nat.sub_zero]
        split_omega
      · simp only [hpm, hqm, ↓reduceIte]
        have heq : G0.mult p q = (grid3Cap m).mult p q := by
          simp only [G0, grid3Cap]
          have hiff : grid3CapEdge (m + 1) p q = true ↔ grid3CapEdge m p q = true := by
            rw [grid3CapEdge_iff, grid3CapEdge_iff, grid3Edge_iff, grid3Edge_iff]
            constructor
            · rintro (h1 | h1)
              · left; omega
              · omega
            · rintro (h1 | h1)
              · left; omega
              · omega
          cases h1 : grid3CapEdge (m + 1) p q <;> cases h2 : grid3CapEdge m p q
          · rfl
          · exact absurd (hiff.mpr h2) (by simp [h1])
          · exact absurd (hiff.mp h1) (by simp [h2])
          · rfl
        have hne : p ≠ x ∧ p ≠ y ∧ p ≠ z ∧ p ≠ b ∧ q ≠ x ∧ q ≠ y ∧ q ≠ z ∧ q ≠ b := by omega
        simp [hne, heq]
  }
  exact .yd (.yDelta (.yDelta G0 b x y z hw0))
    (.sp (.parallelMerge G1 x y (by omega) hp1)
      (.sp (.parallelMerge G2 y z (by omega) hp2)
        (.yd (.deltaY (.deltaY G3 x y z b htri3 hb_fresh))
          (.sp (.series G4 x (3 * m - 3) b hsx)
            (.sp (.series G5 y (3 * m - 2) b hsy)
              (.sp (.series G6 z (3 * m - 1) b hsz)
                (canReduceIn_of_iso ⟨hiso⟩ h)))))))

private theorem grid3Cap_L_le : ∀ (m : Nat), 1 ≤ m → CanReduceIn (grid3Cap m) (2 * m - 2)
  | 0, hm => by omega
  | 1, _ => grid3Cap_one_reduce
  | m + 2, _ => by
      have ih := grid3Cap_L_le (m + 1) (by omega)
      have hstep := grid3Cap_step (m := m + 1) (by omega) ih
      simpa [show (2 * (m + 1) - 2) + 2 = 2 * (m + 2) - 2 by omega] using hstep

/-- **Theorem 2 (`grid3k_L_le`)**:
    Universal 2-move column-peeling upper bound for the `3 × k` grid `G_{3 × k}`:
    `∀ k ≥ 3, CanReduceIn (grid3Graph k) (2 * k - 4)`. -/
theorem grid3k_L_le (k : Nat) (hk : 3 ≤ k) : CanReduceIn (grid3Graph k) (2 * k - 4) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq]
  have h1 := grid3Cap_L_le (k - 1) (by omega)
  have h2 := grid3Graph_to_grid3Cap (m := k - 1) (by omega) h1
  simpa [show 2 * (k - 1) - 2 = 2 * ((k - 1) + 1) - 4 by omega] using h2

end Grid3kUpper

/-! ## Section 3: Universal 3-Move Rung-Peeling Upper Bound for `Prism_k` (`prism_L_le`) -/

section PrismUpper

open ReduceIt.OptimalYDelta

local macro "split_omega" : tactic =>
  `(tactic| (
    try simp only [true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, ↓reduceIte]
    repeat (first
      | omega
      | (split <;> (try simp only [true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, ↓reduceIte]) <;> try omega))))

private theorem pairwise_range_lt_prism (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hb
    omega

/-- Edge predicate for `Prism_k = C_k □ K_2` (`k ≥ 3`) in rung-major numbering:
    rung `j` (`0 ≤ j < k`) has top vertex `2*j` and bottom vertex `2*j + 1`. -/
def prismEdge (k x y : Nat) : Bool :=
  (x < 2 * k && y < 2 * k) &&
  ((x % 2 == 0 && x + 1 == y) || (y % 2 == 0 && y + 1 == x) ||
   (x + 2 == y) || (y + 2 == x) ||
   (3 ≤ k &&
    ((x == 0 && y == 2 * k - 2) || (x == 2 * k - 2 && y == 0) ||
     (x == 1 && y == 2 * k - 1) || (x == 2 * k - 1 && y == 1))))

private theorem prismEdge_iff {k x y : Nat} :
    prismEdge k x y = true ↔
      (x < 2 * k ∧ y < 2 * k) ∧
      ((x % 2 = 0 ∧ x + 1 = y) ∨ (y % 2 = 0 ∧ y + 1 = x) ∨
       x + 2 = y ∨ y + 2 = x ∨
       (3 ≤ k ∧
        ((x = 0 ∧ y = 2 * k - 2) ∨ (x = 2 * k - 2 ∧ y = 0) ∨
         (x = 1 ∧ y = 2 * k - 1) ∨ (x = 2 * k - 1 ∧ y = 1)))) := by
  unfold prismEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]

private theorem prismEdge_symm (k x y : Nat) : prismEdge k x y = prismEdge k y x := by
  have hiff : prismEdge k x y = true ↔ prismEdge k y x = true := by
    rw [prismEdge_iff, prismEdge_iff]
    constructor <;>
    · rintro ⟨⟨hx, hy⟩, h1 | h2 | h3 | h4 | ⟨hk, h5 | h6 | h7 | h8⟩⟩
      · exact ⟨⟨hy, hx⟩, Or.inr (Or.inl h1)⟩
      · exact ⟨⟨hy, hx⟩, Or.inl h2⟩
      · exact ⟨⟨hy, hx⟩, Or.inr (Or.inr (Or.inr (Or.inl h3)))⟩
      · exact ⟨⟨hy, hx⟩, Or.inr (Or.inr (Or.inl h4))⟩
      · exact ⟨⟨hy, hx⟩, Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, Or.inr (Or.inl ⟨h5.2, h5.1⟩)⟩)))⟩
      · exact ⟨⟨hy, hx⟩, Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, Or.inl ⟨h6.2, h6.1⟩⟩)))⟩
      · exact ⟨⟨hy, hx⟩, Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, Or.inr (Or.inr (Or.inr ⟨h7.2, h7.1⟩))⟩)))⟩
      · exact ⟨⟨hy, hx⟩, Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, Or.inr (Or.inr (Or.inl ⟨h8.2, h8.1⟩))⟩)))⟩
  cases h1 : prismEdge k x y <;> cases h2 : prismEdge k y x
  · rfl
  · exact absurd (hiff.mpr h2) (by simp [h1])
  · exact absurd (hiff.mp h1) (by simp [h2])
  · rfl

/-- The `k`-prism multigraph `Prism_k = C_k □ K_2` on vertices `0, 1, ..., 2*k - 1`. -/
def prismGraph (k : Nat) : Multigraph where
  verts := List.range (2 * k)
  sorted := pairwise_range_lt_prism (2 * k)
  mult x y := if prismEdge k x y then 1 else 0
  symm x y := by rw [prismEdge_symm]
  supported x y hpos := by
    have he : prismEdge k x y = true := by
      cases h : prismEdge k x y
      · simp [h] at hpos
      · rfl
    rw [prismEdge_iff] at he
    simp only [List.mem_range]; omega

private theorem prismGraph_mult_one {k x y : Nat} :
    (prismGraph k).mult x y = 1 ↔ prismEdge k x y = true := by
  simp only [prismGraph]; cases prismEdge k x y <;> simp

private theorem prismGraph_mult_zero {k x y : Nat} :
    (prismGraph k).mult x y = 0 ↔ prismEdge k x y = false := by
  simp only [prismGraph]; cases prismEdge k x y <;> simp

/-- Base case `k = 3`: `prismGraph 3` is isomorphic to `OptimalYDelta.prism3`, so `L ≤ 2`. -/
private theorem prismGraph_three_reduce : CanReduceIn (prismGraph 3) 2 := by
  let f : Nat → Nat := fun
    | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 3 | 5 => 5 | n => n
  let g : Nat → Nat := fun
    | 0 => 0 | 2 => 1 | 4 => 2 | 1 => 3 | 3 => 4 | 5 => 5 | n => n
  have hiso : GraphIso prism3 (prismGraph 3) := {
    toFun := f
    invFun := g
    left_inv := fun x hx => by
      simp only [prism3, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    right_inv := fun y hy => by
      simp only [prismGraph, List.mem_range] at hy
      have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    map_mem := fun x hx => by
      simp only [prism3, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    inv_mem := fun y hy => by
      simp only [prismGraph, List.mem_range] at hy
      have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    map_mult := fun x hx y hy => by
      simp only [prism3, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  }
  exact canReduceIn_of_iso ⟨hiso⟩ prism3_canReduceIn_2

set_option maxHeartbeats 1600000 in
/-- 3-move rung-peeling recurrence (`1 Y-Δ + 2 Δ-Y` + 3 SP series moves):
    `prismGraph (k + 1)` reduces to `prismGraph k` for every `k ≥ 3`. -/
private theorem prismGraph_step {k c : Nat} (hk : 3 ≤ k)
    (h : CanReduceIn (prismGraph k) c) : CanReduceIn (prismGraph (k + 1)) (c + 3) := by
  let G0 := prismGraph (k + 1)
  let t0 := 0
  let b0 := 1
  let b1 := 3
  let tk1 := 2 * k - 2
  let bk1 := 2 * k - 1
  let bk2 := 2 * k - 3
  let tk := 2 * k
  let bk := 2 * k + 1
  let w1 := 2 * k + 2
  let w2 := 2 * k + 3
  -- Move 1: Y-Δ at `tk = 2*k` (neighbors `t0 = 0, tk1 = 2*k - 2, bk = 2*k + 1`)
  have hw0 : G0.IsWye tk t0 tk1 bk := by
    refine ⟨by simp [G0, prismGraph, tk], by omega, by omega, by omega,
      by omega, by omega, by omega,
      by rw [prismGraph_mult_one, prismEdge_iff]; omega,
      by rw [prismGraph_mult_one, prismEdge_iff]; omega,
      by rw [prismGraph_mult_one, prismEdge_iff]; omega, ?_⟩
    intro z hz1 hz2 hz3
    rw [prismGraph_mult_zero]
    cases he : prismEdge (k + 1) tk z
    · rfl
    · rw [prismEdge_iff] at he; omega
  let G1 := G0.applyYDelta tk t0 tk1 bk hw0
  -- Move 2: Δ-Y on triangle `(t0, b0, bk)` with fresh vertex `w1 = 2*k + 2`
  have htri1 : G1.IsTriangle t0 b0 bk := by
    have h01 : G0.mult t0 b0 = 1 := by rw [prismGraph_mult_one, prismEdge_iff]; omega
    have h1b : G0.mult b0 bk = 1 := by rw [prismGraph_mult_one, prismEdge_iff]; omega
    have hb0 : G0.mult bk t0 = 0 := by
      rw [prismGraph_mult_zero]; cases he : prismEdge (k + 1) bk t0
      · rfl
      · rw [prismEdge_iff] at he; omega
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
    · simp only [G1, Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [h01]; split_omega
    · simp only [G1, Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [h1b]; split_omega
    · simp only [G1, Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [hb0]; split_omega
  have hw1_fresh : w1 ∉ G1.verts := by
    simp [G1, G0, Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
      Multigraph.deleteEdge, prismGraph, mem_eraseSorted, w1]; omega
  let G2 := G1.applyDeltaY t0 b0 bk w1 htri1
  -- SP 1: series at `b0 = 1` (neighbors `b1 = 3, w1 = 2*k + 2`)
  have hsb0 : G2.IsSeries b0 b1 w1 := by
    refine ⟨by simp [G2, G1, G0, Multigraph.applyDeltaY, Multigraph.applyYDelta,
                Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteIsoVertex,
                Multigraph.deleteEdge, prismGraph, mem_insertSorted, mem_eraseSorted, b0, tk]; omega,
            by omega, by omega, by omega, ?_, ?_, ?_⟩
    · have hbase : G0.mult b0 b1 = 1 := by rw [prismGraph_mult_one, prismEdge_iff]; omega
      simp only [G2, G1, Multigraph.applyDeltaY, Multigraph.applyYDelta, Multigraph.addEdge,
        Multigraph.addIsoVertex, Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
      rw [hbase]; split_omega
    · have hbase : G0.mult b0 w1 = 0 := by
        rw [prismGraph_mult_zero]; cases he : prismEdge (k + 1) b0 w1
        · rfl
        · rw [prismEdge_iff] at he; omega
      simp only [G2, G1, Multigraph.applyDeltaY, Multigraph.applyYDelta, Multigraph.addEdge,
        Multigraph.addIsoVertex, Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
      rw [hbase]; split_omega
    · intro z hz1 hz2
      have hbase : G0.mult b0 z = 0 ∨ z = t0 ∨ z = bk := by
        by_cases hzt : z = t0
        · exact Or.inr (Or.inl hzt)
        · by_cases hzb : z = bk
          · exact Or.inr (Or.inr hzb)
          · left; rw [prismGraph_mult_zero]
            cases he : prismEdge (k + 1) b0 z
            · rfl
            · rw [prismEdge_iff] at he; omega
      have hle : G0.mult b0 z ≤ 1 := by simp only [G0, prismGraph]; split <;> omega
      simp only [G2, G1, Multigraph.applyDeltaY, Multigraph.applyYDelta, Multigraph.addEdge,
        Multigraph.addIsoVertex, Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
      have hne1 : b0 ≠ tk := by omega
      have hne2 : b0 ≠ t0 := by omega
      have hne3 : b0 ≠ tk1 := by omega
      have hne4 : b0 ≠ bk := by omega
      have hne5 : b0 ≠ w1 := by omega
      simp only [hne1, hne2, hne3, hne4, hne5, hz2, false_and, and_false, or_self, or_false,
        false_or, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
      split_omega
  let G3 := G2.applySeries b0 b1 w1 hsb0
  -- Move 3: Δ-Y on triangle `(tk1, bk1, bk)` with fresh vertex `w2 = 2*k + 3`
  have htri3 : G3.IsTriangle tk1 bk1 bk := by
    have h12 : G0.mult tk1 bk1 = 1 := by rw [prismGraph_mult_one, prismEdge_iff]; omega
    have h23 : G0.mult bk1 bk = 1 := by rw [prismGraph_mult_one, prismEdge_iff]; omega
    have h31 : G0.mult bk tk1 = 0 := by
      rw [prismGraph_mult_zero]; cases he : prismEdge (k + 1) bk tk1
      · rfl
      · rw [prismEdge_iff] at he; omega
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
    · simp only [G3, G2, G1, Multigraph.applySeries, Multigraph.applyDeltaY, Multigraph.applyYDelta,
        Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
      have hne : tk1 ≠ tk ∧ tk1 ≠ b0 ∧ tk1 ≠ t0 ∧ tk1 ≠ bk ∧ tk1 ≠ w1 ∧
                 bk1 ≠ tk ∧ bk1 ≠ b0 ∧ bk1 ≠ t0 ∧ bk1 ≠ bk ∧ bk1 ≠ w1 ∧ bk1 ≠ tk1 := by omega
      simp [h12, hne]
    · simp only [G3, G2, G1, Multigraph.applySeries, Multigraph.applyDeltaY, Multigraph.applyYDelta,
        Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
      have hne : bk1 ≠ tk ∧ bk1 ≠ b0 ∧ bk1 ≠ t0 ∧ bk1 ≠ tk1 ∧ bk1 ≠ w1 ∧
                 bk ≠ tk ∧ bk ≠ b0 ∧ bk ≠ t0 ∧ bk ≠ tk1 ∧ bk ≠ w1 ∧ bk ≠ bk1 := by omega
      simp [h23, hne]
    · simp only [G3, G2, G1, Multigraph.applySeries, Multigraph.applyDeltaY, Multigraph.applyYDelta,
        Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
      have hne : bk ≠ tk ∧ bk ≠ b0 ∧ bk ≠ t0 ∧ bk ≠ tk1 ∧ bk ≠ w1 ∧
                 tk1 ≠ tk ∧ tk1 ≠ b0 ∧ tk1 ≠ t0 ∧ tk1 ≠ w1 := by omega
      simp [h31, hne]
  have hw2_fresh : w2 ∉ G3.verts := by
    simp [G3, G2, G1, G0, Multigraph.applySeries, Multigraph.applyDeltaY, Multigraph.applyYDelta,
      Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteIsoVertex,
      Multigraph.deleteEdge, prismGraph, mem_insertSorted, mem_eraseSorted, w1, w2]; omega
  let G4 := G3.applyDeltaY tk1 bk1 bk w2 htri3
  -- Closed-form characterization of `G4.mult p q` for `p, q ∈ G4.verts` (i.e. `p, q ≠ tk, b0`)
  have hG4_mult : ∀ p q : Nat, p ≠ tk → q ≠ tk → p ≠ b0 → q ≠ b0 →
      G4.mult p q =
        if p = w1 then (if q = t0 ∨ q = b1 ∨ q = bk then 1 else 0)
        else if q = w1 then (if p = t0 ∨ p = b1 ∨ p = bk then 1 else 0)
        else if p = w2 then (if q = tk1 ∨ q = bk1 ∨ q = bk then 1 else 0)
        else if q = w2 then (if p = tk1 ∨ p = bk1 ∨ p = bk then 1 else 0)
        else if (p = t0 ∧ q = tk1) ∨ (p = tk1 ∧ q = t0) then 1
        else if (p = tk1 ∧ q = bk1) ∨ (p = bk1 ∧ q = tk1) ∨
                (p = bk1 ∧ q = bk) ∨ (p = bk ∧ q = bk1) then 0
        else G0.mult p q := by
    intro p q hptk hqtk hpb0 hqb0
    simp only [G4, G3, G2, G1, Multigraph.applyDeltaY, Multigraph.applySeries,
      Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.addIsoVertex,
      Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
    simp only [hptk, hqtk, hpb0, hqb0, false_and, and_false, or_self,
      ↓reduceIte, Nat.sub_zero, Nat.add_zero]
    have hle : G0.mult p q ≤ 1 := by simp only [G0, prismGraph]; split <;> omega
    by_cases hpw1 : p = w1
    · subst hpw1
      have h0 : G0.mult w1 q = 0 := G0.mult_eq_zero_of_not_mem_left (by simp [G0, prismGraph, w1]; omega)
      have hne : w1 ≠ t0 ∧ w1 ≠ tk1 ∧ w1 ≠ bk ∧ w1 ≠ bk1 ∧ w1 ≠ b1 ∧ w1 ≠ w2 := by omega
      simp only [h0, hne, true_and, false_and, or_self, or_false, false_or,
        ↓reduceIte, Nat.sub_zero, Nat.add_zero]
      split_omega
    · by_cases hqw1 : q = w1
      · subst hqw1
        have h0 : G0.mult p w1 = 0 := G0.mult_eq_zero_of_not_mem_right (by simp [G0, prismGraph, w1]; omega)
        have hne : w1 ≠ t0 ∧ w1 ≠ tk1 ∧ w1 ≠ bk ∧ w1 ≠ bk1 ∧ w1 ≠ b1 ∧ w1 ≠ w2 := by omega
        simp only [h0, hpw1, hne, and_true, and_false, or_self, or_false, false_or,
          ↓reduceIte, Nat.sub_zero, Nat.add_zero]
        split_omega
      · by_cases hpw2 : p = w2
        · subst hpw2
          have h0 : G0.mult w2 q = 0 := G0.mult_eq_zero_of_not_mem_left (by simp [G0, prismGraph, w2]; omega)
          have hne : w2 ≠ t0 ∧ w2 ≠ tk1 ∧ w2 ≠ bk ∧ w2 ≠ bk1 ∧ w2 ≠ b1 ∧ w2 ≠ w1 := by omega
          simp only [h0, hpw1, hqw1, hne, true_and, false_and, and_false, or_self, or_false,
            ↓reduceIte, Nat.sub_zero, Nat.add_zero]
          split_omega
        · by_cases hqw2 : q = w2
          · subst hqw2
            have h0 : G0.mult p w2 = 0 := G0.mult_eq_zero_of_not_mem_right (by simp [G0, prismGraph, w2]; omega)
            have hne : w2 ≠ t0 ∧ w2 ≠ tk1 ∧ w2 ≠ bk ∧ w2 ≠ bk1 ∧ w2 ≠ b1 ∧ w2 ≠ w1 := by omega
            simp only [h0, hpw1, hqw1, hpw2, hne, and_true, and_false, or_self, false_or,
              ↓reduceIte, Nat.sub_zero, Nat.add_zero]
            split_omega
          · simp only [hpw1, hqw1, hpw2, hqw2, false_and, and_false, or_self,
              ↓reduceIte, Nat.add_zero]
            by_cases h0t : (p = t0 ∧ q = tk1) ∨ (p = tk1 ∧ q = t0)
            · rw [if_pos h0t]
              rcases h0t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have h0 : G0.mult t0 tk1 = 0 := by
                  rw [prismGraph_mult_zero]; cases he : prismEdge (k + 1) t0 tk1
                  · rfl
                  · rw [prismEdge_iff] at he; omega
                have hne : t0 ≠ bk ∧ t0 ≠ bk1 ∧ tk1 ≠ bk ∧ tk1 ≠ bk1 ∧ t0 ≠ tk1 := by omega
                simp [h0, hne]
              · have h0 : G0.mult tk1 t0 = 0 := by
                  rw [prismGraph_mult_zero]; cases he : prismEdge (k + 1) tk1 t0
                  · rfl
                  · rw [prismEdge_iff] at he; omega
                have hne : t0 ≠ bk ∧ t0 ≠ bk1 ∧ tk1 ≠ bk ∧ tk1 ≠ bk1 ∧ tk1 ≠ t0 := by omega
                simp [h0, hne]
            · rw [if_neg h0t]
              by_cases h0b : (p = t0 ∧ q = bk) ∨ (p = bk ∧ q = t0)
              · rcases h0b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have h0 : G0.mult t0 bk = 0 := by
                    rw [prismGraph_mult_zero]; cases he : prismEdge (k + 1) t0 bk
                    · rfl
                    · rw [prismEdge_iff] at he; omega
                  have hne : t0 ≠ tk1 ∧ t0 ≠ bk1 ∧ bk ≠ tk1 ∧ bk ≠ bk1 ∧ t0 ≠ bk := by omega
                  simp [h0, hne]
                · have h0 : G0.mult bk t0 = 0 := by
                    rw [prismGraph_mult_zero]; cases he : prismEdge (k + 1) bk t0
                    · rfl
                    · rw [prismEdge_iff] at he; omega
                  have hne : t0 ≠ tk1 ∧ t0 ≠ bk1 ∧ bk ≠ tk1 ∧ bk ≠ bk1 ∧ bk ≠ t0 := by omega
                  simp [h0, hne]
              · by_cases htb : (p = tk1 ∧ q = bk) ∨ (p = bk ∧ q = tk1)
                · rcases htb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have h0 : G0.mult tk1 bk = 0 := by
                      rw [prismGraph_mult_zero]; cases he : prismEdge (k + 1) tk1 bk
                      · rfl
                      · rw [prismEdge_iff] at he; omega
                    have hne : tk1 ≠ t0 ∧ tk1 ≠ bk1 ∧ bk ≠ t0 ∧ bk ≠ bk1 ∧ tk1 ≠ bk := by omega
                    simp [h0, hne]
                  · have h0 : G0.mult bk tk1 = 0 := by
                      rw [prismGraph_mult_zero]; cases he : prismEdge (k + 1) bk tk1
                      · rfl
                      · rw [prismEdge_iff] at he; omega
                    have hne : tk1 ≠ t0 ∧ tk1 ≠ bk1 ∧ bk ≠ t0 ∧ bk ≠ bk1 ∧ bk ≠ tk1 := by omega
                    simp [h0, hne]
                · simp only [h0t, htb, ↓reduceIte, Nat.add_zero]
                  by_cases hrem : (p = tk1 ∧ q = bk1) ∨ (p = bk1 ∧ q = tk1) ∨
                                  (p = bk1 ∧ q = bk) ∨ (p = bk ∧ q = bk1)
                  · rw [if_pos hrem]
                    rcases hrem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · have hne : tk1 ≠ bk ∧ bk1 ≠ bk := by omega
                      simp [hne]; omega
                    · have hne : tk1 ≠ bk ∧ bk1 ≠ bk := by omega
                      simp [hne]; omega
                    · have hne : bk1 ≠ tk1 ∧ bk ≠ tk1 := by omega
                      simp [hne]; omega
                    · have hne : bk1 ≠ tk1 ∧ bk ≠ tk1 := by omega
                      simp [hne]; omega
                  · rw [if_neg hrem]
                    have h1 : ¬ ((p = tk1 ∧ q = bk1) ∨ (p = bk1 ∧ q = tk1)) := fun h => by
                      rcases h with h | h; exact hrem (Or.inl h); exact hrem (Or.inr (Or.inl h))
                    have h2 : ¬ ((p = bk1 ∧ q = bk) ∨ (p = bk ∧ q = bk1)) := fun h => by
                      rcases h with h | h; exact hrem (Or.inr (Or.inr (Or.inl h))); exact hrem (Or.inr (Or.inr (Or.inr h)))
                    have h3 : ¬ ((p = bk ∧ q = tk1) ∨ (p = tk1 ∧ q = bk)) := fun h =>
                      htb (by rcases h with h | h; exact Or.inr h; exact Or.inl h)
                    simp [h1, h2, h3]
  have hG4_verts : ∀ u : Nat, u ∈ G4.verts ↔
      (u < 2 * (k + 1) ∧ u ≠ tk ∧ u ≠ b0) ∨ u = w1 ∨ u = w2 := by
    intro u
    change u ∈ insertSorted w2 (eraseSorted b0 (insertSorted w1 (eraseSorted tk (List.range (2 * (k + 1)))))) ↔ _
    simp only [mem_insertSorted, mem_eraseSorted, List.mem_range]
    omega
  -- SP 2: series at `bk1 = 2*k - 1` (neighbors `bk2 = 2*k - 3, w2 = 2*k + 3`)
  have hsbk1 : G4.IsSeries bk1 bk2 w2 := by
    refine ⟨(hG4_verts bk1).mpr (Or.inl (by omega)),
            by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [hG4_mult bk1 bk2 (by omega) (by omega) (by omega) (by omega)]
      have h0 : G0.mult bk1 bk2 = 1 := by rw [prismGraph_mult_one, prismEdge_iff]; omega
      split_omega
    · rw [hG4_mult bk1 w2 (by omega) (by omega) (by omega) (by omega)]
      split_omega
    · intro z hz1 hz2
      by_cases hztk : z = tk
      · subst hztk; exact G4.mult_eq_zero_of_not_mem_right (fun hm => by have := (hG4_verts tk).mp hm; omega)
      · by_cases hzb0 : z = b0
        · subst hzb0; exact G4.mult_eq_zero_of_not_mem_right (fun hm => by have := (hG4_verts b0).mp hm; omega)
        · rw [hG4_mult bk1 z (by omega) hztk (by omega) hzb0]
          have h0 : G0.mult bk1 z = 0 ∨ z = tk1 ∨ z = bk := by
            by_cases h1 : z = tk1
            · exact Or.inr (Or.inl h1)
            · by_cases h2 : z = bk
              · exact Or.inr (Or.inr h2)
              · left; rw [prismGraph_mult_zero]
                cases he : prismEdge (k + 1) bk1 z
                · rfl
                · rw [prismEdge_iff] at he; omega
          split_omega
  let G5 := G4.applySeries bk1 bk2 w2 hsbk1
  -- SP 3: series at `bk = 2*k + 1` (neighbors `w1 = 2*k + 2, w2 = 2*k + 3`)
  have hsbk : G5.IsSeries bk w1 w2 := by
    refine ⟨by simp only [G5, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
                Multigraph.deleteEdge, mem_eraseSorted, hG4_verts]; omega,
            by omega, by omega, by omega, ?_, ?_, ?_⟩
    · simp only [G5, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [hG4_mult bk w1 (by omega) (by omega) (by omega) (by omega)]
      split_omega
    · simp only [G5, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge]
      rw [hG4_mult bk w2 (by omega) (by omega) (by omega) (by omega)]
      split_omega
    · intro z hz1 hz2
      by_cases hztk : z = tk
      · subst hztk; exact G5.mult_eq_zero_of_not_mem_right (fun hm => by
          simp only [G5, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
            Multigraph.deleteEdge, mem_eraseSorted, hG4_verts] at hm; omega)
      · by_cases hzb0 : z = b0
        · subst hzb0; exact G5.mult_eq_zero_of_not_mem_right (fun hm => by
            simp only [G5, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
              Multigraph.deleteEdge, mem_eraseSorted, hG4_verts] at hm; omega)
        · simp only [G5, Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
            Multigraph.deleteEdge]
          rw [hG4_mult bk z (by omega) hztk (by omega) hzb0]
          have h0 : G0.mult bk z = 0 ∨ z = bk1 := by
            by_cases h1 : z = bk1
            · exact Or.inr h1
            · left; rw [prismGraph_mult_zero]
              cases he : prismEdge (k + 1) bk z
              · rfl
              · rw [prismEdge_iff] at he; omega
          have hne : bk ≠ w1 ∧ bk ≠ w2 ∧ bk ≠ t0 ∧ bk ≠ tk1 ∧ bk ≠ bk1 ∧ bk ≠ bk2 := by omega
          simp only [hne, hz1, hz2, false_and, and_false, or_self, false_or,
            ↓reduceIte, Nat.sub_zero, Nat.add_zero]
          split_omega
  let G6 := G5.applySeries bk w1 w2 hsbk
  have hG6_verts : ∀ u : Nat, u ∈ G6.verts ↔
      (u < 2 * k ∧ u ≠ b0 ∧ u ≠ bk1) ∨ u = w1 ∨ u = w2 := by
    intro u
    change u ∈ eraseSorted bk (eraseSorted bk1 G4.verts) ↔ _
    simp only [mem_eraseSorted, hG4_verts]
    omega
  -- Isomorphism `prismGraph k ≅ G6`: maps `b0 = 1 ↦ w1`, `bk1 = 2*k - 1 ↦ w2`, identity elsewhere
  let f : Nat → Nat := fun u => if u = b0 then w1 else if u = bk1 then w2 else u
  let g : Nat → Nat := fun u => if u = w1 then b0 else if u = w2 then bk1 else u
  have hiso : GraphIso (prismGraph k) G6 := {
    toFun := f
    invFun := g
    left_inv := fun u hu => by
      simp only [prismGraph, List.mem_range] at hu
      simp only [f, g]; split_omega
    right_inv := fun u hu => by
      rw [hG6_verts] at hu
      simp only [f, g]; split_omega
    map_mem := fun u hu => by
      simp only [prismGraph, List.mem_range] at hu
      rw [hG6_verts]; simp only [f]; split_omega
    inv_mem := fun u hu => by
      rw [hG6_verts] at hu
      simp only [prismGraph, List.mem_range, g]; split_omega
    map_mult := fun p hp q hq => by
      simp only [prismGraph, List.mem_range] at hp hq
      have hfp_tk : f p ≠ tk := by simp only [f]; split_omega
      have hfq_tk : f q ≠ tk := by simp only [f]; split_omega
      have hfp_b0 : f p ≠ b0 := by simp only [f]; split_omega
      have hfq_b0 : f q ≠ b0 := by simp only [f]; split_omega
      simp only [G6, G5, Multigraph.applySeries, Multigraph.addEdge,
        Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
      rw [hG4_mult (f p) (f q) hfp_tk hfq_tk hfp_b0 hfq_b0]
      simp only [f]
      by_cases hpb0 : p = b0
      · subst hpb0
        have hpk : (prismGraph k).mult b0 q = if q = t0 ∨ q = b1 ∨ q = bk1 then 1 else 0 := by
          by_cases hq' : q = t0 ∨ q = b1 ∨ q = bk1
          · rw [if_pos hq', prismGraph_mult_one, prismEdge_iff]; omega
          · rw [if_neg hq', prismGraph_mult_zero]
            cases he : prismEdge k b0 q
            · rfl
            · rw [prismEdge_iff] at he; omega
        rw [hpk]
        by_cases hqb0 : q = b0
        · subst hqb0
          have hne : w1 ≠ bk1 ∧ w1 ≠ bk2 ∧ w1 ≠ w2 ∧ w1 ≠ bk ∧ w1 ≠ t0 ∧ w1 ≠ b1 ∧ b0 ≠ t0 ∧ b0 ≠ b1 ∧ b0 ≠ bk1 := by omega
          simp [hne]
        · by_cases hqbk1 : q = bk1
          · subst hqbk1
            have hne : b0 ≠ bk1 ∧ w1 ≠ bk1 ∧ w1 ≠ bk2 ∧ w1 ≠ bk ∧ w1 ≠ t0 ∧ w1 ≠ b1 ∧ w1 ≠ w2 ∧
                       w2 ≠ t0 ∧ w2 ≠ b1 ∧ w2 ≠ bk ∧ w2 ≠ bk1 ∧ w2 ≠ bk2 ∧ bk1 ≠ b0 := by omega
            simp [hne]
          · have hne : w1 ≠ bk1 ∧ w1 ≠ bk2 ∧ w1 ≠ bk ∧ w1 ≠ w2 ∧ q ≠ bk ∧ q ≠ w2 ∧ q ≠ w1 := by omega
            simp only [hqb0, hqbk1, hne, false_and, and_false, or_self, or_false,
              ↓reduceIte, Nat.sub_zero, Nat.add_zero]
            split_omega
      · by_cases hqb0 : q = b0
        · subst hqb0
          have hpk : (prismGraph k).mult p b0 = if p = t0 ∨ p = b1 ∨ p = bk1 then 1 else 0 := by
            by_cases hp' : p = t0 ∨ p = b1 ∨ p = bk1
            · rw [if_pos hp', prismGraph_mult_one, prismEdge_iff]; omega
            · rw [if_neg hp', prismGraph_mult_zero]
              cases he : prismEdge k p b0
              · rfl
              · rw [prismEdge_iff] at he; omega
          rw [hpk]
          by_cases hpbk1 : p = bk1
          · subst hpbk1
            have hne : bk1 ≠ b0 ∧ w1 ≠ bk1 ∧ w1 ≠ bk2 ∧ w1 ≠ bk ∧ w1 ≠ t0 ∧ w1 ≠ b1 ∧ w1 ≠ w2 ∧
                       w2 ≠ t0 ∧ w2 ≠ b1 ∧ w2 ≠ bk ∧ w2 ≠ bk1 ∧ w2 ≠ bk2 ∧ w2 ≠ w1 := by omega
            simp [hne]
          · have hne : w1 ≠ bk1 ∧ w1 ≠ bk2 ∧ w1 ≠ bk ∧ w1 ≠ w2 ∧ p ≠ bk ∧ p ≠ w2 ∧ p ≠ w1 := by omega
            simp only [hpb0, hpbk1, hne, and_true, and_false, or_self, or_false,
              ↓reduceIte, Nat.sub_zero, Nat.add_zero]
            split_omega
        · by_cases hpbk1 : p = bk1
          · subst hpbk1
            have hpk : (prismGraph k).mult bk1 q = if q = tk1 ∨ q = bk2 ∨ q = b0 then 1 else 0 := by
              by_cases hq' : q = tk1 ∨ q = bk2 ∨ q = b0
              · rw [if_pos hq', prismGraph_mult_one, prismEdge_iff]; omega
              · rw [if_neg hq', prismGraph_mult_zero]
                cases he : prismEdge k bk1 q
                · rfl
                · rw [prismEdge_iff] at he; omega
            rw [hpk]
            by_cases hqbk1 : q = bk1
            · subst hqbk1
              have hne : bk1 ≠ b0 ∧ w2 ≠ w1 ∧ w2 ≠ bk1 ∧ w2 ≠ bk2 ∧ w2 ≠ bk ∧ w2 ≠ tk1 ∧
                         bk1 ≠ tk1 ∧ bk1 ≠ bk2 := by omega
              simp [hne]
            · have hne : bk1 ≠ b0 ∧ w2 ≠ w1 ∧ w2 ≠ bk1 ∧ w2 ≠ bk2 ∧ w2 ≠ bk ∧
                         q ≠ w1 ∧ q ≠ w2 ∧ q ≠ bk := by omega
              simp only [hqb0, hqbk1, hne, true_and, false_and, and_false, or_self, or_false, false_or,
                ↓reduceIte, Nat.sub_zero, Nat.add_zero]
              split_omega
          · by_cases hqbk1 : q = bk1
            · subst hqbk1
              have hpk : (prismGraph k).mult p bk1 = if p = tk1 ∨ p = bk2 ∨ p = b0 then 1 else 0 := by
                by_cases hp' : p = tk1 ∨ p = bk2 ∨ p = b0
                · rw [if_pos hp', prismGraph_mult_one, prismEdge_iff]; omega
                · rw [if_neg hp', prismGraph_mult_zero]
                  cases he : prismEdge k p bk1
                  · rfl
                  · rw [prismEdge_iff] at he; omega
              rw [hpk]
              have hne : bk1 ≠ b0 ∧ w2 ≠ w1 ∧ w2 ≠ bk1 ∧ w2 ≠ bk2 ∧ w2 ≠ bk ∧
                         p ≠ w1 ∧ p ≠ w2 ∧ p ≠ bk := by omega
              simp only [hpb0, hpbk1, hne, and_true, and_false, or_self, or_false,
                ↓reduceIte, Nat.sub_zero, Nat.add_zero]
              split_omega
            · simp only [hpb0, hqb0, hpbk1, hqbk1, ↓reduceIte]
              by_cases h0t : (p = t0 ∧ q = tk1) ∨ (p = tk1 ∧ q = t0)
              · have hpk : (prismGraph k).mult p q = 1 := by
                  rw [prismGraph_mult_one, prismEdge_iff]; omega
                have hne : p ≠ b0 ∧ p ≠ bk1 ∧ p ≠ bk ∧ p ≠ w1 ∧ p ≠ w2 ∧
                           q ≠ b0 ∧ q ≠ bk1 ∧ q ≠ bk ∧ q ≠ w1 ∧ q ≠ w2 := by omega
                simp [hpk, hne, h0t]
              · have heq : G0.mult p q = (prismGraph k).mult p q := by
                  simp only [G0, prismGraph]
                  have hiff : prismEdge (k + 1) p q = true ↔ prismEdge k p q = true := by
                    rw [prismEdge_iff, prismEdge_iff]
                    constructor
                    · rintro ⟨_, h1 | h2 | h3 | h4 | ⟨_, h5 | h6 | h7 | h8⟩⟩
                      · exact ⟨⟨hp, hq⟩, Or.inl h1⟩
                      · exact ⟨⟨hp, hq⟩, Or.inr (Or.inl h2)⟩
                      · exact ⟨⟨hp, hq⟩, Or.inr (Or.inr (Or.inl h3))⟩
                      · exact ⟨⟨hp, hq⟩, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
                      · omega
                      · omega
                      · omega
                      · omega
                    · rintro ⟨_, h1 | h2 | h3 | h4 | ⟨_, h5 | h6 | h7 | h8⟩⟩
                      · exact ⟨⟨by omega, by omega⟩, Or.inl h1⟩
                      · exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inl h2)⟩
                      · exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl h3))⟩
                      · exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
                      · exact absurd (Or.inl h5) h0t
                      · exact absurd (Or.inr h6) h0t
                      · omega
                      · omega
                  cases h1 : prismEdge (k + 1) p q <;> cases h2 : prismEdge k p q
                  · rfl
                  · exact absurd (hiff.mpr h2) (by simp [h1])
                  · exact absurd (hiff.mp h1) (by simp [h2])
                  · rfl
                have hne : p ≠ b0 ∧ p ≠ bk1 ∧ p ≠ bk ∧ p ≠ w1 ∧ p ≠ w2 ∧
                           q ≠ b0 ∧ q ≠ bk1 ∧ q ≠ bk ∧ q ≠ w1 ∧ q ≠ w2 := by omega
                simp [hne, h0t, heq]
  }
  exact .yd (.yDelta (.yDelta G0 tk t0 tk1 bk hw0))
    (.yd (.deltaY (.deltaY G1 t0 b0 bk w1 htri1 hw1_fresh))
      (.sp (.series G2 b0 b1 w1 hsb0)
        (.yd (.deltaY (.deltaY G3 tk1 bk1 bk w2 htri3 hw2_fresh))
          (.sp (.series G4 bk1 bk2 w2 hsbk1)
            (.sp (.series G5 bk w1 w2 hsbk)
              (canReduceIn_of_iso ⟨hiso⟩ h))))))

/-- **Theorem 3 (`prism_L_le`)**:
    Universal 3-move rung-peeling upper bound for `Prism_k = C_k □ K_2`:
    `∀ k ≥ 3, CanReduceIn (prismGraph k) (3 * k - 7)`. -/
theorem prism_L_le : ∀ (k : Nat), 3 ≤ k → CanReduceIn (prismGraph k) (3 * k - 7)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, _ => prismGraph_three_reduce
  | k + 4, _ => by
      have ih := prism_L_le (k + 3) (by omega)
      have hstep := prismGraph_step (k := k + 3) (by omega) ih
      simpa [show (3 * (k + 3) - 7) + 3 = 3 * (k + 4) - 7 by omega] using hstep

end PrismUpper

/-! ## Section 4: Base Case of 2-Terminal Equality (`tw2_edge_L2_zero`) -/

section TwoTerminalTw2

open Classical
open TreewidthLune

/-- Length drop helper for `removeVert`. -/
private theorem length_removeVert_lt {V : Type} [DecidableEq V] {v : V} :
    ∀ {l : List V}, v ∈ l → (removeVert v l).length + 1 ≤ l.length
  | [], h => by cases h
  | y :: ys, h => by
      simp only [removeVert, List.filter]
      by_cases hy : y = v
      · subst hy
        simp only [ne_eq, not_true_eq_false, decide_false]
        exact Nat.succ_le_succ (List.length_filter_le _ _)
      · have hdec : decide (y ≠ v) = true := decide_eq_true hy
        simp only [hdec, List.length_cons]
        cases h with
        | head => exact absurd rfl hy
        | tail _ hm => exact Nat.succ_le_succ (length_removeVert_lt hm)

/-- Helper: peeling or finding a simplicial vertex in `t` that avoids BOTH `u` and `v`,
    assuming `{u, v}` co-occur in some bag of `t`. -/
private theorem peel_or_simplicial_avoiding_pair {V : Type} [DecidableEq V]
    (u v : V) (t : BagTree V) (hrip : t.RIP) (hnd : t.AllNodup) (huv : t.HasPair u v) :
    (∃ (b : List V), t = .node b []) ∨
    (∃ (t' : BagTree V), t'.numNodes < t.numNodes ∧
      t'.RIP ∧ t'.AllNodup ∧
      (∀ k, t.WidthLe k → t'.WidthLe k) ∧
      (∀ x, t'.InTree x ↔ t.InTree x) ∧
      (∀ x y, t.HasPair x y → t'.HasPair x y)) ∨
    (∃ (w : V) (N : List V),
      t.InTree w ∧ w ≠ u ∧ w ≠ v ∧
      N.Nodup ∧ w ∉ N ∧
      (∀ k, t.WidthLe k → N.length ≤ k) ∧
      (∀ z, t.HasPair w z → z ∈ N ∨ z = w) ∧
      (∀ x y, x ∈ N → y ∈ N → t.HasPair x y)) := by
  cases ht : t with
  | node b cs =>
      subst ht
      by_cases huv_b : u ∈ b ∧ v ∈ b
      · -- Root bag already contains `{u, v}`: `peel_or_simplicial` avoids the root bag!
        rcases peel_or_simplicial (.node b cs) hrip hnd with
          ⟨b', hb'⟩ | ⟨t', hlt, _, ht'_rip, ht'_nd, ht'_w, ht'_in, ht'_pair⟩ |
          ⟨w, N, hwin, hwnot, hN_nd, hwN, hN_len, hN_pair, hN_clique⟩
        · exact Or.inl ⟨b', hb'⟩
        · exact Or.inr (Or.inl ⟨t', hlt, ht'_rip, ht'_nd, ht'_w, ht'_in, ht'_pair⟩)
        · have hwu : w ≠ u := fun h => hwnot (h ▸ huv_b.1)
          have hwv : w ≠ v := fun h => hwnot (h ▸ huv_b.2)
          exact Or.inr (Or.inr ⟨w, N, hwin, hwu, hwv, hN_nd, hwN, hN_len, hN_pair, hN_clique⟩)
      · -- `{u, v}` is NOT both in `b`, so it lies in some child `c ∈ cs`
        rw [BagTree.rip_node] at hrip
        rcases hrip with ⟨hrip_cs, hrip_down, hrip_sib⟩
        rw [BagTree.allNodup_node] at hnd
        rcases hnd with ⟨hnd_b, hnd_cs⟩
        rw [BagTree.hasPair_node] at huv
        have hchild_uv : ∃ c ∈ cs, c.HasPair u v := by
          rcases huv with h | h
          · exact absurd h huv_b
          · exact h
        cases cs with
        | nil =>
            rcases hchild_uv with ⟨_, hm, _⟩
            cases hm
        | cons d₁ rest =>
            cases rest with
            | nil =>
                -- Single child `[d₁]`: root `b` is a degree-1 bag!
                have hd1_uv : d₁.HasPair u v := by
                  rcases hchild_uv with ⟨c, hc, hp⟩
                  cases hc with
                  | head => exact hp
                  | tail _ hnil => cases hnil
                by_cases hsub : ∀ x ∈ b, x ∈ d₁.rootBag
                · -- `b ⊆ d₁.rootBag`: delete the redundant root `b`!
                  refine Or.inr (Or.inl ⟨d₁, ?_, hrip_cs d₁ (List.Mem.head _),
                    hnd_cs d₁ (List.Mem.head _), ?_, ?_, ?_⟩)
                  · simp only [BagTree.numNodes, BagTree.numNodes.numNodesList]; omega
                  · intro k hw; rw [BagTree.widthLe_node] at hw; exact hw.2 d₁ (List.Mem.head _)
                  · intro x
                    simp only [BagTree.inTree_node]
                    constructor
                    · intro hx; exact Or.inr ⟨d₁, List.Mem.head _, hx⟩
                    · rintro (hxb | ⟨c, hc, hxc⟩)
                      · exact BagTree.inTree_of_mem_rootBag (hsub x hxb)
                      · cases hc with
                        | head => exact hxc
                        | tail _ hnil => cases hnil
                  · intro x y hxy
                    rw [BagTree.hasPair_node] at hxy
                    rcases hxy with ⟨hxb, hyb⟩ | ⟨c, hc, hxyc⟩
                    · exact BagTree.hasPair_of_mem_rootBag (hsub x hxb) (hsub y hyb)
                    · cases hc with
                      | head => exact hxyc
                      | tail _ hnil => cases hnil
                · -- `∃ w ∈ b, w ∉ d₁.rootBag`: `w` appears ONLY in `b`, avoiding `{u, v}`!
                  have hex : ∃ w ∈ b, w ∉ d₁.rootBag := by
                    apply Classical.byContradiction; intro hall
                    apply hsub; intro x hx
                    apply Classical.byContradiction; intro hnr
                    exact hall ⟨x, hx, hnr⟩
                  rcases hex with ⟨w, hwb, hwnr⟩
                  have hw_not_d1 : ¬ d₁.InTree w :=
                    fun h => hwnr (hrip_down w d₁ (List.Mem.head _) hwb h)
                  have hwu : w ≠ u := fun h => hw_not_d1 (h ▸ BagTree.inTree_of_hasPair_left hd1_uv)
                  have hwv : w ≠ v := fun h => hw_not_d1 (h ▸ BagTree.inTree_of_hasPair_right hd1_uv)
                  let N := removeVert w b
                  refine Or.inr (Or.inr ⟨w, N,
                    (BagTree.inTree_node w b [d₁]).mpr (Or.inl hwb), hwu, hwv,
                    nodup_removeVert w hnd_b, fun h => (mem_removeVert.mp h).2 rfl, ?_, ?_, ?_⟩)
                  · intro k hw
                    rw [BagTree.widthLe_node] at hw
                    have hlt := length_removeVert_lt hwb
                    change (removeVert w b).length ≤ k
                    omega
                  · intro z hwz
                    rw [BagTree.hasPair_node] at hwz
                    rcases hwz with ⟨_, hzb⟩ | ⟨c, hc, hwc⟩
                    · by_cases hzw : z = w
                      · exact Or.inr hzw
                      · exact Or.inl (mem_removeVert.mpr ⟨hzb, hzw⟩)
                    · cases hc with
                      | head => exact absurd (BagTree.inTree_of_hasPair_left hwc) hw_not_d1
                      | tail _ hnil => cases hnil
                  · intro x y hx hy
                    exact (BagTree.hasPair_node x y b [d₁]).mpr
                      (Or.inl ⟨(mem_removeVert.mp hx).1, (mem_removeVert.mp hy).1⟩)
            | cons d₂ rest' =>
                -- At least 2 children `d₁ :: d₂ :: rest'`: pick a child NOT containing `{u, v}`!
                -- We handle `d₁` (if `¬ d₁.HasPair u v`) or `d₂` (if `d₁.HasPair u v`).
                by_cases hd1_uv : d₁.HasPair u v
                · -- `d₁` has `{u, v}`, so work on `d₂` (at index 1)!
                  have hd2_rip := hrip_cs d₂ (List.Mem.tail _ (List.Mem.head _))
                  have hd2_nd := hnd_cs d₂ (List.Mem.tail _ (List.Mem.head _))
                  rcases peel_or_simplicial d₂ hd2_rip hd2_nd with
                    ⟨cb, hceq⟩ | ⟨d₂', hlt, hd2'_root, hd2'_rip, hd2'_nd, hd2'_w, hd2'_in, hd2'_pair⟩ |
                    ⟨w, N, hwin, hwnot, hN_nd, hwN, hN_len, hN_pair, hN_clique⟩
                  · subst hceq
                    by_cases hsub : ∀ x ∈ cb, x ∈ b
                    · -- Delete redundant leaf `d₂ = .node cb []`
                      refine Or.inr (Or.inl ⟨.node b (d₁ :: rest'), ?_, ?_, ?_, ?_, ?_, ?_⟩)
                      · simp only [BagTree.numNodes, BagTree.numNodes.numNodesList]; omega
                      · rw [BagTree.rip_node]
                        refine ⟨?_, ?_, ?_⟩
                        · intro c hc
                          cases hc with
                          | head => exact hrip_cs d₁ (List.Mem.head _)
                          | tail _ hm => exact hrip_cs c (List.Mem.tail _ (List.Mem.tail _ hm))
                        · intro x c hc hx hxc
                          cases hc with
                          | head => exact hrip_down x d₁ (List.Mem.head _) hx hxc
                          | tail _ hm => exact hrip_down x c (List.Mem.tail _ (List.Mem.tail _ hm)) hx hxc
                        · intro x i j hij hi hj
                          let lift : Fin (d₁ :: rest').length → Fin (d₁ :: .node cb [] :: rest').length :=
                            fun idx => idx.cases ⟨0, Nat.zero_lt_succ _⟩ (fun k => k.succ.succ)
                          have hlift_inj : ∀ i j, lift i = lift j → i = j := by
                            intro i j h
                            cases i using Fin.cases <;> cases j using Fin.cases
                            · rfl
                            · exfalso; have := congrArg Fin.val h; simp [lift] at this
                            · exfalso; have := congrArg Fin.val h; simp [lift] at this
                            · have := congrArg Fin.val h; simp [lift] at this; exact Fin.ext (by simp [this])
                          have hlift_get : ∀ idx : Fin (d₁ :: rest').length,
                              (d₁ :: .node cb [] :: rest')[lift idx] = (d₁ :: rest')[idx] := by
                            intro idx; cases idx using Fin.cases <;> rfl
                          exact hrip_sib x (lift i) (lift j) (fun h => hij (hlift_inj i j h))
                            (by rw [hlift_get]; exact hi) (by rw [hlift_get]; exact hj)
                      · rw [BagTree.allNodup_node]
                        refine ⟨hnd_b, fun c hc => ?_⟩
                        cases hc with
                        | head => exact hnd_cs d₁ (List.Mem.head _)
                        | tail _ hm => exact hnd_cs c (List.Mem.tail _ (List.Mem.tail _ hm))
                      · intro k hw
                        rw [BagTree.widthLe_node] at hw ⊢
                        refine ⟨hw.1, fun c hc => ?_⟩
                        cases hc with
                        | head => exact hw.2 d₁ (List.Mem.head _)
                        | tail _ hm => exact hw.2 c (List.Mem.tail _ (List.Mem.tail _ hm))
                      · intro x
                        simp only [BagTree.inTree_node]
                        constructor
                        · rintro (hxb | ⟨c, hc, hxc⟩)
                          · exact Or.inl hxb
                          · cases hc with
                            | head => exact Or.inr ⟨d₁, List.Mem.head _, hxc⟩
                            | tail _ hm => exact Or.inr ⟨c, List.Mem.tail _ (List.Mem.tail _ hm), hxc⟩
                        · rintro (hxb | ⟨c, hc, hxc⟩)
                          · exact Or.inl hxb
                          · cases hc with
                            | head => exact Or.inr ⟨d₁, List.Mem.head _, hxc⟩
                            | tail _ hm =>
                                cases hm with
                                | head =>
                                    rw [BagTree.inTree_node] at hxc
                                    rcases hxc with hxcb | ⟨_, hnil, _⟩
                                    · exact Or.inl (hsub x hxcb)
                                    · cases hnil
                                | tail _ hm' => exact Or.inr ⟨c, List.Mem.tail _ hm', hxc⟩
                      · intro x y hxy
                        rw [BagTree.hasPair_node] at hxy ⊢
                        rcases hxy with h | ⟨c, hc, hxyc⟩
                        · exact Or.inl h
                        · cases hc with
                          | head => exact Or.inr ⟨d₁, List.Mem.head _, hxyc⟩
                          | tail _ hm =>
                              cases hm with
                              | head =>
                                  rw [BagTree.hasPair_node] at hxyc
                                  rcases hxyc with ⟨hxcb, hycb⟩ | ⟨_, hnil, _⟩
                                  · exact Or.inl ⟨hsub x hxcb, hsub y hycb⟩
                                  · cases hnil
                              | tail _ hm' => exact Or.inr ⟨c, List.Mem.tail _ hm', hxyc⟩
                    · -- `∃ w ∈ cb, w ∉ b`
                      have hex : ∃ w ∈ cb, w ∉ b := by
                        apply Classical.byContradiction; intro hall
                        apply hsub; intro x hx
                        apply Classical.byContradiction; intro hnb
                        exact hall ⟨x, hx, hnb⟩
                      rcases hex with ⟨w, hwcb, hwnb⟩
                      let z0 : Fin (d₁ :: .node cb [] :: rest').length := ⟨0, Nat.zero_lt_succ _⟩
                      let z1 : Fin (d₁ :: .node cb [] :: rest').length := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
                      have hw_in_z1 : (d₁ :: .node cb [] :: rest')[z1].InTree w :=
                        (BagTree.inTree_node w cb []).mpr (Or.inl hwcb)
                      have hw_not_d1 : ¬ d₁.InTree w := fun h =>
                        hwnb (hrip_sib w z0 z1 (fun h' => by have := congrArg Fin.val h'; simp [z0, z1] at this) h hw_in_z1)
                      have hwu : w ≠ u := fun h => hw_not_d1 (h ▸ BagTree.inTree_of_hasPair_left hd1_uv)
                      have hwv : w ≠ v := fun h => hw_not_d1 (h ▸ BagTree.inTree_of_hasPair_right hd1_uv)
                      let N := removeVert w cb
                      have hcb_nd : cb.Nodup := ((BagTree.allNodup_node cb []).mp hd2_nd).1
                      refine Or.inr (Or.inr ⟨w, N,
                        (BagTree.inTree_node w b _).mpr (Or.inr ⟨.node cb [], List.Mem.tail _ (List.Mem.head _), hw_in_z1⟩),
                        hwu, hwv, nodup_removeVert w hcb_nd, fun h => (mem_removeVert.mp h).2 rfl, ?_, ?_, ?_⟩)
                      · intro k hw
                        rw [BagTree.widthLe_node] at hw
                        have hcb_w : cb.length ≤ k + 1 :=
                          ((BagTree.widthLe_node k cb []).mp (hw.2 (.node cb []) (List.Mem.tail _ (List.Mem.head _)))).1
                        have hlt := length_removeVert_lt hwcb
                        change (removeVert w cb).length ≤ k
                        omega
                      · intro z hwz
                        rw [BagTree.hasPair_node] at hwz
                        rcases hwz with ⟨hwb, _⟩ | ⟨c, hc, hwc⟩
                        · exact absurd hwb hwnb
                        · cases hc with
                          | head => exact absurd (BagTree.inTree_of_hasPair_left hwc) hw_not_d1
                          | tail _ hm =>
                              cases hm with
                              | head =>
                                  rw [BagTree.hasPair_node] at hwc
                                  rcases hwc with ⟨_, hzcb⟩ | ⟨_, hnil, _⟩
                                  · by_cases hzw : z = w
                                    · exact Or.inr hzw
                                    · exact Or.inl (mem_removeVert.mpr ⟨hzcb, hzw⟩)
                                  · cases hnil
                              | tail _ hm' =>
                                  rcases BagTree.mem_iff_exists_fin.mp hm' with ⟨j, hj⟩
                                  have hj_in : (d₁ :: .node cb [] :: rest')[j.succ.succ].InTree w := by
                                    change rest'[j].InTree w; rw [hj]; exact BagTree.inTree_of_hasPair_left hwc
                                  exact absurd (hrip_sib w z1 j.succ.succ (by intro h; have := congrArg Fin.val h; simp [z1] at this)
                                    hw_in_z1 hj_in) hwnb
                      · intro x y hx hy
                        exact (BagTree.hasPair_node x y b _).mpr
                          (Or.inr ⟨.node cb [], List.Mem.tail _ (List.Mem.head _),
                            (BagTree.hasPair_node x y cb []).mpr (Or.inl ⟨(mem_removeVert.mp hx).1, (mem_removeVert.mp hy).1⟩)⟩)
                  · -- `d₂` peeled to `d₂'`
                    refine Or.inr (Or.inl ⟨.node b (d₁ :: d₂' :: rest'), ?_, ?_, ?_, ?_, ?_, ?_⟩)
                    · simp only [BagTree.numNodes, BagTree.numNodes.numNodesList]; omega
                    · rw [BagTree.rip_node]
                      refine ⟨?_, ?_, ?_⟩
                      · intro c hc
                        cases hc with
                        | head => exact hrip_cs d₁ (List.Mem.head _)
                        | tail _ hm =>
                            cases hm with
                            | head => exact hd2'_rip
                            | tail _ hm' => exact hrip_cs c (List.Mem.tail _ (List.Mem.tail _ hm'))
                      · intro x c hc hx hxc
                        cases hc with
                        | head => exact hrip_down x d₁ (List.Mem.head _) hx hxc
                        | tail _ hm =>
                            cases hm with
                            | head => rw [hd2'_root]; exact hrip_down x d₂ (List.Mem.tail _ (List.Mem.head _)) hx ((hd2'_in x).mp hxc)
                            | tail _ hm' => exact hrip_down x c (List.Mem.tail _ (List.Mem.tail _ hm')) hx hxc
                      · intro x i j hij hi hj
                        let castIdx : Fin (d₁ :: d₂' :: rest').length → Fin (d₁ :: d₂ :: rest').length :=
                          fun idx => ⟨idx.val, by simp⟩
                        have hconv : ∀ (idx : Fin (d₁ :: d₂' :: rest').length),
                            (d₁ :: d₂' :: rest')[idx].InTree x →
                            (d₁ :: d₂ :: rest')[castIdx idx].InTree x := by
                          intro idx hidx
                          cases idx using Fin.cases with
                          | zero => exact hidx
                          | succ idx' =>
                              cases idx' using Fin.cases with
                              | zero => exact (hd2'_in x).mp hidx
                              | succ idx'' => exact hidx
                        exact hrip_sib x (castIdx i) (castIdx j)
                          (fun h => hij (Fin.ext (congrArg Fin.val h))) (hconv i hi) (hconv j hj)
                    · rw [BagTree.allNodup_node]
                      refine ⟨hnd_b, fun c hc => ?_⟩
                      cases hc with
                      | head => exact hnd_cs d₁ (List.Mem.head _)
                      | tail _ hm =>
                          cases hm with
                          | head => exact hd2'_nd
                          | tail _ hm' => exact hnd_cs c (List.Mem.tail _ (List.Mem.tail _ hm'))
                    · intro k hw
                      rw [BagTree.widthLe_node] at hw ⊢
                      refine ⟨hw.1, fun c hc => ?_⟩
                      cases hc with
                      | head => exact hw.2 d₁ (List.Mem.head _)
                      | tail _ hm =>
                          cases hm with
                          | head => exact hd2'_w k (hw.2 d₂ (List.Mem.tail _ (List.Mem.head _)))
                          | tail _ hm' => exact hw.2 c (List.Mem.tail _ (List.Mem.tail _ hm'))
                    · intro x
                      simp only [BagTree.inTree_node]
                      constructor
                      · rintro (hxb | ⟨c, hc, hxc⟩)
                        · exact Or.inl hxb
                        · cases hc with
                          | head => exact Or.inr ⟨d₁, List.Mem.head _, hxc⟩
                          | tail _ hm =>
                              cases hm with
                              | head => exact Or.inr ⟨d₂, List.Mem.tail _ (List.Mem.head _), (hd2'_in x).mp hxc⟩
                              | tail _ hm' => exact Or.inr ⟨c, List.Mem.tail _ (List.Mem.tail _ hm'), hxc⟩
                      · rintro (hxb | ⟨c, hc, hxc⟩)
                        · exact Or.inl hxb
                        · cases hc with
                          | head => exact Or.inr ⟨d₁, List.Mem.head _, hxc⟩
                          | tail _ hm =>
                              cases hm with
                              | head => exact Or.inr ⟨d₂', List.Mem.tail _ (List.Mem.head _), (hd2'_in x).mpr hxc⟩
                              | tail _ hm' => exact Or.inr ⟨c, List.Mem.tail _ (List.Mem.tail _ hm'), hxc⟩
                    · intro x y hxy
                      rw [BagTree.hasPair_node] at hxy ⊢
                      rcases hxy with h | ⟨c, hc, hxyc⟩
                      · exact Or.inl h
                      · cases hc with
                        | head => exact Or.inr ⟨d₁, List.Mem.head _, hxyc⟩
                        | tail _ hm =>
                            cases hm with
                            | head => exact Or.inr ⟨d₂', List.Mem.tail _ (List.Mem.head _), hd2'_pair x y hxyc⟩
                            | tail _ hm' => exact Or.inr ⟨c, List.Mem.tail _ (List.Mem.tail _ hm'), hxyc⟩
                  · -- Simplicial vertex `w` in `d₂` with `w ∉ d₂.rootBag`
                    have hwnb : w ∉ b := fun hwb => hwnot (hrip_down w d₂ (List.Mem.tail _ (List.Mem.head _)) hwb hwin)
                    let z0 : Fin (d₁ :: d₂ :: rest').length := ⟨0, Nat.zero_lt_succ _⟩
                    let z1 : Fin (d₁ :: d₂ :: rest').length := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
                    have hw_not_d1 : ¬ d₁.InTree w := fun h =>
                      hwnb (hrip_sib w z0 z1 (fun h' => by have := congrArg Fin.val h'; simp [z0, z1] at this) h hwin)
                    have hwu : w ≠ u := fun h => hw_not_d1 (h ▸ BagTree.inTree_of_hasPair_left hd1_uv)
                    have hwv : w ≠ v := fun h => hw_not_d1 (h ▸ BagTree.inTree_of_hasPair_right hd1_uv)
                    refine Or.inr (Or.inr ⟨w, N,
                      (BagTree.inTree_node w b _).mpr (Or.inr ⟨d₂, List.Mem.tail _ (List.Mem.head _), hwin⟩),
                      hwu, hwv, hN_nd, hwN, ?_, ?_, ?_⟩)
                    · intro k hw; rw [BagTree.widthLe_node] at hw; exact hN_len k (hw.2 d₂ (List.Mem.tail _ (List.Mem.head _)))
                    · intro z hwz
                      rw [BagTree.hasPair_node] at hwz
                      rcases hwz with ⟨hwb, _⟩ | ⟨c, hc, hwc⟩
                      · exact absurd hwb hwnb
                      · cases hc with
                        | head => exact absurd (BagTree.inTree_of_hasPair_left hwc) hw_not_d1
                        | tail _ hm =>
                            cases hm with
                            | head => exact hN_pair z hwc
                            | tail _ hm' =>
                                rcases BagTree.mem_iff_exists_fin.mp hm' with ⟨j, hj⟩
                                have hj_in : (d₁ :: d₂ :: rest')[j.succ.succ].InTree w := by
                                  change rest'[j].InTree w; rw [hj]; exact BagTree.inTree_of_hasPair_left hwc
                                exact absurd (hrip_sib w z1 j.succ.succ (by intro h; have := congrArg Fin.val h; simp [z1] at this)
                                  hwin hj_in) hwnb
                    · intro x y hx hy
                      exact (BagTree.hasPair_node x y b _).mpr
                        (Or.inr ⟨d₂, List.Mem.tail _ (List.Mem.head _), hN_clique x y hx hy⟩)
                · -- `¬ d₁.HasPair u v`: so `{u, v}` is in some child `c ∈ d₂ :: rest'`; work on `d₁` (at index 0)!
                  have hother_uv : ∃ c ∈ d₂ :: rest', c.HasPair u v := by
                    rcases hchild_uv with ⟨c, hc, hp⟩
                    cases hc with
                    | head => exact absurd hp hd1_uv
                    | tail _ hm => exact ⟨c, hm, hp⟩
                  rcases hother_uv with ⟨c_uv, hc_uv_mem, hc_uv_hp⟩
                  rcases BagTree.mem_iff_exists_fin.mp hc_uv_mem with ⟨j_uv, hj_uv⟩
                  have hd1_rip := hrip_cs d₁ (List.Mem.head _)
                  have hd1_nd := hnd_cs d₁ (List.Mem.head _)
                  rcases peel_or_simplicial d₁ hd1_rip hd1_nd with
                    ⟨cb, hceq⟩ | ⟨d₁', hlt, hd1'_root, hd1'_rip, hd1'_nd, hd1'_w, hd1'_in, hd1'_pair⟩ |
                    ⟨w, N, hwin, hwnot, hN_nd, hwN, hN_len, hN_pair, hN_clique⟩
                  · subst hceq
                    by_cases hsub : ∀ x ∈ cb, x ∈ b
                    · -- Delete redundant leaf `d₁ = .node cb []`
                      refine Or.inr (Or.inl ⟨.node b (d₂ :: rest'), ?_, ?_, ?_, ?_, ?_, ?_⟩)
                      · simp only [BagTree.numNodes, BagTree.numNodes.numNodesList]; omega
                      · rw [BagTree.rip_node]
                        exact ⟨fun c hc => hrip_cs c (List.Mem.tail _ hc),
                          fun x c hc hx hxc => hrip_down x c (List.Mem.tail _ hc) hx hxc,
                          fun x i j hij hi hj => hrip_sib x i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)) hi hj⟩
                      · rw [BagTree.allNodup_node]
                        exact ⟨hnd_b, fun c hc => hnd_cs c (List.Mem.tail _ hc)⟩
                      · intro k hw
                        rw [BagTree.widthLe_node] at hw ⊢
                        exact ⟨hw.1, fun c hc => hw.2 c (List.Mem.tail _ hc)⟩
                      · intro x
                        simp only [BagTree.inTree_node]
                        constructor
                        · rintro (hxb | ⟨c, hc, hxc⟩)
                          · exact Or.inl hxb
                          · exact Or.inr ⟨c, List.Mem.tail _ hc, hxc⟩
                        · rintro (hxb | ⟨c, hc, hxc⟩)
                          · exact Or.inl hxb
                          · cases hc with
                            | head =>
                                rw [BagTree.inTree_node] at hxc
                                rcases hxc with hxcb | ⟨_, hnil, _⟩
                                · exact Or.inl (hsub x hxcb)
                                · cases hnil
                            | tail _ hm => exact Or.inr ⟨c, hm, hxc⟩
                      · intro x y hxy
                        rw [BagTree.hasPair_node] at hxy ⊢
                        rcases hxy with h | ⟨c, hc, hxyc⟩
                        · exact Or.inl h
                        · cases hc with
                          | head =>
                              rw [BagTree.hasPair_node] at hxyc
                              rcases hxyc with ⟨hxcb, hycb⟩ | ⟨_, hnil, _⟩
                              · exact Or.inl ⟨hsub x hxcb, hsub y hycb⟩
                              · cases hnil
                          | tail _ hm => exact Or.inr ⟨c, hm, hxyc⟩
                    · -- `∃ w ∈ cb, w ∉ b`
                      have hex : ∃ w ∈ cb, w ∉ b := by
                        apply Classical.byContradiction; intro hall
                        apply hsub; intro x hx
                        apply Classical.byContradiction; intro hnb
                        exact hall ⟨x, hx, hnb⟩
                      rcases hex with ⟨w, hwcb, hwnb⟩
                      let z0 : Fin (BagTree.node cb [] :: d₂ :: rest').length := ⟨0, Nat.zero_lt_succ _⟩
                      have hw_in_z0 : (BagTree.node cb [] :: d₂ :: rest')[z0].InTree w :=
                        (BagTree.inTree_node w cb []).mpr (Or.inl hwcb)
                      have hw_not_cuv : ¬ c_uv.InTree w := fun h => by
                        have hj_in : (BagTree.node cb [] :: d₂ :: rest')[j_uv.succ].InTree w := by
                          change (d₂ :: rest')[j_uv].InTree w; rw [hj_uv]; exact h
                        exact hwnb (hrip_sib w z0 j_uv.succ (Fin.succ_ne_zero j_uv).symm hw_in_z0 hj_in)
                      have hwu : w ≠ u := fun h => hw_not_cuv (h ▸ BagTree.inTree_of_hasPair_left hc_uv_hp)
                      have hwv : w ≠ v := fun h => hw_not_cuv (h ▸ BagTree.inTree_of_hasPair_right hc_uv_hp)
                      let N := removeVert w cb
                      have hcb_nd : cb.Nodup := ((BagTree.allNodup_node cb []).mp hd1_nd).1
                      refine Or.inr (Or.inr ⟨w, N,
                        (BagTree.inTree_node w b _).mpr (Or.inr ⟨.node cb [], List.Mem.head _, hw_in_z0⟩),
                        hwu, hwv, nodup_removeVert w hcb_nd, fun h => (mem_removeVert.mp h).2 rfl, ?_, ?_, ?_⟩)
                      · intro k hw
                        rw [BagTree.widthLe_node] at hw
                        have hcb_w : cb.length ≤ k + 1 :=
                          ((BagTree.widthLe_node k cb []).mp (hw.2 (.node cb []) (List.Mem.head _))).1
                        have hlt := length_removeVert_lt hwcb
                        change (removeVert w cb).length ≤ k
                        omega
                      · intro z hwz
                        rw [BagTree.hasPair_node] at hwz
                        rcases hwz with ⟨hwb, _⟩ | ⟨c, hc, hwc⟩
                        · exact absurd hwb hwnb
                        · cases hc with
                          | head =>
                              rw [BagTree.hasPair_node] at hwc
                              rcases hwc with ⟨_, hzcb⟩ | ⟨_, hnil, _⟩
                              · by_cases hzw : z = w
                                · exact Or.inr hzw
                                · exact Or.inl (mem_removeVert.mpr ⟨hzcb, hzw⟩)
                              · cases hnil
                          | tail _ hm =>
                              rcases BagTree.mem_iff_exists_fin.mp hm with ⟨j, hj⟩
                              have hj_in : (BagTree.node cb [] :: d₂ :: rest')[j.succ].InTree w := by
                                change (d₂ :: rest')[j].InTree w; rw [hj]; exact BagTree.inTree_of_hasPair_left hwc
                              exact absurd (hrip_sib w z0 j.succ (Fin.succ_ne_zero j).symm hw_in_z0 hj_in) hwnb
                      · intro x y hx hy
                        exact (BagTree.hasPair_node x y b _).mpr
                          (Or.inr ⟨.node cb [], List.Mem.head _,
                            (BagTree.hasPair_node x y cb []).mpr (Or.inl ⟨(mem_removeVert.mp hx).1, (mem_removeVert.mp hy).1⟩)⟩)
                  · -- `d₁` peeled to `d₁'`
                    refine Or.inr (Or.inl ⟨.node b (d₁' :: d₂ :: rest'), ?_, ?_, ?_, ?_, ?_, ?_⟩)
                    · simp only [BagTree.numNodes, BagTree.numNodes.numNodesList]; omega
                    · rw [BagTree.rip_node]
                      refine ⟨?_, ?_, ?_⟩
                      · intro c hc
                        cases hc with
                        | head => exact hd1'_rip
                        | tail _ hm => exact hrip_cs c (List.Mem.tail _ hm)
                      · intro x c hc hx hxc
                        cases hc with
                        | head => rw [hd1'_root]; exact hrip_down x d₁ (List.Mem.head _) hx ((hd1'_in x).mp hxc)
                        | tail _ hm => exact hrip_down x c (List.Mem.tail _ hm) hx hxc
                      · intro x i j hij hi hj
                        let castIdx : Fin (d₁' :: d₂ :: rest').length → Fin (d₁ :: d₂ :: rest').length :=
                          fun idx => ⟨idx.val, by simp⟩
                        have hconv : ∀ (idx : Fin (d₁' :: d₂ :: rest').length),
                            (d₁' :: d₂ :: rest')[idx].InTree x →
                            (d₁ :: d₂ :: rest')[castIdx idx].InTree x := by
                          intro idx hidx
                          cases idx using Fin.cases with
                          | zero => exact (hd1'_in x).mp hidx
                          | succ idx' => exact hidx
                        exact hrip_sib x (castIdx i) (castIdx j)
                          (fun h => hij (Fin.ext (congrArg Fin.val h))) (hconv i hi) (hconv j hj)
                    · rw [BagTree.allNodup_node]
                      refine ⟨hnd_b, fun c hc => ?_⟩
                      cases hc with
                      | head => exact hd1'_nd
                      | tail _ hm => exact hnd_cs c (List.Mem.tail _ hm)
                    · intro k hw
                      rw [BagTree.widthLe_node] at hw ⊢
                      refine ⟨hw.1, fun c hc => ?_⟩
                      cases hc with
                      | head => exact hd1'_w k (hw.2 d₁ (List.Mem.head _))
                      | tail _ hm => exact hw.2 c (List.Mem.tail _ hm)
                    · intro x
                      simp only [BagTree.inTree_node]
                      constructor
                      · rintro (hxb | ⟨c, hc, hxc⟩)
                        · exact Or.inl hxb
                        · cases hc with
                          | head => exact Or.inr ⟨d₁, List.Mem.head _, (hd1'_in x).mp hxc⟩
                          | tail _ hm => exact Or.inr ⟨c, List.Mem.tail _ hm, hxc⟩
                      · rintro (hxb | ⟨c, hc, hxc⟩)
                        · exact Or.inl hxb
                        · cases hc with
                          | head => exact Or.inr ⟨d₁', List.Mem.head _, (hd1'_in x).mpr hxc⟩
                          | tail _ hm => exact Or.inr ⟨c, List.Mem.tail _ hm, hxc⟩
                    · intro x y hxy
                      rw [BagTree.hasPair_node] at hxy ⊢
                      rcases hxy with h | ⟨c, hc, hxyc⟩
                      · exact Or.inl h
                      · cases hc with
                        | head => exact Or.inr ⟨d₁', List.Mem.head _, hd1'_pair x y hxyc⟩
                        | tail _ hm => exact Or.inr ⟨c, List.Mem.tail _ hm, hxyc⟩
                  · -- Simplicial vertex `w` in `d₁` with `w ∉ d₁.rootBag`
                    have hwnb : w ∉ b := fun hwb => hwnot (hrip_down w d₁ (List.Mem.head _) hwb hwin)
                    let z0 : Fin (d₁ :: d₂ :: rest').length := ⟨0, Nat.zero_lt_succ _⟩
                    have hw_not_cuv : ¬ c_uv.InTree w := fun h => by
                      have hj_in : (d₁ :: d₂ :: rest')[j_uv.succ].InTree w := by
                        change (d₂ :: rest')[j_uv].InTree w; rw [hj_uv]; exact h
                      exact hwnb (hrip_sib w z0 j_uv.succ (Fin.succ_ne_zero j_uv).symm hwin hj_in)
                    have hwu : w ≠ u := fun h => hw_not_cuv (h ▸ BagTree.inTree_of_hasPair_left hc_uv_hp)
                    have hwv : w ≠ v := fun h => hw_not_cuv (h ▸ BagTree.inTree_of_hasPair_right hc_uv_hp)
                    refine Or.inr (Or.inr ⟨w, N,
                      (BagTree.inTree_node w b _).mpr (Or.inr ⟨d₁, List.Mem.head _, hwin⟩),
                      hwu, hwv, hN_nd, hwN, ?_, ?_, ?_⟩)
                    · intro k hw; rw [BagTree.widthLe_node] at hw; exact hN_len k (hw.2 d₁ (List.Mem.head _))
                    · intro z hwz
                      rw [BagTree.hasPair_node] at hwz
                      rcases hwz with ⟨hwb, _⟩ | ⟨c, hc, hwc⟩
                      · exact absurd hwb hwnb
                      · cases hc with
                        | head => exact hN_pair z hwc
                        | tail _ hm =>
                            rcases BagTree.mem_iff_exists_fin.mp hm with ⟨j, hj⟩
                            have hj_in : (d₁ :: d₂ :: rest')[j.succ].InTree w := by
                              change (d₂ :: rest')[j].InTree w; rw [hj]; exact BagTree.inTree_of_hasPair_left hwc
                            exact absurd (hrip_sib w z0 j.succ (Fin.succ_ne_zero j).symm hwin hj_in) hwnb
                    · intro x y hx hy
                      exact (BagTree.hasPair_node x y b _).mpr
                        (Or.inr ⟨d₁, List.Mem.head _, hN_clique x y hx hy⟩)

/-- From any tree decomposition of `G` (on `Fin (m + 3)`) of width `≤ k` with `G.adj u v`,
    there exists a vertex `w` avoiding BOTH `u` and `v` and a duplicate-free list `N` of size `≤ k`
    covering all `G`-neighbors of `w`, such that `elimVertexClique G hn w N` still has `tw ≤ k`. -/
private theorem exists_elim_step_avoiding_pair {m k : Nat} (G : FinGraph) (hn : G.n = m + 3)
    (u v : Fin (m + 3)) (huv : G.adj (hn ▸ u) (hn ▸ v))
    (td : TreeDecomposition G.toSimpleGraph) (hw : td.tree.WidthLe k) :
    ∃ (w : Fin (m + 3)) (N : List (Fin (m + 3))),
      w ≠ u ∧ w ≠ v ∧
      N.Nodup ∧ N.length ≤ k ∧ w ∉ N ∧
      (∀ x : Fin (m + 3), G.adj (hn ▸ w) (hn ▸ x) → x ∈ N) ∧
      HasTreewidthLe (elimVertexClique G hn w N).toSimpleGraph k := by
  rcases G with ⟨n, adj, symm, loopless⟩
  simp only at hn huv
  subst hn
  suffices hmain : ∀ (M : Nat) (td : TreeDecomposition (FinGraph.mk (m + 3) adj symm loopless).toSimpleGraph),
      td.tree.numNodes ≤ M → td.tree.WidthLe k →
      ∃ (w : Fin (m + 3)) (N : List (Fin (m + 3))),
        w ≠ u ∧ w ≠ v ∧
        N.Nodup ∧ N.length ≤ k ∧ w ∉ N ∧
        (∀ x : Fin (m + 3), adj w x → x ∈ N) ∧
        HasTreewidthLe (elimVertexClique (FinGraph.mk (m + 3) adj symm loopless) rfl w N).toSimpleGraph k by
    exact hmain td.tree.numNodes td (Nat.le_refl _) hw
  intro M
  induction M with
  | zero =>
      intro td hle _
      exact absurd hle (Nat.not_le_of_gt (BagTree.numNodes_pos td.tree))
  | succ M ih =>
      intro td hle hw
      rcases peel_or_simplicial_avoiding_pair u v td.tree td.rip td.allNodup (td.coverEdge u v huv) with
        ⟨b, hbeq⟩ | ⟨t', hlt, ht'_rip, ht'_nd, ht'_w, ht'_in, ht'_pair⟩ |
        ⟨w, N, _, hwu, hwv, hN_nd, hwN, hN_len, hN_pair, hN_clique⟩
      · -- Single bag `.node b []`: since `m + 3 ≥ 3`, pick a vertex `w ∉ {u, v}`
        have hex_w : ∃ w : Fin (m + 3), w ≠ u ∧ w ≠ v := by
          let v0 : Fin (m + 3) := ⟨0, by omega⟩
          let v1 : Fin (m + 3) := ⟨1, by omega⟩
          let v2 : Fin (m + 3) := ⟨2, by omega⟩
          by_cases h0u : v0 = u
          · by_cases h1v : v1 = v
            · exact ⟨v2, fun h => by have := congrArg Fin.val (h.trans h0u.symm); simp [v0, v2] at this,
                         fun h => by have := congrArg Fin.val (h.trans h1v.symm); simp [v1, v2] at this⟩
            · exact ⟨v1, fun h => by have := congrArg Fin.val (h.trans h0u.symm); simp [v0, v1] at this, h1v⟩
          · by_cases h0v : v0 = v
            · by_cases h1u : v1 = u
              · exact ⟨v2, fun h => by have := congrArg Fin.val (h.trans h1u.symm); simp [v1, v2] at this,
                           fun h => by have := congrArg Fin.val (h.trans h0v.symm); simp [v0, v2] at this⟩
              · exact ⟨v1, h1u, fun h => by have := congrArg Fin.val (h.trans h0v.symm); simp [v0, v1] at this⟩
            · exact ⟨v0, h0u, h0v⟩
        rcases hex_w with ⟨w, hwu, hwv⟩
        have hw_b : w ∈ b := by
          have := td.coverVert w
          rw [hbeq, BagTree.inTree_node] at this
          rcases this with h | ⟨_, hnil, _⟩
          · exact h
          · cases hnil
        have hb_nd : b.Nodup := by
          have hnd := td.allNodup
          rw [hbeq, BagTree.allNodup_node] at hnd
          exact hnd.1
        have hb_w : b.length ≤ k + 1 := by
          rw [hbeq, BagTree.widthLe_node] at hw
          exact hw.1
        let N := removeVert w b
        have hN_nd : N.Nodup := nodup_removeVert w hb_nd
        have hwN : w ∉ N := fun h => (mem_removeVert.mp h).2 rfl
        have hN_len : N.length ≤ k := by
          have := length_removeVert_lt hw_b
          change (removeVert w b).length ≤ k
          omega
        have hnb : ∀ x : Fin (m + 3), adj w x → x ∈ N := by
          intro x hwx
          have hx_b : x ∈ b := by
            have := td.coverVert x
            rw [hbeq, BagTree.inTree_node] at this
            rcases this with h | ⟨_, hnil, _⟩
            · exact h
            · cases hnil
          exact mem_removeVert.mpr ⟨hx_b, fun h => loopless (h ▸ hwx)⟩
        let b' : List (Fin (m + 2)) := N.attach.map (fun ⟨x, hx⟩ => unskipIdx w x (fun h => hwN (h ▸ hx)))
        have hb'_mem : ∀ i : Fin (m + 2), i ∈ b' := by
          intro i
          have hsi_b : skipIdx w i ∈ b := by
            have := td.coverVert (skipIdx w i)
            rw [hbeq, BagTree.inTree_node] at this
            rcases this with h | ⟨_, hnil, _⟩
            · exact h
            · cases hnil
          have hsi_N : skipIdx w i ∈ N := mem_removeVert.mpr ⟨hsi_b, skipIdx_ne w i⟩
          exact List.mem_map.mpr ⟨⟨skipIdx w i, hsi_N⟩, List.mem_attach _ _, unskipIdx_skipIdx w i⟩
        have hb'_nd : b'.Nodup := by
          refine BagTree.nodup_map_inj _ ?_ (nodup_attach_of_nodup hN_nd)
          intro ⟨x, _⟩ ⟨y, _⟩ hxy
          have := congrArg (skipIdx w) hxy
          rw [skipIdx_unskipIdx, skipIdx_unskipIdx] at this
          exact Subtype.ext this
        have hb'_len : b'.length ≤ k + 1 := by
          have : b'.length = N.length := by simp [b']
          omega
        refine ⟨w, N, hwu, hwv, hN_nd, hN_len, hwN, hnb, ?_⟩
        refine ⟨⟨.node b' [],
          (BagTree.allNodup_node b' []).mpr ⟨hb'_nd, fun _ h => (by cases h)⟩,
          (BagTree.rip_node b' []).mpr ⟨fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ i => Fin.elim0 i⟩,
          fun i => (BagTree.inTree_node i b' []).mpr (Or.inl (hb'_mem i)),
          fun i j _ => (BagTree.hasPair_node i j b' []).mpr (Or.inl ⟨hb'_mem i, hb'_mem j⟩)⟩,
          (BagTree.widthLe_node k b' []).mpr ⟨hb'_len, fun _ h => (by cases h)⟩⟩
      · -- Peeling reduced `numNodes` strictly
        let td' : TreeDecomposition (FinGraph.mk (m + 3) adj symm loopless).toSimpleGraph :=
          ⟨t', ht'_nd, ht'_rip, fun x => (ht'_in x).mpr (td.coverVert x),
           fun x y hxy => ht'_pair x y (td.coverEdge x y hxy)⟩
        exact ih td' (by change t'.numNodes ≤ M; omega) (ht'_w k hw)
      · -- Simplicial vertex `w ∉ {u, v}`
        have hnb : ∀ x : Fin (m + 3), adj w x → x ∈ N := by
          intro x hwx
          rcases hN_pair x (td.coverEdge w x hwx) with hm | rfl
          · exact hm
          · exact absurd hwx loopless
        let f : List (Fin (m + 3)) → List (Fin (m + 2)) := fun bag =>
          (removeVert w bag).attach.map (fun ⟨x, hx⟩ => unskipIdx w x (mem_removeVert.mp hx).2)
        have hf_mem : ∀ (bag : List (Fin (m + 3))) (i : Fin (m + 2)),
            i ∈ f bag ↔ skipIdx w i ∈ bag := by
          intro bag i
          simp only [f, List.mem_map, List.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [skipIdx_unskipIdx]
            exact (mem_removeVert.mp hx).1
          · intro hmem
            exact ⟨skipIdx w i, mem_removeVert.mpr ⟨hmem, skipIdx_ne w i⟩, unskipIdx_skipIdx w i⟩
        have hf_nd : ∀ bag, bag.Nodup → (f bag).Nodup := by
          intro bag hnd
          refine BagTree.nodup_map_inj _ ?_ (nodup_attach_of_nodup (nodup_removeVert w hnd))
          intro ⟨x, _⟩ ⟨y, _⟩ hxy
          have := congrArg (skipIdx w) hxy
          rw [skipIdx_unskipIdx, skipIdx_unskipIdx] at this
          exact Subtype.ext this
        have hf_len : ∀ bag, bag.length ≤ k + 1 → (f bag).length ≤ k + 1 := by
          intro bag hlen
          have h1 : (f bag).length = (removeVert w bag).length := by simp [f]
          have h2 := length_removeVert_le w bag
          omega
        have hin_f : ∀ (t : BagTree (Fin (m + 3))) (i : Fin (m + 2)),
            (t.mapBags f).InTree i ↔ t.InTree (skipIdx w i) := by
          intro t i
          induction t using BagTree.ind with
          | node bg cs ih_t =>
              simp only [BagTree.mapBags_node, BagTree.inTree_node, hf_mem]
              constructor
              · rintro (h | ⟨c', hc', hinc'⟩)
                · exact Or.inl h
                · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
                  exact Or.inr ⟨c, hc, (ih_t c hc).mp hinc'⟩
              · rintro (h | ⟨c, hc, hinc⟩)
                · exact Or.inl h
                · exact Or.inr ⟨c.mapBags f, List.mem_map.mpr ⟨c, hc, rfl⟩, (ih_t c hc).mpr hinc⟩
        have hrip_f : ∀ (t : BagTree (Fin (m + 3))), t.RIP → (t.mapBags f).RIP := by
          intro t
          induction t using BagTree.ind with
          | node bg cs ih_t =>
              intro hrip
              rw [BagTree.rip_node] at hrip
              rcases hrip with ⟨hrip_cs, hrip_down, hrip_sib⟩
              rw [BagTree.mapBags_node, BagTree.rip_node]
              refine ⟨?_, ?_, ?_⟩
              · intro c' hc'
                rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
                exact ih_t c hc (hrip_cs c hc)
              · intro i c' hc' hib hic'
                rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
                rw [BagTree.mapBags_rootBag, hf_mem]
                exact hrip_down (skipIdx w i) c hc ((hf_mem bg i).mp hib) ((hin_f c i).mp hic')
              · intro i a b hab ha hb
                have ha' : (cs[a.val]'(by simpa using a.isLt)).mapBags f = (cs.map (BagTree.mapBags f))[a] := by simp
                have hb' : (cs[b.val]'(by simpa using b.isLt)).mapBags f = (cs.map (BagTree.mapBags f))[b] := by simp
                rw [← ha'] at ha; rw [← hb'] at hb
                let a' : Fin cs.length := ⟨a.val, by simpa using a.isLt⟩
                let b' : Fin cs.length := ⟨b.val, by simpa using b.isLt⟩
                have hne : a' ≠ b' := fun h => hab (Fin.ext (congrArg Fin.val h : a'.val = b'.val))
                rw [hf_mem]
                exact hrip_sib (skipIdx w i) a' b' hne ((hin_f _ i).mp ha) ((hin_f _ i).mp hb)
        refine ⟨w, N, hwu, hwv, hN_nd, hN_len k hw, hwN, hnb, ?_⟩
        refine ⟨⟨td.tree.mapBags f,
          allNodup_mapBags f hf_nd td.allNodup,
          hrip_f td.tree td.rip,
          fun i => (hin_f td.tree i).mpr (td.coverVert (skipIdx w i)),
          fun i j hij => ?_⟩,
          widthLe_mapBags f hf_len hw⟩
        have hpair : td.tree.HasPair (skipIdx w i) (skipIdx w j) := by
          rcases hij with hadj | ⟨_, hiN, hjN⟩
          · exact td.coverEdge (skipIdx w i) (skipIdx w j) hadj
          · exact hN_clique (skipIdx w i) (skipIdx w j) hiN hjN
        exact hasPair_mapBags f
          (fun bag hi hj => ⟨(hf_mem bag i).mpr hi, (hf_mem bag j).mpr hj⟩) hpair

/-- One-step SP elimination of a non-terminal vertex `w` (degree `≤ 2`), leaving
    terminals `u, v` untouched and tracking their indices across `elimVertex`. -/
inductive TwoTermSPStep :
    (G : FinGraph) → Fin G.n → Fin G.n →
    (G' : FinGraph) → Fin G'.n → Fin G'.n → Prop where
  | elim {m : Nat} (G : FinGraph) (hn : G.n = m + 1)
      (w u v : Fin (m + 1)) (huw : u ≠ w) (hvw : v ≠ w)
      (hsp : (∀ x : Fin (m + 1), ¬ G.adj (hn ▸ w) (hn ▸ x)) ∨
             (∃ a : Fin (m + 1), ∀ x : Fin (m + 1), G.adj (hn ▸ w) (hn ▸ x) → x = a) ∨
             (∃ a b : Fin (m + 1), ∀ x : Fin (m + 1), G.adj (hn ▸ w) (hn ▸ x) → x = a ∨ x = b)) :
      TwoTermSPStep G (hn ▸ u) (hn ▸ v)
        (elimVertex G hn w) (unskipIdx w u huw) (unskipIdx w v hvw)

/-- Every `TwoTermSPStep` is an `IsSPMove` on the underlying `FinGraph`. -/
theorem TwoTermSPStep.toIsSPMove {G G' : FinGraph} {u v : Fin G.n} {u' v' : Fin G'.n}
    (h : TwoTermSPStep G u v G' u' v') : IsSPMove G G' := by
  cases h with
  | elim G hn w _ _ _ _ hsp =>
      rcases hsp with h0 | ⟨a, h1⟩ | ⟨a, b, h2⟩
      · exact IsSPMove.deg0 G hn w h0
      · exact IsSPMove.deg1 G hn w a h1
      · exact IsSPMove.deg2 G hn w a b h2

/-- Pure SP reduction sequence (0 `Y-Δ`/`Δ-Y` moves) leaving terminals `u, v` untouched. -/
inductive TwoTermSPReduction :
    (G : FinGraph) → Fin G.n → Fin G.n →
    (G_end : FinGraph) → Fin G_end.n → Fin G_end.n → Prop where
  | refl (G : FinGraph) (u v : Fin G.n) :
      TwoTermSPReduction G u v G u v
  | step {G G₁ G_end : FinGraph} {u v : Fin G.n} {u₁ v₁ : Fin G₁.n} {u_end v_end : Fin G_end.n} :
      TwoTermSPStep G u v G₁ u₁ v₁ →
      TwoTermSPReduction G₁ u₁ v₁ G_end u_end v_end →
      TwoTermSPReduction G u v G_end u_end v_end

private theorem tw2_edge_L2_zero_aux :
    ∀ (n : Nat) (G : FinGraph), G.n = n → ∀ (u v : Fin G.n),
      HasTreewidthLe G.toSimpleGraph 2 → G.adj u v →
      ∃ (G_end : FinGraph) (u_end v_end : Fin G_end.n),
        G_end.n = 2 ∧ u_end ≠ v_end ∧ G_end.adj u_end v_end ∧
        TwoTermSPReduction G u v G_end u_end v_end
  | 0, G, h0, u, _, _, _ => absurd u.isLt (by omega)
  | 1, G, h1, u, v, _, huv => by
      have heq : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
      subst heq
      exact absurd huv G.loopless
  | 2, G, h2, u, v, _, huv =>
      ⟨G, u, v, h2, fun h => G.loopless (h ▸ huv), huv, TwoTermSPReduction.refl G u v⟩
  | m + 3, G, hn, u, v, ⟨td, hw⟩, huv => by
      rcases G with ⟨n, adj, symm, loopless⟩
      dsimp only at hn
      subst hn
      let G0 : FinGraph := FinGraph.mk (m + 3) adj symm loopless
      rcases exists_elim_step_avoiding_pair G0 rfl u v huv td hw with
        ⟨w, N, hwu, hwv, _, hlen, _, hnb, htw_clique⟩
      have hsub : (elimVertex G0 rfl w).toSimpleGraph.IsSubgraph
          (elimVertexClique G0 rfl w N).toSimpleGraph := by
        intro i j hij
        rcases hij with hadj | ⟨hne, hi, hj⟩
        · exact Or.inl hadj
        · exact Or.inr ⟨hne, hnb (skipIdx w i) hi, hnb (skipIdx w j) hj⟩
      have htw_next : HasTreewidthLe (elimVertex G0 rfl w).toSimpleGraph 2 :=
        hasTreewidthLe_of_subgraph hsub htw_clique
      let u₁ : Fin (m + 2) := unskipIdx w u hwu.symm
      let v₁ : Fin (m + 2) := unskipIdx w v hwv.symm
      have huv₁ : (elimVertex G0 rfl w).adj u₁ v₁ := by
        left
        change adj (skipIdx w u₁) (skipIdx w v₁)
        rw [skipIdx_unskipIdx, skipIdx_unskipIdx]
        exact huv
      have hsp : (∀ x : Fin (m + 3), ¬ G0.adj w x) ∨
          (∃ a : Fin (m + 3), ∀ x : Fin (m + 3), G0.adj w x → x = a) ∨
          (∃ a b : Fin (m + 3), ∀ x : Fin (m + 3), G0.adj w x → x = a ∨ x = b) := by
        match hNeq : N with
        | [] => exact Or.inl (fun x hx => by have := hnb x hx; cases this)
        | [a] => exact Or.inr (Or.inl ⟨a, fun x hx => by have := hnb x hx; simpa using this⟩)
        | [a, b] => exact Or.inr (Or.inr ⟨a, b, fun x hx => by have := hnb x hx; simpa using this⟩)
        | _ :: _ :: _ :: _ => simp at hlen
      have hstep : TwoTermSPStep G0 u v (elimVertex G0 rfl w) u₁ v₁ :=
        TwoTermSPStep.elim G0 rfl w u v hwu.symm hwv.symm hsp
      rcases tw2_edge_L2_zero_aux (m + 2) (elimVertex G0 rfl w) rfl u₁ v₁ htw_next huv₁ with
        ⟨G_end, u_end, v_end, hend, hne, hadj_end, hrest⟩
      exact ⟨G_end, u_end, v_end, hend, hne, hadj_end, TwoTermSPReduction.step hstep hrest⟩

/-- **Theorem 4 (`tw2_edge_L2_zero`)**:
    Base case of 2-terminal equality `L₂(G, u, v) = L(G)`:
    for any finite graph `G` with `HasTreewidthLe G.toSimpleGraph 2` and `G.adj u v`,
    there exists a pure SP reduction sequence (0 `Y-Δ`/`Δ-Y` moves) leaving `u, v` untouched
    and reducing `G` to `K₂` on `{u, v}`. -/
theorem tw2_edge_L2_zero (G : FinGraph) (u v : Fin G.n)
    (htw : HasTreewidthLe G.toSimpleGraph 2) (huv : G.adj u v) :
    ∃ (G_end : FinGraph) (u_end v_end : Fin G_end.n),
      G_end.n = 2 ∧ u_end ≠ v_end ∧ G_end.adj u_end v_end ∧
      TwoTermSPReduction G u v G_end u_end v_end :=
  tw2_edge_L2_zero_aux G.n G rfl u v htw huv

end TwoTerminalTw2

end ReduceIt.UnrestrictedExact
