/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ReduceIt.TreewidthLune
import ReduceIt.OptimalYDelta
import ReduceIt.UnrestrictedBounds
import ReduceIt.UnrestrictedExact

/-!
# Exact Unrestricted Y-Δ / Δ-Y Length of the 3 × k Grid (`grid3k_L_eq`) & Target A Theorems

Standalone, zero-dependency Lean 4 (v4.23.0) formalization of:

1. **MAIN LANDMARK THEOREM — `grid3k_L_eq`**:
   For ALL `k ≥ 3`, the unrestricted Y-Δ / Δ-Y reduction length of the `3 × k` grid `G_{3 × k}`
   equals `2 * k - 4` **exactly**:
   - Upper bound: `CanReduceIn (grid3Graph k) (2 * k - 4)` (from `UnrestrictedExact.grid3k_L_le`).
   - Lower bound: `∀ m, CanReduceIn (grid3Graph k) m → 2 * k - 4 ≤ m` (proved via the **Slanted
     3-Row Grid family** `S(kB, tc, bc, cL, cR)` with linear potential
     `Φ(S) = kA + kC - 4 + cL + cR`, Lemma B1 base case `Φ ≥ 1 → K₄ ≤_m S`, and Lemma B2
     1-step minor closure on `SP(S)` for all `Y-Δ` and `Δ-Y` moves).

2. **Target A Theorems**:
   - `k44_tw_le_4` & `k44_frozen`: `K_{4,4}` is 4-regular, triangle-free, has `tw(K_{4,4}) ≤ 4`,
     and admits 0 legal SP, `Y-Δ`, or `Δ-Y` moves (showing planarity is essential for `tw ≤ 4`
     Y-Δ-Y reduction).
   - `deg4_leaf_bag_edge_flip`: Generalizing `deg4_disjoint_edges_strict_tw_drop`, a degree-4
     private vertex `v` in a width-`k` (`k ≥ 3`) leaf bag `{v, a, b, c, d}` with `ab ∈ E`
     admits `ΔY_{(v,a,b)} + YΔ_v` yielding `(G - ab) + cd` strictly within `tw ≤ k`.
-/

set_option autoImplicit false

namespace ReduceIt.SlantedGridExact

/-! ## Section 1: Generic Minor, Embedding, and Multigraph Helpers -/

section Helpers

open ReduceIt.OptimalYDelta

theorem sp_step_preserves_opt_reach {G G' : Multigraph} {m : Nat} (h : SPReach G G') :
    CanReduceIn G m ↔ CanReduceIn G' m := by
  induction h with
  | refl _ => exact Iff.rfl
  | head hsp _ ih => exact (sp_step_preserves_opt hsp).trans ih

/-- A subgraph embedding of `H` into `G` witnessed by inverse functions `f, g : Nat → Nat`. -/
structure SubgraphEmb (H G : Multigraph) where
  f : Nat → Nat
  g : Nat → Nat
  left_inv : ∀ x ∈ H.verts, g (f x) = x
  map_mem : ∀ x ∈ H.verts, f x ∈ G.verts
  map_le : ∀ x ∈ H.verts, ∀ y ∈ H.verts, H.mult x y ≤ G.mult (f x) (f y)

/-- If `H` embeds as a subgraph of `G` (up to relabeling), then `CanReduceIn G m → CanReduceIn H m`. -/
theorem canReduceIn_of_subgraphEmb {H G : Multigraph} {m : Nat}
    (emb : SubgraphEmb H G) (hG : CanReduceIn G m) : CanReduceIn H m := by
  let inImg : Nat → Bool := fun y => decide (emb.g y ∈ H.verts ∧ emb.f (emb.g y) = y)
  let M : Multigraph := {
    verts := G.verts.filter inImg
    sorted := G.sorted.filter inImg
    mult := fun y₁ y₂ =>
      if y₁ ∈ G.verts.filter inImg ∧ y₂ ∈ G.verts.filter inImg then
        H.mult (emb.g y₁) (emb.g y₂)
      else 0
    symm := fun y₁ y₂ => by
      by_cases h : y₁ ∈ G.verts.filter inImg ∧ y₂ ∈ G.verts.filter inImg
      · have h' : y₂ ∈ G.verts.filter inImg ∧ y₁ ∈ G.verts.filter inImg := ⟨h.2, h.1⟩
        simp only [h, and_self, ↓reduceIte, H.symm]
      · have h' : ¬(y₂ ∈ G.verts.filter inImg ∧ y₁ ∈ G.verts.filter inImg) :=
          fun h' => h ⟨h'.2, h'.1⟩
        simp only [h, h', ↓reduceIte]
    supported := fun y₁ y₂ hpos => by
      split at hpos
      · rename_i h; exact h
      · omega
  }
  have hiso : GraphIso H M := {
    toFun := emb.f
    invFun := emb.g
    left_inv := emb.left_inv
    right_inv := fun y hy => by
      simp only [M, List.mem_filter, inImg, decide_eq_true_eq] at hy
      exact hy.2.2
    map_mem := fun x hx => by
      simp only [M, List.mem_filter, inImg, decide_eq_true_eq]
      exact ⟨emb.map_mem x hx, by rw [emb.left_inv x hx]; exact hx, by rw [emb.left_inv x hx]⟩
    inv_mem := fun y hy => by
      simp only [M, List.mem_filter, inImg, decide_eq_true_eq] at hy
      exact hy.2.1
    map_mult := fun x hx y hy => by
      have hxM : emb.f x ∈ G.verts.filter inImg := by
        simp only [List.mem_filter, inImg, decide_eq_true_eq]
        exact ⟨emb.map_mem x hx, by rw [emb.left_inv x hx]; exact hx, by rw [emb.left_inv x hx]⟩
      have hyM : emb.f y ∈ G.verts.filter inImg := by
        simp only [List.mem_filter, inImg, decide_eq_true_eq]
        exact ⟨emb.map_mem y hy, by rw [emb.left_inv y hy]; exact hy, by rw [emb.left_inv y hy]⟩
      simp only [M, hxM, hyM, and_self, ↓reduceIte, emb.left_inv x hx, emb.left_inv y hy]
  }
  have hsub : IsSubgraph M G := by
    refine ⟨fun y hy => (List.mem_filter.mp hy).1, fun y₁ y₂ => ?_⟩
    simp only [M]
    split
    · rename_i h
      have h1 := List.mem_filter.mp h.1
      have h2 := List.mem_filter.mp h.2
      simp only [inImg, decide_eq_true_eq] at h1 h2
      have hle := emb.map_le (emb.g y₁) h1.2.1 (emb.g y₂) h2.2.1
      rw [h1.2.2, h2.2.2] at hle
      exact hle
    · omega
  exact canReduceIn_of_iso ⟨hiso.symm⟩ (canReduceIn_of_isMinor (isMinor_of_isSubgraph hsub) hG)

/-- Contracting an edge `(u, v)` preserves `CanReduceIn · m`. -/
theorem canReduceIn_of_contractEdge {G : Multigraph} {u v m : Nat}
    (hne : u ≠ v) (huv : 0 < G.mult u v) (hG : CanReduceIn G m) :
    CanReduceIn (G.contractEdge u v hne huv) m :=
  canReduceIn_of_isMinor (IsMinor.single (.edgeContract G u v hne huv)) hG

/-- `Y-Δ` depends only on the unordered neighbor set `{a, b, c}`. -/
theorem applyYDelta_eq_of_set_eq {G : Multigraph} {v a b c a' b' c' : Nat}
    (hw1 : G.IsWye v a b c) (hw2 : G.IsWye v a' b' c')
    (hset : ∀ x, (x = a ∨ x = b ∨ x = c) ↔ (x = a' ∨ x = b' ∨ x = c')) :
    G.applyYDelta v a b c hw1 = G.applyYDelta v a' b' c' hw2 := by
  have hpair : ∀ x y,
      (((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∨
       ((x = b ∧ y = c) ∨ (x = c ∧ y = b)) ∨
       ((x = c ∧ y = a) ∨ (x = a ∧ y = c))) ↔
      (((x = a' ∧ y = b') ∨ (x = b' ∧ y = a')) ∨
       ((x = b' ∧ y = c') ∨ (x = c' ∧ y = b')) ∨
       ((x = c' ∧ y = a') ∨ (x = a' ∧ y = c'))) := by
    intro x y
    have h1 : ∀ u w,
        (((u = a ∧ w = b) ∨ (u = b ∧ w = a)) ∨
         ((u = b ∧ w = c) ∨ (u = c ∧ w = b)) ∨
         ((u = c ∧ w = a) ∨ (u = a ∧ w = c))) ↔
        (u ≠ w ∧ (u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c)) := by
      intro u w
      have hab := hw1.2.2.2.2.1; have hbc := hw1.2.2.2.2.2.1; have hca := hw1.2.2.2.2.2.2.1
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        · exact ⟨hca, Or.inr (Or.inr rfl), Or.inl rfl⟩
        · exact ⟨hca.symm, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · rintro ⟨hne, hu, hw⟩
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact absurd rfl hne
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact absurd rfl hne
    have h2 : ∀ u w,
        (((u = a' ∧ w = b') ∨ (u = b' ∧ w = a')) ∨
         ((u = b' ∧ w = c') ∨ (u = c' ∧ w = b')) ∨
         ((u = c' ∧ w = a') ∨ (u = a' ∧ w = c'))) ↔
        (u ≠ w ∧ (u = a' ∨ u = b' ∨ u = c') ∧ (w = a' ∨ w = b' ∨ w = c')) := by
      intro u w
      have hab := hw2.2.2.2.2.1; have hbc := hw2.2.2.2.2.2.1; have hca := hw2.2.2.2.2.2.2.1
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        · exact ⟨hca, Or.inr (Or.inr rfl), Or.inl rfl⟩
        · exact ⟨hca.symm, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · rintro ⟨hne, hu, hw⟩
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact absurd rfl hne
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact absurd rfl hne
    rw [h1, h2, hset x, hset y]
  apply Multigraph.ext
  · intro x; rfl
  · intro x y
    by_cases hx : x = v
    · rw [hx]
      have h1 : v ∉ (G.applyYDelta v a b c hw1).verts := by
        simp [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex, mem_eraseSorted]
      have h2 : v ∉ (G.applyYDelta v a' b' c' hw2).verts := by
        simp [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex, mem_eraseSorted]
      rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
    · by_cases hy : y = v
      · rw [hy]
        have h1 : v ∉ (G.applyYDelta v a b c hw1).verts := by
          simp [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex, mem_eraseSorted]
        have h2 : v ∉ (G.applyYDelta v a' b' c' hw2).verts := by
          simp [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex, mem_eraseSorted]
        rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
      · simp only [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
        have hab1 := hw1.2.2.2.2.1; have hbc1 := hw1.2.2.2.2.2.1; have hca1 := hw1.2.2.2.2.2.2.1
        have hab2 := hw2.2.2.2.2.1; have hbc2 := hw2.2.2.2.2.2.1; have hca2 := hw2.2.2.2.2.2.2.1
        have hp := hpair x y
        simp only [hx, hy, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
        have hadd3 : ∀ (m : Nat) (p1 p2 p3 : Prop) [Decidable p1] [Decidable p2] [Decidable p3],
            ¬(p1 ∧ p2) → ¬(p2 ∧ p3) → ¬(p3 ∧ p1) →
            (((m + if p1 then 1 else 0) + if p2 then 1 else 0) + if p3 then 1 else 0) =
            m + if p1 ∨ p2 ∨ p3 then 1 else 0 := by
          intro m p1 p2 p3 _ _ _ h12 h23 h31
          by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;>
          simp_all
        have hdisj : ∀ {p q r : Nat}, p ≠ q → q ≠ r → r ≠ p →
            ¬((x = p ∧ y = q ∨ x = q ∧ y = p) ∧ (x = q ∧ y = r ∨ x = r ∧ y = q)) := by
          intro p q r hpq hqr hrp ⟨h1, h2⟩
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact hpq h3
          · exact hrp h3.symm
          · exact hrp h4.symm
          · exact hpq h4
        have hL := hadd3 (G.mult x y)
          (x = a ∧ y = b ∨ x = b ∧ y = a)
          (x = b ∧ y = c ∨ x = c ∧ y = b)
          (x = c ∧ y = a ∨ x = a ∧ y = c)
          (hdisj hab1 hbc1 hca1) (hdisj hbc1 hca1 hab1) (hdisj hca1 hab1 hbc1)
        have hR := hadd3 (G.mult x y)
          (x = a' ∧ y = b' ∨ x = b' ∧ y = a')
          (x = b' ∧ y = c' ∨ x = c' ∧ y = b')
          (x = c' ∧ y = a' ∨ x = a' ∧ y = c')
          (hdisj hab2 hbc2 hca2) (hdisj hbc2 hca2 hab2) (hdisj hca2 hab2 hbc2)
        rw [hL, hR]
        simp only [hp]

/-- `Δ-Y` depends only on the unordered triangle vertex set `{a, b, c}`. -/
theorem applyDeltaY_eq_of_set_eq {G : Multigraph} {a b c a' b' c' w : Nat}
    (ht1 : G.IsTriangle a b c) (ht2 : G.IsTriangle a' b' c')
    (hset : ∀ x, (x = a ∨ x = b ∨ x = c) ↔ (x = a' ∨ x = b' ∨ x = c')) :
    G.applyDeltaY a b c w ht1 = G.applyDeltaY a' b' c' w ht2 := by
  have hpair : ∀ x y,
      (((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∨
       ((x = b ∧ y = c) ∨ (x = c ∧ y = b)) ∨
       ((x = c ∧ y = a) ∨ (x = a ∧ y = c))) ↔
      (((x = a' ∧ y = b') ∨ (x = b' ∧ y = a')) ∨
       ((x = b' ∧ y = c') ∨ (x = c' ∧ y = b')) ∨
       ((x = c' ∧ y = a') ∨ (x = a' ∧ y = c'))) := by
    intro x y
    have h1 : ∀ u v,
        (((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∨
         ((u = b ∧ v = c) ∨ (u = c ∧ v = b)) ∨
         ((u = c ∧ v = a) ∨ (u = a ∧ v = c))) ↔
        (u ≠ v ∧ (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c)) := by
      intro u v
      have hab := ht1.1; have hbc := ht1.2.1; have hca := ht1.2.2.1
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        · exact ⟨hca, Or.inr (Or.inr rfl), Or.inl rfl⟩
        · exact ⟨hca.symm, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · rintro ⟨hne, hu, hv⟩
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact absurd rfl hne
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact absurd rfl hne
    have h2 : ∀ u v,
        (((u = a' ∧ v = b') ∨ (u = b' ∧ v = a')) ∨
         ((u = b' ∧ v = c') ∨ (u = c' ∧ v = b')) ∨
         ((u = c' ∧ v = a') ∨ (u = a' ∧ v = c'))) ↔
        (u ≠ v ∧ (u = a' ∨ u = b' ∨ u = c') ∧ (v = a' ∨ v = b' ∨ v = c')) := by
      intro u v
      have hab := ht2.1; have hbc := ht2.2.1; have hca := ht2.2.2.1
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        · exact ⟨hca, Or.inr (Or.inr rfl), Or.inl rfl⟩
        · exact ⟨hca.symm, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · rintro ⟨hne, hu, hv⟩
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact absurd rfl hne
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact absurd rfl hne
    rw [h1, h2, hset x, hset y]
  apply Multigraph.ext
  · intro x; rfl
  · intro x y
    simp only [Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteEdge]
    have hab1 := ht1.1; have hbc1 := ht1.2.1; have hca1 := ht1.2.2.1
    have hab2 := ht2.1; have hbc2 := ht2.2.1; have hca2 := ht2.2.2.1
    have hp := hpair x y
    have hdel3 : ∀ (m : Nat) (p1 p2 p3 : Prop) [Decidable p1] [Decidable p2] [Decidable p3],
        ¬(p1 ∧ p2) → ¬(p2 ∧ p3) → ¬(p3 ∧ p1) →
        (((m - if p1 then 1 else 0) - if p2 then 1 else 0) - if p3 then 1 else 0) =
        m - if p1 ∨ p2 ∨ p3 then 1 else 0 := by
      intro m p1 p2 p3 _ _ _ h12 h23 h31
      by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;>
      simp_all
    have hadd3 : ∀ (m : Nat) (p1 p2 p3 : Prop) [Decidable p1] [Decidable p2] [Decidable p3],
        ¬(p1 ∧ p2) → ¬(p2 ∧ p3) → ¬(p3 ∧ p1) →
        (((m + if p1 then 1 else 0) + if p2 then 1 else 0) + if p3 then 1 else 0) =
        m + if p1 ∨ p2 ∨ p3 then 1 else 0 := by
      intro m p1 p2 p3 _ _ _ h12 h23 h31
      by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;>
      simp_all
    have hstar_iff :
        ((x = w ∧ y = a ∨ x = a ∧ y = w) ∨ (x = w ∧ y = b ∨ x = b ∧ y = w) ∨ (x = w ∧ y = c ∨ x = c ∧ y = w)) ↔
        ((x = w ∧ y = a' ∨ x = a' ∧ y = w) ∨ (x = w ∧ y = b' ∨ x = b' ∧ y = w) ∨ (x = w ∧ y = c' ∨ x = c' ∧ y = w)) := by
      have hx := hset x; have hy := hset y
      constructor
      · rintro ((⟨rfl, h1⟩ | ⟨h1, rfl⟩) | (⟨rfl, h1⟩ | ⟨h1, rfl⟩) | (⟨rfl, h1⟩ | ⟨h1, rfl⟩))
        · rcases hy.mp (Or.inl h1) with h | h | h <;> simp [h]
        · rcases hx.mp (Or.inl h1) with h | h | h <;> simp [h]
        · rcases hy.mp (Or.inr (Or.inl h1)) with h | h | h <;> simp [h]
        · rcases hx.mp (Or.inr (Or.inl h1)) with h | h | h <;> simp [h]
        · rcases hy.mp (Or.inr (Or.inr h1)) with h | h | h <;> simp [h]
        · rcases hx.mp (Or.inr (Or.inr h1)) with h | h | h <;> simp [h]
      · rintro ((⟨rfl, h1⟩ | ⟨h1, rfl⟩) | (⟨rfl, h1⟩ | ⟨h1, rfl⟩) | (⟨rfl, h1⟩ | ⟨h1, rfl⟩))
        · rcases hy.mpr (Or.inl h1) with h | h | h <;> simp [h]
        · rcases hx.mpr (Or.inl h1) with h | h | h <;> simp [h]
        · rcases hy.mpr (Or.inr (Or.inl h1)) with h | h | h <;> simp [h]
        · rcases hx.mpr (Or.inr (Or.inl h1)) with h | h | h <;> simp [h]
        · rcases hy.mpr (Or.inr (Or.inr h1)) with h | h | h <;> simp [h]
        · rcases hx.mpr (Or.inr (Or.inr h1)) with h | h | h <;> simp [h]
    have hdisj : ∀ {p q r : Nat}, p ≠ q → q ≠ r → r ≠ p →
        ¬((x = p ∧ y = q ∨ x = q ∧ y = p) ∧ (x = q ∧ y = r ∨ x = r ∧ y = q)) := by
      intro p q r hpq hqr hrp ⟨h1, h2⟩
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hpq h3
      · exact hrp h3.symm
      · exact hrp h4.symm
      · exact hpq h4
    have hdisjW : ∀ {p q : Nat}, p ≠ q →
        ¬((x = w ∧ y = p ∨ x = p ∧ y = w) ∧ (x = w ∧ y = q ∨ x = q ∧ y = w)) := by
      intro p q hpq ⟨h1, h2⟩
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hpq h4
      · exact hpq (h4.trans h3)
      · exact hpq (h3.trans h4)
      · exact hpq h3
    have hdelL := hdel3 (G.mult x y)
      (x = a ∧ y = b ∨ x = b ∧ y = a)
      (x = b ∧ y = c ∨ x = c ∧ y = b)
      (x = c ∧ y = a ∨ x = a ∧ y = c)
      (hdisj hab1 hbc1 hca1) (hdisj hbc1 hca1 hab1) (hdisj hca1 hab1 hbc1)
    have hdelR := hdel3 (G.mult x y)
      (x = a' ∧ y = b' ∨ x = b' ∧ y = a')
      (x = b' ∧ y = c' ∨ x = c' ∧ y = b')
      (x = c' ∧ y = a' ∨ x = a' ∧ y = c')
      (hdisj hab2 hbc2 hca2) (hdisj hbc2 hca2 hab2) (hdisj hca2 hab2 hbc2)
    have haddL := hadd3
      (((G.mult x y - if x = a ∧ y = b ∨ x = b ∧ y = a then 1 else 0) -
          if x = b ∧ y = c ∨ x = c ∧ y = b then 1 else 0) -
        if x = c ∧ y = a ∨ x = a ∧ y = c then 1 else 0)
      (x = w ∧ y = a ∨ x = a ∧ y = w)
      (x = w ∧ y = b ∨ x = b ∧ y = w)
      (x = w ∧ y = c ∨ x = c ∧ y = w)
      (hdisjW hab1) (hdisjW hbc1) (hdisjW hca1)
    have haddR := hadd3
      (((G.mult x y - if x = a' ∧ y = b' ∨ x = b' ∧ y = a' then 1 else 0) -
          if x = b' ∧ y = c' ∨ x = c' ∧ y = b' then 1 else 0) -
        if x = c' ∧ y = a' ∨ x = a' ∧ y = c' then 1 else 0)
      (x = w ∧ y = a' ∨ x = a' ∧ y = w)
      (x = w ∧ y = b' ∨ x = b' ∧ y = w)
      (x = w ∧ y = c' ∨ x = c' ∧ y = w)
      (hdisjW hab2) (hdisjW hbc2) (hdisjW hca2)
    rw [haddL, haddR, hdelL, hdelR]
    simp only [hp, hstar_iff]

end Helpers

/-! ## Section 2: The Slanted 3-Row Grid Family (`slantedGrid` & `spSlantedGrid`) -/

section SlantedGridDef

open ReduceIt.OptimalYDelta

/-- Parameters defining a Slanted 3-Row Grid `S(kB, tc, bc, cL, cR)`. -/
structure SlantedParams where
  kB : Nat
  hkB : 2 ≤ kB
  tc : Nat → Bool
  bc : Nat → Bool
  cL : Bool
  cR : Bool

/-- Cumulative index of the top (or bottom) vertex above middle vertex `j`. -/
def rowIdx (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j + 1 => rowIdx f j + if f j then 0 else 1

theorem rowIdx_mono (f : Nat → Bool) : ∀ {i j : Nat}, i ≤ j → rowIdx f i ≤ rowIdx f j := by
  intro i j hij
  induction j with
  | zero =>
      have : i = 0 := by omega
      subst this; exact Nat.le_refl _
  | succ j ih =>
      by_cases h : i ≤ j
      · have h1 := ih h
        simp only [rowIdx]
        split <;> omega
      · have : i = j + 1 := by omega
        subst this; exact Nat.le_refl _

theorem rowIdx_le_self (f : Nat → Bool) : ∀ j, rowIdx f j ≤ j := by
  intro j
  induction j with
  | zero => simp [rowIdx]
  | succ j ih =>
      simp only [rowIdx]
      split <;> omega

theorem rowIdx_step_le (f : Nat → Bool) (j : Nat) :
    rowIdx f (j + 1) ≤ rowIdx f j + 1 := by
  simp only [rowIdx]; split <;> omega

theorem rowIdx_false_all : ∀ j, rowIdx (fun _ => false) j = j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => simp [rowIdx, ih]

theorem rowIdx_eq_of_eq_lt {f g : Nat → Bool} {n : Nat}
    (h : ∀ i < n, f i = g i) : rowIdx f n = rowIdx g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [rowIdx]
      rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Surjectivity of `rowIdx f` onto `0 .. rowIdx f m`. -/
theorem exists_rowIdx_eq (f : Nat → Bool) :
    ∀ (m r : Nat), r ≤ rowIdx f m → ∃ j ≤ m, rowIdx f j = r := by
  intro m
  induction m with
  | zero =>
      intro r hr
      simp only [rowIdx] at hr
      exact ⟨0, Nat.le_refl 0, by simp [rowIdx]; omega⟩
  | succ m ih =>
      intro r hr
      by_cases hle : r ≤ rowIdx f m
      · rcases ih r hle with ⟨j, hjm, hjr⟩
        exact ⟨j, by omega, hjr⟩
      · have hstep := rowIdx_step_le f m
        exact ⟨m + 1, Nat.le_refl _, by omega⟩

/-- Number of top vertices `kA = rowIdx tc (kB - 1) + 1`. -/
def SlantedParams.kA (p : SlantedParams) : Nat := rowIdx p.tc (p.kB - 1) + 1

/-- Number of bottom vertices `kC = rowIdx bc (kB - 1) + 1`. -/
def SlantedParams.kC (p : SlantedParams) : Nat := rowIdx p.bc (p.kB - 1) + 1

/-- Shifted potential `score = kA + kC + cL + cR = Φ + 4`.
    Thus `Φ ≥ 1 ↔ 5 ≤ score`, `Φ ≥ 2 ↔ 6 ≤ score`, and `Φ ≤ m ↔ score ≤ m + 4`. -/
def SlantedParams.score (p : SlantedParams) : Nat :=
  p.kA + p.kC + (if p.cL then 1 else 0) + (if p.cR then 1 else 0)

theorem SlantedParams.kA_pos (p : SlantedParams) : 1 ≤ p.kA := by
  unfold SlantedParams.kA; omega

theorem SlantedParams.kC_pos (p : SlantedParams) : 1 ≤ p.kC := by
  unfold SlantedParams.kC; omega

theorem SlantedParams.kA_le_kB (p : SlantedParams) : p.kA ≤ p.kB := by
  unfold SlantedParams.kA
  have := rowIdx_le_self p.tc (p.kB - 1)
  have := p.hkB
  omega

theorem SlantedParams.kC_le_kB (p : SlantedParams) : p.kC ≤ p.kB := by
  unfold SlantedParams.kC
  have := rowIdx_le_self p.bc (p.kB - 1)
  have := p.hkB
  omega

/-- Vertex encoding: top `A r = 3*r`, middle `B j = 3*j + 1`, bottom `C s = 3*s + 2`. -/
@[inline] def vertA (r : Nat) : Nat := 3 * r
@[inline] def vertB (j : Nat) : Nat := 3 * j + 1
@[inline] def vertC (s : Nat) : Nat := 3 * s + 2

/-- Vertex membership predicate for `slantedGrid p`. -/
def slantedVert (p : SlantedParams) (v : Nat) : Bool :=
  (v % 3 == 0 && v / 3 < p.kA) ||
  (v % 3 == 1 && v / 3 < p.kB) ||
  (v % 3 == 2 && v / 3 < p.kC)

/-- Undirected edge predicate for `slantedGrid p`. -/
def slantedEdge (p : SlantedParams) (u v : Nat) : Bool :=
  slantedVert p u && slantedVert p v &&
  (
    -- Horizontal paths on A, B, C
    ((u % 3 == v % 3) && (u + 3 == v || v + 3 == u)) ||
    -- Top-Mid spokes: (A (rowIdx tc j), B j)
    (u % 3 == 0 && v % 3 == 1 && u / 3 == rowIdx p.tc (v / 3)) ||
    (v % 3 == 0 && u % 3 == 1 && v / 3 == rowIdx p.tc (u / 3)) ||
    -- Mid-Bot spokes: (B j, C (rowIdx bc j))
    (u % 3 == 1 && v % 3 == 2 && v / 3 == rowIdx p.bc (u / 3)) ||
    (v % 3 == 1 && u % 3 == 2 && u / 3 == rowIdx p.bc (v / 3)) ||
    -- Left cap: (A 0, C 0)
    (p.cL && ((u == vertA 0 && v == vertC 0) || (v == vertA 0 && u == vertC 0))) ||
    -- Right cap: (A (kA - 1), C (kC - 1))
    (p.cR && ((u == vertA (p.kA - 1) && v == vertC (p.kC - 1)) ||
              (v == vertA (p.kA - 1) && u == vertC (p.kC - 1))))
  )

theorem slantedEdge_symm (p : SlantedParams) (u v : Nat) :
    slantedEdge p u v = slantedEdge p v u := by
  unfold slantedEdge
  cases h1 : slantedVert p u <;> cases h2 : slantedVert p v <;>
    simp only [Bool.false_and, Bool.and_false, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor <;>
  · rintro ((((((⟨h, h' | h'⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
        ⟨hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) | ⟨hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h.symm, Or.inr h'⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h.symm, Or.inl h'⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)))))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)))
    · exact Or.inl (Or.inr ⟨hc, Or.inr ⟨h1, h2⟩⟩)
    · exact Or.inl (Or.inr ⟨hc, Or.inl ⟨h1, h2⟩⟩)
    · exact Or.inr ⟨hc, Or.inr ⟨h1, h2⟩⟩
    · exact Or.inr ⟨hc, Or.inl ⟨h1, h2⟩⟩

private theorem pairwise_range_lt_sg (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_range] at ha; rw [List.mem_singleton] at hb; omega

/-- The Slanted 3-Row Grid multigraph `S(kB, tc, bc, cL, cR)`. -/
def slantedGrid (p : SlantedParams) : Multigraph where
  verts := (List.range (3 * p.kB)).filter (slantedVert p)
  sorted := (pairwise_range_lt_sg (3 * p.kB)).filter (slantedVert p)
  mult u v := if slantedEdge p u v then 1 else 0
  symm u v := by rw [slantedEdge_symm]
  supported u v hpos := by
    have he : slantedEdge p u v = true := by
      cases h : slantedEdge p u v
      · simp [h] at hpos
      · rfl
    unfold slantedEdge at he
    simp only [Bool.and_eq_true] at he
    have hu := he.1.1
    have hv := he.1.2
    have hlt : ∀ x, slantedVert p x = true → x < 3 * p.kB := by
      intro x hx
      unfold slantedVert at hx
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
      have hA := p.kA_le_kB; have hC := p.kC_le_kB
      omega
    exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (hlt u hu), hu⟩,
           List.mem_filter.mpr ⟨List.mem_range.mpr (hlt v hv), hv⟩⟩

/-- When `tc = bc = false` and `cL = cR = false`, `slantedGrid` is literally `grid3Graph k`! -/
theorem slantedGrid_eq_grid3Graph (k : Nat) (hk : 2 ≤ k) :
    slantedGrid ⟨k, hk, fun _ => false, fun _ => false, false, false⟩ =
      ReduceIt.UnrestrictedExact.grid3Graph k := by
  let p : SlantedParams := ⟨k, hk, fun _ => false, fun _ => false, false, false⟩
  change slantedGrid p = ReduceIt.UnrestrictedExact.grid3Graph k
  have hkA : p.kA = k := by
    unfold SlantedParams.kA; dsimp only [p]; rw [rowIdx_false_all]; omega
  have hkC : p.kC = k := by
    unfold SlantedParams.kC; dsimp only [p]; rw [rowIdx_false_all]; omega
  have hkB : p.kB = k := rfl
  ext u
  · simp only [slantedGrid, ReduceIt.UnrestrictedExact.grid3Graph, List.mem_filter,
      List.mem_range, slantedVert, hkA, hkC, hkB]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  · rename_i v
    simp only [slantedGrid, ReduceIt.UnrestrictedExact.grid3Graph]
    suffices hiff : slantedEdge p u v = true ↔ ReduceIt.UnrestrictedExact.grid3Edge k u v = true by
      cases h1 : slantedEdge p u v <;> cases h2 : ReduceIt.UnrestrictedExact.grid3Edge k u v
      · rfl
      · exact absurd (hiff.mpr h2) (by simp [h1])
      · exact absurd (hiff.mp h1) (by simp [h2])
      · rfl
    have hvu : slantedVert p u = true ↔ u < 3 * k := by
      unfold slantedVert
      simp only [hkA, hkC, p, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega
    have hvv : slantedVert p v = true ↔ v < 3 * k := by
      unfold slantedVert
      simp only [hkA, hkC, p, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega
    unfold slantedEdge ReduceIt.UnrestrictedExact.grid3Edge
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      hvu, hvv, p, rowIdx_false_all, Bool.false_eq_true, false_and, or_false]
    constructor
    · rintro ⟨⟨hu, hv⟩, ((((⟨hmod, h1 | h1⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)⟩ <;>
      refine ⟨⟨hu, hv⟩, ?_⟩ <;> omega
    · rintro ⟨⟨hu, hv⟩, (((h1 | h1) | ⟨h1, h2⟩) | ⟨h1, h2⟩)⟩ <;>
      refine ⟨⟨hu, hv⟩, ?_⟩ <;> omega

/-! ### SP-Reduced Slanted Grid `spSlantedGrid` -/

/-- Corner series-reduction flags for `spSlantedGrid p`. -/
def SlantedParams.redLT (p : SlantedParams) : Bool := (!p.cL) && (!p.tc 0)
def SlantedParams.redLB (p : SlantedParams) : Bool := (!p.cL) && (!p.bc 0)
def SlantedParams.redRT (p : SlantedParams) : Bool := (!p.cR) && (!p.tc (p.kB - 2))
def SlantedParams.redRB (p : SlantedParams) : Bool := (!p.cR) && (!p.bc (p.kB - 2))

def SlantedParams.rL (p : SlantedParams) : Nat := if p.redLT then 1 else 0
def SlantedParams.rR (p : SlantedParams) : Nat := if p.redRT then p.kA - 2 else p.kA - 1
def SlantedParams.sL (p : SlantedParams) : Nat := if p.redLB then 1 else 0
def SlantedParams.sR (p : SlantedParams) : Nat := if p.redRB then p.kC - 2 else p.kC - 1

/-- Effective top neighbor index of `B j` in `spSlantedGrid p`. -/
def SlantedParams.effTop (p : SlantedParams) (j : Nat) : Nat :=
  if j == 0 && p.redLT then 1
  else if j == p.kB - 1 && p.redRT then p.kA - 2
  else rowIdx p.tc j

/-- Effective bottom neighbor index of `B j` in `spSlantedGrid p`. -/
def SlantedParams.effBot (p : SlantedParams) (j : Nat) : Nat :=
  if j == 0 && p.redLB then 1
  else if j == p.kB - 1 && p.redRB then p.kC - 2
  else rowIdx p.bc j

/-- Vertex membership predicate for `spSlantedGrid p`. -/
def spSlantedVert (p : SlantedParams) (v : Nat) : Bool :=
  (v % 3 == 0 && p.rL ≤ v / 3 && v / 3 ≤ p.rR) ||
  (v % 3 == 1 && v / 3 < p.kB) ||
  (v % 3 == 2 && p.sL ≤ v / 3 && v / 3 ≤ p.sR)

/-- Undirected edge predicate for `spSlantedGrid p`. -/
def spSlantedEdge (p : SlantedParams) (u v : Nat) : Bool :=
  spSlantedVert p u && spSlantedVert p v &&
  (
    ((u % 3 == v % 3) && (u + 3 == v || v + 3 == u)) ||
    (u % 3 == 0 && v % 3 == 1 && u / 3 == p.effTop (v / 3)) ||
    (v % 3 == 0 && u % 3 == 1 && v / 3 == p.effTop (u / 3)) ||
    (u % 3 == 1 && v % 3 == 2 && v / 3 == p.effBot (u / 3)) ||
    (v % 3 == 1 && u % 3 == 2 && u / 3 == p.effBot (v / 3)) ||
    (p.cL && ((u == vertA 0 && v == vertC 0) || (v == vertA 0 && u == vertC 0))) ||
    (p.cR && ((u == vertA (p.kA - 1) && v == vertC (p.kC - 1)) ||
              (v == vertA (p.kA - 1) && u == vertC (p.kC - 1))))
  )

theorem spSlantedEdge_symm (p : SlantedParams) (u v : Nat) :
    spSlantedEdge p u v = spSlantedEdge p v u := by
  unfold spSlantedEdge
  cases h1 : spSlantedVert p u <;> cases h2 : spSlantedVert p v <;>
    simp only [Bool.false_and, Bool.and_false, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor <;>
  · rintro ((((((⟨h, h' | h'⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
        ⟨hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) | ⟨hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h.symm, Or.inr h'⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h.symm, Or.inl h'⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)))))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)))
    · exact Or.inl (Or.inr ⟨hc, Or.inr ⟨h1, h2⟩⟩)
    · exact Or.inl (Or.inr ⟨hc, Or.inl ⟨h1, h2⟩⟩)
    · exact Or.inr ⟨hc, Or.inr ⟨h1, h2⟩⟩
    · exact Or.inr ⟨hc, Or.inl ⟨h1, h2⟩⟩

/-- The SP-reduced Slanted 3-Row Grid `SP(S(kB, tc, bc, cL, cR))`. -/
def spSlantedGrid (p : SlantedParams) : Multigraph where
  verts := (List.range (3 * p.kB)).filter (spSlantedVert p)
  sorted := (pairwise_range_lt_sg (3 * p.kB)).filter (spSlantedVert p)
  mult u v := if spSlantedEdge p u v then 1 else 0
  symm u v := by rw [spSlantedEdge_symm]
  supported u v hpos := by
    have he : spSlantedEdge p u v = true := by
      cases h : spSlantedEdge p u v
      · simp [h] at hpos
      · rfl
    unfold spSlantedEdge at he
    simp only [Bool.and_eq_true] at he
    have hu := he.1.1; have hv := he.1.2
    have hlt : ∀ x, spSlantedVert p x = true → x < 3 * p.kB := by
      intro x hx
      unfold spSlantedVert at hx
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
      have hA := p.kA_le_kB; have hC := p.kC_le_kB
      have hrR : p.rR < p.kA := by unfold SlantedParams.rR; have := p.kA_pos; split <;> omega
      have hsR : p.sR < p.kC := by unfold SlantedParams.sR; have := p.kC_pos; split <;> omega
      omega
    exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (hlt u hu), hu⟩,
           List.mem_filter.mpr ⟨List.mem_range.mpr (hlt v hv), hv⟩⟩

/-! ### Symmetries: Top-Bottom Flip (`flipTB`) and Left-Right Flip (`flipLR`) -/

/-- Swap top row `A` and bottom row `C`. -/
def SlantedParams.flipTB (p : SlantedParams) : SlantedParams :=
  ⟨p.kB, p.hkB, p.bc, p.tc, p.cL, p.cR⟩

theorem SlantedParams.flipTB_score (p : SlantedParams) : p.flipTB.score = p.score := by
  unfold SlantedParams.score SlantedParams.kA SlantedParams.kC SlantedParams.flipTB
  dsimp only
  omega

/-- Vertex involution swapping `A r ↔ C r` and fixing `B j`. -/
def flipTBVert (v : Nat) : Nat :=
  if v % 3 == 0 then vertC (v / 3)
  else if v % 3 == 2 then vertA (v / 3)
  else v

theorem flipTBVert_invol (v : Nat) : flipTBVert (flipTBVert v) = v := by
  unfold flipTBVert vertA vertC
  by_cases h0 : v % 3 = 0
  · simp [h0]; omega
  · by_cases h2 : v % 3 = 2
    · simp [h2]; omega
    · simp [h0, h2]

theorem flipTBVert_spSlantedVert (p : SlantedParams) (v : Nat) :
    spSlantedVert p.flipTB (flipTBVert v) = spSlantedVert p v := by
  unfold spSlantedVert flipTBVert vertA vertC
  unfold SlantedParams.flipTB SlantedParams.rL SlantedParams.rR SlantedParams.sL SlantedParams.sR
    SlantedParams.redLT SlantedParams.redLB SlantedParams.redRT SlantedParams.redRB
    SlantedParams.kA SlantedParams.kC
  dsimp only
  by_cases h0 : v % 3 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    have hm : (3 * (v / 3) + 2) % 3 = 2 := by omega
    have hd : (3 * (v / 3) + 2) / 3 = v / 3 := by omega
    simp [hm, hd]
  · by_cases h2 : v % 3 = 2
    · simp only [h2, beq_iff_eq, ↓reduceIte]
      have hm : (3 * (v / 3)) % 3 = 0 := by omega
      have hd : (3 * (v / 3)) / 3 = v / 3 := by omega
      simp [hm, hd]
    · have h1 : v % 3 = 1 := by omega
      simp [h1]

theorem flipTBVert_slantedVert (p : SlantedParams) (v : Nat) :
    slantedVert p.flipTB (flipTBVert v) = slantedVert p v := by
  unfold slantedVert flipTBVert vertA vertC SlantedParams.flipTB SlantedParams.kA SlantedParams.kC
  dsimp only
  by_cases h0 : v % 3 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    have hm : (3 * (v / 3) + 2) % 3 = 2 := by omega
    have hd : (3 * (v / 3) + 2) / 3 = v / 3 := by omega
    simp [hm, hd]
  · by_cases h2 : v % 3 = 2
    · simp only [h2, beq_iff_eq, ↓reduceIte]
      have hm : (3 * (v / 3)) % 3 = 0 := by omega
      have hd : (3 * (v / 3)) / 3 = v / 3 := by omega
      simp [hm, hd]
    · have h1 : v % 3 = 1 := by omega
      simp [h1]

/-! ### Clean Type-Indexed Edge Characterizations (`slantedEdge` & `spSlantedEdge`) -/

private theorem div3_add_mod3 (u : Nat) :
    (u % 3 = 0 → u = vertA (u / 3)) ∧
    (u % 3 = 1 → u = vertB (u / 3)) ∧
    (u % 3 = 2 → u = vertC (u / 3)) := by
  unfold vertA vertB vertC; omega

theorem slantedVert_A (p : SlantedParams) (r : Nat) :
    slantedVert p (vertA r) = true ↔ r < p.kA := by
  unfold slantedVert vertA
  have hm : (3 * r) % 3 = 0 := by omega
  have hd : (3 * r) / 3 = r := by omega
  simp [hm, hd]

theorem slantedVert_B (p : SlantedParams) (j : Nat) :
    slantedVert p (vertB j) = true ↔ j < p.kB := by
  unfold slantedVert vertB
  have hm : (3 * j + 1) % 3 = 1 := by omega
  have hd : (3 * j + 1) / 3 = j := by omega
  simp [hm, hd]

theorem slantedVert_C (p : SlantedParams) (s : Nat) :
    slantedVert p (vertC s) = true ↔ s < p.kC := by
  unfold slantedVert vertC
  have hm : (3 * s + 2) % 3 = 2 := by omega
  have hd : (3 * s + 2) / 3 = s := by omega
  simp [hm, hd]

theorem slantedEdge_AA (p : SlantedParams) (r₁ r₂ : Nat) :
    slantedEdge p (vertA r₁) (vertA r₂) = true ↔
      r₁ < p.kA ∧ r₂ < p.kA ∧ (r₁ + 1 = r₂ ∨ r₂ + 1 = r₁) := by
  unfold slantedEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, slantedVert_A]
  unfold vertA vertC at *
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨_, h | h⟩ | ⟨⟨_, h⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega
  · rintro ⟨h1, h2, h | h⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inl (by omega)⟩)))))⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inr (by omega)⟩)))))⟩

theorem slantedEdge_BB (p : SlantedParams) (j₁ j₂ : Nat) :
    slantedEdge p (vertB j₁) (vertB j₂) = true ↔
      j₁ < p.kB ∧ j₂ < p.kB ∧ (j₁ + 1 = j₂ ∨ j₂ + 1 = j₁) := by
  unfold slantedEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, slantedVert_B]
  unfold vertA vertB vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨_, h | h⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> omega
  · rintro ⟨h1, h2, h | h⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inl (by omega)⟩)))))⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inr (by omega)⟩)))))⟩

theorem slantedEdge_CC (p : SlantedParams) (s₁ s₂ : Nat) :
    slantedEdge p (vertC s₁) (vertC s₂) = true ↔
      s₁ < p.kC ∧ s₂ < p.kC ∧ (s₁ + 1 = s₂ ∨ s₂ + 1 = s₁) := by
  unfold slantedEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, slantedVert_C]
  unfold vertA vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨_, h | h⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> omega
  · rintro ⟨h1, h2, h | h⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inl (by omega)⟩)))))⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inr (by omega)⟩)))))⟩

theorem slantedEdge_AB (p : SlantedParams) (r j : Nat) :
    slantedEdge p (vertA r) (vertB j) = true ↔
      r < p.kA ∧ j < p.kB ∧ r = rowIdx p.tc j := by
  unfold slantedEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, slantedVert_A, slantedVert_B]
  unfold vertA vertB vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨h, _⟩ | ⟨_, h⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩) | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩
    · omega
    · rw [show (3 * r) / 3 = r by omega, show (3 * j + 1) / 3 = j by omega] at h
      exact h
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩)))))⟩
    rw [show (3 * r) / 3 = r by omega, show (3 * j + 1) / 3 = j by omega]
    exact h3

theorem slantedEdge_BC (p : SlantedParams) (j s : Nat) :
    slantedEdge p (vertB j) (vertC s) = true ↔
      j < p.kB ∧ s < p.kC ∧ s = rowIdx p.bc j := by
  unfold slantedEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, slantedVert_B, slantedVert_C]
  unfold vertA vertB vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, h⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
    · omega
    · omega
    · omega
    · rw [show (3 * j + 1) / 3 = j by omega, show (3 * s + 2) / 3 = s by omega] at h
      exact h
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩)))⟩
    rw [show (3 * j + 1) / 3 = j by omega, show (3 * s + 2) / 3 = s by omega]
    exact h3

theorem slantedEdge_AC (p : SlantedParams) (r s : Nat) :
    slantedEdge p (vertA r) (vertC s) = true ↔
      r < p.kA ∧ s < p.kC ∧
      ((p.cL = true ∧ r = 0 ∧ s = 0) ∨ (p.cR = true ∧ r = p.kA - 1 ∧ s = p.kC - 1)) := by
  unfold slantedEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, slantedVert_A, slantedVert_C]
  unfold vertA vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨h, _⟩ | ⟨⟨_, h⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨hc, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩) | ⟨hc, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Or.inl ⟨hc, by omega, by omega⟩
    · omega
    · exact Or.inr ⟨hc, by omega, by omega⟩
    · omega
  · rintro ⟨h1, h2, ⟨hc, hr, hs⟩ | ⟨hc, hr, hs⟩⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inr ⟨hc, Or.inl ⟨by omega, by omega⟩⟩)⟩
    · exact ⟨⟨h1, h2⟩, Or.inr ⟨hc, Or.inl ⟨by omega, by omega⟩⟩⟩

theorem spSlantedVert_A (p : SlantedParams) (r : Nat) :
    spSlantedVert p (vertA r) = true ↔ p.rL ≤ r ∧ r ≤ p.rR := by
  unfold spSlantedVert vertA
  have hm : (3 * r) % 3 = 0 := by omega
  have hd : (3 * r) / 3 = r := by omega
  simp [hm, hd]

theorem spSlantedVert_B (p : SlantedParams) (j : Nat) :
    spSlantedVert p (vertB j) = true ↔ j < p.kB := by
  unfold spSlantedVert vertB
  have hm : (3 * j + 1) % 3 = 1 := by omega
  have hd : (3 * j + 1) / 3 = j := by omega
  simp [hm, hd]

theorem spSlantedVert_C (p : SlantedParams) (s : Nat) :
    spSlantedVert p (vertC s) = true ↔ p.sL ≤ s ∧ s ≤ p.sR := by
  unfold spSlantedVert vertC
  have hm : (3 * s + 2) % 3 = 2 := by omega
  have hd : (3 * s + 2) / 3 = s := by omega
  simp [hm, hd]

theorem spSlantedEdge_AA (p : SlantedParams) (r₁ r₂ : Nat) :
    spSlantedEdge p (vertA r₁) (vertA r₂) = true ↔
      (p.rL ≤ r₁ ∧ r₁ ≤ p.rR) ∧ (p.rL ≤ r₂ ∧ r₂ ≤ p.rR) ∧ (r₁ + 1 = r₂ ∨ r₂ + 1 = r₁) := by
  unfold spSlantedEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, spSlantedVert_A]
  unfold vertA vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨_, h | h⟩ | ⟨⟨_, h⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega
  · rintro ⟨h1, h2, h | h⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inl (by omega)⟩)))))⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inr (by omega)⟩)))))⟩

theorem spSlantedEdge_BB (p : SlantedParams) (j₁ j₂ : Nat) :
    spSlantedEdge p (vertB j₁) (vertB j₂) = true ↔
      j₁ < p.kB ∧ j₂ < p.kB ∧ (j₁ + 1 = j₂ ∨ j₂ + 1 = j₁) := by
  unfold spSlantedEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, spSlantedVert_B]
  unfold vertA vertB vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨_, h | h⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> omega
  · rintro ⟨h1, h2, h | h⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inl (by omega)⟩)))))⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inr (by omega)⟩)))))⟩

theorem spSlantedEdge_CC (p : SlantedParams) (s₁ s₂ : Nat) :
    spSlantedEdge p (vertC s₁) (vertC s₂) = true ↔
      (p.sL ≤ s₁ ∧ s₁ ≤ p.sR) ∧ (p.sL ≤ s₂ ∧ s₂ ≤ p.sR) ∧ (s₁ + 1 = s₂ ∨ s₂ + 1 = s₁) := by
  unfold spSlantedEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, spSlantedVert_C]
  unfold vertA vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨_, h | h⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> omega
  · rintro ⟨h1, h2, h | h⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inl (by omega)⟩)))))⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inr (by omega)⟩)))))⟩

theorem spSlantedEdge_AB (p : SlantedParams) (r j : Nat) :
    spSlantedEdge p (vertA r) (vertB j) = true ↔
      (p.rL ≤ r ∧ r ≤ p.rR) ∧ j < p.kB ∧ r = p.effTop j := by
  unfold spSlantedEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, spSlantedVert_A, spSlantedVert_B]
  unfold vertA vertB vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨h, _⟩ | ⟨_, h⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩) | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩
    · omega
    · rw [show (3 * r) / 3 = r by omega, show (3 * j + 1) / 3 = j by omega] at h
      exact h
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩)))))⟩
    rw [show (3 * r) / 3 = r by omega, show (3 * j + 1) / 3 = j by omega]
    exact h3

theorem spSlantedEdge_BC (p : SlantedParams) (j s : Nat) :
    spSlantedEdge p (vertB j) (vertC s) = true ↔
      j < p.kB ∧ (p.sL ≤ s ∧ s ≤ p.sR) ∧ s = p.effBot j := by
  unfold spSlantedEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, spSlantedVert_B, spSlantedVert_C]
  unfold vertA vertB vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, h⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
    · omega
    · omega
    · omega
    · rw [show (3 * j + 1) / 3 = j by omega, show (3 * s + 2) / 3 = s by omega] at h
      exact h
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩)))⟩
    rw [show (3 * j + 1) / 3 = j by omega, show (3 * s + 2) / 3 = s by omega]
    exact h3

theorem spSlantedEdge_AC (p : SlantedParams) (r s : Nat) :
    spSlantedEdge p (vertA r) (vertC s) = true ↔
      (p.rL ≤ r ∧ r ≤ p.rR) ∧ (p.sL ≤ s ∧ s ≤ p.sR) ∧
      ((p.cL = true ∧ r = 0 ∧ s = 0) ∨ (p.cR = true ∧ r = p.kA - 1 ∧ s = p.kC - 1)) := by
  unfold spSlantedEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, spSlantedVert_A, spSlantedVert_C]
  unfold vertA vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨h, _⟩ | ⟨⟨_, h⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨hc, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩) | ⟨hc, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Or.inl ⟨hc, by omega, by omega⟩
    · omega
    · exact Or.inr ⟨hc, by omega, by omega⟩
    · omega
  · rintro ⟨h1, h2, ⟨hc, hr, hs⟩ | ⟨hc, hr, hs⟩⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inr ⟨hc, Or.inl ⟨by omega, by omega⟩⟩)⟩
    · exact ⟨⟨h1, h2⟩, Or.inr ⟨hc, Or.inl ⟨by omega, by omega⟩⟩⟩

theorem flipTBVert_A (r : Nat) : flipTBVert (vertA r) = vertC r := by
  unfold flipTBVert vertA vertC
  have hm : (3 * r) % 3 = 0 := by omega
  have hd : (3 * r) / 3 = r := by omega
  simp [hm, hd]

theorem flipTBVert_B (j : Nat) : flipTBVert (vertB j) = vertB j := by
  unfold flipTBVert vertB
  have hm : (3 * j + 1) % 3 = 1 := by omega
  simp [hm]

theorem flipTBVert_C (s : Nat) : flipTBVert (vertC s) = vertA s := by
  unfold flipTBVert vertA vertC
  have hm : (3 * s + 2) % 3 = 2 := by omega
  have hd : (3 * s + 2) / 3 = s := by omega
  simp [hm, hd]

theorem flipTBVert_slantedEdge (p : SlantedParams) (u v : Nat) :
    slantedEdge p.flipTB (flipTBVert u) (flipTBVert v) = slantedEdge p u v := by
  apply Bool.eq_iff_iff.mpr
  have hu : u = vertA (u / 3) ∨ u = vertB (u / 3) ∨ u = vertC (u / 3) := by
    have := div3_add_mod3 u; omega
  have hv : v = vertA (v / 3) ∨ v = vertB (v / 3) ∨ v = vertC (v / 3) := by
    have := div3_add_mod3 v; omega
  have hkA : p.flipTB.kA = p.kC := rfl
  have hkC : p.flipTB.kC = p.kA := rfl
  have hkB : p.flipTB.kB = p.kB := rfl
  have hcL : p.flipTB.cL = p.cL := rfl
  have hcR : p.flipTB.cR = p.cR := rfl
  have htc : p.flipTB.tc = p.bc := rfl
  have hbc : p.flipTB.bc = p.tc := rfl
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv]
  · rw [flipTBVert_A, flipTBVert_A, slantedEdge_CC, slantedEdge_AA, hkC]
  · rw [flipTBVert_A, flipTBVert_B, slantedEdge_symm, slantedEdge_BC, slantedEdge_AB, hkB, hkC, hbc]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  · rw [flipTBVert_A, flipTBVert_C, slantedEdge_symm, slantedEdge_AC, slantedEdge_AC, hkA, hkC, hcL, hcR]
    constructor <;> rintro ⟨h1, h2, ⟨hc, ha, hb⟩ | ⟨hc, ha, hb⟩⟩
    · exact ⟨h2, h1, Or.inl ⟨hc, hb, ha⟩⟩
    · exact ⟨h2, h1, Or.inr ⟨hc, hb, ha⟩⟩
    · exact ⟨h2, h1, Or.inl ⟨hc, hb, ha⟩⟩
    · exact ⟨h2, h1, Or.inr ⟨hc, hb, ha⟩⟩
  · rw [flipTBVert_B, flipTBVert_A, slantedEdge_BC, slantedEdge_symm, slantedEdge_AB, hkB, hkC, hbc]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  · rw [flipTBVert_B, flipTBVert_B, slantedEdge_BB, slantedEdge_BB, hkB]
  · rw [flipTBVert_B, flipTBVert_C, slantedEdge_symm, slantedEdge_AB, slantedEdge_BC, hkA, hkB, htc]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  · rw [flipTBVert_C, flipTBVert_A, slantedEdge_AC, slantedEdge_symm, slantedEdge_AC, hkA, hkC, hcL, hcR]
    constructor <;> rintro ⟨h1, h2, ⟨hc, ha, hb⟩ | ⟨hc, ha, hb⟩⟩
    · exact ⟨h2, h1, Or.inl ⟨hc, hb, ha⟩⟩
    · exact ⟨h2, h1, Or.inr ⟨hc, hb, ha⟩⟩
    · exact ⟨h2, h1, Or.inl ⟨hc, hb, ha⟩⟩
    · exact ⟨h2, h1, Or.inr ⟨hc, hb, ha⟩⟩
  · rw [flipTBVert_C, flipTBVert_B, slantedEdge_AB, slantedEdge_symm, slantedEdge_BC, hkA, hkB, htc]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  · rw [flipTBVert_C, flipTBVert_C, slantedEdge_AA, slantedEdge_CC, hkA]

theorem flipTBVert_spSlantedEdge (p : SlantedParams) (u v : Nat) :
    spSlantedEdge p.flipTB (flipTBVert u) (flipTBVert v) = spSlantedEdge p u v := by
  apply Bool.eq_iff_iff.mpr
  have hu : u = vertA (u / 3) ∨ u = vertB (u / 3) ∨ u = vertC (u / 3) := by
    have := div3_add_mod3 u; omega
  have hv : v = vertA (v / 3) ∨ v = vertB (v / 3) ∨ v = vertC (v / 3) := by
    have := div3_add_mod3 v; omega
  have hrL : p.flipTB.rL = p.sL := rfl
  have hrR : p.flipTB.rR = p.sR := rfl
  have hsL : p.flipTB.sL = p.rL := rfl
  have hsR : p.flipTB.sR = p.rR := rfl
  have hkA : p.flipTB.kA = p.kC := rfl
  have hkC : p.flipTB.kC = p.kA := rfl
  have hkB : p.flipTB.kB = p.kB := rfl
  have hcL : p.flipTB.cL = p.cL := rfl
  have hcR : p.flipTB.cR = p.cR := rfl
  have heT : ∀ j, p.flipTB.effTop j = p.effBot j := fun _ => rfl
  have heB : ∀ j, p.flipTB.effBot j = p.effTop j := fun _ => rfl
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv]
  · rw [flipTBVert_A, flipTBVert_A, spSlantedEdge_CC, spSlantedEdge_AA, hsL, hsR]
  · rw [flipTBVert_A, flipTBVert_B, spSlantedEdge_symm, spSlantedEdge_BC, spSlantedEdge_AB, hkB, hsL, hsR, heB]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  · rw [flipTBVert_A, flipTBVert_C, spSlantedEdge_symm, spSlantedEdge_AC, spSlantedEdge_AC, hrL, hrR, hsL, hsR, hkA, hkC, hcL, hcR]
    constructor <;> rintro ⟨h1, h2, ⟨hc, ha, hb⟩ | ⟨hc, ha, hb⟩⟩
    · exact ⟨h2, h1, Or.inl ⟨hc, hb, ha⟩⟩
    · exact ⟨h2, h1, Or.inr ⟨hc, hb, ha⟩⟩
    · exact ⟨h2, h1, Or.inl ⟨hc, hb, ha⟩⟩
    · exact ⟨h2, h1, Or.inr ⟨hc, hb, ha⟩⟩
  · rw [flipTBVert_B, flipTBVert_A, spSlantedEdge_BC, spSlantedEdge_symm, spSlantedEdge_AB, hkB, hsL, hsR, heB]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  · rw [flipTBVert_B, flipTBVert_B, spSlantedEdge_BB, spSlantedEdge_BB, hkB]
  · rw [flipTBVert_B, flipTBVert_C, spSlantedEdge_symm, spSlantedEdge_AB, spSlantedEdge_BC, hrL, hrR, hkB, heT]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  · rw [flipTBVert_C, flipTBVert_A, spSlantedEdge_AC, spSlantedEdge_symm, spSlantedEdge_AC, hrL, hrR, hsL, hsR, hkA, hkC, hcL, hcR]
    constructor <;> rintro ⟨h1, h2, ⟨hc, ha, hb⟩ | ⟨hc, ha, hb⟩⟩
    · exact ⟨h2, h1, Or.inl ⟨hc, hb, ha⟩⟩
    · exact ⟨h2, h1, Or.inr ⟨hc, hb, ha⟩⟩
    · exact ⟨h2, h1, Or.inl ⟨hc, hb, ha⟩⟩
    · exact ⟨h2, h1, Or.inr ⟨hc, hb, ha⟩⟩
  · rw [flipTBVert_C, flipTBVert_B, spSlantedEdge_AB, spSlantedEdge_symm, spSlantedEdge_BC, hrL, hrR, hkB, heT]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  · rw [flipTBVert_C, flipTBVert_C, spSlantedEdge_AA, spSlantedEdge_CC, hrL, hrR]

/-- `GraphIso` between `slantedGrid p` and `slantedGrid p.flipTB`. -/
def slantedGrid_flipTBIso (p : SlantedParams) :
    GraphIso (slantedGrid p) (slantedGrid p.flipTB) where
  toFun := flipTBVert
  invFun := flipTBVert
  left_inv x _ := flipTBVert_invol x
  right_inv y _ := flipTBVert_invol y
  map_mem x hx := by
    simp only [slantedGrid, List.mem_filter, List.mem_range] at hx ⊢
    have hv := flipTBVert_slantedVert p x
    refine ⟨?_, by rw [hv]; exact hx.2⟩
    have hkB : p.flipTB.kB = p.kB := rfl
    rw [hkB]
    unfold flipTBVert vertA vertC
    by_cases h0 : x % 3 = 0
    · simp [h0]; omega
    · by_cases h2 : x % 3 = 2
      · simp [h2]; omega
      · simp [h0, h2]; omega
  inv_mem y hy := by
    simp only [slantedGrid, List.mem_filter, List.mem_range] at hy ⊢
    have hv := flipTBVert_slantedVert p (flipTBVert y)
    rw [flipTBVert_invol] at hv
    refine ⟨?_, by rw [← hv]; exact hy.2⟩
    have hkB : p.flipTB.kB = p.kB := rfl
    rw [hkB] at hy
    unfold flipTBVert vertA vertC
    by_cases h0 : y % 3 = 0
    · simp [h0]; omega
    · by_cases h2 : y % 3 = 2
      · simp [h2]; omega
      · simp [h0, h2]; omega
  map_mult x _ y _ := by
    simp only [slantedGrid, flipTBVert_slantedEdge]

/-- `GraphIso` between `spSlantedGrid p` and `spSlantedGrid p.flipTB`. -/
def spSlantedGrid_flipTBIso (p : SlantedParams) :
    GraphIso (spSlantedGrid p) (spSlantedGrid p.flipTB) where
  toFun := flipTBVert
  invFun := flipTBVert
  left_inv x _ := flipTBVert_invol x
  right_inv y _ := flipTBVert_invol y
  map_mem x hx := by
    simp only [spSlantedGrid, List.mem_filter, List.mem_range] at hx ⊢
    have hv := flipTBVert_spSlantedVert p x
    refine ⟨?_, by rw [hv]; exact hx.2⟩
    have hkB : p.flipTB.kB = p.kB := rfl
    rw [hkB]
    unfold flipTBVert vertA vertC
    by_cases h0 : x % 3 = 0
    · simp [h0]; omega
    · by_cases h2 : x % 3 = 2
      · simp [h2]; omega
      · simp [h0, h2]; omega
  inv_mem y hy := by
    simp only [spSlantedGrid, List.mem_filter, List.mem_range] at hy ⊢
    have hv := flipTBVert_spSlantedVert p (flipTBVert y)
    rw [flipTBVert_invol] at hv
    refine ⟨?_, by rw [← hv]; exact hy.2⟩
    have hkB : p.flipTB.kB = p.kB := rfl
    rw [hkB] at hy
    unfold flipTBVert vertA vertC
    by_cases h0 : y % 3 = 0
    · simp [h0]; omega
    · by_cases h2 : y % 3 = 2
      · simp [h2]; omega
      · simp [h0, h2]; omega
  map_mult x _ y _ := by
    simp only [spSlantedGrid, flipTBVert_spSlantedEdge]

/-- Key reversal identity for `rowIdx`. -/
theorem rowIdx_rev (f : Nat → Bool) (n : Nat) :
    ∀ j ≤ n, rowIdx (fun i => f (n - 1 - i)) j + rowIdx f (n - j) = rowIdx f n := by
  intro j
  induction j with
  | zero => intro _; simp [rowIdx]
  | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have h1 : n - j = (n - (j + 1)) + 1 := by omega
      have h2 : n - (j + 1) = n - 1 - j := by omega
      rw [h1, rowIdx, h2] at ih'
      rw [rowIdx, h2]
      omega

/-- Reverse columns left-to-right. -/
def SlantedParams.flipLR (p : SlantedParams) : SlantedParams :=
  ⟨p.kB, p.hkB,
   fun i => p.tc (p.kB - 2 - i),
   fun i => p.bc (p.kB - 2 - i),
   p.cR, p.cL⟩

theorem SlantedParams.flipLR_kA (p : SlantedParams) : p.flipLR.kA = p.kA := by
  unfold SlantedParams.kA SlantedParams.flipLR
  dsimp only
  have h := rowIdx_rev p.tc (p.kB - 1) (p.kB - 1) (Nat.le_refl _)
  simp only [Nat.sub_self, rowIdx, Nat.add_zero] at h
  have heq : (fun i => p.tc (p.kB - 2 - i)) = (fun i => p.tc (p.kB - 1 - 1 - i)) := by
    funext i; congr 1
  rw [heq, h]

theorem SlantedParams.flipLR_kC (p : SlantedParams) : p.flipLR.kC = p.kC := by
  unfold SlantedParams.kC SlantedParams.flipLR
  dsimp only
  have h := rowIdx_rev p.bc (p.kB - 1) (p.kB - 1) (Nat.le_refl _)
  simp only [Nat.sub_self, rowIdx, Nat.add_zero] at h
  have heq : (fun i => p.bc (p.kB - 2 - i)) = (fun i => p.bc (p.kB - 1 - 1 - i)) := by
    funext i; congr 1
  rw [heq, h]

theorem SlantedParams.flipLR_score (p : SlantedParams) : p.flipLR.score = p.score := by
  unfold SlantedParams.score
  rw [p.flipLR_kA, p.flipLR_kC]
  dsimp only [SlantedParams.flipLR]
  omega

/-- Vertex involution reversing each row left-to-right. -/
def flipLRVert (p : SlantedParams) (v : Nat) : Nat :=
  if v % 3 == 0 then vertA (p.kA - 1 - v / 3)
  else if v % 3 == 1 then vertB (p.kB - 1 - v / 3)
  else vertC (p.kC - 1 - v / 3)

theorem flipLRVert_invol (p : SlantedParams) (v : Nat) (hv : slantedVert p v = true) :
    flipLRVert p (flipLRVert p v) = v := by
  unfold slantedVert at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  unfold flipLRVert vertA vertB vertC
  rcases hv with (⟨h0, hlt⟩ | ⟨h1, hlt⟩) | ⟨h2, hlt⟩
  · simp [h0, show ∀ n, (3 * n) % 3 = 0 by omega, show ∀ n, (3 * n) / 3 = n by omega]; omega
  · simp [h1, show ∀ n, (3 * n + 1) % 3 = 1 by omega, show ∀ n, (3 * n + 1) / 3 = n by omega]; omega
  · simp [h2, show ∀ n, (3 * n + 2) % 3 = 2 by omega, show ∀ n, (3 * n + 2) / 3 = n by omega]; omega

theorem flipLRVert_eq_flipLR (p : SlantedParams) (v : Nat) :
    flipLRVert p.flipLR v = flipLRVert p v := by
  unfold flipLRVert
  rw [p.flipLR_kA, p.flipLR_kC]
  rfl

theorem flipLRVert_slantedVert (p : SlantedParams) (v : Nat) (hv : slantedVert p v = true) :
    slantedVert p.flipLR (flipLRVert p v) = true := by
  unfold slantedVert at hv ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv ⊢
  rw [p.flipLR_kA, p.flipLR_kC]
  dsimp only [SlantedParams.flipLR]
  unfold flipLRVert vertA vertB vertC
  rcases hv with (⟨h0, hlt⟩ | ⟨h1, hlt⟩) | ⟨h2, hlt⟩
  · simp [h0]; omega
  · simp [h1]; omega
  · simp [h2]; omega

theorem flipLRVert_A (p : SlantedParams) (r : Nat) :
    flipLRVert p (vertA r) = vertA (p.kA - 1 - r) := by
  unfold flipLRVert vertA
  have hm : (3 * r) % 3 = 0 := by omega
  have hd : (3 * r) / 3 = r := by omega
  simp [hm, hd]

theorem flipLRVert_B (p : SlantedParams) (j : Nat) :
    flipLRVert p (vertB j) = vertB (p.kB - 1 - j) := by
  unfold flipLRVert vertB
  have hm : (3 * j + 1) % 3 = 1 := by omega
  have hd : (3 * j + 1) / 3 = j := by omega
  simp [hm, hd]

theorem flipLRVert_C (p : SlantedParams) (s : Nat) :
    flipLRVert p (vertC s) = vertC (p.kC - 1 - s) := by
  unfold flipLRVert vertC
  have hm : (3 * s + 2) % 3 = 2 := by omega
  have hd : (3 * s + 2) / 3 = s := by omega
  simp [hm, hd]

theorem flipLRVert_slantedEdge (p : SlantedParams) (u v : Nat)
    (hu : slantedVert p u = true) (hv : slantedVert p v = true) :
    slantedEdge p.flipLR (flipLRVert p u) (flipLRVert p v) = slantedEdge p u v := by
  apply Bool.eq_iff_iff.mpr
  have hrevA : ∀ j < p.kB, rowIdx p.flipLR.tc (p.kB - 1 - j) = p.kA - 1 - rowIdx p.tc j := by
    intro j hj
    have hr := rowIdx_rev p.tc (p.kB - 1) (p.kB - 1 - j) (by omega)
    have hsub : p.kB - 1 - (p.kB - 1 - j) = j := by omega
    rw [hsub] at hr
    have heq : p.flipLR.tc = (fun i => p.tc (p.kB - 1 - 1 - i)) := by
      funext i; dsimp only [SlantedParams.flipLR]; congr 1
    rw [heq]; unfold SlantedParams.kA; omega
  have hrevC : ∀ j < p.kB, rowIdx p.flipLR.bc (p.kB - 1 - j) = p.kC - 1 - rowIdx p.bc j := by
    intro j hj
    have hr := rowIdx_rev p.bc (p.kB - 1) (p.kB - 1 - j) (by omega)
    have hsub : p.kB - 1 - (p.kB - 1 - j) = j := by omega
    rw [hsub] at hr
    have heq : p.flipLR.bc = (fun i => p.bc (p.kB - 1 - 1 - i)) := by
      funext i; dsimp only [SlantedParams.flipLR]; congr 1
    rw [heq]; unfold SlantedParams.kC; omega
  have htc_le : ∀ j < p.kB, rowIdx p.tc j < p.kA := by
    intro j hj; unfold SlantedParams.kA; have := rowIdx_mono p.tc (show j ≤ p.kB - 1 by omega); omega
  have hbc_le : ∀ j < p.kB, rowIdx p.bc j < p.kC := by
    intro j hj; unfold SlantedParams.kC; have := rowIdx_mono p.bc (show j ≤ p.kB - 1 by omega); omega
  have hkA := p.flipLR_kA
  have hkC := p.flipLR_kC
  have hkB : p.flipLR.kB = p.kB := rfl
  have hcL : p.flipLR.cL = p.cR := rfl
  have hcR : p.flipLR.cR = p.cL := rfl
  have hu3 : u = vertA (u / 3) ∨ u = vertB (u / 3) ∨ u = vertC (u / 3) := by
    have := div3_add_mod3 u; omega
  have hv3 : v = vertA (v / 3) ∨ v = vertB (v / 3) ∨ v = vertC (v / 3) := by
    have := div3_add_mod3 v; omega
  rcases hu3 with hu3 | hu3 | hu3 <;> rcases hv3 with hv3 | hv3 | hv3 <;> (rw [hu3] at hu ⊢; rw [hv3] at hv ⊢)
  · rw [slantedVert_A] at hu hv; rw [flipLRVert_A, flipLRVert_A, slantedEdge_AA, slantedEdge_AA, hkA]; omega
  · rw [slantedVert_A] at hu; rw [slantedVert_B] at hv
    rw [flipLRVert_A, flipLRVert_B, slantedEdge_AB, slantedEdge_AB, hkA, hkB, hrevA _ hv]
    have := htc_le _ hv; omega
  · rw [slantedVert_A] at hu; rw [slantedVert_C] at hv
    rw [flipLRVert_A, flipLRVert_C, slantedEdge_AC, slantedEdge_AC, hkA, hkC, hcL, hcR]
    constructor <;> rintro ⟨_, _, ⟨hc, h1, h2⟩ | ⟨hc, h1, h2⟩⟩
    · exact ⟨hu, hv, Or.inr ⟨hc, by omega, by omega⟩⟩
    · exact ⟨hu, hv, Or.inl ⟨hc, by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, Or.inr ⟨hc, by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, Or.inl ⟨hc, by omega, by omega⟩⟩
  · rw [slantedVert_B] at hu; rw [slantedVert_A] at hv
    rw [flipLRVert_B, flipLRVert_A, slantedEdge_symm, slantedEdge_AB, slantedEdge_symm, slantedEdge_AB, hkA, hkB, hrevA _ hu]
    have := htc_le _ hu; omega
  · rw [slantedVert_B] at hu hv; rw [flipLRVert_B, flipLRVert_B, slantedEdge_BB, slantedEdge_BB, hkB]; omega
  · rw [slantedVert_B] at hu; rw [slantedVert_C] at hv
    rw [flipLRVert_B, flipLRVert_C, slantedEdge_BC, slantedEdge_BC, hkB, hkC, hrevC _ hu]
    have := hbc_le _ hu; omega
  · rw [slantedVert_C] at hu; rw [slantedVert_A] at hv
    rw [flipLRVert_C, flipLRVert_A, slantedEdge_symm, slantedEdge_AC, slantedEdge_symm, slantedEdge_AC, hkA, hkC, hcL, hcR]
    constructor <;> rintro ⟨_, _, ⟨hc, h1, h2⟩ | ⟨hc, h1, h2⟩⟩
    · exact ⟨hv, hu, Or.inr ⟨hc, by omega, by omega⟩⟩
    · exact ⟨hv, hu, Or.inl ⟨hc, by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, Or.inr ⟨hc, by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, Or.inl ⟨hc, by omega, by omega⟩⟩
  · rw [slantedVert_C] at hu; rw [slantedVert_B] at hv
    rw [flipLRVert_C, flipLRVert_B, slantedEdge_symm, slantedEdge_BC, slantedEdge_symm, slantedEdge_BC, hkB, hkC, hrevC _ hv]
    have := hbc_le _ hv; omega
  · rw [slantedVert_C] at hu hv; rw [flipLRVert_C, flipLRVert_C, slantedEdge_CC, slantedEdge_CC, hkC]; omega

/-- `GraphIso` between `slantedGrid p` and `slantedGrid p.flipLR`. -/
def slantedGrid_flipLRIso (p : SlantedParams) :
    GraphIso (slantedGrid p) (slantedGrid p.flipLR) where
  toFun := flipLRVert p
  invFun := flipLRVert p
  left_inv x hx := flipLRVert_invol p x (List.mem_filter.mp hx).2
  right_inv y hy := by
    have h1 := flipLRVert_invol p.flipLR y (List.mem_filter.mp hy).2
    rw [flipLRVert_eq_flipLR, flipLRVert_eq_flipLR] at h1
    exact h1
  map_mem x hx := by
    simp only [slantedGrid, List.mem_filter, List.mem_range] at hx ⊢
    have hv := flipLRVert_slantedVert p x hx.2
    refine ⟨?_, hv⟩
    unfold slantedVert at hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    have hA := p.flipLR.kA_le_kB; have hC := p.flipLR.kC_le_kB
    omega
  inv_mem y hy := by
    simp only [slantedGrid, List.mem_filter, List.mem_range] at hy ⊢
    have hv : slantedVert p (flipLRVert p y) = true := by
      have h1 := flipLRVert_slantedVert p.flipLR y hy.2
      rw [flipLRVert_eq_flipLR] at h1
      have hfl : p.flipLR.flipLR.kA = p.kA ∧ p.flipLR.flipLR.kC = p.kC := by
        rw [SlantedParams.flipLR_kA, SlantedParams.flipLR_kC, p.flipLR_kA, p.flipLR_kC]; exact ⟨rfl, rfl⟩
      unfold slantedVert at h1 ⊢
      rw [hfl.1, hfl.2] at h1
      exact h1
    refine ⟨?_, hv⟩
    unfold slantedVert at hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    have hA := p.kA_le_kB; have hC := p.kC_le_kB
    omega
  map_mult x hx y hy := by
    simp only [slantedGrid]
    rw [flipLRVert_slantedEdge p x y (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2]

theorem spSlantedVert_imp_slantedVert (p : SlantedParams) (v : Nat)
    (hv : spSlantedVert p v = true) : slantedVert p v = true := by
  unfold spSlantedVert at hv
  unfold slantedVert
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv ⊢
  have hrR : p.rR < p.kA := by unfold SlantedParams.rR; have := p.kA_pos; split <;> omega
  have hsR : p.sR < p.kC := by unfold SlantedParams.sR; have := p.kC_pos; split <;> omega
  omega

theorem SlantedParams.flipLR_redLT (p : SlantedParams) : p.flipLR.redLT = p.redRT := by
  unfold SlantedParams.redLT SlantedParams.redRT SlantedParams.flipLR
  simp only [Nat.sub_zero]

theorem SlantedParams.flipLR_redRT (p : SlantedParams) : p.flipLR.redRT = p.redLT := by
  unfold SlantedParams.redLT SlantedParams.redRT SlantedParams.flipLR
  dsimp only
  have : p.kB - 2 - (p.kB - 2) = 0 := by omega
  rw [this]

theorem SlantedParams.flipLR_redLB (p : SlantedParams) : p.flipLR.redLB = p.redRB := by
  unfold SlantedParams.redLB SlantedParams.redRB SlantedParams.flipLR
  dsimp only
  simp only [Nat.sub_zero]

theorem SlantedParams.flipLR_redRB (p : SlantedParams) : p.flipLR.redRB = p.redLB := by
  unfold SlantedParams.redLB SlantedParams.redRB SlantedParams.flipLR
  dsimp only
  have : p.kB - 2 - (p.kB - 2) = 0 := by omega
  rw [this]

theorem flipLRVert_spSlantedVert (p : SlantedParams) (v : Nat) (hv : spSlantedVert p v = true) :
    spSlantedVert p.flipLR (flipLRVert p v) = true := by
  have hsv := spSlantedVert_imp_slantedVert p v hv
  unfold spSlantedVert at hv ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv ⊢
  unfold SlantedParams.rL SlantedParams.rR SlantedParams.sL SlantedParams.sR at hv ⊢
  rw [p.flipLR_redLT, p.flipLR_redRT, p.flipLR_redLB, p.flipLR_redRB, p.flipLR_kA, p.flipLR_kC]
  dsimp only [SlantedParams.flipLR]
  unfold flipLRVert vertA vertB vertC
  have hA := p.kA_pos; have hC := p.kC_pos
  rcases hv with (⟨⟨h0, hlo⟩, hhi⟩ | ⟨h1, hlt⟩) | ⟨⟨h2, hlo⟩, hhi⟩
  · simp only [h0, beq_self_eq_true, ↓reduceIte,
      show ∀ n, (3 * n) % 3 = 0 by omega, show ∀ n, (3 * n) / 3 = n by omega]
    have hLT_lt : p.redLT = true → 2 ≤ p.kA := by
      intro h; unfold SlantedParams.redLT at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      unfold SlantedParams.kA
      have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, h.2]
      have hm := rowIdx_mono p.tc (show 1 ≤ p.kB - 1 by have := p.hkB; omega); omega
    have hRT_lt : p.redRT = true → 2 ≤ p.kA := by
      intro h; unfold SlantedParams.redRT at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      unfold SlantedParams.kA
      have hstep : p.kB - 1 = (p.kB - 2) + 1 := by have := p.hkB; omega
      rw [hstep, rowIdx, h.2]; simp
    cases h1 : p.redLT <;> cases h2 : p.redRT <;> simp [h1, h2] at hlo hhi ⊢ <;>
      (try have := hLT_lt h1) <;> (try have := hRT_lt h2) <;> omega
  · simp [h1]; omega
  · simp only [h2, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, beq_iff_eq, ↓reduceIte,
      show ∀ n, (3 * n + 2) % 3 = 2 by omega, show ∀ n, (3 * n + 2) / 3 = n by omega]
    have hLB_lt : p.redLB = true → 2 ≤ p.kC := by
      intro h; unfold SlantedParams.redLB at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      unfold SlantedParams.kC
      have h01 : rowIdx p.bc 1 = 1 := by simp [rowIdx, h.2]
      have hm := rowIdx_mono p.bc (show 1 ≤ p.kB - 1 by have := p.hkB; omega); omega
    have hRB_lt : p.redRB = true → 2 ≤ p.kC := by
      intro h; unfold SlantedParams.redRB at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      unfold SlantedParams.kC
      have hstep : p.kB - 1 = (p.kB - 2) + 1 := by have := p.hkB; omega
      rw [hstep, rowIdx, h.2]; simp
    cases h1 : p.redLB <;> cases h2 : p.redRB <;> simp [h1, h2] at hlo hhi ⊢ <;>
      (try have := hLB_lt h1) <;> (try have := hRB_lt h2) <;> omega

theorem flipLRVert_spSlantedEdge (p : SlantedParams) (u v : Nat)
    (hu : spSlantedVert p u = true) (hv : spSlantedVert p v = true) :
    spSlantedEdge p.flipLR (flipLRVert p u) (flipLRVert p v) = spSlantedEdge p u v := by
  have hrevEffA : ∀ j < p.kB, p.flipLR.effTop (p.kB - 1 - j) = p.kA - 1 - p.effTop j := by
    intro j hj
    unfold SlantedParams.effTop
    rw [p.flipLR_redLT, p.flipLR_redRT, p.flipLR_kA]
    have hkB := p.hkB
    have hA := p.kA_pos
    have hrevA : rowIdx p.flipLR.tc (p.kB - 1 - j) = p.kA - 1 - rowIdx p.tc j := by
      have hr := rowIdx_rev p.tc (p.kB - 1) (p.kB - 1 - j) (by omega)
      have hsub : p.kB - 1 - (p.kB - 1 - j) = j := by omega
      rw [hsub] at hr
      have heq : p.flipLR.tc = (fun i => p.tc (p.kB - 1 - 1 - i)) := by
        funext i; dsimp only [SlantedParams.flipLR]; congr 1
      rw [heq]; unfold SlantedParams.kA; omega
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : p.kB - 1 - 0 = p.kB - 1 := by omega
      have h2 : p.kB - 1 ≠ 0 := by omega
      have h3 : (p.kB - 1 == 0) = false := by simp [h2]
      have h4 : (0 == p.kB - 1) = false := by simp [Ne.symm h2]
      have hflkB : p.flipLR.kB = p.kB := rfl
      rw [h1, hflkB]
      simp only [h3, h4, beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      cases hLT : p.redLT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simpa [h1] using hrevA
      · simp only [↓reduceIte]
        have hkA2 : 2 ≤ p.kA := by
          unfold SlantedParams.redLT at hLT
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLT
          unfold SlantedParams.kA
          have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, hLT.2]
          have hm := rowIdx_mono p.tc (show 1 ≤ p.kB - 1 by omega)
          omega
        omega
    · by_cases hjk : j = p.kB - 1
      · subst hjk
        have h1 : p.kB - 1 - (p.kB - 1) = 0 := by omega
        have h2 : p.kB - 1 ≠ 0 := by omega
        have h3 : (p.kB - 1 == 0) = false := by simp [h2]
        have h4 : (0 == p.kB - 1) = false := by simp [Ne.symm h2]
        have hflkB : p.flipLR.kB = p.kB := rfl
        rw [h1, hflkB]
        simp only [h3, h4, beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        cases hRT : p.redRT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simpa [h1] using hrevA
        · simp only [↓reduceIte]
          have hkA2 : 2 ≤ p.kA := by
            unfold SlantedParams.redRT at hRT
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRT
            unfold SlantedParams.kA
            have hstep : p.kB - 1 = (p.kB - 2) + 1 := by omega
            rw [hstep, rowIdx, hRT.2]; simp
          omega
      · have hne1 : p.kB - 1 - j ≠ 0 := by omega
        have hne2 : p.kB - 1 - j ≠ p.kB - 1 := by omega
        have hflkB : p.flipLR.kB = p.kB := rfl
        rw [hflkB]
        simp only [show (p.kB - 1 - j == 0) = false by simp [hne1],
          show (p.kB - 1 - j == p.kB - 1) = false by simp [hne2],
          show (j == 0) = false by simp [hj0], show (j == p.kB - 1) = false by simp [hjk],
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hrevA
  have hrevEffC : ∀ j < p.kB, p.flipLR.effBot (p.kB - 1 - j) = p.kC - 1 - p.effBot j := by
    intro j hj
    unfold SlantedParams.effBot
    rw [p.flipLR_redLB, p.flipLR_redRB, p.flipLR_kC]
    have hkB := p.hkB
    have hrevC : rowIdx p.flipLR.bc (p.kB - 1 - j) = p.kC - 1 - rowIdx p.bc j := by
      have hr := rowIdx_rev p.bc (p.kB - 1) (p.kB - 1 - j) (by omega)
      have hsub : p.kB - 1 - (p.kB - 1 - j) = j := by omega
      rw [hsub] at hr
      have heq : p.flipLR.bc = (fun i => p.bc (p.kB - 1 - 1 - i)) := by
        funext i; dsimp only [SlantedParams.flipLR]; congr 1
      rw [heq]; unfold SlantedParams.kC; omega
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : p.kB - 1 - 0 = p.kB - 1 := by omega
      have h2 : p.kB - 1 ≠ 0 := by omega
      have h3 : (p.kB - 1 == 0) = false := by simp [h2]
      have h4 : (0 == p.kB - 1) = false := by simp [Ne.symm h2]
      have hflkB : p.flipLR.kB = p.kB := rfl
      rw [h1, hflkB]
      simp only [h3, h4, beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      cases hLB : p.redLB
      · simp only [Bool.false_eq_true, ↓reduceIte]; simpa [h1] using hrevC
      · simp only [↓reduceIte]
        have hkC2 : 2 ≤ p.kC := by
          unfold SlantedParams.redLB at hLB
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLB
          unfold SlantedParams.kC
          have h01 : rowIdx p.bc 1 = 1 := by simp [rowIdx, hLB.2]
          have hm := rowIdx_mono p.bc (show 1 ≤ p.kB - 1 by omega)
          omega
        omega
    · by_cases hjk : j = p.kB - 1
      · subst hjk
        have h1 : p.kB - 1 - (p.kB - 1) = 0 := by omega
        have h2 : p.kB - 1 ≠ 0 := by omega
        have h3 : (p.kB - 1 == 0) = false := by simp [h2]
        have h4 : (0 == p.kB - 1) = false := by simp [Ne.symm h2]
        have hflkB : p.flipLR.kB = p.kB := rfl
        rw [h1, hflkB]
        simp only [h3, h4, beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        cases hRB : p.redRB
        · simp only [Bool.false_eq_true, ↓reduceIte]; simpa [h1] using hrevC
        · simp only [↓reduceIte]
          have hkC2 : 2 ≤ p.kC := by
            unfold SlantedParams.redRB at hRB
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRB
            unfold SlantedParams.kC
            have hstep : p.kB - 1 = (p.kB - 2) + 1 := by omega
            rw [hstep, rowIdx, hRB.2]; simp
          omega
      · have hne1 : p.kB - 1 - j ≠ 0 := by omega
        have hne2 : p.kB - 1 - j ≠ p.kB - 1 := by omega
        have hflkB : p.flipLR.kB = p.kB := rfl
        rw [hflkB]
        simp only [show (p.kB - 1 - j == 0) = false by simp [hne1],
          show (p.kB - 1 - j == p.kB - 1) = false by simp [hne2],
          show (j == 0) = false by simp [hj0], show (j == p.kB - 1) = false by simp [hjk],
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hrevC
  have heffA_lt : ∀ j < p.kB, p.effTop j < p.kA := by
    intro j hj
    unfold SlantedParams.effTop
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      unfold SlantedParams.redLT at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      unfold SlantedParams.kA
      have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, h.2.2]
      have hm := rowIdx_mono p.tc (show 1 ≤ p.kB - 1 by have := p.hkB; omega)
      omega
    · split
      · have := p.kA_pos; omega
      · unfold SlantedParams.kA; have := rowIdx_mono p.tc (show j ≤ p.kB - 1 by omega); omega
  have heffC_lt : ∀ j < p.kB, p.effBot j < p.kC := by
    intro j hj
    unfold SlantedParams.effBot
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      unfold SlantedParams.redLB at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      unfold SlantedParams.kC
      have h01 : rowIdx p.bc 1 = 1 := by simp [rowIdx, h.2.2]
      have hm := rowIdx_mono p.bc (show 1 ≤ p.kB - 1 by have := p.hkB; omega)
      omega
    · split
      · have := p.kC_pos; omega
      · unfold SlantedParams.kC; have := rowIdx_mono p.bc (show j ≤ p.kB - 1 by omega); omega
  have hu' := flipLRVert_spSlantedVert p u hu
  have hv' := flipLRVert_spSlantedVert p v hv
  have hkA := p.flipLR_kA
  have hkC := p.flipLR_kC
  have hkB : p.flipLR.kB = p.kB := rfl
  have hcL : p.flipLR.cL = p.cR := rfl
  have hcR : p.flipLR.cR = p.cL := rfl
  have hrR_lt : p.rR < p.kA := by unfold SlantedParams.rR; have := p.kA_pos; split <;> omega
  have hsR_lt : p.sR < p.kC := by unfold SlantedParams.sR; have := p.kC_pos; split <;> omega
  have hu3 : u = vertA (u / 3) ∨ u = vertB (u / 3) ∨ u = vertC (u / 3) := by
    have := div3_add_mod3 u; omega
  have hv3 : v = vertA (v / 3) ∨ v = vertB (v / 3) ∨ v = vertC (v / 3) := by
    have := div3_add_mod3 v; omega
  apply Bool.eq_iff_iff.mpr
  rcases hu3 with hu3 | hu3 | hu3 <;> rcases hv3 with hv3 | hv3 | hv3 <;> (rw [hu3] at hu hu' ⊢; rw [hv3] at hv hv' ⊢)
  · rw [flipLRVert_A] at hu' ⊢; rw [flipLRVert_A] at hv' ⊢
    rw [spSlantedVert_A] at hu hv hu' hv'
    rw [spSlantedEdge_AA, spSlantedEdge_AA]; omega
  · rw [flipLRVert_A] at hu' ⊢; rw [flipLRVert_B] at hv' ⊢
    rw [spSlantedVert_A] at hu hu'; rw [spSlantedVert_B] at hv hv'
    rw [spSlantedEdge_AB, spSlantedEdge_AB, hrevEffA _ hv]
    have := heffA_lt _ hv; omega
  · rw [flipLRVert_A] at hu' ⊢; rw [flipLRVert_C] at hv' ⊢
    rw [spSlantedVert_A] at hu hu'; rw [spSlantedVert_C] at hv hv'
    rw [spSlantedEdge_AC, spSlantedEdge_AC, hkA, hkC, hcL, hcR]
    constructor <;> rintro ⟨_, _, ⟨hc, h1, h2⟩ | ⟨hc, h1, h2⟩⟩
    · exact ⟨hu, hv, Or.inr ⟨hc, by omega, by omega⟩⟩
    · exact ⟨hu, hv, Or.inl ⟨hc, by omega, by omega⟩⟩
    · exact ⟨hu', hv', Or.inr ⟨hc, by omega, by omega⟩⟩
    · exact ⟨hu', hv', Or.inl ⟨hc, by omega, by omega⟩⟩
  · rw [flipLRVert_B] at hu' ⊢; rw [flipLRVert_A] at hv' ⊢
    rw [spSlantedVert_B] at hu hu'; rw [spSlantedVert_A] at hv hv'
    rw [spSlantedEdge_symm, spSlantedEdge_AB, spSlantedEdge_symm, spSlantedEdge_AB, hrevEffA _ hu]
    have := heffA_lt _ hu; omega
  · rw [flipLRVert_B] at hu' ⊢; rw [flipLRVert_B] at hv' ⊢
    rw [spSlantedVert_B] at hu hv hu' hv'
    rw [spSlantedEdge_BB, spSlantedEdge_BB]; omega
  · rw [flipLRVert_B] at hu' ⊢; rw [flipLRVert_C] at hv' ⊢
    rw [spSlantedVert_B] at hu hu'; rw [spSlantedVert_C] at hv hv'
    rw [spSlantedEdge_BC, spSlantedEdge_BC, hrevEffC _ hu]
    have := heffC_lt _ hu; omega
  · rw [flipLRVert_C] at hu' ⊢; rw [flipLRVert_A] at hv' ⊢
    rw [spSlantedVert_C] at hu hu'; rw [spSlantedVert_A] at hv hv'
    rw [spSlantedEdge_symm, spSlantedEdge_AC, spSlantedEdge_symm, spSlantedEdge_AC, hkA, hkC, hcL, hcR]
    constructor <;> rintro ⟨_, _, ⟨hc, h1, h2⟩ | ⟨hc, h1, h2⟩⟩
    · exact ⟨hv, hu, Or.inr ⟨hc, by omega, by omega⟩⟩
    · exact ⟨hv, hu, Or.inl ⟨hc, by omega, by omega⟩⟩
    · exact ⟨hv', hu', Or.inr ⟨hc, by omega, by omega⟩⟩
    · exact ⟨hv', hu', Or.inl ⟨hc, by omega, by omega⟩⟩
  · rw [flipLRVert_C] at hu' ⊢; rw [flipLRVert_B] at hv' ⊢
    rw [spSlantedVert_C] at hu hu'; rw [spSlantedVert_B] at hv hv'
    rw [spSlantedEdge_symm, spSlantedEdge_BC, spSlantedEdge_symm, spSlantedEdge_BC, hrevEffC _ hv]
    have := heffC_lt _ hv; omega
  · rw [flipLRVert_C] at hu' ⊢; rw [flipLRVert_C] at hv' ⊢
    rw [spSlantedVert_C] at hu hv hu' hv'
    rw [spSlantedEdge_CC, spSlantedEdge_CC]; omega

/-- `GraphIso` between `spSlantedGrid p` and `spSlantedGrid p.flipLR`. -/
def spSlantedGrid_flipLRIso (p : SlantedParams) :
    GraphIso (spSlantedGrid p) (spSlantedGrid p.flipLR) where
  toFun := flipLRVert p
  invFun := flipLRVert p
  left_inv x hx := flipLRVert_invol p x (spSlantedVert_imp_slantedVert p x (List.mem_filter.mp hx).2)
  right_inv y hy := by
    have h1 := flipLRVert_invol p.flipLR y (spSlantedVert_imp_slantedVert p.flipLR y (List.mem_filter.mp hy).2)
    rw [flipLRVert_eq_flipLR, flipLRVert_eq_flipLR] at h1
    exact h1
  map_mem x hx := by
    simp only [spSlantedGrid, List.mem_filter, List.mem_range] at hx ⊢
    have hv := flipLRVert_spSlantedVert p x hx.2
    refine ⟨?_, hv⟩
    have hsv := spSlantedVert_imp_slantedVert p.flipLR _ hv
    unfold slantedVert at hsv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsv
    have hA := p.flipLR.kA_le_kB; have hC := p.flipLR.kC_le_kB
    omega
  inv_mem y hy := by
    simp only [spSlantedGrid, List.mem_filter, List.mem_range] at hy ⊢
    have hv : spSlantedVert p (flipLRVert p y) = true := by
      have h1 := flipLRVert_spSlantedVert p.flipLR y hy.2
      rw [flipLRVert_eq_flipLR] at h1
      have hkA : p.flipLR.flipLR.kA = p.kA := by rw [SlantedParams.flipLR_kA, p.flipLR_kA]
      have hkC : p.flipLR.flipLR.kC = p.kC := by rw [SlantedParams.flipLR_kC, p.flipLR_kC]
      have hLT : p.flipLR.flipLR.redLT = p.redLT := by rw [SlantedParams.flipLR_redLT, p.flipLR_redRT]
      have hRT : p.flipLR.flipLR.redRT = p.redRT := by rw [SlantedParams.flipLR_redRT, p.flipLR_redLT]
      have hLB : p.flipLR.flipLR.redLB = p.redLB := by rw [SlantedParams.flipLR_redLB, p.flipLR_redRB]
      have hRB : p.flipLR.flipLR.redRB = p.redRB := by rw [SlantedParams.flipLR_redRB, p.flipLR_redLB]
      unfold spSlantedVert SlantedParams.rL SlantedParams.rR SlantedParams.sL SlantedParams.sR at h1 ⊢
      rw [hkA, hkC, hLT, hRT, hLB, hRB] at h1
      exact h1
    refine ⟨?_, hv⟩
    have hsv := spSlantedVert_imp_slantedVert p _ hv
    unfold slantedVert at hsv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsv
    have hA := p.kA_le_kB; have hC := p.kC_le_kB
    omega
  map_mult x hx y hy := by
    simp only [spSlantedGrid]
    rw [flipLRVert_spSlantedEdge p x y (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2]

/-! ### `SPReach (slantedGrid p) (spSlantedGrid p)` and `IsSPReduced (spSlantedGrid p)` -/

/-- Helper: `rL ≤ rR` and `sL ≤ sR` whenever `5 ≤ p.score` (i.e. `Φ ≥ 1`). -/
theorem SlantedParams.rL_le_rR {p : SlantedParams} (hs : 5 ≤ p.score) : p.rL ≤ p.rR := by
  unfold SlantedParams.rL SlantedParams.rR SlantedParams.score at *
  have hkA := p.kA_pos; have hkC := p.kC_pos; have hkB := p.hkB
  have hLT : p.redLT = true → 2 ≤ p.kA := by
    intro h; unfold SlantedParams.redLT at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    unfold SlantedParams.kA
    have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, h.2]
    have hm := rowIdx_mono p.tc (show 1 ≤ p.kB - 1 by omega); omega
  have hRT : p.redRT = true → 2 ≤ p.kA := by
    intro h; unfold SlantedParams.redRT at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    unfold SlantedParams.kA
    have hstep : p.kB - 1 = (p.kB - 2) + 1 := by omega
    rw [hstep, rowIdx, h.2]; simp
  cases h1 : p.redLT <;> cases h2 : p.redRT <;> simp only [↓reduceIte, Bool.false_eq_true]
  · omega
  · have := hRT h2; omega
  · have := hLT h1; omega
  · -- Both redLT and redRT are true: cL = false, cR = false, tc 0 = false, tc (kB - 2) = false
    unfold SlantedParams.redLT at h1
    unfold SlantedParams.redRT at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    have hkB3 : 3 ≤ p.kB := by
      have hA_le := p.kA_le_kB; have hC_le := p.kC_le_kB
      simp [h1.1, h2.1] at hs; omega
    have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, h1.2]
    have h1m : 1 ≤ rowIdx p.tc (p.kB - 2) := by
      have := rowIdx_mono p.tc (show 1 ≤ p.kB - 2 by omega); omega
    have hstep : p.kB - 1 = (p.kB - 2) + 1 := by omega
    have hkA3 : 3 ≤ p.kA := by
      unfold SlantedParams.kA; rw [hstep, rowIdx, h2.2]; simp; omega
    omega

theorem SlantedParams.sL_le_sR {p : SlantedParams} (hs : 5 ≤ p.score) : p.sL ≤ p.sR := by
  have h := p.flipTB.rL_le_rR (by rw [p.flipTB_score]; exact hs)
  exact h

/-- Helper: `rowIdx p.tc j` hits `r` for some `j < p.kB` whenever `r < p.kA`,
    and if `p.rL ≤ r ≤ p.rR` then `p.effTop j = r` for some `j < p.kB` (when `5 ≤ p.score`). -/
theorem SlantedParams.exists_effTop_eq {p : SlantedParams} (_hs : 5 ≤ p.score)
    {r : Nat} (hlo : p.rL ≤ r) (hhi : r ≤ p.rR) :
    ∃ j < p.kB, p.effTop j = r := by
  have hrR_lt : p.rR < p.kA := by unfold SlantedParams.rR; have := p.kA_pos; split <;> omega
  rcases exists_rowIdx_eq p.tc (p.kB - 1) r (by unfold SlantedParams.kA at hrR_lt; omega) with ⟨j, hjm, hjr⟩
  have hkB := p.hkB
  refine ⟨j, by omega, ?_⟩
  unfold SlantedParams.effTop
  by_cases hj0 : j = 0
  · subst hj0
    simp only [rowIdx] at hjr
    have hnotLT : p.redLT = false := by
      cases h : p.redLT
      · rfl
      · unfold SlantedParams.rL at hlo; rw [h] at hlo; simp at hlo; omega
    have hne : (0 == p.kB - 1) = false := by simp [show (0 : Nat) ≠ p.kB - 1 by omega]
    simp only [hnotLT, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hjr
  · by_cases hjk : j = p.kB - 1
    · subst hjk
      have hnotRT : p.redRT = false := by
        cases h : p.redRT
        · rfl
        · unfold SlantedParams.rR at hhi; rw [h] at hhi; simp at hhi
          have hkA2 : 2 ≤ p.kA := by
            unfold SlantedParams.redRT at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
            unfold SlantedParams.kA; have hstep : p.kB - 1 = (p.kB - 2) + 1 := by omega
            rw [hstep, rowIdx, h.2]; simp
          have : r = p.kA - 1 := by unfold SlantedParams.kA; omega
          omega
      have hne : (p.kB - 1 == 0) = false := by simp [show p.kB - 1 ≠ 0 by omega]
      simp only [hne, hnotRT, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hjr
    · have h1 : (j == 0) = false := by simp [hj0]
      have h2 : (j == p.kB - 1) = false := by simp [hjk]
      simp [h1, h2, hjr]

/-- Parametrized corner-reduced slanted grid for proving `SPReach (slantedGrid p) (spSlantedGrid p)`
    in at most 4 series-reduction steps. -/
def cornerEffTop (p : SlantedParams) (dLT dRT : Bool) (j : Nat) : Nat :=
  if j == 0 && dLT then 1
  else if j == p.kB - 1 && dRT then p.kA - 2
  else rowIdx p.tc j

def cornerEffBot (p : SlantedParams) (dLB dRB : Bool) (j : Nat) : Nat :=
  if j == 0 && dLB then 1
  else if j == p.kB - 1 && dRB then p.kC - 2
  else rowIdx p.bc j

def cornerVert (p : SlantedParams) (dLT dLB dRT dRB : Bool) (v : Nat) : Bool :=
  (v % 3 == 0 && (if dLT then 1 else 0) ≤ v / 3 && v / 3 ≤ (if dRT then p.kA - 2 else p.kA - 1)) ||
  (v % 3 == 1 && v / 3 < p.kB) ||
  (v % 3 == 2 && (if dLB then 1 else 0) ≤ v / 3 && v / 3 ≤ (if dRB then p.kC - 2 else p.kC - 1))

def cornerEdge (p : SlantedParams) (dLT dLB dRT dRB : Bool) (u v : Nat) : Bool :=
  cornerVert p dLT dLB dRT dRB u && cornerVert p dLT dLB dRT dRB v &&
  (
    ((u % 3 == v % 3) && (u + 3 == v || v + 3 == u)) ||
    (u % 3 == 0 && v % 3 == 1 && u / 3 == cornerEffTop p dLT dRT (v / 3)) ||
    (v % 3 == 0 && u % 3 == 1 && v / 3 == cornerEffTop p dLT dRT (u / 3)) ||
    (u % 3 == 1 && v % 3 == 2 && v / 3 == cornerEffBot p dLB dRB (u / 3)) ||
    (v % 3 == 1 && u % 3 == 2 && u / 3 == cornerEffBot p dLB dRB (v / 3)) ||
    (p.cL && ((u == vertA 0 && v == vertC 0) || (v == vertA 0 && u == vertC 0))) ||
    (p.cR && ((u == vertA (p.kA - 1) && v == vertC (p.kC - 1)) ||
              (v == vertA (p.kA - 1) && u == vertC (p.kC - 1))))
  )

private theorem cornerEdge_symm (p : SlantedParams) (dLT dLB dRT dRB : Bool) (u v : Nat) :
    cornerEdge p dLT dLB dRT dRB u v = cornerEdge p dLT dLB dRT dRB v u := by
  unfold cornerEdge
  cases cornerVert p dLT dLB dRT dRB u <;> cases cornerVert p dLT dLB dRT dRB v <;>
    simp only [Bool.false_and, Bool.and_false, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor <;>
  · rintro ((((((⟨h, h' | h'⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
        ⟨hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) | ⟨hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h.symm, Or.inr h'⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h.symm, Or.inl h'⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)))))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)))
    · exact Or.inl (Or.inr ⟨hc, Or.inr ⟨h1, h2⟩⟩)
    · exact Or.inl (Or.inr ⟨hc, Or.inl ⟨h1, h2⟩⟩)
    · exact Or.inr ⟨hc, Or.inr ⟨h1, h2⟩⟩
    · exact Or.inr ⟨hc, Or.inl ⟨h1, h2⟩⟩

def cornerGrid (p : SlantedParams) (dLT dLB dRT dRB : Bool) : Multigraph where
  verts := (List.range (3 * p.kB)).filter (cornerVert p dLT dLB dRT dRB)
  sorted := (pairwise_range_lt_sg (3 * p.kB)).filter (cornerVert p dLT dLB dRT dRB)
  mult u v := if cornerEdge p dLT dLB dRT dRB u v then 1 else 0
  symm u v := by rw [cornerEdge_symm]
  supported u v hpos := by
    have he : cornerEdge p dLT dLB dRT dRB u v = true := by
      cases h : cornerEdge p dLT dLB dRT dRB u v
      · simp [h] at hpos
      · rfl
    unfold cornerEdge at he
    simp only [Bool.and_eq_true] at he
    have hlt : ∀ x, cornerVert p dLT dLB dRT dRB x = true → x < 3 * p.kB := by
      intro x hx
      unfold cornerVert at hx
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
      have hA := p.kA_le_kB; have hC := p.kC_le_kB; have hAp := p.kA_pos; have hCp := p.kC_pos
      cases dRT <;> cases dRB <;> simp at hx <;> omega
    exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (hlt u he.1.1), he.1.1⟩,
           List.mem_filter.mpr ⟨List.mem_range.mpr (hlt v he.1.2), he.1.2⟩⟩

private theorem cornerGrid_false_eq (p : SlantedParams) :
    cornerGrid p false false false false = slantedGrid p := by
  have hv : ∀ v, cornerVert p false false false false v = slantedVert p v := by
    intro v
    unfold cornerVert slantedVert
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    have hA := p.kA_pos; have hC := p.kC_pos; omega
  have heT : ∀ j, cornerEffTop p false false j = rowIdx p.tc j := fun j => by
    simp [cornerEffTop]
  have heB : ∀ j, cornerEffBot p false false j = rowIdx p.bc j := fun j => by
    simp [cornerEffBot]
  apply Multigraph.ext
  · intro x; simp [cornerGrid, slantedGrid, hv]
  · intro x y
    simp only [cornerGrid, slantedGrid, cornerEdge, slantedEdge, hv, heT, heB]

private theorem cornerGrid_red_eq (p : SlantedParams) :
    cornerGrid p p.redLT p.redLB p.redRT p.redRB = spSlantedGrid p := by
  apply Multigraph.ext
  · intro x; rfl
  · intro x y; rfl

/-- Series-reducing the left-top corner `A 0` when `p.redLT = true` and `5 ≤ p.score`. -/
private theorem cornerGrid_step_LT {p : SlantedParams} (hs : 5 ≤ p.score)
    (hLT : p.redLT = true) (dLB dRT dRB : Bool) (hdRT : dRT = true → p.redRT = true) :
    SPStep (cornerGrid p false dLB dRT dRB) (cornerGrid p true dLB dRT dRB) := by
  have hrL_le := p.rL_le_rR hs
  have hLT' := hLT
  unfold SlantedParams.redLT at hLT'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLT'
  have hcL : p.cL = false := hLT'.1
  have htc0 : p.tc 0 = false := hLT'.2
  have hkA2 : 2 ≤ p.kA := by
    unfold SlantedParams.kA
    have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, htc0]
    have hm := rowIdx_mono p.tc (show 1 ≤ p.kB - 1 by have := p.hkB; omega); omega
  have h1_le_hi : 1 ≤ (if dRT then p.kA - 2 else p.kA - 1) := by
    cases hd : dRT
    · simp; omega
    · have hRT := hdRT hd
      unfold SlantedParams.rL SlantedParams.rR at hrL_le
      rw [hLT, hRT] at hrL_le; simp at hrL_le ⊢; omega
  have h0_lt_hi : 0 ≤ (if dRT then p.kA - 2 else p.kA - 1) := by omega
  have hne_cR : ¬(p.cR = true ∧ 0 = p.kA - 1) := by omega
  have hrow0 : rowIdx p.tc 0 = 0 := rfl
  have hrow1 : rowIdx p.tc 1 = 1 := by simp [rowIdx, htc0]
  have hrow_pos : ∀ j, 0 < j → 1 ≤ rowIdx p.tc j := fun j hj => by
    have := rowIdx_mono p.tc (show 1 ≤ j by omega); omega
  have hG0_isSeries : (cornerGrid p false dLB dRT dRB).IsSeries (vertA 0) (vertA 1) (vertB 0) := by
    have hA0_v : cornerVert p false dLB dRT dRB (vertA 0) = true := by
      unfold cornerVert vertA; simp [h0_lt_hi]
    have hA1_v : cornerVert p false dLB dRT dRB (vertA 1) = true := by
      unfold cornerVert vertA; simp [h1_le_hi]
    have hB0_v : cornerVert p false dLB dRT dRB (vertB 0) = true := by
      unfold cornerVert vertB; have := p.hkB; simp; omega
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by unfold vertA; have := p.hkB; omega), hA0_v⟩,
      by unfold vertA; omega, by unfold vertA vertB; omega, by unfold vertA vertB; omega, ?_, ?_, ?_⟩
    · simp only [cornerGrid]
      have : cornerEdge p false dLB dRT dRB (vertA 0) (vertA 1) = true := by
        unfold cornerEdge; rw [hA0_v, hA1_v]; unfold vertA; simp
      simp [this]
    · simp only [cornerGrid]
      have : cornerEdge p false dLB dRT dRB (vertA 0) (vertB 0) = true := by
        unfold cornerEdge; rw [hA0_v, hB0_v]; unfold vertA vertB cornerEffTop
        have hne : (0 == p.kB - 1) = false := by have := p.hkB; simp; omega
        simp [hne, hrow0]
      simp [this]
    · intro z hzA1 hzB0
      simp only [cornerGrid]
      suffices hf : cornerEdge p false dLB dRT dRB (vertA 0) z = false by simp [hf]
      cases he : cornerEdge p false dLB dRT dRB (vertA 0) z
      · rfl
      · exfalso
        unfold cornerEdge at he
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hcL, Bool.false_eq_true,
          false_and, or_false] at he
        unfold vertA vertC at he
        unfold vertA at hzA1
        unfold vertB at hzB0
        rcases he.2 with (((((⟨hmod, h1 | h1⟩ | ⟨⟨_, hz1⟩, h3⟩) | ⟨⟨hz0, _⟩, _⟩) | ⟨⟨h01, _⟩, _⟩) | ⟨⟨_, h02⟩, _⟩) | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
        · omega
        · omega
        · have hj0 : z / 3 = 0 := by
            cases hjc : z / 3 with
            | zero => rfl
            | succ k =>
                have hjpos : 0 < z / 3 := by omega
                unfold cornerEffTop at h3
                split at h3
                · omega
                · split at h3
                  · rename_i _ hcond
                    simp only [Bool.and_eq_true] at hcond
                    rw [hcond.2] at h1_le_hi; simp at h1_le_hi; omega
                  · have := hrow_pos (z / 3) hjpos; omega
          omega
        · omega
        · omega
        · omega
        · omega
        · omega
  have heq : (cornerGrid p false dLB dRT dRB).applySeries (vertA 0) (vertA 1) (vertB 0) hG0_isSeries =
      cornerGrid p true dLB dRT dRB := by
    apply Multigraph.ext
    · intro x
      simp only [Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge, cornerGrid, mem_eraseSorted, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨⟨hxlt, hxv⟩, hne0⟩
        refine ⟨hxlt, ?_⟩
        unfold cornerVert at hxv ⊢
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          ↓reduceIte, Bool.false_eq_true] at hxv ⊢
        unfold vertA at hne0; omega
      · rintro ⟨hxlt, hxv⟩
        unfold cornerVert at hxv
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ↓reduceIte] at hxv
        refine ⟨⟨hxlt, ?_⟩, ?_⟩
        · unfold cornerVert
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.false_eq_true, ↓reduceIte]
          omega
        · unfold vertA; omega
    · intro x y
      simp only [Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
        Multigraph.deleteEdge, cornerGrid]
      by_cases hx0 : x = vertA 0
      · subst hx0
        have hf : cornerEdge p true dLB dRT dRB (vertA 0) y = false := by
          unfold cornerEdge cornerVert vertA; simp
        have hnp : ¬((vertA 0 = vertA 1 ∧ y = vertB 0) ∨ (vertA 0 = vertB 0 ∧ y = vertA 1)) := by
          unfold vertA vertB; omega
        simp only [hf, hnp, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        by_cases hy1 : y = vertA 1
        · subst hy1
          have h1 := hG0_isSeries.2.2.2.2.1
          simp only [cornerGrid] at h1; rw [h1]; simp
        · by_cases hy2 : y = vertB 0
          · subst hy2
            have h2 := hG0_isSeries.2.2.2.2.2.1
            simp only [cornerGrid] at h2; rw [h2]; simp
          · have h0 := hG0_isSeries.2.2.2.2.2.2 y hy1 hy2
            simp only [cornerGrid] at h0; rw [h0]; simp
      · by_cases hy0 : y = vertA 0
        · subst hy0
          have hf : cornerEdge p true dLB dRT dRB x (vertA 0) = false := by
            rw [cornerEdge_symm]; unfold cornerEdge cornerVert vertA; simp
          have hnp : ¬((x = vertA 1 ∧ vertA 0 = vertB 0) ∨ (x = vertB 0 ∧ vertA 0 = vertA 1)) := by
            unfold vertA vertB; omega
          simp only [hf, hnp, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          by_cases hx1 : x = vertA 1
          · subst hx1
            have h1 := hG0_isSeries.2.2.2.2.1
            rw [Multigraph.symm] at h1; simp only [cornerGrid] at h1; rw [h1]; simp
          · by_cases hx2 : x = vertB 0
            · subst hx2
              have h2 := hG0_isSeries.2.2.2.2.2.1
              rw [Multigraph.symm] at h2; simp only [cornerGrid] at h2; rw [h2]; simp
            · have h0 := hG0_isSeries.2.2.2.2.2.2 x hx1 hx2
              rw [Multigraph.symm] at h0; simp only [cornerGrid] at h0; rw [h0]; simp
        · have hv_eq : ∀ z, z ≠ vertA 0 → cornerVert p false dLB dRT dRB z = cornerVert p true dLB dRT dRB z := by
            intro z hz
            apply Bool.eq_iff_iff.mpr
            unfold cornerVert
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
              ↓reduceIte, Bool.false_eq_true]
            unfold vertA at hz; omega
          simp only [hx0, hy0, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
          have hne0k : (0 == p.kB - 1) = false := by have := p.hkB; simp; omega
          by_cases hpair : (x = vertA 1 ∧ y = vertB 0) ∨ (x = vertB 0 ∧ y = vertA 1)
          · have hfold : cornerEdge p false dLB dRT dRB x y = false := by
              have h1 : cornerEdge p false dLB dRT dRB (vertA 1) (vertB 0) = false := by
                unfold cornerEdge vertA vertB vertC cornerEffTop
                simp only [hne0k, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hrow0, hcL,
                  Bool.and_false, Bool.or_false]
                cases cornerVert p false dLB dRT dRB 3 <;> cases cornerVert p false dLB dRT dRB 1 <;>
                  simp only [Bool.false_and, Bool.and_false, Bool.true_and]
                apply Bool.eq_false_iff.mpr
                intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
                rcases h with (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩) <;> omega
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h1
              · rw [cornerEdge_symm]; exact h1
            have hfnew : cornerEdge p true dLB dRT dRB x y = true := by
              have hA1_v : cornerVert p true dLB dRT dRB (vertA 1) = true := by
                unfold cornerVert vertA; simp [h1_le_hi]
              have hB0_v : cornerVert p true dLB dRT dRB (vertB 0) = true := by
                unfold cornerVert vertB; have := p.hkB; simp; omega
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · unfold cornerEdge; rw [hA1_v, hB0_v]; unfold vertA vertB cornerEffTop; simp
              · rw [cornerEdge_symm]; unfold cornerEdge; rw [hA1_v, hB0_v]; unfold vertA vertB cornerEffTop; simp
            simp [hpair, hfold, hfnew]
          · simp only [hpair, ↓reduceIte, Nat.add_zero]
            suffices heq_e : cornerEdge p false dLB dRT dRB x y = cornerEdge p true dLB dRT dRB x y by
              rw [heq_e]
            unfold cornerEdge
            rw [hv_eq x hx0, hv_eq y hy0]
            cases cornerVert p true dLB dRT dRB x <;> cases cornerVert p true dLB dRT dRB y <;>
              simp only [Bool.false_and, Bool.and_false, Bool.true_and]
            have heT_eq : ∀ j, j ≠ 0 → cornerEffTop p false dRT j = cornerEffTop p true dRT j := by
              intro j hj; unfold cornerEffTop; simp [hj]
            have hnot0 : ∀ u w, u ≠ vertA 0 → ¬((u = vertA 1 ∧ w = vertB 0) ∨ (u = vertB 0 ∧ w = vertA 1)) →
                (u % 3 == 0 && w % 3 == 1 && u / 3 == cornerEffTop p false dRT (w / 3)) =
                (u % 3 == 0 && w % 3 == 1 && u / 3 == cornerEffTop p true dRT (w / 3)) := by
              intro u w hu0 hnp
              by_cases hw0 : w / 3 = 0
              · by_cases hmod : u % 3 = 0 ∧ w % 3 = 1
                · have hwB : w = vertB 0 := by unfold vertB; omega
                  have hu1 : u / 3 ≠ 0 := by unfold vertA at hu0; omega
                  have hu2 : u / 3 ≠ 1 := by
                    intro h1; apply hnp; left; exact ⟨by unfold vertA; omega, hwB⟩
                  unfold cornerEffTop
                  have hb0 : (u / 3 == 0) = false := by simp [hu1]
                  have hb1 : (u / 3 == 1) = false := by simp [hu2]
                  simp [hw0, hne0k, hmod.1, hmod.2, hrow0, hb0, hb1]
                · cases hu_m : (u % 3 == 0) <;> cases hw_m : (w % 3 == 1) <;>
                    simp at hmod hu_m hw_m ⊢ <;> omega
              · rw [heT_eq (w / 3) hw0]
            have h1 := hnot0 x y hx0 hpair
            have h2 := hnot0 y x hy0 (by intro h; apply hpair; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩)
            rw [h1, h2]
  rw [← heq]
  exact .series _ (vertA 0) (vertA 1) (vertB 0) hG0_isSeries

private theorem cornerVert_A (p : SlantedParams) (dLT dLB dRT dRB : Bool) (r : Nat) :
    cornerVert p dLT dLB dRT dRB (vertA r) = true ↔
      (if dLT then 1 else 0) ≤ r ∧ r ≤ (if dRT then p.kA - 2 else p.kA - 1) := by
  unfold cornerVert vertA
  have hm : (3 * r) % 3 = 0 := by omega
  have hd : (3 * r) / 3 = r := by omega
  simp [hm, hd]

private theorem cornerVert_B (p : SlantedParams) (dLT dLB dRT dRB : Bool) (j : Nat) :
    cornerVert p dLT dLB dRT dRB (vertB j) = true ↔ j < p.kB := by
  unfold cornerVert vertB
  have hm : (3 * j + 1) % 3 = 1 := by omega
  have hd : (3 * j + 1) / 3 = j := by omega
  simp [hm, hd]

private theorem cornerVert_C (p : SlantedParams) (dLT dLB dRT dRB : Bool) (s : Nat) :
    cornerVert p dLT dLB dRT dRB (vertC s) = true ↔
      (if dLB then 1 else 0) ≤ s ∧ s ≤ (if dRB then p.kC - 2 else p.kC - 1) := by
  unfold cornerVert vertC
  have hm : (3 * s + 2) % 3 = 2 := by omega
  have hd : (3 * s + 2) / 3 = s := by omega
  simp [hm, hd]

private theorem cornerEdge_AA (p : SlantedParams) (dLT dLB dRT dRB : Bool) (r₁ r₂ : Nat) :
    cornerEdge p dLT dLB dRT dRB (vertA r₁) (vertA r₂) = true ↔
      ((if dLT then 1 else 0) ≤ r₁ ∧ r₁ ≤ (if dRT then p.kA - 2 else p.kA - 1)) ∧
      ((if dLT then 1 else 0) ≤ r₂ ∧ r₂ ≤ (if dRT then p.kA - 2 else p.kA - 1)) ∧
      (r₁ + 1 = r₂ ∨ r₂ + 1 = r₁) := by
  unfold cornerEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, cornerVert_A]
  unfold vertA vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨_, h | h⟩ | ⟨⟨_, h⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega
  · rintro ⟨h1, h2, h | h⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inl (by omega)⟩)))))⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inr (by omega)⟩)))))⟩

private theorem cornerEdge_BB (p : SlantedParams) (dLT dLB dRT dRB : Bool) (j₁ j₂ : Nat) :
    cornerEdge p dLT dLB dRT dRB (vertB j₁) (vertB j₂) = true ↔
      j₁ < p.kB ∧ j₂ < p.kB ∧ (j₁ + 1 = j₂ ∨ j₂ + 1 = j₁) := by
  unfold cornerEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, cornerVert_B]
  unfold vertA vertB vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨_, h | h⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> omega
  · rintro ⟨h1, h2, h | h⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inl (by omega)⟩)))))⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inr (by omega)⟩)))))⟩

private theorem cornerEdge_CC (p : SlantedParams) (dLT dLB dRT dRB : Bool) (s₁ s₂ : Nat) :
    cornerEdge p dLT dLB dRT dRB (vertC s₁) (vertC s₂) = true ↔
      ((if dLB then 1 else 0) ≤ s₁ ∧ s₁ ≤ (if dRB then p.kC - 2 else p.kC - 1)) ∧
      ((if dLB then 1 else 0) ≤ s₂ ∧ s₂ ≤ (if dRB then p.kC - 2 else p.kC - 1)) ∧
      (s₁ + 1 = s₂ ∨ s₂ + 1 = s₁) := by
  unfold cornerEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, cornerVert_C]
  unfold vertA vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨_, h | h⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> omega
  · rintro ⟨h1, h2, h | h⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inl (by omega)⟩)))))⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, Or.inr (by omega)⟩)))))⟩

private theorem cornerEdge_AB (p : SlantedParams) (dLT dLB dRT dRB : Bool) (r j : Nat) :
    cornerEdge p dLT dLB dRT dRB (vertA r) (vertB j) = true ↔
      ((if dLT then 1 else 0) ≤ r ∧ r ≤ (if dRT then p.kA - 2 else p.kA - 1)) ∧
      j < p.kB ∧ r = cornerEffTop p dLT dRT j := by
  unfold cornerEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, cornerVert_A, cornerVert_B]
  unfold vertA vertB vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨h, _⟩ | ⟨_, h⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩) | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩
    · omega
    · rw [show (3 * r) / 3 = r by omega, show (3 * j + 1) / 3 = j by omega] at h; exact h
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩)))))⟩
    rw [show (3 * r) / 3 = r by omega, show (3 * j + 1) / 3 = j by omega]; exact h3

private theorem cornerEdge_BC (p : SlantedParams) (dLT dLB dRT dRB : Bool) (j s : Nat) :
    cornerEdge p dLT dLB dRT dRB (vertB j) (vertC s) = true ↔
      j < p.kB ∧
      ((if dLB then 1 else 0) ≤ s ∧ s ≤ (if dRB then p.kC - 2 else p.kC - 1)) ∧
      s = cornerEffBot p dLB dRB j := by
  unfold cornerEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, cornerVert_B, cornerVert_C]
  unfold vertA vertB vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, h⟩) | ⟨⟨h, _⟩, _⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
    · omega
    · omega
    · omega
    · rw [show (3 * j + 1) / 3 = j by omega, show (3 * s + 2) / 3 = s by omega] at h; exact h
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩)))⟩
    rw [show (3 * j + 1) / 3 = j by omega, show (3 * s + 2) / 3 = s by omega]; exact h3

private theorem cornerEdge_AC (p : SlantedParams) (dLT dLB dRT dRB : Bool) (r s : Nat) :
    cornerEdge p dLT dLB dRT dRB (vertA r) (vertC s) = true ↔
      ((if dLT then 1 else 0) ≤ r ∧ r ≤ (if dRT then p.kA - 2 else p.kA - 1)) ∧
      ((if dLB then 1 else 0) ≤ s ∧ s ≤ (if dRB then p.kC - 2 else p.kC - 1)) ∧
      ((p.cL = true ∧ r = 0 ∧ s = 0) ∨ (p.cR = true ∧ r = p.kA - 1 ∧ s = p.kC - 1)) := by
  unfold cornerEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, cornerVert_A, cornerVert_C]
  unfold vertA vertC
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (((((⟨h, _⟩ | ⟨⟨_, h⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨hc, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩) | ⟨hc, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Or.inl ⟨hc, by omega, by omega⟩
    · omega
    · exact Or.inr ⟨hc, by omega, by omega⟩
    · omega
  · rintro ⟨h1, h2, ⟨hc, hr, hs⟩ | ⟨hc, hr, hs⟩⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (Or.inr ⟨hc, Or.inl ⟨by omega, by omega⟩⟩)⟩
    · exact ⟨⟨h1, h2⟩, Or.inr ⟨hc, Or.inl ⟨by omega, by omega⟩⟩⟩

/-- `GraphIso` flipping `cornerGrid` top-to-bottom. -/
private def cornerGrid_flipTBIso (p : SlantedParams) (dLT dLB dRT dRB : Bool) :
    GraphIso (cornerGrid p dLT dLB dRT dRB) (cornerGrid p.flipTB dLB dLT dRB dRT) where
  toFun := flipTBVert
  invFun := flipTBVert
  left_inv x _ := flipTBVert_invol x
  right_inv y _ := flipTBVert_invol y
  map_mem x hx := by
    simp only [cornerGrid, List.mem_filter, List.mem_range] at hx ⊢
    have hkB : p.flipTB.kB = p.kB := rfl
    rw [hkB]
    refine ⟨?_, ?_⟩
    · unfold flipTBVert vertA vertC
      by_cases h0 : x % 3 = 0
      · simp [h0]; omega
      · by_cases h2 : x % 3 = 2
        · simp [h2]; omega
        · simp [h0, h2]; omega
    · have hv := hx.2
      have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
      rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] at hv ⊢
      · rw [cornerVert_A] at hv; rw [flipTBVert_A, cornerVert_C]; exact hv
      · rw [cornerVert_B] at hv; rw [flipTBVert_B, cornerVert_B]; exact hv
      · rw [cornerVert_C] at hv; rw [flipTBVert_C, cornerVert_A]; exact hv
  inv_mem y hy := by
    simp only [cornerGrid, List.mem_filter, List.mem_range] at hy ⊢
    have hkB : p.flipTB.kB = p.kB := rfl
    rw [hkB] at hy
    refine ⟨?_, ?_⟩
    · unfold flipTBVert vertA vertC
      by_cases h0 : y % 3 = 0
      · simp [h0]; omega
      · by_cases h2 : y % 3 = 2
        · simp [h2]; omega
        · simp [h0, h2]; omega
    · have hv := hy.2
      have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
      rcases hy3 with hy3 | hy3 | hy3 <;> rw [hy3] at hv ⊢
      · rw [cornerVert_A] at hv; rw [flipTBVert_A, cornerVert_C]; exact hv
      · rw [cornerVert_B] at hv; rw [flipTBVert_B, cornerVert_B]; exact hv
      · rw [cornerVert_C] at hv; rw [flipTBVert_C, cornerVert_A]; exact hv
  map_mult x _ y _ := by
    simp only [cornerGrid]
    suffices h : cornerEdge p.flipTB dLB dLT dRB dRT (flipTBVert x) (flipTBVert y) =
        cornerEdge p dLT dLB dRT dRB x y by rw [h]
    apply Bool.eq_iff_iff.mpr
    have heT : ∀ j, cornerEffTop p.flipTB dLB dRB j = cornerEffBot p dLB dRB j := fun _ => rfl
    have heB : ∀ j, cornerEffBot p.flipTB dLT dRT j = cornerEffTop p dLT dRT j := fun _ => rfl
    have hkA : p.flipTB.kA = p.kC := rfl
    have hkC : p.flipTB.kC = p.kA := rfl
    have hkB : p.flipTB.kB = p.kB := rfl
    have hcL : p.flipTB.cL = p.cL := rfl
    have hcR : p.flipTB.cR = p.cR := rfl
    have hx : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
    have hy : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy]
    · rw [flipTBVert_A, flipTBVert_A, cornerEdge_CC, cornerEdge_AA, hkC]
    · rw [flipTBVert_A, flipTBVert_B, cornerEdge_symm, cornerEdge_BC, cornerEdge_AB, hkB, hkC, heB]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
    · rw [flipTBVert_A, flipTBVert_C, cornerEdge_symm, cornerEdge_AC, cornerEdge_AC, hkA, hkC, hcL, hcR]
      constructor <;> rintro ⟨h1, h2, ⟨hc, ha, hb⟩ | ⟨hc, ha, hb⟩⟩
      · exact ⟨h2, h1, Or.inl ⟨hc, hb, ha⟩⟩
      · exact ⟨h2, h1, Or.inr ⟨hc, hb, ha⟩⟩
      · exact ⟨h2, h1, Or.inl ⟨hc, hb, ha⟩⟩
      · exact ⟨h2, h1, Or.inr ⟨hc, hb, ha⟩⟩
    · rw [flipTBVert_B, flipTBVert_A, cornerEdge_BC, cornerEdge_symm, cornerEdge_AB, hkB, hkC, heB]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
    · rw [flipTBVert_B, flipTBVert_B, cornerEdge_BB, cornerEdge_BB, hkB]
    · rw [flipTBVert_B, flipTBVert_C, cornerEdge_symm, cornerEdge_AB, cornerEdge_BC, hkA, hkB, heT]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
    · rw [flipTBVert_C, flipTBVert_A, cornerEdge_AC, cornerEdge_symm, cornerEdge_AC, hkA, hkC, hcL, hcR]
      constructor <;> rintro ⟨h1, h2, ⟨hc, ha, hb⟩ | ⟨hc, ha, hb⟩⟩
      · exact ⟨h2, h1, Or.inl ⟨hc, hb, ha⟩⟩
      · exact ⟨h2, h1, Or.inr ⟨hc, hb, ha⟩⟩
      · exact ⟨h2, h1, Or.inl ⟨hc, hb, ha⟩⟩
      · exact ⟨h2, h1, Or.inr ⟨hc, hb, ha⟩⟩
    · rw [flipTBVert_C, flipTBVert_B, cornerEdge_AB, cornerEdge_symm, cornerEdge_BC, hkA, hkB, heT]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
    · rw [flipTBVert_C, flipTBVert_C, cornerEdge_AA, cornerEdge_CC, hkA]

set_option maxHeartbeats 600000 in
/-- Any partially corner-reduced `cornerGrid p dLT dLB dRT dRB` (with `d* → p.red*`)
    has the exact same `CanReduceIn · m` as `spSlantedGrid p` (for `5 ≤ p.score`)! -/
theorem canReduceIn_cornerGrid_iff_sp {p : SlantedParams} (hs : 5 ≤ p.score) {m : Nat}
    {dLT dLB dRT dRB : Bool}
    (hdLT : dLT = true → p.redLT = true) (hdLB : dLB = true → p.redLB = true)
    (hdRT : dRT = true → p.redRT = true) (hdRB : dRB = true → p.redRB = true) :
    CanReduceIn (cornerGrid p dLT dLB dRT dRB) m ↔ CanReduceIn (spSlantedGrid p) m := by
  -- Step 1: reduce LT (dLT → p.redLT)
  have h1 : CanReduceIn (cornerGrid p dLT dLB dRT dRB) m ↔
      CanReduceIn (cornerGrid p p.redLT dLB dRT dRB) m := by
    cases h : dLT
    · cases hr : p.redLT
      · exact Iff.rfl
      · exact sp_step_preserves_opt (cornerGrid_step_LT hs hr dLB dRT dRB hdRT)
    · rw [hdLT h]
  -- Step 2: reduce LB (dLB → p.redLB) via flipTB
  have h2 : CanReduceIn (cornerGrid p p.redLT dLB dRT dRB) m ↔
      CanReduceIn (cornerGrid p p.redLT p.redLB dRT dRB) m := by
    cases h : dLB
    · cases hr : p.redLB
      · exact Iff.rfl
      · have hiso1 := cornerGrid_flipTBIso p p.redLT false dRT dRB
        have hiso2 := cornerGrid_flipTBIso p p.redLT true dRT dRB
        have hstep := cornerGrid_step_LT (p := p.flipTB) (by rw [p.flipTB_score]; exact hs) hr p.redLT dRB dRT hdRB
        exact ⟨fun hc => canReduceIn_of_iso ⟨hiso2.symm⟩ ((sp_step_preserves_opt hstep).mp (canReduceIn_of_iso ⟨hiso1⟩ hc)),
               fun hc => canReduceIn_of_iso ⟨hiso1.symm⟩ ((sp_step_preserves_opt hstep).mpr (canReduceIn_of_iso ⟨hiso2⟩ hc))⟩
    · rw [hdLB h]
  -- Step 3 & 4: reduce RT and RB via `cornerGrid_step_RT` (by flipLR or direct)
  -- Use `slantedGrid_flipLRIso` + `spSlantedGrid_flipLRIso`? Even cleaner: apply `h1, h2` to `p.flipLR`!
  -- Wait: after steps 1 & 2, `cornerGrid p p.redLT p.redLB false false` has LT, LB reduced;
  -- let's just prove `cornerGrid_step_RT` directly (symmetric to LT, 2 lines via flipLR on cornerGrid)!
  have hflipLR_iff : ∀ (q : SlantedParams) (a b c d : Bool),
      (a = true → q.redLT = true) → (b = true → q.redLB = true) →
      (c = true → q.redRT = true) → (d = true → q.redRB = true) →
      (CanReduceIn (cornerGrid q a b c d) m ↔ CanReduceIn (cornerGrid q.flipLR c d a b) m) := by
    intro q a b c d ha hb hc hd
    -- Construct GraphIso directly via `flipLRVert q`
    have hq_kA := q.flipLR_kA; have hq_kC := q.flipLR_kC
    have hcv_sub : ∀ v, cornerVert q a b c d v = true → slantedVert q v = true := by
      intro v hv
      unfold cornerVert at hv; unfold slantedVert
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv ⊢
      have hA := q.kA_pos; have hC := q.kC_pos
      cases c <;> cases d <;> simp at hv <;> omega
    have hA2_of : ∀ (fl : Bool), (fl = true → q.redLT = true ∨ q.redRT = true) → fl = true → 2 ≤ q.kA := by
      intro fl hf hfl
      rcases hf hfl with h | h
      · unfold SlantedParams.redLT at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        unfold SlantedParams.kA; have h01 : rowIdx q.tc 1 = 1 := by simp [rowIdx, h.2]
        have hm := rowIdx_mono q.tc (show 1 ≤ q.kB - 1 by have := q.hkB; omega); omega
      · unfold SlantedParams.redRT at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        unfold SlantedParams.kA; have hstep : q.kB - 1 = (q.kB - 2) + 1 := by have := q.hkB; omega
        rw [hstep, rowIdx, h.2]; simp
    have hC2_of : ∀ (fl : Bool), (fl = true → q.redLB = true ∨ q.redRB = true) → fl = true → 2 ≤ q.kC := by
      intro fl hf hfl
      rcases hf hfl with h | h
      · unfold SlantedParams.redLB at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        unfold SlantedParams.kC; have h01 : rowIdx q.bc 1 = 1 := by simp [rowIdx, h.2]
        have hm := rowIdx_mono q.bc (show 1 ≤ q.kB - 1 by have := q.hkB; omega); omega
      · unfold SlantedParams.redRB at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        unfold SlantedParams.kC; have hstep : q.kB - 1 = (q.kB - 2) + 1 := by have := q.hkB; omega
        rw [hstep, rowIdx, h.2]; simp
    have hcv_lr : ∀ v, cornerVert q a b c d v = true →
        cornerVert q.flipLR c d a b (flipLRVert q v) = true := by
      intro v hv
      have hsv := hcv_sub v hv
      unfold cornerVert at hv ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv ⊢
      rw [hq_kA, hq_kC]
      have hkB_eq : q.flipLR.kB = q.kB := rfl; rw [hkB_eq]
      unfold flipLRVert vertA vertB vertC
      rcases hv with (⟨⟨h0, hlo⟩, hhi⟩ | ⟨h1, hlt⟩) | ⟨⟨h2, hlo⟩, hhi⟩
      · simp only [h0, beq_self_eq_true, ↓reduceIte,
          show ∀ n, (3 * n) % 3 = 0 by omega, show ∀ n, (3 * n) / 3 = n by omega]
        have := q.kA_pos
        cases ha' : a <;> cases hc' : c <;> simp [ha', hc'] at hlo hhi ⊢ <;>
          (try have := hA2_of a (fun h => Or.inl (ha h)) ha') <;>
          (try have := hA2_of c (fun h => Or.inr (hc h)) hc') <;> omega
      · simp [h1]; omega
      · simp only [h2, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, beq_iff_eq, ↓reduceIte,
          show ∀ n, (3 * n + 2) % 3 = 2 by omega, show ∀ n, (3 * n + 2) / 3 = n by omega]
        have := q.kC_pos
        cases hb' : b <;> cases hd' : d <;> simp [hb', hd'] at hlo hhi ⊢ <;>
          (try have := hC2_of b (fun h => Or.inl (hb h)) hb') <;>
          (try have := hC2_of d (fun h => Or.inr (hd h)) hd') <;> omega
    have hrevT : ∀ j < q.kB, cornerEffTop q.flipLR c a (q.kB - 1 - j) = q.kA - 1 - cornerEffTop q a c j := by
      intro j hj
      unfold cornerEffTop
      have hkB := q.hkB; have hA := q.kA_pos
      have hflkB : q.flipLR.kB = q.kB := rfl
      rw [hflkB, hq_kA]
      have hrevA : rowIdx q.flipLR.tc (q.kB - 1 - j) = q.kA - 1 - rowIdx q.tc j := by
        have hr := rowIdx_rev q.tc (q.kB - 1) (q.kB - 1 - j) (by omega)
        have hsub : q.kB - 1 - (q.kB - 1 - j) = j := by omega
        rw [hsub] at hr
        have heq : q.flipLR.tc = (fun i => q.tc (q.kB - 1 - 1 - i)) := by
          funext i; dsimp only [SlantedParams.flipLR]; congr 1
        rw [heq]; unfold SlantedParams.kA; omega
      by_cases hj0 : j = 0
      · subst hj0
        have h1 : q.kB - 1 - 0 = q.kB - 1 := by omega
        have h2 : q.kB - 1 ≠ 0 := by omega
        have h3 : (q.kB - 1 == 0) = false := by simp [h2]
        have h4 : (0 == q.kB - 1) = false := by simp [Ne.symm h2]
        rw [h1]; simp only [h3, h4, beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        cases ha' : a
        · simp only [Bool.false_eq_true, ↓reduceIte]; simpa [h1] using hrevA
        · have := hA2_of a (fun h => Or.inl (ha h)) ha'; simp only [↓reduceIte]; omega
      · by_cases hjk : j = q.kB - 1
        · subst hjk
          have h1 : q.kB - 1 - (q.kB - 1) = 0 := by omega
          have h2 : q.kB - 1 ≠ 0 := by omega
          have h3 : (q.kB - 1 == 0) = false := by simp [h2]
          have h4 : (0 == q.kB - 1) = false := by simp [Ne.symm h2]
          rw [h1]; simp only [h3, h4, beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          cases hc' : c
          · simp only [Bool.false_eq_true, ↓reduceIte]; simpa [h1] using hrevA
          · have := hA2_of c (fun h => Or.inr (hc h)) hc'; simp only [↓reduceIte]; omega
        · have hne1 : q.kB - 1 - j ≠ 0 := by omega
          have hne2 : q.kB - 1 - j ≠ q.kB - 1 := by omega
          simp only [show (q.kB - 1 - j == 0) = false by simp [hne1],
            show (q.kB - 1 - j == q.kB - 1) = false by simp [hne2],
            show (j == 0) = false by simp [hj0], show (j == q.kB - 1) = false by simp [hjk],
            Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact hrevA
    have hrevB : ∀ j < q.kB, cornerEffBot q.flipLR d b (q.kB - 1 - j) = q.kC - 1 - cornerEffBot q b d j := by
      intro j hj
      unfold cornerEffBot
      have hkB := q.hkB; have hC := q.kC_pos
      have hflkB : q.flipLR.kB = q.kB := rfl
      rw [hflkB, hq_kC]
      have hrevC : rowIdx q.flipLR.bc (q.kB - 1 - j) = q.kC - 1 - rowIdx q.bc j := by
        have hr := rowIdx_rev q.bc (q.kB - 1) (q.kB - 1 - j) (by omega)
        have hsub : q.kB - 1 - (q.kB - 1 - j) = j := by omega
        rw [hsub] at hr
        have heq : q.flipLR.bc = (fun i => q.bc (q.kB - 1 - 1 - i)) := by
          funext i; dsimp only [SlantedParams.flipLR]; congr 1
        rw [heq]; unfold SlantedParams.kC; omega
      by_cases hj0 : j = 0
      · subst hj0
        have h1 : q.kB - 1 - 0 = q.kB - 1 := by omega
        have h2 : q.kB - 1 ≠ 0 := by omega
        have h3 : (q.kB - 1 == 0) = false := by simp [h2]
        have h4 : (0 == q.kB - 1) = false := by simp [Ne.symm h2]
        rw [h1]; simp only [h3, h4, beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        cases hb' : b
        · simp only [Bool.false_eq_true, ↓reduceIte]; simpa [h1] using hrevC
        · have := hC2_of b (fun h => Or.inl (hb h)) hb'; simp only [↓reduceIte]; omega
      · by_cases hjk : j = q.kB - 1
        · subst hjk
          have h1 : q.kB - 1 - (q.kB - 1) = 0 := by omega
          have h2 : q.kB - 1 ≠ 0 := by omega
          have h3 : (q.kB - 1 == 0) = false := by simp [h2]
          have h4 : (0 == q.kB - 1) = false := by simp [Ne.symm h2]
          rw [h1]; simp only [h3, h4, beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          cases hd' : d
          · simp only [Bool.false_eq_true, ↓reduceIte]; simpa [h1] using hrevC
          · have := hC2_of d (fun h => Or.inr (hd h)) hd'; simp only [↓reduceIte]; omega
        · have hne1 : q.kB - 1 - j ≠ 0 := by omega
          have hne2 : q.kB - 1 - j ≠ q.kB - 1 := by omega
          simp only [show (q.kB - 1 - j == 0) = false by simp [hne1],
            show (q.kB - 1 - j == q.kB - 1) = false by simp [hne2],
            show (j == 0) = false by simp [hj0], show (j == q.kB - 1) = false by simp [hjk],
            Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact hrevC
    have hiso : GraphIso (cornerGrid q a b c d) (cornerGrid q.flipLR c d a b) := {
      toFun := flipLRVert q
      invFun := flipLRVert q
      left_inv := fun x hx => flipLRVert_invol q x (hcv_sub x (List.mem_filter.mp hx).2)
      right_inv := fun y hy => by
        have hsv : slantedVert q.flipLR y = true := by
          have hv := (List.mem_filter.mp hy).2
          unfold cornerVert at hv; unfold slantedVert
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv ⊢
          have hA := q.flipLR.kA_pos; have hC := q.flipLR.kC_pos
          cases a <;> cases b <;> simp at hv <;> omega
        have h1 := flipLRVert_invol q.flipLR y hsv
        rw [flipLRVert_eq_flipLR, flipLRVert_eq_flipLR] at h1; exact h1
      map_mem := fun x hx => by
        simp only [cornerGrid, List.mem_filter, List.mem_range] at hx ⊢
        have hv := hcv_lr x hx.2
        refine ⟨?_, hv⟩
        unfold cornerVert at hv
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
        have hA := q.flipLR.kA_le_kB; have hC := q.flipLR.kC_le_kB
        have hAp := q.flipLR.kA_pos; have hCp := q.flipLR.kC_pos
        cases a <;> cases b <;> simp at hv <;> omega
      inv_mem := fun y hy => by
        simp only [cornerGrid, List.mem_filter, List.mem_range] at hy ⊢
        have hv : cornerVert q a b c d (flipLRVert q y) = true := by
          have hy2 := hy.2
          unfold cornerVert at hy2 ⊢
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hy2 ⊢
          rw [hq_kA, hq_kC] at hy2
          have hkB_eq : q.flipLR.kB = q.kB := rfl; rw [hkB_eq] at hy2
          unfold flipLRVert vertA vertB vertC
          rcases hy2 with (⟨⟨h0, hlo⟩, hhi⟩ | ⟨h1, hlt⟩) | ⟨⟨h2, hlo⟩, hhi⟩
          · simp only [h0, beq_self_eq_true, ↓reduceIte,
              show ∀ n, (3 * n) % 3 = 0 by omega, show ∀ n, (3 * n) / 3 = n by omega]
            have := q.kA_pos
            cases ha' : a <;> cases hc' : c <;> simp [ha', hc'] at hlo hhi ⊢ <;>
              (try have := hA2_of a (fun h => Or.inl (ha h)) ha') <;>
              (try have := hA2_of c (fun h => Or.inr (hc h)) hc') <;> omega
          · simp [h1]; omega
          · simp only [h2, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, beq_iff_eq, ↓reduceIte,
              show ∀ n, (3 * n + 2) % 3 = 2 by omega, show ∀ n, (3 * n + 2) / 3 = n by omega]
            have := q.kC_pos
            cases hb' : b <;> cases hd' : d <;> simp [hb', hd'] at hlo hhi ⊢ <;>
              (try have := hC2_of b (fun h => Or.inl (hb h)) hb') <;>
              (try have := hC2_of d (fun h => Or.inr (hd h)) hd') <;> omega
        refine ⟨?_, hv⟩
        unfold cornerVert at hv
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
        have hA := q.kA_le_kB; have hC := q.kC_le_kB; have hAp := q.kA_pos; have hCp := q.kC_pos
        cases c <;> cases d <;> simp at hv <;> omega
      map_mult := fun x hx y hy => by
        simp only [cornerGrid]
        have hxv := (List.mem_filter.mp hx).2
        have hyv := (List.mem_filter.mp hy).2
        have hxv' := hcv_lr x hxv
        have hyv' := hcv_lr y hyv
        suffices he : cornerEdge q.flipLR c d a b (flipLRVert q x) (flipLRVert q y) =
            cornerEdge q a b c d x y by rw [he]
        apply Bool.eq_iff_iff.mpr
        have hcL : q.flipLR.cL = q.cR := rfl; have hcR : q.flipLR.cR = q.cL := rfl
        have hkB_eq : q.flipLR.kB = q.kB := rfl
        have hT_lt : ∀ j < q.kB, cornerEffTop q a c j < q.kA := by
          intro j hj; unfold cornerEffTop
          split
          · rename_i h; simp only [Bool.and_eq_true] at h; have := hA2_of a (fun hh => Or.inl (ha hh)) h.2; omega
          · split
            · have := q.kA_pos; omega
            · unfold SlantedParams.kA; have := rowIdx_mono q.tc (show j ≤ q.kB - 1 by omega); omega
        have hB_lt : ∀ j < q.kB, cornerEffBot q b d j < q.kC := by
          intro j hj; unfold cornerEffBot
          split
          · rename_i h; simp only [Bool.and_eq_true] at h; have := hC2_of b (fun hh => Or.inl (hb hh)) h.2; omega
          · split
            · have := q.kC_pos; omega
            · unfold SlantedParams.kC; have := rowIdx_mono q.bc (show j ≤ q.kB - 1 by omega); omega
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
        have hA_hi : (if c then q.kA - 2 else q.kA - 1) < q.kA := by have := q.kA_pos; cases c <;> simp <;> omega
        have hC_hi : (if d then q.kC - 2 else q.kC - 1) < q.kC := by have := q.kC_pos; cases d <;> simp <;> omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rcases hy3 with hy3 | hy3 | hy3 <;>
          (rw [hx3] at hxv hxv' ⊢; rw [hy3] at hyv hyv' ⊢)
        · rw [flipLRVert_A] at hxv' ⊢; rw [flipLRVert_A] at hyv' ⊢
          rw [cornerVert_A] at hxv hyv hxv' hyv'
          rw [cornerEdge_AA, cornerEdge_AA]; omega
        · rw [flipLRVert_A] at hxv' ⊢; rw [flipLRVert_B] at hyv' ⊢
          rw [cornerVert_A] at hxv hxv'; rw [cornerVert_B] at hyv hyv'
          rw [cornerEdge_AB, cornerEdge_AB, hrevT _ hyv]
          have := hT_lt _ hyv; omega
        · rw [flipLRVert_A] at hxv' ⊢; rw [flipLRVert_C] at hyv' ⊢
          rw [cornerVert_A] at hxv hxv'; rw [cornerVert_C] at hyv hyv'
          rw [hq_kA] at hxv'; rw [hq_kC] at hyv'
          rw [cornerEdge_AC, cornerEdge_AC, hq_kA, hq_kC, hcL, hcR]
          constructor <;> rintro ⟨_, _, ⟨hc', h1, h2⟩ | ⟨hc', h1, h2⟩⟩
          · exact ⟨hxv, hyv, Or.inr ⟨hc', by omega, by omega⟩⟩
          · exact ⟨hxv, hyv, Or.inl ⟨hc', by omega, by omega⟩⟩
          · exact ⟨hxv', hyv', Or.inr ⟨hc', by omega, by omega⟩⟩
          · exact ⟨hxv', hyv', Or.inl ⟨hc', by omega, by omega⟩⟩
        · rw [flipLRVert_B] at hxv' ⊢; rw [flipLRVert_A] at hyv' ⊢
          rw [cornerVert_B] at hxv hxv'; rw [cornerVert_A] at hyv hyv'
          rw [cornerEdge_symm, cornerEdge_AB, cornerEdge_symm, cornerEdge_AB, hrevT _ hxv]
          have := hT_lt _ hxv; omega
        · rw [flipLRVert_B] at hxv' ⊢; rw [flipLRVert_B] at hyv' ⊢
          rw [cornerVert_B] at hxv hyv hxv' hyv'
          rw [cornerEdge_BB, cornerEdge_BB]; omega
        · rw [flipLRVert_B] at hxv' ⊢; rw [flipLRVert_C] at hyv' ⊢
          rw [cornerVert_B] at hxv hxv'; rw [cornerVert_C] at hyv hyv'
          rw [cornerEdge_BC, cornerEdge_BC, hrevB _ hxv]
          have := hB_lt _ hxv; omega
        · rw [flipLRVert_C] at hxv' ⊢; rw [flipLRVert_A] at hyv' ⊢
          rw [cornerVert_C] at hxv hxv'; rw [cornerVert_A] at hyv hyv'
          rw [hq_kC] at hxv'; rw [hq_kA] at hyv'
          rw [cornerEdge_symm, cornerEdge_AC, cornerEdge_symm, cornerEdge_AC, hq_kA, hq_kC, hcL, hcR]
          constructor <;> rintro ⟨_, _, ⟨hc', h1, h2⟩ | ⟨hc', h1, h2⟩⟩
          · exact ⟨hyv, hxv, Or.inr ⟨hc', by omega, by omega⟩⟩
          · exact ⟨hyv, hxv, Or.inl ⟨hc', by omega, by omega⟩⟩
          · exact ⟨hyv', hxv', Or.inr ⟨hc', by omega, by omega⟩⟩
          · exact ⟨hyv', hxv', Or.inl ⟨hc', by omega, by omega⟩⟩
        · rw [flipLRVert_C] at hxv' ⊢; rw [flipLRVert_B] at hyv' ⊢
          rw [cornerVert_C] at hxv hxv'; rw [cornerVert_B] at hyv hyv'
          rw [cornerEdge_symm, cornerEdge_BC, cornerEdge_symm, cornerEdge_BC, hrevB _ hyv]
          have := hB_lt _ hyv; omega
        · rw [flipLRVert_C] at hxv' ⊢; rw [flipLRVert_C] at hyv' ⊢
          rw [cornerVert_C] at hxv hyv hxv' hyv'
          rw [cornerEdge_CC, cornerEdge_CC]; omega
    }
    exact ⟨canReduceIn_of_iso ⟨hiso⟩, canReduceIn_of_iso ⟨hiso.symm⟩⟩
  -- Step 3: reduce RT (dRT → p.redRT) via flipLR
  have h3 : CanReduceIn (cornerGrid p p.redLT p.redLB dRT dRB) m ↔
      CanReduceIn (cornerGrid p p.redLT p.redLB p.redRT dRB) m := by
    cases h : dRT
    · cases hr : p.redRT
      · exact Iff.rfl
      · have hl1 := hflipLR_iff p p.redLT p.redLB false dRB id id (by simp) hdRB
        have hl2 := hflipLR_iff p p.redLT p.redLB true dRB id id (fun _ => hr) hdRB
        have hstep := cornerGrid_step_LT (p := p.flipLR) (by rw [p.flipLR_score]; exact hs)
          (by rw [p.flipLR_redLT]; exact hr) dRB p.redLT p.redLB (by rw [p.flipLR_redRT]; exact id)
        exact hl1.trans ((sp_step_preserves_opt hstep).trans hl2.symm)
    · rw [hdRT h]
  -- Step 4: reduce RB (dRB → p.redRB) via flipLR + flipTB
  have h4 : CanReduceIn (cornerGrid p p.redLT p.redLB p.redRT dRB) m ↔
      CanReduceIn (cornerGrid p p.redLT p.redLB p.redRT p.redRB) m := by
    cases h : dRB
    · cases hr : p.redRB
      · exact Iff.rfl
      · have hl1 := hflipLR_iff p p.redLT p.redLB p.redRT false id id id (by simp)
        have hl2 := hflipLR_iff p p.redLT p.redLB p.redRT true id id id (fun _ => hr)
        have hiso1 := cornerGrid_flipTBIso p.flipLR p.redRT false p.redLT p.redLB
        have hiso2 := cornerGrid_flipTBIso p.flipLR p.redRT true p.redLT p.redLB
        have hstep := cornerGrid_step_LT (p := p.flipLR.flipTB)
          (by rw [SlantedParams.flipTB_score, p.flipLR_score]; exact hs)
          (by change p.flipLR.redLB = true; rw [p.flipLR_redLB]; exact hr)
          p.redRT p.redLB p.redLT (by change p.redLB = true → p.flipLR.redRB = true; rw [p.flipLR_redRB]; exact id)
        have hmid : CanReduceIn (cornerGrid p.flipLR p.redRT false p.redLT p.redLB) m ↔
            CanReduceIn (cornerGrid p.flipLR p.redRT true p.redLT p.redLB) m :=
          ⟨fun hc => canReduceIn_of_iso ⟨hiso2.symm⟩ ((sp_step_preserves_opt hstep).mp (canReduceIn_of_iso ⟨hiso1⟩ hc)),
           fun hc => canReduceIn_of_iso ⟨hiso1.symm⟩ ((sp_step_preserves_opt hstep).mpr (canReduceIn_of_iso ⟨hiso2⟩ hc))⟩
        exact hl1.trans (hmid.trans hl2.symm)
    · rw [hdRB h]
  rw [← cornerGrid_red_eq]
  exact h1.trans (h2.trans (h3.trans h4))

/-- `CanReduceIn (slantedGrid p) m ↔ CanReduceIn (spSlantedGrid p) m` for `5 ≤ p.score`! -/
theorem canReduceIn_slantedGrid_iff_sp {p : SlantedParams} (hs : 5 ≤ p.score) {m : Nat} :
    CanReduceIn (slantedGrid p) m ↔ CanReduceIn (spSlantedGrid p) m := by
  rw [← cornerGrid_false_eq]
  exact canReduceIn_cornerGrid_iff_sp hs (by simp) (by simp) (by simp) (by simp)

/-- For every slanted grid with `6 ≤ p.score` (`Φ ≥ 2`), `spSlantedGrid p` is `IsSPReduced`! -/
theorem spSlantedGrid_isSPReduced {p : SlantedParams} (hs : 6 ≤ p.score) :
    (spSlantedGrid p).IsSPReduced := by
  have hs5 : 5 ≤ p.score := by omega
  have hsimple : (spSlantedGrid p).IsSimple := by
    refine ⟨fun u => ?_, fun u v => by simp only [spSlantedGrid]; split <;> omega⟩
    simp only [spSlantedGrid]
    suffices hf : spSlantedEdge p u u = false by simp [hf]
    have hu : u = vertA (u / 3) ∨ u = vertB (u / 3) ∨ u = vertC (u / 3) := by have := div3_add_mod3 u; omega
    cases h : spSlantedEdge p u u
    · rfl
    · exfalso; rcases hu with hu | hu | hu <;> rw [hu] at h
      · rw [spSlantedEdge_AA] at h; omega
      · rw [spSlantedEdge_BB] at h; omega
      · rw [spSlantedEdge_CC] at h; omega
  have hnbrA : ∀ (q : SlantedParams), 6 ≤ q.score → ∀ r, q.rL ≤ r → r ≤ q.rR →
      ∃ a b c, a ≠ vertA r ∧ b ≠ vertA r ∧ c ≠ vertA r ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        0 < (spSlantedGrid q).mult (vertA r) a ∧
        0 < (spSlantedGrid q).mult (vertA r) b ∧
        0 < (spSlantedGrid q).mult (vertA r) c := by
    intro q hqs r hlo hhi
    have hqs5 : 5 ≤ q.score := by omega
    have hqA_pos := q.kA_pos; have hqB := q.hkB
    by_cases hlt : r < q.rR
    · by_cases hgt : q.rL < r
      · rcases q.exists_effTop_eq hqs5 hlo hhi with ⟨j, hj, hje⟩
        exact ⟨vertA (r - 1), vertA (r + 1), vertB j,
          by unfold vertA; omega, by unfold vertA; omega, by unfold vertA vertB; omega,
          by unfold vertA; omega, by unfold vertA vertB; omega, by unfold vertA vertB; omega,
          by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AA q r (r - 1)).mpr ⟨⟨hlo, hhi⟩, ⟨by omega, by omega⟩, Or.inr (by omega)⟩)]; omega,
          by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AA q r (r + 1)).mpr ⟨⟨hlo, hhi⟩, ⟨by omega, by omega⟩, Or.inl rfl⟩)]; omega,
          by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AB q r j).mpr ⟨⟨hlo, hhi⟩, hj, hje.symm⟩)]; omega⟩
      · have hrL : r = q.rL := by omega
        cases hcL : q.cL
        · have hkB3 : 3 ≤ q.kB := by
            unfold SlantedParams.score at hqs; have := q.kA_le_kB; have := q.kC_le_kB
            cases hcR : q.cR <;> simp [hcL, hcR] at hqs <;> omega
          have heff0 : q.effTop 0 = q.rL := by
            unfold SlantedParams.effTop SlantedParams.rL
            have hne : (0 == q.kB - 1) = false := by simp [show (0 : Nat) ≠ q.kB - 1 by omega]
            cases q.redLT <;> simp [hne, rowIdx]
          have heff1 : q.effTop 1 = q.rL := by
            unfold SlantedParams.effTop SlantedParams.rL SlantedParams.redLT
            have hne0 : (1 == 0) = false := by decide
            have hneK : (1 == q.kB - 1) = false := by simp [show (1 : Nat) ≠ q.kB - 1 by omega]
            simp only [hne0, hneK, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcL, Bool.not_false, Bool.true_and]
            cases htc0 : q.tc 0 <;> simp [htc0, rowIdx]
          exact ⟨vertA (r + 1), vertB 0, vertB 1,
            by unfold vertA; omega, by unfold vertA vertB; omega, by unfold vertA vertB; omega,
            by unfold vertA vertB; omega, by unfold vertB; omega, by unfold vertA vertB; omega,
            by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AA q r (r + 1)).mpr ⟨⟨hlo, hhi⟩, ⟨by omega, by omega⟩, Or.inl rfl⟩)]; omega,
            by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AB q r 0).mpr ⟨⟨hlo, hhi⟩, by omega, by rw [heff0, hrL]⟩)]; omega,
            by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AB q r 1).mpr ⟨⟨hlo, hhi⟩, by omega, by rw [heff1, hrL]⟩)]; omega⟩
        · have hredLT : q.redLT = false := by unfold SlantedParams.redLT; simp [hcL]
          have hredLB : q.redLB = false := by unfold SlantedParams.redLB; simp [hcL]
          have hr0 : r = 0 := by unfold SlantedParams.rL at hrL; rw [hredLT] at hrL; simp at hrL; exact hrL
          have hs0 : q.sL = 0 := by unfold SlantedParams.sL; rw [hredLB]; simp
          have hsR0 : 0 ≤ q.sR := by have := q.sL_le_sR hqs5; omega
          have heff0 : q.effTop 0 = 0 := by
            unfold SlantedParams.effTop
            have hne : (0 == q.kB - 1) = false := by simp [show (0 : Nat) ≠ q.kB - 1 by omega]
            simp [hredLT, hne, rowIdx]
          exact ⟨vertA 1, vertB 0, vertC 0,
            by unfold vertA; omega, by unfold vertA vertB; omega, by unfold vertA vertC; omega,
            by unfold vertA vertB; omega, by unfold vertB vertC; omega, by unfold vertA vertC; omega,
            by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AA q r 1).mpr ⟨⟨hlo, hhi⟩, ⟨by omega, by omega⟩, Or.inl (by omega)⟩)]; omega,
            by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AB q r 0).mpr ⟨⟨hlo, hhi⟩, by omega, by omega⟩)]; omega,
            by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AC q r 0).mpr ⟨⟨hlo, hhi⟩, ⟨by omega, hsR0⟩, Or.inl ⟨hcL, hr0, rfl⟩⟩)]; omega⟩
    · by_cases hgt : q.rL < r
      · have hr_eq : r = q.rR := by omega
        cases hcR : q.cR
        · have hkB3 : 3 ≤ q.kB := by
            unfold SlantedParams.score at hqs; have := q.kA_le_kB; have := q.kC_le_kB
            cases hcL : q.cL <;> simp [hcL, hcR] at hqs <;> omega
          have heff_last : q.effTop (q.kB - 1) = q.rR := by
            unfold SlantedParams.effTop SlantedParams.rR
            have hne : (q.kB - 1 == 0) = false := by simp [show q.kB - 1 ≠ 0 by omega]
            cases q.redRT <;> simp [hne, SlantedParams.kA]
          have heff_prev : q.effTop (q.kB - 2) = q.rR := by
            unfold SlantedParams.effTop SlantedParams.rR SlantedParams.redRT
            have hne0 : (q.kB - 2 == 0) = false := by simp [show q.kB - 2 ≠ 0 by omega]
            have hneK : (q.kB - 2 == q.kB - 1) = false := by simp [show q.kB - 2 ≠ q.kB - 1 by omega]
            simp only [hne0, hneK, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcR, Bool.not_false, Bool.true_and]
            have hstep : q.kB - 1 = (q.kB - 2) + 1 := by omega
            unfold SlantedParams.kA; rw [hstep, rowIdx]
            cases q.tc (q.kB - 2) <;> simp
          exact ⟨vertA (r - 1), vertB (q.kB - 1), vertB (q.kB - 2),
            by unfold vertA; omega, by unfold vertA vertB; omega, by unfold vertA vertB; omega,
            by unfold vertA vertB; omega, by unfold vertB; omega, by unfold vertA vertB; omega,
            by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AA q r (r - 1)).mpr ⟨⟨hlo, hhi⟩, ⟨by omega, by omega⟩, Or.inr (by omega)⟩)]; omega,
            by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AB q r (q.kB - 1)).mpr ⟨⟨hlo, hhi⟩, by omega, by rw [heff_last, hr_eq]⟩)]; omega,
            by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AB q r (q.kB - 2)).mpr ⟨⟨hlo, hhi⟩, by omega, by rw [heff_prev, hr_eq]⟩)]; omega⟩
        · have hredRT : q.redRT = false := by unfold SlantedParams.redRT; simp [hcR]
          have hredRB : q.redRB = false := by unfold SlantedParams.redRB; simp [hcR]
          have hr_kA : r = q.kA - 1 := by unfold SlantedParams.rR at hr_eq; rw [hredRT] at hr_eq; simp at hr_eq; exact hr_eq
          have hsR_kC : q.sR = q.kC - 1 := by unfold SlantedParams.sR; rw [hredRB]; simp
          have hsL_le : q.sL ≤ q.kC - 1 := by have := q.sL_le_sR hqs5; omega
          have heff_last : q.effTop (q.kB - 1) = q.kA - 1 := by
            unfold SlantedParams.effTop
            have hne : (q.kB - 1 == 0) = false := by simp [show q.kB - 1 ≠ 0 by omega]
            simp [hne, hredRT, SlantedParams.kA]
          exact ⟨vertA (r - 1), vertB (q.kB - 1), vertC (q.kC - 1),
            by unfold vertA; omega, by unfold vertA vertB; omega, by unfold vertA vertC; omega,
            by unfold vertA vertB; omega, by unfold vertB vertC; omega, by unfold vertA vertC; omega,
            by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AA q r (r - 1)).mpr ⟨⟨hlo, hhi⟩, ⟨by omega, by omega⟩, Or.inr (by omega)⟩)]; omega,
            by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AB q r (q.kB - 1)).mpr ⟨⟨hlo, hhi⟩, by omega, by omega⟩)]; omega,
            by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AC q r (q.kC - 1)).mpr ⟨⟨hlo, hhi⟩, ⟨hsL_le, by omega⟩, Or.inr ⟨hcR, hr_kA, rfl⟩⟩)]; omega⟩
      · have hr_eq : q.rL = q.rR := by omega
        have hkB3 : 3 ≤ q.kB := by
          cases hkBc : q.kB - 2 with
          | succ _ => omega
          | zero =>
              have hkB2 : q.kB = 2 := by omega
              have hA_le := q.kA_le_kB; have hC_le := q.kC_le_kB
              unfold SlantedParams.score at hqs
              cases hcL : q.cL <;> cases hcR : q.cR <;> simp [hcL, hcR] at hqs <;> try omega
              have hA2 : q.kA = 2 := by omega
              unfold SlantedParams.rL SlantedParams.rR SlantedParams.redLT SlantedParams.redRT at hr_eq
              simp [hcL, hcR, hA2] at hr_eq
        have heff_all : ∀ j < q.kB, q.effTop j = r := by
          intro j hj
          have hlo_e : q.rL ≤ q.effTop j := by
            unfold SlantedParams.effTop SlantedParams.rL
            by_cases hj0 : j = 0
            · subst hj0
              have hne : (0 == q.kB - 1) = false := by simp [show (0 : Nat) ≠ q.kB - 1 by omega]
              cases q.redLT <;> simp [hne, rowIdx]
            · by_cases hjk : j = q.kB - 1
              · subst hjk
                have hne : (q.kB - 1 == 0) = false := by simp [show q.kB - 1 ≠ 0 by omega]
                cases hRT : q.redRT
                · simp [hne]
                  cases hLT : q.redLT
                  · simp
                  · simp; unfold SlantedParams.rL SlantedParams.rR at hr_eq; rw [hLT, hRT] at hr_eq; simp at hr_eq
                    unfold SlantedParams.kA at hr_eq; omega
                · simp [hne]
                  have := q.rL_le_rR hqs5; unfold SlantedParams.rL SlantedParams.rR at this
                  rw [hRT] at this; simp at this; exact this
              · have h1 : (j == 0) = false := by simp [hj0]
                have h2 : (j == q.kB - 1) = false := by simp [hjk]
                simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                cases hLT : q.redLT
                · simp
                · simp; unfold SlantedParams.redLT at hLT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLT
                  have h01 : rowIdx q.tc 1 = 1 := by simp [rowIdx, hLT.2]
                  have hm := rowIdx_mono q.tc (show 1 ≤ j by omega); omega
          have hhi_e : q.effTop j ≤ q.rR := by
            unfold SlantedParams.effTop SlantedParams.rR
            by_cases hj0 : j = 0
            · subst hj0
              have hne : (0 == q.kB - 1) = false := by simp [show (0 : Nat) ≠ q.kB - 1 by omega]
              cases hLT : q.redLT
              · simp [hne, rowIdx]
              · simp
                unfold SlantedParams.rL SlantedParams.rR at hr_eq; rw [hLT] at hr_eq; simp at hr_eq; omega
            · by_cases hjk : j = q.kB - 1
              · subst hjk
                have hne : (q.kB - 1 == 0) = false := by simp [show q.kB - 1 ≠ 0 by omega]
                cases hRT : q.redRT <;> simp [hne]
                unfold SlantedParams.kA; omega
              · have h1 : (j == 0) = false := by simp [hj0]
                have h2 : (j == q.kB - 1) = false := by simp [hjk]
                simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                cases hRT : q.redRT
                · simp; unfold SlantedParams.kA; have := rowIdx_mono q.tc (show j ≤ q.kB - 1 by omega); omega
                · simp; unfold SlantedParams.redRT at hRT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRT
                  have hstep : q.kB - 1 = (q.kB - 2) + 1 := by omega
                  have hm := rowIdx_mono q.tc (show j ≤ q.kB - 2 by omega)
                  unfold SlantedParams.kA; rw [hstep, rowIdx, hRT.2]; simp; omega
          omega
        exact ⟨vertB 0, vertB 1, vertB 2,
          by unfold vertA vertB; omega, by unfold vertA vertB; omega, by unfold vertA vertB; omega,
          by unfold vertB; omega, by unfold vertB; omega, by unfold vertB; omega,
          by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AB q r 0).mpr ⟨⟨hlo, hhi⟩, by omega, (heff_all 0 (by omega)).symm⟩)]; omega,
          by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AB q r 1).mpr ⟨⟨hlo, hhi⟩, by omega, (heff_all 1 (by omega)).symm⟩)]; omega,
          by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_AB q r 2).mpr ⟨⟨hlo, hhi⟩, by omega, (heff_all 2 (by omega)).symm⟩)]; omega⟩
  refine ⟨hsimple, ?_, ?_⟩
  · intro v hv
    simp only [spSlantedGrid, List.mem_filter, List.mem_range] at hv
    have hv3 : v = vertA (v / 3) ∨ v = vertB (v / 3) ∨ v = vertC (v / 3) := by have := div3_add_mod3 v; omega
    rcases hv3 with hv3 | hv3 | hv3 <;> rw [hv3] at hv ⊢
    · have ⟨hlo, hhi⟩ := (spSlantedVert_A p (v / 3)).mp hv.2
      rcases hnbrA p hs (v / 3) hlo hhi with ⟨a, b, c, ha, hb, hc, hab, hbc, hca, ea, eb, ec⟩
      exact deg_ge_3_of_nbrs ha hb hc hab hbc hca ea eb ec
    · have hj := (spSlantedVert_B p (v / 3)).mp hv.2
      have hkB := p.hkB
      -- Every B j has 3 distinct neighbors: A (effTop j), C (effBot j), and B (j+1 or j-1)!
      have heT_in : p.rL ≤ p.effTop (v / 3) ∧ p.effTop (v / 3) ≤ p.rR := by
        have hlo_e : p.rL ≤ p.effTop (v / 3) := by
          unfold SlantedParams.effTop SlantedParams.rL
          by_cases hj0 : v / 3 = 0
          · rw [hj0]; have hne : (0 == p.kB - 1) = false := by simp [show (0 : Nat) ≠ p.kB - 1 by omega]
            cases p.redLT <;> simp [hne, rowIdx]
          · by_cases hjk : v / 3 = p.kB - 1
            · rw [hjk]; have hne : (p.kB - 1 == 0) = false := by simp [show p.kB - 1 ≠ 0 by omega]
              cases hRT : p.redRT
              · simp [hne]
                cases hLT : p.redLT
                · simp
                · simp; have := p.rL_le_rR hs5; unfold SlantedParams.rL SlantedParams.rR at this
                  rw [hLT, hRT] at this; simp at this; unfold SlantedParams.kA at this; omega
              · simp [hne]
                have := p.rL_le_rR hs5; unfold SlantedParams.rL SlantedParams.rR at this
                rw [hRT] at this; simp at this; omega
            · have h1 : (v / 3 == 0) = false := by simp [hj0]
              have h2 : (v / 3 == p.kB - 1) = false := by simp [hjk]
              simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              cases hLT : p.redLT
              · simp
              · simp; unfold SlantedParams.redLT at hLT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLT
                have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, hLT.2]
                have hm := rowIdx_mono p.tc (show 1 ≤ v / 3 by omega); omega
        have hhi_e : p.effTop (v / 3) ≤ p.rR := by
          unfold SlantedParams.effTop SlantedParams.rR
          by_cases hj0 : v / 3 = 0
          · rw [hj0]; have hne : (0 == p.kB - 1) = false := by simp [show (0 : Nat) ≠ p.kB - 1 by omega]
            cases hLT : p.redLT
            · simp [hne, rowIdx]
            · simp; have := p.rL_le_rR hs5; unfold SlantedParams.rL SlantedParams.rR at this
              rw [hLT] at this; simp at this; omega
          · by_cases hjk : v / 3 = p.kB - 1
            · rw [hjk]; have hne : (p.kB - 1 == 0) = false := by simp [show p.kB - 1 ≠ 0 by omega]
              cases hRT : p.redRT <;> simp [hne]
              unfold SlantedParams.kA; omega
            · have h1 : (v / 3 == 0) = false := by simp [hj0]
              have h2 : (v / 3 == p.kB - 1) = false := by simp [hjk]
              simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              cases hRT : p.redRT
              · simp; unfold SlantedParams.kA; have := rowIdx_mono p.tc (show v / 3 ≤ p.kB - 1 by omega); omega
              · simp; unfold SlantedParams.redRT at hRT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRT
                have hstep : p.kB - 1 = (p.kB - 2) + 1 := by omega
                have hm := rowIdx_mono p.tc (show v / 3 ≤ p.kB - 2 by omega)
                unfold SlantedParams.kA; rw [hstep, rowIdx, hRT.2]; simp; omega
        exact ⟨hlo_e, hhi_e⟩
      have heB_in : p.sL ≤ p.effBot (v / 3) ∧ p.effBot (v / 3) ≤ p.sR := by
        -- same proof via p.flipTB
        have hlo_e : p.sL ≤ p.effBot (v / 3) := by
          unfold SlantedParams.effBot SlantedParams.sL
          by_cases hj0 : v / 3 = 0
          · rw [hj0]; have hne : (0 == p.kB - 1) = false := by simp [show (0 : Nat) ≠ p.kB - 1 by omega]
            cases p.redLB <;> simp [hne, rowIdx]
          · by_cases hjk : v / 3 = p.kB - 1
            · rw [hjk]; have hne : (p.kB - 1 == 0) = false := by simp [show p.kB - 1 ≠ 0 by omega]
              cases hRB : p.redRB
              · simp [hne]
                cases hLB : p.redLB
                · simp
                · simp; have := p.sL_le_sR hs5; unfold SlantedParams.sL SlantedParams.sR at this
                  rw [hLB, hRB] at this; simp at this; unfold SlantedParams.kC at this; omega
              · simp [hne]
                have := p.sL_le_sR hs5; unfold SlantedParams.sL SlantedParams.sR at this
                rw [hRB] at this; simp at this; omega
            · have h1 : (v / 3 == 0) = false := by simp [hj0]
              have h2 : (v / 3 == p.kB - 1) = false := by simp [hjk]
              simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              cases hLB : p.redLB
              · simp
              · simp; unfold SlantedParams.redLB at hLB; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLB
                have h01 : rowIdx p.bc 1 = 1 := by simp [rowIdx, hLB.2]
                have hm := rowIdx_mono p.bc (show 1 ≤ v / 3 by omega); omega
        have hhi_e : p.effBot (v / 3) ≤ p.sR := by
          unfold SlantedParams.effBot SlantedParams.sR
          by_cases hj0 : v / 3 = 0
          · rw [hj0]; have hne : (0 == p.kB - 1) = false := by simp [show (0 : Nat) ≠ p.kB - 1 by omega]
            cases hLB : p.redLB
            · simp [hne, rowIdx]
            · simp; have := p.sL_le_sR hs5; unfold SlantedParams.sL SlantedParams.sR at this
              rw [hLB] at this; simp at this; omega
          · by_cases hjk : v / 3 = p.kB - 1
            · rw [hjk]; have hne : (p.kB - 1 == 0) = false := by simp [show p.kB - 1 ≠ 0 by omega]
              cases hRB : p.redRB <;> simp [hne]
              unfold SlantedParams.kC; omega
            · have h1 : (v / 3 == 0) = false := by simp [hj0]
              have h2 : (v / 3 == p.kB - 1) = false := by simp [hjk]
              simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              cases hRB : p.redRB
              · simp; unfold SlantedParams.kC; have := rowIdx_mono p.bc (show v / 3 ≤ p.kB - 1 by omega); omega
              · simp; unfold SlantedParams.redRB at hRB; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRB
                have hstep : p.kB - 1 = (p.kB - 2) + 1 := by omega
                have hm := rowIdx_mono p.bc (show v / 3 ≤ p.kB - 2 by omega)
                unfold SlantedParams.kC; rw [hstep, rowIdx, hRB.2]; simp; omega
        exact ⟨hlo_e, hhi_e⟩
      let jnbr := if v / 3 + 1 < p.kB then v / 3 + 1 else v / 3 - 1
      have hjnbr : jnbr < p.kB ∧ (v / 3 + 1 = jnbr ∨ jnbr + 1 = v / 3) := by
        dsimp only [jnbr]; split <;> omega
      exact deg_ge_3_of_nbrs (a := vertA (p.effTop (v / 3))) (b := vertC (p.effBot (v / 3))) (c := vertB jnbr)
        (by unfold vertA vertB; omega) (by unfold vertB vertC; omega) (by unfold vertB; omega)
        (by unfold vertA vertC; omega) (by unfold vertB vertC; omega) (by unfold vertA vertB; omega)
        (by simp only [spSlantedGrid]; rw [spSlantedEdge_symm, if_pos ((spSlantedEdge_AB p _ _).mpr ⟨heT_in, hj, rfl⟩)]; omega)
        (by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_BC p _ _).mpr ⟨hj, heB_in, rfl⟩)]; omega)
        (by simp only [spSlantedGrid]; rw [if_pos ((spSlantedEdge_BB p _ _).mpr ⟨hj, hjnbr.1, hjnbr.2⟩)]; omega)
    · have ⟨hlo, hhi⟩ := (spSlantedVert_C p (v / 3)).mp hv.2
      rcases hnbrA p.flipTB (by rw [p.flipTB_score]; exact hs) (v / 3) hlo hhi with
        ⟨a, b, c, ha, hb, hc, hab, hbc, hca, ea, eb, ec⟩
      have he := spSlantedGrid_flipTBIso p
      have hne_inv : ∀ x y, x ≠ y → flipTBVert x ≠ flipTBVert y := fun x y hxy h =>
        hxy (by rw [← flipTBVert_invol x, ← flipTBVert_invol y, h])
      have hmult_tb : ∀ u, (spSlantedGrid p).mult (vertC (v / 3)) (flipTBVert u) =
          (spSlantedGrid p.flipTB).mult (vertA (v / 3)) u := by
        intro u
        simp only [spSlantedGrid]
        have h := flipTBVert_spSlantedEdge p (vertC (v / 3)) (flipTBVert u)
        rw [flipTBVert_C, flipTBVert_invol] at h
        rw [← h]
      exact deg_ge_3_of_nbrs
        (a := flipTBVert a) (b := flipTBVert b) (c := flipTBVert c)
        (by rw [← flipTBVert_A]; exact hne_inv a (vertA (v / 3)) ha)
        (by rw [← flipTBVert_A]; exact hne_inv b (vertA (v / 3)) hb)
        (by rw [← flipTBVert_A]; exact hne_inv c (vertA (v / 3)) hc)
        (hne_inv a b hab) (hne_inv b c hbc) (hne_inv c a hca)
        (by rw [hmult_tb]; exact ea) (by rw [hmult_tb]; exact eb) (by rw [hmult_tb]; exact ec)
  · exact numEdges_pos_of_mult_pos (u := vertB 0) (v := vertB 1) (by
      simp only [spSlantedGrid]
      have := p.hkB
      rw [if_pos ((spSlantedEdge_BB p 0 1).mpr ⟨by omega, by omega, Or.inl rfl⟩)]
      omega)

end SlantedGridDef

/-! ## Section 3: Lemma B1 (Base Case: `Φ(S) ≥ 1 → ¬ CanReduceIn (slantedGrid p) 0`) -/

section LemmaB1

open ReduceIt.OptimalYDelta

/-- Safe conditional edge contraction (contracts `(u, v)` into `u` if `u ≠ v` and `0 < G.mult u v`). -/
noncomputable def contractIf (G : Multigraph) (u v : Nat) : Multigraph :=
  if h : u ≠ v ∧ 0 < G.mult u v then G.contractEdge u v h.1 h.2 else G

theorem canReduceIn_of_contractIf {G : Multigraph} {u v m : Nat} (hG : CanReduceIn G m) :
    CanReduceIn (contractIf G u v) m := by
  unfold contractIf
  split
  · rename_i h; exact canReduceIn_of_contractEdge h.1 h.2 hG
  · exact hG

theorem mem_verts_contractIf {G : Multigraph} {u v x : Nat} (hx : x ∈ G.verts) (hne : x ≠ v) :
    x ∈ (contractIf G u v).verts := by
  unfold contractIf
  split
  · simp only [Multigraph.contractEdge, mem_eraseSorted]; exact ⟨hx, hne⟩
  · exact hx

theorem mult_contractIf_ge {G : Multigraph} {u v x y : Nat} (hx : x ≠ v) (hy : y ≠ v) :
    G.mult x y ≤ (contractIf G u v).mult x y := by
  unfold contractIf
  split
  · simp only [Multigraph.contractEdge]
    have h1 : ¬(x = v ∨ y = v) := by omega
    simp only [h1, ↓reduceIte]
    split
    · rename_i h; rcases h with ⟨rfl, rfl⟩; omega
    · split
      · rename_i h; rcases h with ⟨rfl, _⟩; omega
      · split
        · rename_i h; rcases h with ⟨_, rfl⟩; omega
        · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem mult_contractIf_merge {G : Multigraph} {u v z : Nat}
    (hne : u ≠ v) (huv : 0 < G.mult u v) (hzu : z ≠ u) (hzv : z ≠ v) :
    G.mult u z + G.mult v z ≤ (contractIf G u v).mult u z := by
  unfold contractIf
  rw [dif_pos ⟨hne, huv⟩]
  simp only [Multigraph.contractEdge]
  have h1 : ¬(u = v ∨ z = v) := by omega
  have h3 : u = u ∧ z ≠ u := ⟨rfl, hzu⟩
  simp only [h1, h3, ↓reduceIte]
  exact Nat.le_refl _

/-- Splice index `j₀` out of a Boolean sequence `f : Nat → Bool`. -/
def spliceAt (f : Nat → Bool) (j₀ : Nat) (i : Nat) : Bool :=
  if i < j₀ then f i else f (i + 1)

theorem rowIdx_spliceAt_le (f : Nat → Bool) (j₀ : Nat) :
    ∀ i ≤ j₀, rowIdx (spliceAt f j₀) i = rowIdx f i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
      intro hi
      simp only [rowIdx, spliceAt, show i < j₀ by omega, ↓reduceIte, ih (by omega)]

theorem rowIdx_spliceAt_ge (f : Nat → Bool) (j₀ : Nat) :
    ∀ i, j₀ ≤ i → rowIdx (spliceAt f j₀) i + (if f j₀ then 0 else 1) = rowIdx f (i + 1) := by
  intro i
  induction i with
  | zero =>
      intro hi
      have : j₀ = 0 := by omega
      subst this
      simp [rowIdx]
  | succ i ih =>
      intro hi
      by_cases heq : i + 1 = j₀
      · subst heq
        rw [rowIdx_spliceAt_le f (i + 1) (i + 1) (Nat.le_refl _)]
        simp [rowIdx]
      · have ih' := ih (by omega)
        have hstep : rowIdx f (i + 1 + 1) = rowIdx f (i + 1) + if f (i + 1) then 0 else 1 := rfl
        rw [hstep, rowIdx]
        simp only [spliceAt, show ¬(i < j₀) by omega, ↓reduceIte]
        omega

/-- Splice column `j₀` out of `p` (`3 ≤ p.kB`, `j₀ < p.kB - 1`). -/
def SlantedParams.splice (p : SlantedParams) (hkB3 : 3 ≤ p.kB) (j₀ : Nat) : SlantedParams :=
  ⟨p.kB - 1, by omega, spliceAt p.tc j₀, spliceAt p.bc j₀, p.cL, p.cR⟩

theorem SlantedParams.splice_kA (p : SlantedParams) (hkB3 : 3 ≤ p.kB) {j₀ : Nat} (hj : j₀ < p.kB - 1) :
    (p.splice hkB3 j₀).kA + (if p.tc j₀ then 0 else 1) = p.kA := by
  unfold SlantedParams.kA SlantedParams.splice
  dsimp only
  have h := rowIdx_spliceAt_ge p.tc j₀ (p.kB - 2) (by omega)
  have h1 : p.kB - 1 - 1 = p.kB - 2 := by omega
  have h2 : p.kB - 2 + 1 = p.kB - 1 := by omega
  rw [h1]; rw [h2] at h
  omega

theorem SlantedParams.splice_kC (p : SlantedParams) (hkB3 : 3 ≤ p.kB) {j₀ : Nat} (hj : j₀ < p.kB - 1) :
    (p.splice hkB3 j₀).kC + (if p.bc j₀ then 0 else 1) = p.kC := by
  unfold SlantedParams.kC SlantedParams.splice
  dsimp only
  have h := rowIdx_spliceAt_ge p.bc j₀ (p.kB - 2) (by omega)
  have h1 : p.kB - 1 - 1 = p.kB - 2 := by omega
  have h2 : p.kB - 2 + 1 = p.kB - 1 := by omega
  rw [h1]; rw [h2] at h
  omega

/-- Drop column `0` from `p` (`3 ≤ p.kB`) and set the left cap to `cL'`. -/
def SlantedParams.dropLeft (p : SlantedParams) (hkB3 : 3 ≤ p.kB) (cL' : Bool) : SlantedParams :=
  ⟨p.kB - 1, by omega, fun i => p.tc (i + 1), fun i => p.bc (i + 1), cL', p.cR⟩

theorem rowIdx_shift1 (f : Nat → Bool) (i : Nat) :
    rowIdx (fun k => f (k + 1)) i + (if f 0 then 0 else 1) = rowIdx f (i + 1) := by
  have h := rowIdx_spliceAt_ge f 0 i (Nat.zero_le i)
  have heq : spliceAt f 0 = fun k => f (k + 1) := by funext k; simp [spliceAt]
  rw [heq] at h; exact h

theorem SlantedParams.dropLeft_kA (p : SlantedParams) (hkB3 : 3 ≤ p.kB) (cL' : Bool) :
    (p.dropLeft hkB3 cL').kA + (if p.tc 0 then 0 else 1) = p.kA := by
  unfold SlantedParams.kA SlantedParams.dropLeft
  dsimp only
  have h := rowIdx_shift1 p.tc (p.kB - 2)
  have h1 : p.kB - 1 - 1 = p.kB - 2 := by omega
  have h2 : p.kB - 2 + 1 = p.kB - 1 := by omega
  rw [h1]; rw [h2] at h; omega

theorem SlantedParams.dropLeft_kC (p : SlantedParams) (hkB3 : 3 ≤ p.kB) (cL' : Bool) :
    (p.dropLeft hkB3 cL').kC + (if p.bc 0 then 0 else 1) = p.kC := by
  unfold SlantedParams.kC SlantedParams.dropLeft
  dsimp only
  have h := rowIdx_shift1 p.bc (p.kB - 2)
  have h1 : p.kB - 1 - 1 = p.kB - 2 := by omega
  have h2 : p.kB - 2 + 1 = p.kB - 1 := by omega
  rw [h1]; rw [h2] at h; omega

/-- Helper: `slantedGrid` vertex membership iff. -/
theorem mem_slantedGrid_verts (p : SlantedParams) (v : Nat) :
    v ∈ (slantedGrid p).verts ↔ slantedVert p v = true := by
  simp only [slantedGrid, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
  intro hv
  unfold slantedVert at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have hA := p.kA_le_kB; have hC := p.kC_le_kB
  omega

/-- Rule 1 for Lemma B1: if `p.tc j₀ = true` and `p.bc j₀ = true`, contracting `(B j₀, B (j₀+1))`
    gives `slantedGrid (p.splice hkB3 j₀)` as a subgraph! -/
private theorem canReduceIn_splice_both {p : SlantedParams} (hkB3 : 3 ≤ p.kB)
    {j₀ m : Nat} (hj : j₀ < p.kB - 1) (htc : p.tc j₀ = true) (hbc : p.bc j₀ = true)
    (hG : CanReduceIn (slantedGrid p) m) :
    CanReduceIn (slantedGrid (p.splice hkB3 j₀)) m := by
  let G1 := contractIf (slantedGrid p) (vertB j₀) (vertB (j₀ + 1))
  have hG1 : CanReduceIn G1 m := canReduceIn_of_contractIf hG
  have hneB : vertB j₀ ≠ vertB (j₀ + 1) := by unfold vertB; omega
  have heB : 0 < (slantedGrid p).mult (vertB j₀) (vertB (j₀ + 1)) := by
    simp only [slantedGrid]
    rw [if_pos ((slantedEdge_BB p j₀ (j₀ + 1)).mpr ⟨by omega, by omega, Or.inl rfl⟩)]; omega
  let p' := p.splice hkB3 j₀
  have hkA' : p'.kA = p.kA := by have := p.splice_kA hkB3 hj; rw [htc] at this; simp at this; exact this
  have hkC' : p'.kC = p.kC := by have := p.splice_kC hkB3 hj; rw [hbc] at this; simp at this; exact this
  let f : Nat → Nat := fun v =>
    if v % 3 == 1 then (if v / 3 ≤ j₀ then v else vertB (v / 3 + 1)) else v
  let g : Nat → Nat := fun v =>
    if v % 3 == 1 then (if v / 3 ≤ j₀ then v else vertB (v / 3 - 1)) else v
  have hfA : ∀ r, f (vertA r) = vertA r := fun r => by
    dsimp only [f]; unfold vertA
    have : (3 * r) % 3 = 0 := by omega
    simp [this]
  have hfC : ∀ s, f (vertC s) = vertC s := fun s => by
    dsimp only [f]; unfold vertC
    have : (3 * s + 2) % 3 = 2 := by omega
    simp [this]
  have hfB : ∀ j, f (vertB j) = if j ≤ j₀ then vertB j else vertB (j + 1) := fun j => by
    dsimp only [f]; unfold vertB
    have hm : (3 * j + 1) % 3 = 1 := by omega
    have hd : (3 * j + 1) / 3 = j := by omega
    simp [hm, hd]
  have emb : SubgraphEmb (slantedGrid p') G1 := {
    f := f
    g := g
    left_inv := fun x _ => by
      have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
      rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
      · rw [hfA]; dsimp only [g]; unfold vertA
        have : (3 * (x / 3)) % 3 = 0 := by omega
        simp [this]
      · rw [hfB]; split
        · rename_i hle
          dsimp only [g]; unfold vertB
          have hm : (3 * (x / 3) + 1) % 3 = 1 := by omega
          have hd : (3 * (x / 3) + 1) / 3 = x / 3 := by omega
          simp [hm, hd, hle]
        · rename_i hgt
          dsimp only [g]; unfold vertB
          have hm : (3 * (x / 3 + 1) + 1) % 3 = 1 := by omega
          have hd : (3 * (x / 3 + 1) + 1) / 3 = x / 3 + 1 := by omega
          have hnot : ¬(x / 3 + 1 ≤ j₀) := by omega
          simp [hm, hd, hnot]
      · rw [hfC]; dsimp only [g]; unfold vertC
        have : (3 * (x / 3) + 2) % 3 = 2 := by omega
        simp [this]
    map_mem := fun x hx => by
      rw [mem_slantedGrid_verts] at hx
      apply mem_verts_contractIf
      · rw [mem_slantedGrid_verts]
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] at hx ⊢
        · rw [hfA, slantedVert_A]; rw [slantedVert_A] at hx; omega
        · rw [hfB]; rw [slantedVert_B] at hx
          split <;> (rw [slantedVert_B]; dsimp only [p', SlantedParams.splice] at hx; omega)
        · rw [hfC, slantedVert_C]; rw [slantedVert_C] at hx; omega
      · have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
        · rw [hfA]; unfold vertA vertB; omega
        · rw [hfB]; split <;> (unfold vertB; omega)
        · rw [hfC]; unfold vertC vertB; omega
    map_le := fun x _ y _ => by
      simp only [slantedGrid]
      cases he : slantedEdge p' x y
      · simp
      · simp only [↓reduceIte]
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
        have hkeep : ∀ u v, u ≠ vertB (j₀ + 1) → v ≠ vertB (j₀ + 1) →
            slantedEdge p u v = true → 1 ≤ G1.mult u v := fun u v hu hv huv => by
          have := mult_contractIf_ge (G := slantedGrid p) (u := vertB j₀) (v := vertB (j₀ + 1)) hu hv
          simp only [slantedGrid, huv, ↓reduceIte] at this; exact this
        have hmerge : ∀ z, z ≠ vertB j₀ → z ≠ vertB (j₀ + 1) →
            slantedEdge p (vertB (j₀ + 1)) z = true → 1 ≤ G1.mult (vertB j₀) z := fun z h1 h2 hz => by
          have hm := mult_contractIf_merge hneB heB h1 h2
          change (slantedGrid p).mult (vertB j₀) z + (slantedGrid p).mult (vertB (j₀ + 1)) z ≤ G1.mult (vertB j₀) z at hm
          simp only [slantedGrid, hz, ↓reduceIte] at hm; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rcases hy3 with hy3 | hy3 | hy3 <;> rw [hx3, hy3] at he ⊢
        · rw [hfA, hfA]; rw [slantedEdge_AA] at he
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
            ((slantedEdge_AA p _ _).mpr ⟨by omega, by omega, he.2.2⟩)
        · rw [hfA, hfB]; rw [slantedEdge_AB] at he
          have hltB : y / 3 < p.kB - 1 := he.2.1
          split
          · rename_i hle
            have hrow : rowIdx p'.tc (y / 3) = rowIdx p.tc (y / 3) := rowIdx_spliceAt_le p.tc j₀ (y / 3) hle
            exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertB; omega)
              ((slantedEdge_AB p _ _).mpr ⟨by omega, by omega, by omega⟩)
          · rename_i hgt
            have hrow := rowIdx_spliceAt_ge p.tc j₀ (y / 3) (by omega)
            rw [htc] at hrow; simp at hrow
            have hrow' : rowIdx p'.tc (y / 3) = rowIdx p.tc (y / 3 + 1) := hrow
            exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertB; omega)
              ((slantedEdge_AB p _ _).mpr ⟨by omega, by omega, by omega⟩)
        · rw [hfA, hfC]; rw [slantedEdge_AC] at he
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertC vertB; omega)
            ((slantedEdge_AC p _ _).mpr ⟨by omega, by omega, by rcases he.2.2 with h | h; exact Or.inl h; exact Or.inr ⟨h.1, by omega, by omega⟩⟩)
        · rw [hfB, hfA, G1.symm]; rw [slantedEdge_symm, slantedEdge_AB] at he
          have hltB : x / 3 < p.kB - 1 := he.2.1
          split
          · rename_i hle
            have hrow : rowIdx p'.tc (x / 3) = rowIdx p.tc (x / 3) := rowIdx_spliceAt_le p.tc j₀ (x / 3) hle
            exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertB; omega)
              ((slantedEdge_AB p _ _).mpr ⟨by omega, by omega, by omega⟩)
          · rename_i hgt
            have hrow := rowIdx_spliceAt_ge p.tc j₀ (x / 3) (by omega)
            rw [htc] at hrow; simp at hrow
            have hrow' : rowIdx p'.tc (x / 3) = rowIdx p.tc (x / 3 + 1) := hrow
            exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertB; omega)
              ((slantedEdge_AB p _ _).mpr ⟨by omega, by omega, by omega⟩)
        · rw [hfB, hfB]; rw [slantedEdge_BB] at he
          have h1 : x / 3 < p.kB - 1 := he.1; have h2 : y / 3 < p.kB - 1 := he.2.1
          split <;> split
          · exact hkeep _ _ (by unfold vertB; omega) (by unfold vertB; omega)
              ((slantedEdge_BB p _ _).mpr ⟨by omega, by omega, he.2.2⟩)
          · have hxj : x / 3 = j₀ := by omega
            have hyj : y / 3 = j₀ + 1 := by omega
            rw [hxj, hyj]
            exact hmerge _ (by unfold vertB; omega) (by unfold vertB; omega)
              ((slantedEdge_BB p _ _).mpr ⟨by omega, by omega, Or.inl rfl⟩)
          · have hyj : y / 3 = j₀ := by omega
            have hxj : x / 3 = j₀ + 1 := by omega
            rw [hxj, hyj, G1.symm]
            exact hmerge _ (by unfold vertB; omega) (by unfold vertB; omega)
              ((slantedEdge_BB p _ _).mpr ⟨by omega, by omega, Or.inl rfl⟩)
          · exact hkeep _ _ (by unfold vertB; omega) (by unfold vertB; omega)
              ((slantedEdge_BB p _ _).mpr ⟨by omega, by omega, by omega⟩)
        · rw [hfB, hfC]; rw [slantedEdge_BC] at he
          have hltB : x / 3 < p.kB - 1 := he.1
          split
          · rename_i hle
            have hrow : rowIdx p'.bc (x / 3) = rowIdx p.bc (x / 3) := rowIdx_spliceAt_le p.bc j₀ (x / 3) hle
            exact hkeep _ _ (by unfold vertB; omega) (by unfold vertC vertB; omega)
              ((slantedEdge_BC p _ _).mpr ⟨by omega, by omega, by omega⟩)
          · rename_i hgt
            have hrow := rowIdx_spliceAt_ge p.bc j₀ (x / 3) (by omega)
            rw [hbc] at hrow; simp at hrow
            have hrow' : rowIdx p'.bc (x / 3) = rowIdx p.bc (x / 3 + 1) := hrow
            exact hkeep _ _ (by unfold vertB; omega) (by unfold vertC vertB; omega)
              ((slantedEdge_BC p _ _).mpr ⟨by omega, by omega, by omega⟩)
        · rw [hfC, hfA, G1.symm]; rw [slantedEdge_symm, slantedEdge_AC] at he
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertC vertB; omega)
            ((slantedEdge_AC p _ _).mpr ⟨by omega, by omega, by rcases he.2.2 with h | h; exact Or.inl h; exact Or.inr ⟨h.1, by omega, by omega⟩⟩)
        · rw [hfC, hfB, G1.symm]; rw [slantedEdge_symm, slantedEdge_BC] at he
          have hltB : y / 3 < p.kB - 1 := he.1
          split
          · rename_i hle
            have hrow : rowIdx p'.bc (y / 3) = rowIdx p.bc (y / 3) := rowIdx_spliceAt_le p.bc j₀ (y / 3) hle
            exact hkeep _ _ (by unfold vertB; omega) (by unfold vertC vertB; omega)
              ((slantedEdge_BC p _ _).mpr ⟨by omega, by omega, by omega⟩)
          · rename_i hgt
            have hrow := rowIdx_spliceAt_ge p.bc j₀ (y / 3) (by omega)
            rw [hbc] at hrow; simp at hrow
            have hrow' : rowIdx p'.bc (y / 3) = rowIdx p.bc (y / 3 + 1) := hrow
            exact hkeep _ _ (by unfold vertB; omega) (by unfold vertC vertB; omega)
              ((slantedEdge_BC p _ _).mpr ⟨by omega, by omega, by omega⟩)
        · rw [hfC, hfC]; rw [slantedEdge_CC] at he
          exact hkeep _ _ (by unfold vertC vertB; omega) (by unfold vertC vertB; omega)
            ((slantedEdge_CC p _ _).mpr ⟨by omega, by omega, he.2.2⟩)
  }
  exact canReduceIn_of_subgraphEmb emb hG1

/-- Rule 2 & Rule 3 unified for Lemma B1: dropping column `0` and setting `cL' = true`!
    Works for ANY `p` with `3 ≤ p.kB` (whether `p.cL = false` or `p.cL = true`)! -/
private theorem canReduceIn_dropLeft_cap {p : SlantedParams} (hkB3 : 3 ≤ p.kB) {m : Nat}
    (hG : CanReduceIn (slantedGrid p) m) :
    CanReduceIn (slantedGrid (p.dropLeft hkB3 true)) m := by
  let aL : Nat := if p.tc 0 then 0 else 1
  let cL_v : Nat := if p.bc 0 then 0 else 1
  have haL_lt : aL < p.kA := by
    dsimp only [aL]; cases h : p.tc 0
    · simp; unfold SlantedParams.kA; have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, h]
      have := rowIdx_mono p.tc (show 1 ≤ p.kB - 1 by omega); omega
    · simp; exact p.kA_pos
  have hcL_lt : cL_v < p.kC := by
    dsimp only [cL_v]; cases h : p.bc 0
    · simp; unfold SlantedParams.kC; have h01 : rowIdx p.bc 1 = 1 := by simp [rowIdx, h]
      have := rowIdx_mono p.bc (show 1 ≤ p.kB - 1 by omega); omega
    · simp; exact p.kC_pos
  -- Step 1: if tc 0 = false, contract (A 1, A 0) into A 1
  let G1 := if p.tc 0 then slantedGrid p else contractIf (slantedGrid p) (vertA 1) (vertA 0)
  -- Step 2: if bc 0 = false, contract (C 1, C 0) into C 1
  let G2 := if p.bc 0 then G1 else contractIf G1 (vertC 1) (vertC 0)
  -- Step 3: contract (A aL, B 0) into A aL (creates edge (A aL, C cL_v)!)
  let G3 := contractIf G2 (vertA aL) (vertB 0)
  have hG1 : CanReduceIn G1 m := by dsimp only [G1]; split; exact hG; exact canReduceIn_of_contractIf hG
  have hG2 : CanReduceIn G2 m := by dsimp only [G2]; split; exact hG1; exact canReduceIn_of_contractIf hG1
  have hG3 : CanReduceIn G3 m := canReduceIn_of_contractIf hG2
  -- Monotonicity of edges on surviving vertices (anything ≠ A 0 when tc 0 = false, ≠ C 0 when bc 0 = false, ≠ B 0)
  have hG1_ge : ∀ u v, (p.tc 0 = false → u ≠ vertA 0 ∧ v ≠ vertA 0) →
      (slantedGrid p).mult u v ≤ G1.mult u v := by
    intro u v hne; dsimp only [G1]; cases ht : p.tc 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact mult_contractIf_ge (hne ht).1 (hne ht).2
    · simp only [↓reduceIte]; exact Nat.le_refl _
  have hG2_ge : ∀ u v, (p.bc 0 = false → u ≠ vertC 0 ∧ v ≠ vertC 0) →
      G1.mult u v ≤ G2.mult u v := by
    intro u v hne; dsimp only [G2]; cases hb : p.bc 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact mult_contractIf_ge (hne hb).1 (hne hb).2
    · simp only [↓reduceIte]; exact Nat.le_refl _
  have hG3_ge : ∀ u v, u ≠ vertB 0 → v ≠ vertB 0 → G2.mult u v ≤ G3.mult u v :=
    fun _ _ hu hv => mult_contractIf_ge hu hv
  -- Key edges in G2: (A aL, B 0) and (B 0, C cL_v)!
  have he_AB0_G1 : 0 < G1.mult (vertA aL) (vertB 0) := by
    dsimp only [G1, aL]; cases ht : p.tc 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : vertA 1 ≠ vertA 0 := by unfold vertA; omega
      have h01 : 0 < (slantedGrid p).mult (vertA 1) (vertA 0) := by
        simp only [slantedGrid]; rw [if_pos ((slantedEdge_AA p 1 0).mpr ⟨by simp [aL, ht] at haL_lt; exact haL_lt, p.kA_pos, Or.inr rfl⟩)]; omega
      have hm := mult_contractIf_merge hne h01 (z := vertB 0) (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
      have he0 : 0 < (slantedGrid p).mult (vertA 0) (vertB 0) := by
        simp only [slantedGrid]; rw [if_pos ((slantedEdge_AB p 0 0).mpr ⟨p.kA_pos, by omega, rfl⟩)]; omega
      omega
    · simp only [↓reduceIte, slantedGrid]
      rw [if_pos ((slantedEdge_AB p 0 0).mpr ⟨p.kA_pos, by omega, rfl⟩)]; omega
  have he_AB0_G2 : 0 < G2.mult (vertA aL) (vertB 0) := by
    have := hG2_ge (vertA aL) (vertB 0) (fun _ => ⟨by unfold vertA vertC; omega, by unfold vertB vertC; omega⟩)
    omega
  have he_BC0_G2 : 0 < G2.mult (vertB 0) (vertC cL_v) := by
    dsimp only [G2, cL_v]; cases hb : p.bc 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Multigraph.symm]
      have hne : vertC 1 ≠ vertC 0 := by unfold vertC; omega
      have h01 : 0 < G1.mult (vertC 1) (vertC 0) := by
        have hge := hG1_ge (vertC 1) (vertC 0) (fun _ => ⟨by unfold vertA vertC; omega, by unfold vertA vertC; omega⟩)
        have he : 0 < (slantedGrid p).mult (vertC 1) (vertC 0) := by
          simp only [slantedGrid]; rw [if_pos ((slantedEdge_CC p 1 0).mpr ⟨by simp [cL_v, hb] at hcL_lt; exact hcL_lt, p.kC_pos, Or.inr rfl⟩)]; omega
        omega
      have hm := mult_contractIf_merge hne h01 (z := vertB 0) (by unfold vertB vertC; omega) (by unfold vertB vertC; omega)
      have he0 : 0 < G1.mult (vertC 0) (vertB 0) := by
        have hge := hG1_ge (vertC 0) (vertB 0) (fun _ => ⟨by unfold vertA vertC; omega, by unfold vertA vertB; omega⟩)
        have he : 0 < (slantedGrid p).mult (vertC 0) (vertB 0) := by
          simp only [slantedGrid]; rw [slantedEdge_symm, if_pos ((slantedEdge_BC p 0 0).mpr ⟨by omega, p.kC_pos, rfl⟩)]; omega
        omega
      omega
    · simp only [↓reduceIte]
      have hge := hG1_ge (vertB 0) (vertC 0) (fun _ => ⟨by unfold vertA vertB; omega, by unfold vertA vertC; omega⟩)
      have he : 0 < (slantedGrid p).mult (vertB 0) (vertC 0) := by
        simp only [slantedGrid]; rw [if_pos ((slantedEdge_BC p 0 0).mpr ⟨by omega, p.kC_pos, rfl⟩)]; omega
      omega
  have he_cap_G3 : 0 < G3.mult (vertA aL) (vertC cL_v) := by
    have hm := mult_contractIf_merge (G := G2) (u := vertA aL) (v := vertB 0)
      (by unfold vertA vertB; omega) he_AB0_G2 (z := vertC cL_v)
      (by unfold vertA vertC; omega) (by unfold vertB vertC; omega)
    change G2.mult (vertA aL) (vertC cL_v) + G2.mult (vertB 0) (vertC cL_v) ≤ G3.mult (vertA aL) (vertC cL_v) at hm
    omega
  -- Now embed `slantedGrid (p.dropLeft hkB3 true)` into `G3`!
  let p' := p.dropLeft hkB3 true
  have hkA' : p'.kA + aL = p.kA := p.dropLeft_kA hkB3 true
  have hkC' : p'.kC + cL_v = p.kC := p.dropLeft_kC hkB3 true
  let f : Nat → Nat := fun v =>
    if v % 3 == 0 then vertA (v / 3 + aL)
    else if v % 3 == 1 then vertB (v / 3 + 1)
    else vertC (v / 3 + cL_v)
  let g : Nat → Nat := fun v =>
    if v % 3 == 0 then vertA (v / 3 - aL)
    else if v % 3 == 1 then vertB (v / 3 - 1)
    else vertC (v / 3 - cL_v)
  have hfA : ∀ r, f (vertA r) = vertA (r + aL) := fun r => by
    dsimp only [f]; unfold vertA
    have hm : (3 * r) % 3 = 0 := by omega
    have hd : (3 * r) / 3 = r := by omega
    simp [hm, hd]
  have hfB : ∀ j, f (vertB j) = vertB (j + 1) := fun j => by
    dsimp only [f]; unfold vertB
    have hm : (3 * j + 1) % 3 = 1 := by omega
    have hd : (3 * j + 1) / 3 = j := by omega
    simp [hm, hd]
  have hfC : ∀ s, f (vertC s) = vertC (s + cL_v) := fun s => by
    dsimp only [f]; unfold vertC
    have hm : (3 * s + 2) % 3 = 2 := by omega
    have hd : (3 * s + 2) / 3 = s := by omega
    simp [hm, hd]
  have emb : SubgraphEmb (slantedGrid p') G3 := {
    f := f
    g := g
    left_inv := fun x _ => by
      have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
      rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
      · rw [hfA]; dsimp only [g]; unfold vertA
        have hm : (3 * (x / 3 + aL)) % 3 = 0 := by omega
        have hd : (3 * (x / 3 + aL)) / 3 = x / 3 + aL := by omega
        simp [hm, hd]
      · rw [hfB]; dsimp only [g]; unfold vertB
        have hm : (3 * (x / 3 + 1) + 1) % 3 = 1 := by omega
        have hd : (3 * (x / 3 + 1) + 1) / 3 = x / 3 + 1 := by omega
        simp [hm, hd]
      · rw [hfC]; dsimp only [g]; unfold vertC
        have hm : (3 * (x / 3 + cL_v) + 2) % 3 = 2 := by omega
        have hd : (3 * (x / 3 + cL_v) + 2) / 3 = x / 3 + cL_v := by omega
        simp [hm, hd]
    map_mem := fun x hx => by
      rw [mem_slantedGrid_verts] at hx
      have hmem1 : f x ∈ G1.verts := by
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        have hmem0 : f x ∈ (slantedGrid p).verts := by
          rw [mem_slantedGrid_verts]
          rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] at hx ⊢
          · rw [slantedVert_A] at hx; rw [hfA, slantedVert_A]; omega
          · rw [slantedVert_B] at hx; rw [hfB, slantedVert_B]; dsimp only [p', SlantedParams.dropLeft] at hx; omega
          · rw [slantedVert_C] at hx; rw [hfC, slantedVert_C]; omega
        dsimp only [G1]; cases ht : p.tc 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply mem_verts_contractIf hmem0
          rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
          · rw [hfA]; unfold vertA; dsimp only [aL]; rw [ht]; simp; omega
          · rw [hfB]; unfold vertA vertB; omega
          · rw [hfC]; unfold vertA vertC; omega
        · simp only [↓reduceIte]; exact hmem0
      have hmem2 : f x ∈ G2.verts := by
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        dsimp only [G2]; cases hb : p.bc 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply mem_verts_contractIf hmem1
          rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
          · rw [hfA]; unfold vertA vertC; omega
          · rw [hfB]; unfold vertB vertC; omega
          · rw [hfC]; unfold vertC; dsimp only [cL_v]; rw [hb]; simp; omega
        · simp only [↓reduceIte]; exact hmem1
      apply mem_verts_contractIf hmem2
      have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
      rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
      · rw [hfA]; unfold vertA vertB; omega
      · rw [hfB]; unfold vertB; omega
      · rw [hfC]; unfold vertC vertB; omega
    map_le := fun x _ y _ => by
      simp only [slantedGrid]
      cases he : slantedEdge p' x y
      · simp
      · simp only [↓reduceIte]
        have hkeep : ∀ u v, (p.tc 0 = false → u ≠ vertA 0 ∧ v ≠ vertA 0) →
            (p.bc 0 = false → u ≠ vertC 0 ∧ v ≠ vertC 0) → u ≠ vertB 0 → v ≠ vertB 0 →
            slantedEdge p u v = true → 1 ≤ G3.mult u v := fun u v h1 h2 h3 h4 huv => by
          have g1 := hG1_ge u v h1
          have g2 := hG2_ge u v h2
          have g3 := hG3_ge u v h3 h4
          simp only [slantedGrid, huv, ↓reduceIte] at g1; omega
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rcases hy3 with hy3 | hy3 | hy3 <;> rw [hx3, hy3] at he ⊢
        · rw [hfA, hfA]; rw [slantedEdge_AA] at he
          exact hkeep _ _ (fun ht => by unfold vertA; dsimp only [aL]; rw [ht]; simp; omega)
            (fun _ => ⟨by unfold vertA vertC; omega, by unfold vertA vertC; omega⟩)
            (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
            ((slantedEdge_AA p _ _).mpr ⟨by omega, by omega, by omega⟩)
        · rw [hfA, hfB]; rw [slantedEdge_AB] at he
          have hsh : rowIdx p'.tc (y / 3) + aL = rowIdx p.tc (y / 3 + 1) := rowIdx_shift1 p.tc (y / 3)
          exact hkeep _ _ (fun ht => by unfold vertA vertB; dsimp only [aL]; rw [ht]; simp; omega)
            (fun _ => ⟨by unfold vertA vertC; omega, by unfold vertB vertC; omega⟩)
            (by unfold vertA vertB; omega) (by unfold vertB; omega)
            ((slantedEdge_AB p _ _).mpr ⟨by omega, by dsimp only [p', SlantedParams.dropLeft] at he; omega, by omega⟩)
        · rw [hfA, hfC]; rw [slantedEdge_AC] at he
          rcases he.2.2 with ⟨_, hr0, hs0⟩ | ⟨hcR, hrR, hsR⟩
          · rw [hr0, hs0]; simp only [Nat.zero_add]; exact he_cap_G3
          · exact hkeep _ _ (fun ht => by unfold vertA vertC; dsimp only [aL]; rw [ht]; simp; omega)
              (fun hb => by unfold vertA vertC; dsimp only [cL_v]; rw [hb]; simp; omega)
              (by unfold vertA vertB; omega) (by unfold vertC vertB; omega)
              ((slantedEdge_AC p _ _).mpr ⟨by omega, by omega,
                Or.inr ⟨hcR, by have := p'.kA_pos; omega, by have := p'.kC_pos; omega⟩⟩)
        · rw [hfB, hfA, G3.symm]; rw [slantedEdge_symm, slantedEdge_AB] at he
          have hsh : rowIdx p'.tc (x / 3) + aL = rowIdx p.tc (x / 3 + 1) := rowIdx_shift1 p.tc (x / 3)
          exact hkeep _ _ (fun ht => by unfold vertA vertB; dsimp only [aL]; rw [ht]; simp; omega)
            (fun _ => ⟨by unfold vertA vertC; omega, by unfold vertB vertC; omega⟩)
            (by unfold vertA vertB; omega) (by unfold vertB; omega)
            ((slantedEdge_AB p _ _).mpr ⟨by omega, by dsimp only [p', SlantedParams.dropLeft] at he; omega, by omega⟩)
        · rw [hfB, hfB]; rw [slantedEdge_BB] at he
          exact hkeep _ _ (fun _ => ⟨by unfold vertA vertB; omega, by unfold vertA vertB; omega⟩)
            (fun _ => ⟨by unfold vertB vertC; omega, by unfold vertB vertC; omega⟩)
            (by unfold vertB; omega) (by unfold vertB; omega)
            ((slantedEdge_BB p _ _).mpr ⟨by dsimp only [p', SlantedParams.dropLeft] at he; omega, by dsimp only [p', SlantedParams.dropLeft] at he; omega, by omega⟩)
        · rw [hfB, hfC]; rw [slantedEdge_BC] at he
          have hsh : rowIdx p'.bc (x / 3) + cL_v = rowIdx p.bc (x / 3 + 1) := rowIdx_shift1 p.bc (x / 3)
          exact hkeep _ _ (fun _ => ⟨by unfold vertA vertB; omega, by unfold vertA vertC; omega⟩)
            (fun hb => by unfold vertB vertC; dsimp only [cL_v]; rw [hb]; simp; omega)
            (by unfold vertB; omega) (by unfold vertC vertB; omega)
            ((slantedEdge_BC p _ _).mpr ⟨by dsimp only [p', SlantedParams.dropLeft] at he; omega, by omega, by omega⟩)
        · rw [hfC, hfA, G3.symm]; rw [slantedEdge_symm, slantedEdge_AC] at he
          rcases he.2.2 with ⟨_, hr0, hs0⟩ | ⟨hcR, hrR, hsR⟩
          · rw [hr0, hs0]; simp only [Nat.zero_add]; exact he_cap_G3
          · exact hkeep _ _ (fun ht => by unfold vertA vertC; dsimp only [aL]; rw [ht]; simp; omega)
              (fun hb => by unfold vertA vertC; dsimp only [cL_v]; rw [hb]; simp; omega)
              (by unfold vertA vertB; omega) (by unfold vertC vertB; omega)
              ((slantedEdge_AC p _ _).mpr ⟨by omega, by omega,
                Or.inr ⟨hcR, by have := p'.kA_pos; omega, by have := p'.kC_pos; omega⟩⟩)
        · rw [hfC, hfB, G3.symm]; rw [slantedEdge_symm, slantedEdge_BC] at he
          have hsh : rowIdx p'.bc (y / 3) + cL_v = rowIdx p.bc (y / 3 + 1) := rowIdx_shift1 p.bc (y / 3)
          exact hkeep _ _ (fun _ => ⟨by unfold vertA vertB; omega, by unfold vertA vertC; omega⟩)
            (fun hb => by unfold vertB vertC; dsimp only [cL_v]; rw [hb]; simp; omega)
            (by unfold vertB; omega) (by unfold vertC vertB; omega)
            ((slantedEdge_BC p _ _).mpr ⟨by dsimp only [p', SlantedParams.dropLeft] at he; omega, by omega, by omega⟩)
        · rw [hfC, hfC]; rw [slantedEdge_CC] at he
          exact hkeep _ _ (fun _ => ⟨by unfold vertA vertC; omega, by unfold vertA vertC; omega⟩)
            (fun hb => by unfold vertC; dsimp only [cL_v]; rw [hb]; simp; omega)
            (by unfold vertC vertB; omega) (by unfold vertC vertB; omega)
            ((slantedEdge_CC p _ _).mpr ⟨by omega, by omega, by omega⟩)
  }
  exact canReduceIn_of_subgraphEmb emb hG3

/-- Base case `kB = 2` of Lemma B1: `5 ≤ p.score → ¬ CanReduceIn (slantedGrid p) 0`. -/
private theorem slantedGrid_kB2_not_zero {p : SlantedParams} (hkB2 : p.kB = 2) (hs : 5 ≤ p.score) :
    ¬ CanReduceIn (slantedGrid p) 0 := by
  have hA_le := p.kA_le_kB; have hC_le := p.kC_le_kB
  have hA_eq : p.kA = if p.tc 0 then 1 else 2 := by
    unfold SlantedParams.kA; rw [hkB2]; simp [rowIdx]; cases p.tc 0 <;> simp
  have hC_eq : p.kC = if p.bc 0 then 1 else 2 := by
    unfold SlantedParams.kC; rw [hkB2]; simp [rowIdx]; cases p.bc 0 <;> simp
  -- Helper: kB = 2, cL = true, cR = true, tc 0 = false, bc 0 = true → contract (B 0, B 1) gives K₄ on {A 0, A 1, B 0, C 0}!
  have hcase_21 : ∀ (q : SlantedParams), q.kB = 2 → q.cL = true → q.cR = true →
      q.tc 0 = false → q.bc 0 = true → ¬ CanReduceIn (slantedGrid q) 0 := by
    intro q hqB hqL hqR hqtc hqbc hred
    have hqA : q.kA = 2 := by unfold SlantedParams.kA; rw [hqB]; simp [rowIdx, hqtc]
    have hqC : q.kC = 1 := by unfold SlantedParams.kC; rw [hqB]; simp [rowIdx, hqbc]
    let G1 := contractIf (slantedGrid q) (vertB 0) (vertB 1)
    have h1 : CanReduceIn G1 0 := canReduceIn_of_contractIf hred
    have hne : vertB 0 ≠ vertB 1 := by unfold vertB; omega
    have heB : 0 < (slantedGrid q).mult (vertB 0) (vertB 1) := by
      simp only [slantedGrid]; rw [if_pos ((slantedEdge_BB q 0 1).mpr ⟨by omega, by omega, Or.inl rfl⟩)]; omega
    have hkeep : ∀ u v, u ≠ vertB 1 → v ≠ vertB 1 → slantedEdge q u v = true → 0 < G1.mult u v := by
      intro u v hu hv huv
      have hge := mult_contractIf_ge (G := slantedGrid q) (u := vertB 0) (v := vertB 1) hu hv
      change (slantedGrid q).mult u v ≤ G1.mult u v at hge
      have hpos : (slantedGrid q).mult u v = 1 := by simp [slantedGrid, huv]
      omega
    have hA1B0 : 0 < G1.mult (vertA 1) (vertB 0) := by
      rw [G1.symm]
      have hm := mult_contractIf_merge hne heB (z := vertA 1) (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
      change (slantedGrid q).mult (vertB 0) (vertA 1) + (slantedGrid q).mult (vertB 1) (vertA 1) ≤ G1.mult (vertB 0) (vertA 1) at hm
      have he : 0 < (slantedGrid q).mult (vertB 1) (vertA 1) := by
        simp only [slantedGrid]; rw [slantedEdge_symm, if_pos ((slantedEdge_AB q 1 1).mpr ⟨by omega, by omega, by simp [rowIdx, hqtc]⟩)]; omega
      omega
    exact not_canReduceIn_zero_of_clique4 (G := G1)
      (v₀ := vertA 0) (v₁ := vertA 1) (v₂ := vertB 0) (v₃ := vertC 0)
      (by unfold vertA; omega) (by unfold vertA vertB; omega) (by unfold vertA vertC; omega)
      (by unfold vertA vertB; omega) (by unfold vertA vertC; omega) (by unfold vertB vertC; omega)
      (hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertA vertB; omega) ((slantedEdge_AA q 0 1).mpr ⟨by omega, by omega, Or.inl rfl⟩))
      (hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertB; omega) ((slantedEdge_AB q 0 0).mpr ⟨by omega, by omega, rfl⟩))
      (hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) ((slantedEdge_AC q 0 0).mpr ⟨by omega, by omega, Or.inl ⟨hqL, rfl, rfl⟩⟩))
      hA1B0
      (hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) ((slantedEdge_AC q 1 0).mpr ⟨by omega, by omega, Or.inr ⟨hqR, by omega, by omega⟩⟩))
      (hkeep _ _ (by unfold vertB; omega) (by unfold vertC vertB; omega) ((slantedEdge_BC q 0 0).mpr ⟨by omega, by omega, rfl⟩))
      h1
  -- Helper: kB = 2, cL = true, tc 0 = false, bc 0 = false → contract (B 1, A 1) and (B 1, C 1) gives K₄ on {A 0, B 0, C 0, B 1}!
  have hcase_22 : ∀ (q : SlantedParams), q.kB = 2 → q.cL = true →
      q.tc 0 = false → q.bc 0 = false → ¬ CanReduceIn (slantedGrid q) 0 := by
    intro q hqB hqL hqtc hqbc hred
    have hqA : q.kA = 2 := by unfold SlantedParams.kA; rw [hqB]; simp [rowIdx, hqtc]
    have hqC : q.kC = 2 := by unfold SlantedParams.kC; rw [hqB]; simp [rowIdx, hqbc]
    let G1 := contractIf (slantedGrid q) (vertB 1) (vertA 1)
    let G2 := contractIf G1 (vertB 1) (vertC 1)
    have h2 : CanReduceIn G2 0 := canReduceIn_of_contractIf (canReduceIn_of_contractIf hred)
    have hne1 : vertB 1 ≠ vertA 1 := by unfold vertA vertB; omega
    have he1 : 0 < (slantedGrid q).mult (vertB 1) (vertA 1) := by
      simp only [slantedGrid]; rw [slantedEdge_symm, if_pos ((slantedEdge_AB q 1 1).mpr ⟨by omega, by omega, by simp [rowIdx, hqtc]⟩)]; omega
    have hne2 : vertB 1 ≠ vertC 1 := by unfold vertB vertC; omega
    have he2 : 0 < G1.mult (vertB 1) (vertC 1) := by
      have hge := mult_contractIf_ge (G := slantedGrid q) (u := vertB 1) (v := vertA 1) (x := vertB 1) (y := vertC 1)
        (by unfold vertA vertB; omega) (by unfold vertA vertC; omega)
      change (slantedGrid q).mult (vertB 1) (vertC 1) ≤ G1.mult (vertB 1) (vertC 1) at hge
      have he : 0 < (slantedGrid q).mult (vertB 1) (vertC 1) := by
        simp only [slantedGrid]; rw [if_pos ((slantedEdge_BC q 1 1).mpr ⟨by omega, by omega, by simp [rowIdx, hqbc]⟩)]; omega
      omega
    have hkeep : ∀ u v, u ≠ vertA 1 → v ≠ vertA 1 → u ≠ vertC 1 → v ≠ vertC 1 →
        slantedEdge q u v = true → 0 < G2.mult u v := by
      intro u v h1 h2 h3 h4 huv
      have g1 := mult_contractIf_ge (G := slantedGrid q) (u := vertB 1) (v := vertA 1) h1 h2
      have g2 := mult_contractIf_ge (G := G1) (u := vertB 1) (v := vertC 1) h3 h4
      change (slantedGrid q).mult u v ≤ G1.mult u v at g1
      change G1.mult u v ≤ G2.mult u v at g2
      have hpos : (slantedGrid q).mult u v = 1 := by simp [slantedGrid, huv]
      omega
    have hA0B1 : 0 < G2.mult (vertA 0) (vertB 1) := by
      rw [G2.symm]
      have g2 := mult_contractIf_ge (G := G1) (u := vertB 1) (v := vertC 1) (x := vertB 1) (y := vertA 0)
        (by unfold vertB vertC; omega) (by unfold vertA vertC; omega)
      change G1.mult (vertB 1) (vertA 0) ≤ G2.mult (vertB 1) (vertA 0) at g2
      have hm := mult_contractIf_merge hne1 he1 (z := vertA 0) (by unfold vertA vertB; omega) (by unfold vertA; omega)
      change (slantedGrid q).mult (vertB 1) (vertA 0) + (slantedGrid q).mult (vertA 1) (vertA 0) ≤ G1.mult (vertB 1) (vertA 0) at hm
      have he : 0 < (slantedGrid q).mult (vertA 1) (vertA 0) := by
        simp only [slantedGrid]; rw [if_pos ((slantedEdge_AA q 1 0).mpr ⟨by omega, by omega, Or.inr rfl⟩)]; omega
      omega
    have hC0B1 : 0 < G2.mult (vertC 0) (vertB 1) := by
      rw [G2.symm]
      have hm := mult_contractIf_merge hne2 he2 (z := vertC 0) (by unfold vertB vertC; omega) (by unfold vertC; omega)
      change G1.mult (vertB 1) (vertC 0) + G1.mult (vertC 1) (vertC 0) ≤ G2.mult (vertB 1) (vertC 0) at hm
      have g1 := mult_contractIf_ge (G := slantedGrid q) (u := vertB 1) (v := vertA 1) (x := vertC 1) (y := vertC 0)
        (by unfold vertA vertC; omega) (by unfold vertA vertC; omega)
      change (slantedGrid q).mult (vertC 1) (vertC 0) ≤ G1.mult (vertC 1) (vertC 0) at g1
      have he : 0 < (slantedGrid q).mult (vertC 1) (vertC 0) := by
        simp only [slantedGrid]; rw [if_pos ((slantedEdge_CC q 1 0).mpr ⟨by omega, by omega, Or.inr rfl⟩)]; omega
      omega
    exact not_canReduceIn_zero_of_clique4 (G := G2)
      (v₀ := vertA 0) (v₁ := vertB 0) (v₂ := vertC 0) (v₃ := vertB 1)
      (by unfold vertA vertB; omega) (by unfold vertA vertC; omega) (by unfold vertA vertB; omega)
      (by unfold vertB vertC; omega) (by unfold vertB; omega) (by unfold vertB vertC; omega)
      (hkeep _ _ (by unfold vertA; omega) (by unfold vertA vertB; omega) (by unfold vertA vertC; omega) (by unfold vertB vertC; omega) ((slantedEdge_AB q 0 0).mpr ⟨by omega, by omega, rfl⟩))
      (hkeep _ _ (by unfold vertA; omega) (by unfold vertA vertC; omega) (by unfold vertA vertC; omega) (by unfold vertC; omega) ((slantedEdge_AC q 0 0).mpr ⟨by omega, by omega, Or.inl ⟨hqL, rfl, rfl⟩⟩))
      hA0B1
      (hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertA vertC; omega) (by unfold vertB vertC; omega) (by unfold vertC; omega) ((slantedEdge_BC q 0 0).mpr ⟨by omega, by omega, rfl⟩))
      (hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertA vertB; omega) (by unfold vertB vertC; omega) (by unfold vertB vertC; omega) ((slantedEdge_BB q 0 1).mpr ⟨by omega, by omega, Or.inl rfl⟩))
      hC0B1
      h2
  unfold SlantedParams.score at hs
  cases hcL : p.cL <;> cases hcR : p.cR <;> cases htc : p.tc 0 <;> cases hbc : p.bc 0 <;>
    simp [hcL, hcR, htc, hbc] at hA_eq hC_eq hs <;> (try omega)
  · -- cL=false, cR=true, tc 0=false, bc 0=false → flipLR!
    intro hred
    exact hcase_22 p.flipLR hkB2 hcR (by dsimp [SlantedParams.flipLR]; rw [hkB2]; simpa using htc)
      (by dsimp [SlantedParams.flipLR]; rw [hkB2]; simpa using hbc)
      (canReduceIn_of_iso ⟨slantedGrid_flipLRIso p⟩ hred)
  · exact hcase_22 p hkB2 hcL htc hbc
  · exact hcase_22 p hkB2 hcL htc hbc
  · exact hcase_21 p hkB2 hcL hcR htc hbc
  · intro hred
    exact hcase_21 p.flipTB hkB2 hcL hcR hbc htc (canReduceIn_of_iso ⟨slantedGrid_flipTBIso p⟩ hred)

/-- Helper: if `∀ j < n, f j = true`, then `rowIdx f n = 0`. -/
private theorem rowIdx_eq_zero_of_all_true (f : Nat → Bool) :
    ∀ n, (∀ j < n, f j = true) → rowIdx f n = 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      simp only [rowIdx, h n (by omega), ↓reduceIte, Nat.add_zero]
      exact ih (fun j hj => h j (by omega))

/-- Helper: `rowIdx f n = n` iff `∀ j < n, f j = false`; hence if `rowIdx f n < n`,
    there exists `j < n` with `f j = true`. -/
private theorem exists_true_of_rowIdx_lt (f : Nat → Bool) :
    ∀ n, rowIdx f n < n → ∃ j < n, f j = true := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
      intro h
      cases hfn : f n
      · simp only [rowIdx, hfn, Bool.false_eq_true, ↓reduceIte] at h
        rcases ih (by omega) with ⟨j, hj, hfj⟩
        exact ⟨j, by omega, hfj⟩
      · exact ⟨n, by omega, hfn⟩

/-- Helper: if `f 0 = false` and `rowIdx f n = 1` (`1 ≤ n`), then `∀ j, 1 ≤ j → j < n → f j = true`. -/
private theorem all_true_from_one_of_rowIdx_eq_one (f : Nat → Bool) (hf0 : f 0 = false) :
    ∀ n, 1 ≤ n → rowIdx f n = 1 → ∀ j, 1 ≤ j → j < n → f j = true := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
      intro _ hr j hj1 hjn
      have h01 : rowIdx f 1 = 1 := by simp [rowIdx, hf0]
      by_cases hn0 : n = 0
      · omega
      · have hge1 : 1 ≤ rowIdx f n := by have := rowIdx_mono f (show 1 ≤ n by omega); omega
        have hfn : f n = true := by
          cases hf : f n
          · simp only [rowIdx, hf, Bool.false_eq_true, ↓reduceIte] at hr; omega
          · rfl
        have hrn : rowIdx f n = 1 := by simp only [rowIdx, hfn, ↓reduceIte, Nat.add_zero] at hr; exact hr
        by_cases hjeq : j = n
        · subst hjeq; exact hfn
        · exact ih (by omega) hrn j hj1 (by omega)

/-- **Lemma B1 (Base Case)**: Every slanted grid with `Φ(S) ≥ 1` (i.e. `5 ≤ p.score`)
    cannot be reduced in 0 Y-Δ/Δ-Y moves! -/
theorem slantedGrid_not_canReduceIn_zero :
    ∀ (k : Nat) (p : SlantedParams), p.kB = k → 5 ≤ p.score → ¬ CanReduceIn (slantedGrid p) 0 := by
  intro k
  induction k with
  | zero => intro p hkB; have := p.hkB; omega
  | succ k ih =>
      intro p hkB hs hred
      by_cases hk2 : p.kB = 2
      · exact slantedGrid_kB2_not_zero hk2 hs hred
      · have hkB3 : 3 ≤ p.kB := by have := p.hkB; omega
        -- Check if ∃ j < p.kB - 1 with p.tc j = true ∧ p.bc j = true
        by_cases hex : ∃ j < p.kB - 1, p.tc j = true ∧ p.bc j = true
        · rcases hex with ⟨j₀, hj₀, htc, hbc⟩
          have hred' := canReduceIn_splice_both hkB3 hj₀ htc hbc hred
          have hkA' := p.splice_kA hkB3 hj₀; rw [htc] at hkA'; simp at hkA'
          have hkC' := p.splice_kC hkB3 hj₀; rw [hbc] at hkC'; simp at hkC'
          have hs' : 5 ≤ (p.splice hkB3 j₀).score := by
            unfold SlantedParams.score at hs ⊢
            change (p.splice hkB3 j₀).kA + (p.splice hkB3 j₀).kC + (if p.cL then 1 else 0) + (if p.cR then 1 else 0) ≥ 5
            omega
          exact ih (p.splice hkB3 j₀) (by dsimp [SlantedParams.splice]; omega) hs' hred'
        · -- No j < p.kB - 1 has both tc j = true and bc j = true!
          -- Helper: dropLeft works whenever score' ≥ 5
          have hdropL : 5 ≤ (p.dropLeft hkB3 true).score → False := fun hs' =>
            ih (p.dropLeft hkB3 true) (by dsimp [SlantedParams.dropLeft]; omega) hs'
              (canReduceIn_dropLeft_cap hkB3 hred)
          have hdropR : 5 ≤ (p.flipLR.dropLeft (by dsimp [SlantedParams.flipLR]; omega) true).score → False := fun hs' =>
            ih (p.flipLR.dropLeft (by dsimp [SlantedParams.flipLR]; omega) true)
              (by dsimp [SlantedParams.dropLeft, SlantedParams.flipLR]; omega) hs'
              (canReduceIn_dropLeft_cap (by dsimp [SlantedParams.flipLR]; omega)
                (canReduceIn_of_iso ⟨slantedGrid_flipLRIso p⟩ hred))
          have hdL_kA := p.dropLeft_kA hkB3 true
          have hdL_kC := p.dropLeft_kC hkB3 true
          have hfl_hkB3 : 3 ≤ p.flipLR.kB := hkB3
          have hdR_kA := p.flipLR.dropLeft_kA hfl_hkB3 true
          have hdR_kC := p.flipLR.dropLeft_kC hfl_hkB3 true
          rw [p.flipLR_kA] at hdR_kA; rw [p.flipLR_kC] at hdR_kC
          have hL_sc : (p.dropLeft hkB3 true).score =
              (p.dropLeft hkB3 true).kA + (p.dropLeft hkB3 true).kC + 1 + (if p.cR then 1 else 0) := by
            unfold SlantedParams.score; rfl
          have hR_sc : (p.flipLR.dropLeft hfl_hkB3 true).score =
              (p.flipLR.dropLeft hfl_hkB3 true).kA + (p.flipLR.dropLeft hfl_hkB3 true).kC + 1 + (if p.cL then 1 else 0) := by
            unfold SlantedParams.score; rfl
          have hfl_tc0 : p.flipLR.tc 0 = p.tc (p.kB - 2) := by
            dsimp only [SlantedParams.flipLR]; simp only [Nat.sub_zero]
          have hfl_bc0 : p.flipLR.bc 0 = p.bc (p.kB - 2) := by
            dsimp only [SlantedParams.flipLR]; simp only [Nat.sub_zero]
          rw [hfl_tc0] at hdR_kA; rw [hfl_bc0] at hdR_kC
          cases hcL : p.cL
          · -- cL = false: dropLeft raises cL 0→1!
            by_cases hgood : p.tc 0 = true ∨ p.bc 0 = true ∨ 6 ≤ p.score
            · apply hdropL
              rw [hL_sc]; unfold SlantedParams.score at hs; rw [hcL] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
              rcases hgood with h | h | h
              · rw [h] at hdL_kA; simp at hdL_kA; cases h' : p.bc 0 <;> simp [h'] at hdL_kC <;> omega
              · rw [h] at hdL_kC; simp at hdL_kC; cases h' : p.tc 0 <;> simp [h'] at hdL_kA <;> omega
              · unfold SlantedParams.score at h; rw [hcL] at h; simp at h
                cases h1 : p.tc 0 <;> cases h2 : p.bc 0 <;> simp [h1, h2] at hdL_kA hdL_kC <;> omega
            · -- tc 0 = false, bc 0 = false, score = 5!
              have htc0 : p.tc 0 = false := by cases h : p.tc 0; rfl; exact absurd (Or.inl h) hgood
              have hbc0 : p.bc 0 = false := by cases h : p.bc 0; rfl; exact absurd (Or.inr (Or.inl h)) hgood
              have hs5 : p.score = 5 := by omega
              cases hcR : p.cR
              · -- cR = false: if tc (kB-2) = false ∧ bc (kB-2) = false, then kA ≥ 3 ∧ kC ≥ 3 → score ≥ 6!
                have hstep : p.kB - 1 = (p.kB - 2) + 1 := by omega
                have htc_last_or : p.tc (p.kB - 2) = true ∨ p.bc (p.kB - 2) = true := by
                  cases h1 : p.tc (p.kB - 2) <;> cases h2 : p.bc (p.kB - 2)
                  · exfalso
                    have hA3 : 3 ≤ p.kA := by
                      unfold SlantedParams.kA; rw [hstep, rowIdx, h1]; simp
                      have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, htc0]
                      have := rowIdx_mono p.tc (show 1 ≤ p.kB - 2 by omega); omega
                    have hC3 : 3 ≤ p.kC := by
                      unfold SlantedParams.kC; rw [hstep, rowIdx, h2]; simp
                      have h01 : rowIdx p.bc 1 = 1 := by simp [rowIdx, hbc0]
                      have := rowIdx_mono p.bc (show 1 ≤ p.kB - 2 by omega); omega
                    unfold SlantedParams.score at hs5; simp [hcL, hcR] at hs5; omega
                  · exact Or.inr rfl
                  · exact Or.inl rfl
                  · exact Or.inl rfl
                apply hdropR
                rw [hR_sc]; unfold SlantedParams.score at hs5; simp [hcL, hcR] at hs5 ⊢
                rcases htc_last_or with h | h
                · rw [h] at hdR_kA; simp at hdR_kA; cases h' : p.bc (p.kB - 2) <;> simp [h'] at hdR_kC <;> omega
                · rw [h] at hdR_kC; simp at hdR_kC; cases h' : p.tc (p.kB - 2) <;> simp [h'] at hdR_kA <;> omega
              · -- cL = false, cR = true, tc 0 = false, bc 0 = false, score = 5 → kA = 2, kC = 2 → tc 1 = bc 1 = true!
                have hA2 : 2 ≤ p.kA := by
                  unfold SlantedParams.kA; have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, htc0]
                  have := rowIdx_mono p.tc (show 1 ≤ p.kB - 1 by omega); omega
                have hC2 : 2 ≤ p.kC := by
                  unfold SlantedParams.kC; have h01 : rowIdx p.bc 1 = 1 := by simp [rowIdx, hbc0]
                  have := rowIdx_mono p.bc (show 1 ≤ p.kB - 1 by omega); omega
                unfold SlantedParams.score at hs5; simp [hcL, hcR] at hs5
                have hA_eq2 : rowIdx p.tc (p.kB - 1) = 1 := by unfold SlantedParams.kA at hA2 hs5; omega
                have hC_eq2 : rowIdx p.bc (p.kB - 1) = 1 := by unfold SlantedParams.kC at hC2 hs5; omega
                have ht1 := all_true_from_one_of_rowIdx_eq_one p.tc htc0 (p.kB - 1) (by omega) hA_eq2 1 (by omega) (by omega)
                have hb1 := all_true_from_one_of_rowIdx_eq_one p.bc hbc0 (p.kB - 1) (by omega) hC_eq2 1 (by omega) (by omega)
                exact hex ⟨1, by omega, ht1, hb1⟩
          · -- cL = true!
            cases hcR : p.cR
            · -- cL = true, cR = false: symmetric to cL = false via flipLR!
              by_cases hgood : p.tc (p.kB - 2) = true ∨ p.bc (p.kB - 2) = true ∨ 6 ≤ p.score
              · apply hdropR
                rw [hR_sc]; unfold SlantedParams.score at hs; simp [hcL, hcR] at hs ⊢
                rcases hgood with h | h | h
                · rw [h] at hdR_kA; simp at hdR_kA; cases h' : p.bc (p.kB - 2) <;> simp [h'] at hdR_kC <;> omega
                · rw [h] at hdR_kC; simp at hdR_kC; cases h' : p.tc (p.kB - 2) <;> simp [h'] at hdR_kA <;> omega
                · unfold SlantedParams.score at h; simp [hcL, hcR] at h
                  cases h1 : p.tc (p.kB - 2) <;> cases h2 : p.bc (p.kB - 2) <;> simp [h1, h2] at hdR_kA hdR_kC <;> omega
              · -- tc (kB-2) = false, bc (kB-2) = false, score = 5 → kA = 2, kC = 2 → tc 0 = bc 0 = true!
                have htc_l : p.tc (p.kB - 2) = false := by cases h : p.tc (p.kB - 2); rfl; exact absurd (Or.inl h) hgood
                have hbc_l : p.bc (p.kB - 2) = false := by cases h : p.bc (p.kB - 2); rfl; exact absurd (Or.inr (Or.inl h)) hgood
                have hs5 : p.score = 5 := by omega
                have hstep : p.kB - 1 = (p.kB - 2) + 1 := by omega
                have hA2 : 2 ≤ p.kA := by unfold SlantedParams.kA; rw [hstep, rowIdx, htc_l]; simp
                have hC2 : 2 ≤ p.kC := by unfold SlantedParams.kC; rw [hstep, rowIdx, hbc_l]; simp
                unfold SlantedParams.score at hs5; simp [hcL, hcR] at hs5
                have hrA : rowIdx p.tc (p.kB - 2) = 0 := by unfold SlantedParams.kA at hs5; rw [hstep, rowIdx, htc_l] at hs5; simp at hs5; omega
                have hrC : rowIdx p.bc (p.kB - 2) = 0 := by unfold SlantedParams.kC at hs5; rw [hstep, rowIdx, hbc_l] at hs5; simp at hs5; omega
                have ht0 : p.tc 0 = true := by
                  cases h : p.tc 0
                  · have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, h]
                    have := rowIdx_mono p.tc (show 1 ≤ p.kB - 2 by omega); omega
                  · rfl
                have hb0 : p.bc 0 = true := by
                  cases h : p.bc 0
                  · have h01 : rowIdx p.bc 1 = 1 := by simp [rowIdx, h]
                    have := rowIdx_mono p.bc (show 1 ≤ p.kB - 2 by omega); omega
                  · rfl
                exact hex ⟨0, by omega, ht0, hb0⟩
            · -- cL = true, cR = true!
              by_cases hok : 5 ≤ (p.dropLeft hkB3 true).score
              · exact hdropL hok
              · rw [hL_sc] at hok; unfold SlantedParams.score at hs
                simp [hcL, hcR] at hs hok
                cases ht0 : p.tc 0 <;> cases hb0 : p.bc 0 <;> simp [ht0, hb0] at hdL_kA hdL_kC
                · have hA2 : 2 ≤ p.kA := by
                    unfold SlantedParams.kA; have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, ht0]
                    have := rowIdx_mono p.tc (show 1 ≤ p.kB - 1 by omega); omega
                  have hC2 : 2 ≤ p.kC := by
                    unfold SlantedParams.kC; have h01 : rowIdx p.bc 1 = 1 := by simp [rowIdx, hb0]
                    have := rowIdx_mono p.bc (show 1 ≤ p.kB - 1 by omega); omega
                  have hA_eq2 : rowIdx p.tc (p.kB - 1) = 1 := by unfold SlantedParams.kA at *; omega
                  have hC_eq2 : rowIdx p.bc (p.kB - 1) = 1 := by unfold SlantedParams.kC at *; omega
                  have ht1 := all_true_from_one_of_rowIdx_eq_one p.tc ht0 (p.kB - 1) (by omega) hA_eq2 1 (by omega) (by omega)
                  have hb1 := all_true_from_one_of_rowIdx_eq_one p.bc hb0 (p.kB - 1) (by omega) hC_eq2 1 (by omega) (by omega)
                  exact hex ⟨1, by omega, ht1, hb1⟩
                · have hA2 : 2 ≤ p.kA := by
                    unfold SlantedParams.kA; have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, ht0]
                    have := rowIdx_mono p.tc (show 1 ≤ p.kB - 1 by omega); omega
                  have hC1 : p.kC = 1 := by have := p.kC_pos; omega
                  have hA_eq2 : rowIdx p.tc (p.kB - 1) = 1 := by unfold SlantedParams.kA at *; omega
                  have ht1 := all_true_from_one_of_rowIdx_eq_one p.tc ht0 (p.kB - 1) (by omega) hA_eq2 1 (by omega) (by omega)
                  have hb1 : p.bc 1 = true := by
                    cases hb1' : p.bc 1
                    · have h12 : 1 ≤ rowIdx p.bc 2 := by simp [rowIdx, hb1']
                      have hm := rowIdx_mono p.bc (show 2 ≤ p.kB - 1 by omega)
                      unfold SlantedParams.kC at hC1; omega
                    · rfl
                  exact hex ⟨1, by omega, ht1, hb1⟩
                · have hC2 : 2 ≤ p.kC := by
                    unfold SlantedParams.kC; have h01 : rowIdx p.bc 1 = 1 := by simp [rowIdx, hb0]
                    have := rowIdx_mono p.bc (show 1 ≤ p.kB - 1 by omega); omega
                  have hA1 : p.kA = 1 := by have := p.kA_pos; omega
                  have hC_eq2 : rowIdx p.bc (p.kB - 1) = 1 := by unfold SlantedParams.kC at *; omega
                  have hb1 := all_true_from_one_of_rowIdx_eq_one p.bc hb0 (p.kB - 1) (by omega) hC_eq2 1 (by omega) (by omega)
                  have ht1 : p.tc 1 = true := by
                    cases ht1' : p.tc 1
                    · have h12 : 1 ≤ rowIdx p.tc 2 := by simp [rowIdx, ht1']
                      have hm := rowIdx_mono p.tc (show 2 ≤ p.kB - 1 by omega)
                      unfold SlantedParams.kA at hA1; omega
                    · rfl
                  exact hex ⟨1, by omega, ht1, hb1⟩
                · omega

end LemmaB1

/-! ## Section 4: Lemma B2 (1-Step Minor Closure) & Main Landmark Theorem (`grid3k_L_eq`) -/

section LemmaB2

open ReduceIt.OptimalYDelta

/-! ### Generic `applyYDelta` / `applyDeltaY` Monotonicity & New-Edge Helpers -/

theorem mem_spSlantedGrid_verts (p : SlantedParams) (v : Nat) :
    v ∈ (spSlantedGrid p).verts ↔ spSlantedVert p v = true := by
  simp only [spSlantedGrid, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
  intro hv
  have hsv := spSlantedVert_imp_slantedVert p v hv
  unfold slantedVert at hsv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsv
  have hA := p.kA_le_kB; have hC := p.kC_le_kB
  omega

theorem mem_cornerGrid_verts (p : SlantedParams) (dLT dLB dRT dRB : Bool) (v : Nat) :
    v ∈ (cornerGrid p dLT dLB dRT dRB).verts ↔ cornerVert p dLT dLB dRT dRB v = true := by
  simp only [cornerGrid, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
  intro hv
  unfold cornerVert at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have hA := p.kA_le_kB; have hC := p.kC_le_kB; have hAp := p.kA_pos; have hCp := p.kC_pos
  cases dRT <;> cases dRB <;> simp at hv <;> omega

theorem mem_applyYDelta_verts {G : Multigraph} {v a b c x : Nat} (hw : G.IsWye v a b c) :
    x ∈ (G.applyYDelta v a b c hw).verts ↔ x ∈ G.verts ∧ x ≠ v := by
  simp only [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
    Multigraph.deleteEdge, mem_eraseSorted]

theorem mult_applyYDelta_ge {G : Multigraph} {v a b c x y : Nat} (hw : G.IsWye v a b c)
    (hx : x ≠ v) (hy : y ≠ v) :
    G.mult x y ≤ (G.applyYDelta v a b c hw).mult x y := by
  simp only [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
    Multigraph.deleteEdge, hx, hy, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
  omega

/-- Any two distinct neighbors `x, y` of a degree-3 vertex `v` become adjacent in `applyYDelta`! -/
theorem mult_applyYDelta_tri {G : Multigraph} {v a b c x y : Nat} (hw : G.IsWye v a b c)
    (hxy : x ≠ y) (hvx : 0 < G.mult v x) (hvy : 0 < G.mult v y) :
    1 ≤ (G.applyYDelta v a b c hw).mult x y := by
  have hx_in : x = a ∨ x = b ∨ x = c := by
    by_cases h1 : x = a; · exact Or.inl h1
    by_cases h2 : x = b; · exact Or.inr (Or.inl h2)
    by_cases h3 : x = c; · exact Or.inr (Or.inr h3)
    have := hw.2.2.2.2.2.2.2.2.2.2 x h1 h2 h3; omega
  have hy_in : y = a ∨ y = b ∨ y = c := by
    by_cases h1 : y = a; · exact Or.inl h1
    by_cases h2 : y = b; · exact Or.inr (Or.inl h2)
    by_cases h3 : y = c; · exact Or.inr (Or.inr h3)
    have := hw.2.2.2.2.2.2.2.2.2.2 y h1 h2 h3; omega
  have hxv : x ≠ v := by rcases hx_in with rfl | rfl | rfl; exact hw.2.1; exact hw.2.2.1; exact hw.2.2.2.1
  have hyv : y ≠ v := by rcases hy_in with rfl | rfl | rfl; exact hw.2.1; exact hw.2.2.1; exact hw.2.2.2.1
  simp only [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
    Multigraph.deleteEdge, hxv, hyv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
  rcases hx_in with rfl | rfl | rfl <;> rcases hy_in with rfl | rfl | rfl
  · exact absurd rfl hxy
  · simp; omega
  · simp
  · simp; omega
  · exact absurd rfl hxy
  · simp; omega
  · simp
  · simp; omega
  · exact absurd rfl hxy

theorem mem_applyDeltaY_verts {G : Multigraph} {a b c w x : Nat} (ht : G.IsTriangle a b c) :
    x ∈ (G.applyDeltaY a b c w ht).verts ↔ x = w ∨ x ∈ G.verts := by
  simp only [Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
    Multigraph.deleteEdge, mem_insertSorted]

theorem mult_applyDeltaY_star {G : Multigraph} {a b c w x : Nat} (ht : G.IsTriangle a b c)
    (hx : x = a ∨ x = b ∨ x = c) :
    1 ≤ (G.applyDeltaY a b c w ht).mult w x := by
  simp only [Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteEdge]
  rcases hx with rfl | rfl | rfl <;> (simp; try omega)

theorem mult_applyDeltaY_ge {G : Multigraph} {a b c w x y : Nat} (ht : G.IsTriangle a b c)
    (hnot : ¬((x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c))) :
    G.mult x y ≤ (G.applyDeltaY a b c w ht).mult x y := by
  simp only [Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteEdge]
  have h1 : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hnot ⟨by simp, by simp⟩
  have h2 : ¬((x = b ∧ y = c) ∨ (x = c ∧ y = b)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hnot ⟨by simp, by simp⟩
  have h3 : ¬((x = c ∧ y = a) ∨ (x = a ∧ y = c)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hnot ⟨by simp, by simp⟩
  simp only [h1, h2, h3, ↓reduceIte, Nat.sub_zero]
  omega

/-- Transport `YDeltaStep` across a `GraphIso`. -/
private theorem canReduceIn_yDelta_of_iso {G₁ G₂ : Multigraph} (e : GraphIso G₁ G₂)
    {v a b c m : Nat} (hw : G₁.IsWye v a b c) (hred : CanReduceIn (G₁.applyYDelta v a b c hw) m) :
    ∃ hw2 : G₂.IsWye (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c),
      CanReduceIn (G₂.applyYDelta (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c) hw2) m := by
  have hv1 : v ∈ G₁.verts := hw.1
  have hva1 : G₁.mult v a = 1 := hw.2.2.2.2.2.2.2.1
  have hvb1 : G₁.mult v b = 1 := hw.2.2.2.2.2.2.2.2.1
  have hvc1 : G₁.mult v c = 1 := hw.2.2.2.2.2.2.2.2.2.1
  have ha1 : a ∈ G₁.verts := (G₁.supported v a (by omega)).2
  have hb1 : b ∈ G₁.verts := (G₁.supported v b (by omega)).2
  have hc1 : c ∈ G₁.verts := (G₁.supported v c (by omega)).2
  have hw2 : G₂.IsWye (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c) := by
    refine ⟨e.map_mem v hv1, e.ne_of_ne ha1 hv1 hw.2.1, e.ne_of_ne hb1 hv1 hw.2.2.1,
      e.ne_of_ne hc1 hv1 hw.2.2.2.1, e.ne_of_ne ha1 hb1 hw.2.2.2.2.1,
      e.ne_of_ne hb1 hc1 hw.2.2.2.2.2.1, e.ne_of_ne hc1 ha1 hw.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · rw [e.map_mult v hv1 a ha1]; exact hva1
    · rw [e.map_mult v hv1 b hb1]; exact hvb1
    · rw [e.map_mult v hv1 c hc1]; exact hvc1
    · intro z hza hzb hzc
      by_cases hz : z ∈ G₂.verts
      · have h1 := e.map_mult v hv1 (e.invFun z) (e.inv_mem z hz)
        rw [e.right_inv z hz] at h1; rw [h1]
        apply hw.2.2.2.2.2.2.2.2.2.2
        · intro heq; apply hza; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
        · intro heq; apply hzb; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
        · intro heq; apply hzc; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
      · exact G₂.mult_eq_zero_of_not_mem_right hz
  refine ⟨hw2, canReduceIn_of_iso ⟨?_⟩ hred⟩
  apply e.restrictErase hv1 rfl rfl
  intro x hx y hy
  have ⟨hx1, hxv⟩ := mem_eraseSorted.mp hx
  have ⟨hy1, hyv⟩ := mem_eraseSorted.mp hy
  simp only [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
  rw [e.map_mult x hx1 y hy1]
  have hxv2 : e.toFun x ≠ e.toFun v := e.ne_of_ne hx1 hv1 hxv
  have hyv2 : e.toFun y ≠ e.toFun v := e.ne_of_ne hy1 hv1 hyv
  have hxa : e.toFun x = e.toFun a ↔ x = a := ⟨e.inj hx1 ha1, fun h => h ▸ rfl⟩
  have hxb : e.toFun x = e.toFun b ↔ x = b := ⟨e.inj hx1 hb1, fun h => h ▸ rfl⟩
  have hxc : e.toFun x = e.toFun c ↔ x = c := ⟨e.inj hx1 hc1, fun h => h ▸ rfl⟩
  have hya : e.toFun y = e.toFun a ↔ y = a := ⟨e.inj hy1 ha1, fun h => h ▸ rfl⟩
  have hyb : e.toFun y = e.toFun b ↔ y = b := ⟨e.inj hy1 hb1, fun h => h ▸ rfl⟩
  have hyc : e.toFun y = e.toFun c ↔ y = c := ⟨e.inj hy1 hc1, fun h => h ▸ rfl⟩
  simp [hxv, hyv, hxv2, hyv2, hxa, hxb, hxc, hya, hyb, hyc]

/-- Transport `DeltaYStep` across a `GraphIso`. -/
private theorem canReduceIn_deltaY_of_iso {G₁ G₂ : Multigraph} (e : GraphIso G₁ G₂)
    {a b c w m : Nat} (ht : G₁.IsTriangle a b c) (hw : w ∉ G₁.verts)
    (hred : CanReduceIn (G₁.applyDeltaY a b c w ht) m) :
    ∃ (w' : Nat) (_hw' : w' ∉ G₂.verts) (ht2 : G₂.IsTriangle (e.toFun a) (e.toFun b) (e.toFun c)),
      CanReduceIn (G₂.applyDeltaY (e.toFun a) (e.toFun b) (e.toFun c) w' ht2) m := by
  have ha1 : a ∈ G₁.verts := (G₁.supported a b ht.2.2.2.1).1
  have hb1 : b ∈ G₁.verts := (G₁.supported a b ht.2.2.2.1).2
  have hc1 : c ∈ G₁.verts := (G₁.supported b c ht.2.2.2.2.1).2
  have ht2 : G₂.IsTriangle (e.toFun a) (e.toFun b) (e.toFun c) := by
    refine ⟨e.ne_of_ne ha1 hb1 ht.1, e.ne_of_ne hb1 hc1 ht.2.1, e.ne_of_ne hc1 ha1 ht.2.2.1, ?_, ?_, ?_⟩
    · rw [e.map_mult a ha1 b hb1]; exact ht.2.2.2.1
    · rw [e.map_mult b hb1 c hc1]; exact ht.2.2.2.2.1
    · rw [e.map_mult c hc1 a ha1]; exact ht.2.2.2.2.2
  let w' := freshVert G₂.verts
  have hw' : w' ∉ G₂.verts := not_mem_freshVert G₂.verts
  refine ⟨w', hw', ht2, canReduceIn_of_iso ⟨?_⟩ hred⟩
  apply e.extendInsert hw hw' rfl rfl
  intro x hx y hy
  simp only [Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteEdge] at hx hy ⊢
  rw [mem_insertSorted] at hx hy
  have hwa : w ≠ a := fun h => hw (h ▸ ha1)
  have hwb : w ≠ b := fun h => hw (h ▸ hb1)
  have hwc : w ≠ c := fun h => hw (h ▸ hc1)
  have hw'a : w' ≠ e.toFun a := fun h => hw' (h ▸ e.map_mem a ha1)
  have hw'b : w' ≠ e.toFun b := fun h => hw' (h ▸ e.map_mem b hb1)
  have hw'c : w' ≠ e.toFun c := fun h => hw' (h ▸ e.map_mem c hc1)
  rcases hx with rfl | hx1 <;> rcases hy with rfl | hy1
  · simp [G₁.mult_eq_zero_of_not_mem_left hw, G₂.mult_eq_zero_of_not_mem_left hw',
      hwa, hwb, hwc, hw'a, hw'b, hw'c]
  · have hyx : y ≠ x := fun h => hw (h ▸ hy1)
    have hfw' : e.toFun y ≠ w' := fun h => hw' (h ▸ e.map_mem y hy1)
    have hya : e.toFun y = e.toFun a ↔ y = a := ⟨e.inj hy1 ha1, fun h => h ▸ rfl⟩
    have hyb : e.toFun y = e.toFun b ↔ y = b := ⟨e.inj hy1 hb1, fun h => h ▸ rfl⟩
    have hyc : e.toFun y = e.toFun c ↔ y = c := ⟨e.inj hy1 hc1, fun h => h ▸ rfl⟩
    simp [hyx, hfw', G₁.mult_eq_zero_of_not_mem_left hw, G₂.mult_eq_zero_of_not_mem_left hw',
      hwa, hwb, hwc, hw'a, hw'b, hw'c, hya, hyb, hyc]
  · have hxy : x ≠ y := fun h => hw (h ▸ hx1)
    have hfw' : e.toFun x ≠ w' := fun h => hw' (h ▸ e.map_mem x hx1)
    have hxa : e.toFun x = e.toFun a ↔ x = a := ⟨e.inj hx1 ha1, fun h => h ▸ rfl⟩
    have hxb : e.toFun x = e.toFun b ↔ x = b := ⟨e.inj hx1 hb1, fun h => h ▸ rfl⟩
    have hxc : e.toFun x = e.toFun c ↔ x = c := ⟨e.inj hx1 hc1, fun h => h ▸ rfl⟩
    simp [hxy, hfw', G₁.mult_eq_zero_of_not_mem_right hw, G₂.mult_eq_zero_of_not_mem_right hw',
      hwa, hwb, hwc, hw'a, hw'b, hw'c, hxa, hxb, hxc]
  · have hxw : x ≠ w := fun h => hw (h ▸ hx1)
    have hyw : y ≠ w := fun h => hw (h ▸ hy1)
    have hfxw' : e.toFun x ≠ w' := fun h => hw' (h ▸ e.map_mem x hx1)
    have hfyw' : e.toFun y ≠ w' := fun h => hw' (h ▸ e.map_mem y hy1)
    have hxa : e.toFun x = e.toFun a ↔ x = a := ⟨e.inj hx1 ha1, fun h => h ▸ rfl⟩
    have hxb : e.toFun x = e.toFun b ↔ x = b := ⟨e.inj hx1 hb1, fun h => h ▸ rfl⟩
    have hxc : e.toFun x = e.toFun c ↔ x = c := ⟨e.inj hx1 hc1, fun h => h ▸ rfl⟩
    have hya : e.toFun y = e.toFun a ↔ y = a := ⟨e.inj hy1 ha1, fun h => h ▸ rfl⟩
    have hyb : e.toFun y = e.toFun b ↔ y = b := ⟨e.inj hy1 hb1, fun h => h ▸ rfl⟩
    have hyc : e.toFun y = e.toFun c ↔ y = c := ⟨e.inj hy1 hc1, fun h => h ▸ rfl⟩
    simp [hxw, hyw, hfxw', hfyw', e.map_mult x hx1 y hy1,
      hxa, hxb, hxc, hya, hyb, hyc]

/-- Helper: in any `Multigraph`, if `v` has 4 distinct neighbors `x₁, x₂, x₃, x₄`, then `¬ G.IsWye v a b c`. -/
private theorem not_isWye_of_four_nbrs {G : Multigraph} {v a b c x₁ x₂ x₃ x₄ : Nat}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (e1 : 0 < G.mult v x₁) (e2 : 0 < G.mult v x₂) (e3 : 0 < G.mult v x₃) (e4 : 0 < G.mult v x₄)
    (hw : G.IsWye v a b c) : False := by
  have hmem : ∀ x, 0 < G.mult v x → x = a ∨ x = b ∨ x = c := fun x hx => by
    by_cases ha : x = a; · exact Or.inl ha
    by_cases hb : x = b; · exact Or.inr (Or.inl hb)
    by_cases hc : x = c; · exact Or.inr (Or.inr hc)
    have := hw.2.2.2.2.2.2.2.2.2.2 x ha hb hc; omega
  have m1 := hmem x₁ e1; have m2 := hmem x₂ e2; have m3 := hmem x₃ e3; have m4 := hmem x₄ e4
  rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;>
  rcases m3 with rfl | rfl | rfl <;> rcases m4 with rfl | rfl | rfl <;>
  first | exact h12 rfl | exact h13 rfl | exact h14 rfl | exact h23 rfl | exact h24 rfl | exact h34 rfl

/-- Helper: `p.effTop j` always lies in `[p.rL, p.rR]` when `5 ≤ p.score` and `j < p.kB`. -/
theorem SlantedParams.effTop_bounds {p : SlantedParams} (hs : 5 ≤ p.score) {j : Nat} (hj : j < p.kB) :
    p.rL ≤ p.effTop j ∧ p.effTop j ≤ p.rR := by
  have hkB := p.hkB
  have hlo : p.rL ≤ p.effTop j := by
    unfold SlantedParams.effTop SlantedParams.rL
    by_cases hj0 : j = 0
    · subst hj0
      have hne : (0 == p.kB - 1) = false := by simp [show (0 : Nat) ≠ p.kB - 1 by omega]
      cases p.redLT <;> simp [hne, rowIdx]
    · by_cases hjk : j = p.kB - 1
      · subst hjk
        have hne : (p.kB - 1 == 0) = false := by simp [show p.kB - 1 ≠ 0 by omega]
        cases hRT : p.redRT
        · simp [hne]
          cases hLT : p.redLT
          · simp
          · simp; have := p.rL_le_rR hs; unfold SlantedParams.rL SlantedParams.rR at this
            rw [hLT, hRT] at this; simp at this; unfold SlantedParams.kA at this; omega
        · simp [hne]
          have := p.rL_le_rR hs; unfold SlantedParams.rL SlantedParams.rR at this
          rw [hRT] at this; simp at this; omega
      · have h1 : (j == 0) = false := by simp [hj0]
        have h2 : (j == p.kB - 1) = false := by simp [hjk]
        simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hLT : p.redLT
        · simp
        · simp; unfold SlantedParams.redLT at hLT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLT
          have h01 : rowIdx p.tc 1 = 1 := by simp [rowIdx, hLT.2]
          have hm := rowIdx_mono p.tc (show 1 ≤ j by omega); omega
  have hhi : p.effTop j ≤ p.rR := by
    unfold SlantedParams.effTop SlantedParams.rR
    by_cases hj0 : j = 0
    · subst hj0
      have hne : (0 == p.kB - 1) = false := by simp [show (0 : Nat) ≠ p.kB - 1 by omega]
      cases hLT : p.redLT
      · simp [hne, rowIdx]
      · simp; have := p.rL_le_rR hs; unfold SlantedParams.rL SlantedParams.rR at this
        rw [hLT] at this; simp at this; omega
    · by_cases hjk : j = p.kB - 1
      · subst hjk
        have hne : (p.kB - 1 == 0) = false := by simp [show p.kB - 1 ≠ 0 by omega]
        cases hRT : p.redRT <;> simp [hne]
        unfold SlantedParams.kA; omega
      · have h1 : (j == 0) = false := by simp [hj0]
        have h2 : (j == p.kB - 1) = false := by simp [hjk]
        simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hRT : p.redRT
        · simp; unfold SlantedParams.kA; have := rowIdx_mono p.tc (show j ≤ p.kB - 1 by omega); omega
        · simp; unfold SlantedParams.redRT at hRT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRT
          have hstep : p.kB - 1 = (p.kB - 2) + 1 := by omega
          have hm := rowIdx_mono p.tc (show j ≤ p.kB - 2 by omega)
          unfold SlantedParams.kA; rw [hstep, rowIdx, hRT.2]; simp; omega
  exact ⟨hlo, hhi⟩

theorem SlantedParams.effBot_bounds {p : SlantedParams} (hs : 5 ≤ p.score) {j : Nat} (hj : j < p.kB) :
    p.sL ≤ p.effBot j ∧ p.effBot j ≤ p.sR :=
  p.flipTB.effTop_bounds (by rw [p.flipTB_score]; exact hs) hj

theorem SlantedParams.effTop_zero (p : SlantedParams) : p.effTop 0 = p.rL := by
  unfold SlantedParams.effTop SlantedParams.rL
  have hne : (0 == p.kB - 1) = false := by have := p.hkB; simp; omega
  cases p.redLT <;> simp [hne, rowIdx]

theorem SlantedParams.effBot_zero (p : SlantedParams) : p.effBot 0 = p.sL :=
  p.flipTB.effTop_zero

/-- Helper: setting `tc j₀ := true` (when `tc j₀ = false`, `j₀ < kB - 1`) lowers `kA` by 1. -/
def setTrue (f : Nat → Bool) (j₀ : Nat) (i : Nat) : Bool :=
  if i == j₀ then true else f i

theorem rowIdx_setTrue_le (f : Nat → Bool) (j₀ : Nat) :
    ∀ i ≤ j₀, rowIdx (setTrue f j₀) i = rowIdx f i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
      intro hi
      have hne : (i == j₀) = false := by simp [show i ≠ j₀ by omega]
      simp only [rowIdx, setTrue, hne, Bool.false_eq_true, ↓reduceIte, ih (by omega)]

theorem rowIdx_setTrue_gt (f : Nat → Bool) (j₀ : Nat) (hf : f j₀ = false) :
    ∀ i, j₀ < i → rowIdx (setTrue f j₀) i + 1 = rowIdx f i := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
      intro hi
      by_cases heq : i = j₀
      · subst heq
        rw [rowIdx, rowIdx, rowIdx_setTrue_le f i i (Nat.le_refl _)]
        simp [setTrue, hf]
      · have ih' := ih (by omega)
        have hne : (i == j₀) = false := by simp [heq]
        simp only [rowIdx, setTrue, hne, Bool.false_eq_true, ↓reduceIte]
        omega

/-- Helper: `SlantedParams` with `tc j₀` set to `true`. -/
def SlantedParams.mergeTop (p : SlantedParams) (j₀ : Nat) : SlantedParams :=
  ⟨p.kB, p.hkB, setTrue p.tc j₀, p.bc, p.cL, p.cR⟩

theorem SlantedParams.mergeTop_kA (p : SlantedParams) {j₀ : Nat} (hj : j₀ < p.kB - 1)
    (hf : p.tc j₀ = false) : (p.mergeTop j₀).kA + 1 = p.kA := by
  unfold SlantedParams.kA SlantedParams.mergeTop
  dsimp only
  have h := rowIdx_setTrue_gt p.tc j₀ hf (p.kB - 1) (by omega)
  omega

/-- **Case Y3ab**: `YDelta(B 0)` when `p.cL = false ∨ (p.tc 0 = true ∧ p.bc 0 = true)`!
    Direct subgraph embedding of `spSlantedGrid (p.dropLeft hkB3 true)` (score ≥ score - 1). -/
private theorem yDelta_B0_drop {p : SlantedParams} (hs : 6 ≤ p.score)
    (hcond : p.cL = false ∨ (p.tc 0 = true ∧ p.bc 0 = true))
    {a b c m : Nat} (hw : (spSlantedGrid p).IsWye (vertB 0) a b c)
    (hred : CanReduceIn ((spSlantedGrid p).applyYDelta (vertB 0) a b c hw) m) :
    ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have hs5 : 5 ≤ p.score := by omega
  have hkB3 : 3 ≤ p.kB := by
    rcases hcond with hcL | ⟨htc, hbc⟩
    · unfold SlantedParams.score at hs; have := p.kA_le_kB; have := p.kC_le_kB
      cases hcR : p.cR <;> simp [hcL, hcR] at hs <;> omega
    · cases hk : p.kB - 2 with
      | succ _ => omega
      | zero =>
          have hk2 : p.kB = 2 := by have := p.hkB; omega
          have hA1 : p.kA = 1 := by unfold SlantedParams.kA; rw [hk2]; simp [rowIdx, htc]
          have hC1 : p.kC = 1 := by unfold SlantedParams.kC; rw [hk2]; simp [rowIdx, hbc]
          unfold SlantedParams.score at hs
          cases hcL : p.cL <;> cases hcR : p.cR <;> simp [hA1, hC1, hcL, hcR] at hs
  let p' := p.dropLeft hkB3 true
  have hkA' : p'.kA + (if p.tc 0 then 0 else 1) = p.kA := p.dropLeft_kA hkB3 true
  have hkC' : p'.kC + (if p.bc 0 then 0 else 1) = p.kC := p.dropLeft_kC hkB3 true
  have haOff : p.rL = if p.tc 0 then 0 else 1 := by
    unfold SlantedParams.rL SlantedParams.redLT
    rcases hcond with hcL | ⟨htc, _⟩
    · cases p.tc 0 <;> simp [hcL]
    · simp [htc]
  have hcOff : p.sL = if p.bc 0 then 0 else 1 := by
    unfold SlantedParams.sL SlantedParams.redLB
    rcases hcond with hcL | ⟨_, hbc⟩
    · cases p.bc 0 <;> simp [hcL]
    · simp [hbc]
  have hscore' : p.score ≤ p'.score + 1 := by
    unfold SlantedParams.score at hs ⊢
    change p.kA + p.kC + (if p.cL then 1 else 0) + (if p.cR then 1 else 0) ≤
      p'.kA + p'.kC + 1 + (if p.cR then 1 else 0) + 1
    rcases hcond with hcL | ⟨htc, hbc⟩
    · rw [hcL]; cases h1 : p.tc 0 <;> cases h2 : p.bc 0 <;> simp [h1, h2] at hkA' hkC' ⊢ <;> omega
    · simp [htc, hbc] at hkA' hkC'; cases p.cL <;> simp <;> omega
  refine ⟨p', hscore', ?_⟩
  have hG' := hred
  let G' := (spSlantedGrid p).applyYDelta (vertB 0) a b c hw
  -- B 0 is adjacent to A rL, B 1, C sL in spSlantedGrid p
  have heB0_A : 0 < (spSlantedGrid p).mult (vertB 0) (vertA p.rL) := by
    simp only [spSlantedGrid]
    rw [spSlantedEdge_symm, if_pos ((spSlantedEdge_AB p p.rL 0).mpr ⟨⟨Nat.le_refl _, p.rL_le_rR hs5⟩, by omega, p.effTop_zero.symm⟩)]; omega
  have heB0_B1 : 0 < (spSlantedGrid p).mult (vertB 0) (vertB 1) := by
    simp only [spSlantedGrid]
    rw [if_pos ((spSlantedEdge_BB p 0 1).mpr ⟨by omega, by omega, Or.inl rfl⟩)]; omega
  have heB0_C : 0 < (spSlantedGrid p).mult (vertB 0) (vertC p.sL) := by
    simp only [spSlantedGrid]
    rw [if_pos ((spSlantedEdge_BC p 0 p.sL).mpr ⟨by omega, ⟨Nat.le_refl _, p.sL_le_sR hs5⟩, p.effBot_zero.symm⟩)]; omega
  have htri_AB1 : 1 ≤ G'.mult (vertA p.rL) (vertB 1) :=
    mult_applyYDelta_tri hw (by unfold vertA vertB; omega) heB0_A heB0_B1
  have htri_B1C : 1 ≤ G'.mult (vertB 1) (vertC p.sL) :=
    mult_applyYDelta_tri hw (by unfold vertB vertC; omega) heB0_B1 heB0_C
  have htri_AC : 1 ≤ G'.mult (vertA p.rL) (vertC p.sL) :=
    mult_applyYDelta_tri hw (by unfold vertA vertC; omega) heB0_A heB0_C
  -- Note p'.redLT = false, p'.redLB = false, p'.redRT = p.redRT, p'.redRB = p.redRB!
  have hrLT' : p'.redLT = false := rfl
  have hrLB' : p'.redLB = false := rfl
  have hrRT' : p'.redRT = p.redRT := by
    unfold SlantedParams.redRT; dsimp only [p', SlantedParams.dropLeft]
    rw [show p.kB - 1 - 2 + 1 = p.kB - 2 by omega]
  have hrRB' : p'.redRB = p.redRB := by
    unfold SlantedParams.redRB; dsimp only [p', SlantedParams.dropLeft]
    rw [show p.kB - 1 - 2 + 1 = p.kB - 2 by omega]
  have hrL' : p'.rL = 0 := by unfold SlantedParams.rL; rw [hrLT']; rfl
  have hsL' : p'.sL = 0 := by unfold SlantedParams.sL; rw [hrLB']; rfl
  have hrR' : p'.rR + p.rL = p.rR := by
    have := p'.kA_pos
    unfold SlantedParams.rR; rw [hrRT']
    cases hRT : p.redRT <;> simp
    · omega
    · have hpA2 : 2 ≤ p'.kA := by
        have := hrRT' ▸ hRT; unfold SlantedParams.redRT at this
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        unfold SlantedParams.kA; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
        rw [hst, rowIdx, this.2]; simp
      omega
  have hsR' : p'.sR + p.sL = p.sR := by
    have := p'.kC_pos
    unfold SlantedParams.sR; rw [hrRB']
    cases hRB : p.redRB <;> simp
    · omega
    · have hpC2 : 2 ≤ p'.kC := by
        have := hrRB' ▸ hRB; unfold SlantedParams.redRB at this
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        unfold SlantedParams.kC; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
        rw [hst, rowIdx, this.2]; simp
      omega
  have heffT' : ∀ j < p'.kB, p'.effTop j + p.rL = p.effTop (j + 1) := by
    intro j hj
    unfold SlantedParams.effTop
    rw [hrLT', hrRT']
    have hne0 : (j + 1 == 0) = false := by simp
    have hkeq : p'.kB - 1 = p.kB - 2 := by dsimp [p', SlantedParams.dropLeft]; omega
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hne0, Bool.false_and]
    by_cases hjl : j = p'.kB - 1
    · have hj1 : j + 1 = p.kB - 1 := by omega
      rw [hj1]; simp only [hjl, beq_self_eq_true, Bool.true_and]
      cases hRT : p.redRT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsh := rowIdx_shift1 p.tc j
        change rowIdx p'.tc j + (if p.tc 0 then 0 else 1) = rowIdx p.tc (j + 1) at hsh
        rw [← hjl, ← hj1]; omega
      · simp only [↓reduceIte]
        have hpA2 : 2 ≤ p'.kA := by
          have := hrRT' ▸ hRT; unfold SlantedParams.redRT at this
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          unfold SlantedParams.kA; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
          rw [hst, rowIdx, this.2]; simp
        omega
    · have hne1 : (j == p'.kB - 1) = false := by simp [hjl]
      have hne2 : (j + 1 == p.kB - 1) = false := by simp [show j + 1 ≠ p.kB - 1 by omega]
      simp only [hne1, hne2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hsh := rowIdx_shift1 p.tc j
      change rowIdx p'.tc j + (if p.tc 0 then 0 else 1) = rowIdx p.tc (j + 1) at hsh
      omega
  have heffB' : ∀ j < p'.kB, p'.effBot j + p.sL = p.effBot (j + 1) := by
    intro j hj
    unfold SlantedParams.effBot
    rw [hrLB', hrRB']
    have hne0 : (j + 1 == 0) = false := by simp
    have hkeq : p'.kB - 1 = p.kB - 2 := by dsimp [p', SlantedParams.dropLeft]; omega
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hne0, Bool.false_and]
    by_cases hjl : j = p'.kB - 1
    · have hj1 : j + 1 = p.kB - 1 := by omega
      rw [hj1]; simp only [hjl, beq_self_eq_true, Bool.true_and]
      cases hRB : p.redRB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsh := rowIdx_shift1 p.bc j
        change rowIdx p'.bc j + (if p.bc 0 then 0 else 1) = rowIdx p.bc (j + 1) at hsh
        rw [← hjl, ← hj1]; omega
      · simp only [↓reduceIte]
        have hpC2 : 2 ≤ p'.kC := by
          have := hrRB' ▸ hRB; unfold SlantedParams.redRB at this
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          unfold SlantedParams.kC; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
          rw [hst, rowIdx, this.2]; simp
        omega
    · have hne1 : (j == p'.kB - 1) = false := by simp [hjl]
      have hne2 : (j + 1 == p.kB - 1) = false := by simp [show j + 1 ≠ p.kB - 1 by omega]
      simp only [hne1, hne2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hsh := rowIdx_shift1 p.bc j
      change rowIdx p'.bc j + (if p.bc 0 then 0 else 1) = rowIdx p.bc (j + 1) at hsh
      omega
  let f : Nat → Nat := fun v =>
    if v % 3 == 0 then vertA (v / 3 + p.rL)
    else if v % 3 == 1 then vertB (v / 3 + 1)
    else vertC (v / 3 + p.sL)
  let g : Nat → Nat := fun v =>
    if v % 3 == 0 then vertA (v / 3 - p.rL)
    else if v % 3 == 1 then vertB (v / 3 - 1)
    else vertC (v / 3 - p.sL)
  have hfA : ∀ r, f (vertA r) = vertA (r + p.rL) := fun r => by
    dsimp only [f]; unfold vertA
    have hm : (3 * r) % 3 = 0 := by omega
    have hd : (3 * r) / 3 = r := by omega
    simp [hm, hd]
  have hfB : ∀ j, f (vertB j) = vertB (j + 1) := fun j => by
    dsimp only [f]; unfold vertB
    have hm : (3 * j + 1) % 3 = 1 := by omega
    have hd : (3 * j + 1) / 3 = j := by omega
    simp [hm, hd]
  have hfC : ∀ s, f (vertC s) = vertC (s + p.sL) := fun s => by
    dsimp only [f]; unfold vertC
    have hm : (3 * s + 2) % 3 = 2 := by omega
    have hd : (3 * s + 2) / 3 = s := by omega
    simp [hm, hd]
  have emb : SubgraphEmb (spSlantedGrid p') G' := {
    f := f
    g := g
    left_inv := fun x _ => by
      have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
      rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
      · rw [hfA]; dsimp only [g]; unfold vertA
        have hm : (3 * (x / 3 + p.rL)) % 3 = 0 := by omega
        have hd : (3 * (x / 3 + p.rL)) / 3 = x / 3 + p.rL := by omega
        simp [hm, hd]
      · rw [hfB]; dsimp only [g]; unfold vertB
        have hm : (3 * (x / 3 + 1) + 1) % 3 = 1 := by omega
        have hd : (3 * (x / 3 + 1) + 1) / 3 = x / 3 + 1 := by omega
        simp [hm, hd]
      · rw [hfC]; dsimp only [g]; unfold vertC
        have hm : (3 * (x / 3 + p.sL) + 2) % 3 = 2 := by omega
        have hd : (3 * (x / 3 + p.sL) + 2) / 3 = x / 3 + p.sL := by omega
        simp [hm, hd]
    map_mem := fun x hx => by
      rw [mem_spSlantedGrid_verts] at hx
      rw [mem_applyYDelta_verts]
      refine ⟨(mem_spSlantedGrid_verts p _).mpr ?_, ?_⟩
      · have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] at hx ⊢
        · rw [spSlantedVert_A] at hx; rw [hfA, spSlantedVert_A]; omega
        · rw [spSlantedVert_B] at hx; rw [hfB, spSlantedVert_B]; dsimp only [p', SlantedParams.dropLeft] at hx; omega
        · rw [spSlantedVert_C] at hx; rw [hfC, spSlantedVert_C]; omega
      · have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
        · rw [hfA]; unfold vertA vertB; omega
        · rw [hfB]; unfold vertB; omega
        · rw [hfC]; unfold vertC vertB; omega
    map_le := fun x _ y _ => by
      simp only [spSlantedGrid]
      cases he : spSlantedEdge p' x y
      · simp
      · simp only [↓reduceIte]
        have hkeep : ∀ u v, u ≠ vertB 0 → v ≠ vertB 0 → spSlantedEdge p u v = true → 1 ≤ G'.mult u v :=
          fun u v hu hv huv => by
            have := mult_applyYDelta_ge hw hu hv
            change (spSlantedGrid p).mult u v ≤ G'.mult u v at this
            simp only [spSlantedGrid, huv, ↓reduceIte] at this; exact this
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rcases hy3 with hy3 | hy3 | hy3 <;> rw [hx3, hy3] at he ⊢
        · rw [hfA, hfA]; rw [spSlantedEdge_AA] at he
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
            ((spSlantedEdge_AA p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
        · rw [hfA, hfB]; rw [spSlantedEdge_AB] at he
          have heT := heffT' (y / 3) he.2.1
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertB; omega)
            ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, by dsimp [p', SlantedParams.dropLeft] at he; omega, by omega⟩)
        · rw [hfA, hfC]; rw [spSlantedEdge_AC] at he
          rcases he.2.2 with ⟨_, hr0, hs0⟩ | ⟨hcR, hrR, hsR⟩
          · rw [hr0, hs0]; simp only [Nat.zero_add]; exact htri_AC
          · exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertC vertB; omega)
              ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
                Or.inr ⟨hcR, by have := p'.kA_pos; omega, by have := p'.kC_pos; omega⟩⟩)
        · rw [hfB, hfA, G'.symm]; rw [spSlantedEdge_symm, spSlantedEdge_AB] at he
          have heT := heffT' (x / 3) he.2.1
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertB; omega)
            ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, by dsimp [p', SlantedParams.dropLeft] at he; omega, by omega⟩)
        · rw [hfB, hfB]; rw [spSlantedEdge_BB] at he
          exact hkeep _ _ (by unfold vertB; omega) (by unfold vertB; omega)
            ((spSlantedEdge_BB p _ _).mpr ⟨by dsimp [p', SlantedParams.dropLeft] at he; omega, by dsimp [p', SlantedParams.dropLeft] at he; omega, by omega⟩)
        · rw [hfB, hfC]; rw [spSlantedEdge_BC] at he
          have heB := heffB' (x / 3) he.1
          exact hkeep _ _ (by unfold vertB; omega) (by unfold vertC vertB; omega)
            ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.dropLeft] at he; omega, ⟨by omega, by omega⟩, by omega⟩)
        · rw [hfC, hfA, G'.symm]; rw [spSlantedEdge_symm, spSlantedEdge_AC] at he
          rcases he.2.2 with ⟨_, hr0, hs0⟩ | ⟨hcR, hrR, hsR⟩
          · rw [hr0, hs0]; simp only [Nat.zero_add]; exact htri_AC
          · exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertC vertB; omega)
              ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
                Or.inr ⟨hcR, by have := p'.kA_pos; omega, by have := p'.kC_pos; omega⟩⟩)
        · rw [hfC, hfB, G'.symm]; rw [spSlantedEdge_symm, spSlantedEdge_BC] at he
          have heB := heffB' (y / 3) he.1
          exact hkeep _ _ (by unfold vertB; omega) (by unfold vertC vertB; omega)
            ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.dropLeft] at he; omega, ⟨by omega, by omega⟩, by omega⟩)
        · rw [hfC, hfC]; rw [spSlantedEdge_CC] at he
          exact hkeep _ _ (by unfold vertC vertB; omega) (by unfold vertC vertB; omega)
            ((spSlantedEdge_CC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
  }
  exact canReduceIn_of_subgraphEmb emb hred

/-- **Case Y3c**: `YDelta(B 0)` when `p.cL = true`, `p.tc 0 = false`, `p.bc 0 = true`.
    Contract `(A 1, A 0)` into `A 1` to get `spSlantedGrid (p.dropLeft hkB3 true)` (`score' = score - 1`). -/
private theorem yDelta_B0_cap_mixed {p : SlantedParams} (hs : 6 ≤ p.score)
    (hcL : p.cL = true) (htc0 : p.tc 0 = false) (hbc0 : p.bc 0 = true)
    {a b c m : Nat} (hw : (spSlantedGrid p).IsWye (vertB 0) a b c)
    (hred : CanReduceIn ((spSlantedGrid p).applyYDelta (vertB 0) a b c hw) m) :
    ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have hs5 : 5 ≤ p.score := by omega
  have hkB3 : 3 ≤ p.kB := by
    cases hk : p.kB - 2 with
    | succ _ => omega
    | zero =>
        have hk2 : p.kB = 2 := by have := p.hkB; omega
        have hA2 : p.kA = 2 := by unfold SlantedParams.kA; rw [hk2]; simp [rowIdx, htc0]
        have hC1 : p.kC = 1 := by unfold SlantedParams.kC; rw [hk2]; simp [rowIdx, hbc0]
        unfold SlantedParams.score at hs; cases hcR : p.cR <;> simp [hcL, hcR, hA2, hC1] at hs
  let p' := p.dropLeft hkB3 true
  have hkA' : p'.kA + 1 = p.kA := by have := p.dropLeft_kA hkB3 true; rw [htc0] at this; simp at this; exact this
  have hkC' : p'.kC = p.kC := by have := p.dropLeft_kC hkB3 true; rw [hbc0] at this; simp at this; exact this
  have hscore' : p.score ≤ p'.score + 1 := by
    unfold SlantedParams.score at hs ⊢
    change p.kA + p.kC + (if p.cL then 1 else 0) + (if p.cR then 1 else 0) ≤
      p'.kA + p'.kC + 1 + (if p.cR then 1 else 0) + 1
    rw [hcL]; simp; omega
  refine ⟨p', hscore', ?_⟩
  let G' := (spSlantedGrid p).applyYDelta (vertB 0) a b c hw
  let Gc := contractIf G' (vertA 1) (vertA 0)
  have hGc : CanReduceIn Gc m := canReduceIn_of_contractIf hred
  have hrLT : p.redLT = false := by unfold SlantedParams.redLT; simp [hcL]
  have hrLB : p.redLB = false := by unfold SlantedParams.redLB; simp [hcL]
  have hrL0 : p.rL = 0 := by unfold SlantedParams.rL; rw [hrLT]; rfl
  have hsL0 : p.sL = 0 := by unfold SlantedParams.sL; rw [hrLB]; rfl
  have hrLT' : p'.redLT = false := rfl
  have hrLB' : p'.redLB = false := rfl
  have hrRT' : p'.redRT = p.redRT := by unfold SlantedParams.redRT; dsimp only [p', SlantedParams.dropLeft]; rw [show p.kB - 1 - 2 + 1 = p.kB - 2 by omega]
  have hrRB' : p'.redRB = p.redRB := by unfold SlantedParams.redRB; dsimp only [p', SlantedParams.dropLeft]; rw [show p.kB - 1 - 2 + 1 = p.kB - 2 by omega]
  have hrL' : p'.rL = 0 := by unfold SlantedParams.rL; rw [hrLT']; rfl
  have hsL' : p'.sL = 0 := by unfold SlantedParams.sL; rw [hrLB']; rfl
  have hrR' : p'.rR + 1 = p.rR := by
    have := p'.kA_pos
    unfold SlantedParams.rR; rw [hrRT']
    cases hRT : p.redRT <;> simp
    · omega
    · have hpA2 : 2 ≤ p'.kA := by
        have := hrRT' ▸ hRT; unfold SlantedParams.redRT at this
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        unfold SlantedParams.kA; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
        rw [hst, rowIdx, this.2]; simp
      omega
  have hsR' : p'.sR = p.sR := by unfold SlantedParams.sR; rw [hrRB', hkC']
  have hrR_ge1 : 1 ≤ p.rR := by
    have hs5' : 5 ≤ p'.score := by omega
    have := p'.rL_le_rR hs5'; omega
  have heA01_G' : 0 < G'.mult (vertA 1) (vertA 0) := by
    have hge := mult_applyYDelta_ge hw (x := vertA 1) (y := vertA 0) (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
    change (spSlantedGrid p).mult (vertA 1) (vertA 0) ≤ G'.mult (vertA 1) (vertA 0) at hge
    have h0 : 0 < (spSlantedGrid p).mult (vertA 1) (vertA 0) := by
      simp only [spSlantedGrid]
      rw [if_pos ((spSlantedEdge_AA p 1 0).mpr ⟨⟨by omega, hrR_ge1⟩, ⟨by omega, by omega⟩, Or.inr rfl⟩)]; omega
    omega
  have heA0C0_G' : 0 < G'.mult (vertA 0) (vertC 0) := by
    have hge := mult_applyYDelta_ge hw (x := vertA 0) (y := vertC 0) (by unfold vertA vertB; omega) (by unfold vertC vertB; omega)
    change (spSlantedGrid p).mult (vertA 0) (vertC 0) ≤ G'.mult (vertA 0) (vertC 0) at hge
    have h0 : 0 < (spSlantedGrid p).mult (vertA 0) (vertC 0) := by
      simp only [spSlantedGrid]
      rw [if_pos ((spSlantedEdge_AC p 0 0).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by have := p.sL_le_sR hs5; omega⟩, Or.inl ⟨hcL, rfl, rfl⟩⟩)]; omega
    omega
  have heA1C0_Gc : 1 ≤ Gc.mult (vertA 1) (vertC 0) := by
    have hm := mult_contractIf_merge (G := G') (u := vertA 1) (v := vertA 0)
      (by unfold vertA; omega) heA01_G' (z := vertC 0) (by unfold vertA vertC; omega) (by unfold vertA vertC; omega)
    change G'.mult (vertA 1) (vertC 0) + G'.mult (vertA 0) (vertC 0) ≤ Gc.mult (vertA 1) (vertC 0) at hm
    omega
  have heffT' : ∀ j < p'.kB, p'.effTop j + 1 = p.effTop (j + 1) := by
    intro j hj; unfold SlantedParams.effTop; rw [hrLT', hrRT']
    have hne0 : (j + 1 == 0) = false := by simp
    have hkeq : p'.kB - 1 = p.kB - 2 := by dsimp [p', SlantedParams.dropLeft]; omega
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hne0, Bool.false_and]
    by_cases hjl : j = p'.kB - 1
    · have hj1 : j + 1 = p.kB - 1 := by omega
      rw [hj1]; simp only [hjl, beq_self_eq_true, Bool.true_and]
      cases hRT : p.redRT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsh := rowIdx_shift1 p.tc j; rw [htc0] at hsh; simp at hsh
        change rowIdx p'.tc j + 1 = rowIdx p.tc (j + 1) at hsh; rw [← hjl, ← hj1]; exact hsh
      · simp only [↓reduceIte]
        have hpA2 : 2 ≤ p'.kA := by
          have := hrRT' ▸ hRT; unfold SlantedParams.redRT at this
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          unfold SlantedParams.kA; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
          rw [hst, rowIdx, this.2]; simp
        omega
    · have hne1 : (j == p'.kB - 1) = false := by simp [hjl]
      have hne2 : (j + 1 == p.kB - 1) = false := by simp [show j + 1 ≠ p.kB - 1 by omega]
      simp only [hne1, hne2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hsh := rowIdx_shift1 p.tc j; rw [htc0] at hsh; simp at hsh; exact hsh
  have heffB' : ∀ j < p'.kB, p'.effBot j = p.effBot (j + 1) := by
    intro j hj; unfold SlantedParams.effBot; rw [hrLB', hrRB']
    have hne0 : (j + 1 == 0) = false := by simp
    have hkeq : p'.kB - 1 = p.kB - 2 := by dsimp [p', SlantedParams.dropLeft]; omega
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hne0, Bool.false_and]
    by_cases hjl : j = p'.kB - 1
    · have hj1 : j + 1 = p.kB - 1 := by omega
      rw [hj1]; simp only [hjl, beq_self_eq_true, Bool.true_and]
      cases hRB : p.redRB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsh := rowIdx_shift1 p.bc j; rw [hbc0] at hsh; simp at hsh
        change rowIdx p'.bc j = rowIdx p.bc (j + 1) at hsh; rw [← hjl, ← hj1]; exact hsh
      · simp only [↓reduceIte, hkC']
    · have hne1 : (j == p'.kB - 1) = false := by simp [hjl]
      have hne2 : (j + 1 == p.kB - 1) = false := by simp [show j + 1 ≠ p.kB - 1 by omega]
      simp only [hne1, hne2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hsh := rowIdx_shift1 p.bc j; rw [hbc0] at hsh; simp at hsh; exact hsh
  let f : Nat → Nat := fun v =>
    if v % 3 == 0 then vertA (v / 3 + 1)
    else if v % 3 == 1 then vertB (v / 3 + 1)
    else v
  let g : Nat → Nat := fun v =>
    if v % 3 == 0 then vertA (v / 3 - 1)
    else if v % 3 == 1 then vertB (v / 3 - 1)
    else v
  have hfA : ∀ r, f (vertA r) = vertA (r + 1) := fun r => by
    dsimp only [f]; unfold vertA
    have hm : (3 * r) % 3 = 0 := by omega
    have hd : (3 * r) / 3 = r := by omega
    simp [hm, hd]
  have hfB : ∀ j, f (vertB j) = vertB (j + 1) := fun j => by
    dsimp only [f]; unfold vertB
    have hm : (3 * j + 1) % 3 = 1 := by omega
    have hd : (3 * j + 1) / 3 = j := by omega
    simp [hm, hd]
  have hfC : ∀ s, f (vertC s) = vertC s := fun s => by
    dsimp only [f]; unfold vertC
    have hm : (3 * s + 2) % 3 = 2 := by omega
    simp [hm]
  have emb : SubgraphEmb (spSlantedGrid p') Gc := {
    f := f
    g := g
    left_inv := fun x _ => by
      have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
      rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
      · rw [hfA]; dsimp only [g]; unfold vertA
        have hm : (3 * (x / 3 + 1)) % 3 = 0 := by omega
        have hd : (3 * (x / 3 + 1)) / 3 = x / 3 + 1 := by omega
        simp [hm, hd]
      · rw [hfB]; dsimp only [g]; unfold vertB
        have hm : (3 * (x / 3 + 1) + 1) % 3 = 1 := by omega
        have hd : (3 * (x / 3 + 1) + 1) / 3 = x / 3 + 1 := by omega
        simp [hm, hd]
      · rw [hfC]; dsimp only [g]; unfold vertC
        have hm : (3 * (x / 3) + 2) % 3 = 2 := by omega
        simp [hm]
    map_mem := fun x hx => by
      rw [mem_spSlantedGrid_verts] at hx
      apply mem_verts_contractIf
      · rw [mem_applyYDelta_verts]
        refine ⟨(mem_spSlantedGrid_verts p _).mpr ?_, ?_⟩
        · have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
          rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] at hx ⊢
          · rw [spSlantedVert_A] at hx; rw [hfA, spSlantedVert_A]; omega
          · rw [spSlantedVert_B] at hx; rw [hfB, spSlantedVert_B]; dsimp only [p', SlantedParams.dropLeft] at hx; omega
          · rw [spSlantedVert_C] at hx; rw [hfC, spSlantedVert_C]; omega
        · have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
          rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
          · rw [hfA]; unfold vertA vertB; omega
          · rw [hfB]; unfold vertB; omega
          · rw [hfC]; unfold vertC vertB; omega
      · have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
        · rw [hfA]; unfold vertA; omega
        · rw [hfB]; unfold vertA vertB; omega
        · rw [hfC]; unfold vertA vertC; omega
    map_le := fun x _ y _ => by
      simp only [spSlantedGrid]
      cases he : spSlantedEdge p' x y
      · simp
      · simp only [↓reduceIte]
        have hkeep : ∀ u v, u ≠ vertB 0 → v ≠ vertB 0 → u ≠ vertA 0 → v ≠ vertA 0 →
            spSlantedEdge p u v = true → 1 ≤ Gc.mult u v := fun u v h1 h2 h3 h4 huv => by
          have g1 := mult_applyYDelta_ge hw h1 h2
          have g2 := mult_contractIf_ge (G := G') (u := vertA 1) (v := vertA 0) h3 h4
          change (spSlantedGrid p).mult u v ≤ G'.mult u v at g1
          change G'.mult u v ≤ Gc.mult u v at g2
          simp only [spSlantedGrid, huv, ↓reduceIte] at g1; omega
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rcases hy3 with hy3 | hy3 | hy3 <;> rw [hx3, hy3] at he ⊢
        · rw [hfA, hfA]; rw [spSlantedEdge_AA] at he
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertA vertB; omega) (by unfold vertA; omega) (by unfold vertA; omega)
            ((spSlantedEdge_AA p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
        · rw [hfA, hfB]; rw [spSlantedEdge_AB] at he
          have heT := heffT' (y / 3) he.2.1
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA; omega) (by unfold vertA vertB; omega)
            ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, by dsimp [p', SlantedParams.dropLeft] at he; omega, by omega⟩)
        · rw [hfA, hfC]; rw [spSlantedEdge_AC] at he
          rcases he.2.2 with ⟨_, hr0, hs0⟩ | ⟨hcR, hrR, hsR⟩
          · rw [hr0, hs0]; exact heA1C0_Gc
          · exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA; omega) (by unfold vertA vertC; omega)
              ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
                Or.inr ⟨hcR, by have := p'.kA_pos; omega, by omega⟩⟩)
        · rw [hfB, hfA, Gc.symm]; rw [spSlantedEdge_symm, spSlantedEdge_AB] at he
          have heT := heffT' (x / 3) he.2.1
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA; omega) (by unfold vertA vertB; omega)
            ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, by dsimp [p', SlantedParams.dropLeft] at he; omega, by omega⟩)
        · rw [hfB, hfB]; rw [spSlantedEdge_BB] at he
          exact hkeep _ _ (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
            ((spSlantedEdge_BB p _ _).mpr ⟨by dsimp [p', SlantedParams.dropLeft] at he; omega, by dsimp [p', SlantedParams.dropLeft] at he; omega, by omega⟩)
        · rw [hfB, hfC]; rw [spSlantedEdge_BC] at he
          have heB := heffB' (x / 3) he.1
          exact hkeep _ _ (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB; omega) (by unfold vertA vertC; omega)
            ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.dropLeft] at he; omega, ⟨by omega, by omega⟩, by omega⟩)
        · rw [hfC, hfA, Gc.symm]; rw [spSlantedEdge_symm, spSlantedEdge_AC] at he
          rcases he.2.2 with ⟨_, hr0, hs0⟩ | ⟨hcR, hrR, hsR⟩
          · rw [hr0, hs0]; exact heA1C0_Gc
          · exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA; omega) (by unfold vertA vertC; omega)
              ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
                Or.inr ⟨hcR, by have := p'.kA_pos; omega, by omega⟩⟩)
        · rw [hfC, hfB, Gc.symm]; rw [spSlantedEdge_symm, spSlantedEdge_BC] at he
          have heB := heffB' (y / 3) he.1
          exact hkeep _ _ (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB; omega) (by unfold vertA vertC; omega)
            ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.dropLeft] at he; omega, ⟨by omega, by omega⟩, by omega⟩)
        · rw [hfC, hfC]; rw [spSlantedEdge_CC] at he
          exact hkeep _ _ (by unfold vertC vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertC; omega) (by unfold vertA vertC; omega)
            ((spSlantedEdge_CC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
  }
  exact canReduceIn_of_subgraphEmb emb hGc

/-- **Case Y3d**: `YDelta(B 0)` when `p.cL = true`, `p.tc 0 = false`, `p.bc 0 = false`.
    Contract `(A 0, C 0)` into `A 0` and relabel `A 0 ↦ B 0` to get `spSlantedGrid(cL := false)`! -/
private theorem yDelta_B0_cap_both_false {p : SlantedParams} (hs : 6 ≤ p.score)
    (hcL : p.cL = true) (htc0 : p.tc 0 = false) (hbc0 : p.bc 0 = false)
    {a b c m : Nat} (hw : (spSlantedGrid p).IsWye (vertB 0) a b c)
    (hred : CanReduceIn ((spSlantedGrid p).applyYDelta (vertB 0) a b c hw) m) :
    ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have hs5 : 5 ≤ p.score := by omega
  let p' : SlantedParams := ⟨p.kB, p.hkB, p.tc, p.bc, false, p.cR⟩
  have hkA' : p'.kA = p.kA := rfl
  have hkC' : p'.kC = p.kC := rfl
  have hscore' : p.score ≤ p'.score + 1 := by
    unfold SlantedParams.score; rw [hcL, hkA', hkC']; dsimp only [p']; simp; omega
  refine ⟨p', hscore', ?_⟩
  have hs5' : 5 ≤ p'.score := by omega
  let G' := (spSlantedGrid p).applyYDelta (vertB 0) a b c hw
  let Gc := contractIf G' (vertA 0) (vertC 0)
  have hGc : CanReduceIn Gc m := canReduceIn_of_contractIf hred
  have hrLT : p.redLT = false := by unfold SlantedParams.redLT; simp [hcL]
  have hrLB : p.redLB = false := by unfold SlantedParams.redLB; simp [hcL]
  have hrL0 : p.rL = 0 := by unfold SlantedParams.rL; rw [hrLT]; rfl
  have hsL0 : p.sL = 0 := by unfold SlantedParams.sL; rw [hrLB]; rfl
  have hrLT' : p'.redLT = true := by unfold SlantedParams.redLT; dsimp only [p']; simp [htc0]
  have hrLB' : p'.redLB = true := by unfold SlantedParams.redLB; dsimp only [p']; simp [hbc0]
  have hrRT' : p'.redRT = p.redRT := rfl
  have hrRB' : p'.redRB = p.redRB := rfl
  have hrL' : p'.rL = 1 := by unfold SlantedParams.rL; rw [hrLT']; rfl
  have hsL' : p'.sL = 1 := by unfold SlantedParams.sL; rw [hrLB']; rfl
  have hrR' : p'.rR = p.rR := rfl
  have hsR' : p'.sR = p.sR := rfl
  have hrR1 : 1 ≤ p.rR := by have := p'.rL_le_rR hs5'; omega
  have hsR1 : 1 ≤ p.sR := by have := p'.sL_le_sR hs5'; omega
  -- Key edges in G': (A 0, C 0), (A 0, B 1), (A 0, A 1), (C 0, C 1)
  have heB0_A : 0 < (spSlantedGrid p).mult (vertB 0) (vertA 0) := by
    simp only [spSlantedGrid]
    rw [spSlantedEdge_symm, if_pos ((spSlantedEdge_AB p 0 0).mpr ⟨⟨by omega, by omega⟩, by have := p.hkB; omega, by rw [p.effTop_zero, hrL0]⟩)]; omega
  have heB0_B1 : 0 < (spSlantedGrid p).mult (vertB 0) (vertB 1) := by
    simp only [spSlantedGrid]
    rw [if_pos ((spSlantedEdge_BB p 0 1).mpr ⟨by have := p.hkB; omega, by have := p.hkB; omega, Or.inl rfl⟩)]; omega
  have heA0C0_G' : 0 < G'.mult (vertA 0) (vertC 0) := by
    have hge := mult_applyYDelta_ge hw (x := vertA 0) (y := vertC 0) (by unfold vertA vertB; omega) (by unfold vertC vertB; omega)
    change (spSlantedGrid p).mult (vertA 0) (vertC 0) ≤ G'.mult (vertA 0) (vertC 0) at hge
    have h0 : 0 < (spSlantedGrid p).mult (vertA 0) (vertC 0) := by
      simp only [spSlantedGrid]
      rw [if_pos ((spSlantedEdge_AC p 0 0).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inl ⟨hcL, rfl, rfl⟩⟩)]; omega
    omega
  have heA0B1_Gc : 1 ≤ Gc.mult (vertA 0) (vertB 1) := by
    have ht := mult_applyYDelta_tri hw (by unfold vertA vertB; omega) heB0_A heB0_B1
    change 1 ≤ G'.mult (vertA 0) (vertB 1) at ht
    have hge := mult_contractIf_ge (G := G') (u := vertA 0) (v := vertC 0) (x := vertA 0) (y := vertB 1)
      (by unfold vertA vertC; omega) (by unfold vertB vertC; omega)
    change G'.mult (vertA 0) (vertB 1) ≤ Gc.mult (vertA 0) (vertB 1) at hge
    omega
  have heA0A1_Gc : 1 ≤ Gc.mult (vertA 0) (vertA 1) := by
    have hge1 := mult_applyYDelta_ge hw (x := vertA 0) (y := vertA 1) (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
    have hge2 := mult_contractIf_ge (G := G') (u := vertA 0) (v := vertC 0) (x := vertA 0) (y := vertA 1)
      (by unfold vertA vertC; omega) (by unfold vertA vertC; omega)
    have h0 : 0 < (spSlantedGrid p).mult (vertA 0) (vertA 1) := by
      simp only [spSlantedGrid]
      rw [if_pos ((spSlantedEdge_AA p 0 1).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, hrR1⟩, Or.inl rfl⟩)]; omega
    change (spSlantedGrid p).mult (vertA 0) (vertA 1) ≤ G'.mult (vertA 0) (vertA 1) at hge1
    change G'.mult (vertA 0) (vertA 1) ≤ Gc.mult (vertA 0) (vertA 1) at hge2
    omega
  have heA0C1_Gc : 1 ≤ Gc.mult (vertA 0) (vertC 1) := by
    have hm := mult_contractIf_merge (G := G') (u := vertA 0) (v := vertC 0)
      (by unfold vertA vertC; omega) heA0C0_G' (z := vertC 1) (by unfold vertA vertC; omega) (by unfold vertC; omega)
    have hge1 := mult_applyYDelta_ge hw (x := vertC 0) (y := vertC 1) (by unfold vertC vertB; omega) (by unfold vertC vertB; omega)
    have h0 : 0 < (spSlantedGrid p).mult (vertC 0) (vertC 1) := by
      simp only [spSlantedGrid]
      rw [if_pos ((spSlantedEdge_CC p 0 1).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, hsR1⟩, Or.inl rfl⟩)]; omega
    change (spSlantedGrid p).mult (vertC 0) (vertC 1) ≤ G'.mult (vertC 0) (vertC 1) at hge1
    change G'.mult (vertA 0) (vertC 1) + G'.mult (vertC 0) (vertC 1) ≤ Gc.mult (vertA 0) (vertC 1) at hm
    omega
  let f : Nat → Nat := fun v => if v = vertB 0 then vertA 0 else v
  let g : Nat → Nat := fun v => if v = vertA 0 then vertB 0 else v
  have heffT_pos : ∀ j, 0 < j → p'.effTop j = p.effTop j := fun j hj => by
    unfold SlantedParams.effTop; have hne : (j == 0) = false := by simp [show j ≠ 0 by omega]
    simp [hne, hrRT', hkA', p']
  have heffB_pos : ∀ j, 0 < j → p'.effBot j = p.effBot j := fun j hj => by
    unfold SlantedParams.effBot; have hne : (j == 0) = false := by simp [show j ≠ 0 by omega]
    simp [hne, hrRB', hkC', p']
  have emb : SubgraphEmb (spSlantedGrid p') Gc := {
    f := f
    g := g
    left_inv := fun x hx => by
      rw [mem_spSlantedGrid_verts] at hx
      dsimp only [f, g]
      by_cases hB0 : x = vertB 0
      · subst hB0; simp
      · have hA0 : x ≠ vertA 0 := by
          intro h; rw [h, spSlantedVert_A] at hx; omega
        simp [hB0, hA0]
    map_mem := fun x hx => by
      rw [mem_spSlantedGrid_verts] at hx
      dsimp only [f]
      by_cases hB0 : x = vertB 0
      · subst hB0; simp only [↓reduceIte]
        apply mem_verts_contractIf _ (by unfold vertA vertC; omega)
        rw [mem_applyYDelta_verts]
        exact ⟨(mem_spSlantedGrid_verts p _).mpr ((spSlantedVert_A p 0).mpr ⟨by omega, by omega⟩), by unfold vertA vertB; omega⟩
      · simp only [hB0, ↓reduceIte]
        have hC0 : x ≠ vertC 0 := by intro h; rw [h, spSlantedVert_C] at hx; omega
        apply mem_verts_contractIf _ hC0
        rw [mem_applyYDelta_verts]
        refine ⟨(mem_spSlantedGrid_verts p x).mpr ?_, hB0⟩
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] at hx ⊢
        · rw [spSlantedVert_A] at hx ⊢; omega
        · rw [spSlantedVert_B] at hx ⊢; exact hx
        · rw [spSlantedVert_C] at hx ⊢; omega
    map_le := fun x _ y _ => by
      simp only [spSlantedGrid]
      cases he : spSlantedEdge p' x y
      · simp
      · simp only [↓reduceIte]
        have hkeep : ∀ u v, u ≠ vertB 0 → v ≠ vertB 0 → u ≠ vertC 0 → v ≠ vertC 0 →
            spSlantedEdge p u v = true → 1 ≤ Gc.mult u v := fun u v h1 h2 h3 h4 huv => by
          have g1 := mult_applyYDelta_ge hw h1 h2
          have g2 := mult_contractIf_ge (G := G') (u := vertA 0) (v := vertC 0) h3 h4
          change (spSlantedGrid p).mult u v ≤ G'.mult u v at g1
          change G'.mult u v ≤ Gc.mult u v at g2
          simp only [spSlantedGrid, huv, ↓reduceIte] at g1; omega
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
        have hfA : ∀ r, f (vertA r) = vertA r := fun r => by dsimp only [f]; rw [if_neg (by unfold vertA vertB; omega)]
        have hfC : ∀ s, f (vertC s) = vertC s := fun s => by dsimp only [f]; rw [if_neg (by unfold vertC vertB; omega)]
        have hfB : ∀ j, f (vertB j) = if j = 0 then vertA 0 else vertB j := fun j => by
          dsimp only [f]; by_cases h : j = 0
          · subst h; simp
          · rw [if_neg (by unfold vertB; omega), if_neg h]
        rcases hx3 with hx3 | hx3 | hx3 <;> rcases hy3 with hy3 | hy3 | hy3 <;> rw [hx3, hy3] at he ⊢
        · rw [hfA, hfA]; rw [spSlantedEdge_AA] at he
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertA vertB; omega) (by unfold vertA vertC; omega) (by unfold vertA vertC; omega)
            ((spSlantedEdge_AA p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, he.2.2⟩)
        · rw [hfA, hfB]; rw [spSlantedEdge_AB] at he
          by_cases hj0 : y / 3 = 0
          · rw [if_pos hj0]
            have hr1 : x / 3 = 1 := by rw [hj0, p'.effTop_zero, hrL'] at he; exact he.2.2
            rw [hr1, Gc.symm]; exact heA0A1_Gc
          · rw [if_neg hj0]
            have heT := heffT_pos (y / 3) (by omega)
            exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertC; omega) (by unfold vertB vertC; omega)
              ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, he.2.1, by omega⟩)
        · rw [hfA, hfC]; rw [spSlantedEdge_AC] at he
          rcases he.2.2 with ⟨hc, _, _⟩ | ⟨hcR, hrR, hsR⟩
          · dsimp only [p'] at hc; cases hc
          · exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertC; omega) (by unfold vertC; omega)
              ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inr ⟨hcR, hrR, hsR⟩⟩)
        · rw [hfB, hfA]; rw [spSlantedEdge_symm, spSlantedEdge_AB] at he
          by_cases hj0 : x / 3 = 0
          · rw [if_pos hj0]
            have hr1 : y / 3 = 1 := by rw [hj0, p'.effTop_zero, hrL'] at he; exact he.2.2
            rw [hr1]; exact heA0A1_Gc
          · rw [if_neg hj0, Gc.symm]
            have heT := heffT_pos (x / 3) (by omega)
            exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertC; omega) (by unfold vertB vertC; omega)
              ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, he.2.1, by omega⟩)
        · rw [hfB, hfB]; rw [spSlantedEdge_BB] at he
          by_cases hx0 : x / 3 = 0
          · rw [if_pos hx0]
            have hy1 : y / 3 = 1 := by omega
            rw [if_neg (by omega), hy1]; exact heA0B1_Gc
          · rw [if_neg hx0]
            by_cases hy0 : y / 3 = 0
            · rw [if_pos hy0]
              have hx1 : x / 3 = 1 := by omega
              rw [hx1, Gc.symm]; exact heA0B1_Gc
            · rw [if_neg hy0]
              exact hkeep _ _ (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertB vertC; omega) (by unfold vertB vertC; omega)
                ((spSlantedEdge_BB p _ _).mpr he)
        · rw [hfB, hfC]; rw [spSlantedEdge_BC] at he
          by_cases hj0 : x / 3 = 0
          · rw [if_pos hj0]
            have hs1 : y / 3 = 1 := by rw [hj0, p'.effBot_zero, hsL'] at he; exact he.2.2
            rw [hs1]; exact heA0C1_Gc
          · rw [if_neg hj0]
            have heB := heffB_pos (x / 3) (by omega)
            exact hkeep _ _ (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertB vertC; omega) (by unfold vertC; omega)
              ((spSlantedEdge_BC p _ _).mpr ⟨he.1, ⟨by omega, by omega⟩, by omega⟩)
        · rw [hfC, hfA, Gc.symm]; rw [spSlantedEdge_symm, spSlantedEdge_AC] at he
          rcases he.2.2 with ⟨hc, _, _⟩ | ⟨hcR, hrR, hsR⟩
          · dsimp only [p'] at hc; cases hc
          · exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertC; omega) (by unfold vertC; omega)
              ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inr ⟨hcR, hrR, hsR⟩⟩)
        · rw [hfC, hfB, Gc.symm]; rw [spSlantedEdge_symm, spSlantedEdge_BC] at he
          by_cases hj0 : y / 3 = 0
          · rw [if_pos hj0]
            have hs1 : x / 3 = 1 := by rw [hj0, p'.effBot_zero, hsL'] at he; exact he.2.2
            rw [hs1]; exact heA0C1_Gc
          · rw [if_neg hj0]
            have heB := heffB_pos (y / 3) (by omega)
            exact hkeep _ _ (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertB vertC; omega) (by unfold vertC; omega)
              ((spSlantedEdge_BC p _ _).mpr ⟨he.1, ⟨by omega, by omega⟩, by omega⟩)
        · rw [hfC, hfC]; rw [spSlantedEdge_CC] at he
          exact hkeep _ _ (by unfold vertC vertB; omega) (by unfold vertC vertB; omega) (by unfold vertC; omega) (by unfold vertC; omega)
            ((spSlantedEdge_CC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, he.2.2⟩)
  }
  exact canReduceIn_of_subgraphEmb emb hGc

/-- **Cases Y1, Y2a, Y2b unified**: `YDelta(A r)` when `p.rL ≤ r < p.rR` and `j₀ < p.kB - 1`
    with `p.tc j₀ = false` satisfies `p'.redLT = p.redLT`, `p'.redRT = p.redRT`, and
    `∀ j < p.kB, p'.effTop j = if p.effTop j ≤ r then p.effTop j else p.effTop j - 1`! -/
private theorem yDelta_A_merge {p : SlantedParams} (hs : 6 ≤ p.score)
    {r j₀ a b c m : Nat} (hrlo : p.rL ≤ r) (hrhi : r < p.rR)
    (hj₀ : j₀ < p.kB - 1) (htc0 : p.tc j₀ = false)
    (hredLT : (p.mergeTop j₀).redLT = p.redLT) (hredRT : (p.mergeTop j₀).redRT = p.redRT)
    (heff : ∀ j < p.kB, (p.mergeTop j₀).effTop j = if p.effTop j ≤ r then p.effTop j else p.effTop j - 1)
    (hw : (spSlantedGrid p).IsWye (vertA r) a b c)
    (hred : CanReduceIn ((spSlantedGrid p).applyYDelta (vertA r) a b c hw) m) :
    ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have hs5 : 5 ≤ p.score := by omega
  let p' := p.mergeTop j₀
  have hkA' : p'.kA + 1 = p.kA := p.mergeTop_kA hj₀ htc0
  have hkC' : p'.kC = p.kC := rfl
  have hscore' : p.score ≤ p'.score + 1 := by
    unfold SlantedParams.score
    have h1 : p'.cL = p.cL := rfl
    have h2 : p'.cR = p.cR := rfl
    rw [h1, h2]; omega
  refine ⟨p', hscore', ?_⟩
  let G' := (spSlantedGrid p).applyYDelta (vertA r) a b c hw
  have hrL' : p'.rL = p.rL := by unfold SlantedParams.rL; rw [hredLT]
  have hsL' : p'.sL = p.sL := rfl
  have hsR' : p'.sR = p.sR := rfl
  have hrR' : p'.rR + 1 = p.rR := by
    have := p'.kA_pos
    unfold SlantedParams.rR; rw [hredRT]
    cases hRT : p.redRT <;> simp
    · omega
    · have hpA2 : 2 ≤ p'.kA := by
        have := hredRT ▸ hRT; unfold SlantedParams.redRT at this
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        unfold SlantedParams.kA; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
        rw [hst, rowIdx, this.2]; simp
      omega
  have heA_next : 0 < (spSlantedGrid p).mult (vertA r) (vertA (r + 1)) := by
    simp only [spSlantedGrid]
    rw [if_pos ((spSlantedEdge_AA p r (r + 1)).mpr ⟨⟨hrlo, by omega⟩, ⟨by omega, by omega⟩, Or.inl rfl⟩)]; omega
  let f : Nat → Nat := fun v =>
    if v % 3 == 0 then (if v / 3 < r then v else vertA (v / 3 + 1)) else v
  let g : Nat → Nat := fun v =>
    if v % 3 == 0 then (if v / 3 < r then v else vertA (v / 3 - 1)) else v
  have hfA : ∀ t, f (vertA t) = if t < r then vertA t else vertA (t + 1) := fun t => by
    dsimp only [f]; unfold vertA
    have hm : (3 * t) % 3 = 0 := by omega
    have hd : (3 * t) / 3 = t := by omega
    simp [hm, hd]
  have hfB : ∀ j, f (vertB j) = vertB j := fun j => by
    dsimp only [f]; unfold vertB
    have hm : (3 * j + 1) % 3 = 1 := by omega
    simp [hm]
  have hfC : ∀ s, f (vertC s) = vertC s := fun s => by
    dsimp only [f]; unfold vertC
    have hm : (3 * s + 2) % 3 = 2 := by omega
    simp [hm]
  have emb : SubgraphEmb (spSlantedGrid p') G' := {
    f := f
    g := g
    left_inv := fun x _ => by
      have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
      rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
      · rw [hfA]; split
        · rename_i hlt; dsimp only [g]; unfold vertA
          have hm : (3 * (x / 3)) % 3 = 0 := by omega
          have hd : (3 * (x / 3)) / 3 = x / 3 := by omega
          simp [hm, hd, hlt]
        · rename_i hge; dsimp only [g]; unfold vertA
          have hm : (3 * (x / 3 + 1)) % 3 = 0 := by omega
          have hd : (3 * (x / 3 + 1)) / 3 = x / 3 + 1 := by omega
          have hnot : ¬(x / 3 + 1 < r) := by omega
          simp [hm, hd, hnot]
      · rw [hfB]; dsimp only [g]; unfold vertB
        have hm : (3 * (x / 3) + 1) % 3 = 1 := by omega
        simp [hm]
      · rw [hfC]; dsimp only [g]; unfold vertC
        have hm : (3 * (x / 3) + 2) % 3 = 2 := by omega
        simp [hm]
    map_mem := fun x hx => by
      rw [mem_spSlantedGrid_verts] at hx
      rw [mem_applyYDelta_verts]
      refine ⟨(mem_spSlantedGrid_verts p _).mpr ?_, ?_⟩
      · have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] at hx ⊢
        · rw [spSlantedVert_A] at hx; rw [hfA]; split <;> (rw [spSlantedVert_A]; omega)
        · rw [spSlantedVert_B] at hx; rw [hfB, spSlantedVert_B]; exact hx
        · rw [spSlantedVert_C] at hx; rw [hfC, spSlantedVert_C]; exact hx
      · have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
        · rw [hfA]; split <;> (unfold vertA; omega)
        · rw [hfB]; unfold vertA vertB; omega
        · rw [hfC]; unfold vertA vertC; omega
    map_le := fun x _ y _ => by
      simp only [spSlantedGrid]
      cases he : spSlantedEdge p' x y
      · simp
      · simp only [↓reduceIte]
        have hkeep : ∀ u v, u ≠ vertA r → v ≠ vertA r → spSlantedEdge p u v = true → 1 ≤ G'.mult u v :=
          fun u v hu hv huv => by
            have := mult_applyYDelta_ge hw hu hv
            change (spSlantedGrid p).mult u v ≤ G'.mult u v at this
            simp only [spSlantedGrid, huv, ↓reduceIte] at this; exact this
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rcases hy3 with hy3 | hy3 | hy3 <;> rw [hx3, hy3] at he ⊢
        · rw [hfA, hfA]; rw [spSlantedEdge_AA] at he
          split <;> split
          · exact hkeep _ _ (by unfold vertA; omega) (by unfold vertA; omega)
              ((spSlantedEdge_AA p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, he.2.2⟩)
          · have hxr : x / 3 + 1 = r := by omega
            have hyr : y / 3 = r := by omega
            rw [hyr]
            have he_prev : 0 < (spSlantedGrid p).mult (vertA r) (vertA (x / 3)) := by
              simp only [spSlantedGrid]
              rw [if_pos ((spSlantedEdge_AA p r (x / 3)).mpr ⟨⟨hrlo, by omega⟩, ⟨by omega, by omega⟩, Or.inr hxr⟩)]; omega
            exact mult_applyYDelta_tri hw (by unfold vertA; omega) he_prev heA_next
          · have hyr : y / 3 + 1 = r := by omega
            have hxr : x / 3 = r := by omega
            rw [hxr]
            have he_prev : 0 < (spSlantedGrid p).mult (vertA r) (vertA (y / 3)) := by
              simp only [spSlantedGrid]
              rw [if_pos ((spSlantedEdge_AA p r (y / 3)).mpr ⟨⟨hrlo, by omega⟩, ⟨by omega, by omega⟩, Or.inr hyr⟩)]; omega
            exact mult_applyYDelta_tri hw (by unfold vertA; omega) heA_next he_prev
          · exact hkeep _ _ (by unfold vertA; omega) (by unfold vertA; omega)
              ((spSlantedEdge_AA p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
        · rw [hfA, hfB]; rw [spSlantedEdge_AB] at he
          have hej := heff (y / 3) he.2.1
          change p'.effTop (y / 3) = if p.effTop (y / 3) ≤ r then p.effTop (y / 3) else p.effTop (y / 3) - 1 at hej
          split
          · rename_i hlt
            have heq : p.effTop (y / 3) = x / 3 := by split at hej <;> omega
            exact hkeep _ _ (by unfold vertA; omega) (by unfold vertA vertB; omega)
              ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, he.2.1, heq.symm⟩)
          · rename_i hge
            by_cases hxr : x / 3 = r
            · by_cases hpe : p.effTop (y / 3) = r
              · rw [hxr]
                have heB : 0 < (spSlantedGrid p).mult (vertA r) (vertB (y / 3)) := by
                  simp only [spSlantedGrid]
                  rw [if_pos ((spSlantedEdge_AB p r (y / 3)).mpr ⟨⟨hrlo, by omega⟩, he.2.1, hpe.symm⟩)]; omega
                exact mult_applyYDelta_tri hw (by unfold vertA vertB; omega) heA_next heB
              · have heq : p.effTop (y / 3) = x / 3 + 1 := by split at hej <;> omega
                exact hkeep _ _ (by unfold vertA; omega) (by unfold vertA vertB; omega)
                  ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, he.2.1, heq.symm⟩)
            · have heq : p.effTop (y / 3) = x / 3 + 1 := by split at hej <;> omega
              exact hkeep _ _ (by unfold vertA; omega) (by unfold vertA vertB; omega)
                ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, he.2.1, heq.symm⟩)
        · rw [hfA, hfC]; rw [spSlantedEdge_AC] at he
          split
          · rename_i hlt
            rcases he.2.2 with ⟨hcL, hx0, hy0⟩ | ⟨hcR, hxR, hyR⟩
            · exact hkeep _ _ (by unfold vertA; omega) (by unfold vertA vertC; omega)
                ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, by omega⟩, he.2.1, Or.inl ⟨hcL, hx0, hy0⟩⟩)
            · have : p'.rR < p'.kA := by unfold SlantedParams.rR; have := p'.kA_pos; split <;> omega
              have hredRT_f : p'.redRT = false := by unfold SlantedParams.redRT; simp [hcR]
              have : p'.rR = p'.kA - 1 := by unfold SlantedParams.rR; rw [hredRT_f]; rfl
              omega
          · rename_i hge
            rcases he.2.2 with ⟨hcL, hx0, hy0⟩ | ⟨hcR, hxR, hyR⟩
            · have hr0 : r = 0 := by omega
              rw [hx0, hy0]; subst hr0
              have heC0 : 0 < (spSlantedGrid p).mult (vertA 0) (vertC 0) := by
                simp only [spSlantedGrid]
                rw [if_pos ((spSlantedEdge_AC p 0 0).mpr ⟨⟨hrlo, by omega⟩, ⟨by omega, by omega⟩, Or.inl ⟨hcL, rfl, rfl⟩⟩)]; omega
              exact mult_applyYDelta_tri hw (by unfold vertA vertC; omega) heA_next heC0
            · exact hkeep _ _ (by unfold vertA; omega) (by unfold vertA vertC; omega)
                ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, by omega⟩, he.2.1,
                  Or.inr ⟨hcR, by have := p'.kA_pos; omega, hyR⟩⟩)
        · rw [hfB, hfA, G'.symm]; rw [spSlantedEdge_symm, spSlantedEdge_AB] at he
          have hej := heff (x / 3) he.2.1
          change p'.effTop (x / 3) = if p.effTop (x / 3) ≤ r then p.effTop (x / 3) else p.effTop (x / 3) - 1 at hej
          split
          · rename_i hlt
            have heq : p.effTop (x / 3) = y / 3 := by split at hej <;> omega
            exact hkeep _ _ (by unfold vertA; omega) (by unfold vertA vertB; omega)
              ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, he.2.1, heq.symm⟩)
          · rename_i hge
            by_cases hyr : y / 3 = r
            · by_cases hpe : p.effTop (x / 3) = r
              · rw [hyr]
                have heB : 0 < (spSlantedGrid p).mult (vertA r) (vertB (x / 3)) := by
                  simp only [spSlantedGrid]
                  rw [if_pos ((spSlantedEdge_AB p r (x / 3)).mpr ⟨⟨hrlo, by omega⟩, he.2.1, hpe.symm⟩)]; omega
                exact mult_applyYDelta_tri hw (by unfold vertA vertB; omega) heA_next heB
              · have heq : p.effTop (x / 3) = y / 3 + 1 := by split at hej <;> omega
                exact hkeep _ _ (by unfold vertA; omega) (by unfold vertA vertB; omega)
                  ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, he.2.1, heq.symm⟩)
            · have heq : p.effTop (x / 3) = y / 3 + 1 := by split at hej <;> omega
              exact hkeep _ _ (by unfold vertA; omega) (by unfold vertA vertB; omega)
                ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, he.2.1, heq.symm⟩)
        · rw [hfB, hfB]; rw [spSlantedEdge_BB] at he
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
            ((spSlantedEdge_BB p _ _).mpr he)
        · rw [hfB, hfC]; rw [spSlantedEdge_BC] at he
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertA vertC; omega)
            ((spSlantedEdge_BC p _ _).mpr he)
        · rw [hfC, hfA, G'.symm]; rw [spSlantedEdge_symm, spSlantedEdge_AC] at he
          split
          · rename_i hlt
            rcases he.2.2 with ⟨hcL, hy0, hx0⟩ | ⟨hcR, hyR, hxR⟩
            · exact hkeep _ _ (by unfold vertA; omega) (by unfold vertA vertC; omega)
                ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, by omega⟩, he.2.1, Or.inl ⟨hcL, hy0, hx0⟩⟩)
            · have hredRT_f : p'.redRT = false := by unfold SlantedParams.redRT; simp [hcR]
              have : p'.rR = p'.kA - 1 := by unfold SlantedParams.rR; rw [hredRT_f]; rfl
              omega
          · rename_i hge
            rcases he.2.2 with ⟨hcL, hy0, hx0⟩ | ⟨hcR, hyR, hxR⟩
            · have hr0 : r = 0 := by omega
              rw [hy0, hx0]; subst hr0
              have heC0 : 0 < (spSlantedGrid p).mult (vertA 0) (vertC 0) := by
                simp only [spSlantedGrid]
                rw [if_pos ((spSlantedEdge_AC p 0 0).mpr ⟨⟨hrlo, by omega⟩, ⟨by omega, by omega⟩, Or.inl ⟨hcL, rfl, rfl⟩⟩)]; omega
              exact mult_applyYDelta_tri hw (by unfold vertA vertC; omega) heA_next heC0
            · exact hkeep _ _ (by unfold vertA; omega) (by unfold vertA vertC; omega)
                ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, by omega⟩, he.2.1,
                  Or.inr ⟨hcR, by have := p'.kA_pos; omega, hxR⟩⟩)
        · rw [hfC, hfB, G'.symm]; rw [spSlantedEdge_symm, spSlantedEdge_BC] at he
          exact hkeep _ _ (by unfold vertA vertB; omega) (by unfold vertA vertC; omega)
            ((spSlantedEdge_BC p _ _).mpr he)
        · rw [hfC, hfC]; rw [spSlantedEdge_CC] at he
          exact hkeep _ _ (by unfold vertA vertC; omega) (by unfold vertA vertC; omega)
            ((spSlantedEdge_CC p _ _).mpr he)
  }
  exact canReduceIn_of_subgraphEmb emb hred

/-- Helper: given `rowIdx f 0 ≤ r < rowIdx f n`, there exists `j₀ < n` with `rowIdx f j₀ = r`
    and `f j₀ = false` (the last index where `rowIdx f` equals `r`). -/
private theorem exists_rowIdx_jump (f : Nat → Bool) :
    ∀ n r, r < rowIdx f n → ∃ j₀ < n, rowIdx f j₀ = r ∧ f j₀ = false := by
  intro n
  induction n with
  | zero => intro r hr; simp [rowIdx] at hr
  | succ n ih =>
      intro r hr
      by_cases hlt : r < rowIdx f n
      · obtain ⟨j₀, hj₀, h1, h2⟩ := ih r hlt
        exact ⟨j₀, by omega, h1, h2⟩
      · have hstep : rowIdx f (n + 1) = rowIdx f n + if f n then 0 else 1 := rfl
        have hfn : f n = false := by
          cases h : f n
          · rfl
          · rw [h] at hstep; simp at hstep; omega
        have heq : rowIdx f n = r := by rw [hfn] at hstep; simp at hstep; omega
        exact ⟨n, Nat.lt_succ_self n, heq, hfn⟩

/-- Helper: `rowIdx f` monotonicity strict across a `false` jump. -/
private theorem rowIdx_gt_of_jump (f : Nat → Bool) {j₀ j : Nat} (hf : f j₀ = false) (h : j₀ < j) :
    rowIdx f j₀ < rowIdx f j := by
  have h1 : rowIdx f (j₀ + 1) = rowIdx f j₀ + 1 := by simp [rowIdx, hf]
  have h2 := rowIdx_mono f (show j₀ + 1 ≤ j by omega)
  omega

/-- Helper: `p.effTop` when `p.rL ≤ r < p.rR` and `j₀` is the jump index (`rowIdx p.tc j₀ = r`,
    `p.tc j₀ = false`, `0 < j₀ ∨ p.redLT = false`, `j₀ < p.kB - 2 ∨ p.redRT = false`). -/
private theorem mergeTop_effTop_eq {p : SlantedParams} (hs : 6 ≤ p.score)
    {r j₀ : Nat} (hrlo : p.rL ≤ r) (hrhi : r < p.rR)
    (hj₀ : j₀ < p.kB - 1) (hrj₀ : rowIdx p.tc j₀ = r) (htc0 : p.tc j₀ = false)
    (hredLT : (p.mergeTop j₀).redLT = p.redLT) (hredRT : (p.mergeTop j₀).redRT = p.redRT) :
    ∀ j < p.kB, (p.mergeTop j₀).effTop j = if p.effTop j ≤ r then p.effTop j else p.effTop j - 1 := by
  have hs5 : 5 ≤ p.score := by omega
  have hkA' : (p.mergeTop j₀).kA + 1 = p.kA := p.mergeTop_kA hj₀ htc0
  have hkB := p.hkB
  intro j hj
  unfold SlantedParams.effTop
  rw [hredLT, hredRT]
  change (if (j == 0 && p.redLT) = true then 1
      else if (j == p.kB - 1 && p.redRT) = true then (p.mergeTop j₀).kA - 2
      else rowIdx (setTrue p.tc j₀) j) = _
  by_cases hj0 : j = 0
  · subst hj0
    have hne : (0 == p.kB - 1) = false := by simp; omega
    cases hLT : p.redLT
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_and]
      have h0le : rowIdx p.tc 0 ≤ r := by simp [rowIdx]
      rw [if_pos h0le, rowIdx_setTrue_le p.tc j₀ 0 (Nat.zero_le _)]
    · simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have h1le : 1 ≤ r := by unfold SlantedParams.rL at hrlo; rw [hLT] at hrlo; simp at hrlo; exact hrlo
      rw [if_pos h1le]
  · by_cases hjk : j = p.kB - 1
    · subst hjk
      have hne : (p.kB - 1 == 0) = false := by simp; omega
      cases hRT : p.redRT
      · simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
        have hgt : r < rowIdx p.tc (p.kB - 1) := by
          unfold SlantedParams.rR at hrhi; rw [hRT] at hrhi; simp at hrhi
          unfold SlantedParams.kA at hrhi; omega
        rw [if_neg (by omega)]
        have := rowIdx_setTrue_gt p.tc j₀ htc0 (p.kB - 1) (by omega)
        omega
      · simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]
        have hgt : r < p.kA - 2 := by
          unfold SlantedParams.rR at hrhi; rw [hRT] at hrhi; simp at hrhi; exact hrhi
        rw [if_neg (by omega)]; omega
    · have hne0 : (j == 0) = false := by simp [hj0]
      have hnek : (j == p.kB - 1) = false := by simp [hjk]
      simp only [hne0, hnek, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : j ≤ j₀
      · have hrm : rowIdx p.tc j ≤ r := by have := rowIdx_mono p.tc hle; omega
        rw [if_pos hrm, rowIdx_setTrue_le p.tc j₀ j hle]
      · have hgt : r < rowIdx p.tc j := by
          have := rowIdx_gt_of_jump p.tc htc0 (show j₀ < j by omega); omega
        rw [if_neg (by omega)]
        have := rowIdx_setTrue_gt p.tc j₀ htc0 j (by omega)
        omega

/-- Y-Δ closure for `vertA r` when `p.rL ≤ r < p.rR`. -/
private theorem spSlantedGrid_yDelta_A_lt {p : SlantedParams} (hs : 6 ≤ p.score)
    {r a b c m : Nat} (hrlo : p.rL ≤ r) (hrhi : r < p.rR)
    (hw : (spSlantedGrid p).IsWye (vertA r) a b c)
    (hred : CanReduceIn ((spSlantedGrid p).applyYDelta (vertA r) a b c hw) m) :
    ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have hs5 : 5 ≤ p.score := by omega
  have hkB := p.hkB
  have hlt_row : r < rowIdx p.tc (p.kB - 1) := by
    unfold SlantedParams.rR at hrhi
    cases hRT : p.redRT <;> rw [hRT] at hrhi <;> simp at hrhi <;> unfold SlantedParams.kA at hrhi <;> omega
  -- Helper: redRT is always preserved when `r < p.rR` and `rowIdx p.tc j₀ = r, p.tc j₀ = false`.
  have hredRT_of : ∀ j₀ < p.kB - 1, rowIdx p.tc j₀ = r → p.tc j₀ = false →
      (p.mergeTop j₀).redRT = p.redRT := fun j₀ hj₀ hrj₀ htc0 => by
    unfold SlantedParams.redRT; dsimp only [SlantedParams.mergeTop]
    by_cases hlast : j₀ = p.kB - 2
    · subst hlast
      by_cases hcR : p.cR = true
      · simp [hcR]
      · have hcRf : p.cR = false := Bool.eq_false_iff.mpr hcR
        have hRTt : p.redRT = true := by unfold SlantedParams.redRT; simp [hcRf, htc0]
        unfold SlantedParams.rR at hrhi; rw [hRTt] at hrhi; simp at hrhi
        unfold SlantedParams.kA at hrhi
        have hst : p.kB - 1 = (p.kB - 2) + 1 := by omega
        rw [hst, rowIdx, htc0] at hrhi; simp at hrhi; omega
    · have hne : (p.kB - 2 == j₀) = false := by simp [show p.kB - 2 ≠ j₀ by omega]
      simp [setTrue, hne]
  by_cases hgt : p.rL < r
  · -- Case Y1: interior A vertex `p.rL < r < p.rR`
    obtain ⟨j₀, hj₀, hrj₀, htc0⟩ := exists_rowIdx_jump p.tc (p.kB - 1) r hlt_row
    have hj₀_pos : 0 < j₀ := by
      by_cases h0 : j₀ = 0
      · subst h0; simp [rowIdx] at hrj₀; omega
      · omega
    have hredLT : (p.mergeTop j₀).redLT = p.redLT := by
      unfold SlantedParams.redLT; dsimp only [SlantedParams.mergeTop]
      have hne : (0 == j₀) = false := by simp [show (0 : Nat) ≠ j₀ by omega]
      simp [setTrue, hne]
    have hredRT := hredRT_of j₀ hj₀ hrj₀ htc0
    exact yDelta_A_merge hs hrlo hrhi hj₀ htc0 hredLT hredRT
      (mergeTop_effTop_eq hs hrlo hrhi hj₀ hrj₀ htc0 hredLT hredRT) hw hred
  · -- Case Y2: `r = p.rL < p.rR`
    have hr_eq : r = p.rL := by omega
    subst hr_eq
    have heA_next : 0 < (spSlantedGrid p).mult (vertA p.rL) (vertA (p.rL + 1)) := by
      simp only [spSlantedGrid]
      rw [if_pos ((spSlantedEdge_AA p p.rL (p.rL + 1)).mpr ⟨⟨Nat.le_refl _, by omega⟩, ⟨by omega, by omega⟩, Or.inl rfl⟩)]; omega
    have heB0 : 0 < (spSlantedGrid p).mult (vertA p.rL) (vertB 0) := by
      simp only [spSlantedGrid]
      rw [if_pos ((spSlantedEdge_AB p p.rL 0).mpr ⟨⟨Nat.le_refl _, by omega⟩, by omega, p.effTop_zero.symm⟩)]; omega
    cases hcL : p.cL
    · -- `p.cL = false`: span of `A p.rL` must be ≤ 2 (else `A(rL+1), B 0, B 1, B 2` are 4 nbrs!)
      have hkB3 : 3 ≤ p.kB := by
        by_cases hk2 : p.kB = 2
        · have hkA2 : p.kA ≤ 2 := by
            unfold SlantedParams.kA; rw [hk2]; simp [rowIdx]; cases p.tc 0 <;> simp
          cases htc0 : p.tc 0
          · have hLT : p.redLT = true := by unfold SlantedParams.redLT; simp [hcL, htc0]
            have hrL1 : p.rL = 1 := by unfold SlantedParams.rL; rw [hLT]; rfl
            have hrRle : p.rR ≤ 1 := by unfold SlantedParams.rR; cases p.redRT <;> simp <;> omega
            omega
          · have hkA1 : p.kA = 1 := by unfold SlantedParams.kA; rw [hk2]; simp [rowIdx, htc0]
            have hrR0 : p.rR = 0 := by unfold SlantedParams.rR; cases p.redRT <;> simp <;> omega
            omega
        · omega
      have heff1 : p.effTop 1 = p.rL := by
        unfold SlantedParams.effTop SlantedParams.rL SlantedParams.redLT
        have hne1 : (1 == 0) = false := rfl
        have hne2 : (1 == p.kB - 1) = false := by simp; omega
        simp only [hne1, hne2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcL, Bool.not_false, Bool.true_and]
        cases htc0 : p.tc 0 <;> simp [rowIdx, htc0]
      have heB1 : 0 < (spSlantedGrid p).mult (vertA p.rL) (vertB 1) := by
        simp only [spSlantedGrid]
        rw [if_pos ((spSlantedEdge_AB p p.rL 1).mpr ⟨⟨Nat.le_refl _, by omega⟩, by omega, heff1.symm⟩)]; omega
      have htc1 : p.tc 1 = false := by
        cases h1 : p.tc 1
        · rfl
        · exfalso
          have hkB4 : 4 ≤ p.kB := by
            by_cases hk3 : p.kB = 3
            · have hkA_eq : p.kA = if p.tc 0 then 1 else 2 := by
                unfold SlantedParams.kA; rw [hk3]; simp [rowIdx, h1]; cases p.tc 0 <;> simp
              have hrL_eq : p.rL = if p.tc 0 then 0 else 1 := by
                unfold SlantedParams.rL SlantedParams.redLT; simp [hcL]; cases p.tc 0 <;> simp
              have hrR_le : p.rR ≤ p.kA - 1 := by unfold SlantedParams.rR; cases p.redRT <;> simp <;> omega
              cases h0 : p.tc 0 <;> simp [h0] at hkA_eq hrL_eq <;> omega
            · omega
          have heff2 : p.effTop 2 = p.rL := by
            unfold SlantedParams.effTop SlantedParams.rL SlantedParams.redLT
            have hne1 : (2 == 0) = false := rfl
            have hne2 : (2 == p.kB - 1) = false := by simp; omega
            simp only [hne1, hne2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcL, Bool.not_false, Bool.true_and]
            cases htc0 : p.tc 0 <;> simp [rowIdx, htc0, h1]
          have heB2 : 0 < (spSlantedGrid p).mult (vertA p.rL) (vertB 2) := by
            simp only [spSlantedGrid]
            rw [if_pos ((spSlantedEdge_AB p p.rL 2).mpr ⟨⟨Nat.le_refl _, by omega⟩, by omega, heff2.symm⟩)]; omega
          exact not_isWye_of_four_nbrs
            (by unfold vertA vertB; omega) (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
            (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertB; omega)
            heA_next heB0 heB1 heB2 hw
      have hrj1 : rowIdx p.tc 1 = p.rL := by
        unfold SlantedParams.rL SlantedParams.redLT; simp [hcL]
        cases h0 : p.tc 0 <;> simp [rowIdx, h0]
      have hredLT : (p.mergeTop 1).redLT = p.redLT := by
        unfold SlantedParams.redLT; dsimp only [SlantedParams.mergeTop]; simp [setTrue]
      have hredRT := hredRT_of 1 (by omega) hrj1 htc1
      exact yDelta_A_merge hs (Nat.le_refl _) hrhi (by omega) htc1 hredLT hredRT
        (mergeTop_effTop_eq hs (Nat.le_refl _) hrhi (by omega) hrj1 htc1 hredLT hredRT) hw hred
    · -- `p.cL = true`: `p.rL = 0`, `vertC 0` is a neighbor of `vertA 0`, so `p.tc 0 = false`!
      have hLT : p.redLT = false := by unfold SlantedParams.redLT; simp [hcL]
      have hrL0 : p.rL = 0 := by unfold SlantedParams.rL; rw [hLT]; rfl
      have htc0 : p.tc 0 = false := by
        cases h0 : p.tc 0
        · rfl
        · exfalso
          have hkB3 : 3 ≤ p.kB := by
            by_cases hk2 : p.kB = 2
            · have hkA1 : p.kA = 1 := by unfold SlantedParams.kA; rw [hk2]; simp [rowIdx, h0]
              have hrR0 : p.rR = 0 := by unfold SlantedParams.rR; cases p.redRT <;> simp <;> omega
              omega
            · omega
          have heff1 : p.effTop 1 = 0 := by
            unfold SlantedParams.effTop
            have hne1 : (1 == 0) = false := rfl
            have hne2 : (1 == p.kB - 1) = false := by simp; omega
            simp [hne1, hne2, rowIdx, h0]
          have heB1 : 0 < (spSlantedGrid p).mult (vertA p.rL) (vertB 1) := by
            simp only [spSlantedGrid]
            rw [if_pos ((spSlantedEdge_AB p p.rL 1).mpr ⟨⟨Nat.le_refl _, by omega⟩, by omega, by rw [heff1, hrL0]⟩)]; omega
          have heC0 : 0 < (spSlantedGrid p).mult (vertA p.rL) (vertC 0) := by
            have hsL0 : p.sL = 0 := by unfold SlantedParams.sL SlantedParams.redLB; simp [hcL]
            have hsR := p.sL_le_sR hs5
            simp only [spSlantedGrid]
            rw [if_pos ((spSlantedEdge_AC p p.rL 0).mpr ⟨⟨Nat.le_refl _, by omega⟩, ⟨by omega, by omega⟩, Or.inl ⟨hcL, hrL0, rfl⟩⟩)]; omega
          exact not_isWye_of_four_nbrs
            (by unfold vertA vertC; omega) (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
            (by unfold vertC vertB; omega) (by unfold vertC vertB; omega) (by unfold vertB; omega)
            heA_next heC0 heB0 heB1 hw
      have hrj0 : rowIdx p.tc 0 = p.rL := by rw [hrL0]; rfl
      have hredLT : (p.mergeTop 0).redLT = p.redLT := by
        unfold SlantedParams.redLT; dsimp only [SlantedParams.mergeTop]; simp [hcL]
      have hredRT := hredRT_of 0 (by omega) hrj0 htc0
      exact yDelta_A_merge hs (Nat.le_refl _) hrhi (by omega) htc0 hredLT hredRT
        (mergeTop_effTop_eq hs (Nat.le_refl _) hrhi (by omega) hrj0 htc0 hredLT hredRT) hw hred

/-- Helper: cast `CanReduceIn (G.applyYDelta v ...)` along `v = v'`. -/
private theorem canReduceIn_yDelta_cast {G : Multigraph} {v v' a b c m : Nat} (hv : v = v')
    (hw : G.IsWye v a b c) (h : CanReduceIn (G.applyYDelta v a b c hw) m) :
    CanReduceIn (G.applyYDelta v' a b c (hv ▸ hw)) m := by
  subst hv; exact h

/-- Y-Δ closure for any `vertA r` (covers Y0, Y1, Y2a, Y2b and right-mirror via `flipLR`). -/
private theorem spSlantedGrid_yDelta_A {p : SlantedParams} (hs : 6 ≤ p.score)
    {r a b c m : Nat} (hw : (spSlantedGrid p).IsWye (vertA r) a b c)
    (hred : CanReduceIn ((spSlantedGrid p).applyYDelta (vertA r) a b c hw) m) :
    (p.score = 6 ∧ 1 ≤ m) ∨
      ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have hs5 : 5 ≤ p.score := by omega
  have hr_mem : vertA r ∈ (spSlantedGrid p).verts :=
    (Multigraph.supported _ _ _ (show 0 < (spSlantedGrid p).mult (vertA r) a by have := hw.2.2.2.2.2.2.2.1; omega)).1
  rw [mem_spSlantedGrid_verts, spSlantedVert_A] at hr_mem
  by_cases hlt : r < p.rR
  · exact Or.inr (spSlantedGrid_yDelta_A_lt hs hr_mem.1 hlt hw hred)
  · have hreq : r = p.rR := by omega
    subst hreq
    by_cases hlr : p.rL < p.rR
    · -- Mirror to `r = p.flipLR.rL < p.flipLR.rR` via `spSlantedGrid_flipLRIso`!
      obtain ⟨hw2, hred2⟩ := canReduceIn_yDelta_of_iso (spSlantedGrid_flipLRIso p) hw hred
      have hkA2 : 2 ≤ p.kA := by unfold SlantedParams.rR at hlr; cases hRT : p.redRT <;> rw [hRT] at hlr <;> simp at hlr <;> omega
      have hmap : (spSlantedGrid_flipLRIso p).toFun (vertA p.rR) = vertA p.flipLR.rL := by
        change flipLRVert p (vertA p.rR) = vertA p.flipLR.rL
        rw [flipLRVert_A]
        congr 1
        unfold SlantedParams.rR SlantedParams.rL
        rw [p.flipLR_redLT]
        cases p.redRT <;> simp <;> omega
      have hrR_flip : p.flipLR.rL < p.flipLR.rR := by
        have hrR_le : p.rR ≤ p.kA - 1 := by unfold SlantedParams.rR; cases p.redRT <;> simp <;> omega
        have h1 : p.kA - 1 - p.rL = p.flipLR.rR := by
          unfold SlantedParams.rL SlantedParams.rR
          rw [p.flipLR_redRT, p.flipLR_kA]
          cases p.redLT <;> simp <;> omega
        have h2 : p.kA - 1 - p.rR = p.flipLR.rL := by
          unfold SlantedParams.rR SlantedParams.rL
          rw [p.flipLR_redLT]
          cases p.redRT <;> simp <;> omega
        omega
      have hred2' := canReduceIn_yDelta_cast hmap hw2 hred2
      have hres := spSlantedGrid_yDelta_A_lt (by rw [p.flipLR_score]; exact hs) (Nat.le_refl _) hrR_flip (hmap ▸ hw2) hred2'
      rw [p.flipLR_score] at hres
      exact Or.inr hres
    · -- **Case Y0**: `p.rL = p.rR`!
      have heqLR : p.rL = p.rR := by omega
      have heff_all : ∀ j < p.kB, p.effTop j = p.rR := fun j hj => by
        have := p.effTop_bounds hs5 hj; omega
      have heB : ∀ j < p.kB, 0 < (spSlantedGrid p).mult (vertA p.rR) (vertB j) := fun j hj => by
        simp only [spSlantedGrid]
        rw [if_pos ((spSlantedEdge_AB p p.rR j).mpr ⟨⟨by omega, Nat.le_refl _⟩, hj, (heff_all j hj).symm⟩)]; omega
      have hkB_le3 : p.kB ≤ 3 := by
        by_cases h4 : 4 ≤ p.kB
        · exfalso
          exact not_isWye_of_four_nbrs
            (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertB; omega)
            (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertB; omega)
            (heB 0 (by omega)) (heB 1 (by omega)) (heB 2 (by omega)) (heB 3 (by omega)) hw
        · omega
      have hkB_ge3 : 3 ≤ p.kB := by
        by_cases hk2 : p.kB = 2
        · exfalso
          have hkA2 : p.kA ≤ 2 := by unfold SlantedParams.kA; rw [hk2]; simp [rowIdx]; cases p.tc 0 <;> simp
          have hkC2 : p.kC ≤ 2 := by unfold SlantedParams.kC; rw [hk2]; simp [rowIdx]; cases p.bc 0 <;> simp
          have hcLt : p.cL = true := by unfold SlantedParams.score at hs; cases h1 : p.cL <;> cases h2 : p.cR <;> simp [h1, h2] at hs <;> first | rfl | omega
          have hcRt : p.cR = true := by unfold SlantedParams.score at hs; cases h1 : p.cL <;> cases h2 : p.cR <;> simp [h1, h2] at hs <;> first | rfl | omega
          have hkA_eq2 : p.kA = 2 := by unfold SlantedParams.score at hs; rw [hcLt, hcRt] at hs; simp at hs; omega
          have hLT : p.redLT = false := by unfold SlantedParams.redLT; simp [hcLt]
          have hRT : p.redRT = false := by unfold SlantedParams.redRT; simp [hcRt]
          unfold SlantedParams.rL SlantedParams.rR at heqLR; rw [hLT, hRT, hkA_eq2] at heqLR; simp at heqLR
        · have := p.hkB; omega
      have hkB3 : p.kB = 3 := by omega
      have hcLf : p.cL = false := by
        cases hcL : p.cL
        · rfl
        · exfalso
          have hLT : p.redLT = false := by unfold SlantedParams.redLT; simp [hcL]
          have hrL0 : p.rR = 0 := by unfold SlantedParams.rL at heqLR; rw [hLT] at heqLR; simp at heqLR; omega
          have hsL0 : p.sL = 0 := by unfold SlantedParams.sL SlantedParams.redLB; simp [hcL]
          have hsR := p.sL_le_sR hs5
          have heC0 : 0 < (spSlantedGrid p).mult (vertA p.rR) (vertC 0) := by
            simp only [spSlantedGrid]
            rw [if_pos ((spSlantedEdge_AC p p.rR 0).mpr ⟨⟨by omega, Nat.le_refl _⟩, ⟨by omega, by omega⟩, Or.inl ⟨hcL, hrL0, rfl⟩⟩)]; omega
          exact not_isWye_of_four_nbrs
            (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertB vertC; omega)
            (by unfold vertB; omega) (by unfold vertB vertC; omega) (by unfold vertB vertC; omega)
            (heB 0 (by omega)) (heB 1 (by omega)) (heB 2 (by omega)) heC0 hw
      have hcRf : p.cR = false := by
        cases hcR : p.cR
        · rfl
        · exfalso
          have hRT : p.redRT = false := by unfold SlantedParams.redRT; simp [hcR]
          have hrRk : p.rR = p.kA - 1 := by unfold SlantedParams.rR; rw [hRT]; rfl
          have hsRk : p.sR = p.kC - 1 := by unfold SlantedParams.sR SlantedParams.redRB; simp [hcR]
          have hsL := p.sL_le_sR hs5
          have heCR : 0 < (spSlantedGrid p).mult (vertA p.rR) (vertC (p.kC - 1)) := by
            simp only [spSlantedGrid]
            rw [if_pos ((spSlantedEdge_AC p p.rR (p.kC - 1)).mpr ⟨⟨by omega, Nat.le_refl _⟩, ⟨by omega, by omega⟩, Or.inr ⟨hcR, hrRk, rfl⟩⟩)]; omega
          exact not_isWye_of_four_nbrs
            (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertB vertC; omega)
            (by unfold vertB; omega) (by unfold vertB vertC; omega) (by unfold vertB vertC; omega)
            (heB 0 (by omega)) (heB 1 (by omega)) (heB 2 (by omega)) heCR hw
      have hkA_le3 : p.kA ≤ 3 := by
        unfold SlantedParams.kA; rw [hkB3]; simp [rowIdx]; cases p.tc 0 <;> cases p.tc 1 <;> simp
      have hkC_le3 : p.kC ≤ 3 := by
        unfold SlantedParams.kC; rw [hkB3]; simp [rowIdx]; cases p.bc 0 <;> cases p.bc 1 <;> simp
      have hscore6 : p.score = 6 := by
        unfold SlantedParams.score at hs ⊢; rw [hcLf, hcRf] at hs ⊢; simp at hs ⊢; omega
      have hkC3 : p.kC = 3 := by
        unfold SlantedParams.score at hscore6; rw [hcLf, hcRf] at hscore6; simp at hscore6; omega
      have hbc0 : p.bc 0 = false := by
        unfold SlantedParams.kC at hkC3; rw [hkB3] at hkC3; simp [rowIdx] at hkC3
        cases h0 : p.bc 0 <;> cases h1 : p.bc 1 <;> simp [h0, h1] at hkC3; rfl
      have hbc1 : p.bc 1 = false := by
        unfold SlantedParams.kC at hkC3; rw [hkB3] at hkC3; simp [rowIdx] at hkC3
        cases h0 : p.bc 0 <;> cases h1 : p.bc 1 <;> simp [h0, h1] at hkC3; rfl
      have hsL1 : p.sL = 1 := by unfold SlantedParams.sL SlantedParams.redLB; simp [hcLf, hbc0]
      have hsR1 : p.sR = 1 := by unfold SlantedParams.sR SlantedParams.redRB; rw [hkB3, hkC3]; simp [hcRf, hbc1]
      have heffB_all : ∀ j < 3, p.effBot j = 1 := fun j hj => by
        have := p.effBot_bounds hs5 (show j < p.kB by omega); omega
      -- In G', `{vertB 0, vertB 1, vertB 2, vertC 1}` is a K_4 clique!
      let G' := (spSlantedGrid p).applyYDelta (vertA p.rR) a b c hw
      have hB0B1 : 0 < G'.mult (vertB 0) (vertB 1) := by
        have h := mult_applyYDelta_tri hw (by unfold vertB; omega) (heB 0 (by omega)) (heB 1 (by omega))
        change 1 ≤ G'.mult (vertB 0) (vertB 1) at h; omega
      have hB0B2 : 0 < G'.mult (vertB 0) (vertB 2) := by
        have h := mult_applyYDelta_tri hw (by unfold vertB; omega) (heB 0 (by omega)) (heB 2 (by omega))
        change 1 ≤ G'.mult (vertB 0) (vertB 2) at h; omega
      have hB1B2 : 0 < G'.mult (vertB 1) (vertB 2) := by
        have h := mult_applyYDelta_tri hw (by unfold vertB; omega) (heB 1 (by omega)) (heB 2 (by omega))
        change 1 ≤ G'.mult (vertB 1) (vertB 2) at h; omega
      have hBC : ∀ j < 3, 0 < G'.mult (vertB j) (vertC 1) := fun j hj => by
        have hge := mult_applyYDelta_ge hw (x := vertB j) (y := vertC 1) (by unfold vertA vertB; omega) (by unfold vertA vertC; omega)
        change (spSlantedGrid p).mult (vertB j) (vertC 1) ≤ G'.mult (vertB j) (vertC 1) at hge
        have h0 : 0 < (spSlantedGrid p).mult (vertB j) (vertC 1) := by
          simp only [spSlantedGrid]
          rw [if_pos ((spSlantedEdge_BC p j 1).mpr ⟨by omega, ⟨by omega, by omega⟩, (heffB_all j hj).symm⟩)]; omega
        omega
      have hm1 : 1 ≤ m := by
        by_cases hm0 : m = 0
        · subst hm0
          exact absurd hred (not_canReduceIn_zero_of_clique4
            (v₀ := vertB 0) (v₁ := vertB 1) (v₂ := vertB 2) (v₃ := vertC 1)
            (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertB vertC; omega)
            (by unfold vertB; omega) (by unfold vertB vertC; omega) (by unfold vertB vertC; omega)
            hB0B1 hB0B2 (hBC 0 (by omega)) hB1B2 (hBC 1 (by omega)) (hBC 2 (by omega)))
        · omega
      exact Or.inl ⟨hscore6, hm1⟩

/-- **Lemma B2 (Y-Δ half)**: Every Y-Δ move on `spSlantedGrid p` (with `6 ≤ p.score`) either
    hits Case Y0 (`p.score = 6` and `1 ≤ m`) or yields a graph containing `spSlantedGrid p'`
    as a minor with `p.score ≤ p'.score + 1`. -/
theorem spSlantedGrid_yDelta_closure {p : SlantedParams} (hs : 6 ≤ p.score)
    {v a b c m : Nat} (hw : (spSlantedGrid p).IsWye v a b c)
    (hred : CanReduceIn ((spSlantedGrid p).applyYDelta v a b c hw) m) :
    (p.score = 6 ∧ 1 ≤ m) ∨
      ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have hs5 : 5 ≤ p.score := by omega
  have hv_mem : v ∈ (spSlantedGrid p).verts :=
    (Multigraph.supported _ _ _ (show 0 < (spSlantedGrid p).mult v a by have := hw.2.2.2.2.2.2.2.1; omega)).1
  obtain ⟨idx, hidx⟩ : ∃ idx, v = vertA idx ∨ v = vertB idx ∨ v = vertC idx :=
    ⟨v / 3, by have := div3_add_mod3 v; omega⟩
  rcases hidx with rfl | rfl | rfl
  · exact spSlantedGrid_yDelta_A hs hw hred
  · rw [mem_spSlantedGrid_verts, spSlantedVert_B] at hv_mem
    -- Subcase: `v = vertB 0`, `v = vertB (p.kB - 1)`, or interior `0 < idx < p.kB - 1`
    by_cases hj0 : idx = 0
    · subst hj0
      cases hcL : p.cL
      · exact Or.inr (yDelta_B0_drop hs (Or.inl hcL) hw hred)
      · cases htc0 : p.tc 0
        · cases hbc0 : p.bc 0
          · exact Or.inr (yDelta_B0_cap_both_false hs hcL htc0 hbc0 hw hred)
          · exact Or.inr (yDelta_B0_cap_mixed hs hcL htc0 hbc0 hw hred)
        · cases hbc0 : p.bc 0
          · -- Mirror top/bottom via `spSlantedGrid_flipTBIso`!
            obtain ⟨hw2, hred2⟩ := canReduceIn_yDelta_of_iso (spSlantedGrid_flipTBIso p) hw hred
            have hmap : (spSlantedGrid_flipTBIso p).toFun (vertB 0) = vertB 0 := flipTBVert_B 0
            have hred2' := canReduceIn_yDelta_cast hmap hw2 hred2
            have hres := yDelta_B0_cap_mixed (p := p.flipTB) (by rw [p.flipTB_score]; exact hs)
              hcL hbc0 htc0 (hmap ▸ hw2) hred2'
            rw [p.flipTB_score] at hres
            exact Or.inr hres
          · exact Or.inr (yDelta_B0_drop hs (Or.inr ⟨htc0, hbc0⟩) hw hred)
    · by_cases hjk : idx = p.kB - 1
      · subst hjk
        -- Mirror left/right via `spSlantedGrid_flipLRIso` to `vertB 0`!
        obtain ⟨hw2, hred2⟩ := canReduceIn_yDelta_of_iso (spSlantedGrid_flipLRIso p) hw hred
        have hmapB : (spSlantedGrid_flipLRIso p).toFun (vertB (p.kB - 1)) = vertB 0 := by
          change flipLRVert p (vertB (p.kB - 1)) = vertB 0
          rw [flipLRVert_B, show p.kB - 1 - (p.kB - 1) = 0 by omega]
        have hred2' := canReduceIn_yDelta_cast hmapB hw2 hred2
        have hsf : 6 ≤ p.flipLR.score := by rw [p.flipLR_score]; exact hs
        have hres : ∃ p' : SlantedParams, p.flipLR.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
          cases hcL' : p.flipLR.cL
          · exact yDelta_B0_drop hsf (Or.inl hcL') (hmapB ▸ hw2) hred2'
          · cases htc0' : p.flipLR.tc 0
            · cases hbc0' : p.flipLR.bc 0
              · exact yDelta_B0_cap_both_false hsf hcL' htc0' hbc0' (hmapB ▸ hw2) hred2'
              · exact yDelta_B0_cap_mixed hsf hcL' htc0' hbc0' (hmapB ▸ hw2) hred2'
            · cases hbc0' : p.flipLR.bc 0
              · obtain ⟨hw3, hred3⟩ := canReduceIn_yDelta_of_iso (spSlantedGrid_flipTBIso p.flipLR) (hmapB ▸ hw2) hred2'
                have hmap3 : (spSlantedGrid_flipTBIso p.flipLR).toFun (vertB 0) = vertB 0 := flipTBVert_B 0
                have hred3' := canReduceIn_yDelta_cast hmap3 hw3 hred3
                have h3 := yDelta_B0_cap_mixed (p := p.flipLR.flipTB) (by rw [p.flipLR.flipTB_score]; exact hsf)
                  hcL' hbc0' htc0' (hmap3 ▸ hw3) hred3'
                rw [p.flipLR.flipTB_score] at h3; exact h3
              · exact yDelta_B0_drop hsf (Or.inr ⟨htc0', hbc0'⟩) (hmapB ▸ hw2) hred2'
        rw [p.flipLR_score] at hres
        exact Or.inr hres
      · -- Interior `B` vertex `0 < idx < p.kB - 1` has 4 distinct neighbors!
        exfalso
        have heL : 0 < (spSlantedGrid p).mult (vertB idx) (vertB (idx - 1)) := by
          simp only [spSlantedGrid]
          rw [if_pos ((spSlantedEdge_BB p idx (idx - 1)).mpr ⟨hv_mem, by omega, Or.inr (by omega)⟩)]; omega
        have heR : 0 < (spSlantedGrid p).mult (vertB idx) (vertB (idx + 1)) := by
          simp only [spSlantedGrid]
          rw [if_pos ((spSlantedEdge_BB p idx (idx + 1)).mpr ⟨hv_mem, by omega, Or.inl rfl⟩)]; omega
        have heT : 0 < (spSlantedGrid p).mult (vertB idx) (vertA (p.effTop idx)) := by
          simp only [spSlantedGrid]
          rw [spSlantedEdge_symm, if_pos ((spSlantedEdge_AB p (p.effTop idx) idx).mpr ⟨p.effTop_bounds hs5 hv_mem, hv_mem, rfl⟩)]; omega
        have heB' : 0 < (spSlantedGrid p).mult (vertB idx) (vertC (p.effBot idx)) := by
          simp only [spSlantedGrid]
          rw [if_pos ((spSlantedEdge_BC p idx (p.effBot idx)).mpr ⟨hv_mem, p.effBot_bounds hs5 hv_mem, rfl⟩)]; omega
        exact not_isWye_of_four_nbrs
          (by unfold vertB; omega) (by unfold vertB vertA; omega) (by unfold vertB vertC; omega)
          (by unfold vertB vertA; omega) (by unfold vertB vertC; omega) (by unfold vertA vertC; omega)
          heL heR heT heB' hw
  · -- `v = vertC idx`: mirror top/bottom via `spSlantedGrid_flipTBIso`!
    obtain ⟨hw2, hred2⟩ := canReduceIn_yDelta_of_iso (spSlantedGrid_flipTBIso p) hw hred
    have hmap : (spSlantedGrid_flipTBIso p).toFun (vertC idx) = vertA idx := flipTBVert_C idx
    have hred2' := canReduceIn_yDelta_cast hmap hw2 hred2
    have hres := spSlantedGrid_yDelta_A (by rw [p.flipTB_score]; exact hs) (hmap ▸ hw2) hred2'
    rw [p.flipTB_score] at hres
    exact hres

/-- Helper: cast `CanReduceIn (G.applyDeltaY a b c w ht)` along `a = a'`, `b = b'`, `c = c'`. -/
private theorem canReduceIn_deltaY_cast {G : Multigraph} {a a' b b' c c' w m : Nat}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (ht : G.IsTriangle a b c) (h : CanReduceIn (G.applyDeltaY a b c w ht) m) :
    ∃ ht' : G.IsTriangle a' b' c', CanReduceIn (G.applyDeltaY a' b' c' w ht') m := by
  subst ha; subst hb; subst hc; exact ⟨ht, h⟩

/-- **Case D2 (Left cap triangle)**: `DeltaY(A 0, B j, C 0)` when `p.cL = true`.
    Contract `(B j, w)` into `B j`, embed `cornerGrid p' false false p.redRT p.redRB` via `id`,
    and apply `canReduceIn_cornerGrid_iff_sp`! -/
private theorem deltaY_cap_left {p : SlantedParams} (hs : 6 ≤ p.score) (hcL : p.cL = true)
    {j w m : Nat} (hj : j < p.kB) (hw : w ∉ (spSlantedGrid p).verts)
    (ht : (spSlantedGrid p).IsTriangle (vertA 0) (vertB j) (vertC 0))
    (hred : CanReduceIn ((spSlantedGrid p).applyDeltaY (vertA 0) (vertB j) (vertC 0) w ht) m) :
    ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have hs5 : 5 ≤ p.score := by omega
  let p' : SlantedParams := ⟨p.kB, p.hkB, p.tc, p.bc, false, p.cR⟩
  have hscore' : p.score ≤ p'.score + 1 := by
    have hkA' : p'.kA = p.kA := rfl
    have hkC' : p'.kC = p.kC := rfl
    unfold SlantedParams.score; rw [hkA', hkC', hcL]; dsimp only [p']; simp; omega
  refine ⟨p', hscore', ?_⟩
  have hs5' : 5 ≤ p'.score := by omega
  have hrLT : p.redLT = false := by unfold SlantedParams.redLT; simp [hcL]
  have hrLB : p.redLB = false := by unfold SlantedParams.redLB; simp [hcL]
  have hrL0 : p.rL = 0 := by unfold SlantedParams.rL; rw [hrLT]; rfl
  have hsL0 : p.sL = 0 := by unfold SlantedParams.sL; rw [hrLB]; rfl
  have hrRT' : p'.redRT = p.redRT := rfl
  have hrRB' : p'.redRB = p.redRB := rfl
  let G' := (spSlantedGrid p).applyDeltaY (vertA 0) (vertB j) (vertC 0) w ht
  let Gc := contractIf G' (vertB j) w
  have hGc : CanReduceIn Gc m := canReduceIn_of_contractIf hred
  have hne_Bw : vertB j ≠ w := fun h => hw (h ▸ (mem_spSlantedGrid_verts p (vertB j)).mpr ((spSlantedVert_B p j).mpr hj))
  have hne_Aw : vertA 0 ≠ w := fun h => hw (h ▸ (mem_spSlantedGrid_verts p (vertA 0)).mpr
    ((spSlantedVert_A p 0).mpr ⟨by omega, by have := p.rL_le_rR hs5; omega⟩))
  have hne_Cw : vertC 0 ≠ w := fun h => hw (h ▸ (mem_spSlantedGrid_verts p (vertC 0)).mpr
    ((spSlantedVert_C p 0).mpr ⟨by omega, by have := p.sL_le_sR hs5; omega⟩))
  have hBw : 0 < G'.mult (vertB j) w := by
    rw [G'.symm]; have h := mult_applyDeltaY_star ht (x := vertB j) (w := w) (Or.inr (Or.inl rfl))
    change 1 ≤ G'.mult w (vertB j) at h; omega
  have hAw : 0 < G'.mult w (vertA 0) := by
    have h := mult_applyDeltaY_star ht (x := vertA 0) (w := w) (Or.inl rfl)
    change 1 ≤ G'.mult w (vertA 0) at h; omega
  have hCw : 0 < G'.mult w (vertC 0) := by
    have h := mult_applyDeltaY_star ht (x := vertC 0) (w := w) (Or.inr (Or.inr rfl))
    change 1 ≤ G'.mult w (vertC 0) at h; omega
  have hAB_Gc : 1 ≤ Gc.mult (vertA 0) (vertB j) := by
    rw [Gc.symm]
    have hm := mult_contractIf_merge (G := G') (u := vertB j) (v := w) hne_Bw hBw
      (z := vertA 0) (by unfold vertB vertA; omega) hne_Aw
    change G'.mult (vertB j) (vertA 0) + G'.mult w (vertA 0) ≤ Gc.mult (vertB j) (vertA 0) at hm
    omega
  have hBC_Gc : 1 ≤ Gc.mult (vertB j) (vertC 0) := by
    have hm := mult_contractIf_merge (G := G') (u := vertB j) (v := w) hne_Bw hBw
      (z := vertC 0) (by unfold vertB vertC; omega) hne_Cw
    change G'.mult (vertB j) (vertC 0) + G'.mult w (vertC 0) ≤ Gc.mult (vertB j) (vertC 0) at hm
    omega
  have emb : SubgraphEmb (cornerGrid p' false false p.redRT p.redRB) Gc := {
    f := id
    g := id
    left_inv := fun _ _ => rfl
    map_mem := fun x hx => by
      rw [mem_cornerGrid_verts] at hx
      have hxin : x ∈ (spSlantedGrid p).verts := by
        rw [mem_spSlantedGrid_verts]
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] at hx ⊢
        · rw [cornerVert_A] at hx; rw [spSlantedVert_A]
          unfold SlantedParams.rR; rw [hrL0]
          exact ⟨Nat.zero_le _, hx.2⟩
        · rw [cornerVert_B] at hx; rw [spSlantedVert_B]; exact hx
        · rw [cornerVert_C] at hx; rw [spSlantedVert_C]
          unfold SlantedParams.sR; rw [hsL0]
          exact ⟨Nat.zero_le _, hx.2⟩
      have hxw : x ≠ w := fun h => hw (h ▸ hxin)
      exact mem_verts_contractIf ((mem_applyDeltaY_verts ht).mpr (Or.inr hxin)) hxw
    map_le := fun x _ y _ => by
      simp only [cornerGrid, id]
      cases he : cornerEdge p' false false p.redRT p.redRB x y
      · simp
      · simp only [↓reduceIte]
        have hkeep : ∀ u v, spSlantedEdge p u v = true →
            ¬((u = vertA 0 ∨ u = vertB j ∨ u = vertC 0) ∧ (v = vertA 0 ∨ v = vertB j ∨ v = vertC 0)) →
            1 ≤ Gc.mult u v := fun u v huv hnot => by
          have hu_in : u ∈ (spSlantedGrid p).verts := ((spSlantedGrid p).supported u v (by simp [spSlantedGrid, huv])).1
          have hv_in : v ∈ (spSlantedGrid p).verts := ((spSlantedGrid p).supported u v (by simp [spSlantedGrid, huv])).2
          have huw : u ≠ w := fun h => hw (h ▸ hu_in)
          have hvw : v ≠ w := fun h => hw (h ▸ hv_in)
          have hge1 := mult_applyDeltaY_ge ht (w := w) hnot
          change (spSlantedGrid p).mult u v ≤ G'.mult u v at hge1
          have hge2 := mult_contractIf_ge (G := G') (u := vertB j) (v := w) huw hvw
          change G'.mult u v ≤ Gc.mult u v at hge2
          simp only [spSlantedGrid, huv, ↓reduceIte] at hge1; omega
        have heffT : ∀ k < p.kB, cornerEffTop p' false p.redRT k = p.effTop k := fun k _ => by
          unfold cornerEffTop SlantedParams.effTop; rw [hrLT]; rfl
        have heffB : ∀ k < p.kB, cornerEffBot p' false p.redRB k = p.effBot k := fun k _ => by
          unfold cornerEffBot SlantedParams.effBot; rw [hrLB]; rfl
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rcases hy3 with hy3 | hy3 | hy3 <;> rw [hx3, hy3] at he ⊢
        · rw [cornerEdge_AA] at he
          exact hkeep _ _ ((spSlantedEdge_AA p _ _).mpr ⟨⟨by omega, he.1.2⟩, ⟨by omega, he.2.1.2⟩, he.2.2⟩)
            (by unfold vertA vertB vertC; omega)
        · rw [cornerEdge_AB] at he
          by_cases hAB0 : x / 3 = 0 ∧ y / 3 = j
          · rw [hAB0.1, hAB0.2]; exact hAB_Gc
          · exact hkeep _ _ ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, he.1.2⟩, he.2.1, by rw [← heffT _ he.2.1]; exact he.2.2⟩)
              (by unfold vertA vertB vertC; omega)
        · rw [cornerEdge_AC] at he
          rcases he.2.2 with ⟨hcLf, _, _⟩ | ⟨hcR, hxR, hyR⟩
          · simp [p'] at hcLf
          · exact hkeep _ _ ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, he.1.2⟩, ⟨by omega, he.2.1.2⟩, Or.inr ⟨hcR, hxR, hyR⟩⟩)
              (by
                intro h
                have h1 : x / 3 = 0 := by unfold vertA vertB vertC at h; omega
                have h2 : y / 3 = 0 := by unfold vertA vertB vertC at h; omega
                have hkA' : p'.kA = p.kA := rfl
                have hkC' : p'.kC = p.kC := rfl
                have hkA1 : p.kA = 1 := by have := p.kA_pos; omega
                have hkC1 : p.kC = 1 := by have := p.kC_pos; omega
                unfold SlantedParams.score at hs; rw [hcL, hcR] at hs; simp at hs; omega)
        · rw [cornerEdge_symm, cornerEdge_AB] at he
          by_cases hBA0 : y / 3 = 0 ∧ x / 3 = j
          · rw [hBA0.1, hBA0.2, Gc.symm]; exact hAB_Gc
          · exact hkeep _ _ (by rw [spSlantedEdge_symm]; exact (spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, he.1.2⟩, he.2.1, by rw [← heffT _ he.2.1]; exact he.2.2⟩)
              (by unfold vertA vertB vertC; omega)
        · rw [cornerEdge_BB] at he
          exact hkeep _ _ ((spSlantedEdge_BB p _ _).mpr he)
            (by unfold vertA vertB vertC; omega)
        · rw [cornerEdge_BC] at he
          by_cases hBC0 : x / 3 = j ∧ y / 3 = 0
          · rw [hBC0.1, hBC0.2]; exact hBC_Gc
          · exact hkeep _ _ ((spSlantedEdge_BC p _ _).mpr ⟨he.1, ⟨by omega, he.2.1.2⟩, by rw [← heffB _ he.1]; exact he.2.2⟩)
              (by unfold vertA vertB vertC; omega)
        · rw [cornerEdge_symm, cornerEdge_AC] at he
          rcases he.2.2 with ⟨hcLf, _, _⟩ | ⟨hcR, hyR, hxR⟩
          · simp [p'] at hcLf
          · exact hkeep _ _ (by rw [spSlantedEdge_symm]; exact (spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, he.1.2⟩, ⟨by omega, he.2.1.2⟩, Or.inr ⟨hcR, hyR, hxR⟩⟩)
              (by
                intro h
                have h1 : x / 3 = 0 := by unfold vertA vertB vertC at h; omega
                have h2 : y / 3 = 0 := by unfold vertA vertB vertC at h; omega
                have hkA' : p'.kA = p.kA := rfl
                have hkC' : p'.kC = p.kC := rfl
                have hkA1 : p.kA = 1 := by have := p.kA_pos; omega
                have hkC1 : p.kC = 1 := by have := p.kC_pos; omega
                unfold SlantedParams.score at hs; rw [hcL, hcR] at hs; simp at hs; omega)
        · rw [cornerEdge_symm, cornerEdge_BC] at he
          by_cases hCB0 : y / 3 = j ∧ x / 3 = 0
          · rw [hCB0.1, hCB0.2, Gc.symm]; exact hBC_Gc
          · exact hkeep _ _ (by rw [spSlantedEdge_symm]; exact (spSlantedEdge_BC p _ _).mpr ⟨he.1, ⟨by omega, he.2.1.2⟩, by rw [← heffB _ he.1]; exact he.2.2⟩)
              (by unfold vertA vertB vertC; omega)
        · rw [cornerEdge_CC] at he
          exact hkeep _ _ ((spSlantedEdge_CC p _ _).mpr ⟨⟨by omega, he.1.2⟩, ⟨by omega, he.2.1.2⟩, he.2.2⟩)
            (by unfold vertA vertB vertC; omega)
  }
  have hcor := canReduceIn_of_subgraphEmb emb hGc
  exact (canReduceIn_cornerGrid_iff_sp hs5' (by simp) (by simp) (fun h => h) (fun h => h)).mp hcor

/-- Helper: `spSlantedEdge` is irreflexive (no self-loops). -/
private theorem spSlantedEdge_irrefl (p : SlantedParams) (u : Nat) : spSlantedEdge p u u = false := by
  have hu3 : u = vertA (u / 3) ∨ u = vertB (u / 3) ∨ u = vertC (u / 3) := by have := div3_add_mod3 u; omega
  rcases hu3 with h | h | h <;> rw [h]
  · cases hc : spSlantedEdge p (vertA (u / 3)) (vertA (u / 3))
    · rfl
    · rw [spSlantedEdge_AA] at hc; omega
  · cases hc : spSlantedEdge p (vertB (u / 3)) (vertB (u / 3))
    · rfl
    · rw [spSlantedEdge_BB] at hc; omega
  · cases hc : spSlantedEdge p (vertC (u / 3)) (vertC (u / 3))
    · rfl
    · rw [spSlantedEdge_CC] at hc; omega

/-- **Case D1b-left (SP corner triangle)**: `DeltaY(A 1, B 0, B 1)` when `p.redLT = true`
    (so `p.cL = false, p.tc 0 = false, 3 ≤ p.kB`).
    Contract `(w, B 0)` into `w`, then `(A 1, w)` into `A 1`, and embed `spSlantedGrid (p.dropLeft hkB3 true)`! -/
private theorem deltaY_sp_tri_left {p : SlantedParams} (hs : 6 ≤ p.score) (hkB3 : 3 ≤ p.kB)
    (hLT : p.redLT = true) {w m : Nat} (hw : w ∉ (spSlantedGrid p).verts)
    (ht : (spSlantedGrid p).IsTriangle (vertA 1) (vertB 0) (vertB 1))
    (hred : CanReduceIn ((spSlantedGrid p).applyDeltaY (vertA 1) (vertB 0) (vertB 1) w ht) m) :
    ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have hs5 : 5 ≤ p.score := by omega
  have hLT' := hLT; unfold SlantedParams.redLT at hLT'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLT'
  have hcL : p.cL = false := hLT'.1
  have htc0 : p.tc 0 = false := hLT'.2
  let p' := p.dropLeft hkB3 true
  have hkA' : p'.kA + 1 = p.kA := by
    have h := p.dropLeft_kA hkB3 true; rw [htc0] at h; simp at h; omega
  have hkC' : p'.kC + (if p.bc 0 then 0 else 1) = p.kC := by
    have h := p.dropLeft_kC hkB3 true; omega
  have hscore' : p.score ≤ p'.score + 1 := by
    have hcL' : p'.cL = true := rfl
    have hcR' : p'.cR = p.cR := rfl
    unfold SlantedParams.score; rw [hcL, hcL', hcR']; simp; cases h : p.bc 0 <;> simp [h] at hkC' <;> omega
  refine ⟨p', hscore', ?_⟩
  have hs5' : 5 ≤ p'.score := by omega
  have hrL1 : p.rL = 1 := by unfold SlantedParams.rL; rw [hLT]; rfl
  have hsL_eq : p.sL = if p.bc 0 then 0 else 1 := by
    unfold SlantedParams.sL SlantedParams.redLB; rw [hcL]; cases p.bc 0 <;> simp
  have hkC_sL : p'.kC + p.sL = p.kC := by omega
  have hrLT' : p'.redLT = false := rfl
  have hrLB' : p'.redLB = false := rfl
  have hrRT' : p'.redRT = p.redRT := by
    unfold SlantedParams.redRT; dsimp only [p', SlantedParams.dropLeft]
    rw [show p.kB - 1 - 2 + 1 = p.kB - 2 by omega]
  have hrRB' : p'.redRB = p.redRB := by
    unfold SlantedParams.redRB; dsimp only [p', SlantedParams.dropLeft]
    rw [show p.kB - 1 - 2 + 1 = p.kB - 2 by omega]
  have hrL' : p'.rL = 0 := by unfold SlantedParams.rL; rw [hrLT']; rfl
  have hsL' : p'.sL = 0 := by unfold SlantedParams.sL; rw [hrLB']; rfl
  have hrR' : p'.rR + 1 = p.rR := by
    have := p'.kA_pos; unfold SlantedParams.rR; rw [hrRT']
    cases hRT : p.redRT <;> simp
    · omega
    · have hpA2 : 2 ≤ p'.kA := by
        have := hrRT' ▸ hRT; unfold SlantedParams.redRT at this
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        unfold SlantedParams.kA; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
        rw [hst, rowIdx, this.2]; simp
      omega
  have hsR' : p'.sR + p.sL = p.sR := by
    have := p'.kC_pos; unfold SlantedParams.sR; rw [hrRB']
    cases hRB : p.redRB <;> simp
    · omega
    · have hpC2 : 2 ≤ p'.kC := by
        have := hrRB' ▸ hRB; unfold SlantedParams.redRB at this
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        unfold SlantedParams.kC; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
        rw [hst, rowIdx, this.2]; simp
      omega
  have heffT' : ∀ j < p'.kB, p'.effTop j + 1 = p.effTop (j + 1) := by
    intro j hj; unfold SlantedParams.effTop; rw [hrLT', hrRT']
    have hne0 : (j + 1 == 0) = false := by simp
    have hkeq : p'.kB - 1 = p.kB - 2 := by dsimp [p', SlantedParams.dropLeft]; omega
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hne0, Bool.false_and]
    by_cases hjl : j = p'.kB - 1
    · have hj1 : j + 1 = p.kB - 1 := by omega
      rw [hj1]; simp only [hjl, beq_self_eq_true, Bool.true_and]
      cases hRT : p.redRT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsh := rowIdx_shift1 p.tc j; rw [htc0] at hsh; simp at hsh
        change rowIdx p'.tc j + 1 = rowIdx p.tc (j + 1) at hsh; rw [← hjl, ← hj1]; exact hsh
      · simp only [↓reduceIte]
        have hpA2 : 2 ≤ p'.kA := by
          have := hrRT' ▸ hRT; unfold SlantedParams.redRT at this
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          unfold SlantedParams.kA; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
          rw [hst, rowIdx, this.2]; simp
        omega
    · have hne1 : (j == p'.kB - 1) = false := by simp [hjl]
      have hne2 : (j + 1 == p.kB - 1) = false := by simp [show j + 1 ≠ p.kB - 1 by omega]
      simp only [hne1, hne2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hsh := rowIdx_shift1 p.tc j; rw [htc0] at hsh; simp at hsh; exact hsh
  have heffB' : ∀ j < p'.kB, p'.effBot j + p.sL = p.effBot (j + 1) := by
    intro j hj; unfold SlantedParams.effBot; rw [hrLB', hrRB']
    have hne0 : (j + 1 == 0) = false := by simp
    have hkeq : p'.kB - 1 = p.kB - 2 := by dsimp [p', SlantedParams.dropLeft]; omega
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hne0, Bool.false_and]
    by_cases hjl : j = p'.kB - 1
    · have hj1 : j + 1 = p.kB - 1 := by omega
      rw [hj1]; simp only [hjl, beq_self_eq_true, Bool.true_and]
      cases hRB : p.redRB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsh := rowIdx_shift1 p.bc j
        change rowIdx p'.bc j + (if p.bc 0 then 0 else 1) = rowIdx p.bc (j + 1) at hsh
        rw [← hjl, ← hj1]; omega
      · simp only [↓reduceIte]
        have hpC2 : 2 ≤ p'.kC := by
          have := hrRB' ▸ hRB; unfold SlantedParams.redRB at this
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          unfold SlantedParams.kC; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
          rw [hst, rowIdx, this.2]; simp
        omega
    · have hne1 : (j == p'.kB - 1) = false := by simp [hjl]
      have hne2 : (j + 1 == p.kB - 1) = false := by simp [show j + 1 ≠ p.kB - 1 by omega]
      simp only [hne1, hne2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hsh := rowIdx_shift1 p.bc j
      change rowIdx p'.bc j + (if p.bc 0 then 0 else 1) = rowIdx p.bc (j + 1) at hsh; omega
  let G' := (spSlantedGrid p).applyDeltaY (vertA 1) (vertB 0) (vertB 1) w ht
  let G1 := contractIf G' w (vertB 0)
  let G2 := contractIf G1 (vertA 1) w
  have hG2 : CanReduceIn G2 m := canReduceIn_of_contractIf (canReduceIn_of_contractIf hred)
  have hwB0 : w ≠ vertB 0 := fun h => hw (h ▸ (mem_spSlantedGrid_verts p (vertB 0)).mpr ((spSlantedVert_B p 0).mpr (by omega)))
  have hwB1 : w ≠ vertB 1 := fun h => hw (h ▸ (mem_spSlantedGrid_verts p (vertB 1)).mpr ((spSlantedVert_B p 1).mpr (by omega)))
  have hwA1 : w ≠ vertA 1 := fun h => hw (h ▸ (mem_spSlantedGrid_verts p (vertA 1)).mpr
    ((spSlantedVert_A p 1).mpr ⟨by omega, by have := p.rL_le_rR hs5; omega⟩))
  have hwCsL : w ≠ vertC p.sL := fun h => hw (h ▸ (mem_spSlantedGrid_verts p (vertC p.sL)).mpr
    ((spSlantedVert_C p p.sL).mpr ⟨Nat.le_refl _, p.sL_le_sR hs5⟩))
  have he_wB0 : 0 < G'.mult w (vertB 0) := by
    have h := mult_applyDeltaY_star ht (x := vertB 0) (w := w) (Or.inr (Or.inl rfl))
    change 1 ≤ G'.mult w (vertB 0) at h; omega
  have he_wA1_G1 : 0 < G1.mult (vertA 1) w := by
    have h0 : 0 < G'.mult (vertA 1) w := by
      rw [G'.symm]; have h := mult_applyDeltaY_star ht (x := vertA 1) (w := w) (Or.inl rfl)
      change 1 ≤ G'.mult w (vertA 1) at h; omega
    have hge := mult_contractIf_ge (G := G') (u := w) (v := vertB 0) (x := vertA 1) (y := w)
      (by unfold vertA vertB; omega) hwB0
    change G'.mult (vertA 1) w ≤ G1.mult (vertA 1) w at hge; omega
  have he_A1B1_G2 : 1 ≤ G2.mult (vertA 1) (vertB 1) := by
    have h0 : 0 < G'.mult w (vertB 1) := by
      have h := mult_applyDeltaY_star ht (x := vertB 1) (w := w) (Or.inr (Or.inr rfl))
      change 1 ≤ G'.mult w (vertB 1) at h; omega
    have hge1 := mult_contractIf_ge (G := G') (u := w) (v := vertB 0) (x := w) (y := vertB 1)
      hwB0 (by unfold vertB; omega)
    change G'.mult w (vertB 1) ≤ G1.mult w (vertB 1) at hge1
    have hm := mult_contractIf_merge (G := G1) (u := vertA 1) (v := w) hwA1.symm he_wA1_G1
      (z := vertB 1) (by unfold vertA vertB; omega) hwB1.symm
    change G1.mult (vertA 1) (vertB 1) + G1.mult w (vertB 1) ≤ G2.mult (vertA 1) (vertB 1) at hm
    omega
  have he_A1CsL_G2 : 1 ≤ G2.mult (vertA 1) (vertC p.sL) := by
    have h0 : 0 < (spSlantedGrid p).mult (vertB 0) (vertC p.sL) := by
      simp only [spSlantedGrid]
      rw [if_pos ((spSlantedEdge_BC p 0 p.sL).mpr ⟨by omega, ⟨Nat.le_refl _, p.sL_le_sR hs5⟩, p.effBot_zero.symm⟩)]; omega
    have hge0 := mult_applyDeltaY_ge ht (x := vertB 0) (y := vertC p.sL) (w := w)
      (by unfold vertA vertB vertC; omega)
    change (spSlantedGrid p).mult (vertB 0) (vertC p.sL) ≤ G'.mult (vertB 0) (vertC p.sL) at hge0
    have hm1 := mult_contractIf_merge (G := G') (u := w) (v := vertB 0) hwB0 he_wB0
      (z := vertC p.sL) hwCsL.symm (by unfold vertB vertC; omega)
    change G'.mult w (vertC p.sL) + G'.mult (vertB 0) (vertC p.sL) ≤ G1.mult w (vertC p.sL) at hm1
    have hm2 := mult_contractIf_merge (G := G1) (u := vertA 1) (v := w) hwA1.symm he_wA1_G1
      (z := vertC p.sL) (by unfold vertA vertC; omega) hwCsL.symm
    change G1.mult (vertA 1) (vertC p.sL) + G1.mult w (vertC p.sL) ≤ G2.mult (vertA 1) (vertC p.sL) at hm2
    omega
  let f : Nat → Nat := fun v =>
    if v % 3 == 0 then vertA (v / 3 + 1)
    else if v % 3 == 1 then vertB (v / 3 + 1)
    else vertC (v / 3 + p.sL)
  let g : Nat → Nat := fun v =>
    if v % 3 == 0 then vertA (v / 3 - 1)
    else if v % 3 == 1 then vertB (v / 3 - 1)
    else vertC (v / 3 - p.sL)
  have hfA : ∀ t, f (vertA t) = vertA (t + 1) := fun t => by
    dsimp only [f]; unfold vertA
    have hm : (3 * t) % 3 = 0 := by omega
    have hd : (3 * t) / 3 = t := by omega
    simp [hm, hd]
  have hfB : ∀ j, f (vertB j) = vertB (j + 1) := fun j => by
    dsimp only [f]; unfold vertB
    have hm : (3 * j + 1) % 3 = 1 := by omega
    have hd : (3 * j + 1) / 3 = j := by omega
    simp [hm, hd]
  have hfC : ∀ s, f (vertC s) = vertC (s + p.sL) := fun s => by
    dsimp only [f]; unfold vertC
    have hm : (3 * s + 2) % 3 = 2 := by omega
    have hd : (3 * s + 2) / 3 = s := by omega
    simp [hm, hd]
  have emb : SubgraphEmb (spSlantedGrid p') G2 := {
    f := f
    g := g
    left_inv := fun x _ => by
      have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
      rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
      · rw [hfA]; dsimp only [g]; unfold vertA
        have hm : (3 * (x / 3 + 1)) % 3 = 0 := by omega
        have hd : (3 * (x / 3 + 1)) / 3 = x / 3 + 1 := by omega
        simp [hm, hd]
      · rw [hfB]; dsimp only [g]; unfold vertB
        have hm : (3 * (x / 3 + 1) + 1) % 3 = 1 := by omega
        have hd : (3 * (x / 3 + 1) + 1) / 3 = x / 3 + 1 := by omega
        simp [hm, hd]
      · rw [hfC]; dsimp only [g]; unfold vertC
        have hm : (3 * (x / 3 + p.sL) + 2) % 3 = 2 := by omega
        have hd : (3 * (x / 3 + p.sL) + 2) / 3 = x / 3 + p.sL := by omega
        simp [hm, hd]
    map_mem := fun x hx => by
      rw [mem_spSlantedGrid_verts] at hx
      have hfx : f x ∈ (spSlantedGrid p).verts := by
        rw [mem_spSlantedGrid_verts]
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] at hx ⊢
        · rw [spSlantedVert_A] at hx; rw [hfA, spSlantedVert_A]; omega
        · rw [spSlantedVert_B] at hx; rw [hfB, spSlantedVert_B]; dsimp [p', SlantedParams.dropLeft] at hx; omega
        · rw [spSlantedVert_C] at hx; rw [hfC, spSlantedVert_C]; omega
      have hneB0 : f x ≠ vertB 0 := by
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
        · rw [hfA]; unfold vertA vertB; omega
        · rw [hfB]; unfold vertB; omega
        · rw [hfC]; unfold vertC vertB; omega
      have hnew : f x ≠ w := fun h => hw (h ▸ hfx)
      exact mem_verts_contractIf (mem_verts_contractIf ((mem_applyDeltaY_verts ht).mpr (Or.inr hfx)) hneB0) hnew
    map_le := fun x _ y _ => by
      simp only [spSlantedGrid]
      cases he : spSlantedEdge p' x y
      · simp
      · simp only [↓reduceIte]
        have hkeep : ∀ u v, spSlantedEdge p u v = true →
            u ≠ vertB 0 → v ≠ vertB 0 →
            ¬((u = vertA 1 ∧ v = vertB 1) ∨ (u = vertB 1 ∧ v = vertA 1)) →
            1 ≤ G2.mult u v := fun u v huv huB0 hvB0 hAB1 => by
          have hu_in : u ∈ (spSlantedGrid p).verts := ((spSlantedGrid p).supported u v (by simp [spSlantedGrid, huv])).1
          have hv_in : v ∈ (spSlantedGrid p).verts := ((spSlantedGrid p).supported u v (by simp [spSlantedGrid, huv])).2
          have huw : u ≠ w := fun h => hw (h ▸ hu_in)
          have hvw : v ≠ w := fun h => hw (h ▸ hv_in)
          have hne_uv : u ≠ v := by
            intro heq; subst heq
            exact absurd huv (by rw [spSlantedEdge_irrefl]; simp)
          have hnot : ¬((u = vertA 1 ∨ u = vertB 0 ∨ u = vertB 1) ∧ (v = vertA 1 ∨ v = vertB 0 ∨ v = vertB 1)) := by
            intro h
            rcases h.1 with rfl | rfl | rfl <;> rcases h.2 with h2 | h2 | h2 <;>
            first | exact hne_uv h2.symm | exact huB0 rfl | exact hvB0 h2 | exact hAB1 (Or.inl ⟨rfl, h2⟩) | exact hAB1 (Or.inr ⟨rfl, h2⟩)
          have hge0 := mult_applyDeltaY_ge ht (w := w) hnot
          change (spSlantedGrid p).mult u v ≤ G'.mult u v at hge0
          have hge1 := mult_contractIf_ge (G := G') (u := w) (v := vertB 0) huB0 hvB0
          change G'.mult u v ≤ G1.mult u v at hge1
          have hge2 := mult_contractIf_ge (G := G1) (u := vertA 1) (v := w) huw hvw
          change G1.mult u v ≤ G2.mult u v at hge2
          simp only [spSlantedGrid, huv, ↓reduceIte] at hge0; omega
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rcases hy3 with hy3 | hy3 | hy3 <;> rw [hx3, hy3] at he ⊢
        · rw [hfA, hfA]; rw [spSlantedEdge_AA] at he
          exact hkeep _ _ ((spSlantedEdge_AA p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
            (by unfold vertA vertB; omega) (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
        · rw [hfA, hfB]; rw [spSlantedEdge_AB] at he
          have hej := heffT' (y / 3) he.2.1
          by_cases h00 : x / 3 = 0 ∧ y / 3 = 0
          · rw [h00.1, h00.2]; exact he_A1B1_G2
          · exact hkeep _ _ ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, by dsimp [p', SlantedParams.dropLeft] at he; omega, by omega⟩)
              (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega)
        · rw [hfA, hfC]; rw [spSlantedEdge_AC] at he
          rcases he.2.2 with ⟨_, hx0, hy0⟩ | ⟨hcR, hxR, hyR⟩
          · rw [hx0, hy0]; simp only [Nat.zero_add]; exact he_A1CsL_G2
          · exact hkeep _ _ ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
                Or.inr ⟨hcR, by have := p'.kA_pos; omega, by have := p'.kC_pos; omega⟩⟩)
              (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
        · rw [hfB, hfA, G2.symm]; rw [spSlantedEdge_symm, spSlantedEdge_AB] at he
          have hej := heffT' (x / 3) he.2.1
          by_cases h00 : y / 3 = 0 ∧ x / 3 = 0
          · rw [h00.1, h00.2]; exact he_A1B1_G2
          · exact hkeep _ _ ((spSlantedEdge_AB p _ _).mpr ⟨⟨by omega, by omega⟩, by dsimp [p', SlantedParams.dropLeft] at he; omega, by omega⟩)
              (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega)
        · rw [hfB, hfB]; rw [spSlantedEdge_BB] at he
          exact hkeep _ _ ((spSlantedEdge_BB p _ _).mpr ⟨by dsimp [p', SlantedParams.dropLeft] at he; omega,
              by dsimp [p', SlantedParams.dropLeft] at he; omega, by omega⟩)
            (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega)
        · rw [hfB, hfC]; rw [spSlantedEdge_BC] at he
          have hej := heffB' (x / 3) he.1
          exact hkeep _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.dropLeft] at he; omega,
              ⟨by omega, by omega⟩, by omega⟩)
            (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
        · rw [hfC, hfA, G2.symm]; rw [spSlantedEdge_symm, spSlantedEdge_AC] at he
          rcases he.2.2 with ⟨_, hy0, hx0⟩ | ⟨hcR, hyR, hxR⟩
          · rw [hx0, hy0]; simp only [Nat.zero_add]; exact he_A1CsL_G2
          · exact hkeep _ _ ((spSlantedEdge_AC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
                Or.inr ⟨hcR, by have := p'.kA_pos; omega, by have := p'.kC_pos; omega⟩⟩)
              (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
        · rw [hfC, hfB, G2.symm]; rw [spSlantedEdge_symm, spSlantedEdge_BC] at he
          have hej := heffB' (y / 3) he.1
          exact hkeep _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.dropLeft] at he; omega,
              ⟨by omega, by omega⟩, by omega⟩)
            (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
        · rw [hfC, hfC]; rw [spSlantedEdge_CC] at he
          exact hkeep _ _ ((spSlantedEdge_CC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
            (by unfold vertC vertB; omega) (by unfold vertC vertB; omega) (by unfold vertC vertB; omega)
  }
  exact canReduceIn_of_subgraphEmb emb hG2

set_option maxHeartbeats 1200000 in
/-- **Case D1a (Slanted triangle)**: `DeltaY(A r, B j, B (j + 1))` when `3 ≤ p.kB`, `j < p.kB - 1`,
    `p.tc j = true`, and `¬(j = p.kB - 2 ∧ p.redRB = true)`.
    Contracts `(B j, w)` and `(B j, B (j + 1))` (and optionally `(C s₀, C (s₀ + 1))` when
    `p.bc j = false` and `¬(j = 0 ∧ p.redLB = true)`), embeds `cornerGrid (p.splice hkB3 j) ...`,
    and applies `canReduceIn_cornerGrid_iff_sp`! -/
private theorem deltaY_slanted_tri {p : SlantedParams} (hs : 6 ≤ p.score) (hkB3 : 3 ≤ p.kB)
    {j r w m : Nat} (hj : j < p.kB - 1) (htcj : p.tc j = true)
    (hnoRB : ¬(j = p.kB - 2 ∧ p.redRB = true))
    (hrj : p.effTop j = r) (hrj1 : p.effTop (j + 1) = r)
    (hw : w ∉ (spSlantedGrid p).verts)
    (ht : (spSlantedGrid p).IsTriangle (vertA r) (vertB j) (vertB (j + 1)))
    (hred : CanReduceIn ((spSlantedGrid p).applyDeltaY (vertA r) (vertB j) (vertB (j + 1)) w ht) m) :
    ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have hs5 : 5 ≤ p.score := by omega
  let p' := p.splice hkB3 j
  have hkA' : p'.kA = p.kA := by
    have h := p.splice_kA hkB3 hj; rw [htcj] at h; simp at h; exact h
  have hkC' : p'.kC + (if p.bc j then 0 else 1) = p.kC := p.splice_kC hkB3 hj
  have hscore' : p.score ≤ p'.score + 1 := by
    have hcL' : p'.cL = p.cL := rfl
    have hcR' : p'.cR = p.cR := rfl
    unfold SlantedParams.score; rw [hkA', hcL', hcR']; cases h : p.bc j <;> simp [h] at hkC' <;> omega
  refine ⟨p', hscore', ?_⟩
  have hs5' : 5 ≤ p'.score := by omega
  have hkB' : p'.kB = p.kB - 1 := rfl
  have hr_bds := p.effTop_bounds hs5 (show j < p.kB by omega)
  -- Corner flags for `cornerGrid p' dLT' dLB' dRT' dRB'`
  let dLT' : Bool := p.redLT
  let dRT' : Bool := p.redRT
  let dLB' : Bool := if j == 0 then false else p.redLB
  let dRB' : Bool := p.redRB
  have hdLT : dLT' = true → p'.redLT = true := fun h => by
    dsimp only [dLT'] at h
    unfold SlantedParams.redLT at h ⊢; dsimp only [p', SlantedParams.splice, spliceAt]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    have hjne0 : j ≠ 0 := fun h0 => by subst h0; rw [h.2] at htcj; cases htcj
    simp [show (0 : Nat) < j by omega, h.1, h.2]
  have hdRT : dRT' = true → p'.redRT = true := fun h => by
    dsimp only [dRT'] at h
    unfold SlantedParams.redRT at h ⊢; dsimp only [p', SlantedParams.splice, spliceAt]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    have hjnek : j ≠ p.kB - 2 := fun hk => by subst hk; rw [h.2] at htcj; cases htcj
    have hlt : ¬(p.kB - 1 - 2 < j) := by omega
    rw [if_neg hlt, show p.kB - 1 - 2 + 1 = p.kB - 2 by omega]
    exact ⟨h.1, h.2⟩
  have hdLB : dLB' = true → p'.redLB = true := fun h => by
    dsimp only [dLB'] at h
    by_cases hj0 : j = 0
    · simp [hj0] at h
    · simp [hj0] at h
      unfold SlantedParams.redLB at h ⊢; dsimp only [p', SlantedParams.splice, spliceAt]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      simp [show (0 : Nat) < j by omega, h.1, h.2]
  have hdRB : dRB' = true → p'.redRB = true := fun h => by
    dsimp only [dRB'] at h
    have hjnek : j ≠ p.kB - 2 := fun hk => hnoRB ⟨hk, h⟩
    unfold SlantedParams.redRB at h ⊢; dsimp only [p', SlantedParams.splice, spliceAt]
    have hlt : ¬(p.kB - 1 - 2 < j) := by omega
    rw [if_neg hlt, show p.kB - 1 - 2 + 1 = p.kB - 2 by omega]; exact h
  -- Effective top map: `cornerEffTop p' dLT' dRT' k = p.effTop (if k ≤ j then k else k + 1)`
  have heffT : ∀ k < p'.kB, cornerEffTop p' dLT' dRT' k = p.effTop (if k ≤ j then k else k + 1) := by
    intro k hk
    have hkB' : p'.kB = p.kB - 1 := rfl
    unfold cornerEffTop SlantedParams.effTop
    dsimp only [dLT', dRT']
    by_cases hk0 : k = 0
    · subst hk0
      have hneR : (0 == p'.kB - 1) = false := by simp; omega
      have hneRp : (0 == p.kB - 1) = false := by simp; omega
      simp only [Nat.zero_le, ↓reduceIte, beq_self_eq_true, Bool.true_and, hneR, hneRp, Bool.false_and]
      cases p.redLT <;> simp [rowIdx]
    · by_cases hkk : k = p'.kB - 1
      · subst hkk
        have hne0 : (p'.kB - 1 == 0) = false := by simp; omega
        by_cases hlej : p'.kB - 1 ≤ j
        · have hjlast : j = p.kB - 2 := by omega
          have hRTf : p.redRT = false := by
            cases h : p.redRT
            · rfl
            · unfold SlantedParams.redRT at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
              rw [hjlast] at htcj; rw [h.2] at htcj; cases htcj
          have hne0p : (p'.kB - 1 == 0) = false := by simp; omega
          have hneRp : (p'.kB - 1 == p.kB - 1) = false := by simp; omega
          simp only [hlej, ↓reduceIte, hne0, Bool.false_and, Bool.false_eq_true, hRTf, Bool.and_false, hneRp]
          exact rowIdx_spliceAt_le p.tc j (p'.kB - 1) hlej
        · have hk1 : p'.kB - 1 + 1 = p.kB - 1 := by omega
          have hne0p : (p.kB - 1 == 0) = false := by simp; omega
          simp only [hlej, ↓reduceIte, hne0, Bool.false_and, Bool.false_eq_true, beq_self_eq_true, Bool.true_and,
            hk1, hne0p]
          cases p.redRT
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have h := rowIdx_spliceAt_ge p.tc j (p'.kB - 1) (by omega)
            rw [htcj, hk1] at h; simp at h; exact h
          · simp only [↓reduceIte, hkA']
      · have hne0 : (k == 0) = false := by simp [hk0]
        have hneR : (k == p'.kB - 1) = false := by simp [hkk]
        simp only [hne0, hneR, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases hlej : k ≤ j
        · have hneRp : (k == p.kB - 1) = false := by simp; omega
          simp only [hlej, ↓reduceIte, hne0, hneRp, Bool.false_and, Bool.false_eq_true]
          exact rowIdx_spliceAt_le p.tc j k hlej
        · have hne0p : (k + 1 == 0) = false := by simp
          have hneRp : (k + 1 == p.kB - 1) = false := by simp; omega
          simp only [hlej, ↓reduceIte, hne0p, hneRp, Bool.false_and, Bool.false_eq_true]
          have h := rowIdx_spliceAt_ge p.tc j k (by omega)
          rw [htcj] at h; simp at h; exact h
  -- Contractions G1 = contractIf G' (B j) w, G2 = contractIf G1 (B j) (B (j + 1))
  let G' := (spSlantedGrid p).applyDeltaY (vertA r) (vertB j) (vertB (j + 1)) w ht
  let G1 := contractIf G' (vertB j) w
  let G2 := contractIf G1 (vertB j) (vertB (j + 1))
  have hG2 : CanReduceIn G2 m := canReduceIn_of_contractIf (canReduceIn_of_contractIf hred)
  have hne_Bjw : vertB j ≠ w := fun h => hw (h ▸ (mem_spSlantedGrid_verts p (vertB j)).mpr ((spSlantedVert_B p j).mpr (by omega)))
  have hne_Bj1w : vertB (j + 1) ≠ w := fun h => hw (h ▸ (mem_spSlantedGrid_verts p (vertB (j + 1))).mpr ((spSlantedVert_B p (j + 1)).mpr (by omega)))
  have hne_Arw : vertA r ≠ w := fun h => hw (h ▸ (mem_spSlantedGrid_verts p (vertA r)).mpr ((spSlantedVert_A p r).mpr ⟨by omega, by omega⟩))
  have hBjw : 0 < G'.mult (vertB j) w := by
    rw [G'.symm]; have h := mult_applyDeltaY_star ht (x := vertB j) (w := w) (Or.inr (Or.inl rfl))
    change 1 ≤ G'.mult w (vertB j) at h; omega
  have hwAr : 0 < G'.mult w (vertA r) := by
    have h := mult_applyDeltaY_star ht (x := vertA r) (w := w) (Or.inl rfl)
    change 1 ≤ G'.mult w (vertA r) at h; omega
  have hwBj1 : 0 < G'.mult w (vertB (j + 1)) := by
    have h := mult_applyDeltaY_star ht (x := vertB (j + 1)) (w := w) (Or.inr (Or.inr rfl))
    change 1 ≤ G'.mult w (vertB (j + 1)) at h; omega
  have hBjBj1_G1 : 0 < G1.mult (vertB j) (vertB (j + 1)) := by
    have hm := mult_contractIf_merge (G := G') (u := vertB j) (v := w) hne_Bjw hBjw
      (z := vertB (j + 1)) (by unfold vertB; omega) hne_Bj1w
    change G'.mult (vertB j) (vertB (j + 1)) + G'.mult w (vertB (j + 1)) ≤ G1.mult (vertB j) (vertB (j + 1)) at hm
    omega
  have hBjAr_G2 : 1 ≤ G2.mult (vertA r) (vertB j) := by
    have hm1 := mult_contractIf_merge (G := G') (u := vertB j) (v := w) hne_Bjw hBjw
      (z := vertA r) (by unfold vertB vertA; omega) hne_Arw
    change G'.mult (vertB j) (vertA r) + G'.mult w (vertA r) ≤ G1.mult (vertB j) (vertA r) at hm1
    have hge2 := mult_contractIf_ge (G := G1) (u := vertB j) (v := vertB (j + 1)) (x := vertB j) (y := vertA r)
      (by unfold vertB; omega) (by unfold vertA vertB; omega)
    change G1.mult (vertB j) (vertA r) ≤ G2.mult (vertB j) (vertA r) at hge2
    rw [G2.symm]; omega
  -- Helper: any edge `(u, v)` of `spSlantedGrid p` with `u ≠ B (j+1), v ≠ B (j+1)` and not in triangle `{A r, B j, B (j+1)}` survives in `G2`!
  have hkeepG2 : ∀ u v, spSlantedEdge p u v = true →
      u ≠ vertB (j + 1) → v ≠ vertB (j + 1) →
      ¬((u = vertA r ∧ v = vertB j) ∨ (u = vertB j ∧ v = vertA r)) →
      1 ≤ G2.mult u v := fun u v huv huB1 hvB1 hAB => by
    have hu_in : u ∈ (spSlantedGrid p).verts := ((spSlantedGrid p).supported u v (by simp [spSlantedGrid, huv])).1
    have hv_in : v ∈ (spSlantedGrid p).verts := ((spSlantedGrid p).supported u v (by simp [spSlantedGrid, huv])).2
    have huw : u ≠ w := fun h => hw (h ▸ hu_in)
    have hvw : v ≠ w := fun h => hw (h ▸ hv_in)
    have hne_uv : u ≠ v := by
      intro heq; subst heq
      exact absurd huv (by rw [spSlantedEdge_irrefl]; simp)
    have hnot : ¬((u = vertA r ∨ u = vertB j ∨ u = vertB (j + 1)) ∧ (v = vertA r ∨ v = vertB j ∨ v = vertB (j + 1))) := by
      intro h
      rcases h.1 with rfl | rfl | rfl <;> rcases h.2 with h2 | h2 | h2 <;>
      first | exact hne_uv h2.symm | exact huB1 rfl | exact hvB1 h2 | exact hAB (Or.inl ⟨rfl, h2⟩) | exact hAB (Or.inr ⟨rfl, h2⟩)
    have hge0 := mult_applyDeltaY_ge ht (w := w) hnot
    change (spSlantedGrid p).mult u v ≤ G'.mult u v at hge0
    have hge1 := mult_contractIf_ge (G := G') (u := vertB j) (v := w) huw hvw
    change G'.mult u v ≤ G1.mult u v at hge1
    have hge2 := mult_contractIf_ge (G := G1) (u := vertB j) (v := vertB (j + 1)) huB1 hvB1
    change G1.mult u v ≤ G2.mult u v at hge2
    simp only [spSlantedGrid, huv, ↓reduceIte] at hge0; omega
  -- Helper: any edge `(B (j+1), z)` of `spSlantedGrid p` with `z ∉ {A r, B j, B (j+1)}` merges into `(B j, z)` in `G2`!
  have hmergeBj1_G2 : ∀ z, spSlantedEdge p (vertB (j + 1)) z = true →
      z ≠ vertA r → z ≠ vertB j → z ≠ vertB (j + 1) →
      1 ≤ G2.mult (vertB j) z := fun z hz hzA hzB hzB1 => by
    have hz_in : z ∈ (spSlantedGrid p).verts :=
      ((spSlantedGrid p).supported (vertB (j + 1)) z (by simp [spSlantedGrid, hz])).2
    have hzw : z ≠ w := fun h => hw (h ▸ hz_in)
    have hnot : ¬((vertB (j + 1) = vertA r ∨ vertB (j + 1) = vertB j ∨ vertB (j + 1) = vertB (j + 1)) ∧
        (z = vertA r ∨ z = vertB j ∨ z = vertB (j + 1))) := by
      intro h; rcases h.2 with h2 | h2 | h2 <;> contradiction
    have hge0 := mult_applyDeltaY_ge ht (w := w) hnot
    change (spSlantedGrid p).mult (vertB (j + 1)) z ≤ G'.mult (vertB (j + 1)) z at hge0
    have hge1 := mult_contractIf_ge (G := G') (u := vertB j) (v := w) hne_Bj1w hzw
    change G'.mult (vertB (j + 1)) z ≤ G1.mult (vertB (j + 1)) z at hge1
    have hm2 := mult_contractIf_merge (G := G1) (u := vertB j) (v := vertB (j + 1))
      (by unfold vertB; omega) hBjBj1_G1 hzB hzB1
    change G1.mult (vertB j) z + G1.mult (vertB (j + 1)) z ≤ G2.mult (vertB j) z at hm2
    simp only [spSlantedGrid, hz, ↓reduceIte] at hge0; omega
  -- Now split on `p.bc j` and `j = 0 ∧ p.redLB = true`!
  cases hbcj : p.bc j
  · -- `p.bc j = false`: `p'.kC + 1 = p.kC`
    simp [hbcj] at hkC'
    by_cases hj0LB : j = 0 ∧ p.redLB = true
    · -- **Subcase B**: `j = 0 ∧ p.redLB = true`: `C 0` already SP-removed (`p.sL = 1`), no C-contraction!
      rcases hj0LB with ⟨hj0, hLB⟩
      subst hj0
      have hdLB_f : dLB' = false := rfl
      have hsL1 : p.sL = 1 := by unfold SlantedParams.sL; rw [hLB]; rfl
      have heffB0 : p.effBot 0 = 1 := by rw [p.effBot_zero, hsL1]
      have heffB : ∀ k < p'.kB, cornerEffBot p' dLB' dRB' k + 1 = p.effBot (if k ≤ 0 then k else k + 1) := by
        intro k hk
        unfold cornerEffBot SlantedParams.effBot
        rw [hdLB_f]; dsimp only [dRB']
        by_cases hk0 : k = 0
        · subst hk0
          have hneR : (0 == p'.kB - 1) = false := by simp; omega
          simp [hneR, hLB, rowIdx]
        · by_cases hkk : k = p'.kB - 1
          · subst hkk
            have hk1 : p'.kB - 1 + 1 = p.kB - 1 := by omega
            have hne0 : (p'.kB - 1 == 0) = false := by simp; omega
            have hne0p : (p.kB - 1 == 0) = false := by simp; omega
            simp only [show ¬(p'.kB - 1 ≤ 0) by omega, ↓reduceIte, hne0, Bool.false_and, Bool.false_eq_true,
              beq_self_eq_true, Bool.true_and, hk1, hne0p]
            cases hRB : p.redRB
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have h := rowIdx_spliceAt_ge p.bc 0 (p'.kB - 1) (Nat.zero_le _)
              rw [hbcj, hk1] at h; simp at h; exact h
            · simp only [↓reduceIte]
              have hpC2 : 2 ≤ p'.kC := by
                have := hdRB hRB; unfold SlantedParams.redRB at this
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
                unfold SlantedParams.kC; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
                rw [hst, rowIdx, this.2]; simp
              omega
          · have hne0 : (k == 0) = false := by simp [hk0]
            have hneR : (k == p'.kB - 1) = false := by simp [hkk]
            have hne0p : (k + 1 == 0) = false := by simp
            have hneRp : (k + 1 == p.kB - 1) = false := by simp; omega
            simp only [show ¬(k ≤ 0) by omega, ↓reduceIte, hne0, hneR, hne0p, hneRp, Bool.false_and, Bool.false_eq_true]
            have h := rowIdx_spliceAt_ge p.bc 0 k (Nat.zero_le _)
            rw [hbcj] at h; simp at h; exact h
      have hsR_eq : (if dRB' then p'.kC - 2 else p'.kC - 1) + 1 = p.sR := by
        unfold SlantedParams.sR; dsimp only [dRB']
        cases hRB : p.redRB <;> simp
        · have := p'.kC_pos; omega
        · have hpC2 : 2 ≤ p'.kC := by
            have := hdRB hRB; unfold SlantedParams.redRB at this
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
            unfold SlantedParams.kC; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
            rw [hst, rowIdx, this.2]; simp
          omega
      let f : Nat → Nat := fun v =>
        if v % 3 == 0 then v
        else if v % 3 == 1 then (if v / 3 == 0 then vertB 0 else vertB (v / 3 + 1))
        else vertC (v / 3 + 1)
      let g : Nat → Nat := fun v =>
        if v % 3 == 0 then v
        else if v % 3 == 1 then (if v / 3 == 0 then vertB 0 else vertB (v / 3 - 1))
        else vertC (v / 3 - 1)
      have hfA : ∀ t, f (vertA t) = vertA t := fun t => by
        dsimp only [f]; unfold vertA
        have hm : (3 * t) % 3 = 0 := by omega
        simp [hm]
      have hfB : ∀ k, f (vertB k) = if k ≤ 0 then vertB k else vertB (k + 1) := fun k => by
        dsimp only [f]; unfold vertB
        have hm : (3 * k + 1) % 3 = 1 := by omega
        have hd : (3 * k + 1) / 3 = k := by omega
        by_cases hk0 : k = 0 <;> simp [hm, hd, hk0]
      have hfC : ∀ s, f (vertC s) = vertC (s + 1) := fun s => by
        dsimp only [f]; unfold vertC
        have hm : (3 * s + 2) % 3 = 2 := by omega
        have hd : (3 * s + 2) / 3 = s := by omega
        simp [hm, hd]
      have emb : SubgraphEmb (cornerGrid p' dLT' dLB' dRT' dRB') G2 := {
        f := f
        g := g
        left_inv := fun x _ => by
          have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
          rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
          · rw [hfA]; dsimp only [g]; unfold vertA
            have hm : (3 * (x / 3)) % 3 = 0 := by omega
            simp [hm]
          · rw [hfB]; split
            · rename_i h0; have hx0 : x / 3 = 0 := by omega
              rw [hx0]; dsimp only [g]; unfold vertB; simp
            · rename_i hpos; dsimp only [g]; unfold vertB
              have hm : (3 * (x / 3 + 1) + 1) % 3 = 1 := by omega
              have hd : (3 * (x / 3 + 1) + 1) / 3 = x / 3 + 1 := by omega
              simp [hm, hd]
          · rw [hfC]; dsimp only [g]; unfold vertC
            have hm : (3 * (x / 3 + 1) + 2) % 3 = 2 := by omega
            have hd : (3 * (x / 3 + 1) + 2) / 3 = x / 3 + 1 := by omega
            simp [hm, hd]
        map_mem := fun x hx => by
          rw [mem_cornerGrid_verts] at hx
          have hfx : f x ∈ (spSlantedGrid p).verts := by
            rw [mem_spSlantedGrid_verts]
            have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
            rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] at hx ⊢
            · rw [cornerVert_A] at hx; rw [hfA, spSlantedVert_A]
              unfold SlantedParams.rL SlantedParams.rR; dsimp only [dLT', dRT'] at hx; rw [hkA'] at hx; exact hx
            · rw [cornerVert_B] at hx; rw [hfB]; split <;> (rw [spSlantedVert_B]; dsimp [p', SlantedParams.splice] at hx; omega)
            · rw [cornerVert_C] at hx; rw [hfC, spSlantedVert_C]; omega
          have hne_w : f x ≠ w := fun h => hw (h ▸ hfx)
          have hne_B1 : f x ≠ vertB 1 := by
            have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
            rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
            · rw [hfA]; unfold vertA vertB; omega
            · rw [hfB]; split <;> (unfold vertB; omega)
            · rw [hfC]; unfold vertC vertB; omega
          exact mem_verts_contractIf (mem_verts_contractIf ((mem_applyDeltaY_verts ht).mpr (Or.inr hfx)) hne_w) hne_B1
        map_le := fun x _ y _ => by
          simp only [cornerGrid]
          cases he : cornerEdge p' dLT' dLB' dRT' dRB' x y
          · simp
          · simp only [↓reduceIte]
            have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
            have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
            rcases hx3 with hx3 | hx3 | hx3 <;> rcases hy3 with hy3 | hy3 | hy3 <;> rw [hx3, hy3] at he ⊢
            · rw [hfA, hfA]; rw [cornerEdge_AA] at he
              exact hkeepG2 _ _ ((spSlantedEdge_AA p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                  by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.2.1, he.2.2⟩)
                (by unfold vertA vertB; omega) (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
            · rw [hfA, hfB]; rw [cornerEdge_AB] at he
              have heT := heffT (y / 3) he.2.1
              split
              · rename_i hy0; have hyz : y / 3 = 0 := by omega
                rw [hyz] at heT he ⊢; simp only [Nat.le_refl, ↓reduceIte] at heT
                have hxr : x / 3 = r := by rw [← hrj, ← heT]; exact he.2.2
                rw [hxr]; exact hBjAr_G2
              · rename_i hypos
                rw [if_neg hypos] at heT
                exact hkeepG2 _ _ ((spSlantedEdge_AB p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                    by dsimp [p', SlantedParams.splice] at he; omega, by omega⟩)
                  (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega)
            · rw [hfA, hfC]; rw [cornerEdge_AC] at he
              rcases he.2.2 with ⟨hcL, _, _⟩ | ⟨hcR, hxR, hyR⟩
              · exfalso; dsimp only [p', SlantedParams.splice] at hcL; unfold SlantedParams.redLB at hLB; simp [hcL] at hLB
              · exact hkeepG2 _ _ ((spSlantedEdge_AC p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                    ⟨by omega, by omega⟩, Or.inr ⟨hcR, by rw [← hkA']; exact hxR, by have := p'.kC_pos; omega⟩⟩)
                  (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
            · rw [hfB, hfA, G2.symm]; rw [cornerEdge_symm, cornerEdge_AB] at he
              have heT := heffT (x / 3) he.2.1
              split
              · rename_i hx0; have hxz : x / 3 = 0 := by omega
                rw [hxz] at heT he ⊢; simp only [Nat.le_refl, ↓reduceIte] at heT
                have hyr : y / 3 = r := by rw [← hrj, ← heT]; exact he.2.2
                rw [hyr]; exact hBjAr_G2
              · rename_i hxpos
                rw [if_neg hxpos] at heT
                exact hkeepG2 _ _ ((spSlantedEdge_AB p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                    by dsimp [p', SlantedParams.splice] at he; omega, by omega⟩)
                  (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega)
            · rw [hfB, hfB]; rw [cornerEdge_BB] at he
              split <;> split
              · omega
              · rename_i hx0 hypos
                have hxz : x / 3 = 0 := by omega
                have hy1 : y / 3 = 1 := by omega
                rw [hxz, hy1]
                exact hmergeBj1_G2 (vertB 2) ((spSlantedEdge_BB p 1 2).mpr ⟨by omega, by dsimp [p', SlantedParams.splice] at he; omega, Or.inl rfl⟩)
                  (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertB; omega)
              · rename_i hxpos hy0
                have hyz : y / 3 = 0 := by omega
                have hx1 : x / 3 = 1 := by omega
                rw [hx1, hyz, G2.symm]
                exact hmergeBj1_G2 (vertB 2) ((spSlantedEdge_BB p 1 2).mpr ⟨by omega, by dsimp [p', SlantedParams.splice] at he; omega, Or.inl rfl⟩)
                  (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertB; omega)
              · exact hkeepG2 _ _ ((spSlantedEdge_BB p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                    by dsimp [p', SlantedParams.splice] at he; omega, by omega⟩)
                  (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega)
            · rw [hfB, hfC]; rw [cornerEdge_BC] at he
              have heB := heffB (x / 3) he.1
              split
              · rename_i hx0; have hxz : x / 3 = 0 := by omega
                rw [hxz] at heB he ⊢; simp only [Nat.le_refl, ↓reduceIte] at heB
                exact hkeepG2 _ _ ((spSlantedEdge_BC p 0 (y / 3 + 1)).mpr ⟨by omega, ⟨by omega, by omega⟩, by omega⟩)
                  (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
              · rename_i hxpos
                rw [if_neg hxpos] at heB
                exact hkeepG2 _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                    ⟨by omega, by omega⟩, by omega⟩)
                  (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
            · rw [hfC, hfA, G2.symm]; rw [cornerEdge_symm, cornerEdge_AC] at he
              rcases he.2.2 with ⟨hcL, _, _⟩ | ⟨hcR, hyR, hxR⟩
              · exfalso; dsimp only [p', SlantedParams.splice] at hcL; unfold SlantedParams.redLB at hLB; simp [hcL] at hLB
              · exact hkeepG2 _ _ ((spSlantedEdge_AC p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                    ⟨by omega, by omega⟩, Or.inr ⟨hcR, by rw [← hkA']; exact hyR, by have := p'.kC_pos; omega⟩⟩)
                  (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
            · rw [hfC, hfB, G2.symm]; rw [cornerEdge_symm, cornerEdge_BC] at he
              have heB := heffB (y / 3) he.1
              split
              · rename_i hy0; have hyz : y / 3 = 0 := by omega
                rw [hyz] at heB he ⊢; simp only [Nat.le_refl, ↓reduceIte] at heB
                exact hkeepG2 _ _ ((spSlantedEdge_BC p 0 (x / 3 + 1)).mpr ⟨by omega, ⟨by omega, by omega⟩, by omega⟩)
                  (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
              · rename_i hypos
                rw [if_neg hypos] at heB
                exact hkeepG2 _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                    ⟨by omega, by omega⟩, by omega⟩)
                  (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
            · rw [hfC, hfC]; rw [cornerEdge_CC] at he
              exact hkeepG2 _ _ ((spSlantedEdge_CC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
                (by unfold vertC vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertC; omega)
      }
      have hcor := canReduceIn_of_subgraphEmb emb hG2
      exact (canReduceIn_cornerGrid_iff_sp hs5' hdLT hdLB hdRT hdRB).mp hcor
    · -- **Subcase C**: `p.bc j = false`, `¬(j = 0 ∧ p.redLB = true)`, `¬(j = p.kB - 2 ∧ p.redRB = true)`:
      -- Contract `(C s₀, C (s₀ + 1))` into `C s₀` where `s₀ = rowIdx p.bc j`!
      let s₀ := rowIdx p.bc j
      have heffBj : p.effBot j = s₀ := by
        unfold SlantedParams.effBot
        have h1 : (j == 0 && p.redLB) = false := by
          cases hj0 : (j == 0) <;> cases hLB : p.redLB <;> simp at hj0 ⊢
          exfalso; exact hj0LB ⟨hj0, hLB⟩
        have h2 : (j == p.kB - 1) = false := by simp; omega
        simp [h1, h2, s₀]
      have heffBj1 : p.effBot (j + 1) = s₀ + 1 := by
        unfold SlantedParams.effBot
        have h1 : (j + 1 == 0) = false := by simp
        have h2 : (j + 1 == p.kB - 1 && p.redRB) = false := by
          cases hjk : (j + 1 == p.kB - 1) <;> cases hRB : p.redRB <;> simp at hjk ⊢
          exfalso; exact hnoRB ⟨by omega, hRB⟩
        simp [h1, h2, rowIdx, hbcj, s₀]
      have hs₀_lo : p.sL ≤ s₀ := by have := (p.effBot_bounds hs5 (show j < p.kB by omega)).1; omega
      have hs₀_hi : s₀ + 1 ≤ p.sR := by have := (p.effBot_bounds hs5 (show j + 1 < p.kB by omega)).2; omega
      have hsL_dLB : (if dLB' then 1 else 0) = p.sL := by
        unfold SlantedParams.sL; dsimp only [dLB']
        by_cases hj0 : j = 0
        · subst hj0
          have hLBf : p.redLB = false := by
            cases h : p.redLB
            · rfl
            · exact absurd ⟨rfl, h⟩ hj0LB
          simp [hLBf]
        · simp [hj0]
      have hsR_dRB : (if dRB' then p'.kC - 2 else p'.kC - 1) + 1 = p.sR := by
        unfold SlantedParams.sR; dsimp only [dRB']
        cases hRB : p.redRB <;> simp
        · have := p'.kC_pos; omega
        · have hpC2 : 2 ≤ p'.kC := by
            have := hdRB hRB; unfold SlantedParams.redRB at this
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
            unfold SlantedParams.kC; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
            rw [hst, rowIdx, this.2]; simp
          omega
      have heC_G2 : 0 < G2.mult (vertC s₀) (vertC (s₀ + 1)) := by
        have h1 := hkeepG2 (vertC s₀) (vertC (s₀ + 1))
          ((spSlantedEdge_CC p s₀ (s₀ + 1)).mpr ⟨⟨hs₀_lo, by omega⟩, ⟨by omega, hs₀_hi⟩, Or.inl rfl⟩)
          (by unfold vertC vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertC; omega)
        omega
      let G3 := contractIf G2 (vertC s₀) (vertC (s₀ + 1))
      have hG3 : CanReduceIn G3 m := canReduceIn_of_contractIf hG2
      have hkeepG3 : ∀ u v, 1 ≤ G2.mult u v → u ≠ vertC (s₀ + 1) → v ≠ vertC (s₀ + 1) → 1 ≤ G3.mult u v :=
        fun u v h2 hu hv => by
          have hge := mult_contractIf_ge (G := G2) (u := vertC s₀) (v := vertC (s₀ + 1)) hu hv
          change G2.mult u v ≤ G3.mult u v at hge; omega
      have hmergeC_G3 : ∀ z, 1 ≤ G2.mult (vertC (s₀ + 1)) z → z ≠ vertC s₀ → z ≠ vertC (s₀ + 1) →
          1 ≤ G3.mult (vertC s₀) z := fun z h2 hz0 hz1 => by
        have hm := mult_contractIf_merge (G := G2) (u := vertC s₀) (v := vertC (s₀ + 1))
          (by unfold vertC; omega) heC_G2 hz0 hz1
        change G2.mult (vertC s₀) z + G2.mult (vertC (s₀ + 1)) z ≤ G3.mult (vertC s₀) z at hm
        omega
      -- Effective bottom map: for k < p'.kB,
      -- if k ≤ j then cornerEffBot p' dLB' dRB' k = p.effBot k (and ≤ s₀)
      -- if k > j then cornerEffBot p' dLB' dRB' k + 1 = p.effBot (k + 1) (and ≥ s₀)
      have heffB_le : ∀ k ≤ j, cornerEffBot p' dLB' dRB' k = p.effBot k ∧ cornerEffBot p' dLB' dRB' k ≤ s₀ := by
        intro k hk
        unfold cornerEffBot SlantedParams.effBot
        dsimp only [dLB', dRB']
        by_cases hk0 : k = 0
        · subst hk0
          have hneR : (0 == p'.kB - 1) = false := by simp; omega
          have hneRp : (0 == p.kB - 1) = false := by simp; omega
          by_cases hj0 : j = 0
          · subst hj0
            have hLBf : p.redLB = false := by
              cases h : p.redLB
              · rfl
              · exact absurd ⟨rfl, h⟩ hj0LB
            simp [hneR, hneRp, hLBf, rowIdx]
          · simp only [hj0, beq_iff_eq, ↓reduceIte, beq_self_eq_true, Bool.true_and, hneR, hneRp, Bool.false_and]
            cases hLB : p.redLB
            · simp [rowIdx]
            · simp; unfold SlantedParams.redLB at hLB; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLB
              have h1 : rowIdx p.bc 1 = 1 := by simp [rowIdx, hLB.2]
              have hm := rowIdx_mono p.bc (show 1 ≤ j by omega); omega
        · by_cases hkk : k = p'.kB - 1
          · subst hkk
            have hjlast : j = p.kB - 2 := by omega
            have hRBf : p.redRB = false := by
              cases h : p.redRB
              · rfl
              · exact absurd ⟨hjlast, h⟩ hnoRB
            have hne0 : (p'.kB - 1 == 0) = false := by simp; omega
            have hneRp : (p'.kB - 1 == p.kB - 1) = false := by simp; omega
            simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hRBf, Bool.and_false, hneRp]
            have hle_rw := rowIdx_spliceAt_le p.bc j (p'.kB - 1) hk
            change rowIdx p'.bc (p'.kB - 1) = rowIdx p.bc (p'.kB - 1) at hle_rw
            rw [hle_rw]
            exact ⟨rfl, rowIdx_mono p.bc hk⟩
          · have hne0 : (k == 0) = false := by simp [hk0]
            have hneR : (k == p'.kB - 1) = false := by simp [hkk]
            have hneRp : (k == p.kB - 1) = false := by simp; omega
            simp only [hne0, hneR, hneRp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            dsimp only [p', SlantedParams.splice]
            rw [rowIdx_spliceAt_le p.bc j k hk]
            exact ⟨rfl, rowIdx_mono p.bc hk⟩
      have heffB_gt : ∀ k, j < k → k < p'.kB →
          cornerEffBot p' dLB' dRB' k + 1 = p.effBot (k + 1) ∧ s₀ ≤ cornerEffBot p' dLB' dRB' k := by
        intro k hjk hk
        unfold cornerEffBot SlantedParams.effBot
        dsimp only [dLB', dRB']
        have hne0 : (k == 0) = false := by simp; omega
        have hne0p : (k + 1 == 0) = false := by simp
        by_cases hkk : k = p'.kB - 1
        · subst hkk
          have hk1 : p'.kB - 1 + 1 = p.kB - 1 := by omega
          have hne0p' : (p.kB - 1 == 0) = false := by simp; omega
          simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and, hk1, hne0p']
          cases hRB : p.redRB
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have h := rowIdx_spliceAt_ge p.bc j (p'.kB - 1) (by omega)
            rw [hbcj, hk1] at h; simp at h
            change rowIdx p'.bc (p'.kB - 1) + 1 = rowIdx p.bc (p.kB - 1) at h
            have hm := rowIdx_mono p.bc (show j + 1 ≤ p.kB - 1 by omega)
            have hstep : rowIdx p.bc (j + 1) = s₀ + 1 := by dsimp only [s₀]; simp [rowIdx, hbcj]
            omega
          · simp only [↓reduceIte]
            have hpC2 : 2 ≤ p'.kC := by
              have := hdRB hRB; unfold SlantedParams.redRB at this
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
              unfold SlantedParams.kC; have hst : p'.kB - 1 = (p'.kB - 2) + 1 := by have := p'.hkB; omega
              rw [hst, rowIdx, this.2]; simp
            have hsR_eq : p.sR = p.kC - 2 := by unfold SlantedParams.sR; rw [hRB]; rfl
            omega
        · have hneR : (k == p'.kB - 1) = false := by simp [hkk]
          have hneRp : (k + 1 == p.kB - 1) = false := by simp; omega
          simp only [hne0, hne0p, hneR, hneRp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have h := rowIdx_spliceAt_ge p.bc j k (by omega)
          rw [hbcj] at h; simp at h
          change rowIdx p'.bc k + 1 = rowIdx p.bc (k + 1) at h
          have hm := rowIdx_mono p.bc (show j + 1 ≤ k + 1 by omega)
          have hstep : rowIdx p.bc (j + 1) = s₀ + 1 := by dsimp only [s₀]; simp [rowIdx, hbcj]
          omega
      let f : Nat → Nat := fun v =>
        if v % 3 == 0 then v
        else if v % 3 == 1 then (if v / 3 ≤ j then v else vertB (v / 3 + 1))
        else (if v / 3 ≤ s₀ then v else vertC (v / 3 + 1))
      let g : Nat → Nat := fun v =>
        if v % 3 == 0 then v
        else if v % 3 == 1 then (if v / 3 ≤ j then v else vertB (v / 3 - 1))
        else (if v / 3 ≤ s₀ then v else vertC (v / 3 - 1))
      have hfA : ∀ t, f (vertA t) = vertA t := fun t => by
        dsimp only [f]; unfold vertA
        have hm : (3 * t) % 3 = 0 := by omega
        simp [hm]
      have hfB : ∀ k, f (vertB k) = if k ≤ j then vertB k else vertB (k + 1) := fun k => by
        dsimp only [f]; unfold vertB
        have hm : (3 * k + 1) % 3 = 1 := by omega
        have hd : (3 * k + 1) / 3 = k := by omega
        simp [hm, hd]
      have hfC : ∀ s, f (vertC s) = if s ≤ s₀ then vertC s else vertC (s + 1) := fun s => by
        dsimp only [f]; unfold vertC
        have hm : (3 * s + 2) % 3 = 2 := by omega
        have hd : (3 * s + 2) / 3 = s := by omega
        simp [hm, hd]
      have emb : SubgraphEmb (cornerGrid p' dLT' dLB' dRT' dRB') G3 := {
        f := f
        g := g
        left_inv := fun x _ => by
          have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
          rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
          · rw [hfA]; dsimp only [g]; unfold vertA
            have hm : (3 * (x / 3)) % 3 = 0 := by omega
            simp [hm]
          · rw [hfB]; split
            · rename_i hle; dsimp only [g]; unfold vertB
              have hm : (3 * (x / 3) + 1) % 3 = 1 := by omega
              have hd : (3 * (x / 3) + 1) / 3 = x / 3 := by omega
              simp [hm, hd, hle]
            · rename_i hgt; dsimp only [g]; unfold vertB
              have hm : (3 * (x / 3 + 1) + 1) % 3 = 1 := by omega
              have hd : (3 * (x / 3 + 1) + 1) / 3 = x / 3 + 1 := by omega
              have hnot : ¬(x / 3 + 1 ≤ j) := by omega
              simp [hm, hd, hnot]
          · rw [hfC]; split
            · rename_i hle; dsimp only [g]; unfold vertC
              have hm : (3 * (x / 3) + 2) % 3 = 2 := by omega
              have hd : (3 * (x / 3) + 2) / 3 = x / 3 := by omega
              simp [hm, hd, hle]
            · rename_i hgt; dsimp only [g]; unfold vertC
              have hm : (3 * (x / 3 + 1) + 2) % 3 = 2 := by omega
              have hd : (3 * (x / 3 + 1) + 2) / 3 = x / 3 + 1 := by omega
              have hnot : ¬(x / 3 + 1 ≤ s₀) := by omega
              simp [hm, hd, hnot]
        map_mem := fun x hx => by
          rw [mem_cornerGrid_verts] at hx
          have hfx : f x ∈ (spSlantedGrid p).verts := by
            rw [mem_spSlantedGrid_verts]
            have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
            rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] at hx ⊢
            · rw [cornerVert_A] at hx; rw [hfA, spSlantedVert_A]
              unfold SlantedParams.rL SlantedParams.rR; dsimp only [dLT', dRT'] at hx; rw [hkA'] at hx; exact hx
            · rw [cornerVert_B] at hx; rw [hfB]; split <;> (rw [spSlantedVert_B]; dsimp [p', SlantedParams.splice] at hx; omega)
            · rw [cornerVert_C] at hx; rw [hfC]; split <;> (rw [spSlantedVert_C]; omega)
          have hne_w : f x ≠ w := fun h => hw (h ▸ hfx)
          have hne_B1 : f x ≠ vertB (j + 1) := by
            have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
            rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
            · rw [hfA]; unfold vertA vertB; omega
            · rw [hfB]; split <;> (unfold vertB; omega)
            · rw [hfC]; split <;> (unfold vertC vertB; omega)
          have hne_C1 : f x ≠ vertC (s₀ + 1) := by
            have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
            rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
            · rw [hfA]; unfold vertA vertC; omega
            · rw [hfB]; split <;> (unfold vertB vertC; omega)
            · rw [hfC]; split <;> (unfold vertC; omega)
          exact mem_verts_contractIf
            (mem_verts_contractIf (mem_verts_contractIf ((mem_applyDeltaY_verts ht).mpr (Or.inr hfx)) hne_w) hne_B1)
            hne_C1
        map_le := fun x _ y _ => by
          simp only [cornerGrid]
          cases he : cornerEdge p' dLT' dLB' dRT' dRB' x y
          · simp
          · simp only [↓reduceIte]
            have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
            have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
            rcases hx3 with hx3 | hx3 | hx3 <;> rcases hy3 with hy3 | hy3 | hy3 <;> rw [hx3, hy3] at he ⊢
            · rw [hfA, hfA]; rw [cornerEdge_AA] at he
              exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_AA p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                  by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.2.1, he.2.2⟩)
                (by unfold vertA vertB; omega) (by unfold vertA vertB; omega) (by unfold vertA vertB; omega))
                (by unfold vertA vertC; omega) (by unfold vertA vertC; omega)
            · rw [hfA, hfB]; rw [cornerEdge_AB] at he
              have heT := heffT (y / 3) he.2.1
              split
              · rename_i hle
                by_cases hyj : y / 3 = j
                · rw [hyj] at heT he ⊢; rw [if_pos (Nat.le_refl j)] at heT
                  have hxr : x / 3 = r := by rw [← hrj, ← heT]; exact he.2.2
                  rw [hxr]; exact hkeepG3 _ _ hBjAr_G2 (by unfold vertA vertC; omega) (by unfold vertB vertC; omega)
                · exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_AB p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                      by dsimp [p', SlantedParams.splice] at he; omega, by rw [if_pos hle] at heT; rw [← heT]; exact he.2.2⟩)
                    (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega))
                    (by unfold vertA vertC; omega) (by unfold vertB vertC; omega)
              · rename_i hgt
                exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_AB p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                    by dsimp [p', SlantedParams.splice] at he; omega, by rw [if_neg hgt] at heT; rw [← heT]; exact he.2.2⟩)
                  (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega))
                  (by unfold vertA vertC; omega) (by unfold vertB vertC; omega)
            · rw [hfA, hfC]; rw [cornerEdge_AC] at he
              split
              · rename_i hle
                rcases he.2.2 with ⟨hcL, hx0, hy0⟩ | ⟨hcR, hxR, hyR⟩
                · exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_AC p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                      ⟨by omega, by omega⟩, Or.inl ⟨hcL, hx0, hy0⟩⟩)
                    (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega))
                    (by unfold vertA vertC; omega) (by unfold vertC; omega)
                · have hRBf : dRB' = false := by
                    dsimp only [dRB']; unfold SlantedParams.redRB
                    dsimp only [p', SlantedParams.splice] at hcR; simp [hcR]
                  rw [hRBf] at hsR_dRB; simp at hsR_dRB
                  have hs₀_last : s₀ = p'.kC - 1 := by omega
                  have hy_eq : y / 3 = s₀ := by omega
                  rw [hy_eq, G3.symm]
                  have h2 : 1 ≤ G2.mult (vertC (s₀ + 1)) (vertA (x / 3)) := by
                    rw [G2.symm]
                    exact hkeepG2 _ _ ((spSlantedEdge_AC p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                        ⟨by omega, by omega⟩, Or.inr ⟨hcR, by rw [← hkA']; exact hxR, by have := p'.kC_pos; omega⟩⟩)
                      (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
                  exact hmergeC_G3 (vertA (x / 3)) h2 (by unfold vertA vertC; omega) (by unfold vertA vertC; omega)
              · rename_i hgt
                rcases he.2.2 with ⟨hcL, hx0, hy0⟩ | ⟨hcR, hxR, hyR⟩
                · omega
                · exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_AC p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                      ⟨by omega, by omega⟩, Or.inr ⟨hcR, by rw [← hkA']; exact hxR, by have := p'.kC_pos; omega⟩⟩)
                    (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega))
                    (by unfold vertA vertC; omega) (by unfold vertC; omega)
            · rw [hfB, hfA, G3.symm]; rw [cornerEdge_symm, cornerEdge_AB] at he
              have heT := heffT (x / 3) he.2.1
              split
              · rename_i hle
                by_cases hxj : x / 3 = j
                · rw [hxj] at heT he ⊢; rw [if_pos (Nat.le_refl j)] at heT
                  have hyr : y / 3 = r := by rw [← hrj, ← heT]; exact he.2.2
                  rw [hyr]; exact hkeepG3 _ _ hBjAr_G2 (by unfold vertA vertC; omega) (by unfold vertB vertC; omega)
                · exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_AB p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                      by dsimp [p', SlantedParams.splice] at he; omega, by rw [if_pos hle] at heT; rw [← heT]; exact he.2.2⟩)
                    (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega))
                    (by unfold vertA vertC; omega) (by unfold vertB vertC; omega)
              · rename_i hgt
                exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_AB p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                    by dsimp [p', SlantedParams.splice] at he; omega, by rw [if_neg hgt] at heT; rw [← heT]; exact he.2.2⟩)
                  (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega))
                  (by unfold vertA vertC; omega) (by unfold vertB vertC; omega)
            · rw [hfB, hfB]; rw [cornerEdge_BB] at he
              split <;> split
              · exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_BB p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                    by dsimp [p', SlantedParams.splice] at he; omega, he.2.2⟩)
                  (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega))
                  (by unfold vertB vertC; omega) (by unfold vertB vertC; omega)
              · have hxj : x / 3 = j := by omega
                have hyj : y / 3 = j + 1 := by omega
                rw [hxj, hyj]
                exact hkeepG3 _ _ (hmergeBj1_G2 (vertB (j + 2))
                    ((spSlantedEdge_BB p (j + 1) (j + 2)).mpr ⟨by omega, by dsimp [p', SlantedParams.splice] at he; omega, Or.inl rfl⟩)
                    (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertB; omega))
                  (by unfold vertB vertC; omega) (by unfold vertB vertC; omega)
              · have hyj : y / 3 = j := by omega
                have hxj : x / 3 = j + 1 := by omega
                rw [hxj, hyj, G3.symm]
                exact hkeepG3 _ _ (hmergeBj1_G2 (vertB (j + 2))
                    ((spSlantedEdge_BB p (j + 1) (j + 2)).mpr ⟨by omega, by dsimp [p', SlantedParams.splice] at he; omega, Or.inl rfl⟩)
                    (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertB; omega))
                  (by unfold vertB vertC; omega) (by unfold vertB vertC; omega)
              · exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_BB p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                    by dsimp [p', SlantedParams.splice] at he; omega, by omega⟩)
                  (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega))
                  (by unfold vertB vertC; omega) (by unfold vertB vertC; omega)
            · rw [hfB, hfC]; rw [cornerEdge_BC] at he
              split <;> split
              · rename_i hxle hyle
                have hB := heffB_le (x / 3) hxle
                exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                      ⟨by omega, by omega⟩, by rw [← hB.1]; exact he.2.2⟩)
                    (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega))
                  (by unfold vertB vertC; omega) (by unfold vertC; omega)
              · rename_i hxle hygt
                have hB := heffB_le (x / 3) hxle; omega
              · rename_i hxgt hyle
                have hB := heffB_gt (x / 3) (by omega) he.1
                have hy_eq : y / 3 = s₀ := by omega
                rw [hy_eq, G3.symm]
                have h2 : 1 ≤ G2.mult (vertC (s₀ + 1)) (vertB (x / 3 + 1)) := by
                  rw [G2.symm]
                  exact hkeepG2 _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                        ⟨by omega, by omega⟩, by omega⟩)
                    (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
                exact hmergeC_G3 (vertB (x / 3 + 1)) h2 (by unfold vertB vertC; omega) (by unfold vertB vertC; omega)
              · rename_i hxgt hygt
                have hB := heffB_gt (x / 3) (by omega) he.1
                exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                      ⟨by omega, by omega⟩, by omega⟩)
                    (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega))
                  (by unfold vertB vertC; omega) (by unfold vertC; omega)
            · rw [hfC, hfA, G3.symm]; rw [cornerEdge_symm, cornerEdge_AC] at he
              split
              · rename_i hle
                rcases he.2.2 with ⟨hcL, hy0, hx0⟩ | ⟨hcR, hyR, hxR⟩
                · exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_AC p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                      ⟨by omega, by omega⟩, Or.inl ⟨hcL, hy0, hx0⟩⟩)
                    (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega))
                    (by unfold vertA vertC; omega) (by unfold vertC; omega)
                · have hRBf : dRB' = false := by
                    dsimp only [dRB']; unfold SlantedParams.redRB
                    dsimp only [p', SlantedParams.splice] at hcR; simp [hcR]
                  rw [hRBf] at hsR_dRB; simp at hsR_dRB
                  have hx_eq : x / 3 = s₀ := by omega
                  rw [hx_eq, G3.symm]
                  have h2 : 1 ≤ G2.mult (vertC (s₀ + 1)) (vertA (y / 3)) := by
                    rw [G2.symm]
                    exact hkeepG2 _ _ ((spSlantedEdge_AC p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                        ⟨by omega, by omega⟩, Or.inr ⟨hcR, by rw [← hkA']; exact hyR, by have := p'.kC_pos; omega⟩⟩)
                      (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
                  exact hmergeC_G3 (vertA (y / 3)) h2 (by unfold vertA vertC; omega) (by unfold vertA vertC; omega)
              · rename_i hgt
                rcases he.2.2 with ⟨hcL, hy0, hx0⟩ | ⟨hcR, hyR, hxR⟩
                · omega
                · exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_AC p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                      ⟨by omega, by omega⟩, Or.inr ⟨hcR, by rw [← hkA']; exact hyR, by have := p'.kC_pos; omega⟩⟩)
                    (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega))
                    (by unfold vertA vertC; omega) (by unfold vertC; omega)
            · rw [hfC, hfB, G3.symm]; rw [cornerEdge_symm, cornerEdge_BC] at he
              split <;> split
              · rename_i hyle hxle
                have hB := heffB_le (y / 3) hyle
                exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                      ⟨by omega, by omega⟩, by rw [← hB.1]; exact he.2.2⟩)
                    (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega))
                  (by unfold vertB vertC; omega) (by unfold vertC; omega)
              · rename_i hyle hxgt
                have hB := heffB_le (y / 3) hyle; omega
              · rename_i hygt hxle
                have hB := heffB_gt (y / 3) (by omega) he.1
                have hx_eq : x / 3 = s₀ := by omega
                rw [hx_eq, G3.symm]
                have h2 : 1 ≤ G2.mult (vertC (s₀ + 1)) (vertB (y / 3 + 1)) := by
                  rw [G2.symm]
                  exact hkeepG2 _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                        ⟨by omega, by omega⟩, by omega⟩)
                    (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
                exact hmergeC_G3 (vertB (y / 3 + 1)) h2 (by unfold vertB vertC; omega) (by unfold vertB vertC; omega)
              · rename_i hygt hxgt
                have hB := heffB_gt (y / 3) (by omega) he.1
                exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                      ⟨by omega, by omega⟩, by omega⟩)
                    (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega))
                  (by unfold vertB vertC; omega) (by unfold vertC; omega)
            · rw [hfC, hfC]; rw [cornerEdge_CC] at he
              split <;> split
              · exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_CC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, he.2.2⟩)
                    (by unfold vertC vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertC; omega))
                  (by unfold vertC; omega) (by unfold vertC; omega)
              · have hxs : x / 3 = s₀ := by omega
                have hys : y / 3 = s₀ + 1 := by omega
                rw [hxs, hys]
                exact hmergeC_G3 (vertC (s₀ + 2)) (hkeepG2 _ _ ((spSlantedEdge_CC p (s₀ + 1) (s₀ + 2)).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inl rfl⟩)
                    (by unfold vertC vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertC; omega))
                  (by unfold vertC; omega) (by unfold vertC; omega)
              · have hys : y / 3 = s₀ := by omega
                have hxs : x / 3 = s₀ + 1 := by omega
                rw [hxs, hys, G3.symm]
                exact hmergeC_G3 (vertC (s₀ + 2)) (hkeepG2 _ _ ((spSlantedEdge_CC p (s₀ + 1) (s₀ + 2)).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inl rfl⟩)
                    (by unfold vertC vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertC; omega))
                  (by unfold vertC; omega) (by unfold vertC; omega)
              · exact hkeepG3 _ _ (hkeepG2 _ _ ((spSlantedEdge_CC p _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
                    (by unfold vertC vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertC; omega))
                  (by unfold vertC; omega) (by unfold vertC; omega)
      }
      have hcor := canReduceIn_of_subgraphEmb emb hG3
      exact (canReduceIn_cornerGrid_iff_sp hs5' hdLT hdLB hdRT hdRB).mp hcor
  · -- **Subcase A**: `p.bc j = true`: `p'.kC = p.kC`, no C-contraction!
    simp [hbcj] at hkC'
    have hdLB_eq : dLB' = p.redLB := by
      dsimp only [dLB']
      by_cases hj0 : j = 0
      · subst hj0; simp; unfold SlantedParams.redLB; simp [hbcj]
      · simp [hj0]
    have heffB : ∀ k < p'.kB, cornerEffBot p' dLB' dRB' k = p.effBot (if k ≤ j then k else k + 1) := by
      intro k hk
      unfold cornerEffBot SlantedParams.effBot
      rw [hdLB_eq]; dsimp only [dRB']
      by_cases hk0 : k = 0
      · subst hk0
        have hneR : (0 == p'.kB - 1) = false := by simp; omega
        have hneRp : (0 == p.kB - 1) = false := by simp; omega
        simp only [Nat.zero_le, ↓reduceIte, beq_self_eq_true, Bool.true_and, hneR, hneRp, Bool.false_and]
        cases p.redLB <;> simp [rowIdx]
      · by_cases hkk : k = p'.kB - 1
        · subst hkk
          have hne0 : (p'.kB - 1 == 0) = false := by simp; omega
          by_cases hlej : p'.kB - 1 ≤ j
          · have hjlast : j = p.kB - 2 := by omega
            have hRBf : p.redRB = false := by
              cases h : p.redRB
              · rfl
              · exact absurd ⟨hjlast, h⟩ hnoRB
            have hneRp : (p'.kB - 1 == p.kB - 1) = false := by simp; omega
            simp only [hlej, ↓reduceIte, hne0, Bool.false_and, Bool.false_eq_true, hRBf, Bool.and_false, hneRp]
            exact rowIdx_spliceAt_le p.bc j (p'.kB - 1) hlej
          · have hk1 : p'.kB - 1 + 1 = p.kB - 1 := by omega
            have hne0p : (p.kB - 1 == 0) = false := by simp; omega
            simp only [hlej, ↓reduceIte, hne0, Bool.false_and, Bool.false_eq_true, beq_self_eq_true, Bool.true_and,
              hk1, hne0p]
            cases p.redRB
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have h := rowIdx_spliceAt_ge p.bc j (p'.kB - 1) (by omega)
              rw [hbcj, hk1] at h; simp at h; exact h
            · simp only [↓reduceIte, hkC']
        · have hne0 : (k == 0) = false := by simp [hk0]
          have hneR : (k == p'.kB - 1) = false := by simp [hkk]
          simp only [hne0, hneR, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          by_cases hlej : k ≤ j
          · have hneRp : (k == p.kB - 1) = false := by simp; omega
            simp only [hlej, ↓reduceIte, hne0, hneRp, Bool.false_and, Bool.false_eq_true]
            exact rowIdx_spliceAt_le p.bc j k hlej
          · have hne0p : (k + 1 == 0) = false := by simp
            have hneRp : (k + 1 == p.kB - 1) = false := by simp; omega
            simp only [hlej, ↓reduceIte, hne0p, hneRp, Bool.false_and, Bool.false_eq_true]
            have h := rowIdx_spliceAt_ge p.bc j k (by omega)
            rw [hbcj] at h; simp at h; exact h
    let f : Nat → Nat := fun v =>
      if v % 3 == 1 then (if v / 3 ≤ j then v else vertB (v / 3 + 1)) else v
    let g : Nat → Nat := fun v =>
      if v % 3 == 1 then (if v / 3 ≤ j then v else vertB (v / 3 - 1)) else v
    have hfA : ∀ t, f (vertA t) = vertA t := fun t => by
      dsimp only [f]; unfold vertA
      have hm : (3 * t) % 3 = 0 := by omega
      simp [hm]
    have hfB : ∀ k, f (vertB k) = if k ≤ j then vertB k else vertB (k + 1) := fun k => by
      dsimp only [f]; unfold vertB
      have hm : (3 * k + 1) % 3 = 1 := by omega
      have hd : (3 * k + 1) / 3 = k := by omega
      simp [hm, hd]
    have hfC : ∀ s, f (vertC s) = vertC s := fun s => by
      dsimp only [f]; unfold vertC
      have hm : (3 * s + 2) % 3 = 2 := by omega
      simp [hm]
    have emb : SubgraphEmb (cornerGrid p' dLT' dLB' dRT' dRB') G2 := {
      f := f
      g := g
      left_inv := fun x _ => by
        have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
        · rw [hfA]; dsimp only [g]; unfold vertA
          have hm : (3 * (x / 3)) % 3 = 0 := by omega
          simp [hm]
        · rw [hfB]; split
          · rename_i hle; dsimp only [g]; unfold vertB
            have hm : (3 * (x / 3) + 1) % 3 = 1 := by omega
            have hd : (3 * (x / 3) + 1) / 3 = x / 3 := by omega
            simp [hm, hd, hle]
          · rename_i hgt; dsimp only [g]; unfold vertB
            have hm : (3 * (x / 3 + 1) + 1) % 3 = 1 := by omega
            have hd : (3 * (x / 3 + 1) + 1) / 3 = x / 3 + 1 := by omega
            have hnot : ¬(x / 3 + 1 ≤ j) := by omega
            simp [hm, hd, hnot]
        · rw [hfC]; dsimp only [g]; unfold vertC
          have hm : (3 * (x / 3) + 2) % 3 = 2 := by omega
          simp [hm]
      map_mem := fun x hx => by
        rw [mem_cornerGrid_verts] at hx
        have hfx : f x ∈ (spSlantedGrid p).verts := by
          rw [mem_spSlantedGrid_verts]
          have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
          rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] at hx ⊢
          · rw [cornerVert_A] at hx; rw [hfA, spSlantedVert_A]
            unfold SlantedParams.rL SlantedParams.rR; dsimp only [dLT', dRT'] at hx; rw [hkA'] at hx; exact hx
          · rw [cornerVert_B] at hx; rw [hfB]; split <;> (rw [spSlantedVert_B]; dsimp [p', SlantedParams.splice] at hx; omega)
          · rw [cornerVert_C] at hx; rw [hfC, spSlantedVert_C]
            unfold SlantedParams.sL SlantedParams.sR; rw [hdLB_eq] at hx; dsimp only [dRB'] at hx; rw [hkC'] at hx; exact hx
        have hne_w : f x ≠ w := fun h => hw (h ▸ hfx)
        have hne_B1 : f x ≠ vertB (j + 1) := by
          have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
          rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3]
          · rw [hfA]; unfold vertA vertB; omega
          · rw [hfB]; split <;> (unfold vertB; omega)
          · rw [hfC]; unfold vertC vertB; omega
        exact mem_verts_contractIf (mem_verts_contractIf ((mem_applyDeltaY_verts ht).mpr (Or.inr hfx)) hne_w) hne_B1
      map_le := fun x _ y _ => by
        simp only [cornerGrid]
        cases he : cornerEdge p' dLT' dLB' dRT' dRB' x y
        · simp
        · simp only [↓reduceIte]
          have hx3 : x = vertA (x / 3) ∨ x = vertB (x / 3) ∨ x = vertC (x / 3) := by have := div3_add_mod3 x; omega
          have hy3 : y = vertA (y / 3) ∨ y = vertB (y / 3) ∨ y = vertC (y / 3) := by have := div3_add_mod3 y; omega
          rcases hx3 with hx3 | hx3 | hx3 <;> rcases hy3 with hy3 | hy3 | hy3 <;> rw [hx3, hy3] at he ⊢
          · rw [hfA, hfA]; rw [cornerEdge_AA] at he
            exact hkeepG2 _ _ ((spSlantedEdge_AA p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.2.1, he.2.2⟩)
              (by unfold vertA vertB; omega) (by unfold vertA vertB; omega) (by unfold vertA vertB; omega)
          · rw [hfA, hfB]; rw [cornerEdge_AB] at he
            have heT := heffT (y / 3) he.2.1
            split
            · rename_i hle
              by_cases hyj : y / 3 = j
              · rw [hyj] at heT he ⊢; rw [if_pos (Nat.le_refl j)] at heT
                have hxr : x / 3 = r := by rw [← hrj, ← heT]; exact he.2.2
                rw [hxr]; exact hBjAr_G2
              · exact hkeepG2 _ _ ((spSlantedEdge_AB p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                    by dsimp [p', SlantedParams.splice] at he; omega, by rw [if_pos hle] at heT; rw [← heT]; exact he.2.2⟩)
                  (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega)
            · rename_i hgt
              exact hkeepG2 _ _ ((spSlantedEdge_AB p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                  by dsimp [p', SlantedParams.splice] at he; omega, by rw [if_neg hgt] at heT; rw [← heT]; exact he.2.2⟩)
                (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega)
          · rw [hfA, hfC]; rw [cornerEdge_AC] at he
            exact hkeepG2 _ _ ((spSlantedEdge_AC p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                by unfold SlantedParams.sL SlantedParams.sR; rw [hdLB_eq] at he; dsimp [dRB'] at he; rw [hkC'] at he; exact he.2.1,
                by rw [hkA', hkC'] at he; exact he.2.2⟩)
              (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
          · rw [hfB, hfA, G2.symm]; rw [cornerEdge_symm, cornerEdge_AB] at he
            have heT := heffT (x / 3) he.2.1
            split
            · rename_i hle
              by_cases hxj : x / 3 = j
              · rw [hxj] at heT he ⊢; rw [if_pos (Nat.le_refl j)] at heT
                have hyr : y / 3 = r := by rw [← hrj, ← heT]; exact he.2.2
                rw [hyr]; exact hBjAr_G2
              · exact hkeepG2 _ _ ((spSlantedEdge_AB p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                    by dsimp [p', SlantedParams.splice] at he; omega, by rw [if_pos hle] at heT; rw [← heT]; exact he.2.2⟩)
                  (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega)
            · rename_i hgt
              exact hkeepG2 _ _ ((spSlantedEdge_AB p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                  by dsimp [p', SlantedParams.splice] at he; omega, by rw [if_neg hgt] at heT; rw [← heT]; exact he.2.2⟩)
                (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega)
          · rw [hfB, hfB]; rw [cornerEdge_BB] at he
            split <;> split
            · exact hkeepG2 _ _ ((spSlantedEdge_BB p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                  by dsimp [p', SlantedParams.splice] at he; omega, he.2.2⟩)
                (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega)
            · have hxj : x / 3 = j := by omega
              have hyj : y / 3 = j + 1 := by omega
              rw [hxj, hyj]
              exact hmergeBj1_G2 (vertB (j + 2))
                ((spSlantedEdge_BB p (j + 1) (j + 2)).mpr ⟨by omega, by dsimp [p', SlantedParams.splice] at he; omega, Or.inl rfl⟩)
                (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertB; omega)
            · have hyj : y / 3 = j := by omega
              have hxj : x / 3 = j + 1 := by omega
              rw [hxj, hyj, G2.symm]
              exact hmergeBj1_G2 (vertB (j + 2))
                ((spSlantedEdge_BB p (j + 1) (j + 2)).mpr ⟨by omega, by dsimp [p', SlantedParams.splice] at he; omega, Or.inl rfl⟩)
                (by unfold vertA vertB; omega) (by unfold vertB; omega) (by unfold vertB; omega)
            · exact hkeepG2 _ _ ((spSlantedEdge_BB p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                  by dsimp [p', SlantedParams.splice] at he; omega, by omega⟩)
                (by unfold vertB; omega) (by unfold vertB; omega) (by unfold vertA vertB; omega)
          · rw [hfB, hfC]; rw [cornerEdge_BC] at he
            have heB := heffB (x / 3) he.1
            split
            · rename_i hle
              exact hkeepG2 _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                  by unfold SlantedParams.sL SlantedParams.sR; rw [hdLB_eq] at he; dsimp [dRB'] at he; rw [hkC'] at he; exact he.2.1,
                  by rw [if_pos hle] at heB; rw [← heB]; exact he.2.2⟩)
                (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
            · rename_i hgt
              exact hkeepG2 _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                  by unfold SlantedParams.sL SlantedParams.sR; rw [hdLB_eq] at he; dsimp [dRB'] at he; rw [hkC'] at he; exact he.2.1,
                  by rw [if_neg hgt] at heB; rw [← heB]; exact he.2.2⟩)
                (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
          · rw [hfC, hfA, G2.symm]; rw [cornerEdge_symm, cornerEdge_AC] at he
            exact hkeepG2 _ _ ((spSlantedEdge_AC p _ _).mpr ⟨by unfold SlantedParams.rL SlantedParams.rR; dsimp [dLT', dRT'] at he; rw [hkA'] at he; exact he.1,
                by unfold SlantedParams.sL SlantedParams.sR; rw [hdLB_eq] at he; dsimp [dRB'] at he; rw [hkC'] at he; exact he.2.1,
                by rw [hkA', hkC'] at he; exact he.2.2⟩)
              (by unfold vertA vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
          · rw [hfC, hfB, G2.symm]; rw [cornerEdge_symm, cornerEdge_BC] at he
            have heB := heffB (y / 3) he.1
            split
            · rename_i hle
              exact hkeepG2 _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                  by unfold SlantedParams.sL SlantedParams.sR; rw [hdLB_eq] at he; dsimp [dRB'] at he; rw [hkC'] at he; exact he.2.1,
                  by rw [if_pos hle] at heB; rw [← heB]; exact he.2.2⟩)
                (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
            · rename_i hgt
              exact hkeepG2 _ _ ((spSlantedEdge_BC p _ _).mpr ⟨by dsimp [p', SlantedParams.splice] at he; omega,
                  by unfold SlantedParams.sL SlantedParams.sR; rw [hdLB_eq] at he; dsimp [dRB'] at he; rw [hkC'] at he; exact he.2.1,
                  by rw [if_neg hgt] at heB; rw [← heB]; exact he.2.2⟩)
                (by unfold vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertB vertC; omega)
          · rw [hfC, hfC]; rw [cornerEdge_CC] at he
            exact hkeepG2 _ _ ((spSlantedEdge_CC p _ _).mpr ⟨by unfold SlantedParams.sL SlantedParams.sR; rw [hdLB_eq] at he; dsimp [dRB'] at he; rw [hkC'] at he; exact he.1,
                by unfold SlantedParams.sL SlantedParams.sR; rw [hdLB_eq] at he; dsimp [dRB'] at he; rw [hkC'] at he; exact he.2.1, he.2.2⟩)
              (by unfold vertC vertB; omega) (by unfold vertC vertB; omega) (by unfold vertA vertC; omega)
    }
    have hcor := canReduceIn_of_subgraphEmb emb hG2
    exact (canReduceIn_cornerGrid_iff_sp hs5' hdLT hdLB hdRT hdRB).mp hcor

/-- Helper: top triangle `{vertA r, vertB j, vertB (j + 1)}` closure (dispatches D1a, D1b-left, D1b-right). -/
private theorem spSlantedGrid_deltaY_ABB {p : SlantedParams} (hs : 6 ≤ p.score)
    {r j w m : Nat} (hw : w ∉ (spSlantedGrid p).verts)
    (ht : (spSlantedGrid p).IsTriangle (vertA r) (vertB j) (vertB (j + 1)))
    (hred : CanReduceIn ((spSlantedGrid p).applyDeltaY (vertA r) (vertB j) (vertB (j + 1)) w ht) m) :
    ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have heAB1 : spSlantedEdge p (vertA r) (vertB j) = true := by
    have h := ht.2.2.2.1; simp only [spSlantedGrid] at h; cases hc : spSlantedEdge p (vertA r) (vertB j) <;> simp [hc] at h; rfl
  have heAB2 : spSlantedEdge p (vertA r) (vertB (j + 1)) = true := by
    have h := ht.2.2.2.2.2; simp only [spSlantedGrid] at h; rw [spSlantedEdge_symm] at h
    cases hc : spSlantedEdge p (vertA r) (vertB (j + 1)) <;> simp [hc] at h; rfl
  rw [spSlantedEdge_AB] at heAB1 heAB2
  have hj1 : j + 1 < p.kB := heAB2.2.1
  have hrj : p.effTop j = r := heAB1.2.2.symm
  have hrj1 : p.effTop (j + 1) = r := heAB2.2.2.symm
  -- Must have `3 ≤ p.kB` (if `kB = 2`, then `effTop 0 = effTop 1` forces `score ≤ 5`)!
  have hkB3 : 3 ≤ p.kB := by
    by_cases hk2 : p.kB = 2
    · exfalso
      have hj0 : j = 0 := by omega
      subst hj0
      have hkC2 : p.kC ≤ 2 := by unfold SlantedParams.kC; rw [hk2]; simp [rowIdx]; cases p.bc 0 <;> simp
      cases htc0 : p.tc 0
      · have hkA2 : p.kA = 2 := by unfold SlantedParams.kA; rw [hk2]; simp [rowIdx, htc0]
        have heq01 : p.effTop 0 = p.effTop 1 := by simpa using hrj.trans hrj1.symm
        unfold SlantedParams.effTop at heq01; rw [hk2, hkA2] at heq01; simp [rowIdx, htc0] at heq01
        cases hLT : p.redLT <;> cases hRT : p.redRT <;> simp [hLT, hRT] at heq01
        · unfold SlantedParams.redRT at hRT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRT
          unfold SlantedParams.score at hs; rw [hRT.1, hkA2] at hs; cases hcL : p.cL <;> simp [hcL] at hs <;> omega
        · unfold SlantedParams.redLT at hLT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLT
          unfold SlantedParams.score at hs; rw [hLT.1, hkA2] at hs; cases hcR : p.cR <;> simp [hcR] at hs <;> omega
      · have hkA1 : p.kA = 1 := by unfold SlantedParams.kA; rw [hk2]; simp [rowIdx, htc0]
        unfold SlantedParams.score at hs; rw [hkA1] at hs; cases hcL : p.cL <;> cases hcR : p.cR <;> simp [hcL, hcR] at hs <;> omega
    · have := p.hkB; omega
  -- Case split: `j = 0 ∧ p.redLT = true`, `j = p.kB - 2 ∧ p.redRT = true`, or `p.tc j = true`!
  by_cases hj0LT : j = 0 ∧ p.redLT = true
  · rcases hj0LT with ⟨rfl, hLT⟩
    have hr1 : r = 1 := by rw [← hrj, p.effTop_zero]; unfold SlantedParams.rL; rw [hLT]; rfl
    subst hr1
    exact deltaY_sp_tri_left hs hkB3 hLT hw ht hred
  · by_cases hjkRT : j = p.kB - 2 ∧ p.redRT = true
    · rcases hjkRT with ⟨rfl, hRT⟩
      -- Mirror via `spSlantedGrid_flipLRIso p` to `deltaY_sp_tri_left`!
      obtain ⟨w', hw', ht2, hred2⟩ := canReduceIn_deltaY_of_iso (spSlantedGrid_flipLRIso p) ht hw hred
      have hLT' : p.flipLR.redLT = true := by rw [p.flipLR_redLT]; exact hRT
      have hr_val : r = p.kA - 2 := by
        rw [← hrj1]; unfold SlantedParams.effTop
        have h2 : p.kB - 2 + 1 = p.kB - 1 := by omega
        rw [h2]
        have h1 : (p.kB - 1 == 0) = false := by simp; omega
        simp [h1, hRT]
      have ha_map : (spSlantedGrid_flipLRIso p).toFun (vertA r) = vertA 1 := by
        change flipLRVert p (vertA r) = vertA 1; rw [flipLRVert_A, hr_val]
        have hkA2 : 2 ≤ p.kA := by
          unfold SlantedParams.redRT at hRT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRT
          unfold SlantedParams.kA; have hst : p.kB - 1 = (p.kB - 2) + 1 := by omega
          rw [hst, rowIdx, hRT.2]; simp
        congr 1; omega
      have hb_map : (spSlantedGrid_flipLRIso p).toFun (vertB (p.kB - 2)) = vertB 1 := by
        change flipLRVert p (vertB (p.kB - 2)) = vertB 1; rw [flipLRVert_B]; congr 1; omega
      have hc_map : (spSlantedGrid_flipLRIso p).toFun (vertB (p.kB - 2 + 1)) = vertB 0 := by
        change flipLRVert p (vertB (p.kB - 2 + 1)) = vertB 0; rw [flipLRVert_B]; congr 1; omega
      obtain ⟨ht3, hred3⟩ := canReduceIn_deltaY_cast ha_map hb_map hc_map ht2 hred2
      have ht4 : (spSlantedGrid p.flipLR).IsTriangle (vertA 1) (vertB 0) (vertB 1) :=
        ⟨ht3.2.2.1.symm, ht3.2.1.symm, ht3.1.symm,
         by rw [(spSlantedGrid p.flipLR).symm]; exact ht3.2.2.2.2.2,
         by rw [(spSlantedGrid p.flipLR).symm]; exact ht3.2.2.2.2.1,
         by rw [(spSlantedGrid p.flipLR).symm]; exact ht3.2.2.2.1⟩
      have heq_G : (spSlantedGrid p.flipLR).applyDeltaY (vertA 1) (vertB 1) (vertB 0) w' ht3 =
          (spSlantedGrid p.flipLR).applyDeltaY (vertA 1) (vertB 0) (vertB 1) w' ht4 :=
        applyDeltaY_eq_of_set_eq ht3 ht4 (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
      rw [heq_G] at hred3
      have hres := deltaY_sp_tri_left (p := p.flipLR) (by rw [p.flipLR_score]; exact hs) hkB3 hLT' hw' ht4 hred3
      rw [p.flipLR_score] at hres; exact hres
    · -- Must have `p.tc j = true`!
      have htcj : p.tc j = true := by
        have h1 : p.effTop j = rowIdx p.tc j := by
          unfold SlantedParams.effTop
          have hL : (j == 0 && p.redLT) = false := by
            cases hj0 : (j == 0) <;> cases hLT : p.redLT <;> simp at hj0 ⊢
            exact absurd ⟨hj0, hLT⟩ hj0LT
          have hR : (j == p.kB - 1) = false := by simp; omega
          simp [hL, hR]
        have h2 : p.effTop (j + 1) = rowIdx p.tc (j + 1) := by
          unfold SlantedParams.effTop
          have hL : (j + 1 == 0) = false := by simp
          have hR : (j + 1 == p.kB - 1 && p.redRT) = false := by
            cases hjk : (j + 1 == p.kB - 1) <;> cases hRT : p.redRT <;> simp at hjk ⊢
            exact absurd ⟨by omega, hRT⟩ hjkRT
          simp [hL, hR]
        have heq : rowIdx p.tc j = rowIdx p.tc (j + 1) := by omega
        simp only [rowIdx] at heq
        cases h : p.tc j <;> simp [h] at heq; rfl
      by_cases hRB : j = p.kB - 2 ∧ p.redRB = true
      · -- Mirror via `spSlantedGrid_flipLRIso p` so `j' = 0 ≠ p.kB - 2`!
        obtain ⟨w', hw', ht2, hred2⟩ := canReduceIn_deltaY_of_iso (spSlantedGrid_flipLRIso p) ht hw hred
        have ha_map : (spSlantedGrid_flipLRIso p).toFun (vertA r) = vertA (p.kA - 1 - r) := flipLRVert_A p r
        have hb_map : (spSlantedGrid_flipLRIso p).toFun (vertB j) = vertB 1 := by
          change flipLRVert p (vertB j) = vertB 1; rw [flipLRVert_B]; congr 1; omega
        have hc_map : (spSlantedGrid_flipLRIso p).toFun (vertB (j + 1)) = vertB 0 := by
          change flipLRVert p (vertB (j + 1)) = vertB 0; rw [flipLRVert_B]; congr 1; omega
        obtain ⟨ht3, hred3⟩ := canReduceIn_deltaY_cast ha_map hb_map hc_map ht2 hred2
        have ht4 : (spSlantedGrid p.flipLR).IsTriangle (vertA (p.kA - 1 - r)) (vertB 0) (vertB 1) :=
          ⟨ht3.2.2.1.symm, ht3.2.1.symm, ht3.1.symm,
           by rw [(spSlantedGrid p.flipLR).symm]; exact ht3.2.2.2.2.2,
           by rw [(spSlantedGrid p.flipLR).symm]; exact ht3.2.2.2.2.1,
           by rw [(spSlantedGrid p.flipLR).symm]; exact ht3.2.2.2.1⟩
        have heq_G : (spSlantedGrid p.flipLR).applyDeltaY (vertA (p.kA - 1 - r)) (vertB 1) (vertB 0) w' ht3 =
            (spSlantedGrid p.flipLR).applyDeltaY (vertA (p.kA - 1 - r)) (vertB 0) (vertB 1) w' ht4 :=
          applyDeltaY_eq_of_set_eq ht3 ht4 (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
        rw [heq_G] at hred3
        have htc0' : p.flipLR.tc 0 = true := by
          unfold SlantedParams.flipLR; dsimp only; rw [show p.kB - 2 - 0 = j by omega]; exact htcj
        have he1' : spSlantedEdge p.flipLR (vertA (p.kA - 1 - r)) (vertB 0) = true := by
          have h := ht4.2.2.2.1; simp only [spSlantedGrid] at h; cases hc : spSlantedEdge p.flipLR _ _ <;> simp [hc] at h; rfl
        have he2' : spSlantedEdge p.flipLR (vertA (p.kA - 1 - r)) (vertB 1) = true := by
          have h := ht4.2.2.2.2.2; simp only [spSlantedGrid] at h; rw [spSlantedEdge_symm] at h
          cases hc : spSlantedEdge p.flipLR _ _ <;> simp [hc] at h; rfl
        rw [spSlantedEdge_AB] at he1' he2'
        have hres := deltaY_slanted_tri (p := p.flipLR) (by rw [p.flipLR_score]; exact hs) hkB3
          (by dsimp [SlantedParams.flipLR]; omega) htc0' (by dsimp [SlantedParams.flipLR]; omega)
          he1'.2.2.symm he2'.2.2.symm hw' ht4 hred3
        rw [p.flipLR_score] at hres; exact hres
      · exact deltaY_slanted_tri hs hkB3 (by omega) htcj hRB hrj hrj1 hw ht hred

/-- Helper: cap triangle `{vertA r, vertB j, vertC s}` closure (dispatches left/right cap via `flipLR`). -/
private theorem spSlantedGrid_deltaY_ABC {p : SlantedParams} (hs : 6 ≤ p.score)
    {r j s w m : Nat} (hw : w ∉ (spSlantedGrid p).verts)
    (ht : (spSlantedGrid p).IsTriangle (vertA r) (vertB j) (vertC s))
    (hred : CanReduceIn ((spSlantedGrid p).applyDeltaY (vertA r) (vertB j) (vertC s) w ht) m) :
    ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have heAB : spSlantedEdge p (vertA r) (vertB j) = true := by
    have h := ht.2.2.2.1; simp only [spSlantedGrid] at h; cases hc : spSlantedEdge p _ _ <;> simp [hc] at h; rfl
  have heAC : spSlantedEdge p (vertA r) (vertC s) = true := by
    have h := ht.2.2.2.2.2; simp only [spSlantedGrid] at h; rw [spSlantedEdge_symm] at h
    cases hc : spSlantedEdge p _ _ <;> simp [hc] at h; rfl
  rw [spSlantedEdge_AB] at heAB
  rw [spSlantedEdge_AC] at heAC
  rcases heAC.2.2 with ⟨hcL, rfl, rfl⟩ | ⟨hcR, rfl, rfl⟩
  · exact deltaY_cap_left hs hcL heAB.2.1 hw ht hred
  · -- Mirror via `spSlantedGrid_flipLRIso p` to `deltaY_cap_left`!
    obtain ⟨w', hw', ht2, hred2⟩ := canReduceIn_deltaY_of_iso (spSlantedGrid_flipLRIso p) ht hw hred
    have ha_map : (spSlantedGrid_flipLRIso p).toFun (vertA (p.kA - 1)) = vertA 0 := by
      change flipLRVert p (vertA (p.kA - 1)) = vertA 0; rw [flipLRVert_A]; congr 1; omega
    have hb_map : (spSlantedGrid_flipLRIso p).toFun (vertB j) = vertB (p.kB - 1 - j) := flipLRVert_B p j
    have hc_map : (spSlantedGrid_flipLRIso p).toFun (vertC (p.kC - 1)) = vertC 0 := by
      change flipLRVert p (vertC (p.kC - 1)) = vertC 0; rw [flipLRVert_C]; congr 1; omega
    obtain ⟨ht3, hred3⟩ := canReduceIn_deltaY_cast ha_map hb_map hc_map ht2 hred2
    have hres := deltaY_cap_left (p := p.flipLR) (by rw [p.flipLR_score]; exact hs) hcR
      (by dsimp [SlantedParams.flipLR]; have := heAB.2.1; omega) hw' ht3 hred3
    rw [p.flipLR_score] at hres; exact hres

/-- Helper: permute triangle `{a, b, c}` to `{a', b', c'}` when they have the same underlying 3-element set. -/
private theorem canReduceIn_deltaY_perm {G : Multigraph} {a b c a' b' c' w m : Nat}
    (ht : G.IsTriangle a b c) (ht' : G.IsTriangle a' b' c')
    (hset : ∀ x, (x = a ∨ x = b ∨ x = c) ↔ (x = a' ∨ x = b' ∨ x = c'))
    (hred : CanReduceIn (G.applyDeltaY a b c w ht) m) :
    CanReduceIn (G.applyDeltaY a' b' c' w ht') m := by
  rw [← applyDeltaY_eq_of_set_eq ht ht' hset]; exact hred

/-- **Lemma B2 (Δ-Y half)**: Every Δ-Y move on `spSlantedGrid p` (with `6 ≤ p.score`) yields a graph
    containing `spSlantedGrid p'` as a minor with `p.score ≤ p'.score + 1`. -/
theorem spSlantedGrid_deltaY_closure {p : SlantedParams} (hs : 6 ≤ p.score)
    {a b c w m : Nat} (ht : (spSlantedGrid p).IsTriangle a b c)
    (hw : w ∉ (spSlantedGrid p).verts)
    (hred : CanReduceIn ((spSlantedGrid p).applyDeltaY a b c w ht) m) :
    ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
  have hedge : ∀ u v, 0 < (spSlantedGrid p).mult u v → spSlantedEdge p u v = true := fun u v h => by
    simp only [spSlantedGrid] at h; cases hc : spSlantedEdge p u v <;> simp [hc] at h; rfl
  -- Helper: dispatch when we have a triangle `(vertA r, vertB j₁, vertB j₂)`
  have hABB : ∀ r j₁ j₂ (ht' : (spSlantedGrid p).IsTriangle (vertA r) (vertB j₁) (vertB j₂)),
      CanReduceIn ((spSlantedGrid p).applyDeltaY (vertA r) (vertB j₁) (vertB j₂) w ht') m →
      ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
    intro r j₁ j₂ ht' hred'
    have hBB := (spSlantedEdge_BB p j₁ j₂).mp (hedge _ _ ht'.2.2.2.2.1)
    rcases hBB.2.2 with rfl | rfl
    · exact spSlantedGrid_deltaY_ABB hs hw ht' hred'
    · have ht'' : (spSlantedGrid p).IsTriangle (vertA r) (vertB j₂) (vertB (j₂ + 1)) :=
        ⟨ht'.2.2.1.symm, ht'.2.1.symm, ht'.1.symm,
         by rw [(spSlantedGrid p).symm]; exact ht'.2.2.2.2.2,
         by rw [(spSlantedGrid p).symm]; exact ht'.2.2.2.2.1,
         by rw [(spSlantedGrid p).symm]; exact ht'.2.2.2.1⟩
      exact spSlantedGrid_deltaY_ABB hs hw ht''
        (canReduceIn_deltaY_perm ht' ht'' (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)) hred')
  -- Helper: dispatch `(vertC s, vertB j₁, vertB j₂)` via `flipTB`!
  have hCBB : ∀ s j₁ j₂ (ht' : (spSlantedGrid p).IsTriangle (vertC s) (vertB j₁) (vertB j₂)),
      CanReduceIn ((spSlantedGrid p).applyDeltaY (vertC s) (vertB j₁) (vertB j₂) w ht') m →
      ∃ p' : SlantedParams, p.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
    intro s j₁ j₂ ht' hred'
    obtain ⟨w', hw', ht2, hred2⟩ := canReduceIn_deltaY_of_iso (spSlantedGrid_flipTBIso p) ht' hw hred'
    obtain ⟨ht3, hred3⟩ := canReduceIn_deltaY_cast (flipTBVert_C s) (flipTBVert_B j₁) (flipTBVert_B j₂) ht2 hred2
    have hBB := (spSlantedEdge_BB p.flipTB j₁ j₂).mp (by
      have h := ht3.2.2.2.2.1; simp only [spSlantedGrid] at h; cases hc : spSlantedEdge p.flipTB _ _ <;> simp [hc] at h; rfl)
    have hsf : 6 ≤ p.flipLR.score := by rw [p.flipLR_score]; exact hs
    have hres : ∃ p' : SlantedParams, p.flipTB.score ≤ p'.score + 1 ∧ CanReduceIn (spSlantedGrid p') m := by
      rcases hBB.2.2 with rfl | rfl
      · exact spSlantedGrid_deltaY_ABB (by rw [p.flipTB_score]; exact hs) hw' ht3 hred3
      · have ht'' : (spSlantedGrid p.flipTB).IsTriangle (vertA s) (vertB j₂) (vertB (j₂ + 1)) :=
          ⟨ht3.2.2.1.symm, ht3.2.1.symm, ht3.1.symm,
           by rw [(spSlantedGrid p.flipTB).symm]; exact ht3.2.2.2.2.2,
           by rw [(spSlantedGrid p.flipTB).symm]; exact ht3.2.2.2.2.1,
           by rw [(spSlantedGrid p.flipTB).symm]; exact ht3.2.2.2.1⟩
        exact spSlantedGrid_deltaY_ABB (by rw [p.flipTB_score]; exact hs) hw' ht''
          (canReduceIn_deltaY_perm ht3 ht'' (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)) hred3)
    rw [p.flipTB_score] at hres; exact hres
  -- Helper: impossible `(A r₁, A r₂, C s)` triangle when `6 ≤ p.score`
  have hnoAAC : ∀ r₁ r₂ s, ¬ (spSlantedGrid p).IsTriangle (vertA r₁) (vertA r₂) (vertC s) := by
    intro r₁ r₂ s h
    have e1 := (spSlantedEdge_AA p r₁ r₂).mp (hedge _ _ h.2.2.2.1)
    have e2 := (spSlantedEdge_AC p r₂ s).mp (hedge _ _ h.2.2.2.2.1)
    have e3 := (spSlantedEdge_AC p r₁ s).mp (by rw [spSlantedEdge_symm]; exact hedge _ _ h.2.2.2.2.2)
    have hne : r₁ ≠ r₂ := by intro heq; exact h.1 (congrArg vertA heq)
    rcases e2.2.2 with ⟨hcL, hr2, hs0⟩ | ⟨hcR, hr2, hsR⟩ <;>
    rcases e3.2.2 with ⟨hcL', hr1, hs0'⟩ | ⟨hcR', hr1, hsR'⟩
    · omega
    · have hkC1 : p.kC = 1 := by have := p.kC_pos; omega
      have hkA2 : p.kA = 2 := by have := p.kA_pos; omega
      unfold SlantedParams.score at hs; rw [hcL, hcR'] at hs; simp at hs; omega
    · have hkC1 : p.kC = 1 := by have := p.kC_pos; omega
      have hkA2 : p.kA = 2 := by have := p.kA_pos; omega
      unfold SlantedParams.score at hs; rw [hcL', hcR] at hs; simp at hs; omega
    · omega
  -- Helper: impossible `(C s₁, C s₂, A r)` triangle when `6 ≤ p.score`
  have hnoCCA : ∀ s₁ s₂ r, ¬ (spSlantedGrid p).IsTriangle (vertC s₁) (vertC s₂) (vertA r) := by
    intro s₁ s₂ r h
    have e1 := (spSlantedEdge_CC p s₁ s₂).mp (hedge _ _ h.2.2.2.1)
    have e2 := (spSlantedEdge_AC p r s₂).mp (by rw [spSlantedEdge_symm]; exact hedge _ _ h.2.2.2.2.1)
    have e3 := (spSlantedEdge_AC p r s₁).mp (hedge _ _ h.2.2.2.2.2)
    have hne : s₁ ≠ s₂ := by intro heq; exact h.1 (congrArg vertC heq)
    rcases e2.2.2 with ⟨hcL, hr0, hs2⟩ | ⟨hcR, hrR, hs2⟩ <;>
    rcases e3.2.2 with ⟨hcL', hr0', hs1⟩ | ⟨hcR', hrR', hs1⟩
    · omega
    · have hkA1 : p.kA = 1 := by have := p.kA_pos; omega
      have hkC2 : p.kC = 2 := by have := p.kC_pos; omega
      unfold SlantedParams.score at hs; rw [hcL, hcR'] at hs; simp at hs; omega
    · have hkA1 : p.kA = 1 := by have := p.kA_pos; omega
      have hkC2 : p.kC = 2 := by have := p.kC_pos; omega
      unfold SlantedParams.score at hs; rw [hcL', hcR] at hs; simp at hs; omega
    · omega
  -- Helper: transpose / rotate `IsTriangle`
  have hrot : ∀ {x y z}, (spSlantedGrid p).IsTriangle x y z → (spSlantedGrid p).IsTriangle y z x :=
    fun h => ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩
  have hswap : ∀ {x y z}, (spSlantedGrid p).IsTriangle x y z → (spSlantedGrid p).IsTriangle y x z :=
    fun h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm,
      by rw [(spSlantedGrid p).symm]; exact h.2.2.2.1,
      by rw [(spSlantedGrid p).symm]; exact h.2.2.2.2.2,
      by rw [(spSlantedGrid p).symm]; exact h.2.2.2.2.1⟩
  -- Split `a, b, c` into their rows (27 cases, all trivial!)
  obtain ⟨ia, hia⟩ : ∃ i, a = vertA i ∨ a = vertB i ∨ a = vertC i := ⟨a / 3, by have := div3_add_mod3 a; omega⟩
  obtain ⟨ib, hib⟩ : ∃ i, b = vertA i ∨ b = vertB i ∨ b = vertC i := ⟨b / 3, by have := div3_add_mod3 b; omega⟩
  obtain ⟨ic, hic⟩ : ∃ i, c = vertA i ∨ c = vertB i ∨ c = vertC i := ⟨c / 3, by have := div3_add_mod3 c; omega⟩
  rcases hia with rfl | rfl | rfl <;> rcases hib with rfl | rfl | rfl <;> rcases hic with rfl | rfl | rfl
  · -- AAA
    exfalso
    have e1 := (spSlantedEdge_AA p ia ib).mp (hedge _ _ ht.2.2.2.1)
    have e2 := (spSlantedEdge_AA p ib ic).mp (hedge _ _ ht.2.2.2.2.1)
    have e3 := (spSlantedEdge_AA p ic ia).mp (hedge _ _ ht.2.2.2.2.2)
    omega
  · -- AAB
    exfalso
    have e2 := (spSlantedEdge_AB p ib ic).mp (hedge _ _ ht.2.2.2.2.1)
    have e3 := (spSlantedEdge_AB p ia ic).mp (by rw [spSlantedEdge_symm]; exact hedge _ _ ht.2.2.2.2.2)
    exact ht.1 (congrArg vertA (by omega))
  · -- AAC
    exact absurd ht (hnoAAC ia ib ic)
  · -- ABA
    exfalso
    have e1 := (spSlantedEdge_AB p ia ib).mp (hedge _ _ ht.2.2.2.1)
    have e2 := (spSlantedEdge_AB p ic ib).mp (by rw [spSlantedEdge_symm]; exact hedge _ _ ht.2.2.2.2.1)
    exact ht.2.2.1 (congrArg vertA (by omega))
  · -- ABB
    exact hABB ia ib ic ht hred
  · -- ABC
    exact spSlantedGrid_deltaY_ABC hs hw ht hred
  · -- ACA
    exact absurd (hrot (hrot ht)) (hnoAAC ic ia ib)
  · -- ACB
    have ht' := hswap (hrot ht) -- wait: (A, B, C) from (A, C, B) = hrot (hswap (hrot (hrot ht)))
    have ht'' : (spSlantedGrid p).IsTriangle (vertA ia) (vertB ic) (vertC ib) :=
      ⟨ht.2.2.1.symm, ht.2.1.symm, ht.1.symm,
       by rw [(spSlantedGrid p).symm]; exact ht.2.2.2.2.2,
       by rw [(spSlantedGrid p).symm]; exact ht.2.2.2.2.1,
       by rw [(spSlantedGrid p).symm]; exact ht.2.2.2.1⟩
    exact spSlantedGrid_deltaY_ABC hs hw ht''
      (canReduceIn_deltaY_perm ht ht'' (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)) hred)
  · -- ACC
    exact absurd (hrot ht) (hnoCCA ib ic ia)
  · -- BAA
    exfalso
    have e1 := (spSlantedEdge_AB p ib ia).mp (by rw [spSlantedEdge_symm]; exact hedge _ _ ht.2.2.2.1)
    have e3 := (spSlantedEdge_AB p ic ia).mp (hedge _ _ ht.2.2.2.2.2)
    exact ht.2.1 (congrArg vertA (by omega))
  · -- BAB
    have ht' := hrot ht
    exact hABB ib ic ia ht'
      (canReduceIn_deltaY_perm ht ht' (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)) hred)
  · -- BAC
    have ht' := hswap ht
    exact spSlantedGrid_deltaY_ABC hs hw ht'
      (canReduceIn_deltaY_perm ht ht' (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)) hred)
  · -- BBA
    have ht' := hrot (hrot ht)
    exact hABB ic ia ib ht'
      (canReduceIn_deltaY_perm ht ht' (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)) hred)
  · -- BBB
    exfalso
    have e1 := (spSlantedEdge_BB p ia ib).mp (hedge _ _ ht.2.2.2.1)
    have e2 := (spSlantedEdge_BB p ib ic).mp (hedge _ _ ht.2.2.2.2.1)
    have e3 := (spSlantedEdge_BB p ic ia).mp (hedge _ _ ht.2.2.2.2.2)
    omega
  · -- BBC
    have ht' := hrot (hrot ht)
    exact hCBB ic ia ib ht'
      (canReduceIn_deltaY_perm ht ht' (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)) hred)
  · -- BCA
    have ht' := hrot (hrot ht)
    have ht'' := hswap ht'
    have ht3 : (spSlantedGrid p).IsTriangle (vertA ic) (vertB ia) (vertC ib) := hrot (hrot ht)
    exact spSlantedGrid_deltaY_ABC hs hw ht3
      (canReduceIn_deltaY_perm ht ht3 (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)) hred)
  · -- BCB
    have ht' := hrot ht
    exact hCBB ib ic ia ht'
      (canReduceIn_deltaY_perm ht ht' (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)) hred)
  · -- BCC
    exfalso
    have e1 := (spSlantedEdge_BC p ia ib).mp (hedge _ _ ht.2.2.2.1)
    have e3 := (spSlantedEdge_BC p ia ic).mp (by rw [spSlantedEdge_symm]; exact hedge _ _ ht.2.2.2.2.2)
    exact ht.2.1 (congrArg vertC (by omega))
  · -- CAA
    exact absurd (hrot ht) (hnoAAC ib ic ia)
  · -- CAB
    have ht' := hrot ht
    exact spSlantedGrid_deltaY_ABC hs hw ht'
      (canReduceIn_deltaY_perm ht ht' (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)) hred)
  · -- CAC
    exact absurd (hrot (hrot ht)) (hnoCCA ic ia ib)
  · -- CBA
    have ht' : (spSlantedGrid p).IsTriangle (vertA ic) (vertB ib) (vertC ia) :=
      ⟨ht.2.1.symm, ht.1.symm, ht.2.2.1.symm,
       by rw [(spSlantedGrid p).symm]; exact ht.2.2.2.2.1,
       by rw [(spSlantedGrid p).symm]; exact ht.2.2.2.1,
       by rw [(spSlantedGrid p).symm]; exact ht.2.2.2.2.2⟩
    exact spSlantedGrid_deltaY_ABC hs hw ht'
      (canReduceIn_deltaY_perm ht ht' (by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)) hred)
  · -- CBB
    exact hCBB ia ib ic ht hred
  · -- CBC
    exfalso
    have e1 := (spSlantedEdge_BC p ib ia).mp (by rw [spSlantedEdge_symm]; exact hedge _ _ ht.2.2.2.1)
    have e2 := (spSlantedEdge_BC p ib ic).mp (hedge _ _ ht.2.2.2.2.1)
    exact ht.2.2.1 (congrArg vertC (by omega))
  · -- CCA
    exact absurd ht (hnoCCA ia ib ic)
  · -- CCB
    exfalso
    have e2 := (spSlantedEdge_BC p ic ib).mp (by rw [spSlantedEdge_symm]; exact hedge _ _ ht.2.2.2.2.1)
    have e3 := (spSlantedEdge_BC p ic ia).mp (hedge _ _ ht.2.2.2.2.2)
    exact ht.1 (congrArg vertC (by omega))
  · -- CCC
    exfalso
    have e1 := (spSlantedEdge_CC p ia ib).mp (hedge _ _ ht.2.2.2.1)
    have e2 := (spSlantedEdge_CC p ib ic).mp (hedge _ _ ht.2.2.2.2.1)
    have e3 := (spSlantedEdge_CC p ic ia).mp (hedge _ _ ht.2.2.2.2.2)
    omega

end LemmaB2

/-! ## Section 4c: Main Lower Bound and Exact Length Theorem `grid3k_L_eq` -/

section MainTheorem

open ReduceIt.OptimalYDelta ReduceIt.UnrestrictedExact

/-- **Slanted 3-Row Grid Lower Bound**: Every slanted grid `slantedGrid p` requires at least
    `Φ(p) = p.score - 4` unrestricted Y-Δ / Δ-Y steps to reduce! -/
theorem slantedGrid_L_ge : ∀ m (p : SlantedParams),
    CanReduceIn (slantedGrid p) m → p.score ≤ m + 4 := by
  intro m
  induction m with
  | zero =>
      intro p h
      by_cases hs5 : 5 ≤ p.score
      · exact absurd h (slantedGrid_not_canReduceIn_zero p.kB p rfl hs5)
      · omega
  | succ m ih =>
      intro p h
      by_cases hs6 : 6 ≤ p.score
      · have hs5 : 5 ≤ p.score := by omega
        have hsp : CanReduceIn (spSlantedGrid p) (m + 1) :=
          (canReduceIn_slantedGrid_iff_sp hs5).mp h
        obtain ⟨G', hstep, hred⟩ :=
          ydStep_of_spReduced_canReduceIn_succ (spSlantedGrid_isSPReduced hs6) hsp
        cases hstep with
        | yDelta hys =>
            cases hys with
            | yDelta v a b c hw =>
                rcases spSlantedGrid_yDelta_closure hs6 hw hred with ⟨h6, hm1⟩ | ⟨p', hsc, hred'⟩
                · omega
                · have hs5' : 5 ≤ p'.score := by omega
                  have hsl' := (canReduceIn_slantedGrid_iff_sp hs5').mpr hred'
                  have := ih p' hsl'
                  omega
        | deltaY hds =>
            cases hds with
            | deltaY a b c w ht hw =>
                obtain ⟨p', hsc, hred'⟩ := spSlantedGrid_deltaY_closure hs6 ht hw hred
                have hs5' : 5 ≤ p'.score := by omega
                have hsl' := (canReduceIn_slantedGrid_iff_sp hs5').mpr hred'
                have := ih p' hsl'
                omega
      · omega

/-- **Unrestricted Y-Δ / Δ-Y Lower Bound for ALL `3 × k` Grids (`k ≥ 3`)**:
    `L_unrest(G_{3 × k}) ≥ 2k - 4`. -/
theorem grid3k_L_ge (k : Nat) (hk : 3 ≤ k) (m : Nat) (h : CanReduceIn (grid3Graph k) m) :
    2 * k - 4 ≤ m := by
  let p : SlantedParams := ⟨k, by omega, fun _ => false, fun _ => false, false, false⟩
  have hgrid : slantedGrid p = grid3Graph k := slantedGrid_eq_grid3Graph k (by omega)
  rw [← hgrid] at h
  have hsc := slantedGrid_L_ge m p h
  have hrow : ∀ n, rowIdx (fun _ => false) n = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [rowIdx, ih]
  have hkA : p.kA = k := by unfold SlantedParams.kA; dsimp only [p]; rw [hrow]; omega
  have hkC : p.kC = k := by unfold SlantedParams.kC; dsimp only [p]; rw [hrow]; omega
  have hp_score : p.score = 2 * k := by
    unfold SlantedParams.score; rw [hkA, hkC]; dsimp only [p]; simp; omega
  omega

/-- **MAIN LANDMARK THEOREM (`grid3k_L_eq`)**:
    For ALL `k ≥ 3`, the exact unrestricted Y-Δ / Δ-Y reduction length of the `3 × k` grid
    `grid3Graph k` equals `2 * k - 4`! -/
theorem grid3k_L_eq (k : Nat) (hk : 3 ≤ k) :
    CanReduceIn (grid3Graph k) (2 * k - 4) ∧
      ∀ m, CanReduceIn (grid3Graph k) m → 2 * k - 4 ≤ m :=
  ⟨grid3k_L_le k hk, grid3k_L_ge k hk⟩

/-- Corollary: `grid3Graph k` cannot be reduced in `2 * k - 5` unrestricted Y-Δ / Δ-Y steps. -/
theorem grid3k_not_canReduceIn_pred (k : Nat) (hk : 3 ≤ k) :
    ¬ CanReduceIn (grid3Graph k) (2 * k - 5) := fun h => by
  have := grid3k_L_ge k hk (2 * k - 5) h
  omega

end MainTheorem

/-! ## Section 5: Target A Theorems (`K_{4,4}` Frozen tw-4 Witness & Degree-4 Leaf-Bag Edge Flip) -/

section TargetA

open ReduceIt.OptimalYDelta TreewidthLune ReduceIt.UnrestrictedExact

/-- Simple graph `K_{4,4}` on `Fin 8`, with bipartition `{0,1,2,3}` and `{4,5,6,7}`. -/
def k44Graph : SimpleGraph (Fin 8) where
  adj i j := (i.val < 4 ∧ 4 ≤ j.val) ∨ (4 ≤ i.val ∧ j.val < 4)
  symm := fun h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩
  loopless := fun h => by omega

/-- Explicit 5-bag star tree decomposition of `K_{4,4}` of width 4:
    root bag `[0, 1, 2, 3]` with 4 leaf bags `[0, 1, 2, 3, 4+r]` (`r = 0, 1, 2, 3`). -/
def k44BagTree : BagTree (Fin 8) :=
  .node [0, 1, 2, 3]
    [ .node [0, 1, 2, 3, 4] []
    , .node [0, 1, 2, 3, 5] []
    , .node [0, 1, 2, 3, 6] []
    , .node [0, 1, 2, 3, 7] [] ]

/-- **Theorem A2a (`k44_tw_le_4`)**: `K_{4,4}` has treewidth at most 4. -/
theorem k44_tw_le_4 : HasTreewidthLe k44Graph 4 := by
  refine ⟨⟨k44BagTree, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- `AllNodup`
    simp [k44BagTree]
  · -- `RIP`
    unfold k44BagTree BagTree.RIP
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        (unfold BagTree.RIP; exact ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ i => Fin.elim0 i)⟩)
    · intro v c hc _ hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
      · unfold BagTree.InTree at hv
        rcases hv with hv | ⟨_, h, _⟩
        · exact hv
        · cases h
    · intro v i j hij hvi hvj
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have hne : i ≠ j := fun h => hij (Fin.ext h)
      have hsub : ∀ k (hk : k < 4), (([.node [0, 1, 2, 3, 4] [], .node [0, 1, 2, 3, 5] [],
          .node [0, 1, 2, 3, 6] [], .node [0, 1, 2, 3, 7] []] : List (BagTree (Fin 8)))[k]'hk).InTree v →
          v.val < 4 ∨ v.val = 4 + k := by
        intro k hk hv
        match k with
        | 0 =>
          simp only [List.getElem_cons_zero] at hv; unfold BagTree.InTree at hv
          rcases hv with hv | ⟨_, h, _⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
          · cases h
        | 1 =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hv; unfold BagTree.InTree at hv
          rcases hv with hv | ⟨_, h, _⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
          · cases h
        | 2 =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hv; unfold BagTree.InTree at hv
          rcases hv with hv | ⟨_, h, _⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
          · cases h
        | 3 =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hv; unfold BagTree.InTree at hv
          rcases hv with hv | ⟨_, h, _⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
          · cases h
      have h1 := hsub i hi hvi
      have h2 := hsub j hj hvj
      have hv4 : v.val < 4 := by omega
      rcases v with ⟨vv, hvv⟩
      match vv with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | 3 => simp
  · -- `coverVert`
    intro v
    unfold k44BagTree BagTree.InTree
    rcases v with ⟨vv, hvv⟩
    match vv with
    | 0 => exact Or.inl (by simp)
    | 1 => exact Or.inl (by simp)
    | 2 => exact Or.inl (by simp)
    | 3 => exact Or.inl (by simp)
    | 4 => exact Or.inr ⟨.node [0, 1, 2, 3, 4] [], by simp, by unfold BagTree.InTree; exact Or.inl (by simp)⟩
    | 5 => exact Or.inr ⟨.node [0, 1, 2, 3, 5] [], by simp, by unfold BagTree.InTree; exact Or.inl (by simp)⟩
    | 6 => exact Or.inr ⟨.node [0, 1, 2, 3, 6] [], by simp, by unfold BagTree.InTree; exact Or.inl (by simp)⟩
    | 7 => exact Or.inr ⟨.node [0, 1, 2, 3, 7] [], by simp, by unfold BagTree.InTree; exact Or.inl (by simp)⟩
  · -- `coverEdge`
    intro u v huv
    have hcase : ∀ (a b : Fin 8), a.val < 4 → 4 ≤ b.val → k44BagTree.HasPair a b := by
      intro a b ha hb
      unfold k44BagTree BagTree.HasPair
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
        rcases a with ⟨aa, haa⟩
        match aa with
        | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
        | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr rfl))
      rcases b with ⟨bb, hbb⟩
      match bb with
      | 4 => exact Or.inr ⟨.node [0, 1, 2, 3, 4] [], by simp, by unfold BagTree.HasPair; exact Or.inl ⟨by rcases ha' with rfl | rfl | rfl | rfl <;> simp, by simp⟩⟩
      | 5 => exact Or.inr ⟨.node [0, 1, 2, 3, 5] [], by simp, by unfold BagTree.HasPair; exact Or.inl ⟨by rcases ha' with rfl | rfl | rfl | rfl <;> simp, by simp⟩⟩
      | 6 => exact Or.inr ⟨.node [0, 1, 2, 3, 6] [], by simp, by unfold BagTree.HasPair; exact Or.inl ⟨by rcases ha' with rfl | rfl | rfl | rfl <;> simp, by simp⟩⟩
      | 7 => exact Or.inr ⟨.node [0, 1, 2, 3, 7] [], by simp, by unfold BagTree.HasPair; exact Or.inl ⟨by rcases ha' with rfl | rfl | rfl | rfl <;> simp, by simp⟩⟩
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hcase u v hu hv
    · exact BagTree.hasPair_symm (hcase v u hv hu)
  · -- `WidthLe 4`
    simp [k44BagTree]

/-- `K_{4,4}` as a `Multigraph` on `[0, 1, 2, 3, 4, 5, 6, 7]`. -/
def k44Multi : Multigraph where
  verts := [0, 1, 2, 3, 4, 5, 6, 7]
  sorted := by decide
  mult u v := if (u < 4 ∧ 4 ≤ v ∧ v < 8) ∨ (4 ≤ u ∧ u < 8 ∧ v < 4) then 1 else 0
  symm := fun u v => by
    by_cases h1 : u < 4 ∧ 4 ≤ v ∧ v < 8 <;> by_cases h2 : 4 ≤ u ∧ u < 8 ∧ v < 4 <;>
      simp [h1, h2] <;> omega
  supported := fun u v h => by
    split at h
    · rename_i hc
      rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> constructor <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    · omega

/-- Every vertex of `K_{4,4}` has degree 4. -/
theorem k44_four_regular : ∀ v ∈ k44Multi.verts, k44Multi.deg v = 4 := by
  intro v hv
  simp only [k44Multi, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `K_{4,4}` is triangle-free (bipartite). -/
theorem k44_triangle_free : ∀ a b c, ¬ k44Multi.IsTriangle a b c := by
  intro a b c ht
  have h1 := ht.2.2.2.1
  have h2 := ht.2.2.2.2.1
  have h3 := ht.2.2.2.2.2
  simp only [k44Multi] at h1 h2 h3
  split at h1
  · split at h2
    · split at h3
      · omega
      · omega
    · omega
  · omega

/-- **Theorem A2b (`k44_frozen`)**: `K_{4,4}` is SP-reduced (admits no series-parallel reduction)
    AND admits 0 legal Y-Δ or Δ-Y moves (frozen under all SP + Y-Δ + Δ-Y operations),
    demonstrating that planarity is essential for `tw ≤ 4` YΔY reducibility. -/
theorem k44_frozen : k44Multi.IsSPReduced ∧ ∀ G', ¬ YDStep k44Multi G' := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · -- no self-loops
    intro u; simp [k44Multi]; omega
  · -- no parallel edges
    intro u v; simp only [k44Multi]; split <;> omega
  · -- every vertex has degree ≥ 3 (in fact = 4)
    intro v hv; rw [k44_four_regular v hv]; omega
  · -- positive number of edges (16 edges)
    decide
  · -- no legal Y-Δ or Δ-Y step
    intro G' hstep
    cases hstep with
    | yDelta hys =>
        cases hys with
        | yDelta v a b c hw =>
            have hv : v ∈ k44Multi.verts :=
              (k44Multi.supported v a (by have := hw.2.2.2.2.2.2.2.1; omega)).1
            have hdeg4 : k44Multi.deg v = 4 := k44_four_regular v hv
            have hdeg3 : k44Multi.deg v = 3 := by
              have ha : a ∈ k44Multi.verts := (k44Multi.supported v a (by have := hw.2.2.2.2.2.2.2.1; omega)).2
              have hb : b ∈ k44Multi.verts := (k44Multi.supported v b (by have := hw.2.2.2.2.2.2.2.2.1; omega)).2
              have hc : c ∈ k44Multi.verts := (k44Multi.supported v c (by have := hw.2.2.2.2.2.2.2.2.2.1; omega)).2
              have hne_ab := hw.2.2.2.1
              have hne_bc := hw.2.2.2.2.1
              have hne_ca := hw.2.2.2.2.2.1
              have h4 : ∀ x, k44Multi.mult v x > 0 → x = a ∨ x = b ∨ x = c := fun x hx => by
                by_cases hxa : x = a; · exact Or.inl hxa
                by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
                by_cases hxc : x = c; · exact Or.inr (Or.inr hxc)
                have := hw.2.2.2.2.2.2.2.2.2.2 x hxa hxb hxc; omega
              simp only [k44Multi, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · have m4 := h4 4 (by decide); have m5 := h4 5 (by decide)
                have m6 := h4 6 (by decide); have m7 := h4 7 (by decide)
                rcases m4 with rfl | rfl | rfl <;> rcases m5 with h5 | h5 | h5 <;>
                rcases m6 with h6 | h6 | h6 <;> rcases m7 with h7 | h7 | h7 <;> omega
              · have m4 := h4 4 (by decide); have m5 := h4 5 (by decide)
                have m6 := h4 6 (by decide); have m7 := h4 7 (by decide)
                rcases m4 with rfl | rfl | rfl <;> rcases m5 with h5 | h5 | h5 <;>
                rcases m6 with h6 | h6 | h6 <;> rcases m7 with h7 | h7 | h7 <;> omega
              · have m4 := h4 4 (by decide); have m5 := h4 5 (by decide)
                have m6 := h4 6 (by decide); have m7 := h4 7 (by decide)
                rcases m4 with rfl | rfl | rfl <;> rcases m5 with h5 | h5 | h5 <;>
                rcases m6 with h6 | h6 | h6 <;> rcases m7 with h7 | h7 | h7 <;> omega
              · have m4 := h4 4 (by decide); have m5 := h4 5 (by decide)
                have m6 := h4 6 (by decide); have m7 := h4 7 (by decide)
                rcases m4 with rfl | rfl | rfl <;> rcases m5 with h5 | h5 | h5 <;>
                rcases m6 with h6 | h6 | h6 <;> rcases m7 with h7 | h7 | h7 <;> omega
              · have m0 := h4 0 (by decide); have m1 := h4 1 (by decide)
                have m2 := h4 2 (by decide); have m3 := h4 3 (by decide)
                rcases m0 with rfl | rfl | rfl <;> rcases m1 with h1 | h1 | h1 <;>
                rcases m2 with h2 | h2 | h2 <;> rcases m3 with h3 | h3 | h3 <;> omega
              · have m0 := h4 0 (by decide); have m1 := h4 1 (by decide)
                have m2 := h4 2 (by decide); have m3 := h4 3 (by decide)
                rcases m0 with rfl | rfl | rfl <;> rcases m1 with h1 | h1 | h1 <;>
                rcases m2 with h2 | h2 | h2 <;> rcases m3 with h3 | h3 | h3 <;> omega
              · have m0 := h4 0 (by decide); have m1 := h4 1 (by decide)
                have m2 := h4 2 (by decide); have m3 := h4 3 (by decide)
                rcases m0 with rfl | rfl | rfl <;> rcases m1 with h1 | h1 | h1 <;>
                rcases m2 with h2 | h2 | h2 <;> rcases m3 with h3 | h3 | h3 <;> omega
              · have m0 := h4 0 (by decide); have m1 := h4 1 (by decide)
                have m2 := h4 2 (by decide); have m3 := h4 3 (by decide)
                rcases m0 with rfl | rfl | rfl <;> rcases m1 with h1 | h1 | h1 <;>
                rcases m2 with h2 | h2 | h2 <;> rcases m3 with h3 | h3 | h3 <;> omega
            omega
    | deltaY hds =>
        cases hds with
        | deltaY a b c w ht _ => exact k44_triangle_free a b c ht

/-- **Theorem A3 (`deg4_leaf_bag_edge_flip`)**: Generalizing `deg4_disjoint_edges_tw_drop_general`:
    for ANY `k ≥ 3` (in particular `k = 4`), if `G` has a width-`k` tree decomposition `td`
    containing `{c, d}` in some bag (e.g., a width-4 leaf bag `{v, a, b, c, d}` where `v` is
    a private degree-4 vertex), and `G.adj a b`, then the 2-move sequence `ΔY_{(v,a,b)} + YΔ_v`
    performs the exact edge flip `(G - ab) + cd` strictly within `HasTreewidthLe · k` at every step! -/
theorem deg4_leaf_bag_edge_flip {V : Type} (G : SimpleGraph V) {k : Nat}
    (hk : 3 ≤ k) (td : TreeDecomposition G) (hwidth : td.tree.WidthLe k)
    (v a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hdeg4 : ∀ x : V, G.adj v x ↔ x = a ∨ x = b ∨ x = c ∨ x = d)
    (h_ab : G.adj a b)
    (h_cd_bag : td.tree.HasPair c d) :
    let G1 := deltaYGraph G v a b
    let G1' := swapNoneWith v G1
    let G2 := yDeltaGraph G1' v c d
    HasTreewidthLe G1 k ∧
    HasTreewidthLe G1' k ∧
    (∀ x : V, G1'.adj none (some x) ↔ x = v ∨ x = c ∨ x = d) ∧
    (∀ x y : V, G2.adj x y ↔
      (deleteEdgeSimple G a b).adj x y ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = c)) ∧
    HasTreewidthLe G2 k := by
  have hG : HasTreewidthLe G k := ⟨td, hwidth⟩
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
  have hG1 : HasTreewidthLe (deltaYGraph G v a b) k := tw_le_of_deltaY hk hG htri
  have hG1' : HasTreewidthLe (swapNoneWith v (deltaYGraph G v a b)) k :=
    hasTreewidthLe_of_iso (swapNoneWithIso v (deltaYGraph G v a b)) hG1
  -- In `G1'`, `none` has exact neighbors `{v, c, d}`
  have hnbr_v : ∀ x : V, (swapNoneWith v (deltaYGraph G v a b)).adj none (some x) ↔
      x = v ∨ x = c ∨ x = d := by
    intro x
    dsimp only [swapNoneWith, swapNoneFun]
    by_cases hxv : x = v
    · rw [hxv, if_pos rfl]; dsimp only [deltaYGraph]; exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    · rw [if_neg hxv]; dsimp only [deltaYGraph]; rw [hdeg4]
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
  -- Step 2: `G2 = yDeltaGraph G1' v c d` has exact adjacency `(G - ab) + cd`
  have hadj_eq : ∀ x y : V,
      (yDeltaGraph (swapNoneWith v (deltaYGraph G v a b)) v c d).adj x y ↔
      (deleteEdgeSimple G a b).adj x y ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = c) := by
    intro x y
    dsimp only [yDeltaGraph, deleteEdgeSimple, swapNoneWith, swapNoneFun]
    by_cases hxv : x = v
    · rw [hxv, if_pos rfl]
      by_cases hyv : y = v
      · rw [hyv, if_pos rfl]
        simp [deltaYGraph, G.loopless, hne_vc, hne_vd]
      · rw [if_neg hyv]; dsimp only [deltaYGraph]; rw [hdeg4]
        constructor
        · rintro ((h1 | h2 | h3) | ⟨hne, _, h1 | h2 | h3⟩)
          · exact absurd h1 hyv
          · exact Or.inl ⟨Or.inl h2, fun h => by rcases h with ⟨h', _⟩ | ⟨h', _⟩; exact hne_va h'; exact hne_vb h'⟩
          · exact Or.inl ⟨Or.inr (Or.inl h3), fun h => by rcases h with ⟨h', _⟩ | ⟨h', _⟩; exact hne_va h'; exact hne_vb h'⟩
          · exact absurd h1.symm hne
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inl h2)), fun h => by rcases h with ⟨h', _⟩ | ⟨h', _⟩; exact hne_va h'; exact hne_vb h'⟩
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inr h3)), fun h => by rcases h with ⟨h', _⟩ | ⟨h', _⟩; exact hne_va h'; exact hne_vb h'⟩
        · rintro (⟨h1 | h2 | h3 | h4, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact Or.inl (Or.inr (Or.inl h1))
          · exact Or.inl (Or.inr (Or.inr h2))
          · exact Or.inr ⟨fun h => hne_vc (h.trans h3), Or.inl rfl, Or.inr (Or.inl h3)⟩
          · exact Or.inr ⟨fun h => hne_vd (h.trans h4), Or.inl rfl, Or.inr (Or.inr h4)⟩
          · exact absurd h1 hne_vc
          · exact absurd h1 hne_vd
    · rw [if_neg hxv]
      by_cases hyv : y = v
      · rw [hyv, if_pos rfl]; dsimp only [deltaYGraph]
        constructor
        · rintro ((h1 | h2 | h3) | ⟨hne, h1 | h2 | h3, _⟩)
          · exact absurd h1 hxv
          · rw [h2]; exact Or.inl ⟨G.symm hva, fun h => by rcases h with ⟨_, h'⟩ | ⟨_, h'⟩; exact hne_vb h'; exact hne_va h'⟩
          · rw [h3]; exact Or.inl ⟨G.symm hvb, fun h => by rcases h with ⟨_, h'⟩ | ⟨_, h'⟩; exact hne_vb h'; exact hne_va h'⟩
          · exact absurd h1 hne
          · rw [h2]; exact Or.inl ⟨G.symm hvc, fun h => by rcases h with ⟨_, h'⟩ | ⟨_, h'⟩; exact hne_vb h'; exact hne_va h'⟩
          · rw [h3]; exact Or.inl ⟨G.symm hvd, fun h => by rcases h with ⟨_, h'⟩ | ⟨_, h'⟩; exact hne_vb h'; exact hne_va h'⟩
        · rintro (⟨hxy, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
          · have hyx : x = a ∨ x = b ∨ x = c ∨ x = d := (hdeg4 x).mp (G.symm hxy)
            rcases hyx with h1 | h2 | h3 | h4
            · exact Or.inl (Or.inr (Or.inl h1))
            · exact Or.inl (Or.inr (Or.inr h2))
            · exact Or.inr ⟨fun h => hne_vc (h.symm.trans h3), Or.inr (Or.inl h3), Or.inl rfl⟩
            · exact Or.inr ⟨fun h => hne_vd (h.symm.trans h4), Or.inr (Or.inr h4), Or.inl rfl⟩
          · exact absurd h2 hne_vd
          · exact absurd h2 hne_vc
      · rw [if_neg hyv]; dsimp only [deltaYGraph]
        constructor
        · rintro (⟨hxy, hnot⟩ | ⟨hne, hx, hy⟩)
          · left; refine ⟨hxy, fun hab_eq => hnot ?_⟩
            rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · rcases hx with h1 | h2 | h3
            · exact absurd h1 hxv
            · rcases hy with hy1 | hy2 | hy3
              · exact absurd hy1 hyv
              · exact absurd (h2.trans hy2.symm) hne
              · exact Or.inr (Or.inl ⟨h2, hy3⟩)
            · rcases hy with hy1 | hy2 | hy3
              · exact absurd hy1 hyv
              · exact Or.inr (Or.inr ⟨h3, hy2⟩)
              · exact absurd (h3.trans hy3.symm) hne
        · rintro (⟨hxy, hnot_ab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · refine Or.inl ⟨hxy, fun htri_edge => ?_⟩
            rcases htri_edge with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hxv h1
            · exact hyv h2
            · exact hnot_ab (Or.inl ⟨h1, h2⟩)
            · exact hnot_ab (Or.inr ⟨h1, h2⟩)
            · exact hyv h2
            · exact hxv h1
          · exact Or.inr ⟨hcd, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
          · exact Or.inr ⟨hcd.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  -- Step 3: `G2` reuses the EXACT same tree decomposition `td` (since `{c, d}` is already in a bag)!
  have hG2 : HasTreewidthLe (yDeltaGraph (swapNoneWith v (deltaYGraph G v a b)) v c d) k := by
    refine ⟨⟨td.tree, td.allNodup, td.rip, td.coverVert, ?_⟩, hwidth⟩
    intro x y hxy
    rcases (hadj_eq x y).mp hxy with ⟨hGxy, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact td.coverEdge x y hGxy
    · exact h_cd_bag
    · exact BagTree.hasPair_symm h_cd_bag
  exact ⟨hG1, hG1', hnbr_v, hadj_eq, hG2⟩

end TargetA

end ReduceIt.SlantedGridExact
