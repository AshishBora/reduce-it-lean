/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Optimal Y-Δ / Δ-Y / SP Reduction Semantics, Minor-Monotonicity, and Sharp Bounds

Standalone zero-dependency Lean 4 formalization of **Theorems 1, 3, and 4** from
`RES-DIR3-OPTIMAL`:

1. **Multigraph Y-Δ / Δ-Y / SP Cost Semantics & Move Conservation** (`total_moves_conservation`):
   - `SPStep G G'` (cost 0: loop deletion, parallel edge merge, leaf deletion, series reduction —
     each decreases `numEdges` by 1).
   - `YDStep G G'` (cost 1: degree-3 `Y-Δ` or triangle `Δ-Y` — preserves `numEdges`).
   - Any reduction sequence from a multigraph `G` to an edgeless graph (in particular, from a
     connected graph to `K₁`) using `k` `YDStep` moves uses **exact** `numEdges G` `SPStep` moves,
     so total moves `= numEdges G + k`.

2. **Theorem 1 (Quantitative Minor-Monotonicity & Exact Optimality of Greedy SP)**:
   - `canReduceIn_of_isMinor : IsMinor H G → CanReduceIn G k → CanReduceIn H k`
   - `canReducePureYDIn_of_isMinor : IsMinor H G → CanReducePureYDIn G k → CanReducePureYDIn H k`
   - `sp_step_preserves_opt : SPStep G G' → (CanReduceIn G k ↔ CanReduceIn G' k)`
   - `sp_step_preserves_pureYD_opt : SPStep G G' → (CanReducePureYDIn G k ↔ CanReducePureYDIn G' k)`

3. **Theorem 3 (Infinite Zipper Family `Z_n` with `L(Z_n) = 2` for all `n ≥ 5`)**:
   - `zipperGraph n` (`n ≥ 5`, `n` vertices, `2 * n - 1` edges, `δ ≥ 3`):
     - `zipperGraph_minDeg_ge_3`
     - `zipperGraph_not_L1 : ∀ n ≥ 5, ¬ CanReduceIn (zipperGraph n) 1`
     - `zipperGraph_L_le_2 : ∀ n ≥ 5, CanReduceIn (zipperGraph n) 2`

4. **Theorem 4 (Minimal Δ-Y Speedup Witness `Prism₃`)**:
   - `prism3` (`K₃ □ K₂`, 6 vertices, 9 edges, 3-regular):
     - `prism3_canReduceIn_2 : CanReduceIn prism3 2`
     - `prism3_not_pureYD_2 : ¬ CanReducePureYDIn prism3 2`
     - `prism3_pureYD_3 : CanReducePureYDIn prism3 3`
-/

set_option autoImplicit false

namespace ReduceIt.OptimalYDelta

/-! ### Section 1: Sorted Vertex Lists and Sum Helpers -/

/-- Insert a vertex into a strictly sorted `List Nat` without duplicating. -/
def insertSorted (v : Nat) : List Nat → List Nat
  | [] => [v]
  | a :: t =>
    if v < a then v :: a :: t
    else if v = a then a :: t
    else a :: insertSorted v t

/-- Erase a vertex from a `List Nat`. -/
def eraseSorted (v : Nat) (l : List Nat) : List Nat :=
  l.filter (fun x => x != v)

/-- Sum of `f x` over `x ∈ l`. -/
def sumList (l : List Nat) (f : Nat → Nat) : Nat :=
  (l.map f).sum

/-- A fresh vertex strictly larger than every element of `l`. -/
def freshVert (l : List Nat) : Nat :=
  l.foldl max 0 + 1

theorem mem_insertSorted {v x : Nat} {l : List Nat} :
    x ∈ insertSorted v l ↔ x = v ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons a t ih =>
    simp only [insertSorted]
    split
    · simp only [List.mem_cons]
    · split
      · rename_i _ hva
        subst hva
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hx)
        · rintro (rfl | rfl | hx)
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr hx
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | hx)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hx)
        · rintro (rfl | rfl | hx)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hx)

theorem pairwise_insertSorted {v : Nat} {l : List Nat} (hl : l.Pairwise (· < ·)) :
    (insertSorted v l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a t ih =>
    simp only [insertSorted]
    have ⟨ha, ht⟩ := List.pairwise_cons.mp hl
    split
    · rename_i hlt
      exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hlt
        · exact Nat.lt_trans hlt (ha y hy), hl⟩
    · split
      · exact hl
      · rename_i hlt hne
        have hav : a < v := by omega
        exact List.pairwise_cons.mpr ⟨fun y hy => by
          rcases mem_insertSorted.mp hy with rfl | hy
          · exact hav
          · exact ha y hy, ih ht⟩

theorem mem_eraseSorted {v x : Nat} {l : List Nat} :
    x ∈ eraseSorted v l ↔ x ∈ l ∧ x ≠ v := by
  simp [eraseSorted, bne_iff_ne]

theorem pairwise_eraseSorted {v : Nat} {l : List Nat} (hl : l.Pairwise (· < ·)) :
    (eraseSorted v l).Pairwise (· < ·) :=
  hl.filter _

theorem eq_of_pairwise_lt_iff {l₁ l₂ : List Nat}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t₂ =>
      have := (hiff b).mpr (List.mem_cons_self ..)
      cases this
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      have := (hiff a).mp (List.mem_cons_self ..)
      cases this
    | cons b t₂ =>
      have ⟨ha, ht₁⟩ := List.pairwise_cons.mp h₁
      have ⟨hb, ht₂⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        have ha_in : a ∈ b :: t₂ := (hiff a).mp (List.mem_cons_self ..)
        have hb_in : b ∈ a :: t₁ := (hiff b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb'
          · rfl
          · have h1 := hb a ha'
            have h2 := ha b hb'
            omega
      subst hab
      congr 1
      apply ih ht₁ ht₂
      intro x
      constructor
      · intro hx
        have hx' := (hiff x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx' with rfl | hx''
        · exact False.elim (Nat.lt_irrefl x (ha x hx))
        · exact hx''
      · intro hx
        have hx' := (hiff x).mpr (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx' with rfl | hx''
        · exact False.elim (Nat.lt_irrefl x (hb x hx))
        · exact hx''

private theorem le_foldl_max (l : List Nat) (init : Nat) :
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ⟨hinit, ht⟩ := ih (max init a)
    constructor
    · exact Nat.le_trans (Nat.le_max_left init a) hinit
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (Nat.le_max_right init x) hinit
      · exact ht x hx

theorem not_mem_freshVert (l : List Nat) : freshVert l ∉ l := by
  intro hmem
  have hle := (le_foldl_max l 0).2 (freshVert l) hmem
  unfold freshVert at hle
  omega

theorem sumList_nil (f : Nat → Nat) : sumList [] f = 0 := rfl

theorem sumList_cons (a : Nat) (t : List Nat) (f : Nat → Nat) :
    sumList (a :: t) f = f a + sumList t f := rfl

theorem sumList_congr {l : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ l, f x = g x) :
    sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumList_add (l : List Nat) (f g : Nat → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList_cons, ih]
    omega

theorem sumList_eq_zero_iff {l : List Nat} {f : Nat → Nat} :
    sumList l f = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih =>
    simp only [sumList_cons, Nat.add_eq_zero_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨ha, ht⟩ x (rfl | hx)
      · exact ha
      · exact ht x hx
    · intro h
      exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

theorem sumList_ite_eq {l : List Nat} (hl : l.Pairwise (· < ·)) {v c : Nat} (hv : v ∈ l) :
    sumList l (fun x => if x = v then c else 0) = c := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.pairwise_cons.mp hl
    simp only [sumList_cons]
    rcases List.mem_cons.mp hv with rfl | hv'
    · have hzero : sumList t (fun x => if x = v then c else 0) = 0 :=
        sumList_eq_zero_iff.mpr fun x hx => by
          have := ha x hx
          simp [show x ≠ v by omega]
      simp [hzero]
    · have hne : a ≠ v := by have := ha v hv'; omega
      simp [hne, ih ht hv']

theorem sumList_ite_eq_of_not_mem {l : List Nat} {v c : Nat} (hv : v ∉ l) :
    sumList l (fun x => if x = v then c else 0) = 0 :=
  sumList_eq_zero_iff.mpr fun x hx => by
    have hne : x ≠ v := fun h => hv (h ▸ hx)
    simp [hne]

theorem sumList_eraseSorted {l : List Nat} (hl : l.Pairwise (· < ·)) {v : Nat} (hv : v ∈ l)
    (f : Nat → Nat) :
    sumList (eraseSorted v l) f + f v = sumList l f := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hv with rfl | hv'
    · have hfilt : eraseSorted v (v :: t) = t := by
        simp only [eraseSorted, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact List.filter_eq_self.mpr fun x hx => by
          have := ha x hx
          simp [bne_iff_ne, show x ≠ v by omega]
      rw [hfilt, sumList_cons]
      omega
    · have hne : a ≠ v := by have := ha v hv'; omega
      have hfilt : eraseSorted v (a :: t) = a :: eraseSorted v t := by
        simp [eraseSorted, bne_iff_ne, hne]
      rw [hfilt, sumList_cons, sumList_cons]
      have := ih ht hv'
      omega

theorem sumList_insertSorted {l : List Nat} (hl : l.Pairwise (· < ·)) {v : Nat} (hv : v ∉ l)
    (f : Nat → Nat) :
    sumList (insertSorted v l) f = sumList l f + f v := by
  induction l with
  | nil => simp [insertSorted, sumList]
  | cons a t ih =>
    have ⟨_, ht⟩ := List.pairwise_cons.mp hl
    have hne : v ≠ a := fun h => hv (h ▸ List.mem_cons_self ..)
    have hv' : v ∉ t := fun h => hv (List.mem_cons_of_mem a h)
    simp only [insertSorted]
    split
    · simp only [sumList_cons]; omega
    · simp only [sumList_cons, ih ht hv']; omega

theorem sumList_eraseSorted_of_zero {l : List Nat} (hl : l.Pairwise (· < ·)) {v : Nat}
    (hv : v ∈ l) {f : Nat → Nat} (hfv : f v = 0) :
    sumList (eraseSorted v l) f = sumList l f := by
  have := sumList_eraseSorted hl hv f
  omega

theorem sumList_insertSorted_of_zero {l : List Nat} (hl : l.Pairwise (· < ·)) {v : Nat}
    (hv : v ∉ l) {f : Nat → Nat} (hfv : f v = 0) :
    sumList (insertSorted v l) f = sumList l f := by
  have := sumList_insertSorted hl hv f
  omega

/-! ### Section 2: Finite Multigraphs and Atomic Operations -/

/-- A finite undirected multigraph on a strictly sorted list of `Nat` vertices,
with symmetric edge multiplicity function `mult` (loops have `u = v`). -/
structure Multigraph where
  verts : List Nat
  sorted : verts.Pairwise (· < ·)
  mult : Nat → Nat → Nat
  symm : ∀ u v, mult u v = mult v u
  supported : ∀ u v, 0 < mult u v → u ∈ verts ∧ v ∈ verts

namespace Multigraph

@[ext]
theorem ext {G₁ G₂ : Multigraph}
    (hv : ∀ x, x ∈ G₁.verts ↔ x ∈ G₂.verts)
    (hm : ∀ x y, G₁.mult x y = G₂.mult x y) : G₁ = G₂ := by
  cases G₁ with | mk v₁ s₁ m₁ _ _ =>
  cases G₂ with | mk v₂ s₂ m₂ _ _ =>
  simp only [mk.injEq]
  exact ⟨eq_of_pairwise_lt_iff s₁ s₂ hv, funext fun x => funext fun y => hm x y⟩

theorem mult_eq_zero_of_not_mem_left (G : Multigraph) {u v : Nat} (hu : u ∉ G.verts) :
    G.mult u v = 0 := by
  cases h : G.mult u v with
  | zero => rfl
  | succ n => exact False.elim (hu (G.supported u v (by omega)).1)

theorem mult_eq_zero_of_not_mem_right (G : Multigraph) {u v : Nat} (hv : v ∉ G.verts) :
    G.mult u v = 0 := by
  cases h : G.mult u v with
  | zero => rfl
  | succ n => exact False.elim (hv (G.supported u v (by omega)).2)

/-- Total number of edges (each unordered pair `{u, v}` with `u ≠ v` and each loop `(u, u)`
counted according to its multiplicity). -/
def numEdges (G : Multigraph) : Nat :=
  sumList G.verts fun u => sumList G.verts fun v => if u ≤ v then G.mult u v else 0

/-- Degree of vertex `v` in `G` (each loop at `v` contributes 2). -/
def deg (G : Multigraph) (v : Nat) : Nat :=
  sumList G.verts fun u => if u = v then 2 * G.mult v v else G.mult v u

theorem numEdges_eq_zero_iff (G : Multigraph) :
    G.numEdges = 0 ↔ ∀ u v, G.mult u v = 0 := by
  unfold numEdges
  rw [sumList_eq_zero_iff]
  constructor
  · intro h u v
    cases hmv : G.mult u v with
    | zero => rfl
    | succ n =>
      have hpos : 0 < G.mult u v := by omega
      have ⟨hu, hv⟩ := G.supported u v hpos
      by_cases hle : u ≤ v
      · have h1 := sumList_eq_zero_iff.mp (h u hu) v hv
        simp [hle] at h1
        omega
      · have hle' : v ≤ u := by omega
        have h1 := sumList_eq_zero_iff.mp (h v hv) u hu
        simp [hle'] at h1
        rw [G.symm v u] at h1
        omega
  · intro h u hu
    rw [sumList_eq_zero_iff]
    intro v hv
    split <;> simp [h]

/-- Add one undirected edge `{a, b}` (or loop if `a = b`) to `G`. -/
def addEdge (G : Multigraph) (a b : Nat) (ha : a ∈ G.verts) (hb : b ∈ G.verts) : Multigraph where
  verts := G.verts
  sorted := G.sorted
  mult x y := G.mult x y + if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0
  symm x y := by
    rw [G.symm x y]
    have hiff : ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ↔ ((y = a ∧ x = b) ∨ (y = b ∧ x = a)) := by
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
    simp [hiff]
  supported x y hpos := by
    by_cases hG : 0 < G.mult x y
    · exact G.supported x y hG
    · have h0 : G.mult x y = 0 := by omega
      rw [h0, Nat.zero_add] at hpos
      split at hpos
      · rename_i hor
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha, hb⟩
        · exact ⟨hb, ha⟩
      · omega

/-- Delete one undirected edge `{a, b}` (or loop if `a = b`) from `G`. -/
def deleteEdge (G : Multigraph) (a b : Nat) : Multigraph where
  verts := G.verts
  sorted := G.sorted
  mult x y := G.mult x y - if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0
  symm x y := by
    rw [G.symm x y]
    have hiff : ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ↔ ((y = a ∧ x = b) ∨ (y = b ∧ x = a)) := by
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
    simp [hiff]
  supported x y hpos := G.supported x y (by omega)

/-- Delete an isolated vertex `v` from `G`. -/
def deleteIsoVertex (G : Multigraph) (v : Nat) (hiso : ∀ x, G.mult v x = 0) : Multigraph where
  verts := eraseSorted v G.verts
  sorted := pairwise_eraseSorted G.sorted
  mult := G.mult
  symm := G.symm
  supported x y hpos := by
    have ⟨hx, hy⟩ := G.supported x y hpos
    refine ⟨mem_eraseSorted.mpr ⟨hx, ?_⟩, mem_eraseSorted.mpr ⟨hy, ?_⟩⟩
    · rintro rfl; have := hiso y; omega
    · rintro rfl; have := hiso x; rw [G.symm] at hpos; omega

/-- Add a fresh isolated vertex `v` to `G`. -/
def addIsoVertex (G : Multigraph) (v : Nat) : Multigraph where
  verts := insertSorted v G.verts
  sorted := pairwise_insertSorted G.sorted
  mult := G.mult
  symm := G.symm
  supported x y hpos := by
    have ⟨hx, hy⟩ := G.supported x y hpos
    exact ⟨mem_insertSorted.mpr (Or.inr hx), mem_insertSorted.mpr (Or.inr hy)⟩

/-- Contract one edge `{u, v}` (`u ≠ v`, `G.mult u v ≥ 1`), merging `v` into `u` and deleting `v`. -/
def contractEdge (G : Multigraph) (u v : Nat) (hne : u ≠ v) (huv : 0 < G.mult u v) : Multigraph where
  verts := eraseSorted v G.verts
  sorted := pairwise_eraseSorted G.sorted
  mult x y :=
    if x = v ∨ y = v then 0
    else if x = u ∧ y = u then G.mult u u + G.mult v v + (G.mult u v - 1)
    else if x = u then G.mult u y + G.mult v y
    else if y = u then G.mult x u + G.mult x v
    else G.mult x y
  symm x y := by
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · simp [hxv, hyv]
    · simp [hxv]
    · simp [hyv]
    · by_cases hxu : x = u <;> by_cases hyu : y = u
      · simp [hxu, hyu]
      · simp [hyv, hxu, hyu, G.symm]
      · simp [hxv, hxu, hyu, G.symm]
      · simp [hxv, hyv, hxu, hyu, G.symm]
  supported x y hpos := by
    have hu : u ∈ G.verts := (G.supported u v huv).1
    by_cases hxv : x = v
    · simp [hxv] at hpos
    · by_cases hyv : y = v
      · simp [hyv] at hpos
      · simp only [hxv, hyv, or_self, ↓reduceIte] at hpos
        split at hpos
        · rename_i hxy
          rcases hxy with ⟨rfl, rfl⟩
          exact ⟨mem_eraseSorted.mpr ⟨hu, hne⟩, mem_eraseSorted.mpr ⟨hu, hne⟩⟩
        · split at hpos
          · rename_i hxu
            subst hxu
            have hy : y ∈ G.verts := by
              by_cases h1 : 0 < G.mult x y
              · exact (G.supported x y h1).2
              · exact (G.supported v y (by omega)).2
            exact ⟨mem_eraseSorted.mpr ⟨hu, hne⟩, mem_eraseSorted.mpr ⟨hy, hyv⟩⟩
          · split at hpos
            · rename_i hyu
              subst hyu
              have hx : x ∈ G.verts := by
                by_cases h1 : 0 < G.mult x y
                · exact (G.supported x y h1).1
                · exact (G.supported x v (by omega)).1
              exact ⟨mem_eraseSorted.mpr ⟨hx, hxv⟩, mem_eraseSorted.mpr ⟨hu, hne⟩⟩
            · have ⟨hx, hy⟩ := G.supported x y hpos
              exact ⟨mem_eraseSorted.mpr ⟨hx, hxv⟩, mem_eraseSorted.mpr ⟨hy, hyv⟩⟩

theorem numEdges_addEdge (G : Multigraph) (a b : Nat) (ha : a ∈ G.verts) (hb : b ∈ G.verts) :
    (G.addEdge a b ha hb).numEdges = G.numEdges + 1 := by
  unfold numEdges addEdge
  dsimp only
  have h1 : ∀ u,
      (sumList G.verts fun v =>
        if u ≤ v then G.mult u v + (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0) else 0) =
      (sumList G.verts fun v => if u ≤ v then G.mult u v else 0) +
      (sumList G.verts fun v =>
        if u ≤ v then (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0) else 0) := by
    intro u
    rw [← sumList_add]
    apply sumList_congr
    intro v _
    split <;> simp
  rw [sumList_congr (fun u _ => h1 u), sumList_add]
  congr 1
  by_cases hab : a ≤ b
  · have hinner : ∀ u ∈ G.verts,
        (sumList G.verts fun v =>
          if u ≤ v then (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0) else 0) =
        if u = a then 1 else 0 := by
      intro u _
      by_cases hua : u = a
      · subst hua
        have hstep : (sumList G.verts fun v =>
            if u ≤ v then (if (u = u ∧ v = b) ∨ (u = b ∧ v = u) then 1 else 0) else 0) =
            sumList G.verts (fun v => if v = b then 1 else 0) := by
          apply sumList_congr
          intro v _
          by_cases hvb : v = b
          · subst hvb; simp [hab]
          · by_cases hvu : v = u
            · subst hvu; simp [hvb]
            · simp [hvb, hvu]
        rw [hstep, sumList_ite_eq G.sorted hb]
        simp
      · simp only [hua, ↓reduceIte]
        apply sumList_eq_zero_iff.mpr
        intro v _
        by_cases hle : u ≤ v
        · simp only [hle, ↓reduceIte]
          split
          · rename_i h
            rcases h with ⟨h1, _⟩ | ⟨rfl, rfl⟩
            · exact False.elim h1
            · omega
          · rfl
        · simp [hle]
    rw [sumList_congr hinner, sumList_ite_eq G.sorted ha]
  · have hba : b ≤ a := by omega
    have hinner : ∀ u ∈ G.verts,
        (sumList G.verts fun v =>
          if u ≤ v then (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0) else 0) =
        if u = b then 1 else 0 := by
      intro u _
      by_cases hub : u = b
      · subst hub
        have hstep : (sumList G.verts fun v =>
            if u ≤ v then (if (u = a ∧ v = u) ∨ (u = u ∧ v = a) then 1 else 0) else 0) =
            sumList G.verts (fun v => if v = a then 1 else 0) := by
          apply sumList_congr
          intro v _
          by_cases hva : v = a
          · subst hva; simp [hba]
          · by_cases hvu : v = u
            · subst hvu; simp [hva]
            · simp [hva, hvu]
        rw [hstep, sumList_ite_eq G.sorted ha]
        simp
      · simp only [hub, ↓reduceIte]
        apply sumList_eq_zero_iff.mpr
        intro v _
        by_cases hle : u ≤ v
        · simp only [hle, ↓reduceIte]
          split
          · rename_i h
            rcases h with ⟨rfl, rfl⟩ | ⟨h1, _⟩
            · omega
            · exact False.elim h1
          · rfl
        · simp [hle]
    rw [sumList_congr hinner, sumList_ite_eq G.sorted hb]

theorem addEdge_deleteEdge (G : Multigraph) (a b : Nat) (h : 0 < G.mult a b) :
    (G.deleteEdge a b).addEdge a b (G.supported a b h).1 (G.supported a b h).2 = G := by
  ext x
  · rfl
  · rename_i y
    simp only [addEdge, deleteEdge]
    split
    · rename_i hor
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · rw [G.symm]; omega
    · omega

theorem numEdges_deleteEdge (G : Multigraph) (a b : Nat) (h : 0 < G.mult a b) :
    (G.deleteEdge a b).numEdges + 1 = G.numEdges := by
  have heq := addEdge_deleteEdge G a b h
  have hnum := numEdges_addEdge (G.deleteEdge a b) a b (G.supported a b h).1 (G.supported a b h).2
  rw [heq] at hnum
  omega

theorem numEdges_deleteIsoVertex (G : Multigraph) (v : Nat) (hv : v ∈ G.verts)
    (hiso : ∀ x, G.mult v x = 0) :
    (G.deleteIsoVertex v hiso).numEdges = G.numEdges := by
  unfold numEdges deleteIsoVertex
  dsimp only
  have hinner : ∀ u ∈ eraseSorted v G.verts,
      (sumList (eraseSorted v G.verts) fun w => if u ≤ w then G.mult u w else 0) =
      (sumList G.verts fun w => if u ≤ w then G.mult u w else 0) := by
    intro u _
    apply sumList_eraseSorted_of_zero G.sorted hv
    split
    · rw [G.symm]; exact hiso u
    · rfl
  rw [sumList_congr hinner]
  apply sumList_eraseSorted_of_zero G.sorted hv
  apply sumList_eq_zero_iff.mpr
  intro w _
  split
  · exact hiso w
  · rfl

theorem numEdges_addIsoVertex (G : Multigraph) (v : Nat) (hv : v ∉ G.verts) :
    (G.addIsoVertex v).numEdges = G.numEdges := by
  unfold numEdges addIsoVertex
  dsimp only
  have hinner : ∀ u ∈ insertSorted v G.verts,
      (sumList (insertSorted v G.verts) fun w => if u ≤ w then G.mult u w else 0) =
      (sumList G.verts fun w => if u ≤ w then G.mult u w else 0) := by
    intro u _
    apply sumList_insertSorted_of_zero G.sorted hv
    split
    · exact G.mult_eq_zero_of_not_mem_right hv
    · rfl
  rw [sumList_congr hinner]
  apply sumList_insertSorted_of_zero G.sorted hv
  apply sumList_eq_zero_iff.mpr
  intro w _
  split
  · exact G.mult_eq_zero_of_not_mem_left hv
  · rfl

/-! ### Section 3: SP, Y-Δ, and Δ-Y Reduction Steps & Move Conservation -/

/-- Exact degree-1 (leaf) predicate for vertex `v` with unique neighbor `a`. -/
def IsLeaf (G : Multigraph) (v a : Nat) : Prop :=
  v ∈ G.verts ∧ a ≠ v ∧ G.mult v a = 1 ∧ ∀ z, z ≠ a → G.mult v z = 0

/-- Exact degree-2 (series) predicate for vertex `v` with distinct neighbors `a, b`. -/
def IsSeries (G : Multigraph) (v a b : Nat) : Prop :=
  v ∈ G.verts ∧ a ≠ v ∧ b ≠ v ∧ a ≠ b ∧
  G.mult v a = 1 ∧ G.mult v b = 1 ∧ ∀ z, z ≠ a → z ≠ b → G.mult v z = 0

/-- Exact degree-3 (wye) predicate for vertex `v` with 3 distinct neighbors `a, b, c`. -/
def IsWye (G : Multigraph) (v a b c : Nat) : Prop :=
  v ∈ G.verts ∧ a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
  G.mult v a = 1 ∧ G.mult v b = 1 ∧ G.mult v c = 1 ∧
  ∀ z, z ≠ a → z ≠ b → z ≠ c → G.mult v z = 0

/-- Triangle predicate for 3 distinct vertices `a, b, c`. -/
def IsTriangle (G : Multigraph) (a b c : Nat) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
  0 < G.mult a b ∧ 0 < G.mult b c ∧ 0 < G.mult c a

/-- Result of leaf deletion at `v` (adjacent to `a`). -/
def applyLeafDel (G : Multigraph) (v a : Nat) (h : G.IsLeaf v a) : Multigraph :=
  (G.deleteEdge v a).deleteIsoVertex v (fun z => by
    simp only [deleteEdge]
    by_cases hza : z = a
    · subst hza; simp [h.2.2.1]
    · have := h.2.2.2 z hza; omega)

/-- Result of series reduction at `v` (adjacent to `a, b`). -/
def applySeries (G : Multigraph) (v a b : Nat) (h : G.IsSeries v a b) : Multigraph :=
  let G1 := (G.deleteEdge v a).deleteEdge v b
  let G2 := G1.deleteIsoVertex v (fun z => by
    simp only [G1, deleteEdge]
    have hva := h.2.2.2.2.1
    have hvb := h.2.2.2.2.2.1
    have hav := h.2.1
    have hbv := h.2.2.1
    have hab := h.2.2.2.1
    by_cases hza : z = a
    · subst hza; simp [hab, hva]
    · by_cases hzb : z = b
      · subst hzb; simp [hab.symm, hvb]
      · have := h.2.2.2.2.2.2 z hza hzb; omega)
  have hva := h.2.2.2.2.1
  have hvb := h.2.2.2.2.2.1
  have ha : a ∈ G2.verts :=
    mem_eraseSorted.mpr ⟨(G.supported v a (by omega)).2, h.2.1⟩
  have hb : b ∈ G2.verts :=
    mem_eraseSorted.mpr ⟨(G.supported v b (by omega)).2, h.2.2.1⟩
  G2.addEdge a b ha hb

/-- Result of Y-Δ transform at degree-3 vertex `v` (neighbors `a, b, c`). -/
def applyYDelta (G : Multigraph) (v a b c : Nat) (h : G.IsWye v a b c) : Multigraph :=
  let G1 := ((G.deleteEdge v a).deleteEdge v b).deleteEdge v c
  let G2 := G1.deleteIsoVertex v (fun z => by
    simp only [G1, deleteEdge]
    have hav := h.2.1
    have hbv := h.2.2.1
    have hcv := h.2.2.2.1
    have hab := h.2.2.2.2.1
    have hbc := h.2.2.2.2.2.1
    have hca := h.2.2.2.2.2.2.1
    have hva := h.2.2.2.2.2.2.2.1
    have hvb := h.2.2.2.2.2.2.2.2.1
    have hvc := h.2.2.2.2.2.2.2.2.2.1
    by_cases hza : z = a
    · subst hza; simp [hab, hca.symm, hva]
    · by_cases hzb : z = b
      · subst hzb; simp [hab.symm, hbc, hvb]
      · by_cases hzc : z = c
        · subst hzc; simp [hca, hbc.symm, hvc, hcv]
        · have := h.2.2.2.2.2.2.2.2.2.2 z hza hzb hzc; omega)
  have hva := h.2.2.2.2.2.2.2.1
  have hvb := h.2.2.2.2.2.2.2.2.1
  have hvc := h.2.2.2.2.2.2.2.2.2.1
  have ha : a ∈ G2.verts :=
    mem_eraseSorted.mpr ⟨(G.supported v a (by omega)).2, h.2.1⟩
  have hb : b ∈ G2.verts :=
    mem_eraseSorted.mpr ⟨(G.supported v b (by omega)).2, h.2.2.1⟩
  have hc : c ∈ G2.verts :=
    mem_eraseSorted.mpr ⟨(G.supported v c (by omega)).2, h.2.2.2.1⟩
  ((G2.addEdge a b ha hb).addEdge b c hb hc).addEdge c a hc ha

/-- Result of Δ-Y transform on triangle `(a, b, c)` adding fresh vertex `w ∉ G.verts`. -/
def applyDeltaY (G : Multigraph) (a b c w : Nat) (h : G.IsTriangle a b c) : Multigraph :=
  let G1 := ((G.deleteEdge a b).deleteEdge b c).deleteEdge c a
  let G2 := G1.addIsoVertex w
  have ha : a ∈ G2.verts := mem_insertSorted.mpr (Or.inr (G.supported a b h.2.2.2.1).1)
  have hb : b ∈ G2.verts := mem_insertSorted.mpr (Or.inr (G.supported a b h.2.2.2.1).2)
  have hc : c ∈ G2.verts := mem_insertSorted.mpr (Or.inr (G.supported b c h.2.2.2.2.1).2)
  have hw : w ∈ G2.verts := mem_insertSorted.mpr (Or.inl rfl)
  ((G2.addEdge w a hw ha).addEdge w b hw hb).addEdge w c hw hc

end Multigraph

open Multigraph

/-- Cost-0 SP reduction step (each decreases `numEdges` by 1). -/
inductive SPStep : Multigraph → Multigraph → Prop where
  | loopDel (G : Multigraph) (u : Nat) (h : 0 < G.mult u u) :
      SPStep G (G.deleteEdge u u)
  | parallelMerge (G : Multigraph) (u v : Nat) (hne : u ≠ v) (h : 2 ≤ G.mult u v) :
      SPStep G (G.deleteEdge u v)
  | leafDel (G : Multigraph) (v a : Nat) (h : G.IsLeaf v a) :
      SPStep G (G.applyLeafDel v a h)
  | series (G : Multigraph) (v a b : Nat) (h : G.IsSeries v a b) :
      SPStep G (G.applySeries v a b h)

/-- Cost-1 Y-Δ step (preserves `numEdges`). -/
inductive YDeltaStep : Multigraph → Multigraph → Prop where
  | yDelta (G : Multigraph) (v a b c : Nat) (h : G.IsWye v a b c) :
      YDeltaStep G (G.applyYDelta v a b c h)

/-- Cost-1 Δ-Y step (preserves `numEdges`). -/
inductive DeltaYStep : Multigraph → Multigraph → Prop where
  | deltaY (G : Multigraph) (a b c w : Nat) (h : G.IsTriangle a b c) (hw : w ∉ G.verts) :
      DeltaYStep G (G.applyDeltaY a b c w h)

/-- Cost-1 Y-Δ or Δ-Y step (preserves `numEdges`). -/
inductive YDStep : Multigraph → Multigraph → Prop where
  | yDelta {G G' : Multigraph} : YDeltaStep G G' → YDStep G G'
  | deltaY {G G' : Multigraph} : DeltaYStep G G' → YDStep G G'

theorem spStep_numEdges {G G' : Multigraph} (h : SPStep G G') :
    G'.numEdges + 1 = G.numEdges := by
  cases h with
  | loopDel u hu =>
    exact numEdges_deleteEdge G u u hu
  | parallelMerge u v _ huv =>
    exact numEdges_deleteEdge G u v (by omega)
  | leafDel v a h =>
    unfold applyLeafDel
    have hva := h.2.2.1
    rw [numEdges_deleteIsoVertex (G.deleteEdge v a) v h.1]
    exact numEdges_deleteEdge G v a (by omega)
  | series v a b h =>
    unfold applySeries
    dsimp only
    rw [numEdges_addEdge, numEdges_deleteIsoVertex ((G.deleteEdge v a).deleteEdge v b) v h.1]
    have hva := h.2.2.2.2.1
    have hvb := h.2.2.2.2.2.1
    have hab := h.2.2.2.1
    have hbv := h.2.2.1
    have h1 : ((G.deleteEdge v a).deleteEdge v b).numEdges + 1 = (G.deleteEdge v a).numEdges := by
      apply numEdges_deleteEdge
      simp only [deleteEdge]
      split
      · omega
      · omega
    have h2 : (G.deleteEdge v a).numEdges + 1 = G.numEdges :=
      numEdges_deleteEdge G v a (by omega)
    omega

theorem yDeltaStep_numEdges {G G' : Multigraph} (h : YDeltaStep G G') :
    G'.numEdges = G.numEdges := by
  cases h with
  | yDelta v a b c h =>
    unfold applyYDelta
    dsimp only
    rw [numEdges_addEdge, numEdges_addEdge, numEdges_addEdge,
        numEdges_deleteIsoVertex (((G.deleteEdge v a).deleteEdge v b).deleteEdge v c) v h.1]
    have hne_ab := h.2.2.2.2.1
    have hne_bc := h.2.2.2.2.2.1
    have hne_ca := h.2.2.2.2.2.2.1
    have hne_av := h.2.1
    have hne_bv := h.2.2.1
    have hne_cv := h.2.2.2.1
    have hva := h.2.2.2.2.2.2.2.1
    have hvb := h.2.2.2.2.2.2.2.2.1
    have hvc := h.2.2.2.2.2.2.2.2.2.1
    have h3 : (((G.deleteEdge v a).deleteEdge v b).deleteEdge v c).numEdges + 1 =
        ((G.deleteEdge v a).deleteEdge v b).numEdges := by
      apply numEdges_deleteEdge
      simp only [deleteEdge]
      split
      · omega
      · split <;> omega
    have h2 : ((G.deleteEdge v a).deleteEdge v b).numEdges + 1 = (G.deleteEdge v a).numEdges := by
      apply numEdges_deleteEdge
      simp only [deleteEdge]
      split <;> omega
    have h1 : (G.deleteEdge v a).numEdges + 1 = G.numEdges :=
      numEdges_deleteEdge G v a (by omega)
    omega

theorem deltaYStep_numEdges {G G' : Multigraph} (h : DeltaYStep G G') :
    G'.numEdges = G.numEdges := by
  cases h with
  | deltaY a b c w h hw =>
    unfold applyDeltaY
    dsimp only
    rw [numEdges_addEdge, numEdges_addEdge, numEdges_addEdge,
        numEdges_addIsoVertex (((G.deleteEdge a b).deleteEdge b c).deleteEdge c a) w hw]
    have hne_ab := h.1
    have hne_bc := h.2.1
    have hne_ca := h.2.2.1
    have hab := h.2.2.2.1
    have hbc := h.2.2.2.2.1
    have hca := h.2.2.2.2.2
    have h3 : (((G.deleteEdge a b).deleteEdge b c).deleteEdge c a).numEdges + 1 =
        ((G.deleteEdge a b).deleteEdge b c).numEdges := by
      apply numEdges_deleteEdge
      simp only [deleteEdge]
      split
      · omega
      · split <;> omega
    have h2 : ((G.deleteEdge a b).deleteEdge b c).numEdges + 1 = (G.deleteEdge a b).numEdges := by
      apply numEdges_deleteEdge
      simp only [deleteEdge]
      split <;> omega
    have h1 : (G.deleteEdge a b).numEdges + 1 = G.numEdges :=
      numEdges_deleteEdge G a b hab
    omega

theorem ydStep_numEdges {G G' : Multigraph} (h : YDStep G G') :
    G'.numEdges = G.numEdges := by
  cases h with
  | yDelta h => exact yDeltaStep_numEdges h
  | deltaY h => exact deltaYStep_numEdges h

/-- Reduction sequence recording exact SP move count `s` and YD move count `k`. -/
inductive ReduceSeq : Multigraph → Multigraph → Nat → Nat → Prop where
  | refl (G : Multigraph) : ReduceSeq G G 0 0
  | sp {G G' H : Multigraph} {s k : Nat} :
      SPStep G G' → ReduceSeq G' H s k → ReduceSeq G H (s + 1) k
  | yd {G G' H : Multigraph} {s k : Nat} :
      YDStep G G' → ReduceSeq G' H s k → ReduceSeq G H s (k + 1)

theorem reduceSeq_numEdges {G H : Multigraph} {s k : Nat} (h : ReduceSeq G H s k) :
    H.numEdges + s = G.numEdges := by
  induction h with
  | refl _ => omega
  | sp hsp _ ih =>
    have := spStep_numEdges hsp
    omega
  | yd hyd _ ih =>
    have := ydStep_numEdges hyd
    omega

/-- **Total Moves Conservation**: Any reduction sequence from `G` to an edgeless graph `H`
(in particular `K₁` for connected `G`) with `k` Y-Δ/Δ-Y moves uses **exact** `G.numEdges`
SP moves, so total moves `= G.numEdges + k`. -/
theorem total_moves_conservation {G H : Multigraph} {s k : Nat}
    (h : ReduceSeq G H s k) (hH : H.numEdges = 0) :
    s = G.numEdges ∧ s + k = G.numEdges + k := by
  have heq := reduceSeq_numEdges h
  omega

/-- Reachable to an edgeless graph (for connected `G`, equivalently `K₁`) using at most `k`
Y-Δ / Δ-Y moves and arbitrarily many SP moves. -/
inductive CanReduceIn : Multigraph → Nat → Prop where
  | done {G : Multigraph} {k : Nat} : G.numEdges = 0 → CanReduceIn G k
  | sp {G G' : Multigraph} {k : Nat} : SPStep G G' → CanReduceIn G' k → CanReduceIn G k
  | yd {G G' : Multigraph} {k : Nat} : YDStep G G' → CanReduceIn G' k → CanReduceIn G (k + 1)

/-- Reachable to an edgeless graph using at most `k` pure Y-Δ moves (no Δ-Y) and SP moves. -/
inductive CanReducePureYDIn : Multigraph → Nat → Prop where
  | done {G : Multigraph} {k : Nat} : G.numEdges = 0 → CanReducePureYDIn G k
  | sp {G G' : Multigraph} {k : Nat} : SPStep G G' → CanReducePureYDIn G' k → CanReducePureYDIn G k
  | yd {G G' : Multigraph} {k : Nat} : YDeltaStep G G' → CanReducePureYDIn G' k → CanReducePureYDIn G (k + 1)

theorem canReduceIn_mono {G : Multigraph} {k k' : Nat} (h : CanReduceIn G k) (hle : k ≤ k') :
    CanReduceIn G k' := by
  induction h generalizing k' with
  | done h0 => exact .done h0
  | sp hsp _ ih => exact .sp hsp (ih hle)
  | yd hyd _ ih =>
    cases k' with
    | zero => omega
    | succ k' => exact .yd hyd (ih (by omega))

theorem canReducePureYDIn_mono {G : Multigraph} {k k' : Nat}
    (h : CanReducePureYDIn G k) (hle : k ≤ k') :
    CanReducePureYDIn G k' := by
  induction h generalizing k' with
  | done h0 => exact .done h0
  | sp hsp _ ih => exact .sp hsp (ih hle)
  | yd hyd _ ih =>
    cases k' with
    | zero => omega
    | succ k' => exact .yd hyd (ih (by omega))

/-- Reflexive-transitive closure of `SPStep`. -/
inductive SPReach : Multigraph → Multigraph → Prop where
  | refl (G : Multigraph) : SPReach G G
  | head {G G' H : Multigraph} : SPStep G G' → SPReach G' H → SPReach G H

theorem canReduceIn_of_spReach {G G' : Multigraph} {k : Nat}
    (hr : SPReach G G') (h : CanReduceIn G' k) : CanReduceIn G k := by
  induction hr with
  | refl _ => exact h
  | head hsp _ ih => exact .sp hsp (ih h)

theorem canReducePureYDIn_of_spReach {G G' : Multigraph} {k : Nat}
    (hr : SPReach G G') (h : CanReducePureYDIn G' k) : CanReducePureYDIn G k := by
  induction hr with
  | refl _ => exact h
  | head hsp _ ih => exact .sp hsp (ih h)

/-! ### Section 4: Graph Isomorphism and Isolated-Vertex Invariance -/

/-- Graph isomorphism between two multigraphs. -/
structure GraphIso (G₁ G₂ : Multigraph) where
  toFun : Nat → Nat
  invFun : Nat → Nat
  left_inv : ∀ x ∈ G₁.verts, invFun (toFun x) = x
  right_inv : ∀ y ∈ G₂.verts, toFun (invFun y) = y
  map_mem : ∀ x, x ∈ G₁.verts → toFun x ∈ G₂.verts
  inv_mem : ∀ y, y ∈ G₂.verts → invFun y ∈ G₁.verts
  map_mult : ∀ x ∈ G₁.verts, ∀ y ∈ G₁.verts, G₂.mult (toFun x) (toFun y) = G₁.mult x y

namespace GraphIso

def refl (G : Multigraph) : GraphIso G G where
  toFun := id
  invFun := id
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  map_mem _ hx := hx
  inv_mem _ hy := hy
  map_mult _ _ _ _ := rfl

def symm {G₁ G₂ : Multigraph} (e : GraphIso G₁ G₂) : GraphIso G₂ G₁ where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_mem := e.inv_mem
  inv_mem := e.map_mem
  map_mult x hx y hy := by
    have h1 := e.map_mult (e.invFun x) (e.inv_mem x hx) (e.invFun y) (e.inv_mem y hy)
    rw [e.right_inv x hx, e.right_inv y hy] at h1
    exact h1.symm

def trans {G₁ G₂ G₃ : Multigraph} (e₁ : GraphIso G₁ G₂) (e₂ : GraphIso G₂ G₃) :
    GraphIso G₁ G₃ where
  toFun x := e₂.toFun (e₁.toFun x)
  invFun z := e₁.invFun (e₂.invFun z)
  left_inv x hx := by rw [e₂.left_inv _ (e₁.map_mem x hx), e₁.left_inv x hx]
  right_inv z hz := by rw [e₁.right_inv _ (e₂.inv_mem z hz), e₂.right_inv z hz]
  map_mem x hx := e₂.map_mem _ (e₁.map_mem x hx)
  inv_mem z hz := e₁.inv_mem _ (e₂.inv_mem z hz)
  map_mult x hx y hy := by
    rw [e₂.map_mult _ (e₁.map_mem x hx) _ (e₁.map_mem y hy), e₁.map_mult x hx y hy]

theorem inj {G₁ G₂ : Multigraph} (e : GraphIso G₁ G₂) {x y : Nat}
    (hx : x ∈ G₁.verts) (hy : y ∈ G₁.verts) (heq : e.toFun x = e.toFun y) : x = y := by
  have := congrArg e.invFun heq
  rw [e.left_inv x hx, e.left_inv y hy] at this
  exact this

theorem ne_of_ne {G₁ G₂ : Multigraph} (e : GraphIso G₁ G₂) {x y : Nat}
    (hx : x ∈ G₁.verts) (hy : y ∈ G₁.verts) (hne : x ≠ y) : e.toFun x ≠ e.toFun y :=
  fun heq => hne (e.inj hx hy heq)

theorem numEdges_eq_zero {G₁ G₂ : Multigraph} (e : GraphIso G₁ G₂) (h : G₁.numEdges = 0) :
    G₂.numEdges = 0 := by
  rw [numEdges_eq_zero_iff] at h ⊢
  intro u v
  by_cases hu : u ∈ G₂.verts
  · by_cases hv : v ∈ G₂.verts
    · have h1 := e.map_mult (e.invFun u) (e.inv_mem u hu) (e.invFun v) (e.inv_mem v hv)
      rw [e.right_inv u hu, e.right_inv v hv] at h1
      rw [h1, h]
    · exact G₂.mult_eq_zero_of_not_mem_right hv
  · exact G₂.mult_eq_zero_of_not_mem_left hu

/-- Helper: restrict an isomorphism after deleting one vertex from both graphs. -/
def restrictErase {G₁ G₂ G₁' G₂' : Multigraph} (e : GraphIso G₁ G₂) {v : Nat}
    (hv : v ∈ G₁.verts)
    (hv1 : G₁'.verts = eraseSorted v G₁.verts)
    (hv2 : G₂'.verts = eraseSorted (e.toFun v) G₂.verts)
    (hm : ∀ x ∈ G₁'.verts, ∀ y ∈ G₁'.verts, G₂'.mult (e.toFun x) (e.toFun y) = G₁'.mult x y) :
    GraphIso G₁' G₂' where
  toFun := e.toFun
  invFun := e.invFun
  left_inv x hx := e.left_inv x (mem_eraseSorted.mp (hv1 ▸ hx)).1
  right_inv y hy := e.right_inv y (mem_eraseSorted.mp (hv2 ▸ hy)).1
  map_mem x hx := by
    rw [hv2, mem_eraseSorted]
    have ⟨hx1, hxv⟩ := mem_eraseSorted.mp (hv1 ▸ hx)
    exact ⟨e.map_mem x hx1, e.ne_of_ne hx1 hv hxv⟩
  inv_mem y hy := by
    rw [hv1, mem_eraseSorted]
    have ⟨hy2, hyv⟩ := mem_eraseSorted.mp (hv2 ▸ hy)
    refine ⟨e.inv_mem y hy2, fun heq => hyv ?_⟩
    have := congrArg e.toFun heq
    rw [e.right_inv y hy2] at this
    exact this
  map_mult := hm

/-- Helper: extend an isomorphism by pairing a fresh vertex `w` with `w'`. -/
def extendInsert {G₁ G₂ G₁' G₂' : Multigraph} (e : GraphIso G₁ G₂) {w w' : Nat}
    (hw : w ∉ G₁.verts) (hw' : w' ∉ G₂.verts)
    (hv1 : G₁'.verts = insertSorted w G₁.verts)
    (hv2 : G₂'.verts = insertSorted w' G₂.verts)
    (hm : ∀ x ∈ G₁'.verts, ∀ y ∈ G₁'.verts,
      G₂'.mult (if x = w then w' else e.toFun x) (if y = w then w' else e.toFun y) =
      G₁'.mult x y) :
    GraphIso G₁' G₂' where
  toFun x := if x = w then w' else e.toFun x
  invFun y := if y = w' then w else e.invFun y
  left_inv x hx := by
    rw [hv1, mem_insertSorted] at hx
    rcases hx with rfl | hx
    · simp
    · have hxw : x ≠ w := fun h => hw (h ▸ hx)
      have hfw' : e.toFun x ≠ w' := fun h => hw' (h ▸ e.map_mem x hx)
      simp [hxw, hfw', e.left_inv x hx]
  right_inv y hy := by
    rw [hv2, mem_insertSorted] at hy
    rcases hy with rfl | hy
    · simp
    · have hyw' : y ≠ w' := fun h => hw' (h ▸ hy)
      have hfw : e.invFun y ≠ w := fun h => hw (h ▸ e.inv_mem y hy)
      simp [hyw', hfw, e.right_inv y hy]
  map_mem x hx := by
    rw [hv1, mem_insertSorted] at hx
    rw [hv2, mem_insertSorted]
    rcases hx with rfl | hx
    · simp
    · have hxw : x ≠ w := fun h => hw (h ▸ hx)
      simp [hxw, e.map_mem x hx]
  inv_mem y hy := by
    rw [hv2, mem_insertSorted] at hy
    rw [hv1, mem_insertSorted]
    rcases hy with rfl | hy
    · simp
    · have hyw' : y ≠ w' := fun h => hw' (h ▸ hy)
      simp [hyw', e.inv_mem y hy]
  map_mult := hm

/-- Propositional isomorphism predicate between two multigraphs. -/
def Iso (G₁ G₂ : Multigraph) : Prop := Nonempty (GraphIso G₁ G₂)

theorem Iso.symm {G₁ G₂ : Multigraph} (h : Iso G₁ G₂) : Iso G₂ G₁ :=
  let ⟨e⟩ := h; ⟨e.symm⟩

theorem Iso.trans {G₁ G₂ G₃ : Multigraph} (h1 : Iso G₁ G₂) (h2 : Iso G₂ G₃) : Iso G₁ G₃ :=
  let ⟨e1⟩ := h1; let ⟨e2⟩ := h2; ⟨e1.trans e2⟩

theorem map_spStep {G₁ G₂ G₁' : Multigraph} (e : GraphIso G₁ G₂) (h : SPStep G₁ G₁') :
    ∃ G₂', SPStep G₂ G₂' ∧ Iso G₁' G₂' := by
  cases h with
  | loopDel u hu =>
    have hu1 : u ∈ G₁.verts := (G₁.supported u u hu).1
    have hu2 : 0 < G₂.mult (e.toFun u) (e.toFun u) := by
      rw [e.map_mult u hu1 u hu1]; exact hu
    refine ⟨G₂.deleteEdge (e.toFun u) (e.toFun u), .loopDel G₂ (e.toFun u) hu2, ⟨?_⟩⟩
    exact
      { toFun := e.toFun, invFun := e.invFun
        left_inv := e.left_inv, right_inv := e.right_inv
        map_mem := e.map_mem, inv_mem := e.inv_mem
        map_mult := fun x hx y hy => by
          simp only [deleteEdge]
          rw [e.map_mult x hx y hy]
          have hx' : e.toFun x = e.toFun u ↔ x = u :=
            ⟨e.inj hx hu1, fun h => h ▸ rfl⟩
          have hy' : e.toFun y = e.toFun u ↔ y = u :=
            ⟨e.inj hy hu1, fun h => h ▸ rfl⟩
          simp [hx', hy'] }
  | parallelMerge u v hne huv =>
    have hu1 : u ∈ G₁.verts := (G₁.supported u v (by omega)).1
    have hv1 : v ∈ G₁.verts := (G₁.supported u v (by omega)).2
    have hne2 : e.toFun u ≠ e.toFun v := e.ne_of_ne hu1 hv1 hne
    have huv2 : 2 ≤ G₂.mult (e.toFun u) (e.toFun v) := by
      rw [e.map_mult u hu1 v hv1]; exact huv
    refine ⟨G₂.deleteEdge (e.toFun u) (e.toFun v), .parallelMerge G₂ _ _ hne2 huv2, ⟨?_⟩⟩
    exact
      { toFun := e.toFun, invFun := e.invFun
        left_inv := e.left_inv, right_inv := e.right_inv
        map_mem := e.map_mem, inv_mem := e.inv_mem
        map_mult := fun x hx y hy => by
          simp only [deleteEdge]
          rw [e.map_mult x hx y hy]
          have hxu : e.toFun x = e.toFun u ↔ x = u := ⟨e.inj hx hu1, fun h => h ▸ rfl⟩
          have hxv : e.toFun x = e.toFun v ↔ x = v := ⟨e.inj hx hv1, fun h => h ▸ rfl⟩
          have hyu : e.toFun y = e.toFun u ↔ y = u := ⟨e.inj hy hu1, fun h => h ▸ rfl⟩
          have hyv : e.toFun y = e.toFun v ↔ y = v := ⟨e.inj hy hv1, fun h => h ▸ rfl⟩
          simp [hxu, hxv, hyu, hyv] }
  | leafDel v a hl =>
    have hv1 : v ∈ G₁.verts := hl.1
    have hva1 : G₁.mult v a = 1 := hl.2.2.1
    have ha1 : a ∈ G₁.verts := (G₁.supported v a (by omega)).2
    have hl2 : G₂.IsLeaf (e.toFun v) (e.toFun a) := by
      refine ⟨e.map_mem v hv1, e.ne_of_ne ha1 hv1 hl.2.1, ?_, ?_⟩
      · rw [e.map_mult v hv1 a ha1]; exact hva1
      · intro z hza
        by_cases hz : z ∈ G₂.verts
        · have h1 := e.map_mult v hv1 (e.invFun z) (e.inv_mem z hz)
          rw [e.right_inv z hz] at h1
          rw [h1]
          apply hl.2.2.2
          intro heq
          apply hza
          have := congrArg e.toFun heq
          rw [e.right_inv z hz] at this
          exact this
        · exact G₂.mult_eq_zero_of_not_mem_right hz
    refine ⟨G₂.applyLeafDel (e.toFun v) (e.toFun a) hl2, .leafDel G₂ _ _ hl2, ⟨?_⟩⟩
    apply e.restrictErase hv1 rfl rfl
    intro x hx y hy
    have ⟨hx1, hxv⟩ := mem_eraseSorted.mp hx
    have ⟨hy1, hyv⟩ := mem_eraseSorted.mp hy
    simp only [applyLeafDel, deleteIsoVertex, deleteEdge]
    rw [e.map_mult x hx1 y hy1]
    have hxv2 : e.toFun x ≠ e.toFun v := e.ne_of_ne hx1 hv1 hxv
    have hyv2 : e.toFun y ≠ e.toFun v := e.ne_of_ne hy1 hv1 hyv
    simp [hxv, hyv, hxv2, hyv2]
  | series v a b hs =>
    have hv1 : v ∈ G₁.verts := hs.1
    have hva1 : G₁.mult v a = 1 := hs.2.2.2.2.1
    have hvb1 : G₁.mult v b = 1 := hs.2.2.2.2.2.1
    have ha1 : a ∈ G₁.verts := (G₁.supported v a (by omega)).2
    have hb1 : b ∈ G₁.verts := (G₁.supported v b (by omega)).2
    have hs2 : G₂.IsSeries (e.toFun v) (e.toFun a) (e.toFun b) := by
      refine ⟨e.map_mem v hv1, e.ne_of_ne ha1 hv1 hs.2.1, e.ne_of_ne hb1 hv1 hs.2.2.1,
        e.ne_of_ne ha1 hb1 hs.2.2.2.1, ?_, ?_, ?_⟩
      · rw [e.map_mult v hv1 a ha1]; exact hva1
      · rw [e.map_mult v hv1 b hb1]; exact hvb1
      · intro z hza hzb
        by_cases hz : z ∈ G₂.verts
        · have h1 := e.map_mult v hv1 (e.invFun z) (e.inv_mem z hz)
          rw [e.right_inv z hz] at h1
          rw [h1]
          apply hs.2.2.2.2.2.2
          · intro heq; apply hza; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
          · intro heq; apply hzb; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
        · exact G₂.mult_eq_zero_of_not_mem_right hz
    refine ⟨G₂.applySeries (e.toFun v) (e.toFun a) (e.toFun b) hs2, .series G₂ _ _ _ hs2, ⟨?_⟩⟩
    apply e.restrictErase hv1 rfl rfl
    intro x hx y hy
    have ⟨hx1, hxv⟩ := mem_eraseSorted.mp hx
    have ⟨hy1, hyv⟩ := mem_eraseSorted.mp hy
    simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge]
    rw [e.map_mult x hx1 y hy1]
    have hxv2 : e.toFun x ≠ e.toFun v := e.ne_of_ne hx1 hv1 hxv
    have hyv2 : e.toFun y ≠ e.toFun v := e.ne_of_ne hy1 hv1 hyv
    have hxa : e.toFun x = e.toFun a ↔ x = a := ⟨e.inj hx1 ha1, fun h => h ▸ rfl⟩
    have hxb : e.toFun x = e.toFun b ↔ x = b := ⟨e.inj hx1 hb1, fun h => h ▸ rfl⟩
    have hya : e.toFun y = e.toFun a ↔ y = a := ⟨e.inj hy1 ha1, fun h => h ▸ rfl⟩
    have hyb : e.toFun y = e.toFun b ↔ y = b := ⟨e.inj hy1 hb1, fun h => h ▸ rfl⟩
    simp [hxv, hyv, hxv2, hyv2, hxa, hxb, hya, hyb]

theorem map_yDeltaStep {G₁ G₂ G₁' : Multigraph} (e : GraphIso G₁ G₂) (h : YDeltaStep G₁ G₁') :
    ∃ G₂', YDeltaStep G₂ G₂' ∧ Iso G₁' G₂' := by
  cases h with
  | yDelta v a b c hw =>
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
          rw [e.right_inv z hz] at h1
          rw [h1]
          apply hw.2.2.2.2.2.2.2.2.2.2
          · intro heq; apply hza; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
          · intro heq; apply hzb; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
          · intro heq; apply hzc; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
        · exact G₂.mult_eq_zero_of_not_mem_right hz
    refine ⟨G₂.applyYDelta (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c) hw2,
      .yDelta G₂ _ _ _ _ hw2, ⟨?_⟩⟩
    apply e.restrictErase hv1 rfl rfl
    intro x hx y hy
    have ⟨hx1, hxv⟩ := mem_eraseSorted.mp hx
    have ⟨hy1, hyv⟩ := mem_eraseSorted.mp hy
    simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]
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

theorem map_deltaYStep {G₁ G₂ G₁' : Multigraph} (e : GraphIso G₁ G₂) (h : DeltaYStep G₁ G₁') :
    ∃ G₂', DeltaYStep G₂ G₂' ∧ Iso G₁' G₂' := by
  cases h with
  | deltaY a b c w ht hw =>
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
    refine ⟨G₂.applyDeltaY (e.toFun a) (e.toFun b) (e.toFun c) w' ht2,
      .deltaY G₂ _ _ _ w' ht2 hw', ⟨?_⟩⟩
    apply e.extendInsert hw hw' rfl rfl
    intro x hx y hy
    simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge] at hx hy ⊢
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

end GraphIso

theorem canReduceIn_of_iso {G₁ G₂ : Multigraph} {k : Nat}
    (e : GraphIso.Iso G₁ G₂) (h : CanReduceIn G₁ k) : CanReduceIn G₂ k := by
  induction h generalizing G₂ with
  | done h0 =>
    rcases e with ⟨e⟩
    exact .done (e.numEdges_eq_zero h0)
  | sp hsp _ ih =>
    rcases e with ⟨e⟩
    rcases e.map_spStep hsp with ⟨G₂', hsp2, e'⟩
    exact .sp hsp2 (ih e')
  | yd hyd _ ih =>
    rcases e with ⟨e⟩
    cases hyd with
    | yDelta hyd =>
      rcases e.map_yDeltaStep hyd with ⟨G₂', hyd2, e'⟩
      exact .yd (.yDelta hyd2) (ih e')
    | deltaY hdy =>
      rcases e.map_deltaYStep hdy with ⟨G₂', hdy2, e'⟩
      exact .yd (.deltaY hdy2) (ih e')

theorem canReducePureYDIn_of_iso {G₁ G₂ : Multigraph} {k : Nat}
    (e : GraphIso.Iso G₁ G₂) (h : CanReducePureYDIn G₁ k) : CanReducePureYDIn G₂ k := by
  induction h generalizing G₂ with
  | done h0 =>
    rcases e with ⟨e⟩
    exact .done (e.numEdges_eq_zero h0)
  | sp hsp _ ih =>
    rcases e with ⟨e⟩
    rcases e.map_spStep hsp with ⟨G₂', hsp2, e'⟩
    exact .sp hsp2 (ih e')
  | yd hyd _ ih =>
    rcases e with ⟨e⟩
    rcases e.map_yDeltaStep hyd with ⟨G₂', hyd2, e'⟩
    exact .yd hyd2 (ih e')

/-- Swap two natural numbers `u` and `v`. -/
def swapNat (u v x : Nat) : Nat :=
  if x = u then v else if x = v then u else x

theorem swapNat_invol (u v x : Nat) : swapNat u v (swapNat u v x) = x := by
  unfold swapNat
  by_cases h1 : x = u
  · subst h1; by_cases h2 : x = v <;> simp [h2]
  · by_cases h2 : x = v
    · subst h2; simp
    · simp [h1, h2]

theorem iso_contractEdge_swap (G : Multigraph) (u v : Nat) (hne : u ≠ v) (huv : 0 < G.mult u v) :
    GraphIso.Iso (G.contractEdge u v hne huv)
      (G.contractEdge v u hne.symm (by rw [G.symm]; exact huv)) := by
  refine ⟨{ toFun := swapNat u v, invFun := swapNat u v,
            left_inv := fun x _ => swapNat_invol u v x,
            right_inv := fun y _ => swapNat_invol u v y,
            map_mem := ?_, inv_mem := ?_, map_mult := ?_ }⟩
  · intro x hx
    simp only [contractEdge, mem_eraseSorted] at hx ⊢
    unfold swapNat
    by_cases hxu : x = u
    · subst hxu; simp [hne.symm, (G.supported x v huv).2]
    · simp [hxu, hx.1, hx.2]
  · intro y hy
    simp only [contractEdge, mem_eraseSorted] at hy ⊢
    unfold swapNat
    by_cases hyv : y = v
    · subst hyv; simp [hne, hne.symm, (G.supported u y huv).1]
    · simp [hyv, hy.1, hy.2]
  · intro x hx y hy
    simp only [contractEdge, mem_eraseSorted] at hx hy ⊢
    have hxv := hx.2
    have hyv := hy.2
    unfold swapNat
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · subst hxu; subst hyu
      simp [hne, hne.symm, G.symm]
      omega
    · subst hxu
      simp [hxv, hyv, hyu, hne.symm]
      omega
    · subst hyu
      simp [hxv, hyv, hxu, hne.symm, G.symm]
      omega
    · simp [hxv, hyv, hxu, hyu]

/-- Adding a fresh isolated vertex commutes with `SPStep`. -/
theorem addIso_spStep {G G' : Multigraph} {z : Nat} (hz : z ∉ G.verts) (h : SPStep G G') :
    SPStep (G.addIsoVertex z) (G'.addIsoVertex z) := by
  cases h with
  | loopDel u hu =>
    have heq : (G.addIsoVertex z).deleteEdge u u = (G.deleteEdge u u).addIsoVertex z := by
      ext x <;> rfl
    rw [← heq]
    exact .loopDel (G.addIsoVertex z) u hu
  | parallelMerge u v hne huv =>
    have heq : (G.addIsoVertex z).deleteEdge u v = (G.deleteEdge u v).addIsoVertex z := by
      ext x <;> rfl
    rw [← heq]
    exact .parallelMerge (G.addIsoVertex z) u v hne huv
  | leafDel v a hl =>
    have hzv : z ≠ v := fun h => hz (h ▸ hl.1)
    have hl' : (G.addIsoVertex z).IsLeaf v a :=
      ⟨mem_insertSorted.mpr (Or.inr hl.1), hl.2.1, hl.2.2.1, hl.2.2.2⟩
    have heq : (G.addIsoVertex z).applyLeafDel v a hl' = (G.applyLeafDel v a hl).addIsoVertex z := by
      ext x
      · simp only [applyLeafDel, deleteIsoVertex, addIsoVertex, deleteEdge,
          mem_eraseSorted, mem_insertSorted]
        constructor
        · rintro ⟨(rfl | hx), hxv⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxv⟩
        · rintro (rfl | ⟨hx, hxv⟩)
          · exact ⟨Or.inl rfl, hzv⟩
          · exact ⟨Or.inr hx, hxv⟩
      · rfl
    rw [← heq]
    exact .leafDel (G.addIsoVertex z) v a hl'
  | series v a b hs =>
    have hzv : z ≠ v := fun h => hz (h ▸ hs.1)
    have hs' : (G.addIsoVertex z).IsSeries v a b :=
      ⟨mem_insertSorted.mpr (Or.inr hs.1), hs.2.1, hs.2.2.1, hs.2.2.2.1,
        hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
    have heq : (G.addIsoVertex z).applySeries v a b hs' = (G.applySeries v a b hs).addIsoVertex z := by
      ext x
      · simp only [applySeries, addEdge, deleteIsoVertex, addIsoVertex, deleteEdge,
          mem_eraseSorted, mem_insertSorted]
        constructor
        · rintro ⟨(rfl | hx), hxv⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxv⟩
        · rintro (rfl | ⟨hx, hxv⟩)
          · exact ⟨Or.inl rfl, hzv⟩
          · exact ⟨Or.inr hx, hxv⟩
      · rfl
    rw [← heq]
    exact .series (G.addIsoVertex z) v a b hs'

/-- Adding a fresh isolated vertex commutes with `YDeltaStep`. -/
theorem addIso_yDeltaStep {G G' : Multigraph} {z : Nat} (hz : z ∉ G.verts) (h : YDeltaStep G G') :
    YDeltaStep (G.addIsoVertex z) (G'.addIsoVertex z) := by
  cases h with
  | yDelta v a b c hw =>
    have hzv : z ≠ v := fun h => hz (h ▸ hw.1)
    have hw' : (G.addIsoVertex z).IsWye v a b c :=
      ⟨mem_insertSorted.mpr (Or.inr hw.1), hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
        hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1,
        hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2⟩
    have heq : (G.addIsoVertex z).applyYDelta v a b c hw' =
        (G.applyYDelta v a b c hw).addIsoVertex z := by
      ext x
      · simp only [applyYDelta, addEdge, deleteIsoVertex, addIsoVertex, deleteEdge,
          mem_eraseSorted, mem_insertSorted]
        constructor
        · rintro ⟨(rfl | hx), hxv⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxv⟩
        · rintro (rfl | ⟨hx, hxv⟩)
          · exact ⟨Or.inl rfl, hzv⟩
          · exact ⟨Or.inr hx, hxv⟩
      · rfl
    rw [← heq]
    exact .yDelta (G.addIsoVertex z) v a b c hw'

/-- Adding a fresh isolated vertex preserves `CanReduceIn`. -/
theorem canReduceIn_addIso {G : Multigraph} {z k : Nat} (hz : z ∉ G.verts)
    (h : CanReduceIn G k) : CanReduceIn (G.addIsoVertex z) k := by
  induction h generalizing z with
  | done h0 =>
    exact .done (by rw [numEdges_addIsoVertex _ z hz]; exact h0)
  | @sp G0 G' _ hsp _ ih =>
    have hz' : z ∉ G'.verts := by
      cases hsp with
      | loopDel _ _ => exact hz
      | parallelMerge _ _ _ _ => exact hz
      | leafDel _ _ _ =>
        simp only [applyLeafDel, deleteIsoVertex, deleteEdge, mem_eraseSorted]
        intro h1; exact hz h1.1
      | series _ _ _ _ =>
        simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge, mem_eraseSorted]
        intro h1; exact hz h1.1
    exact .sp (addIso_spStep hz hsp) (ih hz')
  | @yd G0 G' _ hyd _ ih =>
    cases hyd with
    | yDelta hyd =>
      have hz' : z ∉ G'.verts := by
        cases hyd with
        | yDelta _ _ _ _ _ =>
          simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, mem_eraseSorted]
          intro h1; exact hz h1.1
      exact .yd (.yDelta (addIso_yDeltaStep hz hyd)) (ih hz')
    | deltaY hdy =>
      cases hdy with
      | deltaY a b c w ht hw =>
        let w' := freshVert (G0.addIsoVertex z).verts
        have hw' : w' ∉ (G0.addIsoVertex z).verts := not_mem_freshVert _
        have hw'G : w' ∉ G0.verts := fun h => hw' (mem_insertSorted.mpr (Or.inr h))
        have hw'z : w' ≠ z := fun h => hw' (h ▸ mem_insertSorted.mpr (Or.inl rfl))
        have ht' : (G0.addIsoVertex z).IsTriangle a b c := ht
        have hstep : DeltaYStep (G0.addIsoVertex z) ((G0.addIsoVertex z).applyDeltaY a b c w' ht') :=
          .deltaY _ a b c w' ht' hw'
        let z' := freshVert (G0.applyDeltaY a b c w ht).verts
        have hz' : z' ∉ (G0.applyDeltaY a b c w ht).verts := not_mem_freshVert _
        have hz'G : z' ∉ G0.verts := fun h => hz' (mem_insertSorted.mpr (Or.inr h))
        have hz'w : z' ≠ w := fun h => hz' (h ▸ mem_insertSorted.mpr (Or.inl rfl))
        have h1 : CanReduceIn ((G0.applyDeltaY a b c w ht).addIsoVertex z') _ := ih hz'
        have hiso : GraphIso ((G0.applyDeltaY a b c w ht).addIsoVertex z')
            ((G0.addIsoVertex z).applyDeltaY a b c w' ht') := by
          let f : Nat → Nat := fun x => if x = z' then z else if x = w then w' else x
          let g : Nat → Nat := fun y => if y = z then z' else if y = w' then w else y
          refine ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            simp only [addIsoVertex, applyDeltaY, addEdge, deleteEdge, mem_insertSorted] at hx
            simp only [f, g]
            rcases hx with rfl | rfl | hxG
            · simp
            · simp [hz'w.symm, hw'z]
            · have hxz' : x ≠ z' := fun h => hz'G (h ▸ hxG)
              have hxw : x ≠ w := fun h => hw (h ▸ hxG)
              have hxz : x ≠ z := fun h => hz (h ▸ hxG)
              have hxw' : x ≠ w' := fun h => hw'G (h ▸ hxG)
              simp [hxz', hxw, hxz, hxw']
          · intro y hy
            simp only [addIsoVertex, applyDeltaY, addEdge, deleteEdge, mem_insertSorted] at hy
            simp only [f, g]
            rcases hy with rfl | rfl | hyG
            · simp [hw'z, hz'w.symm]
            · simp
            · have hyz : y ≠ z := fun h => hz (h ▸ hyG)
              have hyw' : y ≠ w' := fun h => hw'G (h ▸ hyG)
              have hyz' : y ≠ z' := fun h => hz'G (h ▸ hyG)
              have hyw : y ≠ w := fun h => hw (h ▸ hyG)
              simp [hyz, hyw', hyz', hyw]
          · intro x hx
            simp only [addIsoVertex, applyDeltaY, addEdge, deleteEdge, mem_insertSorted] at hx ⊢
            simp only [f]
            rcases hx with rfl | rfl | hxG
            · simp
            · simp [hz'w.symm]
            · have hxz' : x ≠ z' := fun h => hz'G (h ▸ hxG)
              have hxw : x ≠ w := fun h => hw (h ▸ hxG)
              simp [hxz', hxw, hxG]
          · intro y hy
            simp only [addIsoVertex, applyDeltaY, addEdge, deleteEdge, mem_insertSorted] at hy ⊢
            simp only [g]
            rcases hy with rfl | rfl | hyG
            · simp [hz'w.symm, hw'z]
            · simp
            · have hyz : y ≠ z := fun h => hz (h ▸ hyG)
              have hyw' : y ≠ w' := fun h => hw'G (h ▸ hyG)
              simp [hyz, hyw', hyG]
          · intro x hx y hy
            simp only [addIsoVertex, applyDeltaY, addEdge, deleteEdge, mem_insertSorted] at hx hy ⊢
            simp only [f]
            have haG : a ∈ G0.verts := (G0.supported a b ht.2.2.2.1).1
            have hbG : b ∈ G0.verts := (G0.supported a b ht.2.2.2.1).2
            have hcG : c ∈ G0.verts := (G0.supported b c ht.2.2.2.2.1).2
            have hza : z ≠ a := fun h => hz (h ▸ haG)
            have hzb : z ≠ b := fun h => hz (h ▸ hbG)
            have hzc : z ≠ c := fun h => hz (h ▸ hcG)
            have hz'a : z' ≠ a := fun h => hz'G (h ▸ haG)
            have hz'b : z' ≠ b := fun h => hz'G (h ▸ hbG)
            have hz'c : z' ≠ c := fun h => hz'G (h ▸ hcG)
            have hwa : w ≠ a := fun h => hw (h ▸ haG)
            have hwb : w ≠ b := fun h => hw (h ▸ hbG)
            have hwc : w ≠ c := fun h => hw (h ▸ hcG)
            have hw'a : w' ≠ a := fun h => hw'G (h ▸ haG)
            have hw'b : w' ≠ b := fun h => hw'G (h ▸ hbG)
            have hw'c : w' ≠ c := fun h => hw'G (h ▸ hcG)
            rcases hx with rfl | rfl | hxG <;> rcases hy with rfl | rfl | hyG
            · simp [G0.mult_eq_zero_of_not_mem_left hz, G0.mult_eq_zero_of_not_mem_left hz'G,
                hza, hzb, hzc, hz'a, hz'b, hz'c, hw'z.symm, hz'w]
            · simp [hz'w.symm, G0.mult_eq_zero_of_not_mem_left hz, G0.mult_eq_zero_of_not_mem_left hz'G,
                hza, hzb, hzc, hz'a, hz'b, hz'c, hw'z.symm, hz'w]
            · have hyz' : y ≠ z' := fun h => hz'G (h ▸ hyG)
              have hyw : y ≠ w := fun h => hw (h ▸ hyG)
              simp [hyz', hyw, G0.mult_eq_zero_of_not_mem_left hz,
                G0.mult_eq_zero_of_not_mem_left hz'G, hza, hzb, hzc, hz'a, hz'b, hz'c,
                hw'z.symm, hz'w]
            · simp [hz'w.symm, G0.mult_eq_zero_of_not_mem_right hz, G0.mult_eq_zero_of_not_mem_right hz'G,
                hza, hzb, hzc, hz'a, hz'b, hz'c, hw'z.symm, hz'w]
            · simp [hz'w.symm, G0.mult_eq_zero_of_not_mem_left hw, G0.mult_eq_zero_of_not_mem_left hw'G,
                hwa, hwb, hwc, hw'a, hw'b, hw'c]
            · have hyz' : y ≠ z' := fun h => hz'G (h ▸ hyG)
              have hyx : y ≠ x := fun h => hw (h ▸ hyG)
              have hyw' : y ≠ w' := fun h => hw'G (h ▸ hyG)
              simp [hz'w.symm, hyz', hyx, hyw', G0.mult_eq_zero_of_not_mem_left hw,
                G0.mult_eq_zero_of_not_mem_left hw'G, hwa, hwb, hwc, hw'a, hw'b, hw'c]
            · have hxz' : x ≠ z' := fun h => hz'G (h ▸ hxG)
              have hxw : x ≠ w := fun h => hw (h ▸ hxG)
              simp [hxz', hxw, G0.mult_eq_zero_of_not_mem_right hz,
                G0.mult_eq_zero_of_not_mem_right hz'G, hza, hzb, hzc, hz'a, hz'b, hz'c,
                hw'z.symm, hz'w]
            · have hxz' : x ≠ z' := fun h => hz'G (h ▸ hxG)
              have hxy : x ≠ y := fun h => hw (h ▸ hxG)
              have hxw' : x ≠ w' := fun h => hw'G (h ▸ hxG)
              simp [hz'w.symm, hxz', hxy, hxw', G0.mult_eq_zero_of_not_mem_right hw,
                G0.mult_eq_zero_of_not_mem_right hw'G, hwa, hwb, hwc, hw'a, hw'b, hw'c]
            · have hxz' : x ≠ z' := fun h => hz'G (h ▸ hxG)
              have hxw : x ≠ w := fun h => hw (h ▸ hxG)
              have hxw' : x ≠ w' := fun h => hw'G (h ▸ hxG)
              have hyz' : y ≠ z' := fun h => hz'G (h ▸ hyG)
              have hyw : y ≠ w := fun h => hw (h ▸ hyG)
              have hyw' : y ≠ w' := fun h => hw'G (h ▸ hyG)
              simp [hxz', hxw, hxw', hyz', hyw, hyw']
        exact .yd (.deltaY hstep) (canReduceIn_of_iso ⟨hiso⟩ h1)

/-- Adding a fresh isolated vertex preserves `CanReducePureYDIn`. -/
theorem canReducePureYDIn_addIso {G : Multigraph} {z k : Nat} (hz : z ∉ G.verts)
    (h : CanReducePureYDIn G k) : CanReducePureYDIn (G.addIsoVertex z) k := by
  induction h generalizing z with
  | done h0 =>
    exact .done (by rw [numEdges_addIsoVertex _ z hz]; exact h0)
  | @sp G0 G' _ hsp _ ih =>
    have hz' : z ∉ G'.verts := by
      cases hsp with
      | loopDel _ _ => exact hz
      | parallelMerge _ _ _ _ => exact hz
      | leafDel _ _ _ =>
        simp only [applyLeafDel, deleteIsoVertex, deleteEdge, mem_eraseSorted]
        intro h1; exact hz h1.1
      | series _ _ _ _ =>
        simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge, mem_eraseSorted]
        intro h1; exact hz h1.1
    exact .sp (addIso_spStep hz hsp) (ih hz')
  | @yd G0 G' _ hyd _ ih =>
    have hz' : z ∉ G'.verts := by
      cases hyd with
      | yDelta _ _ _ _ _ =>
        simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, mem_eraseSorted]
        intro h1; exact hz h1.1
    exact .yd (addIso_yDeltaStep hz hyd) (ih hz')

/-! ### Section 5: Graph Minors and Theorem 1 (Quantitative Minor-Monotonicity) -/

/-- A single minor step `H ≤₁ G`: deleting an isolated vertex, deleting an edge,
or contracting a non-loop edge. -/
inductive IsMinorStep : Multigraph → Multigraph → Prop where
  | isoVertexDelete (G : Multigraph) (v : Nat) (hv : v ∈ G.verts)
      (hiso : ∀ x, G.mult v x = 0) :
      IsMinorStep (G.deleteIsoVertex v hiso) G
  | edgeDelete (G : Multigraph) (u v : Nat) (h : 0 < G.mult u v) :
      IsMinorStep (G.deleteEdge u v) G
  | edgeContract (G : Multigraph) (u v : Nat) (hne : u ≠ v) (h : 0 < G.mult u v) :
      IsMinorStep (G.contractEdge u v hne h) G

/-- Minor relation `IsMinor H G` (`H` is a minor of `G`), reflexive-transitive closure of
`IsMinorStep`. -/
inductive IsMinor : Multigraph → Multigraph → Prop where
  | refl (G : Multigraph) : IsMinor G G
  | step {H M G : Multigraph} : IsMinorStep H M → IsMinor M G → IsMinor H G

namespace IsMinor

theorem single {H G : Multigraph} (h : IsMinorStep H G) : IsMinor H G :=
  .step h (.refl G)

theorem trans {A B C : Multigraph} (h1 : IsMinor A B) (h2 : IsMinor B C) : IsMinor A C := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

end IsMinor

/-- Every `SPStep` is a single minor step! -/
theorem spStep_isMinorStep {G G' : Multigraph} (h : SPStep G G') : IsMinorStep G' G := by
  cases h with
  | loopDel u hu =>
    exact .edgeDelete G u u hu
  | parallelMerge u v _ huv =>
    exact .edgeDelete G u v (by omega)
  | leafDel v a hl =>
    have hva : G.mult v a = 1 := hl.2.2.1
    have hav : 0 < G.mult a v := by rw [G.symm]; omega
    have heq : G.applyLeafDel v a hl = G.contractEdge a v hl.2.1 hav := by
      ext x
      · rfl
      · rename_i y
        simp only [applyLeafDel, deleteIsoVertex, deleteEdge, contractEdge]
        by_cases hxv : x = v
        · subst hxv
          simp only [true_or, ↓reduceIte]
          by_cases hy : y = a
          · subst hy; simp [hva]
          · have := hl.2.2.2 y hy; omega
        · by_cases hyv : y = v
          · subst hyv
            simp only [or_true, ↓reduceIte]
            by_cases hx : x = a
            · subst hx; rw [G.symm]; simp [hva]
            · have := hl.2.2.2 x hx; rw [G.symm]; omega
          · simp only [hxv, hyv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
            by_cases hxa : x = a
            · subst hxa
              by_cases hya : y = x
              · subst hya
                have hvv : G.mult v v = 0 := hl.2.2.2 v hl.2.1.symm
                rw [G.symm y v]; simp [hva, hvv]
              · have hvy : G.mult v y = 0 := hl.2.2.2 y hya
                simp [hya, hvy]
            · by_cases hya : y = a
              · subst hya
                have hxv0 : G.mult x v = 0 := by rw [G.symm]; exact hl.2.2.2 x hxa
                simp [hxa, hxv0]
              · simp only [hxa, hya, false_and, ↓reduceIte]
    rw [heq]
    exact .edgeContract G a v hl.2.1 hav
  | series v a b hs =>
    have hva : G.mult v a = 1 := hs.2.2.2.2.1
    have hvb : G.mult v b = 1 := hs.2.2.2.2.2.1
    have hav : 0 < G.mult a v := by rw [G.symm]; omega
    have heq : G.applySeries v a b hs = G.contractEdge a v hs.2.1 hav := by
      ext x
      · rfl
      · rename_i y
        simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge, contractEdge]
        have hav_ne := hs.2.1
        have hbv_ne := hs.2.2.1
        have hab_ne := hs.2.2.2.1
        by_cases hxv : x = v
        · subst hxv
          simp only [true_or, ↓reduceIte]
          by_cases hya : y = a
          · subst hya; simp [hab_ne, hva, hav_ne.symm, hbv_ne.symm]
          · by_cases hyb : y = b
            · subst hyb; simp [hab_ne.symm, hvb, hav_ne.symm, hbv_ne.symm]
            · have := hs.2.2.2.2.2.2 y hya hyb
              have h1 : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
                intro hor; rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
              simp [h1]; omega
        · by_cases hyv : y = v
          · subst hyv
            simp only [or_true, ↓reduceIte]
            by_cases hxa : x = a
            · subst hxa; rw [G.symm]; simp [hab_ne, hva, hav_ne, hbv_ne.symm]
            · by_cases hxb : x = b
              · subst hxb; rw [G.symm]; simp [hab_ne.symm, hvb, hav_ne.symm, hbv_ne]
              · have := hs.2.2.2.2.2.2 x hxa hxb
                rw [G.symm]
                have h1 : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
                  intro hor; rcases hor with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
                simp [h1]; omega
          · simp only [hxv, hyv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
            by_cases hxa : x = a
            · subst hxa
              by_cases hya : y = x
              · subst hya
                have hvv : G.mult v v = 0 := hs.2.2.2.2.2.2 v hav_ne.symm hbv_ne.symm
                rw [G.symm y v]
                simp [hab_ne, hva, hvv]
              · by_cases hyb : y = b
                · subst hyb; simp [hya, hvb]
                · have hvy : G.mult v y = 0 := hs.2.2.2.2.2.2 y hya hyb
                  simp [hya, hyb, hvy]
            · by_cases hya : y = a
              · subst hya
                by_cases hxb : x = b
                · subst hxb; rw [G.symm x v]; simp [hxa, hvb]
                · have hxv0 : G.mult x v = 0 := by rw [G.symm]; exact hs.2.2.2.2.2.2 x hxa hxb
                  simp [hxa, hxb, hxv0]
              · simp [hxa, hya]
    rw [heq]
    exact .edgeContract G a v hs.2.1 hav

/-! ### Single-Step Simulation Lemmas for Theorem 1 -/

private theorem deleteEdge_comm (G : Multigraph) (a b c d : Nat) :
    (G.deleteEdge a b).deleteEdge c d = (G.deleteEdge c d).deleteEdge a b := by
  ext x
  · rfl
  · simp only [deleteEdge]; omega

private theorem deleteEdge_symm (G : Multigraph) (a b : Nat) :
    G.deleteEdge a b = G.deleteEdge b a := by
  ext x
  · rfl
  · rename_i y
    simp only [deleteEdge]
    have hiff : ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ↔ ((x = b ∧ y = a) ∨ (x = a ∧ y = b)) :=
      Or.comm
    simp [hiff]

private theorem isMinorStep_numEdges_zero {H G : Multigraph} (hm : IsMinorStep H G)
    (h0 : G.numEdges = 0) : H.numEdges = 0 := by
  rw [numEdges_eq_zero_iff] at h0
  cases hm with
  | isoVertexDelete _ v hv hiso =>
    rw [numEdges_deleteIsoVertex _ v hv hiso, numEdges_eq_zero_iff]
    exact h0
  | edgeDelete _ u v huv =>
    have := h0 u v; omega
  | edgeContract _ u v _ huv =>
    have := h0 u v; omega

private theorem isMinor_numEdges_zero {H G : Multigraph} (hm : IsMinor H G)
    (h0 : G.numEdges = 0) : H.numEdges = 0 := by
  induction hm with
  | refl _ => exact h0
  | step hs _ ih => exact isMinorStep_numEdges_zero hs (ih h0)

/-- Helper: `deleteIsoVertex` commutes with `deleteEdge`. -/
private theorem deleteIso_deleteEdge (G : Multigraph) (w a b : Nat)
    (hiso : ∀ z, G.mult w z = 0) :
    (G.deleteIsoVertex w hiso).deleteEdge a b =
      (G.deleteEdge a b).deleteIsoVertex w (fun z => by
        simp only [deleteEdge]; have := hiso z; omega) := by
  ext x <;> rfl

/-- Helper: `deleteIsoVertex` commutes with `applyLeafDel`. -/
private theorem deleteIso_leafDel (G : Multigraph) (w v a : Nat)
    (hiso : ∀ z, G.mult w z = 0) (hl : G.IsLeaf v a) (hwv : w ≠ v) :
    ∃ hl' : (G.deleteIsoVertex w hiso).IsLeaf v a,
      (G.deleteIsoVertex w hiso).applyLeafDel v a hl' =
        (G.applyLeafDel v a hl).deleteIsoVertex w (fun z => by
          simp only [applyLeafDel, deleteIsoVertex, deleteEdge]; have := hiso z; omega) := by
  have hl' : (G.deleteIsoVertex w hiso).IsLeaf v a :=
    ⟨mem_eraseSorted.mpr ⟨hl.1, hwv.symm⟩, hl.2.1, hl.2.2.1, hl.2.2.2⟩
  refine ⟨hl', ?_⟩
  ext x
  · simp only [applyLeafDel, deleteIsoVertex, deleteEdge, mem_eraseSorted]
    constructor
    · rintro ⟨⟨hx, hxw⟩, hxv⟩; exact ⟨⟨hx, hxv⟩, hxw⟩
    · rintro ⟨⟨hx, hxv⟩, hxw⟩; exact ⟨⟨hx, hxw⟩, hxv⟩
  · rfl

/-- Helper: `deleteIsoVertex` commutes with `applySeries`. -/
private theorem deleteIso_series (G : Multigraph) (w v a b : Nat)
    (hiso : ∀ z, G.mult w z = 0) (hs : G.IsSeries v a b) :
    ∃ hs' : (G.deleteIsoVertex w hiso).IsSeries v a b,
      (G.deleteIsoVertex w hiso).applySeries v a b hs' =
        (G.applySeries v a b hs).deleteIsoVertex w (fun z => by
          simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge]
          have hva := hs.2.2.2.2.1
          have hvb := hs.2.2.2.2.2.1
          have hwa : w ≠ a := by rintro rfl; have := hiso v; rw [G.symm] at this; omega
          have hwb : w ≠ b := by rintro rfl; have := hiso v; rw [G.symm] at this; omega
          have hwz := hiso z
          simp [hwa, hwb, hwz]) := by
  have hva := hs.2.2.2.2.1
  have hwv : w ≠ v := by rintro rfl; have := hiso a; omega
  have hs' : (G.deleteIsoVertex w hiso).IsSeries v a b :=
    ⟨mem_eraseSorted.mpr ⟨hs.1, hwv.symm⟩, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
  refine ⟨hs', ?_⟩
  ext x
  · simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge, mem_eraseSorted]
    constructor
    · rintro ⟨⟨hx, hxw⟩, hxv⟩; exact ⟨⟨hx, hxv⟩, hxw⟩
    · rintro ⟨⟨hx, hxv⟩, hxw⟩; exact ⟨⟨hx, hxw⟩, hxv⟩
  · rfl

/-- Helper: `deleteIsoVertex` commutes with `applyYDelta`. -/
private theorem deleteIso_yDelta (G : Multigraph) (w v a b c : Nat)
    (hiso : ∀ z, G.mult w z = 0) (hw : G.IsWye v a b c) :
    ∃ hw' : (G.deleteIsoVertex w hiso).IsWye v a b c,
      (G.deleteIsoVertex w hiso).applyYDelta v a b c hw' =
        (G.applyYDelta v a b c hw).deleteIsoVertex w (fun z => by
          simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]
          have hva := hw.2.2.2.2.2.2.2.1
          have hvb := hw.2.2.2.2.2.2.2.2.1
          have hvc := hw.2.2.2.2.2.2.2.2.2.1
          have hwa : w ≠ a := by rintro rfl; have := hiso v; rw [G.symm] at this; omega
          have hwb : w ≠ b := by rintro rfl; have := hiso v; rw [G.symm] at this; omega
          have hwc : w ≠ c := by rintro rfl; have := hiso v; rw [G.symm] at this; omega
          have hwz := hiso z
          simp [hwa, hwb, hwc, hwz]) := by
  have hva := hw.2.2.2.2.2.2.2.1
  have hwv : w ≠ v := by rintro rfl; have := hiso a; omega
  have hw' : (G.deleteIsoVertex w hiso).IsWye v a b c :=
    ⟨mem_eraseSorted.mpr ⟨hw.1, hwv.symm⟩, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
      hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨hw', ?_⟩
  ext x
  · simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, mem_eraseSorted]
    constructor
    · rintro ⟨⟨hx, hxw⟩, hxv⟩; exact ⟨⟨hx, hxv⟩, hxw⟩
    · rintro ⟨⟨hx, hxv⟩, hxw⟩; exact ⟨⟨hx, hxw⟩, hxv⟩
  · rfl

/-- Helper: `deleteIsoVertex` commutes with `applyDeltaY`. -/
private theorem deleteIso_deltaY (G : Multigraph) (w a b c z : Nat)
    (hwin : w ∈ G.verts) (hiso : ∀ u, G.mult w u = 0)
    (ht : G.IsTriangle a b c) (hz : z ∉ G.verts) :
    ∃ ht' : (G.deleteIsoVertex w hiso).IsTriangle a b c,
      z ∉ (G.deleteIsoVertex w hiso).verts ∧
      (G.deleteIsoVertex w hiso).applyDeltaY a b c z ht' =
        (G.applyDeltaY a b c z ht).deleteIsoVertex w (fun u => by
          simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge]
          have hab := ht.2.2.2.1
          have hbc := ht.2.2.2.2.1
          have hwa : w ≠ a := by rintro rfl; have := hiso b; omega
          have hwb : w ≠ b := by rintro rfl; have := hiso c; omega
          have hwc : w ≠ c := by rintro rfl; have := hiso b; rw [G.symm] at this; omega
          have hwz : w ≠ z := fun h => hz (h ▸ hwin)
          have hwu := hiso u
          simp [hwa, hwb, hwc, hwz, hwu]) := by
  have hz' : z ∉ (G.deleteIsoVertex w hiso).verts := fun h => hz (mem_eraseSorted.mp h).1
  have hwz : w ≠ z := fun h => hz (h ▸ hwin)
  refine ⟨ht, hz', ?_⟩
  ext x
  · simp only [applyDeltaY, addEdge, addIsoVertex, deleteIsoVertex, deleteEdge,
      mem_insertSorted, mem_eraseSorted]
    constructor
    · rintro (rfl | ⟨hx, hxw⟩)
      · exact ⟨Or.inl rfl, hwz.symm⟩
      · exact ⟨Or.inr hx, hxw⟩
    · rintro ⟨(rfl | hx), hxw⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hxw⟩
  · rfl

private theorem deleteEdge_addEdge (G : Multigraph) (a b : Nat) (ha : a ∈ G.verts) (hb : b ∈ G.verts) :
    (G.addEdge a b ha hb).deleteEdge a b = G := by
  ext x
  · rfl
  · simp only [deleteEdge, addEdge]; omega

private theorem contractEdge_addEdge_of_ne (G : Multigraph) (x y u v : Nat)
    (hxy : x ≠ y) (hmult : 0 < G.mult x y)
    (hu : u ∈ G.verts) (hv : v ∈ G.verts)
    (hne : ¬((x = u ∧ y = v) ∨ (x = v ∧ y = u))) :
    let u' := if u = y then x else u
    let v' := if v = y then x else v
    have hu' : u' ∈ (G.contractEdge x y hxy hmult).verts := by
      simp only [contractEdge, mem_eraseSorted, u']
      by_cases huy : u = y
      · simp [huy, hxy, (G.supported x y hmult).1]
      · simp [huy, hu]
    have hv' : v' ∈ (G.contractEdge x y hxy hmult).verts := by
      simp only [contractEdge, mem_eraseSorted, v']
      by_cases hvy : v = y
      · simp [hvy, hxy, (G.supported x y hmult).1]
      · simp [hvy, hv]
    (G.addEdge u v hu hv).contractEdge x y hxy (by simp only [addEdge]; omega) =
      (G.contractEdge x y hxy hmult).addEdge u' v' hu' hv' := by
  intro u' v' hu' hv'
  ext a
  · rfl
  · rename_i b
    simp only [contractEdge, addEdge]
    by_cases hay : a = y
    · subst hay; simp only [true_or, ↓reduceIte]
      have h1 : ¬((a = u' ∧ b = v') ∨ (a = v' ∧ b = u')) := by
        intro hor; rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
        · dsimp only [u'] at h1; split at h1 <;> omega
        · dsimp only [v'] at h1; split at h1 <;> omega
      simp [h1]
    · by_cases hby : b = y
      · subst hby; simp only [or_true, ↓reduceIte]
        have h1 : ¬((a = u' ∧ b = v') ∨ (a = v' ∧ b = u')) := by
          intro hor; rcases hor with ⟨_, h1⟩ | ⟨_, h1⟩
          · dsimp only [v'] at h1; split at h1 <;> omega
          · dsimp only [u'] at h1; split at h1 <;> omega
        simp [h1]
      · simp only [hay, hby, or_self, ↓reduceIte]
        have hif_xy : (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0) = 0 := if_neg hne
        by_cases hax : a = x <;> by_cases hbx : b = x
        · simp only [hax, hbx, and_self, ↓reduceIte, hif_xy, Nat.add_zero]
          dsimp only [u', v']
          by_cases huy : u = y <;> by_cases hvy : v = y <;>
            (simp only [huy, hvy, ↓reduceIte]; repeat' split) <;> omega
        · simp only [hax, hbx, and_false, ↓reduceIte]
          dsimp only [u', v']
          by_cases huy : u = y <;> by_cases hvy : v = y <;>
            (simp only [huy, hvy, ↓reduceIte]; repeat' split) <;>
            first | omega | (exfalso; simp_all)
        · simp only [hax, hbx, false_and, ↓reduceIte]
          dsimp only [u', v']
          by_cases huy : u = y <;> by_cases hvy : v = y <;>
            (simp only [huy, hvy, ↓reduceIte]; repeat' split) <;>
            first | omega | (exfalso; simp_all)
        · simp only [hax, hbx, and_self, ↓reduceIte]
          dsimp only [u', v']
          by_cases huy : u = y <;> by_cases hvy : v = y <;>
            (simp only [huy, hvy, ↓reduceIte]; repeat' split) <;> omega

/-- Helper: `contractEdge G x y` commutes with `deleteEdge G u v` (adjusting `y ↦ x`). -/
private theorem contractEdge_deleteEdge_of_ne (G : Multigraph) (x y u v : Nat)
    (hxy : x ≠ y) (hmult : 0 < G.mult x y) (huv : 0 < G.mult u v)
    (hne : ¬((x = u ∧ y = v) ∨ (x = v ∧ y = u))) :
    let u' := if u = y then x else u
    let v' := if v = y then x else v
    (G.contractEdge x y hxy hmult).deleteEdge u' v' =
      (G.deleteEdge u v).contractEdge x y hxy (by
        simp only [deleteEdge]; simp [hne]; exact hmult) := by
  intro u' v'
  have hmult' : 0 < (G.deleteEdge u v).mult x y := by
    simp only [deleteEdge]; simp [hne]; exact hmult
  have hxG : x ∈ G.verts := (G.supported x y hmult).1
  have huG : u ∈ G.verts := (G.supported u v huv).1
  have hvG : v ∈ G.verts := (G.supported u v huv).2
  have hu : u ∈ (G.deleteEdge u v).verts := huG
  have hv : v ∈ (G.deleteEdge u v).verts := hvG
  have hadd := contractEdge_addEdge_of_ne (G.deleteEdge u v) x y u v hxy hmult' hu hv hne
  have heqG : (G.deleteEdge u v).addEdge u v hu hv = G := addEdge_deleteEdge G u v huv
  have h1 : G.contractEdge x y hxy hmult =
      ((G.deleteEdge u v).contractEdge x y hxy hmult').addEdge u' v'
        (by simp only [contractEdge, deleteEdge, mem_eraseSorted, u']; by_cases huy : u = y <;> simp [huy, hxy, huG, hxG])
        (by simp only [contractEdge, deleteEdge, mem_eraseSorted, v']; by_cases hvy : v = y <;> simp [hvy, hxy, hvG, hxG]) := by
    calc G.contractEdge x y hxy hmult
        = ((G.deleteEdge u v).addEdge u v hu hv).contractEdge x y hxy (by simp only [addEdge]; omega) := by
            ext z
            · simp [heqG]
            · simp [heqG]
      _ = _ := hadd
  rw [h1, deleteEdge_addEdge]

/-- Helper: `deleteEdge G x y` vs `SPStep G G'` simulation. -/
private theorem sim_spStep_edgeDelete {G G' : Multigraph} {x y : Nat}
    (hxy : 0 < G.mult x y) (hsp : SPStep G G')
    {P : Multigraph → Prop}
    (hP_minor : ∀ {M}, IsMinor M G' → P M)
    (hP_addIso : ∀ {A v}, v ∉ A.verts → P A → P (A.addIsoVertex v))
    (hP_sp : ∀ {A B}, SPStep A B → P B → P A) :
    P (G.deleteEdge x y) := by
  cases hsp with
  | loopDel u hu =>
    by_cases heq : (x = u ∧ y = u)
    · rcases heq with ⟨rfl, rfl⟩
      exact hP_minor (.refl _)
    · have hu' : 0 < (G.deleteEdge x y).mult u u := by
        simp only [deleteEdge]
        have : ¬((u = x ∧ u = y) ∨ (u = y ∧ u = x)) := by
          intro hor; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact heq ⟨rfl, rfl⟩
        simp [this, hu]
      apply hP_sp (.loopDel (G.deleteEdge x y) u hu')
      rw [deleteEdge_comm]
      exact hP_minor (.single (.edgeDelete (G.deleteEdge u u) x y (by
        simp only [deleteEdge]
        simp [heq, hxy])))
  | parallelMerge u v hne huv =>
    by_cases heq : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · have hdeq : G.deleteEdge x y = G.deleteEdge u v := by
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact deleteEdge_symm G x y
      rw [hdeq]
      exact hP_minor (.refl _)
    · have huv' : 2 ≤ (G.deleteEdge x y).mult u v := by
        simp only [deleteEdge]
        have : ¬((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
          intro hor; apply heq
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        simp [this, huv]
      apply hP_sp (.parallelMerge (G.deleteEdge x y) u v hne huv')
      rw [deleteEdge_comm]
      exact hP_minor (.single (.edgeDelete (G.deleteEdge u v) x y (by
        simp only [deleteEdge]; simp [heq, hxy])))
  | leafDel v a hl =>
    by_cases heq : (x = v ∧ y = a) ∨ (x = a ∧ y = v)
    · have hdeq : G.deleteEdge x y = (G.applyLeafDel v a hl).addIsoVertex v := by
        have hvG : v ∈ G.verts := hl.1
        ext z
        · simp only [deleteEdge, addIsoVertex, applyLeafDel, deleteIsoVertex,
            mem_insertSorted, mem_eraseSorted]
          constructor
          · intro hz
            by_cases hzv : z = v
            · exact Or.inl hzv
            · exact Or.inr ⟨hz, hzv⟩
          · rintro (rfl | ⟨hz, _⟩)
            · exact hvG
            · exact hz
        · rename_i w
          simp only [deleteEdge, addIsoVertex, applyLeafDel, deleteIsoVertex]
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · have hiff : ((z = x ∧ w = y) ∨ (z = y ∧ w = x)) ↔ ((z = y ∧ w = x) ∨ (z = x ∧ w = y)) :=
              Or.comm
            simp [hiff]
      rw [hdeq]
      have hv_not : v ∉ (G.applyLeafDel v a hl).verts := by
        simp [applyLeafDel, deleteIsoVertex, mem_eraseSorted]
      exact hP_addIso hv_not (hP_minor (.refl _))
    · have hxv : x ≠ v := by
        rintro rfl
        have hya : y ≠ a := fun h => heq (Or.inl ⟨rfl, h⟩)
        have := hl.2.2.2 y hya; omega
      have hyv : y ≠ v := by
        rintro rfl
        have hxa : x ≠ a := fun h => heq (Or.inr ⟨h, rfl⟩)
        have := hl.2.2.2 x hxa; rw [G.symm] at hxy; omega
      have hl' : (G.deleteEdge x y).IsLeaf v a := by
        refine ⟨hl.1, hl.2.1, ?_, ?_⟩
        · simp only [deleteEdge]
          have : ¬((v = x ∧ a = y) ∨ (v = y ∧ a = x)) := by
            intro hor; rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          simp [this, hl.2.2.1]
        · intro z hza
          simp only [deleteEdge]
          have := hl.2.2.2 z hza; omega
      apply hP_sp (.leafDel (G.deleteEdge x y) v a hl')
      have heq2 : (G.deleteEdge x y).applyLeafDel v a hl' = (G.applyLeafDel v a hl).deleteEdge x y := by
        ext z
        · rfl
        · simp only [applyLeafDel, deleteIsoVertex, deleteEdge]; omega
      rw [heq2]
      exact hP_minor (.single (.edgeDelete (G.applyLeafDel v a hl) x y (by
        simp only [applyLeafDel, deleteIsoVertex, deleteEdge]
        have : ¬((x = v ∧ y = a) ∨ (x = a ∧ y = v)) := heq
        simp [this, hxy])))
  | series v a b hs =>
    have hva := hs.2.2.2.2.1
    have hvb := hs.2.2.2.2.2.1
    have hav_ne := hs.2.1
    have hbv_ne := hs.2.2.1
    have hab_ne := hs.2.2.2.1
    by_cases heqa : (x = v ∧ y = a) ∨ (x = a ∧ y = v)
    · have hl' : (G.deleteEdge x y).IsLeaf v b := by
        refine ⟨hs.1, hbv_ne, ?_, ?_⟩
        · simp only [deleteEdge]
          rcases heqa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hab_ne.symm, hbv_ne, hvb]
          · simp [hab_ne.symm, hbv_ne, hvb]
        · intro z hzb
          simp only [deleteEdge]
          by_cases hza : z = a
          · subst hza
            rcases heqa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hva]
          · have := hs.2.2.2.2.2.2 z hza hzb; omega
      apply hP_sp (.leafDel (G.deleteEdge x y) v b hl')
      have heq2 : (G.deleteEdge x y).applyLeafDel v b hl' = (G.applySeries v a b hs).deleteEdge a b := by
        ext z
        · rfl
        · rename_i w
          simp only [applyLeafDel, applySeries, addEdge, deleteIsoVertex, deleteEdge]
          rcases heqa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · have hiff : ((z = x ∧ w = y) ∨ (z = y ∧ w = x)) ↔ ((z = y ∧ w = x) ∨ (z = x ∧ w = y)) :=
              Or.comm
            simp only [hiff]; omega
      rw [heq2]
      exact hP_minor (.single (.edgeDelete (G.applySeries v a b hs) a b (by
        simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge]; simp)))
    · by_cases heqb : (x = v ∧ y = b) ∨ (x = b ∧ y = v)
      · have hl' : (G.deleteEdge x y).IsLeaf v a := by
          refine ⟨hs.1, hav_ne, ?_, ?_⟩
          · simp only [deleteEdge]
            rcases heqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [hab_ne, hav_ne, hva]
            · simp [hab_ne, hav_ne, hva]
          · intro z hza
            simp only [deleteEdge]
            by_cases hzb : z = b
            · subst hzb
              rcases heqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hvb]
            · have := hs.2.2.2.2.2.2 z hza hzb; omega
        apply hP_sp (.leafDel (G.deleteEdge x y) v a hl')
        have heq2 : (G.deleteEdge x y).applyLeafDel v a hl' = (G.applySeries v a b hs).deleteEdge a b := by
          ext z
          · rfl
          · rename_i w
            simp only [applyLeafDel, applySeries, addEdge, deleteIsoVertex, deleteEdge]
            rcases heqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · omega
            · have hiff : ((z = x ∧ w = y) ∨ (z = y ∧ w = x)) ↔ ((z = y ∧ w = x) ∨ (z = x ∧ w = y)) :=
                Or.comm
              simp only [hiff]; omega
        rw [heq2]
        exact hP_minor (.single (.edgeDelete (G.applySeries v a b hs) a b (by
          simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge]; simp)))
      · have hxv : x ≠ v := by
          rintro rfl
          have hya : y ≠ a := fun h => heqa (Or.inl ⟨rfl, h⟩)
          have hyb : y ≠ b := fun h => heqb (Or.inl ⟨rfl, h⟩)
          have := hs.2.2.2.2.2.2 y hya hyb; omega
        have hyv : y ≠ v := by
          rintro rfl
          have hxa : x ≠ a := fun h => heqa (Or.inr ⟨h, rfl⟩)
          have hxb : x ≠ b := fun h => heqb (Or.inr ⟨h, rfl⟩)
          have := hs.2.2.2.2.2.2 x hxa hxb; rw [G.symm] at hxy; omega
        have hs' : (G.deleteEdge x y).IsSeries v a b := by
          refine ⟨hs.1, hav_ne, hbv_ne, hab_ne, ?_, ?_, ?_⟩
          · simp only [deleteEdge]
            have : ¬((v = x ∧ a = y) ∨ (v = y ∧ a = x)) := by
              intro hor; rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
            simp [this, hva]
          · simp only [deleteEdge]
            have : ¬((v = x ∧ b = y) ∨ (v = y ∧ b = x)) := by
              intro hor; rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
            simp [this, hvb]
          · intro z hza hzb
            simp only [deleteEdge]
            have := hs.2.2.2.2.2.2 z hza hzb; omega
        apply hP_sp (.series (G.deleteEdge x y) v a b hs')
        have heq2 : (G.deleteEdge x y).applySeries v a b hs' = (G.applySeries v a b hs).deleteEdge x y := by
          ext z
          · rfl
          · rename_i w
            simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge]
            by_cases h1 : (z = x ∧ w = y) ∨ (z = y ∧ w = x)
            · have hGzw : 0 < G.mult z w := by
                rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hxy
                · rw [G.symm]; exact hxy
              have hzv : z ≠ v := by rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
              have hwv : w ≠ v := by rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
              simp only [h1, hzv, hwv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
              omega
            · simp only [h1, ↓reduceIte, Nat.sub_zero]
        rw [heq2]
        exact hP_minor (.single (.edgeDelete (G.applySeries v a b hs) x y (by
          simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge]
          simp only [hxv, hyv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
          omega)))

/-- Helper: `contractEdge G x y` commutes with `deleteIsoVertex G v` when `v ∉ {x, y}`. -/
private theorem contractEdge_deleteIso (G : Multigraph) (x y v : Nat)
    (hxy : x ≠ y) (hmult : 0 < G.mult x y) (hiso : ∀ z, G.mult v z = 0) :
    have hvx : v ≠ x := by rintro rfl; have := hiso y; omega
    have hvy : v ≠ y := by rintro rfl; have := hiso x; rw [G.symm] at hmult; omega
    (G.contractEdge x y hxy hmult).deleteIsoVertex v (fun z => by
      simp only [contractEdge]
      by_cases hzv : z = y
      · simp [hzv]
      · have := hiso z; have := hiso x; have := hiso y
        simp [hvy, hzv, hvx]; split <;> omega) =
    (G.deleteIsoVertex v hiso).contractEdge x y hxy hmult := by
  intro hvx hvy
  ext a
  · simp only [deleteIsoVertex, contractEdge, mem_eraseSorted]
    constructor
    · rintro ⟨⟨ha, hay⟩, hav⟩; exact ⟨⟨ha, hav⟩, hay⟩
    · rintro ⟨⟨ha, hav⟩, hay⟩; exact ⟨⟨ha, hay⟩, hav⟩
  · rfl

/-- Helper: `contractEdge G x y` vs `SPStep G G'` simulation. -/
private theorem sim_spStep_edgeContract {G G' : Multigraph} {x y : Nat}
    (hxy : x ≠ y) (hmult : 0 < G.mult x y) (hsp : SPStep G G')
    {P : Multigraph → Prop}
    (hP_minor : ∀ {M}, IsMinor M G' → P M)
    (hP_iso : ∀ {A B}, GraphIso.Iso A B → P A → P B)
    (hP_sp : ∀ {A B}, SPStep A B → P B → P A)
    (hser : ∀ v a b (hs : G.IsSeries v a b), G' = G.applySeries v a b hs →
      P (G.contractEdge x y hxy hmult)) :
    P (G.contractEdge x y hxy hmult) := by
  cases hsp with
  | loopDel u hu =>
    let u' := if u = y then x else u
    have hne : ¬((x = u ∧ y = u) ∨ (x = u ∧ y = u)) := by omega
    have hu' : 0 < (G.contractEdge x y hxy hmult).mult u' u' := by
      simp only [contractEdge, u']
      by_cases huy : u = y
      · subst huy; simp [hxy]; omega
      · by_cases hux : u = x
        · subst hux; simp [hxy]; omega
        · simp [huy, hux]; omega
    apply hP_sp (.loopDel (G.contractEdge x y hxy hmult) u' hu')
    rw [contractEdge_deleteEdge_of_ne G x y u u hxy hmult hu hne]
    exact hP_minor (.single (.edgeContract (G.deleteEdge u u) x y hxy _))
  | parallelMerge u v hne_uv huv =>
    by_cases heq : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · have hge2 : 2 ≤ G.mult x y := by
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · rw [G.symm]; exact huv
      have hloop : 0 < (G.contractEdge x y hxy hmult).mult x x := by
        simp only [contractEdge]; simp [hxy]; omega
      apply hP_sp (.loopDel (G.contractEdge x y hxy hmult) x hloop)
      have heq2 : (G.contractEdge x y hxy hmult).deleteEdge x x =
          (G.deleteEdge u v).contractEdge x y hxy (by
            simp only [deleteEdge]; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega) := by
        ext a
        · rfl
        · rename_i b
          simp only [deleteEdge, contractEdge]
          by_cases hay : a = y
          · subst hay; simp
          · by_cases hby : b = y
            · subst hby; simp
            · simp only [hay, hby, or_self, ↓reduceIte]
              by_cases hax : a = x <;> by_cases hbx : b = x
              · subst hax; subst hbx
                simp only [and_self, ↓reduceIte]
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hxy, hxy.symm] <;> omega
              · subst hax
                simp only [hbx, and_false, ↓reduceIte]
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hxy, hxy.symm, hbx, hby]
              · subst hbx
                simp only [hax, false_and, ↓reduceIte]
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hxy, hxy.symm, hax, hay]
              · simp only [hax, hbx, and_self, ↓reduceIte]
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hax, hbx, hay, hby]
      rw [heq2]
      exact hP_minor (.single (.edgeContract (G.deleteEdge u v) x y hxy _))
    · let u' := if u = y then x else u
      let v' := if v = y then x else v
      have hne' : u' ≠ v' := by
        dsimp only [u', v']
        by_cases huy : u = y <;> by_cases hvy : v = y <;> simp [huy, hvy]
        · omega
        · intro h; exact heq (Or.inr ⟨h, huy.symm⟩)
        · intro h; exact heq (Or.inl ⟨h.symm, hvy.symm⟩)
        · exact hne_uv
      have huv' : 2 ≤ (G.contractEdge x y hxy hmult).mult u' v' := by
        simp only [contractEdge, u', v']
        by_cases huy : u = y <;> by_cases hvy : v = y
        · omega
        · subst huy
          have hvx : v ≠ x := fun h => heq (Or.inr ⟨h.symm, rfl⟩)
          simp [hxy, hvy, hvx]; omega
        · subst hvy
          have hux : u ≠ x := fun h => heq (Or.inl ⟨h.symm, rfl⟩)
          simp [hxy, huy, hux]; omega
        · by_cases hux : u = x <;> by_cases hvx : v = x
          · omega
          · subst hux; simp [hxy, hvy, hvx]; omega
          · subst hvx; simp [hxy, huy, hux]; omega
          · simp [huy, hvy, hux, hvx]; omega
      apply hP_sp (.parallelMerge (G.contractEdge x y hxy hmult) u' v' hne' huv')
      rw [contractEdge_deleteEdge_of_ne G x y u v hxy hmult (by omega) heq]
      exact hP_minor (.single (.edgeContract (G.deleteEdge u v) x y hxy _))
  | leafDel v a hl =>
    have hva := hl.2.2.1
    have hav_ne := hl.2.1
    by_cases heq : (x = a ∧ y = v) ∨ (x = v ∧ y = a)
    · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : G.contractEdge x y hxy hmult = G.applyLeafDel y x hl := by
          have := spStep_isMinorStep (.leafDel G y x hl)
          -- Direct equality from `spStep_isMinorStep` proof
          ext p
          · rfl
          · rename_i q
            simp only [contractEdge, applyLeafDel, deleteIsoVertex, deleteEdge]
            by_cases hpy : p = y
            · subst hpy
              simp only [true_or, ↓reduceIte]
              by_cases hqx : q = x
              · subst hqx; simp [hva]
              · have := hl.2.2.2 q hqx; omega
            · by_cases hqy : q = y
              · subst hqy
                simp only [or_true, ↓reduceIte]
                by_cases hpx : p = x
                · subst hpx; rw [G.symm]; simp [hva]
                · have := hl.2.2.2 p hpx; rw [G.symm]; omega
              · simp only [hpy, hqy, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
                by_cases hpx : p = x
                · subst hpx
                  by_cases hqx : q = p
                  · subst hqx
                    have hyy : G.mult y y = 0 := hl.2.2.2 y hav_ne.symm
                    rw [G.symm q y]; simp [hva, hyy]
                  · have hyq : G.mult y q = 0 := hl.2.2.2 q hqx
                    simp [hqx, hyq]
                · by_cases hqx : q = x
                  · subst hqx
                    have hpy0 : G.mult p y = 0 := by rw [G.symm]; exact hl.2.2.2 p hpx
                    simp [hpx, hpy0]
                  · simp [hpx, hqx]
        rw [h1]
        exact hP_minor (.refl _)
      · apply hP_iso (iso_contractEdge_swap G x y hxy hmult).symm
        have hmult' : 0 < G.mult y x := by rw [G.symm]; exact hmult
        have h1 : G.contractEdge y x hxy.symm hmult' = G.applyLeafDel x y hl := by
          ext p
          · rfl
          · rename_i q
            simp only [contractEdge, applyLeafDel, deleteIsoVertex, deleteEdge]
            by_cases hpx : p = x
            · subst hpx
              simp only [true_or, ↓reduceIte]
              by_cases hqy : q = y
              · subst hqy; simp [hva]
              · have := hl.2.2.2 q hqy; omega
            · by_cases hqx : q = x
              · subst hqx
                simp only [or_true, ↓reduceIte]
                by_cases hpy : p = y
                · subst hpy; rw [G.symm]; simp [hva]
                · have := hl.2.2.2 p hpy; rw [G.symm]; omega
              · simp only [hpx, hqx, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
                by_cases hpy : p = y
                · subst hpy
                  by_cases hqy : q = p
                  · subst hqy
                    have hxx : G.mult x x = 0 := hl.2.2.2 x hav_ne.symm
                    rw [G.symm q x]; simp [hva, hxx]
                  · have hxq : G.mult x q = 0 := hl.2.2.2 q hqy
                    simp [hqy, hxq]
                · by_cases hqy : q = y
                  · subst hqy
                    have hpx0 : G.mult p x = 0 := by rw [G.symm]; exact hl.2.2.2 p hpy
                    simp [hpy, hpx0]
                  · simp [hpy, hqy]
        rw [h1]
        exact hP_minor (.refl _)
    · have hxv : x ≠ v := by
        rintro rfl
        have hya : y ≠ a := fun h => heq (Or.inr ⟨rfl, h⟩)
        have := hl.2.2.2 y hya; omega
      have hyv : y ≠ v := by
        rintro rfl
        have hxa : x ≠ a := fun h => heq (Or.inl ⟨h, rfl⟩)
        have := hl.2.2.2 x hxa; rw [G.symm] at hmult; omega
      let a' := if a = y then x else a
      have ha'v : a' ≠ v := by dsimp only [a']; split <;> omega
      have hl' : (G.contractEdge x y hxy hmult).IsLeaf v a' := by
        refine ⟨mem_eraseSorted.mpr ⟨hl.1, hyv.symm⟩, ha'v, ?_, ?_⟩
        · simp only [contractEdge, a']
          by_cases hay : a = y
          · subst hay
            have hvx0 : G.mult v x = 0 := hl.2.2.2 x (fun h => hxy h)
            simp [hyv.symm, hxy, hxv.symm, hvx0, hva]
          · by_cases hax : a = x
            · subst hax
              have hvy0 : G.mult v y = 0 := hl.2.2.2 y (fun h => hxy h.symm)
              simp [hyv.symm, hxy, hxv.symm, hvy0, hva]
            · simp [hyv.symm, hay, hxv.symm, hax, hva]
        · intro z hza'
          simp only [contractEdge]
          by_cases hzy : z = y
          · simp [hzy]
          · by_cases hzx : z = x
            · subst hzx
              have hay : a ≠ y := fun h => hza' (by simp [a', h])
              have hax : a ≠ z := fun h => hza' (by simp [a', h])
              have h1 : G.mult v z = 0 := hl.2.2.2 z hax.symm
              have h2 : G.mult v y = 0 := hl.2.2.2 y hay.symm
              simp [hyv.symm, hzy, hxv.symm, h1, h2]
            · have hza : z ≠ a := by
                intro h; subst h; apply hza'; simp [a', hzy]
              simp [hyv.symm, hzy, hxv.symm, hzx, hl.2.2.2 z hza]
      apply hP_sp (.leafDel (G.contractEdge x y hxy hmult) v a' hl')
      have hne_va : ¬((x = v ∧ y = a) ∨ (x = a ∧ y = v)) := by
        intro hor; apply heq
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      have heq2 : (G.contractEdge x y hxy hmult).applyLeafDel v a' hl' =
          (G.applyLeafDel v a hl).contractEdge x y hxy (by
            simp only [applyLeafDel, deleteIsoVertex, deleteEdge]
            simp [hxv, hyv, hmult]) := by
        unfold applyLeafDel
        have hdel := contractEdge_deleteEdge_of_ne G x y v a hxy hmult (by omega) hne_va
        have hv_if : (if v = y then x else v) = v := if_neg hyv.symm
        rw [hv_if] at hdel
        have hcomm := contractEdge_deleteIso (G.deleteEdge v a) x y v hxy
          (by simp only [deleteEdge]; simp [hne_va, hmult])
          (fun z => by
            simp only [deleteEdge]
            by_cases hza : z = a
            · subst hza; simp [hva]
            · have := hl.2.2.2 z hza; omega)
        calc ((G.contractEdge x y hxy hmult).deleteEdge v a').deleteIsoVertex v _
            = ((G.deleteEdge v a).contractEdge x y hxy _).deleteIsoVertex v _ := by
                ext p
                · simp only [deleteIsoVertex, mem_eraseSorted]; rw [hdel]
                · simp only [deleteIsoVertex]; rw [hdel]
          _ = ((G.deleteEdge v a).deleteIsoVertex v _).contractEdge x y hxy _ := hcomm
      rw [heq2]
      exact hP_minor (.single (.edgeContract (G.applyLeafDel v a hl) x y hxy _))
  | series v a b hs =>
    exact hser v a b hs rfl

private theorem contractEdge_applySeries_comm {G : Multigraph} {x y v a b : Nat}
    (hxy : x ≠ y) (hmult : 0 < G.mult x y) (hs : G.IsSeries v a b)
    (hxv : x ≠ v) (hyv : y ≠ v)
    (heqab : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)))
    (hs' : (G.contractEdge x y hxy hmult).IsSeries v (if a = y then x else a) (if b = y then x else b))
    (hG'_mult : 0 < (G.applySeries v a b hs).mult x y) :
    (G.contractEdge x y hxy hmult).applySeries v (if a = y then x else a) (if b = y then x else b) hs' =
      (G.applySeries v a b hs).contractEdge x y hxy hG'_mult := by
  let a' := if a = y then x else a
  let b' := if b = y then x else b
  ext p
  · simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge, contractEdge, mem_eraseSorted]
    constructor
    · rintro ⟨⟨hp, hpy⟩, hpv⟩; exact ⟨⟨hp, hpv⟩, hpy⟩
    · rintro ⟨⟨hp, hpv⟩, hpy⟩; exact ⟨⟨hp, hpy⟩, hpv⟩
  · rename_i q
    by_cases hpy : p = y
    · subst hpy
      have h1 : p ∉ ((G.contractEdge x p hxy hmult).applySeries v a' b' hs').verts := by
        simp [applySeries, addEdge, deleteIsoVertex, deleteEdge, contractEdge, mem_eraseSorted]
      have h2 : p ∉ ((G.applySeries v a b hs).contractEdge x p hxy hG'_mult).verts := by
        simp [contractEdge, mem_eraseSorted]
      rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
    · by_cases hqy : q = y
      · subst hqy
        have h1 : q ∉ ((G.contractEdge x q hxy hmult).applySeries v a' b' hs').verts := by
          simp [applySeries, addEdge, deleteIsoVertex, deleteEdge, contractEdge, mem_eraseSorted]
        have h2 : q ∉ ((G.applySeries v a b hs).contractEdge x q hxy hG'_mult).verts := by
          simp [contractEdge, mem_eraseSorted]
        rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
      · by_cases hpv : p = v
        · subst hpv
          have h1 : p ∉ ((G.contractEdge x y hxy hmult).applySeries p a' b' hs').verts := by
            simp [applySeries, addEdge, deleteIsoVertex, mem_eraseSorted]
          have h2 : p ∉ ((G.applySeries p a b hs).contractEdge x y hxy hG'_mult).verts := by
            simp [contractEdge, applySeries, addEdge, deleteIsoVertex, mem_eraseSorted]
          rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
        · by_cases hqv : q = v
          · subst hqv
            have h1 : q ∉ ((G.contractEdge x y hxy hmult).applySeries q a' b' hs').verts := by
              simp [applySeries, addEdge, deleteIsoVertex, mem_eraseSorted]
            have h2 : q ∉ ((G.applySeries q a b hs).contractEdge x y hxy hG'_mult).verts := by
              simp [contractEdge, applySeries, addEdge, deleteIsoVertex, mem_eraseSorted]
            rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
          · simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge, contractEdge]
            simp only [hpy, hqy, hpv, hqv, hxv, hyv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
            have hif_xy : (if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0) = 0 := if_neg heqab
            by_cases hpx : p = x <;> by_cases hqx : q = x
            · simp only [hpx, hqx, and_self, ↓reduceIte, hif_xy, Nat.add_zero]
              by_cases hay : a = y <;> by_cases hby : b = y <;>
                (simp only [hay, hby, ↓reduceIte]; repeat' split) <;>
                first | omega | (exfalso; simp_all)
            · simp only [hpx, hqx, and_false, ↓reduceIte]
              by_cases hay : a = y <;> by_cases hby : b = y <;>
                (simp only [hay, hby, ↓reduceIte]; repeat' split) <;>
                first | omega | (exfalso; simp_all)
            · simp only [hpx, hqx, false_and, ↓reduceIte]
              by_cases hay : a = y <;> by_cases hby : b = y <;>
                (simp only [hay, hby, ↓reduceIte]; repeat' split) <;>
                first | omega | (exfalso; simp_all)
            · simp only [hpx, hqx, and_self, ↓reduceIte]
              by_cases hay : a = y <;> by_cases hby : b = y <;>
                (simp only [hay, hby, ↓reduceIte]; repeat' split) <;>
                first | omega | (exfalso; simp_all)

private theorem sim_series_edgeContract_aux {G : Multigraph} {x y v a b : Nat}
    (hxy : x ≠ y) (hmult : 0 < G.mult x y) (hs : G.IsSeries v a b)
    {P : Multigraph → Prop}
    (hP_minor : ∀ {M}, IsMinor M (G.applySeries v a b hs) → P M)
    (hP_iso : ∀ {A B}, GraphIso.Iso A B → P A → P B)
    (hP_sp : ∀ {A B}, SPStep A B → P B → P A) :
    P (G.contractEdge x y hxy hmult) := by
    have hva := hs.2.2.2.2.1
    have hvb := hs.2.2.2.2.2.1
    have hav_ne := hs.2.1
    have hbv_ne := hs.2.2.1
    have hab_ne := hs.2.2.2.1
    by_cases heqa : (x = a ∧ y = v) ∨ (x = v ∧ y = a)
    · rcases heqa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : G.contractEdge x y hxy hmult = G.applySeries y x b hs := by
          have := spStep_isMinorStep (.series G y x b hs)
          -- Direct ext proof (same as `spStep_isMinorStep`)
          ext p
          · rfl
          · rename_i q
            simp only [contractEdge, applySeries, addEdge, deleteIsoVertex, deleteEdge]
            by_cases hpy : p = y
            · subst hpy; simp only [true_or, ↓reduceIte]
              by_cases hqx : q = x
              · subst hqx; simp [hab_ne, hva, hav_ne.symm, hbv_ne.symm]
              · by_cases hqb : q = b
                · subst hqb; simp [hab_ne.symm, hvb, hav_ne.symm, hbv_ne.symm]
                · have := hs.2.2.2.2.2.2 q hqx hqb
                  have h1 : ¬((p = x ∧ q = b) ∨ (p = b ∧ q = x)) := by omega
                  simp [h1]; omega
            · by_cases hqy : q = y
              · subst hqy; simp only [or_true, ↓reduceIte]
                by_cases hpx : p = x
                · subst hpx; rw [G.symm]; simp [hab_ne, hva, hav_ne, hbv_ne.symm]
                · by_cases hpb : p = b
                  · subst hpb; rw [G.symm]; simp [hab_ne.symm, hvb, hav_ne.symm, hbv_ne]
                  · have := hs.2.2.2.2.2.2 p hpx hpb; rw [G.symm]
                    have h1 : ¬((p = x ∧ q = b) ∨ (p = b ∧ q = x)) := by omega
                    simp [h1]; omega
              · simp only [hpy, hqy, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
                by_cases hpx : p = x
                · subst hpx
                  by_cases hqx : q = p
                  · subst hqx
                    have hyy : G.mult y y = 0 := hs.2.2.2.2.2.2 y hav_ne.symm hbv_ne.symm
                    rw [G.symm q y]; simp [hab_ne, hva, hyy]
                  · by_cases hqb : q = b
                    · subst hqb; simp [hqx, hvb]
                    · have hyq : G.mult y q = 0 := hs.2.2.2.2.2.2 q hqx hqb
                      simp [hqx, hqb, hyq]
                · by_cases hqx : q = x
                  · subst hqx
                    by_cases hpb : p = b
                    · subst hpb; rw [G.symm p y]; simp [hpx, hvb]
                    · have hpy0 : G.mult p y = 0 := by rw [G.symm]; exact hs.2.2.2.2.2.2 p hpx hpb
                      simp [hpx, hpb, hpy0]
                  · simp [hpx, hqx]
        rw [h1]
        exact hP_minor (.refl _)
      · apply hP_iso (iso_contractEdge_swap G x y hxy hmult).symm
        have hmult' : 0 < G.mult y x := by rw [G.symm]; exact hmult
        have h1 : G.contractEdge y x hxy.symm hmult' = G.applySeries x y b hs := by
          ext p
          · rfl
          · rename_i q
            simp only [contractEdge, applySeries, addEdge, deleteIsoVertex, deleteEdge]
            by_cases hpx : p = x
            · subst hpx; simp only [true_or, ↓reduceIte]
              by_cases hqy : q = y
              · subst hqy; simp [hab_ne, hva, hav_ne.symm, hbv_ne.symm]
              · by_cases hqb : q = b
                · subst hqb; simp [hab_ne.symm, hvb, hav_ne.symm, hbv_ne.symm]
                · have := hs.2.2.2.2.2.2 q hqy hqb
                  have h1 : ¬((p = y ∧ q = b) ∨ (p = b ∧ q = y)) := by omega
                  simp [h1]; omega
            · by_cases hqx : q = x
              · subst hqx; simp only [or_true, ↓reduceIte]
                by_cases hpy : p = y
                · subst hpy; rw [G.symm]; simp [hab_ne, hva, hav_ne, hbv_ne.symm]
                · by_cases hpb : p = b
                  · subst hpb; rw [G.symm]; simp [hab_ne.symm, hvb, hav_ne.symm, hbv_ne]
                  · have := hs.2.2.2.2.2.2 p hpy hpb; rw [G.symm]
                    have h1 : ¬((p = y ∧ q = b) ∨ (p = b ∧ q = y)) := by omega
                    simp [h1]; omega
              · simp only [hpx, hqx, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
                by_cases hpy : p = y
                · subst hpy
                  by_cases hqy : q = p
                  · subst hqy
                    have hxx : G.mult x x = 0 := hs.2.2.2.2.2.2 x hav_ne.symm hbv_ne.symm
                    rw [G.symm q x]; simp [hab_ne, hva, hxx]
                  · by_cases hqb : q = b
                    · subst hqb; simp [hqy, hvb]
                    · have hxq : G.mult x q = 0 := hs.2.2.2.2.2.2 q hqy hqb
                      simp [hqy, hqb, hxq]
                · by_cases hqy : q = y
                  · subst hqy
                    by_cases hpb : p = b
                    · subst hpb; rw [G.symm p x]; simp [hpy, hvb]
                    · have hpx0 : G.mult p x = 0 := by rw [G.symm]; exact hs.2.2.2.2.2.2 p hpy hpb
                      simp [hpy, hpb, hpx0]
                  · simp [hpy, hqy]
        rw [h1]
        exact hP_minor (.refl _)
    · by_cases heqb : (x = b ∧ y = v) ∨ (x = v ∧ y = b)
      · have hs_sym : G.IsSeries v b a :=
          ⟨hs.1, hbv_ne, hav_ne, hab_ne.symm, hvb, hva, fun z hzb hza => hs.2.2.2.2.2.2 z hza hzb⟩
        have hser_eq : G.applySeries v a b hs = G.applySeries v b a hs_sym := by
          ext p
          · rfl
          · rename_i q
            simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge]
            have hiff : ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) ↔ ((p = b ∧ q = a) ∨ (p = a ∧ q = b)) :=
              Or.comm
            simp only [hiff]; omega
        rw [hser_eq] at hP_minor
        rcases heqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 : G.contractEdge x y hxy hmult = G.applySeries y x a hs_sym := by
            ext p
            · rfl
            · rename_i q
              simp only [contractEdge, applySeries, addEdge, deleteIsoVertex, deleteEdge]
              by_cases hpy : p = y
              · subst hpy; simp only [true_or, ↓reduceIte]
                by_cases hqx : q = x
                · subst hqx; simp [hab_ne.symm, hvb, hbv_ne.symm, hav_ne.symm]
                · by_cases hqa : q = a
                  · subst hqa; simp [hab_ne, hva, hbv_ne.symm, hav_ne.symm]
                  · have := hs.2.2.2.2.2.2 q hqa hqx
                    have h1 : ¬((p = x ∧ q = a) ∨ (p = a ∧ q = x)) := by omega
                    simp [h1]; omega
              · by_cases hqy : q = y
                · subst hqy; simp only [or_true, ↓reduceIte]
                  by_cases hpx : p = x
                  · subst hpx; rw [G.symm]; simp [hab_ne.symm, hvb, hbv_ne, hav_ne.symm]
                  · by_cases hpa : p = a
                    · subst hpa; rw [G.symm]; simp [hab_ne, hva, hbv_ne.symm, hav_ne]
                    · have := hs.2.2.2.2.2.2 p hpa hpx; rw [G.symm]
                      have h1 : ¬((p = x ∧ q = a) ∨ (p = a ∧ q = x)) := by omega
                      simp [h1]; omega
                · simp only [hpy, hqy, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
                  by_cases hpx : p = x
                  · subst hpx
                    by_cases hqx : q = p
                    · subst hqx
                      have hyy : G.mult y y = 0 := hs.2.2.2.2.2.2 y hav_ne.symm hbv_ne.symm
                      rw [G.symm q y]; simp [hab_ne.symm, hvb, hyy]
                    · by_cases hqa : q = a
                      · subst hqa; simp [hqx, hva]
                      · have hyq : G.mult y q = 0 := hs.2.2.2.2.2.2 q hqa hqx
                        simp [hqx, hqa, hyq]
                  · by_cases hqx : q = x
                    · subst hqx
                      by_cases hpa : p = a
                      · subst hpa; rw [G.symm p y]; simp [hpx, hva]
                      · have hpy0 : G.mult p y = 0 := by rw [G.symm]; exact hs.2.2.2.2.2.2 p hpa hpx
                        simp [hpx, hpa, hpy0]
                    · simp [hpx, hqx]
          rw [h1]
          exact hP_minor (.refl _)
        · apply hP_iso (iso_contractEdge_swap G x y hxy hmult).symm
          have hmult' : 0 < G.mult y x := by rw [G.symm]; exact hmult
          have h1 : G.contractEdge y x hxy.symm hmult' = G.applySeries x y a hs_sym := by
            ext p
            · rfl
            · rename_i q
              simp only [contractEdge, applySeries, addEdge, deleteIsoVertex, deleteEdge]
              by_cases hpx : p = x
              · subst hpx; simp only [true_or, ↓reduceIte]
                by_cases hqy : q = y
                · subst hqy; simp [hab_ne.symm, hvb, hbv_ne.symm, hav_ne.symm]
                · by_cases hqa : q = a
                  · subst hqa; simp [hab_ne, hva, hbv_ne.symm, hav_ne.symm]
                  · have := hs.2.2.2.2.2.2 q hqa hqy
                    have h1 : ¬((p = y ∧ q = a) ∨ (p = a ∧ q = y)) := by omega
                    simp [h1]; omega
              · by_cases hqx : q = x
                · subst hqx; simp only [or_true, ↓reduceIte]
                  by_cases hpy : p = y
                  · subst hpy; rw [G.symm]; simp [hab_ne.symm, hvb, hbv_ne, hav_ne.symm]
                  · by_cases hpa : p = a
                    · subst hpa; rw [G.symm]; simp [hab_ne, hva, hbv_ne.symm, hav_ne]
                    · have := hs.2.2.2.2.2.2 p hpa hpy; rw [G.symm]
                      have h1 : ¬((p = y ∧ q = a) ∨ (p = a ∧ q = y)) := by omega
                      simp [h1]; omega
                · simp only [hpx, hqx, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
                  by_cases hpy : p = y
                  · subst hpy
                    by_cases hqy : q = p
                    · subst hqy
                      have hxx : G.mult x x = 0 := hs.2.2.2.2.2.2 x hav_ne.symm hbv_ne.symm
                      rw [G.symm q x]; simp [hab_ne.symm, hvb, hxx]
                    · by_cases hqa : q = a
                      · subst hqa; simp [hqy, hva]
                      · have hxq : G.mult x q = 0 := hs.2.2.2.2.2.2 q hqa hqy
                        simp [hqy, hqa, hxq]
                  · by_cases hqy : q = y
                    · subst hqy
                      by_cases hpa : p = a
                      · subst hpa; rw [G.symm p x]; simp [hpy, hva]
                      · have hpx0 : G.mult p x = 0 := by rw [G.symm]; exact hs.2.2.2.2.2.2 p hpa hpy
                        simp [hpy, hpa, hpx0]
                    · simp [hpy, hqy]
          rw [h1]
          exact hP_minor (.refl _)
      · have hxv : x ≠ v := by
          rintro rfl
          have hya : y ≠ a := fun h => heqa (Or.inr ⟨rfl, h⟩)
          have hyb : y ≠ b := fun h => heqb (Or.inr ⟨rfl, h⟩)
          have := hs.2.2.2.2.2.2 y hya hyb; omega
        have hyv : y ≠ v := by
          rintro rfl
          have hxa : x ≠ a := fun h => heqa (Or.inl ⟨h, rfl⟩)
          have hxb : x ≠ b := fun h => heqb (Or.inl ⟨h, rfl⟩)
          have := hs.2.2.2.2.2.2 x hxa hxb; rw [G.symm] at hmult; omega
        by_cases heqab : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        · -- `a` and `b` merged into `x`: `v` has double edge to `x`!
          have hge2 : 2 ≤ (G.contractEdge x y hxy hmult).mult v x := by
            simp only [contractEdge]
            rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hyv.symm, hxy, hxv.symm, hva, hvb]
          apply hP_sp (.parallelMerge (G.contractEdge x y hxy hmult) v x hxv.symm hge2)
          have hl' : ((G.contractEdge x y hxy hmult).deleteEdge v x).IsLeaf v x := by
            refine ⟨mem_eraseSorted.mpr ⟨hs.1, hyv.symm⟩, hxv, ?_, ?_⟩
            · simp only [deleteEdge, contractEdge]
              rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hyv.symm, hxy, hxv.symm, hva, hvb]
            · intro z hzx
              simp only [deleteEdge, contractEdge]
              by_cases hzy : z = y
              · simp [hzy]
              · rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have hzv : G.mult v z = 0 := hs.2.2.2.2.2.2 z hzx hzy
                  simp [hyv.symm, hzy, hxv.symm, hzx, hzv]
                · have hzv : G.mult v z = 0 := hs.2.2.2.2.2.2 z hzy hzx
                  simp [hyv.symm, hzy, hxv.symm, hzx, hzv]
          apply hP_sp (.leafDel _ v x hl')
          have hG'_mult : 0 < (G.applySeries v a b hs).mult x y := by
            simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge]
            rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hxv, hyv]
          have hloop_pos : 0 < ((G.applySeries v a b hs).contractEdge x y hxy hG'_mult).mult x x := by
            simp only [contractEdge, applySeries, addEdge, deleteIsoVertex, deleteEdge]
            rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hxy, hxv, hyv] <;> omega
          have heq2 : ((G.contractEdge x y hxy hmult).deleteEdge v x).applyLeafDel v x hl' =
              ((G.applySeries v a b hs).contractEdge x y hxy hG'_mult).deleteEdge x x := by
            ext p
            · simp only [applyLeafDel, deleteIsoVertex, deleteEdge, contractEdge, applySeries,
                addEdge, mem_eraseSorted]
              constructor
              · rintro ⟨⟨hp, hpy⟩, hpv⟩; exact ⟨⟨hp, hpv⟩, hpy⟩
              · rintro ⟨⟨hp, hpv⟩, hpy⟩; exact ⟨⟨hp, hpy⟩, hpv⟩
            · rename_i q
              simp only [applyLeafDel, deleteIsoVertex, deleteEdge, contractEdge, applySeries,
                addEdge]
              by_cases hpv : p = v
              · subst hpv
                by_cases hqx : q = x
                · subst hqx
                  rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hyv.symm, hxy, hxv.symm, hva, hvb]
                · by_cases hqy : q = y
                  · subst hqy; simp
                  · rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · have := hs.2.2.2.2.2.2 q hqx hqy; simp [hyv.symm, hqy, hxv.symm, hqx, this]
                    · have := hs.2.2.2.2.2.2 q hqy hqx; simp [hyv.symm, hqy, hxv.symm, hqx, this]
              · by_cases hqv : q = v
                · subst hqv
                  by_cases hpx : p = x
                  · subst hpx
                    rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · rw [G.symm p q, G.symm y q]; simp [hyv.symm, hxy, hxy.symm, hxv.symm, hva, hvb]
                    · rw [G.symm p q, G.symm y q]; simp [hyv.symm, hxy, hxy.symm, hxv.symm, hva, hvb]
                  · by_cases hpy : p = y
                    · subst hpy; simp
                    · rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · have := hs.2.2.2.2.2.2 p hpx hpy; rw [G.symm] at this; simp [hyv.symm, hpy, hxv.symm, hpx, this]
                      · have := hs.2.2.2.2.2.2 p hpy hpx; rw [G.symm] at this; simp [hyv.symm, hpy, hxv.symm, hpx, this]
                · by_cases hpy : p = y
                  · subst hpy; simp [hxy.symm, hpv]
                  · by_cases hqy : q = y
                    · subst hqy; simp [hxy.symm, hqv]
                    · simp only [hpv, hqv, hpy, hqy, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
                      by_cases hpx : p = x <;> by_cases hqx : q = x
                      · subst hpx; subst hqx
                        rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                          simp [hxv, hyv, hxy, hxy.symm] <;> omega
                      · subst hpx
                        rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                          simp [hxv, hyv, hxy, hxy.symm, hqx, hqy]
                      · subst hqx
                        rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                          simp [hxv, hyv, hxy, hxy.symm, hpx, hpy]
                      · rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                          simp [hpx, hqx, hpy, hqy]
          rw [heq2]
          exact hP_minor (.step (.edgeDelete _ x x hloop_pos) (.single (.edgeContract _ x y hxy hG'_mult)))
        · -- `v` still has degree 2 with distinct neighbors `a', b'`!
          let a' := if a = y then x else a
          let b' := if b = y then x else b
          have ha'v : a' ≠ v := by dsimp only [a']; split <;> omega
          have hb'v : b' ≠ v := by dsimp only [b']; split <;> omega
          have ha'b' : a' ≠ b' := by
            dsimp only [a', b']
            by_cases hay : a = y <;> by_cases hby : b = y <;> simp [hay, hby]
            · omega
            · intro h; exact heqab (Or.inr ⟨h, hay.symm⟩)
            · intro h; exact heqab (Or.inl ⟨h.symm, hby.symm⟩)
            · exact hab_ne
          have hs' : (G.contractEdge x y hxy hmult).IsSeries v a' b' := by
            refine ⟨mem_eraseSorted.mpr ⟨hs.1, hyv.symm⟩, ha'v, hb'v, ha'b', ?_, ?_, ?_⟩
            · simp only [contractEdge, a']
              by_cases hay : a = y
              · subst hay
                have hbx : b ≠ x := fun h => heqab (Or.inr ⟨h.symm, rfl⟩)
                have hvx0 : G.mult v x = 0 := hs.2.2.2.2.2.2 x hxy hbx.symm
                simp [hyv.symm, hxy, hxv.symm, hvx0, hva]
              · by_cases hax : a = x
                · subst hax
                  have hby : b ≠ y := fun h => heqab (Or.inl ⟨rfl, h.symm⟩)
                  have hvy0 : G.mult v y = 0 := hs.2.2.2.2.2.2 y hxy.symm hby.symm
                  simp [hyv.symm, hxy, hxv.symm, hvy0, hva]
                · simp [hyv.symm, hay, hxv.symm, hax, hva]
            · simp only [contractEdge, b']
              by_cases hby : b = y
              · subst hby
                have hax : a ≠ x := fun h => heqab (Or.inl ⟨h.symm, rfl⟩)
                have hvx0 : G.mult v x = 0 := hs.2.2.2.2.2.2 x hax.symm hxy
                simp [hyv.symm, hxy, hxv.symm, hvx0, hvb]
              · by_cases hbx : b = x
                · subst hbx
                  have hay : a ≠ y := fun h => heqab (Or.inr ⟨rfl, h.symm⟩)
                  have hvy0 : G.mult v y = 0 := hs.2.2.2.2.2.2 y hay.symm hxy.symm
                  simp [hyv.symm, hxy, hxv.symm, hvy0, hvb]
                · simp [hyv.symm, hby, hxv.symm, hbx, hvb]
            · intro z hza' hzb'
              simp only [contractEdge]
              by_cases hzy : z = y
              · simp [hzy]
              · by_cases hzx : z = x
                · subst hzx
                  have hay : a ≠ y := fun h => hza' (by simp [a', h])
                  have hby : b ≠ y := fun h => hzb' (by simp [b', h])
                  have hax : a ≠ z := fun h => hza' (by simp [a', h])
                  have hbx : b ≠ z := fun h => hzb' (by simp [b', h])
                  have h1 : G.mult v z = 0 := hs.2.2.2.2.2.2 z hax.symm hbx.symm
                  have h2 : G.mult v y = 0 := hs.2.2.2.2.2.2 y hay.symm hby.symm
                  simp [hyv.symm, hzy, hxv.symm, h1, h2]
                · have hza : z ≠ a := by intro h; subst h; apply hza'; simp [a', hzy]
                  have hzb : z ≠ b := by intro h; subst h; apply hzb'; simp [b', hzy]
                  simp [hyv.symm, hzy, hxv.symm, hzx, hs.2.2.2.2.2.2 z hza hzb]
          apply hP_sp (.series (G.contractEdge x y hxy hmult) v a' b' hs')
          have hne_va : ¬((x = v ∧ y = a) ∨ (x = a ∧ y = v)) := by
            intro hor; apply heqa; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
          have hne_vb : ¬((x = v ∧ y = b) ∨ (x = b ∧ y = v)) := by
            intro hor; apply heqb; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
          have hG'_mult : 0 < (G.applySeries v a b hs).mult x y := by
            simp only [applySeries, addEdge, deleteIsoVertex, deleteEdge]
            simp only [hxv, hyv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
            omega
          rw [contractEdge_applySeries_comm hxy hmult hs hxv hyv heqab hs' hG'_mult]
          exact hP_minor (.single (.edgeContract (G.applySeries v a b hs) x y hxy hG'_mult))

/-- Unified single-step simulation for `SPStep` against any `IsMinorStep`. -/
private theorem sim_spStep {H G G' : Multigraph} (hmin : IsMinorStep H G) (hsp : SPStep G G')
    {P : Multigraph → Prop}
    (hP_minor : ∀ {M}, IsMinor M G' → P M)
    (hP_iso : ∀ {A B}, GraphIso.Iso A B → P A → P B)
    (hP_addIso : ∀ {A v}, v ∉ A.verts → P A → P (A.addIsoVertex v))
    (hP_sp : ∀ {A B}, SPStep A B → P B → P A) :
    P H := by
  cases hmin with
  | isoVertexDelete _ w hwin hiso =>
    cases hsp with
    | loopDel u hu =>
      apply hP_sp (.loopDel (G.deleteIsoVertex w hiso) u hu)
      rw [deleteIso_deleteEdge]
      exact hP_minor (.single (.isoVertexDelete (G.deleteEdge u u) w hwin _))
    | parallelMerge u v hne huv =>
      apply hP_sp (.parallelMerge (G.deleteIsoVertex w hiso) u v hne huv)
      rw [deleteIso_deleteEdge]
      exact hP_minor (.single (.isoVertexDelete (G.deleteEdge u v) w hwin _))
    | leafDel v a hl =>
      have hwv : w ≠ v := by rintro rfl; have := hiso a; have := hl.2.2.1; omega
      rcases deleteIso_leafDel G w v a hiso hl hwv with ⟨hl', heq⟩
      apply hP_sp (.leafDel _ v a hl')
      rw [heq]
      exact hP_minor (.single (.isoVertexDelete _ w (mem_eraseSorted.mpr ⟨hwin, hwv⟩) _))
    | series v a b hs =>
      have hwv : w ≠ v := by rintro rfl; have := hiso a; have := hs.2.2.2.2.1; omega
      rcases deleteIso_series G w v a b hiso hs with ⟨hs', heq⟩
      apply hP_sp (.series _ v a b hs')
      rw [heq]
      exact hP_minor (.single (.isoVertexDelete _ w (mem_eraseSorted.mpr ⟨hwin, hwv⟩) _))
  | edgeDelete _ x y hxy =>
    exact sim_spStep_edgeDelete hxy hsp hP_minor hP_addIso hP_sp
  | edgeContract _ x y hxy hmult =>
    exact sim_spStep_edgeContract hxy hmult hsp hP_minor hP_iso hP_sp
      (fun v a b hs heq => sim_series_edgeContract_aux hxy hmult hs
        (fun hm => hP_minor (heq ▸ hm)) hP_iso hP_sp)

/-! ### Y-Δ and Δ-Y Single-Step Simulation Lemmas -/

private theorem isWye_rot {G : Multigraph} {v a b c : Nat} (hw : G.IsWye v a b c) :
    G.IsWye v b c a :=
  ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1,
    fun z hzb hzc hza => hw.2.2.2.2.2.2.2.2.2.2 z hza hzb hzc⟩

private theorem applyYDelta_rot (G : Multigraph) (v a b c : Nat) (hw : G.IsWye v a b c) :
    G.applyYDelta v a b c hw = G.applyYDelta v b c a (isWye_rot hw) := by
  ext p
  · rfl
  · simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]; omega

private theorem isTriangle_rot {G : Multigraph} {a b c : Nat} (ht : G.IsTriangle a b c) :
    G.IsTriangle b c a :=
  ⟨ht.2.1, ht.2.2.1, ht.1, ht.2.2.2.2.1, ht.2.2.2.2.2, ht.2.2.2.1⟩

private theorem applyDeltaY_rot (G : Multigraph) (a b c w : Nat) (ht : G.IsTriangle a b c) :
    G.applyDeltaY a b c w ht = G.applyDeltaY b c a w (isTriangle_rot ht) := by
  ext p
  · rfl
  · simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge]; omega

/-- Helper: `deleteEdge G v a` against `applyYDelta G v a b c`. -/
private theorem sim_yDelta_edgeDelete_va {G : Multigraph} {v a b c : Nat}
    (hw : G.IsWye v a b c)
    {P Q : Multigraph → Prop}
    (hQ_to_P : ∀ {A}, Q A → P A)
    (hQ_minor : ∀ {M}, IsMinor M (G.applyYDelta v a b c hw) → Q M)
    (hP_sp : ∀ {A B}, SPStep A B → P B → P A) :
    P (G.deleteEdge v a) := by
  have hav := hw.2.1; have hbv := hw.2.2.1; have hcv := hw.2.2.2.1
  have hab := hw.2.2.2.2.1; have hbc := hw.2.2.2.2.2.1; have hca := hw.2.2.2.2.2.2.1
  have hva := hw.2.2.2.2.2.2.2.1; have hvb := hw.2.2.2.2.2.2.2.2.1; have hvc := hw.2.2.2.2.2.2.2.2.2.1
  have hs' : (G.deleteEdge v a).IsSeries v b c := by
    refine ⟨hw.1, hbv, hcv, hbc, ?_, ?_, ?_⟩
    · simp only [deleteEdge]; simp [hab.symm, hbv, hvb]
    · simp only [deleteEdge]; simp [hca, hcv, hvc]
    · intro z hzb hzc
      simp only [deleteEdge]
      by_cases hza : z = a
      · subst hza; simp [hva]
      · have := hw.2.2.2.2.2.2.2.2.2.2 z hza hzb hzc; omega
  apply hP_sp (.series (G.deleteEdge v a) v b c hs')
  have heq : (G.deleteEdge v a).applySeries v b c hs' =
      ((G.applyYDelta v a b c hw).deleteEdge a b).deleteEdge c a := by
    ext p
    · rfl
    · simp only [applySeries, applyYDelta, addEdge, deleteIsoVertex, deleteEdge]; omega
  rw [heq]
  have h1 : 0 < (G.applyYDelta v a b c hw).mult a b := by
    simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]; simp; omega
  have h2 : 0 < ((G.applyYDelta v a b c hw).deleteEdge a b).mult c a := by
    simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]
    simp [hab, hca, hca.symm, hbc.symm]
  exact hQ_to_P (hQ_minor (.step (.edgeDelete _ c a h2) (.single (.edgeDelete _ a b h1))))

/-- Helper: `deleteEdge G x y` vs `YDeltaStep G G'` simulation. -/
private theorem sim_yDelta_edgeDelete {G : Multigraph} {x y v a b c : Nat}
    (hxy : 0 < G.mult x y) (hw : G.IsWye v a b c)
    {P Q : Multigraph → Prop}
    (hQ_to_P : ∀ {A}, Q A → P A)
    (hQ_minor : ∀ {M}, IsMinor M (G.applyYDelta v a b c hw) → Q M)
    (hP_sp : ∀ {A B}, SPStep A B → P B → P A)
    (hP_yd : ∀ {A B}, YDeltaStep A B → Q B → P A) :
    P (G.deleteEdge x y) := by
  by_cases heqa : (x = v ∧ y = a) ∨ (x = a ∧ y = v)
  · have hdeq : G.deleteEdge x y = G.deleteEdge v a := by
      rcases heqa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact deleteEdge_symm G x y
    rw [hdeq]; exact sim_yDelta_edgeDelete_va hw hQ_to_P hQ_minor hP_sp
  · by_cases heqb : (x = v ∧ y = b) ∨ (x = b ∧ y = v)
    · have hdeq : G.deleteEdge x y = G.deleteEdge v b := by
        rcases heqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact deleteEdge_symm G x y
      rw [hdeq]
      rw [applyYDelta_rot G v a b c hw] at hQ_minor
      exact sim_yDelta_edgeDelete_va (isWye_rot hw) hQ_to_P hQ_minor hP_sp
    · by_cases heqc : (x = v ∧ y = c) ∨ (x = c ∧ y = v)
      · have hdeq : G.deleteEdge x y = G.deleteEdge v c := by
          rcases heqc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact deleteEdge_symm G x y
        rw [hdeq]
        rw [applyYDelta_rot G v a b c hw, applyYDelta_rot G v b c a (isWye_rot hw)] at hQ_minor
        exact sim_yDelta_edgeDelete_va (isWye_rot (isWye_rot hw)) hQ_to_P hQ_minor hP_sp
      · have hxv : x ≠ v := by
          rintro rfl
          have hya : y ≠ a := fun h => heqa (Or.inl ⟨rfl, h⟩)
          have hyb : y ≠ b := fun h => heqb (Or.inl ⟨rfl, h⟩)
          have hyc : y ≠ c := fun h => heqc (Or.inl ⟨rfl, h⟩)
          have := hw.2.2.2.2.2.2.2.2.2.2 y hya hyb hyc; omega
        have hyv : y ≠ v := by
          rintro rfl
          have hxa : x ≠ a := fun h => heqa (Or.inr ⟨h, rfl⟩)
          have hxb : x ≠ b := fun h => heqb (Or.inr ⟨h, rfl⟩)
          have hxc : x ≠ c := fun h => heqc (Or.inr ⟨h, rfl⟩)
          have := hw.2.2.2.2.2.2.2.2.2.2 x hxa hxb hxc; rw [G.symm] at hxy; omega
        have hw' : (G.deleteEdge x y).IsWye v a b c := by
          refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1,
            ?_, ?_, ?_, ?_⟩
          · simp only [deleteEdge]; simp [hxv.symm, hyv.symm, hw.2.2.2.2.2.2.2.1]
          · simp only [deleteEdge]; simp [hxv.symm, hyv.symm, hw.2.2.2.2.2.2.2.2.1]
          · simp only [deleteEdge]; simp [hxv.symm, hyv.symm, hw.2.2.2.2.2.2.2.2.2.1]
          · intro z hza hzb hzc
            simp only [deleteEdge]; have := hw.2.2.2.2.2.2.2.2.2.2 z hza hzb hzc; omega
        apply hP_yd (.yDelta (G.deleteEdge x y) v a b c hw')
        have heq : (G.deleteEdge x y).applyYDelta v a b c hw' = (G.applyYDelta v a b c hw).deleteEdge x y := by
          ext p
          · rfl
          · rename_i q
            simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]
            by_cases h1 : (p = x ∧ q = y) ∨ (p = y ∧ q = x)
            · have hGpq : 0 < G.mult p q := by
                rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; rw [G.symm]; exact hxy
              have hpv : p ≠ v := by rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
              have hqv : q ≠ v := by rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
              simp only [h1, hpv, hqv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
              omega
            · simp only [h1, ↓reduceIte, Nat.sub_zero]
        rw [heq]
        exact hQ_minor (.single (.edgeDelete (G.applyYDelta v a b c hw) x y (by
          simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]
          simp only [hxv, hyv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
          omega)))

/-- Helper: `contractEdge G a v` against `applyYDelta G v a b c`. -/
private theorem sim_yDelta_edgeContract_av {G : Multigraph} {v a b c : Nat}
    (hw : G.IsWye v a b c) (hav_mult : 0 < G.mult a v)
    {P Q : Multigraph → Prop}
    (hQ_to_P : ∀ {A}, Q A → P A)
    (hQ_minor : ∀ {M}, IsMinor M (G.applyYDelta v a b c hw) → Q M) :
    P (G.contractEdge a v hw.2.1 hav_mult) := by
  have hav := hw.2.1; have hbv := hw.2.2.1; have hcv := hw.2.2.2.1
  have hab := hw.2.2.2.2.1; have hbc := hw.2.2.2.2.2.1; have hca := hw.2.2.2.2.2.2.1
  have hva := hw.2.2.2.2.2.2.2.1; have hvb := hw.2.2.2.2.2.2.2.2.1; have hvc := hw.2.2.2.2.2.2.2.2.2.1
  have heq : G.contractEdge a v hav hav_mult = (G.applyYDelta v a b c hw).deleteEdge b c := by
    ext p
    · rfl
    · rename_i q
      by_cases hpv : p = v
      · subst hpv
        have h1 : p ∉ (G.contractEdge a p hav hav_mult).verts := by simp [contractEdge, mem_eraseSorted]
        have h2 : p ∉ ((G.applyYDelta p a b c hw).deleteEdge b c).verts := by
          simp [deleteEdge, applyYDelta, addEdge, deleteIsoVertex, mem_eraseSorted]
        rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
      · by_cases hqv : q = v
        · subst hqv
          have h1 : q ∉ (G.contractEdge a q hav hav_mult).verts := by simp [contractEdge, mem_eraseSorted]
          have h2 : q ∉ ((G.applyYDelta q a b c hw).deleteEdge b c).verts := by
            simp [deleteEdge, applyYDelta, addEdge, deleteIsoVertex, mem_eraseSorted]
          rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
        · simp only [contractEdge, applyYDelta, addEdge, deleteIsoVertex, deleteEdge]
          simp only [hpv, hqv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
          by_cases hpa : p = a
          · subst hpa
            by_cases hqa : q = p
            · subst hqa
              have hvv : G.mult v v = 0 := hw.2.2.2.2.2.2.2.2.2.2 v hav.symm hbv.symm hcv.symm
              rw [G.symm q v]; simp [hab, hca.symm, hvv, hva]
            · by_cases hqb : q = b
              · subst hqb; simp [hqa, hvb, hbc, hca.symm]
              · by_cases hqc : q = c
                · subst hqc; simp [hqa, hvc, hbc.symm, hab]
                · have hvq : G.mult v q = 0 := hw.2.2.2.2.2.2.2.2.2.2 q hqa hqb hqc
                  simp [hqa, hqb, hqc, hvq]
          · by_cases hqa : q = a
            · subst hqa
              by_cases hpb : p = b
              · subst hpb; rw [G.symm p v]; simp [hpa, hvb, hbc]
              · by_cases hpc : p = c
                · subst hpc; rw [G.symm p v]; simp [hpa, hvc, hbc.symm, hab]
                · have hpv0 : G.mult p v = 0 := by rw [G.symm]; exact hw.2.2.2.2.2.2.2.2.2.2 p hpa hpb hpc
                  simp [hpa, hpb, hpc, hpv0]
            · simp only [hpa, hqa, false_and, and_false, or_self, ↓reduceIte, Nat.add_zero]
              omega
  rw [heq]
  have hbc_pos : 0 < (G.applyYDelta v a b c hw).mult b c := by
    simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]; simp; omega
  exact hQ_to_P (hQ_minor (.single (.edgeDelete _ b c hbc_pos)))

/-- Helper: `contractEdge G a b` against `applyYDelta G v a b c`. -/
private theorem sim_yDelta_edgeContract_ab {G : Multigraph} {v a b c : Nat}
    (hw : G.IsWye v a b c) (hab_mult : 0 < G.mult a b)
    {P Q : Multigraph → Prop}
    (hQ_to_P : ∀ {A}, Q A → P A)
    (hQ_minor : ∀ {M}, IsMinor M (G.applyYDelta v a b c hw) → Q M)
    (hP_sp : ∀ {A B}, SPStep A B → P B → P A) :
    P (G.contractEdge a b hw.2.2.2.2.1 hab_mult) := by
  have hav := hw.2.1; have hbv := hw.2.2.1; have hcv := hw.2.2.2.1
  have hab := hw.2.2.2.2.1; have hbc := hw.2.2.2.2.2.1; have hca := hw.2.2.2.2.2.2.1
  have hva := hw.2.2.2.2.2.2.2.1; have hvb := hw.2.2.2.2.2.2.2.2.1; have hvc := hw.2.2.2.2.2.2.2.2.2.1
  have hge2 : 2 ≤ (G.contractEdge a b hab hab_mult).mult v a := by
    simp only [contractEdge]; simp [hbv.symm, hab, hav.symm, hva, hvb]
  apply hP_sp (.parallelMerge (G.contractEdge a b hab hab_mult) v a hav.symm hge2)
  have hs' : ((G.contractEdge a b hab hab_mult).deleteEdge v a).IsSeries v a c := by
    refine ⟨mem_eraseSorted.mpr ⟨hw.1, hbv.symm⟩, hav, hcv, hca.symm, ?_, ?_, ?_⟩
    · simp only [deleteEdge, contractEdge]; simp [hbv.symm, hab, hav.symm, hva, hvb]
    · simp only [deleteEdge, contractEdge]; simp [hbv.symm, hbc.symm, hav.symm, hca, hvc]
    · intro z hza hzc
      simp only [deleteEdge, contractEdge]
      by_cases hzb : z = b
      · simp [hzb]
      · have := hw.2.2.2.2.2.2.2.2.2.2 z hza hzb hzc
        simp [hbv.symm, hzb, hav.symm, hza, this]
  apply hP_sp (.series _ v a c hs')
  have hG'_ab : 0 < (G.applyYDelta v a b c hw).mult a b := by
    simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]; simp; omega
  let Gc := (G.applyYDelta v a b c hw).contractEdge a b hab hG'_ab
  have hloop : 0 < Gc.mult a a := by
    simp only [Gc, contractEdge, applyYDelta, addEdge, deleteIsoVertex, deleteEdge]
    simp [hab, hav, hbv]; omega
  have hac : 0 < (Gc.deleteEdge a a).mult a c := by
    simp only [Gc, deleteEdge, contractEdge, applyYDelta, addEdge, deleteIsoVertex]
    simp [hab, hav, hbv, hcv, hca, hca.symm, hbc.symm]; omega
  have heq : ((G.contractEdge a b hab hab_mult).deleteEdge v a).applySeries v a c hs' =
      (Gc.deleteEdge a a).deleteEdge a c := by
    ext p
    · simp only [Gc, applySeries, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, contractEdge,
        mem_eraseSorted]
      constructor
      · rintro ⟨⟨hp, hpb⟩, hpv⟩; exact ⟨⟨hp, hpv⟩, hpb⟩
      · rintro ⟨⟨hp, hpv⟩, hpb⟩; exact ⟨⟨hp, hpb⟩, hpv⟩
    · rename_i q
      by_cases hpb : p = b
      · subst hpb
        have h1 : p ∉ (((G.contractEdge a p hab hab_mult).deleteEdge v a).applySeries v a c hs').verts := by
          simp [applySeries, addEdge, deleteIsoVertex, deleteEdge, contractEdge, mem_eraseSorted]
        have h2 : p ∉ ((Gc.deleteEdge a a).deleteEdge a c).verts := by
          simp [Gc, deleteEdge, contractEdge, mem_eraseSorted]
        rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
      · by_cases hqb : q = b
        · subst hqb
          have h1 : q ∉ (((G.contractEdge a q hab hab_mult).deleteEdge v a).applySeries v a c hs').verts := by
            simp [applySeries, addEdge, deleteIsoVertex, deleteEdge, contractEdge, mem_eraseSorted]
          have h2 : q ∉ ((Gc.deleteEdge a a).deleteEdge a c).verts := by
            simp [Gc, deleteEdge, contractEdge, mem_eraseSorted]
          rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
        · by_cases hpv : p = v
          · subst hpv
            have h1 : p ∉ (((G.contractEdge a b hab hab_mult).deleteEdge p a).applySeries p a c hs').verts := by
              simp [applySeries, addEdge, deleteIsoVertex, mem_eraseSorted]
            have h2 : p ∉ ((Gc.deleteEdge a a).deleteEdge a c).verts := by
              simp [Gc, deleteEdge, contractEdge, applyYDelta, addEdge, deleteIsoVertex, mem_eraseSorted]
            rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
          · by_cases hqv : q = v
            · subst hqv
              have h1 : q ∉ (((G.contractEdge a b hab hab_mult).deleteEdge q a).applySeries q a c hs').verts := by
                simp [applySeries, addEdge, deleteIsoVertex, mem_eraseSorted]
              have h2 : q ∉ ((Gc.deleteEdge a a).deleteEdge a c).verts := by
                simp [Gc, deleteEdge, contractEdge, applyYDelta, addEdge, deleteIsoVertex, mem_eraseSorted]
              rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
            · simp only [Gc, applySeries, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, contractEdge]
              simp only [hpb, hqb, hpv, hqv, hav, hbv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
              by_cases hpa : p = a <;> by_cases hqa : q = a
              · subst hpa; subst hqa
                simp [hab, hab.symm, hbc, hca.symm]; omega
              · subst hpa
                by_cases hqc : q = c
                · subst hqc; simp [hab, hab.symm, hbc, hca, hca.symm]; omega
                · simp [hqa, hqc, hab, hab.symm, hbc, hca.symm]
              · subst hqa
                by_cases hpc : p = c
                · subst hpc; simp [hab, hab.symm, hbc, hca, hca.symm]; omega
                · simp [hpa, hpc, hab, hab.symm, hbc, hca.symm]
              · simp [hpa, hqa]
  rw [heq]
  exact hQ_to_P (hQ_minor (.step (.edgeDelete _ a c hac) (.step (.edgeDelete _ a a hloop) (.single (.edgeContract _ a b hab hG'_ab)))))

/-- Helper: indicator arithmetic for contracting `(x, y)` on a single added edge `{u, w}`. -/
private theorem ind_contract_edge (x y u w p q : Nat)
    (hxy : x ≠ y) (hpy : p ≠ y) (hqy : q ≠ y)
    (hne : ¬((x = u ∧ y = w) ∨ (x = w ∧ y = u))) :
    let u' := if u = y then x else u
    let w' := if w = y then x else w
    (if (p = u' ∧ q = w') ∨ (p = w' ∧ q = u') then 1 else 0) =
    if p = x ∧ q = x then
      (if (x = u ∧ x = w) ∨ (x = w ∧ x = u) then 1 else 0) +
      (if (y = u ∧ y = w) ∨ (y = w ∧ y = u) then 1 else 0)
    else if p = x then
      (if (x = u ∧ q = w) ∨ (x = w ∧ q = u) then 1 else 0) +
      (if (y = u ∧ q = w) ∨ (y = w ∧ q = u) then 1 else 0)
    else if q = x then
      (if (p = u ∧ x = w) ∨ (p = w ∧ x = u) then 1 else 0) +
      (if (p = u ∧ y = w) ∨ (p = w ∧ y = u) then 1 else 0)
    else
      if (p = u ∧ q = w) ∨ (p = w ∧ q = u) then 1 else 0 := by
  intro u' w'
  by_cases hpx : p = x <;> by_cases hqx : q = x
  · simp only [hpx, hqx, and_self, ↓reduceIte, u', w']
    by_cases huy : u = y <;> by_cases hwy : w = y <;>
      (simp only [huy, hwy, ↓reduceIte]; repeat' split) <;>
      first | omega | (exfalso; simp_all)
  · simp only [hpx, hqx, and_false, ↓reduceIte, u', w']
    by_cases huy : u = y <;> by_cases hwy : w = y <;>
      (simp only [huy, hwy, ↓reduceIte]; repeat' split) <;>
      first | omega | (exfalso; simp_all)
  · simp only [hpx, hqx, false_and, ↓reduceIte, u', w']
    by_cases huy : u = y <;> by_cases hwy : w = y <;>
      (simp only [huy, hwy, ↓reduceIte]; repeat' split) <;>
      first | omega | (exfalso; simp_all)
  · simp only [hpx, hqx, and_self, ↓reduceIte, u', w']
    by_cases huy : u = y <;> by_cases hwy : w = y <;>
      (simp only [huy, hwy, ↓reduceIte]; repeat' split) <;>
      first | omega | (exfalso; simp_all)

/-- Helper: `contractEdge G x y` commutes with `applyYDelta G v a b c` in the disjoint/general case. -/
private theorem contractEdge_applyYDelta_comm {G : Multigraph} {x y v a b c : Nat}
    (hxy : x ≠ y) (hmult : 0 < G.mult x y) (hw : G.IsWye v a b c)
    (hxv : x ≠ v) (hyv : y ≠ v)
    (heqab : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)))
    (heqbc : ¬((x = b ∧ y = c) ∨ (x = c ∧ y = b)))
    (heqca : ¬((x = c ∧ y = a) ∨ (x = a ∧ y = c)))
    (hw' : (G.contractEdge x y hxy hmult).IsWye v
      (if a = y then x else a) (if b = y then x else b) (if c = y then x else c))
    (hG'_mult : 0 < (G.applyYDelta v a b c hw).mult x y) :
    (G.contractEdge x y hxy hmult).applyYDelta v
      (if a = y then x else a) (if b = y then x else b) (if c = y then x else c) hw' =
      (G.applyYDelta v a b c hw).contractEdge x y hxy hG'_mult := by
  let a' := if a = y then x else a
  let b' := if b = y then x else b
  let c' := if c = y then x else c
  ext p
  · simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, contractEdge, mem_eraseSorted]
    constructor
    · rintro ⟨⟨hp, hpy⟩, hpv⟩; exact ⟨⟨hp, hpv⟩, hpy⟩
    · rintro ⟨⟨hp, hpv⟩, hpy⟩; exact ⟨⟨hp, hpy⟩, hpv⟩
  · rename_i q
    by_cases hpy : p = y
    · subst hpy
      have h1 : p ∉ ((G.contractEdge x p hxy hmult).applyYDelta v a' b' c' hw').verts := by
        simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, contractEdge, mem_eraseSorted]
      have h2 : p ∉ ((G.applyYDelta v a b c hw).contractEdge x p hxy hG'_mult).verts := by
        simp [contractEdge, mem_eraseSorted]
      rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
    · by_cases hqy : q = y
      · subst hqy
        have h1 : q ∉ ((G.contractEdge x q hxy hmult).applyYDelta v a' b' c' hw').verts := by
          simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, contractEdge, mem_eraseSorted]
        have h2 : q ∉ ((G.applyYDelta v a b c hw).contractEdge x q hxy hG'_mult).verts := by
          simp [contractEdge, mem_eraseSorted]
        rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
      · by_cases hpv : p = v
        · subst hpv
          have h1 : p ∉ ((G.contractEdge x y hxy hmult).applyYDelta p a' b' c' hw').verts := by
            simp [applyYDelta, addEdge, deleteIsoVertex, mem_eraseSorted]
          have h2 : p ∉ ((G.applyYDelta p a b c hw).contractEdge x y hxy hG'_mult).verts := by
            simp [contractEdge, applyYDelta, addEdge, deleteIsoVertex, mem_eraseSorted]
          rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
        · by_cases hqv : q = v
          · subst hqv
            have h1 : q ∉ ((G.contractEdge x y hxy hmult).applyYDelta q a' b' c' hw').verts := by
              simp [applyYDelta, addEdge, deleteIsoVertex, mem_eraseSorted]
            have h2 : q ∉ ((G.applyYDelta q a b c hw).contractEdge x y hxy hG'_mult).verts := by
              simp [contractEdge, applyYDelta, addEdge, deleteIsoVertex, mem_eraseSorted]
            rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
          · simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, contractEdge]
            simp only [hpy, hqy, hpv, hqv, hxv, hyv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
            have h1 : (if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0) = 0 := if_neg heqab
            have h2 : (if (x = b ∧ y = c) ∨ (x = c ∧ y = b) then 1 else 0) = 0 := if_neg heqbc
            have h3 : (if (x = c ∧ y = a) ∨ (x = a ∧ y = c) then 1 else 0) = 0 := if_neg heqca
            have i1 := ind_contract_edge x y a b p q hxy hpy hqy heqab
            have i2 := ind_contract_edge x y b c p q hxy hpy hqy heqbc
            have i3 := ind_contract_edge x y c a p q hxy hpy hqy heqca
            by_cases hpx : p = x <;> by_cases hqx : q = x <;>
              simp only [hpx, hqx, and_self, and_false, false_and, ↓reduceIte, h1, h2, h3, Nat.add_zero] at i1 i2 i3 ⊢ <;>
              omega

/-- Helper: general case of `contractEdge G x y` vs `YDeltaStep G G'` (no edge of star or triangle contracted). -/
private theorem sim_yDelta_edgeContract_general {G : Multigraph} {x y v a b c : Nat}
    (hxy : x ≠ y) (hmult : 0 < G.mult x y) (hw : G.IsWye v a b c)
    (hxv : x ≠ v) (hyv : y ≠ v)
    (heqab : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)))
    (heqbc : ¬((x = b ∧ y = c) ∨ (x = c ∧ y = b)))
    (heqca : ¬((x = c ∧ y = a) ∨ (x = a ∧ y = c)))
    {P Q : Multigraph → Prop}
    (hQ_minor : ∀ {M}, IsMinor M (G.applyYDelta v a b c hw) → Q M)
    (hP_yd : ∀ {A B}, YDeltaStep A B → Q B → P A) :
    P (G.contractEdge x y hxy hmult) := by
  have hav := hw.2.1; have hbv := hw.2.2.1; have hcv := hw.2.2.2.1
  have hab := hw.2.2.2.2.1; have hbc := hw.2.2.2.2.2.1; have hca := hw.2.2.2.2.2.2.1
  have hva := hw.2.2.2.2.2.2.2.1; have hvb := hw.2.2.2.2.2.2.2.2.1; have hvc := hw.2.2.2.2.2.2.2.2.2.1
  let a' := if a = y then x else a
  let b' := if b = y then x else b
  let c' := if c = y then x else c
  have ha'v : a' ≠ v := by dsimp only [a']; split <;> omega
  have hb'v : b' ≠ v := by dsimp only [b']; split <;> omega
  have hc'v : c' ≠ v := by dsimp only [c']; split <;> omega
  have ha'b' : a' ≠ b' := by
    dsimp only [a', b']; by_cases hay : a = y <;> by_cases hby : b = y <;> simp [hay, hby]
    · omega
    · intro h; exact heqab (Or.inr ⟨h, hay.symm⟩)
    · intro h; exact heqab (Or.inl ⟨h.symm, hby.symm⟩)
    · exact hab
  have hb'c' : b' ≠ c' := by
    dsimp only [b', c']; by_cases hby : b = y <;> by_cases hcy : c = y <;> simp [hby, hcy]
    · omega
    · intro h; exact heqbc (Or.inr ⟨h, hby.symm⟩)
    · intro h; exact heqbc (Or.inl ⟨h.symm, hcy.symm⟩)
    · exact hbc
  have hc'a' : c' ≠ a' := by
    dsimp only [c', a']; by_cases hcy : c = y <;> by_cases hay : a = y <;> simp [hcy, hay]
    · omega
    · intro h; exact heqca (Or.inr ⟨h, hcy.symm⟩)
    · intro h; exact heqca (Or.inl ⟨h.symm, hay.symm⟩)
    · exact hca
  have hw' : (G.contractEdge x y hxy hmult).IsWye v a' b' c' := by
    refine ⟨mem_eraseSorted.mpr ⟨hw.1, hyv.symm⟩, ha'v, hb'v, hc'v, ha'b', hb'c', hc'a',
      ?_, ?_, ?_, ?_⟩
    · simp only [contractEdge, a']
      by_cases hay : a = y
      · subst hay
        have hbx : b ≠ x := fun h => heqab (Or.inr ⟨h.symm, rfl⟩)
        have hcx : c ≠ x := fun h => heqca (Or.inl ⟨h.symm, rfl⟩)
        have hvx0 : G.mult v x = 0 := hw.2.2.2.2.2.2.2.2.2.2 x hxy hbx.symm hcx.symm
        simp [hyv.symm, hxy, hxv.symm, hvx0, hva]
      · by_cases hax : a = x
        · subst hax
          have hby : b ≠ y := fun h => heqab (Or.inl ⟨rfl, h.symm⟩)
          have hcy : c ≠ y := fun h => heqca (Or.inr ⟨rfl, h.symm⟩)
          have hvy0 : G.mult v y = 0 := hw.2.2.2.2.2.2.2.2.2.2 y hxy.symm hby.symm hcy.symm
          simp [hyv.symm, hxy, hxv.symm, hvy0, hva]
        · simp [hyv.symm, hay, hxv.symm, hax, hva]
    · simp only [contractEdge, b']
      by_cases hby : b = y
      · subst hby
        have hax : a ≠ x := fun h => heqab (Or.inl ⟨h.symm, rfl⟩)
        have hcx : c ≠ x := fun h => heqbc (Or.inr ⟨h.symm, rfl⟩)
        have hvx0 : G.mult v x = 0 := hw.2.2.2.2.2.2.2.2.2.2 x hax.symm hxy hcx.symm
        simp [hyv.symm, hxy, hxv.symm, hvx0, hvb]
      · by_cases hbx : b = x
        · subst hbx
          have hay : a ≠ y := fun h => heqab (Or.inr ⟨rfl, h.symm⟩)
          have hcy : c ≠ y := fun h => heqbc (Or.inl ⟨rfl, h.symm⟩)
          have hvy0 : G.mult v y = 0 := hw.2.2.2.2.2.2.2.2.2.2 y hay.symm hxy.symm hcy.symm
          simp [hyv.symm, hxy, hxv.symm, hvy0, hvb]
        · simp [hyv.symm, hby, hxv.symm, hbx, hvb]
    · simp only [contractEdge, c']
      by_cases hcy : c = y
      · subst hcy
        have hax : a ≠ x := fun h => heqca (Or.inr ⟨h.symm, rfl⟩)
        have hbx : b ≠ x := fun h => heqbc (Or.inl ⟨h.symm, rfl⟩)
        have hvx0 : G.mult v x = 0 := hw.2.2.2.2.2.2.2.2.2.2 x hax.symm hbx.symm hxy
        simp [hyv.symm, hxy, hxv.symm, hvx0, hvc]
      · by_cases hcx : c = x
        · subst hcx
          have hay : a ≠ y := fun h => heqca (Or.inl ⟨rfl, h.symm⟩)
          have hby : b ≠ y := fun h => heqbc (Or.inr ⟨rfl, h.symm⟩)
          have hvy0 : G.mult v y = 0 := hw.2.2.2.2.2.2.2.2.2.2 y hay.symm hby.symm hxy.symm
          simp [hyv.symm, hxy, hxv.symm, hvy0, hvc]
        · simp [hyv.symm, hcy, hxv.symm, hcx, hvc]
    · intro z hza' hzb' hzc'
      simp only [contractEdge]
      by_cases hzy : z = y
      · simp [hzy]
      · by_cases hzx : z = x
        · subst hzx
          have hay : a ≠ y := fun h => hza' (by simp [a', h])
          have hby : b ≠ y := fun h => hzb' (by simp [b', h])
          have hcy : c ≠ y := fun h => hzc' (by simp [c', h])
          have hax : a ≠ z := fun h => hza' (by simp [a', h])
          have hbx : b ≠ z := fun h => hzb' (by simp [b', h])
          have hcx : c ≠ z := fun h => hzc' (by simp [c', h])
          have hm1 : G.mult v z = 0 := hw.2.2.2.2.2.2.2.2.2.2 z hax.symm hbx.symm hcx.symm
          have hm2 : G.mult v y = 0 := hw.2.2.2.2.2.2.2.2.2.2 y hay.symm hby.symm hcy.symm
          simp [hyv.symm, hzy, hxv.symm, hm1, hm2]
        · have hza : z ≠ a := by intro h; subst h; apply hza'; simp [a', hzy]
          have hzb : z ≠ b := by intro h; subst h; apply hzb'; simp [b', hzy]
          have hzc : z ≠ c := by intro h; subst h; apply hzc'; simp [c', hzy]
          simp [hyv.symm, hzy, hxv.symm, hzx, hw.2.2.2.2.2.2.2.2.2.2 z hza hzb hzc]
  apply hP_yd (.yDelta (G.contractEdge x y hxy hmult) v a' b' c' hw')
  have hG'_mult : 0 < (G.applyYDelta v a b c hw).mult x y := by
    simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]
    simp only [hxv, hyv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]; omega
  rw [contractEdge_applyYDelta_comm hxy hmult hw hxv hyv heqab heqbc heqca hw' hG'_mult]
  exact hQ_minor (.single (.edgeContract (G.applyYDelta v a b c hw) x y hxy hG'_mult))

/-- Helper: `contractEdge G x y` vs `YDeltaStep G G'` simulation. -/
private theorem sim_yDelta_edgeContract {G : Multigraph} {x y v a b c : Nat}
    (hxy : x ≠ y) (hmult : 0 < G.mult x y) (hw : G.IsWye v a b c)
    {P Q : Multigraph → Prop}
    (hQ_to_P : ∀ {A}, Q A → P A)
    (hQ_minor : ∀ {M}, IsMinor M (G.applyYDelta v a b c hw) → Q M)
    (hP_iso : ∀ {A B}, GraphIso.Iso A B → P A → P B)
    (hP_sp : ∀ {A B}, SPStep A B → P B → P A)
    (hP_yd : ∀ {A B}, YDeltaStep A B → Q B → P A) :
    P (G.contractEdge x y hxy hmult) := by
  by_cases h1 : (x = a ∧ y = v) ∨ (x = v ∧ y = a)
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sim_yDelta_edgeContract_av hw hmult hQ_to_P hQ_minor
    · apply hP_iso (iso_contractEdge_swap G x y hxy hmult).symm
      exact sim_yDelta_edgeContract_av hw (by rw [G.symm]; exact hmult) hQ_to_P hQ_minor
  · by_cases h2 : (x = b ∧ y = v) ∨ (x = v ∧ y = b)
    · rw [applyYDelta_rot G v a b c hw] at hQ_minor
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sim_yDelta_edgeContract_av (isWye_rot hw) hmult hQ_to_P hQ_minor
      · apply hP_iso (iso_contractEdge_swap G x y hxy hmult).symm
        exact sim_yDelta_edgeContract_av (isWye_rot hw) (by rw [G.symm]; exact hmult) hQ_to_P hQ_minor
    · by_cases h3 : (x = c ∧ y = v) ∨ (x = v ∧ y = c)
      · rw [applyYDelta_rot G v a b c hw, applyYDelta_rot G v b c a (isWye_rot hw)] at hQ_minor
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact sim_yDelta_edgeContract_av (isWye_rot (isWye_rot hw)) hmult hQ_to_P hQ_minor
        · apply hP_iso (iso_contractEdge_swap G x y hxy hmult).symm
          exact sim_yDelta_edgeContract_av (isWye_rot (isWye_rot hw)) (by rw [G.symm]; exact hmult) hQ_to_P hQ_minor
      · have hxv : x ≠ v := by
          rintro rfl
          have hya : y ≠ a := fun h => h1 (Or.inr ⟨rfl, h⟩)
          have hyb : y ≠ b := fun h => h2 (Or.inr ⟨rfl, h⟩)
          have hyc : y ≠ c := fun h => h3 (Or.inr ⟨rfl, h⟩)
          have := hw.2.2.2.2.2.2.2.2.2.2 y hya hyb hyc; omega
        have hyv : y ≠ v := by
          rintro rfl
          have hxa : x ≠ a := fun h => h1 (Or.inl ⟨h, rfl⟩)
          have hxb : x ≠ b := fun h => h2 (Or.inl ⟨h, rfl⟩)
          have hxc : x ≠ c := fun h => h3 (Or.inl ⟨h, rfl⟩)
          have := hw.2.2.2.2.2.2.2.2.2.2 x hxa hxb hxc; rw [G.symm] at hmult; omega
        by_cases heqab : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        · rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact sim_yDelta_edgeContract_ab hw hmult hQ_to_P hQ_minor hP_sp
          · apply hP_iso (iso_contractEdge_swap G x y hxy hmult).symm
            exact sim_yDelta_edgeContract_ab hw (by rw [G.symm]; exact hmult) hQ_to_P hQ_minor hP_sp
        · by_cases heqbc : (x = b ∧ y = c) ∨ (x = c ∧ y = b)
          · rw [applyYDelta_rot G v a b c hw] at hQ_minor
            rcases heqbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact sim_yDelta_edgeContract_ab (isWye_rot hw) hmult hQ_to_P hQ_minor hP_sp
            · apply hP_iso (iso_contractEdge_swap G x y hxy hmult).symm
              exact sim_yDelta_edgeContract_ab (isWye_rot hw) (by rw [G.symm]; exact hmult) hQ_to_P hQ_minor hP_sp
          · by_cases heqca : (x = c ∧ y = a) ∨ (x = a ∧ y = c)
            · rw [applyYDelta_rot G v a b c hw, applyYDelta_rot G v b c a (isWye_rot hw)] at hQ_minor
              rcases heqca with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact sim_yDelta_edgeContract_ab (isWye_rot (isWye_rot hw)) hmult hQ_to_P hQ_minor hP_sp
              · apply hP_iso (iso_contractEdge_swap G x y hxy hmult).symm
                exact sim_yDelta_edgeContract_ab (isWye_rot (isWye_rot hw)) (by rw [G.symm]; exact hmult) hQ_to_P hQ_minor hP_sp
            · exact sim_yDelta_edgeContract_general hxy hmult hw hxv hyv heqab heqbc heqca hQ_minor hP_yd

/-- Unified single-step simulation for `YDeltaStep` against any `IsMinorStep`. -/
private theorem sim_yDeltaStep {H G G' : Multigraph} (hmin : IsMinorStep H G) (hyd : YDeltaStep G G')
    {P Q : Multigraph → Prop}
    (hQ_to_P : ∀ {A}, Q A → P A)
    (hQ_minor : ∀ {M}, IsMinor M G' → Q M)
    (hP_iso : ∀ {A B}, GraphIso.Iso A B → P A → P B)
    (hP_sp : ∀ {A B}, SPStep A B → P B → P A)
    (hP_yd : ∀ {A B}, YDeltaStep A B → Q B → P A) :
    P H := by
  cases hyd with
  | yDelta v a b c hw =>
    cases hmin with
    | isoVertexDelete _ w hwin hiso =>
      have hwv : w ≠ v := by rintro rfl; have := hiso a; have := hw.2.2.2.2.2.2.2.1; omega
      rcases deleteIso_yDelta G w v a b c hiso hw with ⟨hw', heq⟩
      apply hP_yd (.yDelta _ v a b c hw')
      rw [heq]
      exact hQ_minor (.single (.isoVertexDelete _ w (mem_eraseSorted.mpr ⟨hwin, hwv⟩) _))
    | edgeDelete _ x y hxy =>
      exact sim_yDelta_edgeDelete hxy hw hQ_to_P hQ_minor hP_sp hP_yd
    | edgeContract _ x y hxy hmult =>
      exact sim_yDelta_edgeContract hxy hmult hw hQ_to_P hQ_minor hP_iso hP_sp hP_yd

/-- Helper: `deleteEdge G a b` against `applyDeltaY G a b c w`: equals `contractEdge G' c w`! -/
private theorem sim_deltaY_edgeDelete_ab {G : Multigraph} {a b c w : Nat}
    (ht : G.IsTriangle a b c) (hw : w ∉ G.verts)
    {P Q : Multigraph → Prop}
    (hQ_to_P : ∀ {A}, Q A → P A)
    (hQ_minor : ∀ {M}, IsMinor M (G.applyDeltaY a b c w ht) → Q M) :
    P (G.deleteEdge a b) := by
  have hab_ne := ht.1; have hbc_ne := ht.2.1; have hca_ne := ht.2.2.1
  have hab := ht.2.2.2.1; have hbc := ht.2.2.2.2.1; have hca := ht.2.2.2.2.2
  have haG : a ∈ G.verts := (G.supported a b hab).1
  have hbG : b ∈ G.verts := (G.supported a b hab).2
  have hcG : c ∈ G.verts := (G.supported b c hbc).2
  have hwa : w ≠ a := fun h => hw (h ▸ haG)
  have hwb : w ≠ b := fun h => hw (h ▸ hbG)
  have hwc : w ≠ c := fun h => hw (h ▸ hcG)
  have hcw_pos : 0 < (G.applyDeltaY a b c w ht).mult c w := by
    simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge]; simp
  have heq : G.deleteEdge a b = (G.applyDeltaY a b c w ht).contractEdge c w hwc.symm hcw_pos := by
    ext p
    · simp only [deleteEdge, contractEdge, applyDeltaY, addEdge, addIsoVertex,
        mem_eraseSorted, mem_insertSorted]
      constructor
      · intro hp
        have hpw : p ≠ w := fun h => hw (h ▸ hp)
        exact ⟨Or.inr hp, hpw⟩
      · rintro ⟨(rfl | hp), hpw⟩
        · exact False.elim (hpw rfl)
        · exact hp
    · rename_i q
      by_cases hpw : p = w
      · subst hpw
        have h1 : p ∉ (G.deleteEdge a b).verts := hw
        have h2 : p ∉ ((G.applyDeltaY a b c p ht).contractEdge c p hwc.symm hcw_pos).verts := by
          simp [contractEdge, mem_eraseSorted]
        rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
      · by_cases hqw : q = w
        · subst hqw
          have h1 : q ∉ (G.deleteEdge a b).verts := hw
          have h2 : q ∉ ((G.applyDeltaY a b c q ht).contractEdge c q hwc.symm hcw_pos).verts := by
            simp [contractEdge, mem_eraseSorted]
          rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
        · simp only [deleteEdge, contractEdge, applyDeltaY, addEdge, addIsoVertex]
          simp only [hpw, hqw, false_and, and_false, or_self, ↓reduceIte, Nat.add_zero]
          have hww : G.mult w w = 0 := G.mult_eq_zero_of_not_mem_left hw
          have hcw0 : G.mult c w = 0 := G.mult_eq_zero_of_not_mem_right hw
          have hpw0 : G.mult p w = 0 := G.mult_eq_zero_of_not_mem_right hw
          have hwq0 : G.mult w q = 0 := G.mult_eq_zero_of_not_mem_left hw
          by_cases hpc : p = c <;> by_cases hqc : q = c
          · subst hpc; subst hqc
            simp [hww, hcw0, hwa, hwb, hwc, hwc.symm, hbc_ne.symm, hca_ne]
          · subst hpc
            by_cases hqa : q = a
            · subst hqa; simp [hwq0, hwa, hwb, hwc, hwc.symm, hab_ne, hbc_ne.symm, hca_ne, hca_ne.symm]; omega
            · by_cases hqb : q = b
              · subst hqb
                have hcb : 0 < G.mult p q := by rw [G.symm]; exact hbc
                simp [hwq0, hwa, hwb, hwc, hwc.symm, hab_ne.symm, hbc_ne, hbc_ne.symm, hca_ne]; omega
              · simp [hqc, hqa, hqb, hwq0, hwa, hwb, hwc, hwc.symm, hca_ne, hbc_ne.symm]
          · subst hqc
            by_cases hpa : p = a
            · subst hpa
              have hac : 0 < G.mult p q := by rw [G.symm]; exact hca
              simp [hpw0, hwa, hwb, hwc, hwc.symm, hab_ne, hbc_ne.symm, hca_ne, hca_ne.symm]; omega
            · by_cases hpb : p = b
              · subst hpb
                simp [hpw0, hwa, hwb, hwc, hwc.symm, hab_ne.symm, hbc_ne, hbc_ne.symm, hca_ne]; omega
              · simp [hpc, hpa, hpb, hpw0, hwa, hwb, hwc, hwc.symm]
          · simp [hpc, hqc]
  rw [heq]
  exact hQ_to_P (hQ_minor (.single (.edgeContract (G.applyDeltaY a b c w ht) c w hwc.symm hcw_pos)))

/-- Helper: `deleteEdge G x y` vs `DeltaYStep G G'` simulation. -/
private theorem sim_deltaY_edgeDelete {G : Multigraph} {x y a b c w : Nat}
    (hxy : 0 < G.mult x y) (ht : G.IsTriangle a b c) (hw : w ∉ G.verts)
    {P Q : Multigraph → Prop}
    (hQ_to_P : ∀ {A}, Q A → P A)
    (hQ_minor : ∀ {M}, IsMinor M (G.applyDeltaY a b c w ht) → Q M)
    (hP_dy : ∀ {A B}, DeltaYStep A B → Q B → P A) :
    P (G.deleteEdge x y) := by
  by_cases heqab : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · have hdeq : G.deleteEdge x y = G.deleteEdge a b := by
      rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact deleteEdge_symm G x y
    rw [hdeq]; exact sim_deltaY_edgeDelete_ab ht hw hQ_to_P hQ_minor
  · by_cases heqbc : (x = b ∧ y = c) ∨ (x = c ∧ y = b)
    · have hdeq : G.deleteEdge x y = G.deleteEdge b c := by
        rcases heqbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact deleteEdge_symm G x y
      rw [hdeq]
      rw [applyDeltaY_rot G a b c w ht] at hQ_minor
      exact sim_deltaY_edgeDelete_ab (isTriangle_rot ht) hw hQ_to_P hQ_minor
    · by_cases heqca : (x = c ∧ y = a) ∨ (x = a ∧ y = c)
      · have hdeq : G.deleteEdge x y = G.deleteEdge c a := by
          rcases heqca with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact deleteEdge_symm G x y
        rw [hdeq]
        rw [applyDeltaY_rot G a b c w ht, applyDeltaY_rot G b c a w (isTriangle_rot ht)] at hQ_minor
        exact sim_deltaY_edgeDelete_ab (isTriangle_rot (isTriangle_rot ht)) hw hQ_to_P hQ_minor
      · have ht' : (G.deleteEdge x y).IsTriangle a b c := by
          refine ⟨ht.1, ht.2.1, ht.2.2.1, ?_, ?_, ?_⟩
          · simp only [deleteEdge]
            have : ¬((a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
              intro hor; apply heqab; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
            simp [this, ht.2.2.2.1]
          · simp only [deleteEdge]
            have : ¬((b = x ∧ c = y) ∨ (b = y ∧ c = x)) := by
              intro hor; apply heqbc; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
            simp [this, ht.2.2.2.2.1]
          · simp only [deleteEdge]
            have : ¬((c = x ∧ a = y) ∨ (c = y ∧ a = x)) := by
              intro hor; apply heqca; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
            simp [this, ht.2.2.2.2.2]
        apply hP_dy (.deltaY (G.deleteEdge x y) a b c w ht' hw)
        have hxw : x ≠ w := fun h => hw (h ▸ (G.supported x y hxy).1)
        have hyw : y ≠ w := fun h => hw (h ▸ (G.supported x y hxy).2)
        have heq : (G.deleteEdge x y).applyDeltaY a b c w ht' = (G.applyDeltaY a b c w ht).deleteEdge x y := by
          ext p
          · rfl
          · rename_i q
            simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge]
            by_cases h1 : (p = x ∧ q = y) ∨ (p = y ∧ q = x)
            · have hpw : p ≠ w := by rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
              have hqw : q ≠ w := by rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
              have hnab : ¬((p = a ∧ q = b) ∨ (p = b ∧ q = a)) := by
                intro hor; apply heqab; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hor
                · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
                  · exact Or.inl ⟨rfl, rfl⟩
              have hnbc : ¬((p = b ∧ q = c) ∨ (p = c ∧ q = b)) := by
                intro hor; apply heqbc; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hor
                · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
                  · exact Or.inl ⟨rfl, rfl⟩
              have hnca : ¬((p = c ∧ q = a) ∨ (p = a ∧ q = c)) := by
                intro hor; apply heqca; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hor
                · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
                  · exact Or.inl ⟨rfl, rfl⟩
              simp only [h1, hpw, hqw, hnab, hnbc, hnca, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
            · simp only [h1, ↓reduceIte, Nat.sub_zero]
        rw [heq]
        exact hQ_minor (.single (.edgeDelete (G.applyDeltaY a b c w ht) x y (by
          simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge]
          simp only [heqab, heqbc, heqca, ↓reduceIte, Nat.sub_zero]; omega)))

/-- Helper: `contractEdge G a b` against `applyDeltaY G a b c w`:
`parallelMerge H a c = contractEdge (contractEdge G' a w) a b`! -/
private theorem sim_deltaY_edgeContract_ab {G : Multigraph} {a b c w : Nat}
    (ht : G.IsTriangle a b c) (hw : w ∉ G.verts)
    {P Q : Multigraph → Prop}
    (hQ_to_P : ∀ {A}, Q A → P A)
    (hQ_minor : ∀ {M}, IsMinor M (G.applyDeltaY a b c w ht) → Q M)
    (hP_sp : ∀ {A B}, SPStep A B → P B → P A) :
    P (G.contractEdge a b ht.1 ht.2.2.2.1) := by
  have hab_ne := ht.1; have hbc_ne := ht.2.1; have hca_ne := ht.2.2.1
  have hab := ht.2.2.2.1; have hbc := ht.2.2.2.2.1; have hca := ht.2.2.2.2.2
  have hac : 0 < G.mult a c := by rw [G.symm]; exact hca
  have haG : a ∈ G.verts := (G.supported a b hab).1
  have hbG : b ∈ G.verts := (G.supported a b hab).2
  have hcG : c ∈ G.verts := (G.supported b c hbc).2
  have hwa : w ≠ a := fun h => hw (h ▸ haG)
  have hwb : w ≠ b := fun h => hw (h ▸ hbG)
  have hwc : w ≠ c := fun h => hw (h ▸ hcG)
  have hge2 : 2 ≤ (G.contractEdge a b hab_ne hab).mult a c := by
    simp only [contractEdge]; simp [hab_ne, hbc_ne.symm, hca_ne]; omega
  apply hP_sp (.parallelMerge (G.contractEdge a b hab_ne hab) a c hca_ne.symm hge2)
  have haw_pos : 0 < (G.applyDeltaY a b c w ht).mult a w := by
    simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge]; simp; omega
  let G1 := (G.applyDeltaY a b c w ht).contractEdge a w hwa.symm haw_pos
  have hab1_pos : 0 < G1.mult a b := by
    simp only [G1, contractEdge, applyDeltaY, addEdge, addIsoVertex, deleteEdge]
    simp [hwa, hwa.symm, hwb, hwb.symm, hwc, hab_ne, hab_ne.symm, hbc_ne]; omega
  have heq : (G.contractEdge a b hab_ne hab).deleteEdge a c = G1.contractEdge a b hab_ne hab1_pos := by
    ext p
    · simp only [G1, deleteEdge, contractEdge, applyDeltaY, addEdge, addIsoVertex,
        mem_eraseSorted, mem_insertSorted]
      constructor
      · rintro ⟨hp, hpb⟩
        have hpw : p ≠ w := fun h => hw (h ▸ hp)
        exact ⟨⟨Or.inr hp, hpw⟩, hpb⟩
      · rintro ⟨⟨(rfl | hp), hpw⟩, hpb⟩
        · exact False.elim (hpw rfl)
        · exact ⟨hp, hpb⟩
    · rename_i q
      by_cases hpb : p = b
      · subst hpb
        have h1 : p ∉ ((G.contractEdge a p hab_ne hab).deleteEdge a c).verts := by
          simp [deleteEdge, contractEdge, mem_eraseSorted]
        have h2 : p ∉ (G1.contractEdge a p hab_ne hab1_pos).verts := by
          simp [contractEdge, mem_eraseSorted]
        rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
      · by_cases hqb : q = b
        · subst hqb
          have h1 : q ∉ ((G.contractEdge a q hab_ne hab).deleteEdge a c).verts := by
            simp [deleteEdge, contractEdge, mem_eraseSorted]
          have h2 : q ∉ (G1.contractEdge a q hab_ne hab1_pos).verts := by
            simp [contractEdge, mem_eraseSorted]
          rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
        · by_cases hpw : p = w
          · subst hpw
            have h1 : p ∉ ((G.contractEdge a b hab_ne hab).deleteEdge a c).verts := by
              simp [deleteEdge, contractEdge, mem_eraseSorted]; intro h; exact False.elim (hw h)
            have h2 : p ∉ (G1.contractEdge a b hab_ne hab1_pos).verts := by
              simp [G1, contractEdge, mem_eraseSorted]
            rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
          · by_cases hqw : q = w
            · subst hqw
              have h1 : q ∉ ((G.contractEdge a b hab_ne hab).deleteEdge a c).verts := by
                simp [deleteEdge, contractEdge, mem_eraseSorted]; intro h; exact False.elim (hw h)
              have h2 : q ∉ (G1.contractEdge a b hab_ne hab1_pos).verts := by
                simp [G1, contractEdge, mem_eraseSorted]
              rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
            · simp only [G1, deleteEdge, contractEdge, applyDeltaY, addEdge, addIsoVertex]
              simp only [hpb, hqb, hpw, hqw, hwa.symm, hwb.symm, false_and, and_false, or_self, ↓reduceIte, Nat.add_zero]
              have hww : G.mult w w = 0 := G.mult_eq_zero_of_not_mem_left hw
              have haw0 : G.mult a w = 0 := G.mult_eq_zero_of_not_mem_right hw
              have hwb0 : G.mult w b = 0 := G.mult_eq_zero_of_not_mem_left hw
              have hbw0 : G.mult b w = 0 := G.mult_eq_zero_of_not_mem_right hw
              have hpw0 : G.mult p w = 0 := G.mult_eq_zero_of_not_mem_right hw
              have hwq0 : G.mult w q = 0 := G.mult_eq_zero_of_not_mem_left hw
              by_cases hpa : p = a <;> by_cases hqa : q = a
              · subst hpa; subst hqa
                simp [hww, haw0, hwb0, hwa, hwb, hwc, hab_ne, hab_ne.symm, hbc_ne, hca_ne.symm]
              · subst hpa
                by_cases hqc : q = c
                · subst hqc
                  simp [hwq0, hwa, hwb, hwc, hab_ne, hab_ne.symm, hbc_ne, hca_ne, hca_ne.symm]; omega
                · simp [hqa, hqc, hwq0, hwa, hwb, hwc, hab_ne, hab_ne.symm, hbc_ne, hca_ne.symm]
              · subst hqa
                by_cases hpc : p = c
                · subst hpc
                  have hcb : 0 < G.mult p b := by rw [G.symm]; exact hbc
                  simp [hpw0, hwa, hwb, hwc, hab_ne, hab_ne.symm, hbc_ne, hca_ne, hca_ne.symm]; omega
                · simp [hpa, hpc, hpw0, hwa, hwb, hwc, hab_ne.symm, hbc_ne, hca_ne.symm]
              · simp [hpa, hqa]
  rw [heq]
  exact hQ_to_P (hQ_minor (.step (.edgeContract G1 a b hab_ne hab1_pos)
    (.single (.edgeContract (G.applyDeltaY a b c w ht) a w hwa.symm haw_pos))))

/-- Helper: `contractEdge G x y` commutes with `applyDeltaY G a b c w` in the general case. -/
private theorem contractEdge_applyDeltaY_comm {G : Multigraph} {x y a b c w : Nat}
    (hxy : x ≠ y) (hmult : 0 < G.mult x y) (ht : G.IsTriangle a b c) (hw : w ∉ G.verts)
    (heqab : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)))
    (heqbc : ¬((x = b ∧ y = c) ∨ (x = c ∧ y = b)))
    (heqca : ¬((x = c ∧ y = a) ∨ (x = a ∧ y = c)))
    (ht' : (G.contractEdge x y hxy hmult).IsTriangle
      (if a = y then x else a) (if b = y then x else b) (if c = y then x else c))
    (hG'_mult : 0 < (G.applyDeltaY a b c w ht).mult x y) :
    (G.contractEdge x y hxy hmult).applyDeltaY
      (if a = y then x else a) (if b = y then x else b) (if c = y then x else c) w ht' =
      (G.applyDeltaY a b c w ht).contractEdge x y hxy hG'_mult := by
  let a' := if a = y then x else a
  let b' := if b = y then x else b
  let c' := if c = y then x else c
  have hxw : x ≠ w := fun h => hw (h ▸ (G.supported x y hmult).1)
  have hyw : y ≠ w := fun h => hw (h ▸ (G.supported x y hmult).2)
  ext p
  · simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge, contractEdge,
      mem_insertSorted, mem_eraseSorted]
    constructor
    · rintro (rfl | ⟨hp, hpy⟩)
      · exact ⟨Or.inl rfl, hyw.symm⟩
      · exact ⟨Or.inr hp, hpy⟩
    · rintro ⟨(rfl | hp), hpy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hp, hpy⟩
  · rename_i q
    by_cases hpy : p = y
    · subst hpy
      have h1 : p ∉ ((G.contractEdge x p hxy hmult).applyDeltaY a' b' c' w ht').verts := by
        simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge, contractEdge,
          mem_insertSorted, mem_eraseSorted]
        rintro (rfl | ⟨_, hne⟩)
        · exact hyw rfl
        · exact hne rfl
      have h2 : p ∉ ((G.applyDeltaY a b c w ht).contractEdge x p hxy hG'_mult).verts := by
        simp [contractEdge, mem_eraseSorted]
      rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
    · by_cases hqy : q = y
      · subst hqy
        have h1 : q ∉ ((G.contractEdge x q hxy hmult).applyDeltaY a' b' c' w ht').verts := by
          simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge, contractEdge,
            mem_insertSorted, mem_eraseSorted]
          rintro (rfl | ⟨_, hne⟩)
          · exact hyw rfl
          · exact hne rfl
        have h2 : q ∉ ((G.applyDeltaY a b c w ht).contractEdge x q hxy hG'_mult).verts := by
          simp [contractEdge, mem_eraseSorted]
        rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
      · have hab := ht.2.2.2.1; have hbc := ht.2.2.2.2.1; have hca := ht.2.2.2.2.2
        have hab_ne := ht.1; have hbc_ne := ht.2.1; have hca_ne := ht.2.2.1
        have hG1 : 0 < (G.deleteEdge a b).mult x y := by
          simp only [deleteEdge]; simp [heqab, hmult]
        have hbc1 : 0 < (G.deleteEdge a b).mult b c := by
          simp only [deleteEdge]; split <;> omega
        have hG2 : 0 < ((G.deleteEdge a b).deleteEdge b c).mult x y := by
          simp only [deleteEdge]; simp [heqab, heqbc, hmult]
        have hca2 : 0 < ((G.deleteEdge a b).deleteEdge b c).mult c a := by
          simp only [deleteEdge]; split
          · omega
          · split <;> omega
        have hG3 : 0 < (((G.deleteEdge a b).deleteEdge b c).deleteEdge c a).mult x y := by
          simp only [deleteEdge]; simp [heqab, heqbc, heqca, hmult]
        have hd1 := contractEdge_deleteEdge_of_ne G x y a b hxy hmult hab heqab
        have hd2 := contractEdge_deleteEdge_of_ne (G.deleteEdge a b) x y b c hxy hG1 hbc1 heqbc
        have hd3 := contractEdge_deleteEdge_of_ne ((G.deleteEdge a b).deleteEdge b c) x y c a hxy hG2 hca2 heqca
        have hdel_eq : (((G.contractEdge x y hxy hmult).deleteEdge a' b').deleteEdge b' c').deleteEdge c' a' =
            (((G.deleteEdge a b).deleteEdge b c).deleteEdge c a).contractEdge x y hxy hG3 := by
          rw [hd1, hd2, hd3]
        have hdel_pq : ((((G.contractEdge x y hxy hmult).deleteEdge a' b').deleteEdge b' c').deleteEdge c' a').mult p q =
            ((((G.deleteEdge a b).deleteEdge b c).deleteEdge c a).contractEdge x y hxy hG3).mult p q := by
          rw [hdel_eq]
        have hne_wa : ¬((x = w ∧ y = a) ∨ (x = a ∧ y = w)) := by omega
        have hne_wb : ¬((x = w ∧ y = b) ∨ (x = b ∧ y = w)) := by omega
        have hne_wc : ¬((x = w ∧ y = c) ∨ (x = c ∧ y = w)) := by omega
        have iw1 := ind_contract_edge x y w a p q hxy hpy hqy hne_wa
        have iw2 := ind_contract_edge x y w b p q hxy hpy hqy hne_wb
        have iw3 := ind_contract_edge x y w c p q hxy hpy hqy hne_wc
        have hw_if : (if w = y then x else w) = w := if_neg hyw.symm
        rw [hw_if] at iw1 iw2 iw3
        simp only [applyDeltaY, addEdge, addIsoVertex]
        rw [hdel_pq]
        simp only [contractEdge, hpy, hqy, or_self, ↓reduceIte]
        have h1 : (if (x = w ∧ y = a) ∨ (x = a ∧ y = w) then 1 else 0) = 0 := if_neg hne_wa
        have h2 : (if (x = w ∧ y = b) ∨ (x = b ∧ y = w) then 1 else 0) = 0 := if_neg hne_wb
        have h3 : (if (x = w ∧ y = c) ∨ (x = c ∧ y = w) then 1 else 0) = 0 := if_neg hne_wc
        by_cases hpx : p = x <;> by_cases hqx : q = x <;>
          simp only [hpx, hqx, and_self, and_false, false_and, ↓reduceIte, h1, h2, h3, Nat.add_zero] at iw1 iw2 iw3 ⊢ <;>
          omega

/-- Helper: `contractEdge G x y` vs `DeltaYStep G G'` simulation. -/
private theorem sim_deltaY_edgeContract {G : Multigraph} {x y a b c w : Nat}
    (hxy : x ≠ y) (hmult : 0 < G.mult x y) (ht : G.IsTriangle a b c) (hw : w ∉ G.verts)
    {P Q : Multigraph → Prop}
    (hQ_to_P : ∀ {A}, Q A → P A)
    (hQ_minor : ∀ {M}, IsMinor M (G.applyDeltaY a b c w ht) → Q M)
    (hP_iso : ∀ {A B}, GraphIso.Iso A B → P A → P B)
    (hP_sp : ∀ {A B}, SPStep A B → P B → P A)
    (hP_dy : ∀ {A B}, DeltaYStep A B → Q B → P A) :
    P (G.contractEdge x y hxy hmult) := by
  by_cases heqab : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · rcases heqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sim_deltaY_edgeContract_ab ht hw hQ_to_P hQ_minor hP_sp
    · apply hP_iso (iso_contractEdge_swap G x y hxy hmult).symm
      exact sim_deltaY_edgeContract_ab ht hw hQ_to_P hQ_minor hP_sp
  · by_cases heqbc : (x = b ∧ y = c) ∨ (x = c ∧ y = b)
    · rw [applyDeltaY_rot G a b c w ht] at hQ_minor
      rcases heqbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sim_deltaY_edgeContract_ab (isTriangle_rot ht) hw hQ_to_P hQ_minor hP_sp
      · apply hP_iso (iso_contractEdge_swap G x y hxy hmult).symm
        exact sim_deltaY_edgeContract_ab (isTriangle_rot ht) hw hQ_to_P hQ_minor hP_sp
    · by_cases heqca : (x = c ∧ y = a) ∨ (x = a ∧ y = c)
      · rw [applyDeltaY_rot G a b c w ht, applyDeltaY_rot G b c a w (isTriangle_rot ht)] at hQ_minor
        rcases heqca with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact sim_deltaY_edgeContract_ab (isTriangle_rot (isTriangle_rot ht)) hw hQ_to_P hQ_minor hP_sp
        · apply hP_iso (iso_contractEdge_swap G x y hxy hmult).symm
          exact sim_deltaY_edgeContract_ab (isTriangle_rot (isTriangle_rot ht)) hw hQ_to_P hQ_minor hP_sp
      · have hab_ne := ht.1; have hbc_ne := ht.2.1; have hca_ne := ht.2.2.1
        have hab := ht.2.2.2.1; have hbc := ht.2.2.2.2.1; have hca := ht.2.2.2.2.2
        let a' := if a = y then x else a
        let b' := if b = y then x else b
        let c' := if c = y then x else c
        have ha'b' : a' ≠ b' := by
          dsimp only [a', b']; by_cases hay : a = y <;> by_cases hby : b = y <;> simp [hay, hby]
          · omega
          · intro h; exact heqab (Or.inr ⟨h, hay.symm⟩)
          · intro h; exact heqab (Or.inl ⟨h.symm, hby.symm⟩)
          · exact hab_ne
        have hb'c' : b' ≠ c' := by
          dsimp only [b', c']; by_cases hby : b = y <;> by_cases hcy : c = y <;> simp [hby, hcy]
          · omega
          · intro h; exact heqbc (Or.inr ⟨h, hby.symm⟩)
          · intro h; exact heqbc (Or.inl ⟨h.symm, hcy.symm⟩)
          · exact hbc_ne
        have hc'a' : c' ≠ a' := by
          dsimp only [c', a']; by_cases hcy : c = y <;> by_cases hay : a = y <;> simp [hcy, hay]
          · omega
          · intro h; exact heqca (Or.inr ⟨h, hcy.symm⟩)
          · intro h; exact heqca (Or.inl ⟨h.symm, hay.symm⟩)
          · exact hca_ne
        have ht' : (G.contractEdge x y hxy hmult).IsTriangle a' b' c' := by
          refine ⟨ha'b', hb'c', hc'a', ?_, ?_, ?_⟩
          · simp only [contractEdge, a', b']
            by_cases hay : a = y <;> by_cases hby : b = y
            · omega
            · subst hay; have hbx : b ≠ x := fun h => heqab (Or.inr ⟨h.symm, rfl⟩)
              simp [hxy, hby, hbx]; omega
            · subst hby; have hax : a ≠ x := fun h => heqab (Or.inl ⟨h.symm, rfl⟩)
              simp [hxy, hay, hax]; omega
            · by_cases hax : a = x <;> by_cases hbx : b = x
              · omega
              · subst hax; simp [hxy, hby, hbx]; omega
              · subst hbx; simp [hxy, hay, hax]; omega
              · simp [hay, hby, hax, hbx, hab]
          · simp only [contractEdge, b', c']
            by_cases hby : b = y <;> by_cases hcy : c = y
            · omega
            · subst hby; have hcx : c ≠ x := fun h => heqbc (Or.inr ⟨h.symm, rfl⟩)
              simp [hxy, hcy, hcx]; omega
            · subst hcy; have hbx : b ≠ x := fun h => heqbc (Or.inl ⟨h.symm, rfl⟩)
              simp [hxy, hby, hbx]; omega
            · by_cases hbx : b = x <;> by_cases hcx : c = x
              · omega
              · subst hbx; simp [hxy, hcy, hcx]; omega
              · subst hcx; simp [hxy, hby, hbx]; omega
              · simp [hby, hcy, hbx, hcx, hbc]
          · simp only [contractEdge, c', a']
            by_cases hcy : c = y <;> by_cases hay : a = y
            · omega
            · subst hcy; have hax : a ≠ x := fun h => heqca (Or.inr ⟨h.symm, rfl⟩)
              simp [hxy, hay, hax]; omega
            · subst hay; have hcx : c ≠ x := fun h => heqca (Or.inl ⟨h.symm, rfl⟩)
              simp [hxy, hcy, hcx]; omega
            · by_cases hcx : c = x <;> by_cases hax : a = x
              · omega
              · subst hcx; simp [hxy, hay, hax]; omega
              · subst hax; simp [hxy, hcy, hcx]; omega
              · simp [hcy, hay, hcx, hax, hca]
        have hw' : w ∉ (G.contractEdge x y hxy hmult).verts := fun h => hw (mem_eraseSorted.mp h).1
        apply hP_dy (.deltaY (G.contractEdge x y hxy hmult) a' b' c' w ht' hw')
        have hG'_mult : 0 < (G.applyDeltaY a b c w ht).mult x y := by
          simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge]
          simp only [heqab, heqbc, heqca, ↓reduceIte, Nat.sub_zero]; omega
        rw [contractEdge_applyDeltaY_comm hxy hmult ht hw heqab heqbc heqca ht' hG'_mult]
        exact hQ_minor (.single (.edgeContract (G.applyDeltaY a b c w ht) x y hxy hG'_mult))

/-- Unified single-step simulation for `DeltaYStep` against any `IsMinorStep`. -/
private theorem sim_deltaYStep {H G G' : Multigraph} (hmin : IsMinorStep H G) (hdy : DeltaYStep G G')
    {P Q : Multigraph → Prop}
    (hQ_to_P : ∀ {A}, Q A → P A)
    (hQ_minor : ∀ {M}, IsMinor M G' → Q M)
    (hP_iso : ∀ {A B}, GraphIso.Iso A B → P A → P B)
    (hP_sp : ∀ {A B}, SPStep A B → P B → P A)
    (hP_dy : ∀ {A B}, DeltaYStep A B → Q B → P A) :
    P H := by
  cases hdy with
  | deltaY a b c z ht hz =>
    cases hmin with
    | isoVertexDelete _ w hwin hiso =>
      rcases deleteIso_deltaY G w a b c z hwin hiso ht hz with ⟨ht', hz', heq⟩
      apply hP_dy (.deltaY _ a b c z ht' hz')
      rw [heq]
      exact hQ_minor (.single (.isoVertexDelete _ w (mem_insertSorted.mpr (Or.inr hwin)) _))
    | edgeDelete _ x y hxy =>
      exact sim_deltaY_edgeDelete hxy ht hz hQ_to_P hQ_minor hP_dy
    | edgeContract _ x y hxy hmult =>
      exact sim_deltaY_edgeContract hxy hmult ht hz hQ_to_P hQ_minor hP_iso hP_sp hP_dy

/-! ### Edge-Count Monotonicity for `IsMinorStep` -/

private theorem numEdges_contractEdge_aux :
    ∀ (n : Nat) (G : Multigraph) (u v : Nat) (hne : u ≠ v) (huv : 0 < G.mult u v),
      G.numEdges = n → (G.contractEdge u v hne huv).numEdges + 1 = G.numEdges := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G u v hne huv hnum
    -- Check if there is any edge `{a, b}` other than `{u, v}`
    have hdec : (∃ a ∈ G.verts, ∃ b ∈ G.verts,
        0 < G.mult a b ∧ ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a))) ∨
        (∀ a b, ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a)) → G.mult a b = 0) := by
      by_cases hex : ∃ a ∈ G.verts, ∃ b ∈ G.verts,
          0 < G.mult a b ∧ ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a))
      · exact Or.inl hex
      · right
        intro a b hnab
        cases hm : G.mult a b with
        | zero => rfl
        | succ k =>
          have hpos : 0 < G.mult a b := by omega
          have ⟨ha, hb⟩ := G.supported a b hpos
          exact False.elim (hex ⟨a, ha, b, hb, hpos, hnab⟩)
    rcases hdec with ⟨a, ha, b, hb, hab, hnab⟩ | hall
    · let G' := G.deleteEdge a b
      have hG'_num : G'.numEdges + 1 = G.numEdges := numEdges_deleteEdge G a b hab
      have huv' : 0 < G'.mult u v := by
        simp only [G', deleteEdge]; simp [hnab, huv]
      have hadd := contractEdge_addEdge_of_ne G' u v a b hne huv' ha hb hnab
      have heqG : G'.addEdge a b ha hb = G := addEdge_deleteEdge G a b hab
      have huG : u ∈ G.verts := (G.supported u v huv).1
      have hcontr_eq : G.contractEdge u v hne huv =
          (G'.contractEdge u v hne huv').addEdge (if a = v then u else a) (if b = v then u else b)
            (by simp only [G', contractEdge, deleteEdge, mem_eraseSorted]; by_cases hav : a = v <;> simp [hav, hne, ha, huG])
            (by simp only [G', contractEdge, deleteEdge, mem_eraseSorted]; by_cases hbv : b = v <;> simp [hbv, hne, hb, huG]) := by
        calc G.contractEdge u v hne huv
            = (G'.addEdge a b ha hb).contractEdge u v hne (by simp only [addEdge]; omega) := by
                ext z <;> simp [heqG]
          _ = _ := hadd
      rw [hcontr_eq, numEdges_addEdge]
      have hih := ih G'.numEdges (by omega) G' u v hne huv' rfl
      omega
    · -- Only edges in `G` are between `u` and `v`!
      have hG_eq : G.numEdges = G.mult u v := by
        unfold numEdges
        have huG := (G.supported u v huv).1
        have hvG := (G.supported u v huv).2
        by_cases hle : u ≤ v
        · have hinner : ∀ x ∈ G.verts,
              (sumList G.verts fun y => if x ≤ y then G.mult x y else 0) =
              if x = u then G.mult u v else 0 := by
            intro x _
            by_cases hxu : x = u
            · subst hxu
              simp only [↓reduceIte]
              have hstep : (sumList G.verts fun y => if x ≤ y then G.mult x y else 0) =
                  sumList G.verts (fun y => if y = v then G.mult x v else 0) := by
                apply sumList_congr
                intro y _
                by_cases hyv : y = v
                · subst hyv; simp [hle]
                · have h0 : G.mult x y = 0 := hall x y (by omega)
                  simp [hyv, h0]
              rw [hstep, sumList_ite_eq G.sorted hvG]
            · simp only [hxu, ↓reduceIte]
              apply sumList_eq_zero_iff.mpr
              intro y _
              by_cases hxy : x ≤ y
              · have h0 : G.mult x y = 0 := hall x y (by omega)
                simp [hxy, h0]
              · simp [hxy]
          rw [sumList_congr hinner, sumList_ite_eq G.sorted huG]
        · have hle' : v ≤ u := by omega
          have hinner : ∀ x ∈ G.verts,
              (sumList G.verts fun y => if x ≤ y then G.mult x y else 0) =
              if x = v then G.mult u v else 0 := by
            intro x _
            by_cases hxv : x = v
            · subst hxv
              simp only [↓reduceIte]
              have hstep : (sumList G.verts fun y => if x ≤ y then G.mult x y else 0) =
                  sumList G.verts (fun y => if y = u then G.mult u x else 0) := by
                apply sumList_congr
                intro y _
                by_cases hyu : y = u
                · subst hyu; simp [hle', G.symm]
                · have h0 : G.mult x y = 0 := hall x y (by omega)
                  simp [hyu, h0]
              rw [hstep, sumList_ite_eq G.sorted huG]
            · simp only [hxv, ↓reduceIte]
              apply sumList_eq_zero_iff.mpr
              intro y _
              by_cases hxy : x ≤ y
              · have h0 : G.mult x y = 0 := hall x y (by omega)
                simp [hxy, h0]
              · simp [hxy]
          rw [sumList_congr hinner, sumList_ite_eq G.sorted hvG]
      have hC_eq : (G.contractEdge u v hne huv).numEdges = G.mult u v - 1 := by
        unfold numEdges
        have huC : u ∈ (G.contractEdge u v hne huv).verts :=
          mem_eraseSorted.mpr ⟨(G.supported u v huv).1, hne⟩
        have hinner : ∀ x ∈ (G.contractEdge u v hne huv).verts,
            (sumList (G.contractEdge u v hne huv).verts fun y =>
              if x ≤ y then (G.contractEdge u v hne huv).mult x y else 0) =
            if x = u then G.mult u v - 1 else 0 := by
          intro x hx
          have hxv : x ≠ v := (mem_eraseSorted.mp hx).2
          by_cases hxu : x = u
          · subst hxu
            simp only [↓reduceIte]
            have hstep : (sumList (G.contractEdge x v hne huv).verts fun y =>
                if x ≤ y then (G.contractEdge x v hne huv).mult x y else 0) =
                sumList (G.contractEdge x v hne huv).verts (fun y => if y = x then G.mult x v - 1 else 0) := by
              apply sumList_congr
              intro y hy
              have hyv : y ≠ v := (mem_eraseSorted.mp hy).2
              by_cases hyx : y = x
              · subst hyx
                have hxx : G.mult y y = 0 := hall y y (by omega)
                have hvv : G.mult v v = 0 := hall v v (by omega)
                simp [contractEdge, hne, hxx, hvv]
              · have hxy0 : G.mult x y = 0 := hall x y (by omega)
                have hvy0 : G.mult v y = 0 := hall v y (by omega)
                simp [contractEdge, hne, hyv, hyx, hxy0, hvy0]
            rw [hstep, sumList_ite_eq (G.contractEdge x v hne huv).sorted huC]
          · simp only [hxu, ↓reduceIte]
            apply sumList_eq_zero_iff.mpr
            intro y hy
            have hyv : y ≠ v := (mem_eraseSorted.mp hy).2
            by_cases hxy : x ≤ y
            · simp only [hxy, ↓reduceIte, contractEdge, hxv, hyv, or_self, hxu, false_and]
              by_cases hyu : y = u
              · subst hyu
                have h1 : G.mult x y = 0 := hall x y (by omega)
                have h2 : G.mult x v = 0 := hall x v (by omega)
                simp [h1, h2]
              · have h1 : G.mult x y = 0 := hall x y (by omega)
                simp [hyu, h1]
            · simp [hxy]
        rw [sumList_congr hinner, sumList_ite_eq (G.contractEdge u v hne huv).sorted huC]
      omega

theorem numEdges_contractEdge (G : Multigraph) (u v : Nat) (hne : u ≠ v) (huv : 0 < G.mult u v) :
    (G.contractEdge u v hne huv).numEdges + 1 = G.numEdges :=
  numEdges_contractEdge_aux G.numEdges G u v hne huv rfl

theorem isMinorStep_numEdges_le {H G : Multigraph} (h : IsMinorStep H G) :
    H.numEdges ≤ G.numEdges := by
  cases h with
  | isoVertexDelete _ v hv hiso =>
    rw [numEdges_deleteIsoVertex _ v hv hiso]; exact Nat.le_refl _
  | edgeDelete _ u v huv =>
    have := numEdges_deleteEdge _ u v huv; omega
  | edgeContract _ u v hne huv =>
    have := numEdges_contractEdge _ u v hne huv; omega

theorem isMinor_numEdges_le {H G : Multigraph} (h : IsMinor H G) :
    H.numEdges ≤ G.numEdges := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hs _ ih => exact Nat.le_trans (isMinorStep_numEdges_le hs) ih

/-! ### Theorem 1: Quantitative Minor-Monotonicity & Exact Optimality of Greedy SP -/

private theorem canReduceIn_of_isMinor_aux :
    ∀ (k m : Nat) (G : Multigraph), G.numEdges ≤ m →
      ∀ (H : Multigraph), IsMinor H G → CanReduceIn G k → CanReduceIn H k := by
  intro k
  induction k with
  | zero =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      have hstep : ∀ {M H : Multigraph}, M.numEdges ≤ m → IsMinorStep H M →
          CanReduceIn M 0 → CanReduceIn H 0 := by
        intro M H hMle hms hM
        cases hM with
        | done h0 => exact .done (isMinorStep_numEdges_zero hms h0)
        | @sp _ M' _ hsp hM' =>
          have hlt : M'.numEdges < m := by have := spStep_numEdges hsp; omega
          exact sim_spStep (P := fun X => CanReduceIn X 0) hms hsp
            (fun hm' => ihm M'.numEdges hlt M' (Nat.le_refl _) _ hm' hM')
            canReduceIn_of_iso
            (fun hz hA => canReduceIn_addIso hz hA)
            (fun hsp' hB => .sp hsp' hB)
      intro G hGle H hm hG
      induction hm with
      | refl _ => exact hG
      | step hms hm2 ih2 =>
        exact hstep (Nat.le_trans (isMinor_numEdges_le hm2) hGle) hms (ih2 hGle hG)
  | succ k ihk =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      have hstep : ∀ {M H : Multigraph}, M.numEdges ≤ m → IsMinorStep H M →
          CanReduceIn M (k + 1) → CanReduceIn H (k + 1) := by
        intro M H hMle hms hM
        cases hM with
        | done h0 => exact .done (isMinorStep_numEdges_zero hms h0)
        | @sp _ M' _ hsp hM' =>
          have hlt : M'.numEdges < m := by have := spStep_numEdges hsp; omega
          exact sim_spStep (P := fun X => CanReduceIn X (k + 1)) hms hsp
            (fun hm' => ihm M'.numEdges hlt M' (Nat.le_refl _) _ hm' hM')
            canReduceIn_of_iso
            (fun hz hA => canReduceIn_addIso hz hA)
            (fun hsp' hB => .sp hsp' hB)
        | @yd _ M' _ hyd hM' =>
          cases hyd with
          | yDelta hyd =>
            exact sim_yDeltaStep (P := fun X => CanReduceIn X (k + 1)) (Q := fun X => CanReduceIn X k) hms hyd
              (fun hA => canReduceIn_mono hA (Nat.le_succ k))
              (fun hm' => ihk M'.numEdges M' (Nat.le_refl _) _ hm' hM')
              canReduceIn_of_iso
              (fun hsp' hB => .sp hsp' hB)
              (fun hyd' hB => .yd (.yDelta hyd') hB)
          | deltaY hdy =>
            exact sim_deltaYStep (P := fun X => CanReduceIn X (k + 1)) (Q := fun X => CanReduceIn X k) hms hdy
              (fun hA => canReduceIn_mono hA (Nat.le_succ k))
              (fun hm' => ihk M'.numEdges M' (Nat.le_refl _) _ hm' hM')
              canReduceIn_of_iso
              (fun hsp' hB => .sp hsp' hB)
              (fun hdy' hB => .yd (.deltaY hdy') hB)
      intro G hGle H hm hG
      induction hm with
      | refl _ => exact hG
      | step hms hm2 ih2 =>
        exact hstep (Nat.le_trans (isMinor_numEdges_le hm2) hGle) hms (ih2 hGle hG)

/-- **Theorem 1a (Quantitative Minor-Monotonicity for Y-Δ / Δ-Y + SP)**:
If `H` is a minor of `G` and `G` can be reduced with at most `k` Y-Δ/Δ-Y moves,
then `H` can also be reduced with at most `k` Y-Δ/Δ-Y moves. -/
theorem canReduceIn_of_isMinor {H G : Multigraph} {k : Nat}
    (hm : IsMinor H G) (h : CanReduceIn G k) : CanReduceIn H k :=
  canReduceIn_of_isMinor_aux k G.numEdges G (Nat.le_refl _) H hm h

private theorem canReducePureYDIn_of_isMinor_aux :
    ∀ (k m : Nat) (G : Multigraph), G.numEdges ≤ m →
      ∀ (H : Multigraph), IsMinor H G → CanReducePureYDIn G k → CanReducePureYDIn H k := by
  intro k
  induction k with
  | zero =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      have hstep : ∀ {M H : Multigraph}, M.numEdges ≤ m → IsMinorStep H M →
          CanReducePureYDIn M 0 → CanReducePureYDIn H 0 := by
        intro M H hMle hms hM
        cases hM with
        | done h0 => exact .done (isMinorStep_numEdges_zero hms h0)
        | @sp _ M' _ hsp hM' =>
          have hlt : M'.numEdges < m := by have := spStep_numEdges hsp; omega
          exact sim_spStep (P := fun X => CanReducePureYDIn X 0) hms hsp
            (fun hm' => ihm M'.numEdges hlt M' (Nat.le_refl _) _ hm' hM')
            canReducePureYDIn_of_iso
            (fun hz hA => canReducePureYDIn_addIso hz hA)
            (fun hsp' hB => .sp hsp' hB)
      intro G hGle H hm hG
      induction hm with
      | refl _ => exact hG
      | step hms hm2 ih2 =>
        exact hstep (Nat.le_trans (isMinor_numEdges_le hm2) hGle) hms (ih2 hGle hG)
  | succ k ihk =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      have hstep : ∀ {M H : Multigraph}, M.numEdges ≤ m → IsMinorStep H M →
          CanReducePureYDIn M (k + 1) → CanReducePureYDIn H (k + 1) := by
        intro M H hMle hms hM
        cases hM with
        | done h0 => exact .done (isMinorStep_numEdges_zero hms h0)
        | @sp _ M' _ hsp hM' =>
          have hlt : M'.numEdges < m := by have := spStep_numEdges hsp; omega
          exact sim_spStep (P := fun X => CanReducePureYDIn X (k + 1)) hms hsp
            (fun hm' => ihm M'.numEdges hlt M' (Nat.le_refl _) _ hm' hM')
            canReducePureYDIn_of_iso
            (fun hz hA => canReducePureYDIn_addIso hz hA)
            (fun hsp' hB => .sp hsp' hB)
        | @yd _ M' _ hyd hM' =>
          exact sim_yDeltaStep (P := fun X => CanReducePureYDIn X (k + 1)) (Q := fun X => CanReducePureYDIn X k) hms hyd
            (fun hA => canReducePureYDIn_mono hA (Nat.le_succ k))
            (fun hm' => ihk M'.numEdges M' (Nat.le_refl _) _ hm' hM')
            canReducePureYDIn_of_iso
            (fun hsp' hB => .sp hsp' hB)
            (fun hyd' hB => .yd hyd' hB)
      intro G hGle H hm hG
      induction hm with
      | refl _ => exact hG
      | step hms hm2 ih2 =>
        exact hstep (Nat.le_trans (isMinor_numEdges_le hm2) hGle) hms (ih2 hGle hG)

/-- **Theorem 1b (Quantitative Minor-Monotonicity for Pure Y-Δ + SP)**:
If `H` is a minor of `G` and `G` can be reduced with at most `k` pure Y-Δ moves,
then `H` can also be reduced with at most `k` pure Y-Δ moves. -/
theorem canReducePureYDIn_of_isMinor {H G : Multigraph} {k : Nat}
    (hm : IsMinor H G) (h : CanReducePureYDIn G k) : CanReducePureYDIn H k :=
  canReducePureYDIn_of_isMinor_aux k G.numEdges G (Nat.le_refl _) H hm h

/-- **Theorem 1c (Exact Optimality of Greedy SP Reduction)**:
Every SP reduction step preserves the exact minimum number of Y-Δ / Δ-Y moves;
delaying an SP move can NEVER save a single move! -/
theorem sp_step_preserves_opt {G G' : Multigraph} {k : Nat} (hsp : SPStep G G') :
    CanReduceIn G k ↔ CanReduceIn G' k :=
  ⟨fun h => canReduceIn_of_isMinor (.single (spStep_isMinorStep hsp)) h,
   fun h => .sp hsp h⟩

/-- **Theorem 1d (Exact Optimality of Greedy SP for Pure Y-Δ)**:
Every SP reduction step preserves the exact minimum number of pure Y-Δ moves. -/
theorem sp_step_preserves_pureYD_opt {G G' : Multigraph} {k : Nat} (hsp : SPStep G G') :
    CanReducePureYDIn G k ↔ CanReducePureYDIn G' k :=
  ⟨fun h => canReducePureYDIn_of_isMinor (.single (spStep_isMinorStep hsp)) h,
   fun h => .sp hsp h⟩

/-! ### Section 6: SP-Reduced Obstructions, Subgraphs, and K₄ -/

/-- A multigraph is simple if it has no loops and no parallel edges. -/
def Multigraph.IsSimple (G : Multigraph) : Prop :=
  (∀ u, G.mult u u = 0) ∧ (∀ u v, G.mult u v ≤ 1)

/-- A multigraph is SP-reduced if it is simple, has minimum degree ≥ 3, and has at least 1 edge. -/
def Multigraph.IsSPReduced (G : Multigraph) : Prop :=
  G.IsSimple ∧ (∀ v ∈ G.verts, 3 ≤ G.deg v) ∧ 0 < G.numEdges

private theorem sumList_ge_of_mem {l : List Nat} {f : Nat → Nat} {x : Nat} (hx : x ∈ l) :
    f x ≤ sumList l f := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [sumList_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have := ih hx'; omega

private theorem sumList_ge_sum3 {l : List Nat} (hl : l.Pairwise (· < ·)) {f : Nat → Nat}
    {a b c : Nat} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    f a + f b + f c ≤ sumList l f := by
  have h1 := sumList_eraseSorted hl ha f
  have hb1 : b ∈ eraseSorted a l := mem_eraseSorted.mpr ⟨hb, hab.symm⟩
  have hc1 : c ∈ eraseSorted a l := mem_eraseSorted.mpr ⟨hc, hca⟩
  have h2 := sumList_eraseSorted (pairwise_eraseSorted hl) hb1 f
  have hc2 : c ∈ eraseSorted b (eraseSorted a l) := mem_eraseSorted.mpr ⟨hc1, hbc.symm⟩
  have h3 := sumList_ge_of_mem (f := f) hc2
  omega

private theorem sumList_ge_sum4 {l : List Nat} (hl : l.Pairwise (· < ·)) {f : Nat → Nat}
    {a b c d : Nat} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hd : d ∈ l)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    f a + f b + f c + f d ≤ sumList l f := by
  have h1 := sumList_eraseSorted hl ha f
  have hb1 : b ∈ eraseSorted a l := mem_eraseSorted.mpr ⟨hb, hab.symm⟩
  have hc1 : c ∈ eraseSorted a l := mem_eraseSorted.mpr ⟨hc, hac.symm⟩
  have hd1 : d ∈ eraseSorted a l := mem_eraseSorted.mpr ⟨hd, had.symm⟩
  have h2 := sumList_ge_sum3 (pairwise_eraseSorted hl) (f := f) hb1 hc1 hd1 hbc hcd hbd.symm
  omega

theorem deg_ge_3_of_nbrs {G : Multigraph} {v a b c : Nat}
    (hav : a ≠ v) (hbv : b ≠ v) (hcv : c ≠ v)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hva : 0 < G.mult v a) (hvb : 0 < G.mult v b) (hvc : 0 < G.mult v c) :
    3 ≤ G.deg v := by
  unfold deg
  have ha := (G.supported v a hva).2
  have hb := (G.supported v b hvb).2
  have hc := (G.supported v c hvc).2
  have h := sumList_ge_sum3 G.sorted (f := fun u => if u = v then 2 * G.mult v v else G.mult v u)
    ha hb hc hab hbc hca
  simp [hav, hbv, hcv] at h
  omega

theorem deg_ge_4_of_nbrs {G : Multigraph} {v a b c d : Nat}
    (hav : a ≠ v) (hbv : b ≠ v) (hcv : c ≠ v) (hdv : d ≠ v)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hva : 0 < G.mult v a) (hvb : 0 < G.mult v b) (hvc : 0 < G.mult v c) (hvd : 0 < G.mult v d) :
    4 ≤ G.deg v := by
  unfold deg
  have ha := (G.supported v a hva).2
  have hb := (G.supported v b hvb).2
  have hc := (G.supported v c hvc).2
  have hd := (G.supported v d hvd).2
  have h := sumList_ge_sum4 G.sorted (f := fun u => if u = v then 2 * G.mult v v else G.mult v u)
    ha hb hc hd hab hac had hbc hbd hcd
  simp [hav, hbv, hcv, hdv] at h
  omega

theorem deg_of_isLeaf {G : Multigraph} {v a : Nat} (hl : G.IsLeaf v a) : G.deg v = 1 := by
  unfold deg
  have hva := hl.2.2.1
  have ha : a ∈ G.verts := (G.supported v a (by omega)).2
  have hstep : (sumList G.verts fun u => if u = v then 2 * G.mult v v else G.mult v u) =
      sumList G.verts (fun u => if u = a then 1 else 0) := by
    apply sumList_congr
    intro u _
    by_cases hua : u = a
    · subst hua; simp [hl.2.1, hva]
    · by_cases huv : u = v
      · subst huv; have := hl.2.2.2 u hua; simp [hua, this]
      · have := hl.2.2.2 u hua; simp [hua, huv, this]
  rw [hstep, sumList_ite_eq G.sorted ha]

theorem deg_of_isSeries {G : Multigraph} {v a b : Nat} (hs : G.IsSeries v a b) : G.deg v = 2 := by
  unfold deg
  have hva := hs.2.2.2.2.1
  have hvb := hs.2.2.2.2.2.1
  have ha : a ∈ G.verts := (G.supported v a (by omega)).2
  have hb : b ∈ G.verts := (G.supported v b (by omega)).2
  have hstep : (sumList G.verts fun u => if u = v then 2 * G.mult v v else G.mult v u) =
      sumList G.verts (fun u => (if u = a then 1 else 0) + (if u = b then 1 else 0)) := by
    apply sumList_congr
    intro u _
    by_cases hua : u = a
    · subst hua; simp [hs.2.1, hs.2.2.2.1, hva]
    · by_cases hub : u = b
      · subst hub; simp [hs.2.2.1, hs.2.2.2.1.symm, hvb]
      · by_cases huv : u = v
        · subst huv; have := hs.2.2.2.2.2.2 u hua hub; simp [hua, hub, this]
        · have := hs.2.2.2.2.2.2 u hua hub; simp [hua, hub, huv, this]
  rw [hstep, sumList_add, sumList_ite_eq G.sorted ha, sumList_ite_eq G.sorted hb]

theorem deg_of_isWye {G : Multigraph} {v a b c : Nat} (hw : G.IsWye v a b c) : G.deg v = 3 := by
  unfold deg
  have hva := hw.2.2.2.2.2.2.2.1
  have hvb := hw.2.2.2.2.2.2.2.2.1
  have hvc := hw.2.2.2.2.2.2.2.2.2.1
  have ha : a ∈ G.verts := (G.supported v a (by omega)).2
  have hb : b ∈ G.verts := (G.supported v b (by omega)).2
  have hc : c ∈ G.verts := (G.supported v c (by omega)).2
  have hstep : (sumList G.verts fun u => if u = v then 2 * G.mult v v else G.mult v u) =
      sumList G.verts (fun u => ((if u = a then 1 else 0) + (if u = b then 1 else 0)) + (if u = c then 1 else 0)) := by
    apply sumList_congr
    intro u _
    by_cases hua : u = a
    · subst hua; simp [hw.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.2.1.symm, hva]
    · by_cases hub : u = b
      · subst hub; simp [hw.2.2.1, hw.2.2.2.2.1.symm, hw.2.2.2.2.2.1, hvb]
      · by_cases huc : u = c
        · subst huc; simp [hw.2.2.2.1, hw.2.2.2.2.2.1.symm, hw.2.2.2.2.2.2.1, hvc]
        · by_cases huv : u = v
          · subst huv; have := hw.2.2.2.2.2.2.2.2.2.2 u hua hub huc; simp [hua, hub, huc, this]
          · have := hw.2.2.2.2.2.2.2.2.2.2 u hua hub huc; simp [hua, hub, huc, huv, this]
  rw [hstep, sumList_add, sumList_add,
      sumList_ite_eq G.sorted ha, sumList_ite_eq G.sorted hb, sumList_ite_eq G.sorted hc]

theorem not_spStep_of_spReduced {G G' : Multigraph} (hr : G.IsSPReduced) (hsp : SPStep G G') :
    False := by
  cases hsp with
  | loopDel u hu =>
    have := hr.1.1 u; omega
  | parallelMerge u v _ huv =>
    have := hr.1.2 u v; omega
  | leafDel v a hl =>
    have h1 := deg_of_isLeaf hl
    have h2 := hr.2.1 v hl.1
    omega
  | series v a b hs =>
    have h1 := deg_of_isSeries hs
    have h2 := hr.2.1 v hs.1
    omega

theorem not_canReduceIn_zero_of_spReduced {G : Multigraph} (hr : G.IsSPReduced) :
    ¬ CanReduceIn G 0 := by
  intro h
  cases h with
  | done h0 => have := hr.2.2; omega
  | sp hsp _ => exact not_spStep_of_spReduced hr hsp

theorem not_canReducePureYDIn_zero_of_spReduced {G : Multigraph} (hr : G.IsSPReduced) :
    ¬ CanReducePureYDIn G 0 := by
  intro h
  cases h with
  | done h0 => have := hr.2.2; omega
  | sp hsp _ => exact not_spStep_of_spReduced hr hsp

theorem ydStep_of_spReduced_canReduceIn_succ {G : Multigraph} {k : Nat}
    (hr : G.IsSPReduced) (h : CanReduceIn G (k + 1)) :
    ∃ G', YDStep G G' ∧ CanReduceIn G' k := by
  cases h with
  | done h0 => have := hr.2.2; omega
  | sp hsp _ => exact False.elim (not_spStep_of_spReduced hr hsp)
  | yd hyd h' => exact ⟨_, hyd, h'⟩

theorem yDeltaStep_of_spReduced_canReducePureYDIn_succ {G : Multigraph} {k : Nat}
    (hr : G.IsSPReduced) (h : CanReducePureYDIn G (k + 1)) :
    ∃ G', YDeltaStep G G' ∧ CanReducePureYDIn G' k := by
  cases h with
  | done h0 => have := hr.2.2; omega
  | sp hsp _ => exact False.elim (not_spStep_of_spReduced hr hsp)
  | yd hyd h' => exact ⟨_, hyd, h'⟩

theorem numEdges_pos_of_mult_pos {G : Multigraph} {u v : Nat} (h : 0 < G.mult u v) :
    0 < G.numEdges := by
  cases hne : G.numEdges with
  | zero =>
    have := (numEdges_eq_zero_iff G).mp hne u v
    omega
  | succ _ => omega

/-- Subgraph relation: `H` is a subgraph of `G`. -/
def IsSubgraph (H G : Multigraph) : Prop :=
  (∀ v ∈ H.verts, v ∈ G.verts) ∧ (∀ u v, H.mult u v ≤ G.mult u v)

private theorem length_eraseSorted_lt {l : List Nat} {v : Nat} (hv : v ∈ l) :
    (eraseSorted v l).length < l.length := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    simp only [eraseSorted, List.filter_cons]
    rcases List.mem_cons.mp hv with rfl | hv'
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have := List.length_filter_le (fun x => x != v) t
      simp only [List.length_cons]; omega
    · have hlt := ih hv'
      unfold eraseSorted at hlt
      split <;> simp only [List.length_cons] <;> omega

private theorem isMinor_of_isSubgraph_sameMult :
    ∀ (n : Nat) (H G : Multigraph), G.verts.length = n →
      (∀ v ∈ H.verts, v ∈ G.verts) → (∀ u v, H.mult u v = G.mult u v) → IsMinor H G := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H G hlen hsub hmult
    by_cases hex : ∃ v ∈ G.verts, v ∉ H.verts
    · rcases hex with ⟨v, hvG, hvH⟩
      have hiso : ∀ x, G.mult v x = 0 := by
        intro x; rw [← hmult v x]; exact H.mult_eq_zero_of_not_mem_left hvH
      let G' := G.deleteIsoVertex v hiso
      have hlen' : G'.verts.length < n := by
        have h1 := length_eraseSorted_lt hvG
        change (eraseSorted v G.verts).length < n
        omega
      have hsub' : ∀ x ∈ H.verts, x ∈ G'.verts := fun x hx =>
        mem_eraseSorted.mpr ⟨hsub x hx, fun h => hvH (h ▸ hx)⟩
      exact .trans (ih G'.verts.length hlen' H G' rfl hsub' hmult)
        (.single (.isoVertexDelete G v hvG hiso))
    · have heq : H = G := by
        ext v
        · constructor
          · exact hsub v
          · intro hvG
            by_cases hvH : v ∈ H.verts
            · exact hvH
            · exact False.elim (hex ⟨v, hvG, hvH⟩)
        · exact hmult v _
      rw [heq]; exact .refl G

private theorem isMinor_of_isSubgraph_aux :
    ∀ (n : Nat) (H G : Multigraph), G.numEdges = n → IsSubgraph H G → IsMinor H G := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H G hnum hsub
    by_cases hex : ∃ u ∈ G.verts, ∃ v ∈ G.verts, H.mult u v < G.mult u v
    · rcases hex with ⟨u, _, v, _, hlt⟩
      have hpos : 0 < G.mult u v := by omega
      let G' := G.deleteEdge u v
      have hnum' : G'.numEdges < n := by
        have := numEdges_deleteEdge G u v hpos
        change (G.deleteEdge u v).numEdges < n
        omega
      have hsub' : IsSubgraph H G' := by
        refine ⟨hsub.1, fun x y => ?_⟩
        simp only [G', deleteEdge]
        by_cases h1 : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
        · simp only [h1, ↓reduceIte]
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · rw [H.symm, G.symm]; omega
        · have := hsub.2 x y; simp [h1, this]
      exact .trans (ih G'.numEdges hnum' H G' rfl hsub') (.single (.edgeDelete G u v hpos))
    · apply isMinor_of_isSubgraph_sameMult G.verts.length H G rfl hsub.1
      intro u v
      have hle := hsub.2 u v
      by_cases hlt : H.mult u v < G.mult u v
      · have ⟨hu, hv⟩ := G.supported u v (by omega)
        exact False.elim (hex ⟨u, hu, v, hv, hlt⟩)
      · omega

theorem isMinor_of_isSubgraph {H G : Multigraph} (h : IsSubgraph H G) : IsMinor H G :=
  isMinor_of_isSubgraph_aux G.numEdges H G rfl h

/-- Complete graph `K₄` on 4 distinct vertices `v₀, v₁, v₂, v₃`. -/
def k4On (v₀ v₁ v₂ v₃ : Nat) : Multigraph where
  verts := insertSorted v₀ (insertSorted v₁ (insertSorted v₂ [v₃]))
  sorted := pairwise_insertSorted (pairwise_insertSorted (pairwise_insertSorted (List.pairwise_singleton _ _)))
  mult x y :=
    if (x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃) ∧ (y = v₀ ∨ y = v₁ ∨ y = v₂ ∨ y = v₃) ∧ x ≠ y
    then 1 else 0
  symm x y := by
    by_cases h : (x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃) ∧ (y = v₀ ∨ y = v₁ ∨ y = v₂ ∨ y = v₃) ∧ x ≠ y
    · have h' : (y = v₀ ∨ y = v₁ ∨ y = v₂ ∨ y = v₃) ∧ (x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃) ∧ y ≠ x :=
        ⟨h.2.1, h.1, h.2.2.symm⟩
      simp [h, h']
    · have h' : ¬((y = v₀ ∨ y = v₁ ∨ y = v₂ ∨ y = v₃) ∧ (x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃) ∧ y ≠ x) :=
        fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩
      simp [h, h']
  supported x y hpos := by
    split at hpos
    · rename_i h
      simp only [mem_insertSorted, List.mem_singleton]
      exact ⟨h.1, h.2.1⟩
    · omega

theorem k4On_isSPReduced {v₀ v₁ v₂ v₃ : Nat}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    (k4On v₀ v₁ v₂ v₃).IsSPReduced := by
  refine ⟨⟨fun u => by simp [k4On], fun u v => by simp only [k4On]; split <;> omega⟩, ?_, ?_⟩
  · intro v hv
    simp only [k4On, mem_insertSorted, List.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact deg_ge_3_of_nbrs h01.symm h02.symm h03.symm h12 h23 h13.symm
        (by simp [k4On, h01]) (by simp [k4On, h02]) (by simp [k4On, h03])
    · exact deg_ge_3_of_nbrs h01 h12.symm h13.symm h02 h23 h03.symm
        (by simp [k4On, h01.symm]) (by simp [k4On, h12]) (by simp [k4On, h13])
    · exact deg_ge_3_of_nbrs h02 h12 h23.symm h01 h13 h03.symm
        (by simp [k4On, h02.symm]) (by simp [k4On, h12.symm]) (by simp [k4On, h23])
    · exact deg_ge_3_of_nbrs h03 h13 h23 h01 h12 h02.symm
        (by simp [k4On, h03.symm]) (by simp [k4On, h13.symm]) (by simp [k4On, h23.symm])
  · exact numEdges_pos_of_mult_pos (u := v₀) (v := v₁) (by simp [k4On, h01])

/-- Any multigraph containing a 4-clique cannot reduce with 0 Y-Δ/Δ-Y moves. -/
theorem not_canReduceIn_zero_of_clique4 {G : Multigraph} {v₀ v₁ v₂ v₃ : Nat}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (e01 : 0 < G.mult v₀ v₁) (e02 : 0 < G.mult v₀ v₂) (e03 : 0 < G.mult v₀ v₃)
    (e12 : 0 < G.mult v₁ v₂) (e13 : 0 < G.mult v₁ v₃) (e23 : 0 < G.mult v₂ v₃) :
    ¬ CanReduceIn G 0 := by
  intro h
  have hsub : IsSubgraph (k4On v₀ v₁ v₂ v₃) G := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [k4On, mem_insertSorted, List.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (G.supported x v₁ e01).1
      · exact (G.supported v₀ x e01).2
      · exact (G.supported v₀ x e02).2
      · exact (G.supported v₀ x e03).2
    · intro x y
      simp only [k4On]
      split
      · rename_i hc
        rcases hc with ⟨hx, hy, hxy⟩
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        · exact False.elim (hxy rfl)
        · omega
        · omega
        · omega
        · rw [G.symm]; omega
        · exact False.elim (hxy rfl)
        · omega
        · omega
        · rw [G.symm]; omega
        · rw [G.symm]; omega
        · exact False.elim (hxy rfl)
        · omega
        · rw [G.symm]; omega
        · rw [G.symm]; omega
        · rw [G.symm]; omega
        · exact False.elim (hxy rfl)
      · omega
  exact not_canReduceIn_zero_of_spReduced (k4On_isSPReduced h01 h02 h03 h12 h13 h23)
    (canReduceIn_of_isMinor (isMinor_of_isSubgraph hsub) h)

/-- `K₄` reduces to an edgeless graph (`K₁`) using 1 pure Y-Δ move + SP moves. -/
theorem k4On_canReducePureYDIn_1 {v₀ v₁ v₂ v₃ : Nat}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    CanReducePureYDIn (k4On v₀ v₁ v₂ v₃) 1 := by
  let G0 := k4On v₀ v₁ v₂ v₃
  have hw : G0.IsWye v₀ v₁ v₂ v₃ := by
    refine ⟨by simp [G0, k4On, mem_insertSorted], h01.symm, h02.symm, h03.symm, h12, h23, h13.symm,
      by simp [G0, k4On, h01], by simp [G0, k4On, h02], by simp [G0, k4On, h03], ?_⟩
    intro z hz1 hz2 hz3
    by_cases hz0 : z = v₀
    · subst hz0; simp [G0, k4On]
    · simp [G0, k4On, hz0, hz1, hz2, hz3]
  apply CanReducePureYDIn.yd (.yDelta G0 v₀ v₁ v₂ v₃ hw)
  let G1 := G0.applyYDelta v₀ v₁ v₂ v₃ hw
  have h12_2 : 2 ≤ G1.mult v₁ v₂ := by
    simp [G1, G0, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, k4On,
      h01.symm, h02.symm, h12, h13, h23]
  apply CanReducePureYDIn.sp (.parallelMerge G1 v₁ v₂ h12 h12_2)
  let G2 := G1.deleteEdge v₁ v₂
  have h23_2 : 2 ≤ G2.mult v₂ v₃ := by
    simp [G2, G1, G0, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, k4On,
      h02.symm, h03.symm, h12.symm, h23, h13.symm]
  apply CanReducePureYDIn.sp (.parallelMerge G2 v₂ v₃ h23 h23_2)
  let G3 := G2.deleteEdge v₂ v₃
  have h31_2 : 2 ≤ G3.mult v₃ v₁ := by
    simp [G3, G2, G1, G0, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, k4On,
      h01.symm, h03.symm, h12, h23.symm, h13.symm]
  apply CanReducePureYDIn.sp (.parallelMerge G3 v₃ v₁ h13.symm h31_2)
  let G4 := G3.deleteEdge v₃ v₁
  have hs : G4.IsSeries v₁ v₂ v₃ := by
    refine ⟨by simp [G4, G3, G2, G1, G0, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, k4On,
      mem_eraseSorted, mem_insertSorted, h01.symm], h12.symm, h13.symm, h23, ?_, ?_, ?_⟩
    · simp [G4, G3, G2, G1, G0, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, k4On,
        h01.symm, h02.symm, h12, h23, h13]
    · simp [G4, G3, G2, G1, G0, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, k4On,
        h01.symm, h03.symm, h12, h23.symm, h13, h13.symm]
    · intro z hz2 hz3
      by_cases hz0 : z = v₀
      · subst hz0; simp [G4, G3, G2, G1, G0, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, k4On,
          h01.symm, hz2, hz3]
      · by_cases hz1 : z = v₁
        · subst hz1; simp [G4, G3, G2, G1, G0, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, k4On,
            h01.symm, h12, h13]
        · simp [G4, G3, G2, G1, G0, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, k4On,
            hz0, hz1, hz2, hz3, h01.symm]
  apply CanReducePureYDIn.sp (.series G4 v₁ v₂ v₃ hs)
  let G5 := G4.applySeries v₁ v₂ v₃ hs
  have h23_2' : 2 ≤ G5.mult v₂ v₃ := by
    simp [G5, G4, G3, G2, G1, G0, applySeries, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, k4On,
      h02.symm, h03.symm, h12.symm, h13.symm, h23]
  apply CanReducePureYDIn.sp (.parallelMerge G5 v₂ v₃ h23 h23_2')
  let G6 := G5.deleteEdge v₂ v₃
  have hl : G6.IsLeaf v₂ v₃ := by
    refine ⟨by simp [G6, G5, G4, G3, G2, G1, G0, applySeries, applyYDelta, addEdge, deleteIsoVertex,
      deleteEdge, k4On, mem_eraseSorted, mem_insertSorted, h02.symm, h12.symm], h23.symm, ?_, ?_⟩
    · simp [G6, G5, G4, G3, G2, G1, G0, applySeries, applyYDelta, addEdge, deleteIsoVertex,
        deleteEdge, k4On, h02.symm, h03.symm, h12.symm, h13.symm, h23]
    · intro z hz3
      by_cases hz0 : z = v₀
      · subst hz0; simp [G6, G5, G4, G3, G2, G1, G0, applySeries, applyYDelta, addEdge,
          deleteIsoVertex, deleteEdge, k4On, h01, h02.symm, h12.symm, h23, hz3]
      · by_cases hz1 : z = v₁
        · subst hz1; simp [G6, G5, G4, G3, G2, G1, G0, applySeries, applyYDelta, addEdge,
            deleteIsoVertex, deleteEdge, k4On, h01.symm, h02.symm, h12.symm, h23, hz3]
        · by_cases hz2 : z = v₂
          · subst hz2; simp [G6, G5, G4, G3, G2, G1, G0, applySeries, applyYDelta, addEdge,
              deleteIsoVertex, deleteEdge, k4On, h02.symm, h12.symm, h23]
          · simp [G6, G5, G4, G3, G2, G1, G0, applySeries, applyYDelta, addEdge,
              deleteIsoVertex, deleteEdge, k4On, hz0, hz1, hz2, hz3, h02.symm, h12.symm]
  apply CanReducePureYDIn.sp (.leafDel G6 v₂ v₃ hl)
  apply CanReducePureYDIn.done
  rw [numEdges_eq_zero_iff]
  intro u v
  by_cases hu3 : u = v₃ <;> by_cases hv3 : v = v₃
  · subst hu3; subst hv3
    simp [G6, G5, G4, G3, G2, G1, G0, applyLeafDel, applySeries, applyYDelta, addEdge,
      deleteIsoVertex, deleteEdge, k4On, h03.symm, h13.symm, h23.symm]
  · have hnot : v ∉ (G6.applyLeafDel v₂ v₃ hl).verts := by
      simp [G6, G5, G4, G3, G2, G1, G0, applyLeafDel, applySeries, applyYDelta, addEdge,
        deleteIsoVertex, deleteEdge, k4On, mem_eraseSorted, mem_insertSorted]
      intro h1 h2 h3; rcases h1 with rfl | rfl | rfl | rfl <;> omega
    exact Multigraph.mult_eq_zero_of_not_mem_right _ hnot
  · have hnot : u ∉ (G6.applyLeafDel v₂ v₃ hl).verts := by
      simp [G6, G5, G4, G3, G2, G1, G0, applyLeafDel, applySeries, applyYDelta, addEdge,
        deleteIsoVertex, deleteEdge, k4On, mem_eraseSorted, mem_insertSorted]
      intro h1 h2 h3; rcases h1 with rfl | rfl | rfl | rfl <;> omega
    exact Multigraph.mult_eq_zero_of_not_mem_left _ hnot
  · have hnot : u ∉ (G6.applyLeafDel v₂ v₃ hl).verts := by
      simp [G6, G5, G4, G3, G2, G1, G0, applyLeafDel, applySeries, applyYDelta, addEdge,
        deleteIsoVertex, deleteEdge, k4On, mem_eraseSorted, mem_insertSorted]
      intro h1 h2 h3; rcases h1 with rfl | rfl | rfl | rfl <;> omega
    exact Multigraph.mult_eq_zero_of_not_mem_left _ hnot

theorem canReduceIn_of_pureYD {G : Multigraph} {k : Nat} (h : CanReducePureYDIn G k) :
    CanReduceIn G k := by
  induction h with
  | done h0 => exact .done h0
  | sp hsp _ ih => exact .sp hsp ih
  | yd hyd _ ih => exact .yd (.yDelta hyd) ih

/-! ### Section 7: Theorem 3 (Infinite Zipper Family `Z_n` with `L(Z_n) = 2` for all `n ≥ 5`) -/

private theorem pairwise_range (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hb
    omega

/-- Edge predicate for the Zipper graph `Z_n` (`n ≥ 5`):
backbone `(i, i+1)` and `(i, i+2)` on `1..n-1`, left `K₄` cap `(0,1),(0,2),(0,3)`,
and right `K₄` cap `(n-4, n-1)`. -/
def isZipperEdge (n u v : Nat) : Bool :=
  let lo := min u v
  let hi := max u v
  (lo == 0 && (hi == 1 || hi == 2 || hi == 3)) ||
  (1 ≤ lo && hi == lo + 1) ||
  (1 ≤ lo && hi == lo + 2) ||
  (lo + 3 == hi && hi + 1 == n)

theorem isZipperEdge_symm (n u v : Nat) : isZipperEdge n u v = isZipperEdge n v u := by
  unfold isZipperEdge
  rw [Nat.min_comm u v, Nat.max_comm u v]

/-- The explicit Zipper graph `Z_n` (`n ≥ 5`, `n` vertices, `2*n - 1` edges, `δ ≥ 3`). -/
def zipperGraph (n : Nat) : Multigraph where
  verts := List.range n
  sorted := pairwise_range n
  mult u v := if u < n ∧ v < n ∧ u ≠ v ∧ isZipperEdge n u v = true then 1 else 0
  symm u v := by
    rw [isZipperEdge_symm]
    by_cases h : u < n ∧ v < n ∧ u ≠ v ∧ isZipperEdge n v u = true
    · have h' : v < n ∧ u < n ∧ v ≠ u ∧ isZipperEdge n v u = true := ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2⟩
      simp [h, h']
    · have h' : ¬(v < n ∧ u < n ∧ v ≠ u ∧ isZipperEdge n v u = true) :=
        fun h' => h ⟨h'.2.1, h'.1, h'.2.2.1.symm, h'.2.2.2⟩
      simp [h, h']
  supported u v hpos := by
    split at hpos
    · rename_i h
      exact ⟨List.mem_range.mpr h.1, List.mem_range.mpr h.2.1⟩
    · omega

private theorem zipperGraph_edge {n u v : Nat} (hu : u < n) (hv : v < n) (hne : u ≠ v)
    (he : isZipperEdge n u v = true) : 0 < (zipperGraph n).mult u v := by
  simp [zipperGraph, hu, hv, hne, he]

/-- **Theorem 3a**: Every vertex of `zipperGraph n` (`n ≥ 5`) has degree `≥ 3` (SP-reduced!). -/
theorem zipperGraph_minDeg_ge_3 {n : Nat} (hn : 5 ≤ n) :
    ∀ v ∈ (zipperGraph n).verts, 3 ≤ (zipperGraph n).deg v := by
  intro v hv
  simp only [zipperGraph, List.mem_range] at hv
  by_cases h0 : v = 0
  · subst h0
    exact deg_ge_3_of_nbrs (a := 1) (b := 2) (c := 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge]))
      (zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge]))
      (zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge]))
  · by_cases h1 : v = 1
    · subst h1
      exact deg_ge_3_of_nbrs (a := 0) (b := 2) (c := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge]))
        (zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge]))
        (zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge]))
    · by_cases h2 : v = 2
      · subst h2
        exact deg_ge_3_of_nbrs (a := 0) (b := 1) (c := 3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge]))
          (zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge]))
          (zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge]))
      · by_cases hmid : v + 2 < n
        · exact deg_ge_3_of_nbrs (a := v - 2) (b := v - 1) (c := v + 1)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega))
            (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega))
            (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega))
        · by_cases hlast : v + 1 = n
          · exact deg_ge_3_of_nbrs (a := n - 4) (b := n - 3) (c := n - 2)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega))
              (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega))
              (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega))
          · -- `v = n - 2`
            exact deg_ge_3_of_nbrs (a := n - 4) (b := n - 3) (c := n - 1)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega))
              (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega))
              (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega))

theorem zipperGraph_isSPReduced {n : Nat} (hn : 5 ≤ n) : (zipperGraph n).IsSPReduced := by
  refine ⟨⟨fun u => by simp [zipperGraph], fun u v => by simp only [zipperGraph]; split <;> omega⟩,
    zipperGraph_minDeg_ge_3 hn,
    numEdges_pos_of_mult_pos (zipperGraph_edge (n := n) (u := 0) (v := 1) (by omega) (by omega) (by omega) (by simp [isZipperEdge]))⟩

/-- Tail graph `zipperTail k n`: induced subgraph of `zipperGraph n` on `{k, ..., n - 1}`. -/
def zipperTail (k n : Nat) : Multigraph where
  verts := (List.range n).filter (fun x => k ≤ x)
  sorted := (pairwise_range n).filter _
  mult u v := if k ≤ u ∧ u < n ∧ k ≤ v ∧ v < n ∧ u ≠ v ∧ isZipperEdge n u v = true then 1 else 0
  symm u v := by
    rw [isZipperEdge_symm]
    by_cases h : k ≤ u ∧ u < n ∧ k ≤ v ∧ v < n ∧ u ≠ v ∧ isZipperEdge n v u = true
    · have h' : k ≤ v ∧ v < n ∧ k ≤ u ∧ u < n ∧ v ≠ u ∧ isZipperEdge n v u = true :=
        ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.1.symm, h.2.2.2.2.2⟩
      simp [h, h']
    · have h' : ¬(k ≤ v ∧ v < n ∧ k ≤ u ∧ u < n ∧ v ≠ u ∧ isZipperEdge n v u = true) :=
        fun h' => h ⟨h'.2.2.1, h'.2.2.2.1, h'.1, h'.2.1, h'.2.2.2.2.1.symm, h'.2.2.2.2.2⟩
      simp [h, h']
  supported u v hpos := by
    split at hpos
    · rename_i h
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨⟨h.2.1, h.1⟩, ⟨h.2.2.2.1, h.2.2.1⟩⟩
    · omega

private theorem zipperTail_step {k n : Nat} (hk1 : 1 ≤ k) (hkn : k + 4 < n) :
    SPReach (zipperTail k n) (zipperTail (k + 1) n) := by
  let G := zipperTail k n
  have hs : G.IsSeries k (k + 1) (k + 2) := by
    refine ⟨by simp [G, zipperTail]; omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · simp [G, zipperTail, isZipperEdge]; omega
    · simp [G, zipperTail, isZipperEdge]; omega
    · intro z hz1 hz2
      simp only [G, zipperTail]
      split
      · rename_i h
        rcases h with ⟨_, _, _, _, hne, he⟩
        unfold isZipperEdge at he
        simp at he
        omega
      · rfl
  let G1 := G.applySeries k (k + 1) (k + 2) hs
  have hge2 : 2 ≤ G1.mult (k + 1) (k + 2) := by
    have he : isZipperEdge n (k + 1) (k + 2) = true := by unfold isZipperEdge; simp
    have hm : G.mult (k + 1) (k + 2) = 1 := by simp [G, zipperTail, he]; omega
    simp only [G1, applySeries, addEdge, deleteIsoVertex, deleteEdge]
    rw [hm]
    simp
  have heq : G1.deleteEdge (k + 1) (k + 2) = zipperTail (k + 1) n := by
    ext p
    · simp only [G1, G, applySeries, addEdge, deleteIsoVertex, deleteEdge, zipperTail,
        mem_eraseSorted, List.mem_filter, List.mem_range, decide_eq_true_eq]
      omega
    · rename_i q
      by_cases hpk : p = k
      · subst hpk
        have h1 : p ∉ (G1.deleteEdge (p + 1) (p + 2)).verts := by
          simp [G1, applySeries, addEdge, deleteIsoVertex, deleteEdge, mem_eraseSorted]
        have h2 : p ∉ (zipperTail (p + 1) n).verts := by
          simp [zipperTail]
        rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
      · by_cases hqk : q = k
        · subst hqk
          have h1 : q ∉ (G1.deleteEdge (q + 1) (q + 2)).verts := by
            simp [G1, applySeries, addEdge, deleteIsoVertex, deleteEdge, mem_eraseSorted]
          have h2 : q ∉ (zipperTail (q + 1) n).verts := by
            simp [zipperTail]
          rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
        · simp only [G1, G, applySeries, addEdge, deleteIsoVertex, deleteEdge, zipperTail]
          simp only [hpk, hqk, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
          have hadd_sub : ∀ (m c : Nat), m + c - c = m := fun _ _ => Nat.add_sub_cancel _ _
          rw [hadd_sub]
          by_cases h1 : k ≤ p ∧ p < n ∧ k ≤ q ∧ q < n ∧ p ≠ q ∧ isZipperEdge n p q = true
          · have h2 : k + 1 ≤ p ∧ p < n ∧ k + 1 ≤ q ∧ q < n ∧ p ≠ q ∧ isZipperEdge n p q = true := by
              refine ⟨by omega, h1.2.1, by omega, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
            simp [h1, h2]
          · have h2 : ¬(k + 1 ≤ p ∧ p < n ∧ k + 1 ≤ q ∧ q < n ∧ p ≠ q ∧ isZipperEdge n p q = true) := by
              intro h2; exact h1 ⟨by omega, h2.2.1, by omega, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩
            simp [h1, h2]
  exact .head (.series G k (k + 1) (k + 2) hs)
    (.head (by rw [← heq]; exact .parallelMerge G1 (k + 1) (k + 2) (by omega) hge2) (.refl _))

private theorem zipperTail_cascade :
    ∀ (d k n : Nat), 1 ≤ k → k + d = n - 4 → 5 ≤ n →
      SPReach (zipperTail k n) (zipperTail (n - 4) n) := by
  intro d
  induction d with
  | zero =>
    intro k n _ hk _
    have : k = n - 4 := by omega
    subst this; exact .refl _
  | succ d ih =>
    intro k n hk1 hkd hn
    have hstep := zipperTail_step (k := k) (n := n) hk1 (by omega)
    have hrest := ih (k + 1) n (by omega) (by omega) hn
    have htrans : ∀ {A B C}, SPReach A B → SPReach B C → SPReach A C := by
      intro A B C h1 h2
      induction h1 with
      | refl _ => exact h2
      | head hs _ ih1 => exact .head hs (ih1 h2)
    exact htrans hstep hrest

private theorem zipperTail_end_eq_k4 {n : Nat} (hn : 5 ≤ n) :
    zipperTail (n - 4) n = k4On (n - 4) (n - 3) (n - 2) (n - 1) := by
  ext p
  · simp only [zipperTail, k4On, List.mem_filter, List.mem_range, decide_eq_true_eq,
      mem_insertSorted, List.mem_singleton]
    omega
  · rename_i q
    simp only [zipperTail, k4On]
    by_cases h1 : (p = n - 4 ∨ p = n - 3 ∨ p = n - 2 ∨ p = n - 1) ∧
                  (q = n - 4 ∨ q = n - 3 ∨ q = n - 2 ∨ q = n - 1) ∧ p ≠ q
    · have h2 : n - 4 ≤ p ∧ p < n ∧ n - 4 ≤ q ∧ q < n ∧ p ≠ q ∧ isZipperEdge n p q = true := by
        refine ⟨by omega, by omega, by omega, by omega, h1.2.2, ?_⟩
        unfold isZipperEdge; simp; omega
      simp [h1, h2]
    · have h2 : ¬(n - 4 ≤ p ∧ p < n ∧ n - 4 ≤ q ∧ q < n ∧ p ≠ q ∧ isZipperEdge n p q = true) := by
        intro h2; exact h1 ⟨by omega, by omega, h2.2.2.2.2.1⟩
      rw [if_neg h2, if_neg h1]

/-- **Theorem 3b**: `zipperGraph n` (`n ≥ 5`) reduces using at most `2` pure Y-Δ moves
(1 `Y-Δ` at vertex `0` triggers an SP cascade to `K₄`, followed by 1 final `Y-Δ` to `K₁`). -/
theorem zipperGraph_pureYD_le_2 {n : Nat} (hn : 5 ≤ n) :
    CanReducePureYDIn (zipperGraph n) 2 := by
  let G0 := zipperGraph n
  have hw0 : G0.IsWye 0 1 2 3 := by
    refine ⟨by simp [G0, zipperGraph]; omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by simp [G0, zipperGraph, isZipperEdge]; omega,
      by simp [G0, zipperGraph, isZipperEdge]; omega,
      by simp [G0, zipperGraph, isZipperEdge]; omega, ?_⟩
    intro z hz1 hz2 hz3
    simp only [G0, zipperGraph]
    split
    · rename_i h; rcases h with ⟨_, _, hne, he⟩
      unfold isZipperEdge at he; simp at he; omega
    · rfl
  apply CanReducePureYDIn.yd (.yDelta G0 0 1 2 3 hw0)
  let G1 := G0.applyYDelta 0 1 2 3 hw0
  have h12 : 2 ≤ G1.mult 1 2 := by
    have hm : G0.mult 1 2 = 1 := by simp [G0, zipperGraph, isZipperEdge]; omega
    simp only [G1, applyYDelta, addEdge, deleteIsoVertex, deleteEdge]; rw [hm]; simp
  apply CanReducePureYDIn.sp (.parallelMerge G1 1 2 (by omega) h12)
  let G2 := G1.deleteEdge 1 2
  have h23 : 2 ≤ G2.mult 2 3 := by
    have hm : G0.mult 2 3 = 1 := by simp [G0, zipperGraph, isZipperEdge]; omega
    simp only [G2, G1, applyYDelta, addEdge, deleteIsoVertex, deleteEdge]; rw [hm]; simp
  apply CanReducePureYDIn.sp (.parallelMerge G2 2 3 (by omega) h23)
  let G3 := G2.deleteEdge 2 3
  have h31 : 2 ≤ G3.mult 3 1 := by
    have hm : G0.mult 3 1 = 1 := by simp [G0, zipperGraph, isZipperEdge]; omega
    simp only [G3, G2, G1, applyYDelta, addEdge, deleteIsoVertex, deleteEdge]; rw [hm]; simp
  apply CanReducePureYDIn.sp (.parallelMerge G3 3 1 (by omega) h31)
  have heq : G3.deleteEdge 3 1 = zipperTail 1 n := by
    ext p
    · simp only [G3, G2, G1, G0, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, zipperGraph,
        zipperTail, mem_eraseSorted, List.mem_filter, List.mem_range, decide_eq_true_eq]
      omega
    · rename_i q
      by_cases hp0 : p = 0
      · subst hp0
        have h1 : 0 ∉ (G3.deleteEdge 3 1).verts := by
          simp [G3, G2, G1, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, mem_eraseSorted]
        have h2 : 0 ∉ (zipperTail 1 n).verts := by simp [zipperTail]
        rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
      · by_cases hq0 : q = 0
        · subst hq0
          have h1 : 0 ∉ (G3.deleteEdge 3 1).verts := by
            simp [G3, G2, G1, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, mem_eraseSorted]
          have h2 : 0 ∉ (zipperTail 1 n).verts := by simp [zipperTail]
          rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
        · simp only [G3, G2, G1, G0, applyYDelta, addEdge, deleteIsoVertex, deleteEdge, zipperGraph, zipperTail]
          simp only [hp0, hq0, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
          have h_ind : ∀ (m c1 c2 c3 : Nat), m + c1 + c2 + c3 - c1 - c2 - c3 = m := by
            intro m c1 c2 c3; omega
          rw [h_ind]
          by_cases h1 : p < n ∧ q < n ∧ p ≠ q ∧ isZipperEdge n p q = true
          · have h2 : 1 ≤ p ∧ p < n ∧ 1 ≤ q ∧ q < n ∧ p ≠ q ∧ isZipperEdge n p q = true :=
              ⟨by omega, h1.1, by omega, h1.2.1, h1.2.2.1, h1.2.2.2⟩
            simp [h1, h2]
          · have h2 : ¬(1 ≤ p ∧ p < n ∧ 1 ≤ q ∧ q < n ∧ p ≠ q ∧ isZipperEdge n p q = true) :=
              fun h2 => h1 ⟨h2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩
            simp [h1, h2]
  rw [heq]
  apply canReducePureYDIn_of_spReach (zipperTail_cascade (n - 5) 1 n (by omega) (by omega) hn)
  rw [zipperTail_end_eq_k4 hn]
  exact k4On_canReducePureYDIn_1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem zipperGraph_L_le_2 {n : Nat} (hn : 5 ≤ n) :
    CanReduceIn (zipperGraph n) 2 :=
  canReduceIn_of_pureYD (zipperGraph_pureYD_le_2 hn)

/-- Helper: `G.deleteEdge a b` is a 1-step minor of `G.applyDeltaY a b c w ht`. -/
private theorem deleteEdge_isMinor_applyDeltaY (G : Multigraph) (a b c w : Nat)
    (ht : G.IsTriangle a b c) (hw : w ∉ G.verts) :
    IsMinor (G.deleteEdge a b) (G.applyDeltaY a b c w ht) := by
  have hab := ht.2.2.2.1; have hbc := ht.2.2.2.2.1
  have hcG : c ∈ G.verts := (G.supported b c hbc).2
  have hwc : w ≠ c := fun h => hw (h ▸ hcG)
  have hcw_pos : 0 < (G.applyDeltaY a b c w ht).mult c w := by
    simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge]; simp
  -- Reuse `sim_deltaY_edgeDelete_ab` with `P := fun X => IsMinor X (G.applyDeltaY a b c w ht)`!
  exact sim_deltaY_edgeDelete_ab (P := fun X => IsMinor X (G.applyDeltaY a b c w ht))
    (Q := fun X => IsMinor X (G.applyDeltaY a b c w ht)) ht hw id id

/-- Helper: if `G` has a 4-clique `{v₀,v₁,v₂,v₃}` and `Δ-Y` is applied to triangle `(a,b,c)`
not wholly contained in `{v₀,v₁,v₂,v₃}`, then the resulting graph still cannot reduce in 0 YD moves. -/
private theorem not_L0_applyDeltaY_of_clique4_not_sub {G : Multigraph} {a b c w v₀ v₁ v₂ v₃ : Nat}
    (ht : G.IsTriangle a b c) (hw : w ∉ G.verts)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (e01 : 0 < G.mult v₀ v₁) (e02 : 0 < G.mult v₀ v₂) (e03 : 0 < G.mult v₀ v₃)
    (e12 : 0 < G.mult v₁ v₂) (e13 : 0 < G.mult v₁ v₃) (e23 : 0 < G.mult v₂ v₃)
    (hnot : ¬((a = v₀ ∨ a = v₁ ∨ a = v₂ ∨ a = v₃) ∧
              (b = v₀ ∨ b = v₁ ∨ b = v₂ ∨ b = v₃) ∧
              (c = v₀ ∨ c = v₁ ∨ c = v₂ ∨ c = v₃))) :
    ¬ CanReduceIn (G.applyDeltaY a b c w ht) 0 := by
  intro h0
  have hdel_clique : ∀ x y : Nat,
      (x ∉ [v₀, v₁, v₂, v₃] ∨ y ∉ [v₀, v₁, v₂, v₃]) →
      ¬ CanReduceIn (G.deleteEdge x y) 0 := by
    intro x y hxy
    have hkeep : ∀ p q : Nat,
        (p = v₀ ∨ p = v₁ ∨ p = v₂ ∨ p = v₃) → (q = v₀ ∨ q = v₁ ∨ q = v₂ ∨ q = v₃) →
        0 < G.mult p q → 0 < (G.deleteEdge x y).mult p q := by
      intro p q hp hq hm
      simp only [deleteEdge]
      have hne : ¬((p = x ∧ q = y) ∨ (p = y ∧ q = x)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases hxy with hx | hy
          · exact hx (by simp [hp])
          · exact hy (by simp [hq])
        · rcases hxy with hx | hy
          · exact hx (by simp [hq])
          · exact hy (by simp [hp])
      simp [hne, hm]
    exact not_canReduceIn_zero_of_clique4 h01 h02 h03 h12 h13 h23
      (hkeep v₀ v₁ (Or.inl rfl) (Or.inr (Or.inl rfl)) e01)
      (hkeep v₀ v₂ (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) e02)
      (hkeep v₀ v₃ (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) e03)
      (hkeep v₁ v₂ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) e12)
      (hkeep v₁ v₃ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) e13)
      (hkeep v₂ v₃ (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) e23)
  by_cases ha : a = v₀ ∨ a = v₁ ∨ a = v₂ ∨ a = v₃
  · by_cases hb : b = v₀ ∨ b = v₁ ∨ b = v₂ ∨ b = v₃
    · have hc : ¬(c = v₀ ∨ c = v₁ ∨ c = v₂ ∨ c = v₃) := fun hc => hnot ⟨ha, hb, hc⟩
      have hm := deleteEdge_isMinor_applyDeltaY G b c a w (isTriangle_rot ht) hw
      rw [← applyDeltaY_rot G a b c w ht] at hm
      exact hdel_clique b c (Or.inr (by simp [hc])) (canReduceIn_of_isMinor hm h0)
    · have hm := deleteEdge_isMinor_applyDeltaY G a b c w ht hw
      exact hdel_clique a b (Or.inr (by simp [hb])) (canReduceIn_of_isMinor hm h0)
  · have hm := deleteEdge_isMinor_applyDeltaY G a b c w ht hw
    exact hdel_clique a b (Or.inl (by simp [ha])) (canReduceIn_of_isMinor hm h0)

/-- Helper: edge multiplicities after Δ-Y on triangle `{1, 2, 3}` of `zipperGraph 5` (`K_{3,3}`). -/
private theorem zipper5_deltaY_123_mult {a b c w : Nat}
    (ht : (zipperGraph 5).IsTriangle a b c) (hw : w ∉ (zipperGraph 5).verts)
    (hsub : (a = 1 ∨ a = 2 ∨ a = 3) ∧ (b = 1 ∨ b = 2 ∨ b = 3) ∧ (c = 1 ∨ c = 2 ∨ c = 3)) :
    ∀ x y : Nat,
      ((zipperGraph 5).applyDeltaY a b c w ht).mult x y =
        if ((x = 0 ∨ x = 4 ∨ x = w) ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨
           ((x = 1 ∨ x = 2 ∨ x = 3) ∧ (y = 0 ∨ y = 4 ∨ y = w))
        then 1 else 0 := by
  have hab := ht.1; have hbc := ht.2.1; have hca := ht.2.2.1
  have hset : ∀ x : Nat, (x = a ∨ x = b ∨ x = c) ↔ (x = 1 ∨ x = 2 ∨ x = 3) := by
    intro x; omega
  have hw5 : 5 ≤ w := by
    by_cases hlt : w < 5
    · exact False.elim (hw (List.mem_range.mpr hlt))
    · omega
  have hz5 : ∀ x y : Nat,
      (zipperGraph 5).mult x y =
        if x < 5 ∧ y < 5 ∧ x ≠ y ∧ ¬((x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0)) then 1 else 0 := by
    intro x y
    simp only [zipperGraph]
    by_cases h1 : x < 5 ∧ y < 5 ∧ x ≠ y ∧ ¬((x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0))
    · have h2 : x < 5 ∧ y < 5 ∧ x ≠ y ∧ isZipperEdge 5 x y = true := by
        refine ⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩
        unfold isZipperEdge; simp; omega
      rw [if_pos h2, if_pos h1]
    · have h2 : ¬(x < 5 ∧ y < 5 ∧ x ≠ y ∧ isZipperEdge 5 x y = true) := by
        intro h2; apply h1
        refine ⟨h2.1, h2.2.1, h2.2.2.1, ?_⟩
        have he := h2.2.2.2
        unfold isZipperEdge at he; simp at he; omega
      rw [if_neg h2, if_neg h1]
  intro x y
  simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge]
  rw [hz5 x y]
  have hwa : w ≠ a := by omega
  have hwb : w ≠ b := by omega
  have hwc : w ≠ c := by omega
  by_cases hxw : x = w
  · subst hxw
    have hlt : ¬(x < 5) := by omega
    simp only [hlt, false_and, ↓reduceIte, Nat.zero_sub, Nat.zero_add]
    by_cases hy : y = 1 ∨ y = 2 ∨ y = 3
    · have hy1 : y = a ∨ y = b ∨ y = c := (hset y).mpr hy
      rcases hy1 with rfl | rfl | rfl <;>
        simp [hab, hab.symm, hbc, hbc.symm, hca, hca.symm, hwa, hwb, hwc, hy]
    · have hy2 : y ≠ a ∧ y ≠ b ∧ y ≠ c := by omega
      simp [hy, hy2.1, hy2.2.1, hy2.2.2, hwa, hwb, hwc]; omega
  · by_cases hyw : y = w
    · subst hyw
      have hlt : ¬(y < 5) := by omega
      simp only [hlt, false_and, and_false, ↓reduceIte, Nat.zero_sub, Nat.zero_add]
      by_cases hx : x = 1 ∨ x = 2 ∨ x = 3
      · have hx1 : x = a ∨ x = b ∨ x = c := (hset x).mpr hx
        rcases hx1 with rfl | rfl | rfl <;>
          simp [hab, hab.symm, hbc, hbc.symm, hca, hca.symm, hwa, hwb, hwc, hx]
      · have hx2 : x ≠ a ∧ x ≠ b ∧ x ≠ c := by omega
        simp [hx, hx2.1, hx2.2.1, hx2.2.2, hwa, hwb, hwc]; omega
    · simp only [hxw, hyw, false_and, and_false, or_self, or_false, ↓reduceIte, Nat.add_zero]
      by_cases htri : (x = 1 ∨ x = 2 ∨ x = 3) ∧ (y = 1 ∨ y = 2 ∨ y = 3) ∧ x ≠ y
      · have hnot_rhs : ¬(((x = 0 ∨ x = 4) ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨
                          ((x = 1 ∨ x = 2 ∨ x = 3) ∧ (y = 0 ∨ y = 4))) := by omega
        have hG1 : x < 5 ∧ y < 5 ∧ x ≠ y ∧ ¬(x = 0 ∧ y = 4 ∨ x = 4 ∧ y = 0) :=
          ⟨by omega, by omega, htri.2.2, by omega⟩
        rw [if_pos hG1, if_neg hnot_rhs]
        by_cases h1 : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        · rw [if_pos h1]; omega
        · by_cases h2 : (x = b ∧ y = c) ∨ (x = c ∧ y = b)
          · rw [if_pos h2]; omega
          · have h3 : (x = c ∧ y = a) ∨ (x = a ∧ y = c) := by
              have hx_abc : x = a ∨ x = b ∨ x = c := (hset x).mpr htri.1
              have hy_abc : y = a ∨ y = b ∨ y = c := (hset y).mpr htri.2.1
              have hxy : x ≠ y := htri.2.2
              rcases hx_abc with rfl | rfl | rfl <;> rcases hy_abc with rfl | rfl | rfl
              · exact False.elim (hxy rfl)
              · exact False.elim (h1 (Or.inl ⟨rfl, rfl⟩))
              · exact Or.inr ⟨rfl, rfl⟩
              · exact False.elim (h1 (Or.inr ⟨rfl, rfl⟩))
              · exact False.elim (hxy rfl)
              · exact False.elim (h2 (Or.inl ⟨rfl, rfl⟩))
              · exact Or.inl ⟨rfl, rfl⟩
              · exact False.elim (h2 (Or.inr ⟨rfl, rfl⟩))
              · exact False.elim (hxy rfl)
            rw [if_pos h3]; omega
      · have h1 : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> apply htri <;> omega
        have h2 : ¬((x = b ∧ y = c) ∨ (x = c ∧ y = b)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> apply htri <;> omega
        have h3 : ¬((x = c ∧ y = a) ∨ (x = a ∧ y = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> apply htri <;> omega
        rw [if_neg h1, if_neg h2, if_neg h3]
        simp only [Nat.sub_zero]
        by_cases hcond : ((x = 0 ∨ x = 4) ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨
                         ((x = 1 ∨ x = 2 ∨ x = 3) ∧ (y = 0 ∨ y = 4))
        · have hG1 : x < 5 ∧ y < 5 ∧ x ≠ y ∧ ¬(x = 0 ∧ y = 4 ∨ x = 4 ∧ y = 0) := by
            rcases hcond with ⟨hx04, hy123⟩ | ⟨hx123, hy04⟩ <;> omega
          rw [if_pos hG1, if_pos hcond]
        · have hG0 : ¬(x < 5 ∧ y < 5 ∧ x ≠ y ∧ ¬(x = 0 ∧ y = 4 ∨ x = 4 ∧ y = 0)) := by
            rintro ⟨hx5, hy5, hxy, h04⟩
            have hx_split : (x = 0 ∨ x = 4) ∨ (x = 1 ∨ x = 2 ∨ x = 3) := by omega
            have hy_split : (y = 0 ∨ y = 4) ∨ (y = 1 ∨ y = 2 ∨ y = 3) := by omega
            rcases hx_split with hx04 | hx123 <;> rcases hy_split with hy04 | hy123
            · exact h04 (by rcases hx04 with rfl | rfl <;> rcases hy04 with rfl | rfl <;> simp_all)
            · exact hcond (Or.inl ⟨hx04, hy123⟩)
            · exact hcond (Or.inr ⟨hx123, hy04⟩)
            · exact htri ⟨hx123, hy123, hxy⟩
          rw [if_neg hG0, if_neg hcond]

/-- Helper: applying Δ-Y to triangle `{1, 2, 3}` of `zipperGraph 5` yields `K_{3,3}`, which is SP-reduced. -/
private theorem zipper5_deltaY_123_spReduced {a b c w : Nat}
    (ht : (zipperGraph 5).IsTriangle a b c) (hw : w ∉ (zipperGraph 5).verts)
    (hsub : (a = 1 ∨ a = 2 ∨ a = 3) ∧ (b = 1 ∨ b = 2 ∨ b = 3) ∧ (c = 1 ∨ c = 2 ∨ c = 3)) :
    ((zipperGraph 5).applyDeltaY a b c w ht).IsSPReduced := by
  have hw5 : 5 ≤ w := by
    by_cases hlt : w < 5
    · exact False.elim (hw (List.mem_range.mpr hlt))
    · omega
  have hG'_mult := zipper5_deltaY_123_mult ht hw hsub
  refine ⟨⟨fun u => by rw [hG'_mult]; simp; omega,
           fun u v => by rw [hG'_mult]; split <;> omega⟩, ?_, ?_⟩
  · intro v hv
    simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge, zipperGraph,
      mem_insertSorted, List.mem_range] at hv
    have hv_cases : v = w ∨ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
    rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact deg_ge_3_of_nbrs (a := 1) (b := 2) (c := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hG'_mult]; simp) (by rw [hG'_mult]; simp) (by rw [hG'_mult]; simp)
    · exact deg_ge_3_of_nbrs (a := 1) (b := 2) (c := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hG'_mult]; simp) (by rw [hG'_mult]; simp) (by rw [hG'_mult]; simp)
    · exact deg_ge_3_of_nbrs (a := 0) (b := 4) (c := w)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hG'_mult]; simp) (by rw [hG'_mult]; simp) (by rw [hG'_mult]; simp)
    · exact deg_ge_3_of_nbrs (a := 0) (b := 4) (c := w)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hG'_mult]; simp) (by rw [hG'_mult]; simp) (by rw [hG'_mult]; simp)
    · exact deg_ge_3_of_nbrs (a := 0) (b := 4) (c := w)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hG'_mult]; simp) (by rw [hG'_mult]; simp) (by rw [hG'_mult]; simp)
    · exact deg_ge_3_of_nbrs (a := 1) (b := 2) (c := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hG'_mult]; simp) (by rw [hG'_mult]; simp) (by rw [hG'_mult]; simp)
  · exact numEdges_pos_of_mult_pos (u := 0) (v := 1) (by rw [hG'_mult]; simp)

/-- **Theorem 3c**: `zipperGraph n` (`n ≥ 5`) cannot be reduced with 1 Y-Δ / Δ-Y move (`L(Z_n) ≥ 2`). -/
theorem zipperGraph_not_L1 {n : Nat} (hn : 5 ≤ n) :
    ¬ CanReduceIn (zipperGraph n) 1 := by
  intro h1
  rcases ydStep_of_spReduced_canReduceIn_succ (zipperGraph_isSPReduced hn) h1 with ⟨G', hyd, h0⟩
  have hA01 : 0 < (zipperGraph n).mult 0 1 := zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge])
  have hA02 : 0 < (zipperGraph n).mult 0 2 := zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge])
  have hA03 : 0 < (zipperGraph n).mult 0 3 := zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge])
  have hA12 : 0 < (zipperGraph n).mult 1 2 := zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge])
  have hA13 : 0 < (zipperGraph n).mult 1 3 := zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge])
  have hA23 : 0 < (zipperGraph n).mult 2 3 := zipperGraph_edge (by omega) (by omega) (by omega) (by simp [isZipperEdge])
  have hB01 : 0 < (zipperGraph n).mult (n - 4) (n - 3) := zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega)
  have hB02 : 0 < (zipperGraph n).mult (n - 4) (n - 2) := zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega)
  have hB03 : 0 < (zipperGraph n).mult (n - 4) (n - 1) := zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega)
  have hB12 : 0 < (zipperGraph n).mult (n - 3) (n - 2) := zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega)
  have hB13 : 0 < (zipperGraph n).mult (n - 3) (n - 1) := zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega)
  have hB23 : 0 < (zipperGraph n).mult (n - 2) (n - 1) := zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega)
  cases hyd with
  | yDelta hyd =>
    cases hyd with
    | yDelta v a b c hw =>
      have hdeg3 : (zipperGraph n).deg v = 3 := deg_of_isWye hw
      have hkeep_yd : ∀ p q : Nat, p ≠ v → q ≠ v →
          0 < (zipperGraph n).mult p q → 0 < ((zipperGraph n).applyYDelta v a b c hw).mult p q := by
        intro p q hpv hqv hm
        simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]
        simp only [hpv, hqv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]; omega
      by_cases hvB : v < n - 4
      · exact not_canReduceIn_zero_of_clique4 (v₀ := n - 4) (v₁ := n - 3) (v₂ := n - 2) (v₃ := n - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (hkeep_yd _ _ (by omega) (by omega) hB01) (hkeep_yd _ _ (by omega) (by omega) hB02)
          (hkeep_yd _ _ (by omega) (by omega) hB03) (hkeep_yd _ _ (by omega) (by omega) hB12)
          (hkeep_yd _ _ (by omega) (by omega) hB13) (hkeep_yd _ _ (by omega) (by omega) hB23) h0
      · by_cases hvA : 3 < v
        · exact not_canReduceIn_zero_of_clique4 (v₀ := 0) (v₁ := 1) (v₂ := 2) (v₃ := 3)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (hkeep_yd _ _ (by omega) (by omega) hA01) (hkeep_yd _ _ (by omega) (by omega) hA02)
            (hkeep_yd _ _ (by omega) (by omega) hA03) (hkeep_yd _ _ (by omega) (by omega) hA12)
            (hkeep_yd _ _ (by omega) (by omega) hA13) (hkeep_yd _ _ (by omega) (by omega) hA23) h0
        · -- `n - 4 ≤ v ≤ 3`, so `n ∈ {5, 6, 7}` and `v` has degree `≥ 4`, contradicting `hdeg3`!
          have hge4 : 4 ≤ (zipperGraph n).deg v := by
            have hv1 : v = 1 ∨ v = 2 ∨ v = 3 := by omega
            rcases hv1 with rfl | rfl | rfl
            · -- `v = 1`, so `n = 5`, neighbors `0, 2, 3, 4`
              exact deg_ge_4_of_nbrs (a := 0) (b := 2) (c := 3) (d := 4)
                (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp))
                (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp))
                (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp))
                (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp; omega))
            · -- `v = 2`, so `n ∈ {5, 6}`, neighbors `0, 1, 3, 4`
              exact deg_ge_4_of_nbrs (a := 0) (b := 1) (c := 3) (d := 4)
                (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp))
                (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp))
                (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp))
                (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp))
            · -- `v = 3`, so `n ∈ {5, 6, 7}`, neighbors `0, 1, 2, 4`
              exact deg_ge_4_of_nbrs (a := 0) (b := 1) (c := 2) (d := 4)
                (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp))
                (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp))
                (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp))
                (zipperGraph_edge (by omega) (by omega) (by omega) (by unfold isZipperEdge; simp))
          omega
  | deltaY hdy =>
    cases hdy with
    | deltaY a b c w ht hw =>
      by_cases hsubA : (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) ∧
                       (b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) ∧
                       (c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3)
      · by_cases hsubB : (a = n - 4 ∨ a = n - 3 ∨ a = n - 2 ∨ a = n - 1) ∧
                         (b = n - 4 ∨ b = n - 3 ∨ b = n - 2 ∨ b = n - 1) ∧
                         (c = n - 4 ∨ c = n - 3 ∨ c = n - 2 ∨ c = n - 1)
        · -- `{a, b, c} ⊆ A ∩ B` with `a, b, c` distinct forces `n = 5` and `{a, b, c} = {1, 2, 3}`!
          have hab := ht.1; have hbc := ht.2.1; have hca := ht.2.2.1
          have hn5 : n = 5 := by omega
          subst hn5
          exact not_canReduceIn_zero_of_spReduced
            (zipper5_deltaY_123_spReduced ht hw ⟨by omega, by omega, by omega⟩) h0
        · exact not_L0_applyDeltaY_of_clique4_not_sub ht hw
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            hB01 hB02 hB03 hB12 hB13 hB23 hsubB h0
      · exact not_L0_applyDeltaY_of_clique4_not_sub ht hw
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          hA01 hA02 hA03 hA12 hA13 hA23 hsubA h0

/-! ### Section 8: Theorem 4 (Minimal Δ-Y Speedup Witness `Prism₃`) -/

/-- Edge predicate for `Prism₃ = K₃ □ K₂` (6 vertices, 9 edges, 3-regular):
top triangle `(0,1,2)`, bottom triangle `(3,4,5)`, rungs `(0,3),(1,4),(2,5)`. -/
def isPrism3Edge (u v : Nat) : Bool :=
  let lo := min u v
  let hi := max u v
  (lo == 0 && hi == 1) || (lo == 1 && hi == 2) || (lo == 0 && hi == 2) ||
  (lo == 3 && hi == 4) || (lo == 4 && hi == 5) || (lo == 3 && hi == 5) ||
  (lo == 0 && hi == 3) || (lo == 1 && hi == 4) || (lo == 2 && hi == 5)

theorem isPrism3Edge_symm (u v : Nat) : isPrism3Edge u v = isPrism3Edge v u := by
  unfold isPrism3Edge; rw [Nat.min_comm u v, Nat.max_comm u v]

/-- `Prism₃ = K₃ □ K₂` (6 vertices, 9 edges, 3-regular). -/
def prism3 : Multigraph where
  verts := [0, 1, 2, 3, 4, 5]
  sorted := by decide
  mult u v := if isPrism3Edge u v then 1 else 0
  symm u v := by rw [isPrism3Edge_symm]
  supported u v hpos := by
    split at hpos
    · rename_i h
      unfold isPrism3Edge at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      have : (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) ∧
             (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) := by omega
      simp [this]
    · omega

/-- Wheel graph `W₄` on `{1, 2, 3, 4, 5}` (hub `3`, rim `1 - 2 - 5 - 4 - 1`). -/
def isWheel4Edge (u v : Nat) : Bool :=
  let lo := min u v
  let hi := max u v
  (lo == 1 && hi == 2) || (lo == 2 && hi == 5) || (lo == 4 && hi == 5) || (lo == 1 && hi == 4) ||
  (lo == 1 && hi == 3) || (lo == 2 && hi == 3) || (lo == 3 && hi == 4) || (lo == 3 && hi == 5)

theorem isWheel4Edge_symm (u v : Nat) : isWheel4Edge u v = isWheel4Edge v u := by
  unfold isWheel4Edge; rw [Nat.min_comm u v, Nat.max_comm u v]

def wheel4 : Multigraph where
  verts := [1, 2, 3, 4, 5]
  sorted := by decide
  mult u v := if isWheel4Edge u v then 1 else 0
  symm u v := by rw [isWheel4Edge_symm]
  supported u v hpos := by
    split at hpos
    · rename_i h
      unfold isWheel4Edge at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      have : (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) ∧
             (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) := by omega
      simp [this]
    · omega

theorem prism3_isSPReduced : prism3.IsSPReduced := by
  refine ⟨⟨fun u => by simp [prism3, isPrism3Edge]; omega,
           fun u v => by simp only [prism3]; split <;> omega⟩, ?_, ?_⟩
  · intro v hv
    simp only [prism3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact deg_ge_3_of_nbrs (a := 1) (b := 2) (c := 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide)
    · exact deg_ge_3_of_nbrs (a := 0) (b := 2) (c := 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide)
    · exact deg_ge_3_of_nbrs (a := 0) (b := 1) (c := 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide)
    · exact deg_ge_3_of_nbrs (a := 0) (b := 4) (c := 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide)
    · exact deg_ge_3_of_nbrs (a := 1) (b := 3) (c := 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide)
    · exact deg_ge_3_of_nbrs (a := 2) (b := 3) (c := 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide)
  · exact numEdges_pos_of_mult_pos (u := 0) (v := 1) (by decide)

theorem wheel4_isSPReduced : wheel4.IsSPReduced := by
  refine ⟨⟨fun u => by simp [wheel4, isWheel4Edge]; omega,
           fun u v => by simp only [wheel4]; split <;> omega⟩, ?_, ?_⟩
  · intro v hv
    simp only [wheel4, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact deg_ge_3_of_nbrs (a := 2) (b := 3) (c := 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide)
    · exact deg_ge_3_of_nbrs (a := 1) (b := 3) (c := 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide)
    · exact deg_ge_3_of_nbrs (a := 1) (b := 2) (c := 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide)
    · exact deg_ge_3_of_nbrs (a := 1) (b := 3) (c := 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide)
    · exact deg_ge_3_of_nbrs (a := 2) (b := 3) (c := 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide)
  · exact numEdges_pos_of_mult_pos (u := 1) (v := 2) (by decide)

private theorem prism3_deltaY_series_eq_k4
    (ht : prism3.IsTriangle 0 1 2)
    (hs0 : (prism3.applyDeltaY 0 1 2 6 ht).IsSeries 0 3 6)
    (hs1 : ((prism3.applyDeltaY 0 1 2 6 ht).applySeries 0 3 6 hs0).IsSeries 1 4 6)
    (hs2 : (((prism3.applyDeltaY 0 1 2 6 ht).applySeries 0 3 6 hs0).applySeries 1 4 6 hs1).IsSeries 2 5 6) :
    ((((prism3.applyDeltaY 0 1 2 6 ht).applySeries 0 3 6 hs0).applySeries 1 4 6 hs1).applySeries 2 5 6 hs2) =
      k4On 3 4 5 6 := by
  ext p
  · change p ∈ eraseSorted 2 (eraseSorted 1 (eraseSorted 0 (insertSorted 6 [0, 1, 2, 3, 4, 5]))) ↔
           p ∈ insertSorted 3 (insertSorted 4 (insertSorted 5 [6]))
    simp only [mem_eraseSorted, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · rename_i q
    by_cases hp : 3 ≤ p ∧ p ≤ 6
    · by_cases hq : 3 ≤ q ∧ q ≤ 6
      · have hp' : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
        have hq' : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
        simp only [applySeries, applyDeltaY, addEdge, addIsoVertex, deleteIsoVertex,
          deleteEdge, prism3, k4On]
        rcases hp' with rfl | rfl | rfl | rfl <;>
          rcases hq' with rfl | rfl | rfl | rfl <;> decide
      · have h1 : q ∉ ((((prism3.applyDeltaY 0 1 2 6 ht).applySeries 0 3 6 hs0).applySeries 1 4 6 hs1).applySeries 2 5 6 hs2).verts := by
          change q ∉ eraseSorted 2 (eraseSorted 1 (eraseSorted 0 (insertSorted 6 [0, 1, 2, 3, 4, 5])))
          simp only [mem_eraseSorted, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]; omega
        have h2 : q ∉ (k4On 3 4 5 6).verts := by simp [k4On, mem_insertSorted]; omega
        rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
    · have h1 : p ∉ ((((prism3.applyDeltaY 0 1 2 6 ht).applySeries 0 3 6 hs0).applySeries 1 4 6 hs1).applySeries 2 5 6 hs2).verts := by
        change p ∉ eraseSorted 2 (eraseSorted 1 (eraseSorted 0 (insertSorted 6 [0, 1, 2, 3, 4, 5])))
        simp only [mem_eraseSorted, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]; omega
      have h2 : p ∉ (k4On 3 4 5 6).verts := by simp [k4On, mem_insertSorted]; omega
      rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]

private theorem prism3_hs0 (ht : prism3.IsTriangle 0 1 2) :
    (prism3.applyDeltaY 0 1 2 6 ht).IsSeries 0 3 6 := by
  refine ⟨by simp [applyDeltaY, addEdge, addIsoVertex, deleteEdge, prism3, mem_insertSorted],
    by omega, by omega, by omega,
    by simp [applyDeltaY, addEdge, addIsoVertex, deleteEdge, prism3, isPrism3Edge],
    by simp [applyDeltaY, addEdge, addIsoVertex, deleteEdge, prism3, isPrism3Edge], ?_⟩
  intro z hz3 hz6
  by_cases hlt : z < 7
  · simp only [applyDeltaY, addEdge, addIsoVertex, deleteEdge, prism3]
    have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 ∨ z = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  · have hnot : z ∉ (prism3.applyDeltaY 0 1 2 6 ht).verts := by
      simp [applyDeltaY, addEdge, addIsoVertex, deleteEdge, prism3, mem_insertSorted]; omega
    exact Multigraph.mult_eq_zero_of_not_mem_right _ hnot

private theorem prism3_hs1 (ht : prism3.IsTriangle 0 1 2)
    (hs0 : (prism3.applyDeltaY 0 1 2 6 ht).IsSeries 0 3 6) :
    ((prism3.applyDeltaY 0 1 2 6 ht).applySeries 0 3 6 hs0).IsSeries 1 4 6 := by
  refine ⟨by
      change 1 ∈ eraseSorted 0 (insertSorted 6 [0, 1, 2, 3, 4, 5])
      simp [mem_eraseSorted, mem_insertSorted],
    by omega, by omega, by omega,
    by simp only [applySeries, applyDeltaY, addEdge, addIsoVertex, deleteIsoVertex, deleteEdge, prism3]; decide,
    by simp only [applySeries, applyDeltaY, addEdge, addIsoVertex, deleteIsoVertex, deleteEdge, prism3]; decide, ?_⟩
  intro z hz4 hz6
  by_cases hlt : z < 7
  · simp only [applySeries, applyDeltaY, addEdge, addIsoVertex, deleteIsoVertex, deleteEdge, prism3]
    have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  · have hnot : z ∉ ((prism3.applyDeltaY 0 1 2 6 ht).applySeries 0 3 6 hs0).verts := by
      change z ∉ eraseSorted 0 (insertSorted 6 [0, 1, 2, 3, 4, 5])
      simp [mem_eraseSorted, mem_insertSorted]; omega
    exact Multigraph.mult_eq_zero_of_not_mem_right _ hnot

private theorem prism3_hs2 (ht : prism3.IsTriangle 0 1 2)
    (hs0 : (prism3.applyDeltaY 0 1 2 6 ht).IsSeries 0 3 6)
    (hs1 : ((prism3.applyDeltaY 0 1 2 6 ht).applySeries 0 3 6 hs0).IsSeries 1 4 6) :
    (((prism3.applyDeltaY 0 1 2 6 ht).applySeries 0 3 6 hs0).applySeries 1 4 6 hs1).IsSeries 2 5 6 := by
  refine ⟨by
      change 2 ∈ eraseSorted 1 (eraseSorted 0 (insertSorted 6 [0, 1, 2, 3, 4, 5]))
      simp [mem_eraseSorted, mem_insertSorted],
    by omega, by omega, by omega,
    by simp only [applySeries, applyDeltaY, addEdge, addIsoVertex, deleteIsoVertex, deleteEdge, prism3]; decide,
    by simp only [applySeries, applyDeltaY, addEdge, addIsoVertex, deleteIsoVertex, deleteEdge, prism3]; decide, ?_⟩
  intro z hz5 hz6
  by_cases hlt : z < 7
  · simp only [applySeries, applyDeltaY, addEdge, addIsoVertex, deleteIsoVertex, deleteEdge, prism3]
    have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  · have hnot : z ∉ (((prism3.applyDeltaY 0 1 2 6 ht).applySeries 0 3 6 hs0).applySeries 1 4 6 hs1).verts := by
      change z ∉ eraseSorted 1 (eraseSorted 0 (insertSorted 6 [0, 1, 2, 3, 4, 5]))
      simp [mem_eraseSorted, mem_insertSorted]; omega
    exact Multigraph.mult_eq_zero_of_not_mem_right _ hnot

/-- **Theorem 4a**: `Prism₃` reduces using `2` Y-Δ / Δ-Y moves (1 `Δ-Y` on `(0,1,2)`,
3 series reductions to `K₄`, and 1 `Y-Δ` to `K₁`). -/
theorem prism3_canReduceIn_2 : CanReduceIn prism3 2 := by
  have ht : prism3.IsTriangle 0 1 2 :=
    ⟨by omega, by omega, by omega, by decide, by decide, by decide⟩
  have hw6 : (6 : Nat) ∉ prism3.verts := by decide
  have hs0 := prism3_hs0 ht
  have hs1 := prism3_hs1 ht hs0
  have hs2 := prism3_hs2 ht hs0 hs1
  apply CanReduceIn.yd (.deltaY (.deltaY prism3 0 1 2 6 ht hw6))
  apply CanReduceIn.sp (.series _ 0 3 6 hs0)
  apply CanReduceIn.sp (.series _ 1 4 6 hs1)
  apply CanReduceIn.sp (.series _ 2 5 6 hs2)
  rw [prism3_deltaY_series_eq_k4 ht hs0 hs1 hs2]
  exact canReduceIn_of_pureYD (k4On_canReducePureYDIn_1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Helper: Y-Δ at vertex `0` of `prism3` followed by `parallelMerge (1, 2)` equals `wheel4`. -/
private theorem prism3_yd0_to_wheel4 (hw : prism3.IsWye 0 1 2 3) :
    (prism3.applyYDelta 0 1 2 3 hw).deleteEdge 1 2 = wheel4 := by
  ext p
  · by_cases hlt : p < 6
    · have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, prism3, wheel4, mem_eraseSorted]
    · simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, prism3, wheel4, mem_eraseSorted]; omega
  · rename_i q
    by_cases hp : p < 6 <;> by_cases hq : q < 6
    · simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, prism3, wheel4]
      have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
      have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have h1 : q ∉ ((prism3.applyYDelta 0 1 2 3 hw).deleteEdge 1 2).verts := by
        simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, prism3, mem_eraseSorted]; omega
      have h2 : q ∉ wheel4.verts := by simp [wheel4]; omega
      rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
    · have h1 : p ∉ ((prism3.applyYDelta 0 1 2 3 hw).deleteEdge 1 2).verts := by
        simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, prism3, mem_eraseSorted]; omega
      have h2 : p ∉ wheel4.verts := by simp [wheel4]; omega
      rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
    · have h1 : p ∉ ((prism3.applyYDelta 0 1 2 3 hw).deleteEdge 1 2).verts := by
        simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, prism3, mem_eraseSorted]; omega
      have h2 : p ∉ wheel4.verts := by simp [wheel4]; omega
      rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]

/-- Helper: Y-Δ at vertex `1` of `wheel4` followed by 2 parallel merges equals `k4On 2 3 4 5`. -/
private theorem wheel4_yd1_to_k4 (hw : wheel4.IsWye 1 2 3 4) :
    ((wheel4.applyYDelta 1 2 3 4 hw).deleteEdge 2 3).deleteEdge 3 4 = k4On 2 3 4 5 := by
  ext p
  · by_cases hlt : p < 6
    · have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, k4On,
          mem_eraseSorted, mem_insertSorted]
    · simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, k4On,
        mem_eraseSorted, mem_insertSorted]; omega
  · rename_i q
    by_cases hp : p < 6 <;> by_cases hq : q < 6
    · simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, k4On]
      have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
      have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have h1 : q ∉ (((wheel4.applyYDelta 1 2 3 4 hw).deleteEdge 2 3).deleteEdge 3 4).verts := by
        simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, mem_eraseSorted]; omega
      have h2 : q ∉ (k4On 2 3 4 5).verts := by simp [k4On, mem_insertSorted]; omega
      rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
    · have h1 : p ∉ (((wheel4.applyYDelta 1 2 3 4 hw).deleteEdge 2 3).deleteEdge 3 4).verts := by
        simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, mem_eraseSorted]; omega
      have h2 : p ∉ (k4On 2 3 4 5).verts := by simp [k4On, mem_insertSorted]; omega
      rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
    · have h1 : p ∉ (((wheel4.applyYDelta 1 2 3 4 hw).deleteEdge 2 3).deleteEdge 3 4).verts := by
        simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, mem_eraseSorted]; omega
      have h2 : p ∉ (k4On 2 3 4 5).verts := by simp [k4On, mem_insertSorted]; omega
      rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]

/-- **Theorem 4b**: `Prism₃` reduces using `3` pure Y-Δ moves (`Prism₃ → W₄ → K₄ → K₁`). -/
theorem prism3_pureYD_3 : CanReducePureYDIn prism3 3 := by
  have hw0 : prism3.IsWye 0 1 2 3 := by
    refine ⟨by decide, by omega, by omega, by omega, by omega, by omega, by omega,
      by decide, by decide, by decide, ?_⟩
    intro z hz1 hz2 hz3
    by_cases hlt : z < 6
    · have : z = 0 ∨ z = 4 ∨ z = 5 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · have hnot : z ∉ prism3.verts := by simp [prism3]; omega
      exact Multigraph.mult_eq_zero_of_not_mem_right _ hnot
  apply CanReducePureYDIn.yd (.yDelta prism3 0 1 2 3 hw0)
  apply CanReducePureYDIn.sp (.parallelMerge (prism3.applyYDelta 0 1 2 3 hw0) 1 2 (by omega)
    (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, prism3, isPrism3Edge]))
  rw [prism3_yd0_to_wheel4 hw0]
  have hw1 : wheel4.IsWye 1 2 3 4 := by
    refine ⟨by decide, by omega, by omega, by omega, by omega, by omega, by omega,
      by decide, by decide, by decide, ?_⟩
    intro z hz2 hz3 hz4
    by_cases hlt : z < 6
    · have : z = 0 ∨ z = 1 ∨ z = 5 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · have hnot : z ∉ wheel4.verts := by simp [wheel4]; omega
      exact Multigraph.mult_eq_zero_of_not_mem_right _ hnot
  apply CanReducePureYDIn.yd (.yDelta wheel4 1 2 3 4 hw1)
  apply CanReducePureYDIn.sp (.parallelMerge (wheel4.applyYDelta 1 2 3 4 hw1) 2 3 (by omega)
    (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge]))
  apply CanReducePureYDIn.sp (.parallelMerge ((wheel4.applyYDelta 1 2 3 4 hw1).deleteEdge 2 3) 3 4 (by omega)
    (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge]))
  rw [wheel4_yd1_to_k4 hw1]
  exact k4On_canReducePureYDIn_1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Helper: `applyYDelta` is invariant under any permutation of the 3 neighbors `(a, b, c)`. -/
private theorem applyYDelta_eq_of_isWye {G : Multigraph} {v a b c a' b' c' : Nat}
    (hw1 : G.IsWye v a b c) (hw2 : G.IsWye v a' b' c') :
    G.applyYDelta v a b c hw1 = G.applyYDelta v a' b' c' hw2 := by
  have hmem : ∀ z : Nat, (z = a ∨ z = b ∨ z = c) ↔ (z = a' ∨ z = b' ∨ z = c') := by
    intro z
    constructor
    · rintro (rfl | rfl | rfl)
      · by_cases h : z = a' ∨ z = b' ∨ z = c'; exact h
        have := hw2.2.2.2.2.2.2.2.2.2.2 z (by omega) (by omega) (by omega)
        have := hw1.2.2.2.2.2.2.2.1; omega
      · by_cases h : z = a' ∨ z = b' ∨ z = c'; exact h
        have := hw2.2.2.2.2.2.2.2.2.2.2 z (by omega) (by omega) (by omega)
        have := hw1.2.2.2.2.2.2.2.2.1; omega
      · by_cases h : z = a' ∨ z = b' ∨ z = c'; exact h
        have := hw2.2.2.2.2.2.2.2.2.2.2 z (by omega) (by omega) (by omega)
        have := hw1.2.2.2.2.2.2.2.2.2.1; omega
    · rintro (rfl | rfl | rfl)
      · by_cases h : z = a ∨ z = b ∨ z = c; exact h
        have := hw1.2.2.2.2.2.2.2.2.2.2 z (by omega) (by omega) (by omega)
        have := hw2.2.2.2.2.2.2.2.1; omega
      · by_cases h : z = a ∨ z = b ∨ z = c; exact h
        have := hw1.2.2.2.2.2.2.2.2.2.2 z (by omega) (by omega) (by omega)
        have := hw2.2.2.2.2.2.2.2.2.1; omega
      · by_cases h : z = a ∨ z = b ∨ z = c; exact h
        have := hw1.2.2.2.2.2.2.2.2.2.2 z (by omega) (by omega) (by omega)
        have := hw2.2.2.2.2.2.2.2.2.2.1; omega
  have hab := hw1.2.2.2.2.1; have hbc := hw1.2.2.2.2.2.1; have hca := hw1.2.2.2.2.2.2.1
  have hab' := hw2.2.2.2.2.1; have hbc' := hw2.2.2.2.2.2.1; have hca' := hw2.2.2.2.2.2.2.1
  ext p
  · rfl
  · rename_i q
    by_cases hpv : p = v
    · subst hpv
      have h1 : p ∉ (G.applyYDelta p a b c hw1).verts := by
        simp [applyYDelta, addEdge, deleteIsoVertex, mem_eraseSorted]
      have h2 : p ∉ (G.applyYDelta p a' b' c' hw2).verts := by
        simp [applyYDelta, addEdge, deleteIsoVertex, mem_eraseSorted]
      rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
    · by_cases hqv : q = v
      · subst hqv
        have h1 : q ∉ (G.applyYDelta q a b c hw1).verts := by
          simp [applyYDelta, addEdge, deleteIsoVertex, mem_eraseSorted]
        have h2 : q ∉ (G.applyYDelta q a' b' c' hw2).verts := by
          simp [applyYDelta, addEdge, deleteIsoVertex, mem_eraseSorted]
        rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
      · simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]
        simp only [hpv, hqv, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
        have hp_iff := hmem p
        have hq_iff := hmem q
        have htri_ind : ∀ (x y z : Nat), x ≠ y → y ≠ z → z ≠ x →
            ((if (p = x ∧ q = y) ∨ (p = y ∧ q = x) then 1 else 0) +
             (if (p = y ∧ q = z) ∨ (p = z ∧ q = y) then 1 else 0)) +
             (if (p = z ∧ q = x) ∨ (p = x ∧ q = z) then 1 else 0) =
            if (p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z) ∧ p ≠ q then 1 else 0 := by
          intro x y z hxy hyz hzx
          by_cases h1 : (p = x ∧ q = y) ∨ (p = y ∧ q = x)
          · have h2 : ¬((p = y ∧ q = z) ∨ (p = z ∧ q = y)) := by omega
            have h3 : ¬((p = z ∧ q = x) ∨ (p = x ∧ q = z)) := by omega
            have h4 : (p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z) ∧ p ≠ q := by omega
            simp [h1, h2, h3, h4]
          · by_cases h2 : (p = y ∧ q = z) ∨ (p = z ∧ q = y)
            · have h3 : ¬((p = z ∧ q = x) ∨ (p = x ∧ q = z)) := by omega
              have h4 : (p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z) ∧ p ≠ q := by omega
              simp [h1, h2, h3, h4]
            · by_cases h3 : (p = z ∧ q = x) ∨ (p = x ∧ q = z)
              · have h4 : (p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z) ∧ p ≠ q := by omega
                simp [h1, h2, h3, h4]
              · have h4 : ¬((p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z) ∧ p ≠ q) := by omega
                simp [h1, h2, h3, h4]
        have hsum1 := htri_ind a b c hab hbc hca
        have hsum2 := htri_ind a' b' c' hab' hbc' hca'
        have hcond :
            ((p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) ∧ p ≠ q) ↔
            ((p = a' ∨ p = b' ∨ p = c') ∧ (q = a' ∨ q = b' ∨ q = c') ∧ p ≠ q) := by
          rw [hp_iff, hq_iff]
        have hif_eq :
            (if (p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) ∧ p ≠ q then 1 else 0) =
            (if (p = a' ∨ p = b' ∨ p = c') ∧ (q = a' ∨ q = b' ∨ q = c') ∧ p ≠ q then 1 else 0) := by
          simp [hcond]
        omega

/-- Automorphism of `prism3` mapping any vertex `v ∈ {0..5}` to `0`. -/
private def prism3AutoFun (v x : Nat) : Nat :=
  match v with
  | 0 => x
  | 1 => match x with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 3 | 5 => 4 | n => n
  | 2 => match x with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3 | n => n
  | 3 => match x with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 | n => n
  | 4 => match x with | 0 => 5 | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 0 | 5 => 1 | n => n
  | _ => match x with | 0 => 4 | 1 => 5 | 2 => 3 | 3 => 1 | 4 => 2 | 5 => 0 | n => n

private def prism3AutoInv (v x : Nat) : Nat :=
  match v with
  | 0 => x
  | 1 => match x with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3 | n => n
  | 2 => match x with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 3 | 5 => 4 | n => n
  | 3 => match x with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 | n => n
  | 4 => match x with | 0 => 4 | 1 => 5 | 2 => 3 | 3 => 1 | 4 => 2 | 5 => 0 | n => n
  | _ => match x with | 0 => 5 | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 0 | 5 => 1 | n => n

private def prism3Auto (v : Nat) (hv : v < 6) : GraphIso prism3 prism3 where
  toFun := prism3AutoFun v
  invFun := prism3AutoInv v
  left_inv x hx := by
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
    simp only [prism3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  right_inv y hy := by
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
    simp only [prism3, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  map_mem x hx := by
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
    simp only [prism3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  inv_mem y hy := by
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
    simp only [prism3, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  map_mult x hx y hy := by
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
    simp only [prism3, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem wheel4_not_pureYD_1 : ¬ CanReducePureYDIn wheel4 1 := by
  intro h1
  rcases yDeltaStep_of_spReduced_canReducePureYDIn_succ wheel4_isSPReduced h1 with ⟨G', hyd, h0⟩
  cases hyd with
  | yDelta v a b c hw =>
    have hv : v ∈ wheel4.verts := hw.1
    simp only [wheel4, List.mem_cons, List.not_mem_nil, or_false] at hv
    have hdeg3 : wheel4.deg v = 3 := deg_of_isWye hw
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · -- `v = 1`: after Y-Δ at `1`, `{2, 3, 4, 5}` is a 4-clique!
      have hw1 : wheel4.IsWye 1 2 3 4 := by
        refine ⟨by decide, by omega, by omega, by omega, by omega, by omega, by omega,
          by decide, by decide, by decide, ?_⟩
        intro z hz2 hz3 hz4
        by_cases hlt : z < 6
        · have : z = 0 ∨ z = 1 ∨ z = 5 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        · exact Multigraph.mult_eq_zero_of_not_mem_right _ (by simp [wheel4]; omega)
      rw [applyYDelta_eq_of_isWye hw hw1] at h0
      exact not_canReduceIn_zero_of_clique4 (v₀ := 2) (v₁ := 3) (v₂ := 4) (v₃ := 5)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (canReduceIn_of_pureYD h0)
    · -- `v = 2`: after Y-Δ at `2`, `{1, 3, 4, 5}` is a 4-clique!
      have hw2 : wheel4.IsWye 2 1 3 5 := by
        refine ⟨by decide, by omega, by omega, by omega, by omega, by omega, by omega,
          by decide, by decide, by decide, ?_⟩
        intro z hz1 hz3 hz5
        by_cases hlt : z < 6
        · have : z = 0 ∨ z = 2 ∨ z = 4 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        · exact Multigraph.mult_eq_zero_of_not_mem_right _ (by simp [wheel4]; omega)
      rw [applyYDelta_eq_of_isWye hw hw2] at h0
      exact not_canReduceIn_zero_of_clique4 (v₀ := 1) (v₁ := 3) (v₂ := 4) (v₃ := 5)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (canReduceIn_of_pureYD h0)
    · -- `v = 3`: hub has degree 4, contradicting `deg = 3`!
      have hge4 : 4 ≤ wheel4.deg 3 :=
        deg_ge_4_of_nbrs (a := 1) (b := 2) (c := 4) (d := 5)
          (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide)
      omega
    · -- `v = 4`: after Y-Δ at `4`, `{1, 2, 3, 5}` is a 4-clique!
      have hw4 : wheel4.IsWye 4 1 3 5 := by
        refine ⟨by decide, by omega, by omega, by omega, by omega, by omega, by omega,
          by decide, by decide, by decide, ?_⟩
        intro z hz1 hz3 hz5
        by_cases hlt : z < 6
        · have : z = 0 ∨ z = 2 ∨ z = 4 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        · exact Multigraph.mult_eq_zero_of_not_mem_right _ (by simp [wheel4]; omega)
      rw [applyYDelta_eq_of_isWye hw hw4] at h0
      exact not_canReduceIn_zero_of_clique4 (v₀ := 1) (v₁ := 2) (v₂ := 3) (v₃ := 5)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (canReduceIn_of_pureYD h0)
    · -- `v = 5`: after Y-Δ at `5`, `{1, 2, 3, 4}` is a 4-clique!
      have hw5 : wheel4.IsWye 5 2 3 4 := by
        refine ⟨by decide, by omega, by omega, by omega, by omega, by omega, by omega,
          by decide, by decide, by decide, ?_⟩
        intro z hz2 hz3 hz4
        by_cases hlt : z < 6
        · have : z = 0 ∨ z = 1 ∨ z = 5 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        · exact Multigraph.mult_eq_zero_of_not_mem_right _ (by simp [wheel4]; omega)
      rw [applyYDelta_eq_of_isWye hw hw5] at h0
      exact not_canReduceIn_zero_of_clique4 (v₀ := 1) (v₁ := 2) (v₂ := 3) (v₃ := 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, wheel4, isWheel4Edge])
        (canReduceIn_of_pureYD h0)

/-- **Theorem 4c**: `Prism₃` cannot be reduced using `2` pure Y-Δ moves
(`Δ-Y` strictly beats pure `Y-Δ` + SP: `2 < 3`)! -/
theorem prism3_not_pureYD_2 : ¬ CanReducePureYDIn prism3 2 := by
  intro h2
  rcases yDeltaStep_of_spReduced_canReducePureYDIn_succ prism3_isSPReduced h2 with ⟨G₁, hyd, h1⟩
  cases hyd with
  | yDelta v a b c hw =>
    have hv : v ∈ prism3.verts := hw.1
    have hv6 : v < 6 := by
      simp only [prism3, List.mem_cons, List.not_mem_nil, or_false] at hv; omega
    let e := prism3Auto v hv6
    have hev : e.toFun v = 0 := by
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hw0 : prism3.IsWye 0 1 2 3 := by
      refine ⟨by decide, by omega, by omega, by omega, by omega, by omega, by omega,
        by decide, by decide, by decide, ?_⟩
      intro z hz1 hz2 hz3
      by_cases hlt : z < 6
      · have : z = 0 ∨ z = 4 ∨ z = 5 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      · exact Multigraph.mult_eq_zero_of_not_mem_right _ (by simp [prism3]; omega)
    -- Transport `prism3.applyYDelta v a b c hw` along `e` to `prism3.applyYDelta 0 1 2 3 hw0`!
    have hva1 : prism3.mult v a = 1 := hw.2.2.2.2.2.2.2.1
    have hvb1 : prism3.mult v b = 1 := hw.2.2.2.2.2.2.2.2.1
    have hvc1 : prism3.mult v c = 1 := hw.2.2.2.2.2.2.2.2.2.1
    have ha1 : a ∈ prism3.verts := (prism3.supported v a (by omega)).2
    have hb1 : b ∈ prism3.verts := (prism3.supported v b (by omega)).2
    have hc1 : c ∈ prism3.verts := (prism3.supported v c (by omega)).2
    have hw_img : prism3.IsWye (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c) := by
      refine ⟨e.map_mem v hv, e.ne_of_ne ha1 hv hw.2.1, e.ne_of_ne hb1 hv hw.2.2.1,
        e.ne_of_ne hc1 hv hw.2.2.2.1, e.ne_of_ne ha1 hb1 hw.2.2.2.2.1,
        e.ne_of_ne hb1 hc1 hw.2.2.2.2.2.1, e.ne_of_ne hc1 ha1 hw.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · rw [e.map_mult v hv a ha1]; exact hva1
      · rw [e.map_mult v hv b hb1]; exact hvb1
      · rw [e.map_mult v hv c hc1]; exact hvc1
      · intro z hza hzb hzc
        by_cases hz : z ∈ prism3.verts
        · have h1 := e.map_mult v hv (e.invFun z) (e.inv_mem z hz)
          rw [e.right_inv z hz] at h1; rw [h1]
          apply hw.2.2.2.2.2.2.2.2.2.2
          · intro heq; apply hza; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
          · intro heq; apply hzb; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
          · intro heq; apply hzc; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
        · exact prism3.mult_eq_zero_of_not_mem_right hz
    have hiso : GraphIso.Iso (prism3.applyYDelta v a b c hw)
        (prism3.applyYDelta (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c) hw_img) := by
      refine ⟨e.restrictErase hv rfl rfl (fun x hx y hy => ?_)⟩
      have ⟨hx1, hxv⟩ := mem_eraseSorted.mp hx
      have ⟨hy1, hyv⟩ := mem_eraseSorted.mp hy
      simp only [applyYDelta, addEdge, deleteIsoVertex, deleteEdge]
      rw [e.map_mult x hx1 y hy1]
      have hxv2 : e.toFun x ≠ e.toFun v := e.ne_of_ne hx1 hv hxv
      have hyv2 : e.toFun y ≠ e.toFun v := e.ne_of_ne hy1 hv hyv
      have hxa : e.toFun x = e.toFun a ↔ x = a := ⟨e.inj hx1 ha1, fun h => h ▸ rfl⟩
      have hxb : e.toFun x = e.toFun b ↔ x = b := ⟨e.inj hx1 hb1, fun h => h ▸ rfl⟩
      have hxc : e.toFun x = e.toFun c ↔ x = c := ⟨e.inj hx1 hc1, fun h => h ▸ rfl⟩
      have hya : e.toFun y = e.toFun a ↔ y = a := ⟨e.inj hy1 ha1, fun h => h ▸ rfl⟩
      have hyb : e.toFun y = e.toFun b ↔ y = b := ⟨e.inj hy1 hb1, fun h => h ▸ rfl⟩
      have hyc : e.toFun y = e.toFun c ↔ y = c := ⟨e.inj hy1 hc1, fun h => h ▸ rfl⟩
      simp [hxv, hyv, hxv2, hyv2, hxa, hxb, hxc, hya, hyb, hyc]
    have h1' : CanReducePureYDIn
        (prism3.applyYDelta (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c) hw_img) 1 :=
      canReducePureYDIn_of_iso hiso h1
    have hw_img0 : prism3.IsWye 0 (e.toFun a) (e.toFun b) (e.toFun c) := hev ▸ hw_img
    have heq_yd : prism3.applyYDelta (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c) hw_img =
        prism3.applyYDelta 0 1 2 3 hw0 := by
      have h1 : prism3.applyYDelta (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c) hw_img =
          prism3.applyYDelta 0 (e.toFun a) (e.toFun b) (e.toFun c) hw_img0 := by
        ext p
        · simp [applyYDelta, addEdge, deleteIsoVertex, hev]
        · simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, hev]
      rw [h1, applyYDelta_eq_of_isWye hw_img0 hw0]
    rw [heq_yd] at h1'
    have hW4 : CanReducePureYDIn wheel4 1 := by
      rw [← prism3_yd0_to_wheel4 hw0]
      exact (sp_step_preserves_pureYD_opt
        (.parallelMerge (prism3.applyYDelta 0 1 2 3 hw0) 1 2 (by omega)
          (by simp [applyYDelta, addEdge, deleteIsoVertex, deleteEdge, prism3, isPrism3Edge]))).mp h1'
    exact wheel4_not_pureYD_1 hW4

end ReduceIt.OptimalYDelta
