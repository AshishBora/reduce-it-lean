/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# Quantitative Hanani–Tutte Lemma & Sharp $c^* = 1/2$ ($m^2 \le S_A S_B$) Electroid Theorem

Standalone Lean 4 formalization (zero external dependencies, zero `sorry`s, standard axioms only)
over an arbitrary ordered field `K` (`[Lean.Grind.Field K] [LE K] [LT K]
[Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]`) of the breakthrough proof resolving
`OPEN-ELECTROID-HALF`:

1. **Combinatorics of $K_{3,3}$ Edges, Independent Pairs, and $K_{2,2}$ Quads:**
   - `Edge := Fin 3 × Fin 3`, `Indep e f := e.1 ≠ f.1 ∧ e.2 ≠ f.2`, `Quad := Fin 3 × Fin 3`
     (representing the omitted vertex `(a₀, b₀)` of a $K_{2,2}$ sub-quadruple).
   - `quadOf_indepOf_injective`: For each edge `e`, its 4 independent edges `indepOf e k`
     (`k : Fin 4`) lie in **4 pairwise distinct** $K_{2,2}$ quads.
   - `sevenQuads_injective`: For any independent pair `(e, f)`, the **7 pairs** `(e, f)`,
     `(e, f_k)` (`k = 2, 3, 4`), and `(e_j, f)` (`j = 2, 3, 4`) lie in **7 pairwise distinct**
     $K_{2,2}$ quads.
2. **Facet Lemma (`facet_lemma`):**
   - For any finite probability distribution `(w, σ)` over even-parity sign vectors
     `σ i : Fin 4 → Int` (`σ i 0 * σ i 1 * σ i 2 * σ i 3 = 1`, `σ i k ∈ {-1, 1}`), its
     expectation `r k = ∑ i, w i * σ i k` satisfies `-1 ≤ r k ≤ 1` for all `k` and
     `∑ k : Fin 4, ε k * r k ≤ 2` for every odd-parity sign vector `ε : Fin 4 → Int`.
3. **Quantitative Hanani–Tutte Theorem (`quantitative_hanani_tutte`):**
   - Given any symmetric reference parity matrix `c : Edge → Edge → Bool` with odd total crossing
     parity over the 18 unordered independent pairs, and correlation vectors `r e : Edge → K`
     satisfying the Facet Lemma on the 4 edges independent of `e`, setting
     `q e f := (1 - (if c e f then -1 else 1) * r e f * r f e) / 2` yields:
     `1 ≤ ∑_{Q : Quad} max(q(Q.pair1), q(Q.pair2))`.
4. **Sharp Master Cross-Ratio & Exact $c^* = 1/2$ Deduction (`sharp_master_cross_ratio_and_half`):**
   - Combining `quantitative_hanani_tutte` with the Intersecting-Grove Bound
     `q e f ≤ (C_A e.1 f.1 * C_B e.2 f.2) / (C_AB e * C_AB f)` for `C_AB e ≥ m > 0` yields:
     1. **Sharp Master Cross-Ratio Inequality:**
        `1 ≤ ∑_{Q : Quad} (C_{a1 a2} * C_{b1 b2}) / min(C(Q.pair1), C(Q.pair2))`
     2. **Exact Geometric Bound ($c_{\text{geo}}^* = 1$):** `m * m ≤ S_A * S_B`
     3. **Exact Linear Bound ($c^* = 1/2$):** `2 * m ≤ S_A + S_B` (i.e. `m ≤ (1 / 2) * (S_A + S_B)`),
        matching `planar_k33_crossing_achieves_half` in `ElectroidK6C1.lean` with zero gap.
-/

set_option autoImplicit false

universe u

namespace ReduceIt
namespace ElectroidK6Half

/-! ### 1. Ordered Field & Finite-Sum Helpers -/

section FieldHelpers

variable {K : Type u} [Lean.Grind.Field K]

private theorem div_eq_mul_inv (a b : K) : a / b = a * b⁻¹ :=
  Lean.Grind.Field.div_eq_mul_inv a b

/-- Finite sum over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

private theorem sumFin_add {n : Nat} (f g : Fin n → K) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ n ih =>
    simp only [sumFin, ih]
    grind

private theorem sumFin_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ n ih =>
    simp only [sumFin, ih]
    grind

private theorem sumFin_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ n ih =>
    simp only [sumFin, ih]
    grind

/-- Finite sum over a `List`. -/
def sumList {α : Type _} (l : List α) (f : α → K) : K :=
  match l with
  | [] => 0
  | x :: xs => f x + sumList xs f

private theorem sumList_div {α : Type _} (l : List α) (f : α → K) (c : K) :
    sumList l (fun x => f x / c) = sumList l f / c := by
  induction l with
  | nil => simp only [sumList, div_eq_mul_inv]; grind
  | cons x xs ih =>
    simp only [sumList]
    rw [ih, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    grind

private theorem sumList_erase_add {α : Type _} [DecidableEq α] (l : List α) (a : α) (f : α → K)
    (ha : a ∈ l) : f a + sumList (l.erase a) f = sumList l f := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [sumList, List.erase_cons_head]
    · have hmem : a ∈ xs := by
        cases ha with
        | head => exact absurd rfl hxa
        | tail _ h => exact h
      have hbeq : (x == a) = false := beq_false_of_ne hxa
      have herase : (x :: xs).erase a = x :: xs.erase a := by
        simp [List.erase, hbeq]
      rw [herase]
      simp only [sumList]
      have hrec := ih hmem
      grind

end FieldHelpers

section OrderedFieldHelpers

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

private theorem mul_le_mul_of_nonneg_left {a b c : K} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  by_cases h1 : a = b
  · subst h1; exact Lean.Grind.Preorder.le_refl _
  · by_cases h2 : c = 0
    · subst h2; simp only [Lean.Grind.Semiring.zero_mul]; exact Lean.Grind.Preorder.le_refl _
    · have ha : a < b := by grind
      have hc' : 0 < c := by grind
      have hlt : c * a < c * b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left ha hc'
      grind

private theorem mul_le_mul_of_nonneg_right {a b c : K} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h := mul_le_mul_of_nonneg_left hab hc
  have h1 : c * a = a * c := Lean.Grind.CommSemiring.mul_comm c a
  have h2 : c * b = b * c := Lean.Grind.CommSemiring.mul_comm c b
  rw [h1, h2] at h
  exact h

private theorem mul_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := mul_le_mul_of_nonneg_left hb ha
  have h0 : a * 0 = 0 := Lean.Grind.Semiring.mul_zero a
  rw [h0] at h
  exact h

private theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hb ha
  have h0 : a * 0 = 0 := Lean.Grind.Semiring.mul_zero a
  rw [h0] at h
  exact h

private theorem zero_lt_one : (0 : K) < 1 :=
  Lean.Grind.OrderedRing.zero_lt_one

private theorem zero_lt_two : (0 : K) < 2 := by
  have h1 : (0 : K) < 1 := zero_lt_one
  grind

private theorem inv_pos {a : K} (ha : 0 < a) : (0 : K) < a⁻¹ := by
  apply Classical.byContradiction
  intro h
  have hle : a⁻¹ ≤ 0 := by grind
  have hmul : a * a⁻¹ ≤ a * 0 := mul_le_mul_of_nonneg_left hle (by grind)
  have h1 : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have h0 : a * 0 = 0 := Lean.Grind.Semiring.mul_zero a
  rw [h1, h0] at hmul
  have hlt : (0 : K) < 1 := zero_lt_one
  grind

private theorem div_le_div_of_nonneg_right {a b c : K} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hinv : (0 : K) ≤ c⁻¹ := by have := inv_pos hc; grind
  exact mul_le_mul_of_nonneg_right hab hinv

private theorem div_le_div_of_nonneg_left {a b c : K} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := by grind
  have hbc_pos : 0 < b * c := mul_pos hb hc
  have hinv_le : c⁻¹ ≤ b⁻¹ := by
    have hmul : b * (b * c)⁻¹ ≤ c * (b * c)⁻¹ :=
      mul_le_mul_of_nonneg_right hbc (by have := inv_pos hbc_pos; grind)
    have hb0 : b ≠ 0 := by grind
    have hc0 : c ≠ 0 := by grind
    have hL : b * (b * c)⁻¹ = c⁻¹ := by grind
    have hR : c * (b * c)⁻¹ = b⁻¹ := by grind
    rw [hL, hR] at hmul
    exact hmul
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hinv_le ha

private theorem div_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (by have := inv_pos hb; grind)

private theorem le_div_iff {a b c : K} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hc0 : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (by grind : (0 : K) ≤ c)
    have h2 : (b / c) * c = b := by grind
    rw [h2] at h1
    exact h1
  · intro h
    have hinv : (0 : K) ≤ c⁻¹ := by have := inv_pos hc; grind
    have h1 := mul_le_mul_of_nonneg_right h hinv
    have h2 : (a * c) * c⁻¹ = a := by grind
    have h3 : b * c⁻¹ = b / c := (div_eq_mul_inv b c).symm
    rw [h2, h3] at h1
    exact h1

private theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact mul_nonneg ha ha
  · have hneg : 0 ≤ -a := by grind
    have h := mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by grind
    rw [heq] at h
    exact h

/-- Maximum of two elements in an ordered field. -/
noncomputable def maxK (a b : K) : K :=
  open Classical in if a ≤ b then b else a

/-- Minimum of two elements in an ordered field. -/
noncomputable def minK (a b : K) : K :=
  open Classical in if a ≤ b then a else b

/-- Absolute value in an ordered field. -/
noncomputable def absK (a : K) : K :=
  open Classical in if a < 0 then -a else a

private theorem le_maxK_left (a b : K) : a ≤ maxK a b := by
  unfold maxK; split <;> grind

private theorem le_maxK_right (a b : K) : b ≤ maxK a b := by
  unfold maxK; split <;> grind

omit [Lean.Grind.Field K] [LT K] [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] in
private theorem maxK_le {a b c : K} (ha : a ≤ c) (hb : b ≤ c) : maxK a b ≤ c := by
  unfold maxK; split <;> grind

private theorem minK_le_left (a b : K) : minK a b ≤ a := by
  unfold minK; split <;> grind

private theorem minK_le_right (a b : K) : minK a b ≤ b := by
  unfold minK; split <;> grind

omit [Lean.Grind.Field K] [LT K] [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] in
private theorem le_minK {a b c : K} (ha : c ≤ a) (hb : c ≤ b) : c ≤ minK a b := by
  unfold minK; split <;> grind

private theorem absK_nonneg (a : K) : 0 ≤ absK a := by
  unfold absK; split <;> grind

private theorem absK_le_iff {a b : K} : absK a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  unfold absK; split <;> grind

private theorem mul_le_absK_mul_absK (a b : K) : a * b ≤ absK a * absK b := by
  unfold absK
  split <;> split
  · have : (-a) * (-b) = a * b := by grind
    rw [this]; exact Lean.Grind.Preorder.le_refl _
  · have ha : 0 ≤ -a := by grind
    have hb : 0 ≤ b := by grind
    have h1 : 0 ≤ (-a) * b := mul_nonneg ha hb
    have h2 : a * b = -((-a) * b) := by grind
    grind
  · have ha : 0 ≤ a := by grind
    have hb : 0 ≤ -b := by grind
    have h1 : 0 ≤ a * (-b) := mul_nonneg ha hb
    have h2 : a * b = -(a * (-b)) := by grind
    grind
  · exact Lean.Grind.Preorder.le_refl _

private theorem neg_mul_le_absK_mul_absK (a b : K) : -(a * b) ≤ absK a * absK b := by
  have h := mul_le_absK_mul_absK (-a) b
  have h1 : (-a) * b = -(a * b) := by grind
  have h2 : absK (-a) = absK a := by unfold absK; split <;> split <;> grind
  rw [h1, h2] at h
  exact h

private theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Lean.Grind.Preorder.le_refl _
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    grind

private theorem sumList_le_sumList {α : Type _} (l : List α) (f g : α → K)
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => exact Lean.Grind.Preorder.le_refl _
  | cons x xs ih =>
    simp only [sumList]
    have h1 : f x ≤ g x := h x (List.Mem.head _)
    have h2 : sumList xs f ≤ sumList xs g := ih (fun y hy => h y (List.Mem.tail _ hy))
    grind

private theorem sumList_nonneg {α : Type _} (l : List α) (f : α → K)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumList l f := by
  induction l with
  | nil => exact Lean.Grind.Preorder.le_refl _
  | cons x xs ih =>
    simp only [sumList]
    have h1 := h x (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    grind

private theorem sumList_subset_le {α : Type _} [DecidableEq α] (s l : List α) (f : α → K)
    (hnodup : s.Nodup) (hsub : ∀ x ∈ s, x ∈ l) (hnonneg : ∀ x ∈ l, 0 ≤ f x) :
    sumList s f ≤ sumList l f := by
  induction s generalizing l with
  | nil => exact sumList_nonneg l f hnonneg
  | cons x xs ih =>
    have hx_not_in_xs : x ∉ xs := (List.nodup_cons.mp hnodup).1
    have hxs_nodup : xs.Nodup := (List.nodup_cons.mp hnodup).2
    have hx_in_l : x ∈ l := hsub x (List.Mem.head _)
    have hxs_sub : ∀ y ∈ xs, y ∈ l.erase x := by
      intro y hy
      have hyx : y ≠ x := fun h => hx_not_in_xs (h ▸ hy)
      exact (List.mem_erase_of_ne hyx).mpr (hsub y (List.Mem.tail _ hy))
    have hnonneg' : ∀ y ∈ l.erase x, 0 ≤ f y := fun y hy =>
      hnonneg y (List.mem_of_mem_erase hy)
    have hrec := ih (l.erase x) hxs_nodup hxs_sub hnonneg'
    have hsplit := sumList_erase_add l x f hx_in_l
    simp only [sumList]
    grind

end OrderedFieldHelpers

/-! ### 2. Combinatorics of $K_{3,3}$ Edges, Independent Pairs, and $K_{2,2}$ Quads -/

/-- Decidability of universal quantification over product types when curried is decidable. -/
private instance instDecidableForallProd {α β : Type _} {P : α × β → Prop}
    [Decidable (∀ a b, P (a, b))] : Decidable (∀ p : α × β, P p) :=
  decidable_of_iff (∀ a b, P (a, b)) ⟨fun h ⟨a, b⟩ => h a b, fun h a b => h (a, b)⟩

/-- Edges of $K_{3,3}$, indexed as `(a, b) ∈ Fin 3 × Fin 3`. -/
abbrev Edge := Fin 3 × Fin 3

/-- The 9 $K_{2,2}$ sub-quadruples of $K_{3,3}$, each uniquely represented by its
omitted vertex `(a₀, b₀) ∈ Fin 3 × Fin 3`. -/
abbrev Quad := Fin 3 × Fin 3

/-- Two edges of $K_{3,3}$ are independent (vertex-disjoint) iff they share neither endpoint. -/
def Indep (e f : Edge) : Prop := e.1 ≠ f.1 ∧ e.2 ≠ f.2

instance (e f : Edge) : Decidable (Indep e f) :=
  inferInstanceAs (Decidable (e.1 ≠ f.1 ∧ e.2 ≠ f.2))

/-- The two elements of `Fin 3` distinct from `x`, in increasing order. -/
def otherTwo (x : Fin 3) : Fin 2 → Fin 3
  | 0 => if x = 0 then 1 else 0
  | 1 => if x = 2 then 1 else 2

/-- The unique third element of `Fin 3` distinct from `x` and `y` (when `x ≠ y`). -/
def third (x y : Fin 3) : Fin 3 :=
  ⟨(6 - x.val - y.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- The $K_{2,2}$ quad spanned by an independent pair `(e, f)`, given by its omitted vertex. -/
def quadOf (e f : Edge) : Quad :=
  (third e.1 f.1, third e.2 f.2)

/-- First matching pair of a $K_{2,2}$ quad `Q = (a₀, b₀)`. -/
def quadPair1 (Q : Quad) : Edge × Edge :=
  ((otherTwo Q.1 0, otherTwo Q.2 0), (otherTwo Q.1 1, otherTwo Q.2 1))

/-- Second matching pair of a $K_{2,2}$ quad `Q = (a₀, b₀)`. -/
def quadPair2 (Q : Quad) : Edge × Edge :=
  ((otherTwo Q.1 0, otherTwo Q.2 1), (otherTwo Q.1 1, otherTwo Q.2 0))

/-- Enumeration of the 4 edges independent of `e`. -/
def indepOf (e : Edge) : Fin 4 → Edge
  | 0 => (otherTwo e.1 0, otherTwo e.2 0)
  | 1 => (otherTwo e.1 0, otherTwo e.2 1)
  | 2 => (otherTwo e.1 1, otherTwo e.2 0)
  | 3 => (otherTwo e.1 1, otherTwo e.2 1)

/-- Index `k : Fin 4` such that `indepOf e k = f` (when `Indep e f`). -/
def indepIdx (e f : Edge) : Fin 4 :=
  if indepOf e 0 = f then 0
  else if indepOf e 1 = f then 1
  else if indepOf e 2 = f then 2
  else 3

/-- The 3 elements of `Fin 4` other than `k₀`, in increasing order. -/
def otherThree (k₀ : Fin 4) : Fin 3 → Fin 4
  | 0 => if k₀ = 0 then 1 else 0
  | 1 => if k₀.val ≤ 1 then 2 else 1
  | 2 => if k₀.val ≤ 2 then 3 else 2

/-- The 7 $K_{2,2}$ quads associated with an independent pair `(e, f)`:
`quadOf e f`, the 3 other quads containing `e`, and the 3 other quads containing `f`. -/
def sevenQuads (e f : Edge) : Fin 7 → Quad
  | 0 => quadOf e f
  | 1 => quadOf e (indepOf e (otherThree (indepIdx e f) 0))
  | 2 => quadOf e (indepOf e (otherThree (indepIdx e f) 1))
  | 3 => quadOf e (indepOf e (otherThree (indepIdx e f) 2))
  | 4 => quadOf (indepOf f (otherThree (indepIdx f e) 0)) f
  | 5 => quadOf (indepOf f (otherThree (indepIdx f e) 1)) f
  | 6 => quadOf (indepOf f (otherThree (indepIdx f e) 2)) f

/-- Canonical index of an edge in `Fin 9`. -/
def edgeIdx (e : Edge) : Fin 9 :=
  ⟨e.1.val * 3 + e.2.val, by omega⟩

/-- All 9 edges of $K_{3,3}$. -/
def allEdges : List Edge :=
  (List.finRange 3).flatMap (fun a => (List.finRange 3).map (fun b => (a, b)))

/-- All 9 $K_{2,2}$ quads of $K_{3,3}$. -/
def allQuads : List Quad := allEdges

/-- All 18 canonical unordered independent pairs `(e, f)` with `edgeIdx e < edgeIdx f`. -/
def allIndepPairs : List (Edge × Edge) :=
  allEdges.flatMap (fun e =>
    (allEdges.filter (fun f => decide (edgeIdx e < edgeIdx f ∧ Indep e f))).map (fun f => (e, f)))

theorem allIndepPairs_length : allIndepPairs.length = 18 := by decide

theorem allQuads_length : allQuads.length = 9 := by decide

theorem mem_allQuads (Q : Quad) : Q ∈ allQuads := by
  revert Q; decide

theorem mem_allEdges (e : Edge) : e ∈ allEdges := by
  revert e; decide

theorem indep_symm {e f : Edge} (h : Indep e f) : Indep f e :=
  ⟨h.1.symm, h.2.symm⟩

theorem quadOf_symm (e f : Edge) : quadOf e f = quadOf f e := by
  revert e f; decide

theorem indepOf_indep (e : Edge) (k : Fin 4) : Indep e (indepOf e k) := by
  revert e k; decide

theorem indepOf_injective (e : Edge) :
    ∀ k₁ k₂ : Fin 4, indepOf e k₁ = indepOf e k₂ → k₁ = k₂ := by
  revert e; decide

theorem indepOf_indepIdx (e f : Edge) (h : Indep e f) :
    indepOf e (indepIdx e f) = f := by
  revert e f; decide

theorem quadPair1_indep (Q : Quad) : Indep (quadPair1 Q).1 (quadPair1 Q).2 := by
  revert Q; decide

theorem quadPair2_indep (Q : Quad) : Indep (quadPair2 Q).1 (quadPair2 Q).2 := by
  revert Q; decide

theorem quadPair1_quadOf (Q : Quad) : quadOf (quadPair1 Q).1 (quadPair1 Q).2 = Q := by
  revert Q; decide

theorem quadPair2_quadOf (Q : Quad) : quadOf (quadPair2 Q).1 (quadPair2 Q).2 = Q := by
  revert Q; decide

/-- Every independent pair `(e, f)` matches one of the two matching pairs of `quadOf e f`
(up to symmetry). -/
theorem indep_eq_quadPair (e f : Edge) (h : Indep e f) :
    let Q := quadOf e f
    (e, f) = quadPair1 Q ∨ (f, e) = quadPair1 Q ∨
    (e, f) = quadPair2 Q ∨ (f, e) = quadPair2 Q := by
  revert e f; decide

/-- **4-Distinct-Quads Lemma:** For every edge `e`, its 4 independent edges lie in
4 pairwise distinct $K_{2,2}$ quads. -/
theorem quadOf_indepOf_injective (e : Edge) :
    ∀ k₁ k₂ : Fin 4, quadOf e (indepOf e k₁) = quadOf e (indepOf e k₂) → k₁ = k₂ := by
  revert e; decide

/-- **7-Distinct-Quads Lemma:** For every independent pair `(e, f)`, the 7 pairs
`(e, f)`, `(e, f_k)` (`k = 2, 3, 4`), and `(e_j, f)` (`j = 2, 3, 4`) lie in
7 pairwise distinct $K_{2,2}$ quads. -/
theorem sevenQuads_injective (e f : Edge) (h : Indep e f) :
    ∀ i j : Fin 7, sevenQuads e f i = sevenQuads e f j → i = j := by
  revert e f; decide

theorem otherThree_ne (k₀ : Fin 4) (i : Fin 3) : otherThree k₀ i ≠ k₀ := by
  revert k₀ i; decide

theorem sum4_eq_pick_add_otherThree {K : Type u} [Lean.Grind.Field K]
    (g : Fin 4 → K) (k₀ : Fin 4) :
    g 0 + g 1 + g 2 + g 3 =
      g k₀ + (g (otherThree k₀ 0) + g (otherThree k₀ 1) + g (otherThree k₀ 2)) := by
  match k₀ with
  | ⟨0, _⟩ => simp [otherThree]; grind
  | ⟨1, _⟩ => simp [otherThree]; grind
  | ⟨2, _⟩ => simp [otherThree]; grind
  | ⟨3, _⟩ => simp [otherThree]; grind

theorem mem_allIndepPairs_indep {p : Edge × Edge} (hp : p ∈ allIndepPairs) :
    Indep p.1 p.2 := by
  revert p; decide

/-! ### 3. Mod-2 Parity Helpers for Independent Pairs -/

/-- XOR of a list of booleans. -/
def xorList (l : List Bool) : Bool :=
  l.foldl xor false

private theorem foldl_xor_eq (l : List Bool) (acc : Bool) :
    l.foldl xor acc = (acc ^^ xorList l) := by
  induction l generalizing acc with
  | nil => simp [xorList]
  | cons x xs ih =>
    simp only [xorList, List.foldl]
    rw [ih (acc ^^ x), ih (false ^^ x)]
    cases acc <;> cases x <;> cases xorList xs <;> rfl

private theorem xorList_cons (b : Bool) (l : List Bool) :
    xorList (b :: l) = (b ^^ xorList l) := by
  simp only [xorList, List.foldl, Bool.false_xor]
  exact foldl_xor_eq l b

private theorem xorList_append (l₁ l₂ : List Bool) :
    xorList (l₁ ++ l₂) = (xorList l₁ ^^ xorList l₂) := by
  induction l₁ with
  | nil => simp [xorList]
  | cons x xs ih =>
    simp only [List.cons_append, xorList_cons, ih]
    cases x <;> cases xorList xs <;> cases xorList l₂ <;> rfl

private theorem xorList_map_xor {α : Type _} (l : List α) (f g : α → Bool) :
    xorList (l.map (fun x => f x ^^ g x)) = (xorList (l.map f) ^^ xorList (l.map g)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, xorList_cons, ih]
    cases f x <;> cases g x <;> cases xorList (xs.map f) <;> cases xorList (xs.map g) <;> rfl

private theorem xorList_perm {α : Type _} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → Bool) :
    xorList (l₁.map f) = xorList (l₂.map f) := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, xorList_cons, ih]
  | swap x y l =>
    simp only [List.map_cons, xorList_cons]
    cases f x <;> cases f y <;> cases xorList (l.map f) <;> rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- XOR over `Fin 4`. -/
def xor4 (f : Fin 4 → Bool) : Bool :=
  f 0 ^^ (f 1 ^^ (f 2 ^^ f 3))

/-- Total mod-2 parity over all 18 canonical unordered independent pairs. -/
def indepPairXor (g : Edge → Edge → Bool) : Bool :=
  xorList (allIndepPairs.map (fun p => g p.1 p.2))

/-- Total mod-2 parity over all 9 edges. -/
def edgeXor (g : Edge → Bool) : Bool :=
  xorList (allEdges.map g)

private def orderedIndepFromPairs : List (Edge × Edge) :=
  allIndepPairs.flatMap (fun p => [p, (p.2, p.1)])

private def orderedIndepFromEdges : List (Edge × Edge) :=
  allEdges.flatMap (fun e => (List.finRange 4).map (fun k => (e, indepOf e k)))

private theorem orderedIndep_perm : orderedIndepFromPairs.Perm orderedIndepFromEdges := by
  rw [List.perm_iff_count]
  intro p
  revert p; decide

private theorem indepPairXor_symm_sum (m : Edge → Edge → Bool) :
    indepPairXor (fun e f => m e f ^^ m f e) =
      edgeXor (fun e => xor4 (fun k => m e (indepOf e k))) := by
  have hL : indepPairXor (fun e f => m e f ^^ m f e) =
      xorList (orderedIndepFromPairs.map (fun p => m p.1 p.2)) := by
    unfold indepPairXor orderedIndepFromPairs
    generalize allIndepPairs = ps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, xorList_cons, xorList_append,
        List.map_nil, ih]
      simp only [xorList]
      cases m p.1 p.2 <;> cases m p.2 p.1 <;>
        cases (List.flatMap (fun p => [p, (p.2, p.1)]) rest |>.map (fun p => m p.1 p.2)).foldl xor false <;> rfl
  have hR : edgeXor (fun e => xor4 (fun k => m e (indepOf e k))) =
      xorList (orderedIndepFromEdges.map (fun p => m p.1 p.2)) := by
    unfold edgeXor orderedIndepFromEdges
    generalize allEdges = es
    induction es with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, xorList_cons, xorList_append, ih]
      have h4 : xor4 (fun k => m e (indepOf e k)) =
          xorList (((List.finRange 4).map (fun k => (e, indepOf e k))).map (fun p => m p.1 p.2)) := by
        simp [xor4, List.finRange, xorList]
      rw [h4]
  rw [hL, hR]
  exact xorList_perm orderedIndep_perm (fun p => m p.1 p.2)

private theorem exists_of_xorList_true {α : Type _} (l : List α) (f : α → Bool)
    (h : xorList (l.map f) = true) : ∃ x ∈ l, f x = true := by
  induction l with
  | nil => simp [xorList] at h
  | cons x xs ih =>
    simp only [List.map_cons, xorList_cons] at h
    cases hx : f x
    · rw [hx] at h
      simp only [Bool.false_xor] at h
      obtain ⟨y, hy, hfy⟩ := ih h
      exact ⟨y, List.Mem.tail _ hy, hfy⟩
    · exact ⟨x, List.Mem.head _, hx⟩

/-! ### 4. Facet Lemma (`facet_lemma`) -/

section FacetLemma

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

/-- Predicate that an integer is a sign in `{-1, +1}`. -/
def IsSign (s : Int) : Prop := s = 1 ∨ s = -1

/-- Predicate that a 4-tuple of signs has even parity (`∏ σ_k = 1`). -/
def IsEvenSign (σ : Fin 4 → Int) : Prop :=
  (∀ k : Fin 4, IsSign (σ k)) ∧ σ 0 * σ 1 * σ 2 * σ 3 = 1

/-- Predicate that a 4-tuple of signs has odd parity (`∏ ε_k = -1`). -/
def IsOddSign (ε : Fin 4 → Int) : Prop :=
  (∀ k : Fin 4, IsSign (ε k)) ∧ ε 0 * ε 1 * ε 2 * ε 3 = -1

/-- Embed a sign `s ∈ {-1, +1}` into `K`. -/
def signK (s : Int) : K :=
  if s = 1 then 1 else -1

omit [LE K] [LT K] [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] in
private theorem signK_mul {a b : Int} (ha : IsSign a) (hb : IsSign b) :
    (signK (K := K) a) * signK b = signK (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [signK] <;> grind

private theorem signK_bounds {a : Int} (ha : IsSign a) :
    -(1 : K) ≤ signK (K := K) a ∧ signK (K := K) a ≤ 1 := by
  have h1 : (0 : K) < 1 := zero_lt_one
  rcases ha with rfl | rfl <;> simp [signK] <;> grind

/-- Pointwise inner product of an odd-parity sign vector and an even-parity sign vector is `≤ 2`. -/
theorem odd_even_dot_le_two (ε σ : Fin 4 → Int) (hε : IsOddSign ε) (hσ : IsEvenSign σ) :
    (signK (K := K) (ε 0)) * signK (σ 0) + signK (ε 1) * signK (σ 1) +
    signK (ε 2) * signK (σ 2) + signK (ε 3) * signK (σ 3) ≤ 2 := by
  have hd : ∀ k : Fin 4, IsSign (ε k * σ k) := by
    intro k
    rcases hε.1 k with h1 | h1 <;> rcases hσ.1 k with h2 | h2 <;> simp [IsSign, h1, h2]
  have hprod : (ε 0 * σ 0) * (ε 1 * σ 1) * (ε 2 * σ 2) * (ε 3 * σ 3) = -1 := by
    have h1 := hε.2
    have h2 := hσ.2
    grind
  rw [signK_mul (hε.1 0) (hσ.1 0), signK_mul (hε.1 1) (hσ.1 1),
      signK_mul (hε.1 2) (hσ.1 2), signK_mul (hε.1 3) (hσ.1 3)]
  have h01 : (0 : K) < 1 := zero_lt_one
  rcases hd 0 with h0 | h0 <;> rcases hd 1 with h1 | h1 <;>
  rcases hd 2 with h2 | h2 <;> rcases hd 3 with h3 | h3 <;>
  rw [h0, h1, h2, h3] at hprod ⊢ <;> simp [signK] at hprod ⊢ <;> grind

/-- Expectation of a finite distribution `(w, σ)` of sign vectors in `K^4`. -/
def signExpectation (n : Nat) (w : Fin n → K) (σ : Fin n → Fin 4 → Int) (k : Fin 4) : K :=
  sumFin n (fun i => w i * signK (σ i k))

/-- **Facet Lemma:** For any finite probability distribution `(w, σ)` over even-parity sign
vectors in `{-1, +1}^4`, its expectation `r := signExpectation n w σ` satisfies:
1. `-(1 : K) ≤ r k ∧ r k ≤ 1` for every `k : Fin 4`, AND
2. `∑ k : Fin 4, signK (ε k) * r k ≤ 2` for every odd-parity sign vector `ε : Fin 4 → Int`. -/
theorem facet_lemma (n : Nat) (w : Fin n → K) (σ : Fin n → Fin 4 → Int)
    (hw_nonneg : ∀ i : Fin n, 0 ≤ w i)
    (hw_sum : sumFin n w = 1)
    (hσ : ∀ i : Fin n, IsEvenSign (σ i)) :
    (∀ k : Fin 4, -(1 : K) ≤ signExpectation n w σ k ∧ signExpectation n w σ k ≤ 1) ∧
    (∀ ε : Fin 4 → Int, IsOddSign ε →
      signK (ε 0) * signExpectation n w σ 0 +
      signK (ε 1) * signExpectation n w σ 1 +
      signK (ε 2) * signExpectation n w σ 2 +
      signK (ε 3) * signExpectation n w σ 3 ≤ 2) := by
  constructor
  · intro k
    constructor
    · have hle : sumFin n (fun i => w i * (-1 : K)) ≤ signExpectation n w σ k :=
        sumFin_le_sumFin (fun i => mul_le_mul_of_nonneg_left (signK_bounds ((hσ i).1 k)).1 (hw_nonneg i))
      rw [sumFin_mul_right, hw_sum] at hle
      grind
    · have hle : signExpectation n w σ k ≤ sumFin n (fun i => w i * (1 : K)) :=
        sumFin_le_sumFin (fun i => mul_le_mul_of_nonneg_left (signK_bounds ((hσ i).1 k)).2 (hw_nonneg i))
      rw [sumFin_mul_right, hw_sum] at hle
      grind
  · intro ε hε
    unfold signExpectation
    rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left,
        ← sumFin_add, ← sumFin_add, ← sumFin_add]
    have hpt : ∀ i : Fin n,
        signK (ε 0) * (w i * signK (σ i 0)) +
        signK (ε 1) * (w i * signK (σ i 1)) +
        signK (ε 2) * (w i * signK (σ i 2)) +
        signK (ε 3) * (w i * signK (σ i 3)) ≤ w i * (2 : K) := by
      intro i
      have hdot := odd_even_dot_le_two (K := K) ε (σ i) hε (hσ i)
      have hmul := mul_le_mul_of_nonneg_left hdot (hw_nonneg i)
      have heq : w i * (signK (ε 0) * signK (σ i 0) + signK (ε 1) * signK (σ i 1) +
            signK (ε 2) * signK (σ i 2) + signK (ε 3) * signK (σ i 3)) =
          signK (ε 0) * (w i * signK (σ i 0)) +
          signK (ε 1) * (w i * signK (σ i 1)) +
          signK (ε 2) * (w i * signK (σ i 2)) +
          signK (ε 3) * (w i * signK (σ i 3)) := by grind
      rw [heq] at hmul
      exact hmul
    have hsum := sumFin_le_sumFin hpt
    rw [sumFin_mul_right, hw_sum] at hsum
    grind

end FacetLemma

/-! ### 5. Quantitative Hanani–Tutte Theorem (`quantitative_hanani_tutte`) -/

section QuantitativeHananiTutte

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

/-- Abstract Facet-Lemma hypothesis on edge `e`'s correlation vector `r e`. -/
def SatisfiesFacet (e : Edge) (r : Edge → Edge → K) : Prop :=
  (∀ k : Fin 4, -(1 : K) ≤ r e (indepOf e k) ∧ r e (indepOf e k) ≤ 1) ∧
  (∀ ε : Fin 4 → Int, IsOddSign ε →
    signK (ε 0) * r e (indepOf e 0) +
    signK (ε 1) * r e (indepOf e 1) +
    signK (ε 2) * r e (indepOf e 2) +
    signK (ε 3) * r e (indepOf e 3) ≤ 2)

/-- Mod-2 crossing probability `q(e, f) = (1 - (-1)^{c(e,f)} r_e(f) r_f(e)) / 2`. -/
def qVal (c : Edge → Edge → Bool) (r : Edge → Edge → K) (e f : Edge) : K :=
  (1 - (if c e f then (-1 : K) else 1) * r e f * r f e) / 2

/-- Maximum of `q` over the two matching pairs of a $K_{2,2}$ quad `Q`. -/
noncomputable def quadMaxQ (c : Edge → Edge → Bool) (r : Edge → Edge → K) (Q : Quad) : K :=
  maxK (qVal c r (quadPair1 Q).1 (quadPair1 Q).2) (qVal c r (quadPair2 Q).1 (quadPair2 Q).2)

/-- Sum of a function over all 9 $K_{2,2}$ quads. -/
def sumQuad (f : Quad → K) : K :=
  sumList allQuads f

omit [LE K] [LT K] [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] in
private theorem qVal_symm (c : Edge → Edge → Bool) (r : Edge → Edge → K)
    (hc : ∀ e f, Indep e f → c e f = c f e) {e f : Edge} (h : Indep e f) :
    qVal c r e f = qVal c r f e := by
  unfold qVal
  rw [hc e f h]
  grind

private theorem qVal_le_quadMaxQ (c : Edge → Edge → Bool) (r : Edge → Edge → K)
    (hc : ∀ e f, Indep e f → c e f = c f e) {e f : Edge} (h : Indep e f) :
    qVal c r e f ≤ quadMaxQ c r (quadOf e f) := by
  unfold quadMaxQ
  rcases indep_eq_quadPair e f h with h1 | h2 | h3 | h4
  · rw [← h1]; exact le_maxK_left _ _
  · rw [qVal_symm c r hc h, ← h2]; exact le_maxK_left _ _
  · rw [← h3]; exact le_maxK_right _ _
  · rw [qVal_symm c r hc h, ← h4]; exact le_maxK_right _ _

private theorem absK_r_le_one (r : Edge → Edge → K) (hr : ∀ e, SatisfiesFacet e r)
    {e f : Edge} (h : Indep e f) : absK (r e f) ≤ 1 := by
  have hk := (hr e).1 (indepIdx e f)
  rw [indepOf_indepIdx e f h] at hk
  exact absK_le_iff.mpr hk

private theorem qVal_nonneg (c : Edge → Edge → Bool) (r : Edge → Edge → K)
    (hr : ∀ e, SatisfiesFacet e r) {e f : Edge} (h : Indep e f) :
    0 ≤ qVal c r e f := by
  have ha : absK (r e f) ≤ 1 := absK_r_le_one r hr h
  have hb : absK (r f e) ≤ 1 := absK_r_le_one r hr (indep_symm h)
  have ha0 : 0 ≤ absK (r e f) := absK_nonneg _
  have hab : absK (r e f) * absK (r f e) ≤ 1 := by
    have h1 : absK (r e f) * absK (r f e) ≤ absK (r e f) * 1 :=
      mul_le_mul_of_nonneg_left hb ha0
    grind
  unfold qVal
  apply div_nonneg _ zero_lt_two
  cases c e f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul := mul_le_absK_mul_absK (r e f) (r f e)
    grind
  · simp only [↓reduceIte]
    have hmul := neg_mul_le_absK_mul_absK (r e f) (r f e)
    grind

private theorem quadMaxQ_nonneg (c : Edge → Edge → Bool) (r : Edge → Edge → K)
    (hr : ∀ e, SatisfiesFacet e r) (Q : Quad) :
    0 ≤ quadMaxQ c r Q := by
  have h1 := qVal_nonneg c r hr (quadPair1_indep Q)
  have h2 := le_maxK_left (qVal c r (quadPair1 Q).1 (quadPair1 Q).2)
                          (qVal c r (quadPair2 Q).1 (quadPair2 Q).2)
  unfold quadMaxQ
  grind

private theorem qVal_ge_half_one_sub_abs (c : Edge → Edge → Bool) (r : Edge → Edge → K)
    (hr : ∀ e, SatisfiesFacet e r) {e f : Edge} (h : Indep e f) :
    (1 - absK (r e f)) / 2 ≤ qVal c r e f := by
  have hb : absK (r f e) ≤ 1 := absK_r_le_one r hr (indep_symm h)
  have ha0 : 0 ≤ absK (r e f) := absK_nonneg _
  have hab : absK (r e f) * absK (r f e) ≤ absK (r e f) := by
    have h1 : absK (r e f) * absK (r f e) ≤ absK (r e f) * 1 :=
      mul_le_mul_of_nonneg_left hb ha0
    grind
  unfold qVal
  apply div_le_div_of_nonneg_right _ zero_lt_two
  cases c e f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul := mul_le_absK_mul_absK (r e f) (r f e)
    grind
  · simp only [↓reduceIte]
    have hmul := neg_mul_le_absK_mul_absK (r e f) (r f e)
    grind

private theorem boolToSign_isOddSign (b : Fin 4 → Bool) (h : xor4 b = true) :
    IsOddSign (fun k => if b k then -1 else 1) := by
  constructor
  · intro k; cases b k <;> simp [IsSign]
  · unfold xor4 at h
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
    simp [h0, h1, h2, h3] at h ⊢

private theorem flip_sign_isOddSign (b : Fin 4 → Bool) (k₀ : Fin 4) (h : xor4 b = false) :
    IsOddSign (fun k => if k = k₀ then (if b k then 1 else -1) else (if b k then -1 else 1)) := by
  constructor
  · intro k; dsimp only; split <;> cases b k <;> simp [IsSign]
  · unfold xor4 at h
    match k₀ with
    | ⟨0, _⟩ =>
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
      simp [h0, h1, h2, h3] at h ⊢
    | ⟨1, _⟩ =>
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
      simp [h0, h1, h2, h3] at h ⊢
    | ⟨2, _⟩ =>
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
      simp [h0, h1, h2, h3] at h ⊢
    | ⟨3, _⟩ =>
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
      simp [h0, h1, h2, h3] at h ⊢

/-- Classical negativity bit of `x : K`. -/
noncomputable def negBit (x : K) : Bool :=
  open Classical in if x < 0 then true else false

omit [LE K] [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] in
private theorem sign_mul_eq_absK (x : K) :
    signK (if negBit x then -1 else 1) * x = absK x := by
  unfold negBit absK signK
  by_cases h : x < 0
  · simp [h]; grind
  · simp [h]; grind

omit [LE K] [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] in
private theorem flipped_sign_mul_eq_neg_absK (x : K) :
    signK (if negBit x then 1 else -1) * x = -absK x := by
  unfold negBit absK signK
  by_cases h : x < 0
  · simp [h]; grind
  · simp [h]; grind

private theorem nodup_map_of_injective {α β : Type _} {f : α → β}
    (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hl => by
    rw [List.map_cons, List.nodup_cons]
    have h1 := (List.nodup_cons.mp hl).1
    have h2 := (List.nodup_cons.mp hl).2
    refine ⟨?_, nodup_map_of_injective hinj h2⟩
    intro hmem
    obtain ⟨a', ha', heq⟩ := List.mem_map.mp hmem
    exact h1 (hinj a' a heq ▸ ha')

private theorem nodup_of_injective_fin {α : Type _} {n : Nat} (s : Fin n → α)
    (hn : (List.finRange n).Nodup)
    (hinj : ∀ i j : Fin n, s i = s j → i = j) :
    ((List.finRange n).map s).Nodup :=
  nodup_map_of_injective hinj hn

/-- **Quantitative Hanani–Tutte Theorem (`quantitative_hanani_tutte`):**
For any symmetric reference parity matrix `c` with odd total crossing parity over the 18
unordered independent pairs of $K_{3,3}$, and any correlation vectors `r e` obeying the
Facet Lemma on the 4 edges independent of `e`,
$$\sum_{Q : \mathrm{Quad}} \max\bigl(q(Q.\mathrm{pair}_1),\; q(Q.\mathrm{pair}_2)\bigr) \;\ge\; 1.$$ -/
theorem quantitative_hanani_tutte
    (c : Edge → Edge → Bool)
    (hc_symm : ∀ e f : Edge, Indep e f → c e f = c f e)
    (hc_odd : indepPairXor c = true)
    (r : Edge → Edge → K)
    (hr : ∀ e : Edge, SatisfiesFacet e r) :
    1 ≤ sumQuad (quadMaxQ c r) := by
  let m : Edge → Edge → Bool := fun e f => negBit (r e f)
  by_cases hCase1 : ∃ e : Edge, xor4 (fun k => m e (indepOf e k)) = true
  · -- Case 1: Some edge `e` has odd sign-parity; sum over its 4 distinct $K_{2,2}$ quads.
    obtain ⟨e, he_odd⟩ := hCase1
    let ε : Fin 4 → Int := fun k => if m e (indepOf e k) then -1 else 1
    have hε : IsOddSign ε := boolToSign_isOddSign (fun k => m e (indepOf e k)) he_odd
    have hfacet := (hr e).2 ε hε
    have hfacet_abs :
        absK (r e (indepOf e 0)) + absK (r e (indepOf e 1)) +
        absK (r e (indepOf e 2)) + absK (r e (indepOf e 3)) ≤ 2 := by
      simpa only [ε, m, sign_mul_eq_absK] using hfacet
    let qs : Fin 4 → Quad := fun k => quadOf e (indepOf e k)
    have hnodup : ((List.finRange 4).map qs).Nodup :=
      nodup_of_injective_fin qs (by decide) (quadOf_indepOf_injective e)
    have hsub : sumList ((List.finRange 4).map qs) (quadMaxQ c r) ≤ sumQuad (quadMaxQ c r) :=
      sumList_subset_le _ allQuads (quadMaxQ c r) hnodup
        (fun Q _ => mem_allQuads Q) (fun Q _ => quadMaxQ_nonneg c r hr Q)
    have hq_le : ∀ k : Fin 4, (1 - absK (r e (indepOf e k))) / 2 ≤ quadMaxQ c r (qs k) := fun k =>
      Lean.Grind.Preorder.le_trans
        (qVal_ge_half_one_sub_abs c r hr (indepOf_indep e k))
        (qVal_le_quadMaxQ c r hc_symm (indepOf_indep e k))
    have h0 := hq_le 0
    have h1 := hq_le 1
    have h2 := hq_le 2
    have h3 := hq_le 3
    have hsub4 : quadMaxQ c r (qs 0) + quadMaxQ c r (qs 1) +
        quadMaxQ c r (qs 2) + quadMaxQ c r (qs 3) ≤ sumQuad (quadMaxQ c r) := by
      have hexp : sumList ((List.finRange 4).map qs) (quadMaxQ c r) =
          quadMaxQ c r (qs 0) + (quadMaxQ c r (qs 1) +
            (quadMaxQ c r (qs 2) + (quadMaxQ c r (qs 3) + 0))) := rfl
      rw [hexp] at hsub
      grind
    have htwo : (0 : K) < 2 := zero_lt_two
    have h2ne : (2 : K) ≠ 0 := by grind
    have halg : (1 : K) ≤ (1 - absK (r e (indepOf e 0))) / 2 +
                          (1 - absK (r e (indepOf e 1))) / 2 +
                          (1 - absK (r e (indepOf e 2))) / 2 +
                          (1 - absK (r e (indepOf e 3))) / 2 := by
      have hnum : (2 : K) ≤ (1 - absK (r e (indepOf e 0))) +
                            (1 - absK (r e (indepOf e 1))) +
                            (1 - absK (r e (indepOf e 2))) +
                            (1 - absK (r e (indepOf e 3))) := by grind
      have hdiv := div_le_div_of_nonneg_right hnum htwo
      have hL : (2 : K) / 2 = 1 := by grind
      have hR : ((1 - absK (r e (indepOf e 0))) + (1 - absK (r e (indepOf e 1))) +
                 (1 - absK (r e (indepOf e 2))) + (1 - absK (r e (indepOf e 3)))) / 2 =
                (1 - absK (r e (indepOf e 0))) / 2 + (1 - absK (r e (indepOf e 1))) / 2 +
                (1 - absK (r e (indepOf e 2))) / 2 + (1 - absK (r e (indepOf e 3))) / 2 := by
        simp only [div_eq_mul_inv]; grind
      rw [hL, hR] at hdiv
      exact hdiv
    grind
  · -- Case 2: Every edge has even sign-parity; find an odd pair `(e*, f*)` and sum over 7 quads.
    have hall_even : ∀ e : Edge, xor4 (fun k => m e (indepOf e k)) = false := by
      intro e
      cases h : xor4 (fun k => m e (indepOf e k))
      · rfl
      · exact absurd ⟨e, h⟩ hCase1
    let M : Edge → Edge → Bool := fun e f => c e f ^^ (m e f ^^ m f e)
    have hM_xor : indepPairXor M = true := by
      have hlin : indepPairXor M = (indepPairXor c ^^ indepPairXor (fun e f => m e f ^^ m f e)) :=
        xorList_map_xor allIndepPairs (fun p => c p.1 p.2) (fun p => m p.1 p.2 ^^ m p.2 p.1)
      rw [hlin, hc_odd, indepPairXor_symm_sum]
      have hedge_false : edgeXor (fun e => xor4 (fun k => m e (indepOf e k))) = false := by
        unfold edgeXor
        have hmap : allEdges.map (fun e => xor4 (fun k => m e (indepOf e k))) =
            allEdges.map (fun _ => false) := by
          apply List.map_congr_left
          intro e _; exact hall_even e
        rw [hmap]
        decide
      rw [hedge_false]
      rfl
    obtain ⟨⟨e, f⟩, hmem, hMef⟩ := exists_of_xorList_true allIndepPairs (fun p => M p.1 p.2) hM_xor
    have hef : Indep e f := mem_allIndepPairs_indep hmem
    have hfe : Indep f e := indep_symm hef
    -- Exact formula for `qVal c r e f` when `M e f = true`.
    have hq_ef : qVal c r e f = (1 + absK (r e f) * absK (r f e)) / 2 := by
      unfold qVal absK
      simp only [M, m, negBit] at hMef
      by_cases h1 : r e f < 0 <;> by_cases h2 : r f e < 0 <;> cases hc : c e f <;>
      simp [h1, h2, hc] at hMef ⊢ <;> grind
    -- Flipped-sign Facet Lemma for `e` (at `k₀ = indepIdx e f`) and `f` (at `j₀ = indepIdx f e`).
    let k₀ := indepIdx e f
    let j₀ := indepIdx f e
    have hfacet_e :
        -absK (r e f) +
        absK (r e (indepOf e (otherThree k₀ 0))) +
        absK (r e (indepOf e (otherThree k₀ 1))) +
        absK (r e (indepOf e (otherThree k₀ 2))) ≤ 2 := by
      let εe : Fin 4 → Int := fun k =>
        if k = k₀ then (if m e (indepOf e k) then 1 else -1)
        else (if m e (indepOf e k) then -1 else 1)
      have hεe : IsOddSign εe := flip_sign_isOddSign (fun k => m e (indepOf e k)) k₀ (hall_even e)
      have hf1 := (hr e).2 εe hεe
      let g : Fin 4 → K := fun k => signK (εe k) * r e (indepOf e k)
      have hsplit := sum4_eq_pick_add_otherThree g k₀
      have hgk₀ : g k₀ = -absK (r e f) := by
        simp only [g, εe, ↓reduceIte, m]
        rw [flipped_sign_mul_eq_neg_absK, indepOf_indepIdx e f hef]
      have hg_other : ∀ i : Fin 3,
          g (otherThree k₀ i) = absK (r e (indepOf e (otherThree k₀ i))) := by
        intro i
        have hne : otherThree k₀ i ≠ k₀ := otherThree_ne k₀ i
        simp only [g, εe, hne, ↓reduceIte, m]
        exact sign_mul_eq_absK _
      rw [hgk₀, hg_other 0, hg_other 1, hg_other 2] at hsplit
      have : g 0 + g 1 + g 2 + g 3 ≤ 2 := hf1
      grind
    have hfacet_f :
        -absK (r f e) +
        absK (r f (indepOf f (otherThree j₀ 0))) +
        absK (r f (indepOf f (otherThree j₀ 1))) +
        absK (r f (indepOf f (otherThree j₀ 2))) ≤ 2 := by
      let εf : Fin 4 → Int := fun k =>
        if k = j₀ then (if m f (indepOf f k) then 1 else -1)
        else (if m f (indepOf f k) then -1 else 1)
      have hεf : IsOddSign εf := flip_sign_isOddSign (fun k => m f (indepOf f k)) j₀ (hall_even f)
      have hf1 := (hr f).2 εf hεf
      let g : Fin 4 → K := fun k => signK (εf k) * r f (indepOf f k)
      have hsplit := sum4_eq_pick_add_otherThree g j₀
      have hgj₀ : g j₀ = -absK (r f e) := by
        simp only [g, εf, ↓reduceIte, m]
        rw [flipped_sign_mul_eq_neg_absK, indepOf_indepIdx f e hfe]
      have hg_other : ∀ i : Fin 3,
          g (otherThree j₀ i) = absK (r f (indepOf f (otherThree j₀ i))) := by
        intro i
        have hne : otherThree j₀ i ≠ j₀ := otherThree_ne j₀ i
        simp only [g, εf, hne, ↓reduceIte, m]
        exact sign_mul_eq_absK _
      rw [hgj₀, hg_other 0, hg_other 1, hg_other 2] at hsplit
      have : g 0 + g 1 + g 2 + g 3 ≤ 2 := hf1
      grind
    -- Sum over the 7 pairwise distinct $K_{2,2}$ quads.
    have hnodup : ((List.finRange 7).map (sevenQuads e f)).Nodup :=
      nodup_of_injective_fin (sevenQuads e f) (by decide) (sevenQuads_injective e f hef)
    have hsub : sumList ((List.finRange 7).map (sevenQuads e f)) (quadMaxQ c r) ≤
        sumQuad (quadMaxQ c r) :=
      sumList_subset_le _ allQuads (quadMaxQ c r) hnodup
        (fun Q _ => mem_allQuads Q) (fun Q _ => quadMaxQ_nonneg c r hr Q)
    have h0 : (1 + absK (r e f) * absK (r f e)) / 2 ≤ quadMaxQ c r (sevenQuads e f 0) := by
      rw [← hq_ef]; exact qVal_le_quadMaxQ c r hc_symm hef
    have he_term : ∀ i : Fin 3,
        (1 - absK (r e (indepOf e (otherThree k₀ i)))) / 2 ≤
          quadMaxQ c r (quadOf e (indepOf e (otherThree k₀ i))) := fun i =>
      Lean.Grind.Preorder.le_trans
        (qVal_ge_half_one_sub_abs c r hr (indepOf_indep e (otherThree k₀ i)))
        (qVal_le_quadMaxQ c r hc_symm (indepOf_indep e (otherThree k₀ i)))
    have hf_term : ∀ i : Fin 3,
        (1 - absK (r f (indepOf f (otherThree j₀ i)))) / 2 ≤
          quadMaxQ c r (quadOf (indepOf f (otherThree j₀ i)) f) := fun i => by
      have hind := indepOf_indep f (otherThree j₀ i)
      have h1 := qVal_ge_half_one_sub_abs c r hr hind
      have h2 := qVal_le_quadMaxQ c r hc_symm hind
      rw [quadOf_symm] at h2
      exact Lean.Grind.Preorder.le_trans h1 h2
    have h1 := he_term 0
    have h2 := he_term 1
    have h3 := he_term 2
    have h4 := hf_term 0
    have h5 := hf_term 1
    have h6 := hf_term 2
    have hsub7 : quadMaxQ c r (sevenQuads e f 0) +
        quadMaxQ c r (sevenQuads e f 1) + quadMaxQ c r (sevenQuads e f 2) +
        quadMaxQ c r (sevenQuads e f 3) + quadMaxQ c r (sevenQuads e f 4) +
        quadMaxQ c r (sevenQuads e f 5) + quadMaxQ c r (sevenQuads e f 6) ≤
        sumQuad (quadMaxQ c r) := by
      have hexp : sumList ((List.finRange 7).map (sevenQuads e f)) (quadMaxQ c r) =
          quadMaxQ c r (sevenQuads e f 0) + (quadMaxQ c r (sevenQuads e f 1) +
            (quadMaxQ c r (sevenQuads e f 2) + (quadMaxQ c r (sevenQuads e f 3) +
              (quadMaxQ c r (sevenQuads e f 4) + (quadMaxQ c r (sevenQuads e f 5) +
                (quadMaxQ c r (sevenQuads e f 6) + 0)))))) := rfl
      rw [hexp] at hsub
      grind
    -- Final algebraic step: `(7 + a1*b1 - (2 + a1) - (2 + b1)) / 2 = 1 + (1 - a1)*(1 - b1)/2 ≥ 1`.
    have ha1_le : absK (r e f) ≤ 1 := absK_r_le_one r hr hef
    have hb1_le : absK (r f e) ≤ 1 := absK_r_le_one r hr hfe
    have hprod_nonneg : 0 ≤ (1 - absK (r e f)) * (1 - absK (r f e)) :=
      mul_nonneg (by grind) (by grind)
    have htwo : (0 : K) < 2 := zero_lt_two
    have h2ne : (2 : K) ≠ 0 := by grind
    let a1 := absK (r e f)
    let b1 := absK (r f e)
    let a2 := absK (r e (indepOf e (otherThree k₀ 0)))
    let a3 := absK (r e (indepOf e (otherThree k₀ 1)))
    let a4 := absK (r e (indepOf e (otherThree k₀ 2)))
    let b2 := absK (r f (indepOf f (otherThree j₀ 0)))
    let b3 := absK (r f (indepOf f (otherThree j₀ 1)))
    let b4 := absK (r f (indepOf f (otherThree j₀ 2)))
    have hnum : (2 : K) ≤ (1 + a1 * b1) + (1 - a2) + (1 - a3) + (1 - a4) +
                          (1 - b2) + (1 - b3) + (1 - b4) := by
      have hident : (1 + a1 * b1) + (1 - a2) + (1 - a3) + (1 - a4) +
                    (1 - b2) + (1 - b3) + (1 - b4) =
          2 + (1 - a1) * (1 - b1) + (2 - (-a1 + a2 + a3 + a4)) + (2 - (-b1 + b2 + b3 + b4)) := by
        grind
      rw [hident]
      grind
    have hdiv := div_le_div_of_nonneg_right hnum htwo
    have hL : (2 : K) / 2 = 1 := by grind
    have hR : ((1 + a1 * b1) + (1 - a2) + (1 - a3) + (1 - a4) +
               (1 - b2) + (1 - b3) + (1 - b4)) / 2 =
              (1 + a1 * b1) / 2 + (1 - a2) / 2 + (1 - a3) / 2 + (1 - a4) / 2 +
              (1 - b2) / 2 + (1 - b3) / 2 + (1 - b4) / 2 := by
      simp only [div_eq_mul_inv]; grind
    rw [hL, hR] at hdiv
    have hsum7 : (1 + a1 * b1) / 2 + (1 - a2) / 2 + (1 - a3) / 2 + (1 - a4) / 2 +
                 (1 - b2) / 2 + (1 - b3) / 2 + (1 - b4) / 2 ≤
                 quadMaxQ c r (sevenQuads e f 0) +
                 quadMaxQ c r (sevenQuads e f 1) + quadMaxQ c r (sevenQuads e f 2) +
                 quadMaxQ c r (sevenQuads e f 3) + quadMaxQ c r (sevenQuads e f 4) +
                 quadMaxQ c r (sevenQuads e f 5) + quadMaxQ c r (sevenQuads e f 6) := by
      dsimp only [sevenQuads, a1, b1, a2, a3, a4, b2, b3, b4]
      dsimp only [sevenQuads] at h0
      grind
    grind

/-- Convenience corollary of `facet_lemma` + `quantitative_hanani_tutte`: directly starting from
finite probability distributions `(w e, σ e)` of even-parity sign vectors on each edge `e`. -/
theorem quantitative_hanani_tutte_of_distributions
    (c : Edge → Edge → Bool)
    (hc_symm : ∀ e f : Edge, Indep e f → c e f = c f e)
    (hc_odd : indepPairXor c = true)
    (n : Edge → Nat)
    (w : (e : Edge) → Fin (n e) → K)
    (σ : (e : Edge) → Fin (n e) → Fin 4 → Int)
    (hw_nonneg : ∀ e i, 0 ≤ w e i)
    (hw_sum : ∀ e, sumFin (n e) (w e) = 1)
    (hσ : ∀ e i, IsEvenSign (σ e i)) :
    1 ≤ sumQuad (quadMaxQ c (fun e f => signExpectation (n e) (w e) (σ e) (indepIdx e f))) := by
  apply quantitative_hanani_tutte c hc_symm hc_odd
  intro e
  have hfl := facet_lemma (n e) (w e) (σ e) (hw_nonneg e) (hw_sum e) (hσ e)
  have hidx : ∀ k : Fin 4, indepIdx e (indepOf e k) = k := by
    intro k
    exact indepOf_injective e _ _ (indepOf_indepIdx e (indepOf e k) (indepOf_indep e k))
  constructor
  · intro k
    dsimp only
    rw [hidx k]
    exact hfl.1 k
  · intro ε hε
    dsimp only
    rw [hidx 0, hidx 1, hidx 2, hidx 3]
    exact hfl.2 ε hε

end QuantitativeHananiTutte

/-! ### 6. Sharp Master Cross-Ratio & Exact $c^* = 1/2$ Deduction -/

section SharpMasterCrossRatio

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

/-- Intra-$A$ conductance `C_{a1 a2}` associated with a $K_{2,2}$ quad `Q = (a₀, b₀)`. -/
def quadCA (C_A : Fin 3 → Fin 3 → K) (Q : Quad) : K :=
  C_A (otherTwo Q.1 0) (otherTwo Q.1 1)

/-- Intra-$B$ conductance `C_{b1 b2}` associated with a $K_{2,2}$ quad `Q = (a₀, b₀)`. -/
def quadCB (C_B : Fin 3 → Fin 3 → K) (Q : Quad) : K :=
  C_B (otherTwo Q.2 0) (otherTwo Q.2 1)

/-- Total intra-part conductance `S = C 0 1 + C 0 2 + C 1 2`. -/
def sumIntra (C : Fin 3 → Fin 3 → K) : K :=
  C 0 1 + C 0 2 + C 1 2

/-- Denominator `min(C(pair1), C(pair2))` for a $K_{2,2}$ quad `Q`. -/
noncomputable def quadMinDenom (C_AB : Edge → K) (Q : Quad) : K :=
  minK (C_AB (quadPair1 Q).1 * C_AB (quadPair1 Q).2)
       (C_AB (quadPair2 Q).1 * C_AB (quadPair2 Q).2)

omit [LE K] [LT K] [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] in
private theorem sumQuad_quadCA_mul_quadCB (C_A C_B : Fin 3 → Fin 3 → K) :
    sumQuad (fun Q => quadCA C_A Q * quadCB C_B Q) = sumIntra C_A * sumIntra C_B := by
  unfold sumQuad allQuads allEdges quadCA quadCB sumIntra
  simp [List.finRange, sumList, otherTwo]
  grind

omit [Lean.Grind.Field K] [LE K] [LT K] [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] in
private theorem quadCA_eq_CA (C_A : Fin 3 → Fin 3 → K)
    (hA_symm : ∀ a₁ a₂ : Fin 3, a₁ ≠ a₂ → C_A a₁ a₂ = C_A a₂ a₁)
    (a₁ a₂ : Fin 3) (h : a₁ ≠ a₂) :
    C_A (otherTwo (third a₁ a₂) 0) (otherTwo (third a₁ a₂) 1) = C_A a₁ a₂ := by
  match a₁, a₂ with
  | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl h
  | ⟨0, _⟩, ⟨1, _⟩ => simp [third, otherTwo]
  | ⟨0, _⟩, ⟨2, _⟩ => simp [third, otherTwo]
  | ⟨1, _⟩, ⟨0, _⟩ => simpa [third, otherTwo] using hA_symm 0 1 (by decide)
  | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl h
  | ⟨1, _⟩, ⟨2, _⟩ => simp [third, otherTwo]
  | ⟨2, _⟩, ⟨0, _⟩ => simpa [third, otherTwo] using hA_symm 0 2 (by decide)
  | ⟨2, _⟩, ⟨1, _⟩ => simpa [third, otherTwo] using hA_symm 1 2 (by decide)
  | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl h

omit [Lean.Grind.Field K] [LE K] [LT K] [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] in
private theorem quadCB_eq_CB (C_B : Fin 3 → Fin 3 → K)
    (hB_symm : ∀ b₁ b₂ : Fin 3, b₁ ≠ b₂ → C_B b₁ b₂ = C_B b₂ b₁)
    (b₁ b₂ : Fin 3) (h : b₁ ≠ b₂) :
    C_B (otherTwo (third b₁ b₂) 0) (otherTwo (third b₁ b₂) 1) = C_B b₁ b₂ :=
  quadCA_eq_CA C_B hB_symm b₁ b₂ h

/-- **Sharp Master Cross-Ratio & Exact $c^* = 1/2$ Theorem (`sharp_master_cross_ratio_and_half`):**
Given:
- symmetric reference crossing parity `c` with odd total crossing parity,
- correlation vectors `r e` obeying the Facet Lemma,
- positive bipartite conductances `C_AB e ≥ m > 0`,
- nonnegative symmetric intra-part conductances `C_A`, `C_B` with sums `S_A`, `S_B`,
- the **Intersecting-Grove Bound**
  `q(e, f) ≤ (C_A e.1 f.1 * C_B e.2 f.2) / (C_AB e * C_AB f)` for every independent pair `(e, f)`,

we deduce all three sharp bounds simultaneously over ANY ordered field `K`:
1. **Sharp Master Cross-Ratio Inequality:**
   `1 ≤ ∑_{Q : Quad} (C_{a1 a2} * C_{b1 b2}) / min(C(Q.pair1), C(Q.pair2))`
2. **Exact Geometric Bound ($c_{\text{geo}}^* = 1$):** `m * m ≤ S_A * S_B`
3. **Exact Linear Bound ($c^* = 1/2$):** `2 * m ≤ S_A + S_B` (and `m ≤ (1 / 2) * (S_A + S_B)`). -/
theorem sharp_master_cross_ratio_and_half
    (c : Edge → Edge → Bool)
    (hc_symm : ∀ e f : Edge, Indep e f → c e f = c f e)
    (hc_odd : indepPairXor c = true)
    (r : Edge → Edge → K)
    (hr : ∀ e : Edge, SatisfiesFacet e r)
    (C_AB : Edge → K)
    (C_A C_B : Fin 3 → Fin 3 → K)
    (hA_symm : ∀ a₁ a₂ : Fin 3, a₁ ≠ a₂ → C_A a₁ a₂ = C_A a₂ a₁)
    (hB_symm : ∀ b₁ b₂ : Fin 3, b₁ ≠ b₂ → C_B b₁ b₂ = C_B b₂ b₁)
    (hA_nonneg : ∀ a₁ a₂ : Fin 3, a₁ ≠ a₂ → 0 ≤ C_A a₁ a₂)
    (hB_nonneg : ∀ b₁ b₂ : Fin 3, b₁ ≠ b₂ → 0 ≤ C_B b₁ b₂)
    (m : K)
    (hm_pos : 0 < m)
    (hC_ge_m : ∀ e : Edge, m ≤ C_AB e)
    (hGrove : ∀ e f : Edge, Indep e f →
      qVal c r e f ≤ (C_A e.1 f.1 * C_B e.2 f.2) / (C_AB e * C_AB f)) :
    (1 ≤ sumQuad (fun Q => (quadCA C_A Q * quadCB C_B Q) / quadMinDenom C_AB Q)) ∧
    (m * m ≤ sumIntra C_A * sumIntra C_B) ∧
    (2 * m ≤ sumIntra C_A + sumIntra C_B) ∧
    (m ≤ (1 / 2 : K) * (sumIntra C_A + sumIntra C_B)) := by
  have hQHT : 1 ≤ sumQuad (quadMaxQ c r) :=
    quantitative_hanani_tutte c hc_symm hc_odd r hr
  have hC_pos : ∀ e : Edge, 0 < C_AB e := fun e => by
    have := hC_ge_m e; grind
  have hnum_nonneg : ∀ Q : Quad, 0 ≤ quadCA C_A Q * quadCB C_B Q := fun Q => by
    apply mul_nonneg
    · exact hA_nonneg _ _ (by revert Q; decide)
    · exact hB_nonneg _ _ (by revert Q; decide)
  have hterm_le : ∀ Q : Quad,
      quadMaxQ c r Q ≤ (quadCA C_A Q * quadCB C_B Q) / quadMinDenom C_AB Q := by
    intro Q
    unfold quadMaxQ quadMinDenom
    apply maxK_le
    · have hind := quadPair1_indep Q
      have h1 := hGrove _ _ hind
      have hA_eq : C_A (quadPair1 Q).1.1 (quadPair1 Q).2.1 = quadCA C_A Q := by
        have hq := quadPair1_quadOf Q
        have := quadCA_eq_CA C_A hA_symm (quadPair1 Q).1.1 (quadPair1 Q).2.1 hind.1
        unfold quadOf at hq
        have hq1 : third (quadPair1 Q).1.1 (quadPair1 Q).2.1 = Q.1 := congrArg Prod.fst hq
        rw [hq1] at this
        exact this.symm
      have hB_eq : C_B (quadPair1 Q).1.2 (quadPair1 Q).2.2 = quadCB C_B Q := by
        have hq := quadPair1_quadOf Q
        have := quadCB_eq_CB C_B hB_symm (quadPair1 Q).1.2 (quadPair1 Q).2.2 hind.2
        unfold quadOf at hq
        have hq2 : third (quadPair1 Q).1.2 (quadPair1 Q).2.2 = Q.2 := congrArg Prod.snd hq
        rw [hq2] at this
        exact this.symm
      rw [hA_eq, hB_eq] at h1
      have hD1 : 0 < C_AB (quadPair1 Q).1 * C_AB (quadPair1 Q).2 := mul_pos (hC_pos _) (hC_pos _)
      have hD2 : 0 < C_AB (quadPair2 Q).1 * C_AB (quadPair2 Q).2 := mul_pos (hC_pos _) (hC_pos _)
      have hmin_pos : 0 < minK (C_AB (quadPair1 Q).1 * C_AB (quadPair1 Q).2)
                               (C_AB (quadPair2 Q).1 * C_AB (quadPair2 Q).2) := by
        unfold minK; split <;> assumption
      exact Lean.Grind.Preorder.le_trans h1
        (div_le_div_of_nonneg_left (hnum_nonneg Q) hmin_pos (minK_le_left _ _))
    · have hind := quadPair2_indep Q
      have h2 := hGrove _ _ hind
      have hA_eq : C_A (quadPair2 Q).1.1 (quadPair2 Q).2.1 = quadCA C_A Q := by
        have hq := quadPair2_quadOf Q
        have := quadCA_eq_CA C_A hA_symm (quadPair2 Q).1.1 (quadPair2 Q).2.1 hind.1
        unfold quadOf at hq
        have hq1 : third (quadPair2 Q).1.1 (quadPair2 Q).2.1 = Q.1 := congrArg Prod.fst hq
        rw [hq1] at this
        exact this.symm
      have hB_eq : C_B (quadPair2 Q).1.2 (quadPair2 Q).2.2 = quadCB C_B Q := by
        have hq := quadPair2_quadOf Q
        have := quadCB_eq_CB C_B hB_symm (quadPair2 Q).1.2 (quadPair2 Q).2.2 hind.2
        unfold quadOf at hq
        have hq2 : third (quadPair2 Q).1.2 (quadPair2 Q).2.2 = Q.2 := congrArg Prod.snd hq
        rw [hq2] at this
        exact this.symm
      rw [hA_eq, hB_eq] at h2
      have hD1 : 0 < C_AB (quadPair1 Q).1 * C_AB (quadPair1 Q).2 := mul_pos (hC_pos _) (hC_pos _)
      have hD2 : 0 < C_AB (quadPair2 Q).1 * C_AB (quadPair2 Q).2 := mul_pos (hC_pos _) (hC_pos _)
      have hmin_pos : 0 < minK (C_AB (quadPair1 Q).1 * C_AB (quadPair1 Q).2)
                               (C_AB (quadPair2 Q).1 * C_AB (quadPair2 Q).2) := by
        unfold minK; split <;> assumption
      exact Lean.Grind.Preorder.le_trans h2
        (div_le_div_of_nonneg_left (hnum_nonneg Q) hmin_pos (minK_le_right _ _))
  -- (1) Sharp Master Cross-Ratio Inequality
  have hMCR : 1 ≤ sumQuad (fun Q => (quadCA C_A Q * quadCB C_B Q) / quadMinDenom C_AB Q) :=
    Lean.Grind.Preorder.le_trans hQHT
      (sumList_le_sumList allQuads _ _ (fun Q _ => hterm_le Q))
  -- (2) Exact Geometric Bound: `m * m ≤ S_A * S_B`
  have hm2_pos : 0 < m * m := mul_pos hm_pos hm_pos
  have hmin_ge_m2 : ∀ Q : Quad, m * m ≤ quadMinDenom C_AB Q := by
    intro Q
    unfold quadMinDenom
    apply le_minK
    · exact Lean.Grind.Preorder.le_trans
        (mul_le_mul_of_nonneg_right (hC_ge_m _) (by grind : (0 : K) ≤ m))
        (mul_le_mul_of_nonneg_left (hC_ge_m _) (by have := hC_pos (quadPair1 Q).1; grind))
    · exact Lean.Grind.Preorder.le_trans
        (mul_le_mul_of_nonneg_right (hC_ge_m _) (by grind : (0 : K) ≤ m))
        (mul_le_mul_of_nonneg_left (hC_ge_m _) (by have := hC_pos (quadPair2 Q).1; grind))
  have hMCR_le :
      sumQuad (fun Q => (quadCA C_A Q * quadCB C_B Q) / quadMinDenom C_AB Q) ≤
      sumQuad (fun Q => (quadCA C_A Q * quadCB C_B Q) / (m * m)) :=
    sumList_le_sumList allQuads _ _ (fun Q _ =>
      div_le_div_of_nonneg_left (hnum_nonneg Q) hm2_pos (hmin_ge_m2 Q))
  have hdiv_ge : 1 ≤ (sumIntra C_A * sumIntra C_B) / (m * m) := by
    have h1 := Lean.Grind.Preorder.le_trans hMCR hMCR_le
    unfold sumQuad at h1
    rw [sumList_div] at h1
    change 1 ≤ sumQuad (fun Q => quadCA C_A Q * quadCB C_B Q) / (m * m) at h1
    rw [sumQuad_quadCA_mul_quadCB] at h1
    exact h1
  have hGeom : m * m ≤ sumIntra C_A * sumIntra C_B := by
    have h := (le_div_iff hm2_pos).mp hdiv_ge
    grind
  -- (3) Exact Linear Bound: `2 * m ≤ S_A + S_B` and `m ≤ (1 / 2) * (S_A + S_B)`
  have hSA_nonneg : 0 ≤ sumIntra C_A := by
    unfold sumIntra
    have h01 := hA_nonneg 0 1 (by decide)
    have h02 := hA_nonneg 0 2 (by decide)
    have h12 := hA_nonneg 1 2 (by decide)
    grind
  have hSB_nonneg : 0 ≤ sumIntra C_B := by
    unfold sumIntra
    have h01 := hB_nonneg 0 1 (by decide)
    have h02 := hB_nonneg 0 2 (by decide)
    have h12 := hB_nonneg 1 2 (by decide)
    grind
  have hLin : 2 * m ≤ sumIntra C_A + sumIntra C_B := by
    apply Classical.byContradiction
    intro hlt
    have hgt : sumIntra C_A + sumIntra C_B < 2 * m := by grind
    have hsum_nonneg : 0 ≤ sumIntra C_A + sumIntra C_B := by grind
    have hsq_lt : (sumIntra C_A + sumIntra C_B) * (sumIntra C_A + sumIntra C_B) <
                  (2 * m) * (2 * m) := by
      have h1 : (sumIntra C_A + sumIntra C_B) * (sumIntra C_A + sumIntra C_B) ≤
                (sumIntra C_A + sumIntra C_B) * (2 * m) :=
        mul_le_mul_of_nonneg_left (by grind) hsum_nonneg
      have h2 : (sumIntra C_A + sumIntra C_B) * (2 * m) < (2 * m) * (2 * m) := by
        have hpos : 0 < 2 * m := by have := zero_lt_two (K := K); exact mul_pos this hm_pos
        have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hgt hpos
        have hc1 : (2 * m) * (sumIntra C_A + sumIntra C_B) =
                   (sumIntra C_A + sumIntra C_B) * (2 * m) :=
          Lean.Grind.CommSemiring.mul_comm _ _
        rw [hc1] at this
        exact this
      grind
    have hAMGM : 4 * (sumIntra C_A * sumIntra C_B) ≤
                 (sumIntra C_A + sumIntra C_B) * (sumIntra C_A + sumIntra C_B) := by
      have hsq := sq_nonneg (sumIntra C_A - sumIntra C_B)
      grind
    have h4 : 4 * (m * m) ≤ 4 * (sumIntra C_A * sumIntra C_B) := by
      have h4pos : (0 : K) ≤ 4 := by have := zero_lt_one (K := K); grind
      exact mul_le_mul_of_nonneg_left hGeom h4pos
    grind
  have hHalf : m ≤ (1 / 2 : K) * (sumIntra C_A + sumIntra C_B) := by
    have hdiv := div_le_div_of_nonneg_right hLin zero_lt_two
    have h2ne : (2 : K) ≠ 0 := by have := zero_lt_two (K := K); grind
    have hL : (2 * m) / 2 = m := by grind
    have hR : (sumIntra C_A + sumIntra C_B) / 2 = (1 / 2 : K) * (sumIntra C_A + sumIntra C_B) := by
      simp only [div_eq_mul_inv]; grind
    rw [hL, hR] at hdiv
    exact hdiv
  exact ⟨hMCR, hGeom, hLin, hHalf⟩

end SharpMasterCrossRatio

end ElectroidK6Half
end ReduceIt
