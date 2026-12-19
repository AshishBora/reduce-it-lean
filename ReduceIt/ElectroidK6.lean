/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# $k = 6$ Quantitative Planarity Obstruction Theorem (`LEAN-ELECTROID6`)

Proves formally in Lean 4 (zero external dependencies, zero `sorry`s, standard axioms only)
the $k = 6$ Quantitative Planarity Obstruction Theorem over any finite connected weighted graph
`G` on `Fin n` with 6 terminals `T = A ⊔ B` (`|A| = |B| = 3`) and harmonic basis `p : Fin 6 → Fin n → K`
over an arbitrary ordered field `K`:

1. **Discrete Maximum Principle (`domain_max_principle`, `discrete_max_principle`)** and
   **Existence of Harmonic Extensions (`exists_harmonic_extension`)** via Schur-complement
   vertex elimination.
2. **Harmonic Separation Lemma (`harmonic_separation_or_k33_minor`)**:
   - The 6 superlevel sets `B_t := {v | p t v > 1/2}` are pairwise disjoint, nonempty, and connected.
   - If for every `a ∈ A, b ∈ B` there is a positive-weight path in `W_{a,b} := {v | p a v + p b v > 3/4}`
     from `T a` to `T b`, trimming each path yields 9 pairwise internally-vertex-disjoint paths
     (also disjoint from all 6 sets `B_t`), giving an explicit **`K_{3,3}` minor** of `G`.
   - Contrapositive: if `G` is `K_{3,3}`-minor-free, there exist `a ∈ A, b ∈ B` such that
     `S := {v | p a v + p b v ≤ 3/4}` separates `T a` from `T b` in `G` and `w (T a) (T b) = 0`.
3. **2-Step Discrete Maximum Principle Bound (`k33_free_conductance_bound`)**:
   - For any `c ∈ (0, 1/4)`, splitting `S = S_1 ⊔ S_2` by `q_A v ≥ c` vs `q_B v ≥ 1/4 - c`
     and applying the 2-step DMP + Green's identity proves:
     `C a b ≤ (3 / (4 * c)) * S_A + (3 / (4 * (1/4 - c))) * S_B`.
   - Instantiating at `c = 1/8` gives **`∃ a ∈ A, ∃ b ∈ B, C a b ≤ 6 * (S_A + S_B)`**
     (`k33_free_conductance_bound_six`).
-/

set_option autoImplicit false

universe u

namespace ReduceIt
namespace ElectroidK6

open Classical

/-! ### 1. Ordered Field Helpers -/

section FieldHelpers

variable {K : Type u} [Lean.Grind.Field K]

private theorem mul_left_comm (a b c : K) : a * (b * c) = b * (a * c) := by
  grind

private theorem neg_neg (a : K) : -(-a) = a := by
  grind

private theorem neg_sub (a b : K) : -(a - b) = b - a := by
  grind

private theorem neg_zero : -(0 : K) = 0 := by
  grind

private theorem sub_self (a : K) : a - a = 0 := by
  grind

private theorem zero_sub (a : K) : 0 - a = -a := by
  grind

private theorem mul_neg_eq (a b : K) : a * (-b) = -(a * b) := by
  grind

private theorem mul_sub_add (a b c : K) : a * (b - c) + a * c = a * b := by
  grind

private theorem one_mul_sub_zero (a b : K) : (1 : K) * a - 0 * b = a := by
  grind

private theorem mul_sub_zero_eq (a b c d : K) : a * (b * c - d * 0) = c * (a * b) := by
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

private theorem mul_neg_of_pos_of_neg {a b : K} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hb ha
  have h0 : a * 0 = 0 := Lean.Grind.Semiring.mul_zero a
  rw [h0] at h
  exact h

private theorem mul_nonpos_of_nonneg_of_nonpos {a b : K} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left hb ha
  have h0 : a * 0 = 0 := Lean.Grind.Semiring.mul_zero a
  rw [h0] at h
  exact h

private theorem inv_pos {a : K} (ha : 0 < a) : 0 < a⁻¹ := by
  have hne : a ≠ 0 := by grind
  have h1 : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hne
  rcases Lean.Grind.LinearOrder.le_total (0 : K) a⁻¹ with h | h
  · by_cases h0 : a⁻¹ = 0
    · rw [h0, Lean.Grind.Semiring.mul_zero] at h1
      exact absurd h1 Lean.Grind.Field.zero_ne_one
    · grind
  · have hmul : a * a⁻¹ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by grind) h
    rw [h1] at hmul
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind

private theorem div_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  exact mul_pos ha (inv_pos hb)

private theorem div_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  have hinv : 0 ≤ b⁻¹ := by have := inv_pos hb; grind
  exact mul_nonneg ha hinv

private theorem le_of_mul_le_mul_left {a b c : K} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have hinv : 0 ≤ c⁻¹ := by have := inv_pos hc; grind
  have h2 := mul_le_mul_of_nonneg_left h hinv
  have hne : c ≠ 0 := by grind
  have hl : c⁻¹ * (c * a) = a := by grind
  have hr : c⁻¹ * (c * b) = b := by grind
  rw [hl, hr] at h2
  exact h2

private theorem zero_lt_two : (0 : K) < 2 := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

private theorem zero_lt_four : (0 : K) < 4 := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

private theorem zero_lt_eight : (0 : K) < 8 := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

private theorem add_le_add {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  grind

private theorem nonpos_of_zero_sub_nonneg {a b : K} (hb : 0 ≤ b) : a * 0 - b ≤ 0 := by
  grind

end OrderedFieldHelpers

/-! ### 2. Finite Sums over `Fin m` -/

section FinSumField

variable {K : Type u} [Lean.Grind.Field K]

/-- Sum of `f : Fin m → K` over all `i : Fin m`. -/
def finSum : {m : Nat} → (Fin m → K) → K
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_zero {m : Nat} : finSum (fun _ : Fin m => (0 : K)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finSum, ih, Lean.Grind.Semiring.add_zero]

theorem finSum_congr {m : Nat} {f g : Fin m → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem finSum_add {m : Nat} (f g : Fin m → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => simp only [finSum, Lean.Grind.Semiring.add_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    grind

theorem finSum_sub {m : Nat} (f g : Fin m → K) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction m with
  | zero => simp only [finSum]; grind
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    grind

theorem finSum_neg {m : Nat} (f : Fin m → K) :
    finSum (fun i => -f i) = -finSum f := by
  induction m with
  | zero => simp only [finSum]; grind
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    grind

theorem finSum_mul_left {m : Nat} (c : K) (f : Fin m → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction m with
  | zero => simp only [finSum, Lean.Grind.Semiring.mul_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    grind

theorem finSum_mul_right {m : Nat} (f : Fin m → K) (c : K) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction m with
  | zero => simp only [finSum, Lean.Grind.Semiring.zero_mul]
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    grind

theorem finSum_comm {m k : Nat} (f : Fin m → Fin k → K) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_ite_eq {m : Nat} (j : Fin m) (f : Fin m → K) :
    finSum (fun i => if i = j then f i else 0) = f j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ j
    · have h0 : finSum (fun i : Fin m => if i.castSucc = Fin.last m then f i.castSucc else 0) = 0 := by
        calc finSum (fun i : Fin m => if i.castSucc = Fin.last m then f i.castSucc else 0)
            = finSum (fun _ : Fin m => (0 : K)) := by
              apply finSum_congr
              intro i
              have hne : i.castSucc ≠ Fin.last m := by
                intro h; have hv := congrArg Fin.val h; simp at hv; omega
              simp [hne]
          _ = 0 := finSum_zero
      rw [h0]
      simp [Lean.Grind.Semiring.add_comm, Lean.Grind.Semiring.add_zero]
    · intro j0
      have hlast : Fin.last m ≠ j0.castSucc := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      simp only [hlast, ↓reduceIte, Lean.Grind.Semiring.add_zero]
      have hcongr : finSum (fun i : Fin m => if i.castSucc = j0.castSucc then f i.castSucc else 0) =
          finSum (fun i : Fin m => if i = j0 then f i.castSucc else 0) := by
        apply finSum_congr
        intro i
        by_cases h : i = j0
        · subst h; simp
        · have h' : i.castSucc ≠ j0.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
          simp [h, h']
      rw [hcongr, ih j0 (fun i => f i.castSucc)]

theorem finSum_single {m : Nat} (j : Fin m) {f : Fin m → K} (h : ∀ i, i ≠ j → f i = 0) :
    finSum f = f j := by
  have hc : finSum f = finSum (fun i => if i = j then f i else 0) := by
    apply finSum_congr
    intro i
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, h i hij]
  rw [hc, finSum_ite_eq]

theorem finSum_split {m : Nat} (P : Fin m → Prop) (f : Fin m → K) :
    finSum f = finSum (fun i => if P i then f i else 0) +
      finSum (fun i => if P i then 0 else f i) := by
  rw [← finSum_add]
  apply finSum_congr
  intro i
  by_cases hp : P i
  · simp [hp, Lean.Grind.Semiring.add_zero]
  · simp [hp, Lean.Grind.Semiring.add_comm, Lean.Grind.Semiring.add_zero]

end FinSumField

section FinSumOrdered

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

theorem finSum_le_finSum {m : Nat} {f g : Fin m → K} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction m with
  | zero => exact Lean.Grind.Preorder.le_refl _
  | succ m ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    grind

theorem finSum_nonneg {m : Nat} {f : Fin m → K} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  rw [← finSum_zero (m := m) (K := K)]
  exact finSum_le_finSum h

theorem finSum_neg_of_nonpos_of_exists_neg {m : Nat} {f : Fin m → K}
    (hle : ∀ i, f i ≤ 0) (hex : ∃ i, f i < 0) :
    finSum f < 0 := by
  induction m with
  | zero => rcases hex with ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [finSum]
    rcases hex with ⟨i, hi⟩
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast
      have h1 : finSum (fun j : Fin m => f j.castSucc) ≤ 0 := by
        rw [← finSum_zero (m := m) (K := K)]
        exact finSum_le_finSum (fun j => hle j.castSucc)
      grind
    · intro j hj
      have h1 : finSum (fun k : Fin m => f k.castSucc) < 0 :=
        ih (fun k => hle k.castSucc) ⟨j, hj⟩
      have h2 := hle (Fin.last m)
      grind

theorem finSum_pos_of_nonneg_of_exists_pos {m : Nat} {f : Fin m → K}
    (hge : ∀ i, 0 ≤ f i) (hex : ∃ i, 0 < f i) :
    0 < finSum f := by
  have hneg : finSum (fun i => -f i) < 0 :=
    finSum_neg_of_nonpos_of_exists_neg (fun i => by have := hge i; grind)
      (let ⟨i, hi⟩ := hex; ⟨i, by grind⟩)
  rw [finSum_neg] at hneg
  grind

theorem finSum_ge_single {m : Nat} {f : Fin m → K} (h : ∀ i, 0 ≤ f i) (j : Fin m) :
    f j ≤ finSum f := by
  have h1 : finSum (fun i => if i = j then f i else 0) ≤ finSum f := by
    apply finSum_le_finSum
    intro i
    by_cases hij : i = j
    · simp [hij]; exact Lean.Grind.Preorder.le_refl _
    · simp [hij, h i]
  rwa [finSum_ite_eq] at h1

theorem finSum_ge_pair {m : Nat} {f : Fin m → K} (h : ∀ i, 0 ≤ f i) {j1 j2 : Fin m}
    (hne : j1 ≠ j2) : f j1 + f j2 ≤ finSum f := by
  have h1 : finSum (fun i => (if i = j1 then f i else 0) + (if i = j2 then f i else 0)) ≤ finSum f := by
    apply finSum_le_finSum
    intro i
    by_cases h1 : i = j1
    · subst h1
      simp only [↓reduceIte, hne, Lean.Grind.Semiring.add_zero]
      exact Lean.Grind.Preorder.le_refl _
    · by_cases h2 : i = j2
      · subst h2
        simp only [h1, ↓reduceIte]
        have : 0 + f i = f i := by grind
        rw [this]
        exact Lean.Grind.Preorder.le_refl _
      · simp only [h1, h2, ↓reduceIte, Lean.Grind.Semiring.add_zero]
        exact h i
  rw [finSum_add, finSum_ite_eq, finSum_ite_eq] at h1
  exact h1

theorem finSum_antisymm_zero {m : Nat} (f : Fin m → Fin m → K)
    (hanti : ∀ u v, f u v = -f v u) :
    finSum (fun u => finSum (fun v => f u v)) = 0 := by
  have h1 : finSum (fun u => finSum (fun v => f u v)) =
      -finSum (fun u => finSum (fun v => f u v)) := by
    calc
      finSum (fun u => finSum (fun v => f u v))
          = finSum (fun u => finSum (fun v => -f v u)) :=
            finSum_congr (fun u => finSum_congr (fun v => hanti u v))
      _ = finSum (fun u => -finSum (fun v => f v u)) :=
            finSum_congr (fun u => finSum_neg (fun v => f v u))
      _ = -finSum (fun u => finSum (fun v => f v u)) := finSum_neg _
      _ = -finSum (fun v => finSum (fun u => f v u)) := by rw [finSum_comm]
  have h2 : (2 : K) * finSum (fun u => finSum (fun v => f u v)) = 0 := by grind
  have h2ne : (2 : K) ≠ 0 := by have := zero_lt_two (K := K); grind
  grind

theorem fin_exists_min {m : Nat} (D : Fin m → Prop) (f : Fin m → K) (hne : ∃ v, D v) :
    ∃ u, D u ∧ ∀ v, D v → f u ≤ f v := by
  induction m with
  | zero => rcases hne with ⟨v, _⟩; exact Fin.elim0 v
  | succ m ih =>
    by_cases hinit : ∃ v : Fin m, D v.castSucc
    · rcases ih (fun v => D v.castSucc) (fun v => f v.castSucc) hinit with ⟨u, huD, humin⟩
      by_cases hlast : D (Fin.last m)
      · rcases Lean.Grind.LinearOrder.le_total (f u.castSucc) (f (Fin.last m)) with hle | hle
        · refine ⟨u.castSucc, huD, fun v hv => ?_⟩
          refine Fin.lastCases ?_ ?_ v hv
          · intro _; exact hle
          · intro w hw; exact humin w hw
        · refine ⟨Fin.last m, hlast, fun v hv => ?_⟩
          refine Fin.lastCases ?_ ?_ v hv
          · intro _; exact Lean.Grind.Preorder.le_refl _
          · intro w hw; have := humin w hw; grind
      · refine ⟨u.castSucc, huD, fun v hv => ?_⟩
        refine Fin.lastCases ?_ ?_ v hv
        · intro h; exact absurd h hlast
        · intro w hw; exact humin w hw
    · rcases hne with ⟨v, hv⟩
      have hlast : D (Fin.last m) := by
        refine Fin.lastCases (fun h => h) (fun w hw => absurd ⟨w, hw⟩ hinit) v hv
      refine ⟨Fin.last m, hlast, fun w hw => ?_⟩
      refine Fin.lastCases (fun _ => Lean.Grind.Preorder.le_refl _)
        (fun z hz => absurd ⟨z, hz⟩ hinit) w hw

end FinSumOrdered

/-! ### 3. Weighted Graphs, Green's Identity, Discrete Maximum Principle & Harmonic Extensions -/

section WeightedGraphs

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

/-- A finite undirected weighted graph on `Fin n` with symmetric nonnegative edge weights. -/
structure WeightedGraph (K : Type u) [Lean.Grind.Field K] [LE K] [LT K]
    [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] (n : Nat) where
  w : Fin n → Fin n → K
  w_nonneg : ∀ u v, 0 ≤ w u v
  w_symm : ∀ u v, w u v = w v u

/-- Graph Laplacian `(L f)(v) = ∑ u, w(v, u) * (f(v) - f(u))`. -/
def WeightedGraph.laplacian {n : Nat} (G : WeightedGraph K n) (f : Fin n → K) (v : Fin n) : K :=
  finSum (fun u => G.w v u * (f v - f u))

theorem WeightedGraph.laplacian_add {n : Nat} (G : WeightedGraph K n) (f g : Fin n → K) (v : Fin n) :
    G.laplacian (fun x => f x + g x) v = G.laplacian f v + G.laplacian g v := by
  unfold WeightedGraph.laplacian
  rw [← finSum_add]
  apply finSum_congr
  intro u; grind

theorem WeightedGraph.laplacian_sub {n : Nat} (G : WeightedGraph K n) (f g : Fin n → K) (v : Fin n) :
    G.laplacian (fun x => f x - g x) v = G.laplacian f v - G.laplacian g v := by
  unfold WeightedGraph.laplacian
  rw [← finSum_sub]
  apply finSum_congr
  intro u; grind

theorem WeightedGraph.laplacian_neg {n : Nat} (G : WeightedGraph K n) (f : Fin n → K) (v : Fin n) :
    G.laplacian (fun x => -f x) v = -G.laplacian f v := by
  unfold WeightedGraph.laplacian
  rw [← finSum_neg]
  apply finSum_congr
  intro u; grind

theorem WeightedGraph.laplacian_smul {n : Nat} (G : WeightedGraph K n) (c : K) (f : Fin n → K)
    (v : Fin n) :
    G.laplacian (fun x => c * f x) v = c * G.laplacian f v := by
  unfold WeightedGraph.laplacian
  rw [← finSum_mul_left]
  apply finSum_congr
  intro u; grind

theorem WeightedGraph.laplacian_const {n : Nat} (G : WeightedGraph K n) (c : K) (v : Fin n) :
    G.laplacian (fun _ => c) v = 0 := by
  unfold WeightedGraph.laplacian
  calc finSum (fun u => G.w v u * (c - c))
      = finSum (fun _ : Fin n => (0 : K)) := by apply finSum_congr; intro u; grind
    _ = 0 := finSum_zero

/-- **Global Green's Identity**: `∑ v, f v * (L g)(v) = ∑ v, g v * (L f)(v)`. -/
theorem WeightedGraph.green_identity {n : Nat} (G : WeightedGraph K n) (f g : Fin n → K) :
    finSum (fun v => f v * G.laplacian g v) = finSum (fun v => g v * G.laplacian f v) := by
  have hdiff : finSum (fun v => f v * G.laplacian g v - g v * G.laplacian f v) = 0 := by
    have hrewrite : finSum (fun v => f v * G.laplacian g v - g v * G.laplacian f v) =
        finSum (fun v => finSum (fun u => G.w v u * (g v * f u - f v * g u))) := by
      apply finSum_congr
      intro v
      unfold WeightedGraph.laplacian
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_sub]
      apply finSum_congr
      intro u; grind
    rw [hrewrite]
    apply finSum_antisymm_zero
    intro u v
    rw [G.w_symm u v]
    grind
  rw [finSum_sub] at hdiff
  grind

/-- **Subset Green's Identity**: for any `U : Fin n → Prop`,
`∑_{u ∈ U} (f u * (L g)(u) - g u * (L f)(u)) = ∑_{u ∈ U, v ∉ U} w(u, v) * (g u * f v - f u * g v)`. -/
theorem WeightedGraph.green_identity_subset {n : Nat} (G : WeightedGraph K n)
    (U : Fin n → Prop) (f g : Fin n → K) :
    finSum (fun u => if U u then f u * G.laplacian g u - g u * G.laplacian f u else 0) =
      finSum (fun u => if U u then
        finSum (fun v => if U v then 0 else G.w u v * (g u * f v - f u * g v)) else 0) := by
  have h1 : finSum (fun u => if U u then f u * G.laplacian g u - g u * G.laplacian f u else 0) =
      finSum (fun u => if U u then
        finSum (fun v => G.w u v * (g u * f v - f u * g v)) else 0) := by
    apply finSum_congr
    intro u
    by_cases hu : U u
    · simp only [hu, ↓reduceIte]
      unfold WeightedGraph.laplacian
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_sub]
      apply finSum_congr
      intro v; grind
    · simp [hu]
  rw [h1]
  have hsplit : finSum (fun u => if U u then
      finSum (fun v => G.w u v * (g u * f v - f u * g v)) else 0) =
      finSum (fun u => finSum (fun v =>
        if U u then (if U v then G.w u v * (g u * f v - f u * g v) else 0) else 0)) +
      finSum (fun u => if U u then
        finSum (fun v => if U v then 0 else G.w u v * (g u * f v - f u * g v)) else 0) := by
    rw [← finSum_add]
    apply finSum_congr
    intro u
    by_cases hu : U u
    · simp only [hu, ↓reduceIte]
      exact finSum_split U (fun v => G.w u v * (g u * f v - f u * g v))
    · simp only [hu, ↓reduceIte]
      have hz : finSum (fun _ : Fin n => (0 : K)) = 0 := finSum_zero
      rw [hz, Lean.Grind.Semiring.add_zero]
  rw [hsplit]
  have hzero : finSum (fun u => finSum (fun v =>
      if U u then (if U v then G.w u v * (g u * f v - f u * g v) else 0) else 0)) = 0 := by
    apply finSum_antisymm_zero
    intro u v
    by_cases hu : U u <;> by_cases hv : U v
    · simp only [hu, hv, ↓reduceIte]
      rw [G.w_symm u v]
      grind
    · simp [hu, hv]; grind
    · simp [hu, hv]; grind
    · simp [hu, hv]; grind
  rw [hzero]
  grind

/-- A positive-weight path in `G`: a non-empty list of vertices where every consecutive pair
has strictly positive weight `0 < G.w u v`. -/
inductive WeightedGraph.IsPosPath {n : Nat} (G : WeightedGraph K n) : List (Fin n) → Prop
  | single (v : Fin n) : G.IsPosPath [v]
  | cons (u v : Fin n) (rest : List (Fin n)) (hw : 0 < G.w u v)
      (hp : G.IsPosPath (v :: rest)) : G.IsPosPath (u :: v :: rest)

theorem WeightedGraph.IsPosPath.ne_nil {n : Nat} {G : WeightedGraph K n} {γ : List (Fin n)}
    (h : G.IsPosPath γ) : γ ≠ [] := by
  cases h <;> simp

theorem WeightedGraph.IsPosPath.append {n : Nat} {G : WeightedGraph K n}
    {γ₁ γ₂ : List (Fin n)} {v : Fin n}
    (h₁ : G.IsPosPath γ₁) (h₂ : G.IsPosPath (v :: γ₂)) (hlast : γ₁.getLast? = some v) :
    G.IsPosPath (γ₁ ++ γ₂) := by
  induction h₁ with
  | single u =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    simpa using h₂
  | cons u w rest hw hp ih =>
    have hlast' : (w :: rest).getLast? = some v := by
      simpa using hlast
    have hrec := ih hlast'
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast'
      subst hlast'
      exact WeightedGraph.IsPosPath.cons u w γ₂ hw h₂
    | cons x xs =>
      exact WeightedGraph.IsPosPath.cons u w (x :: xs ++ γ₂) hw hrec

theorem WeightedGraph.IsPosPath.reverse {n : Nat} {G : WeightedGraph K n} {γ : List (Fin n)}
    (h : G.IsPosPath γ) : G.IsPosPath γ.reverse := by
  induction h with
  | single v => exact WeightedGraph.IsPosPath.single v
  | cons u v rest hw hp ih =>
    have hlast : (v :: rest).reverse.getLast? = some v := by
      simp [List.getLast?_reverse]
    have h2 : G.IsPosPath [v, u] :=
      WeightedGraph.IsPosPath.cons v u [] (by rw [G.w_symm]; exact hw)
        (WeightedGraph.IsPosPath.single u)
    simpa using WeightedGraph.IsPosPath.append ih h2 hlast

/-- Reachability from `u` to `v` via a positive-weight path staying inside `P`. -/
def WeightedGraph.ReachableIn {n : Nat} (G : WeightedGraph K n) (P : Fin n → Prop)
    (u v : Fin n) : Prop :=
  ∃ γ : List (Fin n), G.IsPosPath γ ∧ γ.head? = some u ∧ γ.getLast? = some v ∧ ∀ x ∈ γ, P x

/-- Existence of a positive-weight path from `v` to some vertex in `S`. -/
def WeightedGraph.HasPathTo {n : Nat} (G : WeightedGraph K n) (S : Fin n → Prop) (v : Fin n) : Prop :=
  ∃ γ : List (Fin n), G.IsPosPath γ ∧ γ.head? = some v ∧ ∃ s, γ.getLast? = some s ∧ S s

/-- `G` is connected if every pair of vertices is connected by a positive-weight path. -/
def WeightedGraph.IsConnected {n : Nat} (G : WeightedGraph K n) : Prop :=
  ∀ u v : Fin n, G.ReachableIn (fun _ => True) u v

theorem WeightedGraph.ReachableIn.refl {n : Nat} {G : WeightedGraph K n} {P : Fin n → Prop}
    {v : Fin n} (hv : P v) : G.ReachableIn P v v :=
  ⟨[v], WeightedGraph.IsPosPath.single v, rfl, rfl, fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact hv⟩

theorem WeightedGraph.ReachableIn.symm {n : Nat} {G : WeightedGraph K n} {P : Fin n → Prop}
    {u v : Fin n} (h : G.ReachableIn P u v) : G.ReachableIn P v u := by
  rcases h with ⟨γ, hp, hhead, hlast, hmem⟩
  refine ⟨γ.reverse, hp.reverse, ?_, ?_, fun x hx => hmem x (List.mem_reverse.mp hx)⟩
  · simpa [List.head?_reverse] using hlast
  · simpa [List.getLast?_reverse] using hhead

theorem WeightedGraph.ReachableIn.step {n : Nat} {G : WeightedGraph K n} {P : Fin n → Prop}
    {u v w : Fin n} (h : G.ReachableIn P u v) (hw : 0 < G.w v w) (hPw : P w) :
    G.ReachableIn P u w := by
  rcases h with ⟨γ, hp, hhead, hlast, hmem⟩
  have h2 : G.IsPosPath [v, w] :=
    WeightedGraph.IsPosPath.cons v w [] hw (WeightedGraph.IsPosPath.single w)
  refine ⟨γ ++ [w], WeightedGraph.IsPosPath.append hp h2 hlast, ?_, ?_, ?_⟩
  · cases γ with
    | nil => exact absurd rfl hp.ne_nil
    | cons a as => simpa using hhead
  · simp
  · intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hmem x hx1
    · simp only [List.mem_singleton] at hx2; subst hx2; exact hPw

theorem WeightedGraph.ReachableIn.trans {n : Nat} {G : WeightedGraph K n} {P : Fin n → Prop}
    {u v w : Fin n} (h1 : G.ReachableIn P u v) (h2 : G.ReachableIn P v w) :
    G.ReachableIn P u w := by
  rcases h1 with ⟨γ₁, hp₁, hhead₁, hlast₁, hmem₁⟩
  rcases h2 with ⟨γ₂, hp₂, hhead₂, hlast₂, hmem₂⟩
  cases γ₂ with
  | nil => exact absurd rfl hp₂.ne_nil
  | cons v' rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead₂
    subst hhead₂
    refine ⟨γ₁ ++ rest, WeightedGraph.IsPosPath.append hp₁ hp₂ hlast₁, ?_, ?_, ?_⟩
    · cases γ₁ with
      | nil => exact absurd rfl hp₁.ne_nil
      | cons a as => simpa using hhead₁
    · cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast₂
        subst hlast₂
        simpa using hlast₁
      | cons r rs =>
        simpa [List.getLast?_append] using hlast₂
    · intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hmem₁ x hx1
      · exact hmem₂ x (List.mem_cons_of_mem _ hx2)

theorem WeightedGraph.IsConnected.hasPathTo {n : Nat} {G : WeightedGraph K n}
    (hconn : G.IsConnected) {S : Fin n → Prop} {s : Fin n} (hs : S s) (v : Fin n) :
    G.HasPathTo S v := by
  rcases hconn v s with ⟨γ, hp, hhead, hlast, _⟩
  exact ⟨γ, hp, hhead, s, hlast, hs⟩

private theorem nat_exists_min (P : Nat → Prop) (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, j < k → ¬ P j := by
  rcases h with ⟨n, hn⟩
  suffices ∀ m, (∃ k ≤ m, P k) → ∃ k, P k ∧ ∀ j, j < k → ¬ P j from
    this n ⟨n, Nat.le_refl n, hn⟩
  intro m
  induction m with
  | zero =>
    rintro ⟨k, hk, hPk⟩
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    exact ⟨0, hPk, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ m ih =>
    rintro ⟨k, hk, hPk⟩
    by_cases hprev : ∃ r ≤ m, P r
    · exact ih hprev
    · refine ⟨m + 1, ?_, fun j hj hPj => hprev ⟨j, Nat.lt_succ_iff.mp hj, hPj⟩⟩
      have hkm : k = m + 1 := by
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · rfl
        · exact absurd ⟨k, Nat.lt_succ_iff.mp hlt, hPk⟩ hprev
      rwa [← hkm]

/-- **Domain Discrete Maximum Principle (`domain_max_principle`)**:
If `f` is superharmonic on `D`, nonnegative on every exterior boundary vertex of `D`,
and every vertex of `D` has a positive-weight path to `V \ D`, then `0 ≤ f` on `D`. -/
theorem domain_max_principle {n : Nat} (G : WeightedGraph K n) (D : Fin n → Prop) (f : Fin n → K)
    (hpath : ∀ u, D u → G.HasPathTo (fun x => ¬ D x) u)
    (hsuper : ∀ u, D u → 0 ≤ G.laplacian f u)
    (hbdy : ∀ x, ¬ D x → (∃ u, D u ∧ 0 < G.w u x) → 0 ≤ f x) :
    ∀ u, D u → 0 ≤ f u := by
  intro u₀ hu₀
  refine Classical.byContradiction fun hneg => ?_
  rcases fin_exists_min D f ⟨u₀, hu₀⟩ with ⟨umin, huminD, humin⟩
  have hm_neg : f umin < 0 := by
    have hle := humin u₀ hu₀
    grind
  -- Among all minimizers `u ∈ D` with `f u = f umin`, pick one with shortest path to `¬ D`.
  let P : Nat → Prop := fun k =>
    ∃ u, D u ∧ f u = f umin ∧
      ∃ γ : List (Fin n), γ.length = k ∧ G.IsPosPath γ ∧ γ.head? = some u ∧
        ∃ s, γ.getLast? = some s ∧ ¬ D s
  have hexP : ∃ k, P k := by
    rcases hpath umin huminD with ⟨γ, hp, hhead, s, hlast, hs⟩
    exact ⟨γ.length, umin, huminD, rfl, γ, rfl, hp, hhead, s, hlast, hs⟩
  rcases nat_exists_min P hexP with ⟨kmin, hkmin, hkmin_least⟩
  rcases hkmin with ⟨u, huD, hfu, γ, hlen, hp, hhead, s, hlast, hs⟩
  cases hp with
  | single v =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    exact hs huD
  | cons a x rest hw hp' =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst a
    have hfx_gt : f u < f x := by
      by_cases hxD : D x
      · have hle : f umin ≤ f x := humin x hxD
        by_cases heq : f x = f umin
        · have hshorter : P (x :: rest).length := by
            refine ⟨x, hxD, heq, x :: rest, rfl, hp', rfl, s, ?_, hs⟩
            simpa using hlast
          have hlt : (x :: rest).length < kmin := by
            rw [← hlen]; simp
          exact absurd hshorter (hkmin_least _ hlt)
        · grind
      · have hfx0 : 0 ≤ f x := hbdy x hxD ⟨u, huD, hw⟩
        grind
    have hterm_le : ∀ y : Fin n, G.w u y * (f u - f y) ≤ 0 := by
      intro y
      by_cases hw0 : G.w u y = 0
      · rw [hw0, Lean.Grind.Semiring.zero_mul]; exact Lean.Grind.Preorder.le_refl _
      · have hwy : 0 < G.w u y := by have := G.w_nonneg u y; grind
        have hfy : f u ≤ f y := by
          by_cases hyD : D y
          · have := humin y hyD; grind
          · have := hbdy y hyD ⟨u, huD, hwy⟩; grind
        exact mul_nonpos_of_nonneg_of_nonpos (G.w_nonneg u y) (by grind)
    have hterm_lt : G.w u x * (f u - f x) < 0 :=
      mul_neg_of_pos_of_neg hw (by grind)
    have hlap_neg : G.laplacian f u < 0 :=
      finSum_neg_of_nonpos_of_exists_neg hterm_le ⟨x, hterm_lt⟩
    have hlap_ge : 0 ≤ G.laplacian f u := hsuper u huD
    grind

/-- **Discrete Maximum Principle (`discrete_max_principle`)**:
If `f` is superharmonic outside `S`, nonnegative on `S`, and every vertex outside `S`
has a positive-weight path to `S`, then `0 ≤ f v` for all `v : Fin n`. -/
theorem discrete_max_principle {n : Nat} (G : WeightedGraph K n) (S : Fin n → Prop) (f : Fin n → K)
    (hpath : ∀ v, ¬ S v → G.HasPathTo S v)
    (hsuper : ∀ v, ¬ S v → 0 ≤ G.laplacian f v)
    (hbdy : ∀ s, S s → 0 ≤ f s) :
    ∀ v, 0 ≤ f v := by
  intro v
  by_cases hv : S v
  · exact hbdy v hv
  · refine domain_max_principle G (fun x => ¬ S x) f ?_ hsuper ?_ v hv
    · intro u hu
      rcases hpath u hu with ⟨γ, hp, hhead, s, hlast, hs⟩
      exact ⟨γ, hp, hhead, s, hlast, fun h => h hs⟩
    · intro x hx _
      exact hbdy x (Classical.byContradiction fun h => hx h)

/-- Comparison principle on a domain `D`: if `L g ≤ L f` on `D`, `g ≤ f` on `∂D`,
and every `u ∈ D` has a positive-weight path to `¬ D`, then `g ≤ f` on `D`. -/
theorem domain_comparison {n : Nat} (G : WeightedGraph K n) (D : Fin n → Prop) (f g : Fin n → K)
    (hpath : ∀ u, D u → G.HasPathTo (fun x => ¬ D x) u)
    (hlap : ∀ u, D u → G.laplacian g u ≤ G.laplacian f u)
    (hbdy : ∀ x, ¬ D x → (∃ u, D u ∧ 0 < G.w u x) → g x ≤ f x) :
    ∀ u, D u → g u ≤ f u := by
  have h := domain_max_principle G D (fun x => f x - g x) hpath
    (fun u hu => by rw [G.laplacian_sub]; have := hlap u hu; grind)
    (fun x hx hadj => by have := hbdy x hx hadj; grind)
  intro u hu
  have := h u hu
  grind

/-! #### Existence of Harmonic Extensions via Schur-Complement Vertex Elimination -/

/-- Number of vertices `v : Fin m` satisfying predicate `P`. -/
private noncomputable def finCount : {m : Nat} → (Fin m → Prop) → Nat
  | 0, _ => 0
  | _ + 1, P => finCount (fun i => P i.castSucc) + if P (Fin.last _) then 1 else 0

private theorem finCount_le {m : Nat} {P Q : Fin m → Prop} (h : ∀ v, P v → Q v) :
    finCount P ≤ finCount Q := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [finCount]
    have h1 := ih (fun i hi => h i.castSucc hi)
    by_cases hp : P (Fin.last m)
    · have hq : Q (Fin.last m) := h (Fin.last m) hp
      simp [hp, hq]; omega
    · simp [hp]; omega

private theorem finCount_eq_zero {m : Nat} {P : Fin m → Prop} (h : finCount P = 0) :
    ∀ v, ¬ P v := by
  induction m with
  | zero => intro v; exact Fin.elim0 v
  | succ m ih =>
    simp only [finCount] at h
    have h1 : finCount (fun i : Fin m => P i.castSucc) = 0 := by omega
    have h2 : ¬ P (Fin.last m) := by
      by_cases hp : P (Fin.last m)
      · simp [hp] at h
      · exact hp
    intro v
    refine Fin.lastCases h2 (fun w => ih h1 w) v

private theorem finCount_lt_of_remove {m : Nat} (P : Fin m → Prop) (v₀ : Fin m) (hv₀ : P v₀) :
    finCount (fun v => P v ∧ v ≠ v₀) < finCount P := by
  induction m with
  | zero => exact Fin.elim0 v₀
  | succ m ih =>
    simp only [finCount]
    refine Fin.lastCases ?_ ?_ v₀ hv₀
    · intro hlast
      have hle : finCount (fun i : Fin m => P i.castSucc ∧ ¬ i.castSucc = Fin.last m) ≤
          finCount (fun i : Fin m => P i.castSucc) :=
        finCount_le (fun _ h => h.1)
      simp [hlast]
      omega
    · intro j hj
      have hne : Fin.last m ≠ j.castSucc := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      have hcongr : finCount (fun i : Fin m => P i.castSucc ∧ i.castSucc ≠ j.castSucc) =
          finCount (fun i : Fin m => P i.castSucc ∧ i ≠ j) := by
        have hiff : ∀ i : Fin m, (P i.castSucc ∧ i.castSucc ≠ j.castSucc) ↔ (P i.castSucc ∧ i ≠ j) := by
          intro i; constructor
          · rintro ⟨hp, hne'⟩; exact ⟨hp, fun h => hne' (congrArg Fin.castSucc h)⟩
          · rintro ⟨hp, hne'⟩; exact ⟨hp, fun h => hne' (Fin.castSucc_inj.mp h)⟩
        exact congrArg finCount (funext (fun i => propext (hiff i)))
      rw [hcongr]
      have hlt := ih (fun i => P i.castSucc) j hj
      by_cases hlast : P (Fin.last m)
      · simp [hlast, hne]; omega
      · simp [hlast]; omega

/-- Shortcut any positive-weight path `γ` avoiding `v₀` at its endpoints by eliminating all
occurrences of `v₀` using the Schur-complemented edges `w' u x = w u x + w u v₀ * w v₀ x / d₀`. -/
private theorem schur_shortcut_path {n : Nat} (G G' : WeightedGraph K n) (v₀ : Fin n)
    (hge : ∀ u x, u ≠ v₀ → x ≠ v₀ → G.w u x ≤ G'.w u x)
    (hshort : ∀ u x, u ≠ v₀ → x ≠ v₀ → 0 < G.w u v₀ → 0 < G.w v₀ x → 0 < G'.w u x)
    {γ : List (Fin n)} (hp : G.IsPosPath γ)
    (hhead : ∀ u, γ.head? = some u → u ≠ v₀)
    (hlast : ∀ s, γ.getLast? = some s → s ≠ v₀) :
    ∃ γ' : List (Fin n), G'.IsPosPath γ' ∧ γ'.head? = γ.head? ∧ γ'.getLast? = γ.getLast? := by
  -- Strong induction on `γ.length`
  suffices ∀ k (γ : List (Fin n)), γ.length ≤ k → G.IsPosPath γ →
      (∀ u, γ.head? = some u → u ≠ v₀) → (∀ s, γ.getLast? = some s → s ≠ v₀) →
      ∃ γ', G'.IsPosPath γ' ∧ γ'.head? = γ.head? ∧ γ'.getLast? = γ.getLast? by
    exact this γ.length γ (Nat.le_refl _) hp hhead hlast
  intro k
  induction k with
  | zero =>
    intro γ hlen hp _ _
    cases γ with
    | nil => exact absurd rfl hp.ne_nil
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro γ hlen hp hhead hlast
    cases hp with
    | single v =>
      exact ⟨[v], WeightedGraph.IsPosPath.single v, rfl, rfl⟩
    | cons u v rest hw hp' =>
      have hu : u ≠ v₀ := hhead u rfl
      by_cases hv : v = v₀
      · -- `v = v₀`; look at the next vertex after `v`
        subst v
        cases hp' with
        | single _ =>
          exact absurd rfl (hlast v₀ (by simp))
        | cons _ x rest' hw2 hp'' =>
          by_cases hx : x = v₀
          · -- `u :: v₀ :: v₀ :: rest'` -> drop one `v₀` and recurse!
            subst x
            have hshorter : (u :: v₀ :: rest').length ≤ k := by
              simp only [List.length_cons] at hlen ⊢; omega
            have hpath' : G.IsPosPath (u :: v₀ :: rest') :=
              WeightedGraph.IsPosPath.cons u v₀ rest' hw hp''
            have hlast' : ∀ s, (u :: v₀ :: rest').getLast? = some s → s ≠ v₀ := by
              intro s hs; apply hlast s; simpa using hs
            rcases ih (u :: v₀ :: rest') hshorter hpath' hhead hlast' with ⟨γ', hpG', hh, hl⟩
            exact ⟨γ', hpG', hh, by simpa using hl⟩
          · -- `u ≠ v₀, v = v₀, x ≠ v₀`: shortcut `u — v₀ — x` to `u — x` in `G'`!
            have hshorter : (x :: rest').length ≤ k := by
              simp only [List.length_cons] at hlen ⊢; omega
            have hhead' : ∀ a, (x :: rest').head? = some a → a ≠ v₀ := by
              intro a ha; simp at ha; subst ha; exact hx
            have hlast' : ∀ s, (x :: rest').getLast? = some s → s ≠ v₀ := by
              intro s hs; apply hlast s; simpa using hs
            rcases ih (x :: rest') hshorter hp'' hhead' hlast' with ⟨γ', hpG', hh, hl⟩
            cases γ' with
            | nil => exact absurd rfl hpG'.ne_nil
            | cons x' rs' =>
              simp only [List.head?_cons, Option.some.injEq] at hh
              subst hh
              have hux' : 0 < G'.w u x' := hshort u x' hu hx hw hw2
              refine ⟨u :: x' :: rs', WeightedGraph.IsPosPath.cons u x' rs' hux' hpG', rfl, ?_⟩
              simpa using hl
      · -- `v ≠ v₀`: keep edge `(u, v)` in `G'` and recurse on `v :: rest`!
        have hshorter : (v :: rest).length ≤ k := by
          simp only [List.length_cons] at hlen ⊢; omega
        have hhead' : ∀ a, (v :: rest).head? = some a → a ≠ v₀ := by
          intro a ha; simp at ha; subst ha; exact hv
        have hlast' : ∀ s, (v :: rest).getLast? = some s → s ≠ v₀ := by
          intro s hs; apply hlast s; simpa using hs
        rcases ih (v :: rest) hshorter hp' hhead' hlast' with ⟨γ', hpG', hh, hl⟩
        cases γ' with
        | nil => exact absurd rfl hpG'.ne_nil
        | cons v' rs' =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          have huv' : 0 < G'.w u v' := by
            have := hge u v' hu hv; grind
          refine ⟨u :: v' :: rs', WeightedGraph.IsPosPath.cons u v' rs' huv' hpG', rfl, ?_⟩
          simpa using hl

/-- **Existence of Harmonic Extensions (`exists_harmonic_extension`)**:
For any weighted graph `G`, boundary `S : Fin n → Prop` such that every `v ∉ S` has a
positive-weight path to `S`, and any boundary values `b : Fin n → K`, there exists
`f : Fin n → K` agreeing with `b` on `S` and harmonic (`L f = 0`) outside `S`. -/
theorem exists_harmonic_extension {n : Nat} (G : WeightedGraph K n)
    (S : Fin n → Prop) (b : Fin n → K)
    (hpath : ∀ v, ¬ S v → G.HasPathTo S v) :
    ∃ f : Fin n → K, (∀ v, S v → f v = b v) ∧ (∀ v, ¬ S v → G.laplacian f v = 0) := by
  suffices ∀ k (G : WeightedGraph K n) (S : Fin n → Prop),
      finCount (fun v => ¬ S v) ≤ k →
      (∀ v, ¬ S v → G.HasPathTo S v) →
      ∃ f : Fin n → K, (∀ v, S v → f v = b v) ∧ (∀ v, ¬ S v → G.laplacian f v = 0) by
    exact this (finCount (fun v => ¬ S v)) G S (Nat.le_refl _) hpath
  intro k
  induction k with
  | zero =>
    intro G S hcnt _
    have hall : ∀ v, S v := fun v =>
      Classical.byContradiction fun hn => finCount_eq_zero (Nat.le_zero.mp hcnt) v hn
    exact ⟨b, fun _ _ => rfl, fun v hv => absurd (hall v) hv⟩
  | succ k ih =>
    intro G S hcnt hpath
    by_cases hall : ∀ v, S v
    · exact ⟨b, fun _ _ => rfl, fun v hv => absurd (hall v) hv⟩
    · have hex : ∃ v, ¬ S v :=
        Classical.byContradiction fun h =>
          hall (fun v => Classical.byContradiction fun hn => h ⟨v, hn⟩)
      rcases hex with ⟨v₀, hv₀⟩
      -- Degree of `v₀` (excluding self-loop) is strictly positive
      let d₀ : K := finSum (fun u => if u = v₀ then 0 else G.w v₀ u)
      have hd₀_pos : 0 < d₀ := by
        rcases hpath v₀ hv₀ with ⟨γ, hp, hhead, s, hlast, hs⟩
        -- Walk along `γ` to find first vertex `x ≠ v₀` adjacent to `v₀`
        have hex_adj : ∃ x, x ≠ v₀ ∧ 0 < G.w v₀ x := by
          clear ih hcnt hpath
          induction hp with
          | single a =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst hhead; subst hlast
            exact absurd hs hv₀
          | cons a x rest hw hp' ihp =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst a
            by_cases hx : x = v₀
            · subst x
              exact ihp rfl (by simpa using hlast)
            · exact ⟨x, hx, hw⟩
        rcases hex_adj with ⟨x, hxv₀, hwx⟩
        apply finSum_pos_of_nonneg_of_exists_pos
        · intro u
          by_cases hu : u = v₀
          · simp [hu]; exact Lean.Grind.Preorder.le_refl _
          · simp [hu]; exact G.w_nonneg v₀ u
        · exact ⟨x, by simp [hxv₀, hwx]⟩
      have hd₀_ne : d₀ ≠ 0 := by grind
      -- Schur-complemented graph `G'` eliminating `v₀`
      let w' : Fin n → Fin n → K := fun u x =>
        if u = v₀ ∨ x = v₀ then 0 else G.w u x + (G.w u v₀ * G.w v₀ x) / d₀
      let G' : WeightedGraph K n :=
        { w := w'
          w_nonneg := fun u x => by
            dsimp only [w']
            by_cases h : u = v₀ ∨ x = v₀
            · simp [h]; exact Lean.Grind.Preorder.le_refl _
            · simp only [h, ↓reduceIte]
              have h1 := G.w_nonneg u x
              have h2 := div_nonneg (mul_nonneg (G.w_nonneg u v₀) (G.w_nonneg v₀ x)) hd₀_pos
              grind
          w_symm := fun u x => by
            dsimp only [w']
            by_cases hu : u = v₀ <;> by_cases hx : x = v₀
            · simp [hu, hx]
            · simp [hu, hx]
            · simp [hu, hx]
            · simp only [hu, hx, or_self, ↓reduceIte]
              rw [G.w_symm u x, G.w_symm u v₀, G.w_symm v₀ x]
              grind }
      let S' : Fin n → Prop := fun v => S v ∨ v = v₀
      have hcnt' : finCount (fun v => ¬ S' v) ≤ k := by
        have hiff : ∀ v, (¬ S' v) ↔ (¬ S v ∧ v ≠ v₀) := by
          intro v; simp [S']
        have heq : finCount (fun v => ¬ S' v) = finCount (fun v => ¬ S v ∧ v ≠ v₀) :=
          congrArg finCount (funext (fun v => propext (hiff v)))
        rw [heq]
        have hlt := finCount_lt_of_remove (fun v => ¬ S v) v₀ hv₀
        dsimp only at hlt
        omega
      have hpath' : ∀ v, ¬ S' v → G'.HasPathTo S' v := by
        intro v hv
        have hvS : ¬ S v := fun h => hv (Or.inl h)
        have hvv₀ : v ≠ v₀ := fun h => hv (Or.inr h)
        rcases hpath v hvS with ⟨γ, hp, hhead, s, hlast, hs⟩
        have hhead' : ∀ u, γ.head? = some u → u ≠ v₀ := by
          intro u hu; rw [hhead] at hu; injection hu with hu'; subst hu'; exact hvv₀
        have hlast' : ∀ t, γ.getLast? = some t → t ≠ v₀ := by
          intro t ht; rw [hlast] at ht; injection ht with ht'; subst ht'
          intro heq; subst heq; exact hv₀ hs
        have hge : ∀ u x, u ≠ v₀ → x ≠ v₀ → G.w u x ≤ G'.w u x := by
          intro u x hu hx
          show G.w u x ≤ if u = v₀ ∨ x = v₀ then 0 else G.w u x + (G.w u v₀ * G.w v₀ x) / d₀
          simp only [hu, hx, or_self, ↓reduceIte]
          have h2 := div_nonneg (mul_nonneg (G.w_nonneg u v₀) (G.w_nonneg v₀ x)) hd₀_pos
          grind
        have hshort : ∀ u x, u ≠ v₀ → x ≠ v₀ → 0 < G.w u v₀ → 0 < G.w v₀ x → 0 < G'.w u x := by
          intro u x hu hx hw1 hw2
          show 0 < if u = v₀ ∨ x = v₀ then 0 else G.w u x + (G.w u v₀ * G.w v₀ x) / d₀
          simp only [hu, hx, or_self, ↓reduceIte]
          have h1 := G.w_nonneg u x
          have h2 := div_pos (mul_pos hw1 hw2) hd₀_pos
          grind
        rcases schur_shortcut_path G G' v₀ hge hshort hp hhead' hlast' with ⟨γ', hp', hh', hl'⟩
        exact ⟨γ', hp', by rw [hh', hhead], s, by rw [hl', hlast], Or.inl hs⟩
      rcases ih G' S' hcnt' hpath' with ⟨f', hf'b, hf'harm⟩
      -- Extend `f'` to `v₀` via weighted average
      let val₀ : K := finSum (fun u => if u = v₀ then 0 else G.w v₀ u * f' u) / d₀
      let f : Fin n → K := fun v => if v = v₀ then val₀ else f' v
      refine ⟨f, ?_, ?_⟩
      · intro v hv
        have hne : v ≠ v₀ := fun heq => by subst heq; exact hv₀ hv
        dsimp only [f]
        simp only [hne, ↓reduceIte]
        exact hf'b v (Or.inl hv)
      · intro v hv
        by_cases hvv₀ : v = v₀
        · -- Harmonicity at `v₀`
          subst v
          unfold WeightedGraph.laplacian
          have h1 : finSum (fun u => G.w v₀ u * (f v₀ - f u)) =
              finSum (fun u => if u = v₀ then 0 else G.w v₀ u * (val₀ - f' u)) := by
            apply finSum_congr
            intro u
            by_cases hu : u = v₀
            · subst u; simp [f]; grind
            · simp [f, hu]
          rw [h1]
          have h2 : finSum (fun u => if u = v₀ then 0 else G.w v₀ u * (val₀ - f' u)) =
              finSum (fun u => (if u = v₀ then 0 else G.w v₀ u) * val₀ -
                (if u = v₀ then 0 else G.w v₀ u * f' u)) := by
            apply finSum_congr
            intro u
            by_cases hu : u = v₀
            · simp [hu]; grind
            · simp [hu]; grind
          rw [h2, finSum_sub, finSum_mul_right]
          dsimp only [val₀, d₀]
          grind
        · -- Harmonicity at `v ≠ v₀` via Schur-complement identity
          have hvS' : ¬ S' v := fun h => h.elim hv hvv₀
          have hharm' : G'.laplacian f' v = 0 := hf'harm v hvS'
          have hlap_eq : G.laplacian f v = G'.laplacian f' v := by
            unfold WeightedGraph.laplacian
            -- Split `u = v₀` from `u ≠ v₀` in `G.laplacian f v`
            have hsplit : finSum (fun u => G.w v u * (f v - f u)) =
                finSum (fun u => if u = v₀ then 0 else G.w v u * (f' v - f' u)) +
                  G.w v v₀ * (f' v - val₀) := by
              have hs := finSum_split (fun u => u = v₀) (fun u => G.w v u * (f v - f u))
              rw [hs, Lean.Grind.Semiring.add_comm]
              congr 1
              · apply finSum_congr
                intro u
                by_cases hu : u = v₀
                · simp [hu]
                · simp [f, hu, hvv₀]
              · rw [finSum_single v₀ (fun u hu => by simp [hu])]
                simp [f, hvv₀]
            rw [hsplit]
            -- Express `G.w v v₀ * (f' v - val₀)` as a sum over `u ≠ v₀`
            have hschur : G.w v v₀ * (f' v - val₀) =
                finSum (fun u => if u = v₀ then 0 else ((G.w v v₀ * G.w v₀ u) / d₀) * (f' v - f' u)) := by
              have hnum : finSum (fun u => if u = v₀ then 0 else G.w v₀ u * (f' v - f' u)) =
                  d₀ * f' v - finSum (fun u => if u = v₀ then 0 else G.w v₀ u * f' u) := by
                have hc : finSum (fun u => if u = v₀ then 0 else G.w v₀ u * (f' v - f' u)) =
                    finSum (fun u => (if u = v₀ then 0 else G.w v₀ u) * f' v -
                      (if u = v₀ then 0 else G.w v₀ u * f' u)) := by
                  apply finSum_congr
                  intro u
                  by_cases hu : u = v₀
                  · simp [hu]; grind
                  · simp [hu]; grind
                rw [hc, finSum_sub, finSum_mul_right]
              have hrhs : finSum (fun u => if u = v₀ then 0 else ((G.w v v₀ * G.w v₀ u) / d₀) * (f' v - f' u)) =
                  (G.w v v₀ / d₀) * finSum (fun u => if u = v₀ then 0 else G.w v₀ u * (f' v - f' u)) := by
                rw [← finSum_mul_left]
                apply finSum_congr
                intro u
                by_cases hu : u = v₀
                · simp [hu]; grind
                · simp [hu]; grind
              rw [hrhs, hnum]
              dsimp only [val₀]
              grind
            rw [hschur, ← finSum_add]
            apply finSum_congr
            intro u
            by_cases hu : u = v₀
            · simp [G', w', hu, hvv₀]; grind
            · simp only [G', w', hu, hvv₀, or_self, ↓reduceIte]
              grind
          rw [hlap_eq, hharm']

end WeightedGraphs

/-! ### 4. Six-Terminal Electrical Networks, Harmonic Basis, and Effective Conductance -/

section SixTerminalNetworks

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

/-- Embedding of `A = {0, 1, 2}` into `Fin 6`. -/
def inA (a : Fin 3) : Fin 6 := ⟨a.val, by omega⟩

/-- Embedding of `B = {3, 4, 5}` into `Fin 6`. -/
def inB (b : Fin 3) : Fin 6 := ⟨b.val + 3, by omega⟩

theorem inA_ne_inB (a b : Fin 3) : inA a ≠ inB b := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [inA, inB] at hv
  omega

theorem inA_inj {a1 a2 : Fin 3} (h : inA a1 = inA a2) : a1 = a2 := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simpa [inA] using hv

theorem inB_inj {b1 b2 : Fin 3} (h : inB b1 = inB b2) : b1 = b2 := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [inB] at hv
  omega

/-- A connected finite weighted graph with 6 distinct terminals `T : Fin 6 → Fin n`
partitioned as `A = {T 0, T 1, T 2}` and `B = {T 3, T 4, T 5}`, equipped with a
harmonic basis `p : Fin 6 → Fin n → K`. -/
structure SixTerminalNetwork (K : Type u) [Lean.Grind.Field K] [LE K] [LT K]
    [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] (n : Nat) where
  G : WeightedGraph K n
  hconn : G.IsConnected
  T : Fin 6 → Fin n
  T_inj : ∀ i j, T i = T j → i = j
  p : Fin 6 → Fin n → K
  p_term : ∀ t s, p t (T s) = if t = s then 1 else 0
  p_harm : ∀ t v, (∀ s, v ≠ T s) → G.laplacian (p t) v = 0

/-- Predicate for being one of the 6 terminals. -/
def SixTerminalNetwork.IsTerm {n : Nat} (N : SixTerminalNetwork K n) (v : Fin n) : Prop :=
  ∃ s : Fin 6, v = N.T s

theorem SixTerminalNetwork.p_nonneg {n : Nat} (N : SixTerminalNetwork K n) (t : Fin 6)
    (v : Fin n) : 0 ≤ N.p t v := by
  refine discrete_max_principle N.G N.IsTerm (N.p t) ?_ ?_ ?_ v
  · intro u _
    exact N.hconn.hasPathTo ⟨t, rfl⟩ u
  · intro u hu
    have hneq : ∀ s, u ≠ N.T s := fun s hs => hu ⟨s, hs⟩
    rw [N.p_harm t u hneq]
    exact Lean.Grind.Preorder.le_refl _
  · rintro _ ⟨s, rfl⟩
    rw [N.p_term t s]
    by_cases hts : t = s
    · simp only [hts, ↓reduceIte]
      have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      grind
    · simp only [hts, ↓reduceIte]
      exact Lean.Grind.Preorder.le_refl _

theorem SixTerminalNetwork.p_sum_one {n : Nat} (N : SixTerminalNetwork K n) (v : Fin n) :
    finSum (fun t : Fin 6 => N.p t v) = 1 := by
  let g : Fin n → K := fun x => finSum (fun t : Fin 6 => N.p t x) - 1
  have hg_term : ∀ s : Fin 6, g (N.T s) = 0 := by
    intro s
    dsimp only [g]
    have hsum : finSum (fun t : Fin 6 => N.p t (N.T s)) = 1 := by
      rw [finSum_single s (fun t hts => by rw [N.p_term t s]; simp [hts])]
      rw [N.p_term s s]; simp
    rw [hsum]; grind
  have hg_harm : ∀ u, ¬ N.IsTerm u → N.G.laplacian g u = 0 := by
    intro u hu
    have hneq : ∀ s, u ≠ N.T s := fun s hs => hu ⟨s, hs⟩
    dsimp only [g]
    rw [N.G.laplacian_sub, N.G.laplacian_const]
    have hlap_sum : N.G.laplacian (fun x => finSum (fun t : Fin 6 => N.p t x)) u =
        finSum (fun t : Fin 6 => N.G.laplacian (N.p t) u) := by
      unfold WeightedGraph.laplacian
      calc finSum (fun y => N.G.w u y * (finSum (fun t => N.p t u) - finSum (fun t => N.p t y)))
          = finSum (fun y => finSum (fun t => N.G.w u y * (N.p t u - N.p t y))) := by
            apply finSum_congr
            intro y
            rw [← finSum_sub, ← finSum_mul_left]
        _ = finSum (fun t => finSum (fun y => N.G.w u y * (N.p t u - N.p t y))) := finSum_comm _
    rw [hlap_sum]
    have hz : finSum (fun t : Fin 6 => N.G.laplacian (N.p t) u) = 0 := by
      calc finSum (fun t : Fin 6 => N.G.laplacian (N.p t) u)
          = finSum (fun _ : Fin 6 => (0 : K)) :=
            finSum_congr (fun t => N.p_harm t u hneq)
        _ = 0 := finSum_zero
    rw [hz]; grind
  have hge : 0 ≤ g v := by
    refine discrete_max_principle N.G N.IsTerm g ?_ ?_ ?_ v
    · intro u _; exact N.hconn.hasPathTo ⟨0, rfl⟩ u
    · intro u hu; rw [hg_harm u hu]; exact Lean.Grind.Preorder.le_refl _
    · rintro _ ⟨s, rfl⟩; rw [hg_term s]; exact Lean.Grind.Preorder.le_refl _
  have hle : 0 ≤ -g v := by
    refine discrete_max_principle N.G N.IsTerm (fun x => -g x) ?_ ?_ ?_ v
    · intro u _; exact N.hconn.hasPathTo ⟨0, rfl⟩ u
    · intro u hu; rw [N.G.laplacian_neg, hg_harm u hu]; grind
    · rintro _ ⟨s, rfl⟩; dsimp only; rw [hg_term s]; grind
  dsimp only [g] at hge hle
  grind

theorem SixTerminalNetwork.p_le_one {n : Nat} (N : SixTerminalNetwork K n) (t : Fin 6)
    (v : Fin n) : N.p t v ≤ 1 := by
  have h := finSum_ge_single (fun r => N.p_nonneg r v) t
  rwa [N.p_sum_one v] at h

/-- Effective conductance (Dirichlet-to-Neumann off-diagonal response) between terminals `t` and `s`:
`C(t, s) = ∑ u, w(T s, u) * p_t(u)` (for `t ≠ s`, this equals `-(L p_t)(T s)`). -/
def SixTerminalNetwork.conductance {n : Nat} (N : SixTerminalNetwork K n) (t s : Fin 6) : K :=
  finSum (fun u => N.G.w (N.T s) u * N.p t u)

theorem SixTerminalNetwork.conductance_eq_neg_laplacian {n : Nat} (N : SixTerminalNetwork K n)
    {t s : Fin 6} (hts : t ≠ s) :
    N.conductance t s = -N.G.laplacian (N.p t) (N.T s) := by
  unfold SixTerminalNetwork.conductance WeightedGraph.laplacian
  rw [← finSum_neg]
  apply finSum_congr
  intro u
  rw [N.p_term t s]
  simp only [hts, ↓reduceIte]
  grind

theorem SixTerminalNetwork.conductance_symm {n : Nat} (N : SixTerminalNetwork K n)
    {t s : Fin 6} (hts : t ≠ s) :
    N.conductance t s = N.conductance s t := by
  have hgreen := N.G.green_identity (N.p s) (N.p t)
  have hlhs : finSum (fun v => N.p s v * N.G.laplacian (N.p t) v) =
      N.G.laplacian (N.p t) (N.T s) := by
    rw [finSum_single (N.T s)]
    · rw [N.p_term s s]; simp [Lean.Grind.Semiring.one_mul]
    · intro v hvs
      by_cases hterm : N.IsTerm v
      · rcases hterm with ⟨r, rfl⟩
        have hsr : s ≠ r := fun h => hvs (congrArg N.T h.symm)
        rw [N.p_term s r]; simp [hsr, Lean.Grind.Semiring.zero_mul]
      · have hneq : ∀ r, v ≠ N.T r := fun r hr => hterm ⟨r, hr⟩
        rw [N.p_harm t v hneq, Lean.Grind.Semiring.mul_zero]
  have hrhs : finSum (fun v => N.p t v * N.G.laplacian (N.p s) v) =
      N.G.laplacian (N.p s) (N.T t) := by
    rw [finSum_single (N.T t)]
    · rw [N.p_term t t]; simp [Lean.Grind.Semiring.one_mul]
    · intro v hvt
      by_cases hterm : N.IsTerm v
      · rcases hterm with ⟨r, rfl⟩
        have htr : t ≠ r := fun h => hvt (congrArg N.T h.symm)
        rw [N.p_term t r]; simp [htr, Lean.Grind.Semiring.zero_mul]
      · have hneq : ∀ r, v ≠ N.T r := fun r hr => hterm ⟨r, hr⟩
        rw [N.p_harm s v hneq, Lean.Grind.Semiring.mul_zero]
  rw [hlhs, hrhs] at hgreen
  rw [N.conductance_eq_neg_laplacian hts, N.conductance_eq_neg_laplacian hts.symm, hgreen]

theorem SixTerminalNetwork.conductance_nonneg {n : Nat} (N : SixTerminalNetwork K n)
    (t s : Fin 6) : 0 ≤ N.conductance t s :=
  finSum_nonneg (fun u => mul_nonneg (N.G.w_nonneg _ _) (N.p_nonneg t u))

/-- Total internal conductance within terminal group `A = {0, 1, 2}`. -/
def SixTerminalNetwork.S_A {n : Nat} (N : SixTerminalNetwork K n) : K :=
  N.conductance (inA 0) (inA 1) + N.conductance (inA 0) (inA 2) + N.conductance (inA 1) (inA 2)

/-- Total internal conductance within terminal group `B = {3, 4, 5}`. -/
def SixTerminalNetwork.S_B {n : Nat} (N : SixTerminalNetwork K n) : K :=
  N.conductance (inB 0) (inB 1) + N.conductance (inB 0) (inB 2) + N.conductance (inB 1) (inB 2)

end SixTerminalNetworks

/-! ### 5. Harmonic Separation Lemma & Explicit $K_{3,3}$ Minor -/

section HarmonicSeparation

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

/-- Superlevel set `B_t := {v | p_t(v) > 1/2}`. -/
def SixTerminalNetwork.Bset {n : Nat} (N : SixTerminalNetwork K n) (t : Fin 6) (v : Fin n) : Prop :=
  (1 : K) / 2 < N.p t v

/-- Pairwise superlevel set `W_{a, b} := {v | p_a(v) + p_b(v) > 3/4}`. -/
def SixTerminalNetwork.Wset {n : Nat} (N : SixTerminalNetwork K n) (a b : Fin 6) (v : Fin n) : Prop :=
  (3 : K) / 4 < N.p a v + N.p b v

theorem SixTerminalNetwork.Bset_mem_term {n : Nat} (N : SixTerminalNetwork K n) (t : Fin 6) :
    N.Bset t (N.T t) := by
  unfold SixTerminalNetwork.Bset
  rw [N.p_term t t]; simp only [↓reduceIte]
  have h2 : (0 : K) < 2 := zero_lt_two
  have hinv : (0 : K) < (2 : K)⁻¹ := inv_pos h2
  have hmul : (2 : K) * ((1 : K) / 2) = 1 := by grind
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

theorem SixTerminalNetwork.Wset_mem_left {n : Nat} (N : SixTerminalNetwork K n)
    {a b : Fin 6} (hab : a ≠ b) : N.Wset a b (N.T a) := by
  unfold SixTerminalNetwork.Wset
  rw [N.p_term a a, N.p_term b a]
  simp only [↓reduceIte, hab.symm]
  have h4 : (0 : K) < 4 := zero_lt_four
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hmul : (4 : K) * ((3 : K) / 4) = 3 := by grind
  have hlt : (4 : K) * ((3 : K) / 4) < (4 : K) * (1 + 0) := by grind
  have hinv : 0 < (4 : K)⁻¹ := inv_pos h4
  have hlt2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hlt hinv
  have hl : (4 : K)⁻¹ * ((4 : K) * ((3 : K) / 4)) = (3 : K) / 4 := by grind
  have hr : (4 : K)⁻¹ * ((4 : K) * (1 + 0)) = 1 + 0 := by grind
  rw [hl, hr] at hlt2
  exact hlt2

theorem SixTerminalNetwork.Wset_mem_right {n : Nat} (N : SixTerminalNetwork K n)
    {a b : Fin 6} (hab : a ≠ b) : N.Wset a b (N.T b) := by
  unfold SixTerminalNetwork.Wset
  have h := N.Wset_mem_left hab.symm
  unfold SixTerminalNetwork.Wset at h
  grind

/-- The 6 superlevel sets `B_t` are pairwise disjoint. -/
theorem SixTerminalNetwork.Bset_disjoint {n : Nat} (N : SixTerminalNetwork K n)
    {t s : Fin 6} (hts : t ≠ s) (v : Fin n) : ¬ (N.Bset t v ∧ N.Bset s v) := by
  rintro ⟨ht, hs⟩
  unfold SixTerminalNetwork.Bset at ht hs
  have hpair := finSum_ge_pair (fun r => N.p_nonneg r v) hts
  rw [N.p_sum_one v] at hpair
  have hhalf : (1 : K) / 2 + (1 : K) / 2 = 1 := by
    have h2 : (2 : K) ≠ 0 := by have := zero_lt_two (K := K); grind
    grind
  grind

/-- Each superlevel set `B_t` is connected: every `v ∈ B_t` is reachable from `T t`
via a positive-weight path staying inside `B_t`. -/
theorem SixTerminalNetwork.Bset_connected {n : Nat} (N : SixTerminalNetwork K n)
    (t : Fin 6) {v : Fin n} (hv : N.Bset t v) :
    N.G.ReachableIn (N.Bset t) (N.T t) v := by
  refine Classical.byContradiction fun hnot => ?_
  let C : Fin n → Prop := fun u => N.Bset t u ∧ ¬ N.G.ReachableIn (N.Bset t) (N.T t) u
  have hC_no_term : ∀ u, C u → ¬ N.IsTerm u := by
    rintro u ⟨huB, huNR⟩ ⟨s, rfl⟩
    by_cases hts : t = s
    · subst hts
      exact huNR (WeightedGraph.ReachableIn.refl (N.Bset_mem_term t))
    · exact N.Bset_disjoint hts (N.T s) ⟨huB, N.Bset_mem_term s⟩
  have hDMP : ∀ u, C u → 0 ≤ (1 : K) / 2 - N.p t u := by
    refine domain_max_principle N.G C (fun x => (1 : K) / 2 - N.p t x) ?_ ?_ ?_
    · intro u _
      exact N.hconn.hasPathTo (s := N.T t) (fun h => h.2 (WeightedGraph.ReachableIn.refl (N.Bset_mem_term t))) u
    · intro u huC
      have hnt := hC_no_term u huC
      have hneq : ∀ s, u ≠ N.T s := fun s hs => hnt ⟨s, hs⟩
      rw [N.G.laplacian_sub, N.G.laplacian_const, N.p_harm t u hneq]
      grind
    · intro x hxC ⟨u, huC, hw⟩
      have hx_not_B : ¬ N.Bset t x := by
        intro hxB
        have hxR : N.G.ReachableIn (N.Bset t) (N.T t) x :=
          Classical.byContradiction fun hxNR => hxC ⟨hxB, hxNR⟩
        have huR : N.G.ReachableIn (N.Bset t) (N.T t) u :=
          hxR.step (by rw [N.G.w_symm]; exact hw) huC.1
        exact huC.2 huR
      unfold SixTerminalNetwork.Bset at hx_not_B
      grind
  have hle := hDMP v ⟨hv, hnot⟩
  unfold SixTerminalNetwork.Bset at hv
  grind

private theorem mem_of_mem_dropLast {α : Type _} {l : List α} {x : α} (h : x ∈ l.dropLast) :
    x ∈ l := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    cases rest with
    | nil => simp at h
    | cons b bs =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih h')

/-- Internal vertices of a path `γ` (all elements strictly between the first and last vertex). -/
def internalVertices {α : Type _} : List α → List α
  | [] => []
  | [_] => []
  | _ :: rest => rest.dropLast

theorem internalVertices_subset {α : Type _} {γ : List α} {x : α} (hx : x ∈ internalVertices γ) :
    x ∈ γ := by
  cases γ with
  | nil => simp [internalVertices] at hx
  | cons a rest =>
    cases rest with
    | nil => simp [internalVertices] at hx
    | cons b bs =>
      simp only [internalVertices] at hx
      exact List.mem_cons_of_mem a (mem_of_mem_dropLast hx)

/-- An explicit **`K_{3,3}` minor** of a weighted graph `G`:
- 6 pairwise disjoint, nonempty, connected branch sets `branch : Fin 6 → Fin n → Prop`;
- 9 positive-weight paths `path : Fin 3 → Fin 3 → List (Fin n)` connecting `branch (inA a)`
  to `branch (inB b)`, whose internal vertices are disjoint from all 6 branch sets and
  pairwise disjoint across all 9 pairs `(a, b) ∈ Fin 3 × Fin 3`. -/
structure K33Minor {n : Nat} (G : WeightedGraph K n) where
  branch : Fin 6 → Fin n → Prop
  branch_nonempty : ∀ t : Fin 6, ∃ v, branch t v
  branch_connected : ∀ t : Fin 6, ∀ u v, branch t u → branch t v → G.ReachableIn (branch t) u v
  branch_disjoint : ∀ t s : Fin 6, t ≠ s → ∀ v, ¬ (branch t v ∧ branch s v)
  path : Fin 3 → Fin 3 → List (Fin n)
  path_valid : ∀ a b : Fin 3, G.IsPosPath (path a b)
  path_length : ∀ a b : Fin 3, 2 ≤ (path a b).length
  path_start : ∀ a b : Fin 3, ∃ u, (path a b).head? = some u ∧ branch (inA a) u
  path_end : ∀ a b : Fin 3, ∃ v, (path a b).getLast? = some v ∧ branch (inB b) v
  path_internal_outside_branch : ∀ a b : Fin 3, ∀ x ∈ internalVertices (path a b),
    ∀ t : Fin 6, ¬ branch t x
  path_internal_disjoint : ∀ a1 b1 a2 b2 : Fin 3, (a1 ≠ a2 ∨ b1 ≠ b2) →
    ∀ x, x ∈ internalVertices (path a1 b1) → x ∉ internalVertices (path a2 b2)

private theorem trim_last_PA {n : Nat} (G : WeightedGraph K n) (PA : Fin n → Prop)
    {γ : List (Fin n)} (hp : G.IsPosPath γ) (hex : ∃ x ∈ γ, PA x) :
    ∃ π₁ : List (Fin n), G.IsPosPath π₁ ∧
      (∃ u, π₁.head? = some u ∧ PA u) ∧
      π₁.getLast? = γ.getLast? ∧
      (∀ x ∈ π₁, x ∈ γ) ∧
      (∀ x ∈ π₁.tail, ¬ PA x) := by
  induction hp with
  | single a =>
    rcases hex with ⟨x, hx, hPA⟩
    simp only [List.mem_singleton] at hx; subst x
    exact ⟨[a], WeightedGraph.IsPosPath.single a, ⟨a, rfl, hPA⟩, rfl,
      fun _ h => h, fun _ h => by simp at h⟩
  | cons a b rest hw hp' ih =>
    by_cases htail : ∃ x ∈ (b :: rest), PA x
    · rcases ih htail with ⟨π₁, hp₁, hhead₁, hlast₁, hsub₁, hnotA₁⟩
      refine ⟨π₁, hp₁, hhead₁, ?_, fun x hx => List.mem_cons_of_mem a (hsub₁ x hx), hnotA₁⟩
      rw [hlast₁]
      simp
    · have hPAa : PA a := by
        rcases hex with ⟨x, hx, hPAx⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hPAx
        · exact absurd ⟨x, hx', hPAx⟩ htail
      exact ⟨a :: b :: rest, WeightedGraph.IsPosPath.cons a b rest hw hp', ⟨a, rfl, hPAa⟩, rfl,
        fun _ h => h, fun x hx hPAx => htail ⟨x, hx, hPAx⟩⟩

private theorem trim_first_PB {n : Nat} (G : WeightedGraph K n) (PB : Fin n → Prop)
    {γ : List (Fin n)} (hp : G.IsPosPath γ) (hex : ∃ x ∈ γ, PB x) :
    ∃ π : List (Fin n), G.IsPosPath π ∧
      π.head? = γ.head? ∧
      (∃ v, π.getLast? = some v ∧ PB v) ∧
      (∀ x ∈ π, x ∈ γ) ∧
      (∀ x ∈ π.dropLast, ¬ PB x) ∧
      (∀ x ∈ π.tail, x ∈ γ.tail) := by
  induction hp with
  | single a =>
    rcases hex with ⟨x, hx, hPB⟩
    simp only [List.mem_singleton] at hx; subst x
    exact ⟨[a], WeightedGraph.IsPosPath.single a, rfl, ⟨a, rfl, hPB⟩,
      fun _ h => h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons a b rest hw hp' ih =>
    by_cases hPBa : PB a
    · exact ⟨[a], WeightedGraph.IsPosPath.single a, rfl, ⟨a, rfl, hPBa⟩,
        fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self,
        fun _ h => by simp at h, fun _ h => by simp at h⟩
    · have htail : ∃ x ∈ (b :: rest), PB x := by
        rcases hex with ⟨x, hx, hPBx⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hPBx hPBa
        · exact ⟨x, hx', hPBx⟩
      rcases ih htail with ⟨π', hp', hhead', hlast', hsub', hdrop', _⟩
      cases π' with
      | nil => exact absurd rfl hp'.ne_nil
      | cons b' bs' =>
        simp only [List.head?_cons, Option.some.injEq] at hhead'
        subst b'
        refine ⟨a :: b :: bs', WeightedGraph.IsPosPath.cons a b bs' hw hp', rfl, ?_, ?_, ?_, ?_⟩
        · rcases hlast' with ⟨v, hv, hPBv⟩
          exact ⟨v, by simpa using hv, hPBv⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hsub' x hx')
        · intro x hx
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs')] at hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hPBa
          · exact hdrop' x hx'
        · intro x hx
          exact hsub' x hx

/-- Given a positive-weight path `γ` starting in `PA` and ending in `PB` (with `PA`, `PB` disjoint),
trim `γ` to a subpath starting at a vertex in `PA`, ending at a vertex in `PB`, with all internal
vertices outside `PA` and `PB` (and staying inside `γ`). -/
private theorem trim_path_between {n : Nat} (G : WeightedGraph K n)
    (PA PB : Fin n → Prop) (hdisj : ∀ v, ¬ (PA v ∧ PB v))
    {γ : List (Fin n)} (hp : G.IsPosPath γ)
    (hstart : ∃ u, γ.head? = some u ∧ PA u)
    (hend : ∃ v, γ.getLast? = some v ∧ PB v) :
    ∃ π : List (Fin n), G.IsPosPath π ∧ 2 ≤ π.length ∧
      (∃ u, π.head? = some u ∧ PA u) ∧
      (∃ v, π.getLast? = some v ∧ PB v) ∧
      (∀ x ∈ π, x ∈ γ) ∧
      (∀ x ∈ internalVertices π, ¬ PA x ∧ ¬ PB x) := by
  have hexA : ∃ x ∈ γ, PA x := by
    rcases hstart with ⟨u, hu, hPA⟩
    cases γ with
    | nil => simp at hu
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hu; subst hu
      exact ⟨a, List.mem_cons_self, hPA⟩
  rcases trim_last_PA G PA hp hexA with ⟨π₁, hp₁, ⟨u, hu₁, hPAu⟩, hlast₁, hsub₁, hnotA₁⟩
  have hexB : ∃ x ∈ π₁, PB x := by
    rcases hend with ⟨v, hv, hPB⟩
    have hv₁ : π₁.getLast? = some v := by rw [hlast₁, hv]
    exact ⟨v, List.mem_of_getLast? hv₁, hPB⟩
  rcases trim_first_PB G PB hp₁ hexB with ⟨π, hp', hhead', ⟨v, hv', hPBv⟩, hsub', hdrop', htail'⟩
  have hhead_u : π.head? = some u := by rw [hhead', hu₁]
  have hlen : 2 ≤ π.length := by
    cases π with
    | nil => exact absurd rfl hp'.ne_nil
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead_u
        simp only [List.getLast?_singleton, Option.some.injEq] at hv'
        subst hhead_u; subst hv'
        exact absurd ⟨hPAu, hPBv⟩ (hdisj a)
      | cons b bs => simp
  refine ⟨π, hp', hlen, ⟨u, hhead_u, hPAu⟩, ⟨v, hv', hPBv⟩,
    fun x hx => hsub₁ x (hsub' x hx), ?_⟩
  intro x hx
  cases π with
  | nil => simp [internalVertices] at hx
  | cons a rest =>
    cases rest with
    | nil => simp [internalVertices] at hx
    | cons b bs =>
      simp only [internalVertices] at hx
      have hx_tail : x ∈ (a :: b :: bs).tail := mem_of_mem_dropLast hx
      have hx_notA : ¬ PA x := hnotA₁ x (htail' x hx_tail)
      have hx_drop : x ∈ (a :: b :: bs).dropLast := by
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)]
        exact List.mem_cons_of_mem a hx
      have hx_notB : ¬ PB x := hdrop' x hx_drop
      exact ⟨hx_notA, hx_notB⟩

/-- **Harmonic Separation Lemma (`harmonic_separation_or_k33_minor`)**:
Either `N.G` contains an explicit `K_{3,3}` minor (formed by the 6 disjoint connected branch sets
`B_t := {v | p_t(v) > 1/2}` and 9 pairwise internally-vertex-disjoint paths in `W_{a, b}`), OR
there exist `a, b : Fin 3` such that:
1. No positive-weight path from `T (inA a)` to `T (inB b)` stays in `W_{a, b}` (equivalently,
   `S := {v | p_{inA a}(v) + p_{inB b}(v) ≤ 3/4}` separates `T (inA a)` from `T (inB b)` in `N.G`);
2. The direct edge weight `w (T (inA a)) (T (inB b)) = 0`. -/
theorem harmonic_separation_or_k33_minor {n : Nat} (N : SixTerminalNetwork K n) :
    Nonempty (K33Minor N.G) ∨
      ∃ a b : Fin 3,
        ¬ N.G.ReachableIn (N.Wset (inA a) (inB b)) (N.T (inA a)) (N.T (inB b)) ∧
        N.G.w (N.T (inA a)) (N.T (inB b)) = 0 := by
  by_cases hall : ∀ a b : Fin 3,
      N.G.ReachableIn (N.Wset (inA a) (inB b)) (N.T (inA a)) (N.T (inB b))
  · -- Construct explicit `K_{3,3}` minor by trimming each path `γ_{a, b}` in `W_{a, b}`!
    left
    have htrim : ∀ a b : Fin 3,
        ∃ π : List (Fin n), N.G.IsPosPath π ∧ 2 ≤ π.length ∧
          (∃ u, π.head? = some u ∧ N.Bset (inA a) u) ∧
          (∃ v, π.getLast? = some v ∧ N.Bset (inB b) v) ∧
          (∀ x ∈ π, N.Wset (inA a) (inB b) x) ∧
          (∀ x ∈ internalVertices π, ¬ N.Bset (inA a) x ∧ ¬ N.Bset (inB b) x) := by
      intro a b
      rcases hall a b with ⟨γ, hp, hhead, hlast, hW⟩
      rcases trim_path_between N.G (N.Bset (inA a)) (N.Bset (inB b))
          (N.Bset_disjoint (inA_ne_inB a b)) hp
          ⟨N.T (inA a), hhead, N.Bset_mem_term (inA a)⟩
          ⟨N.T (inB b), hlast, N.Bset_mem_term (inB b)⟩ with
        ⟨π, hp', hlen, hstart, hend, hsub, hint⟩
      exact ⟨π, hp', hlen, hstart, hend, fun x hx => hW x (hsub x hx), hint⟩
    let chosen : Fin 3 → Fin 3 → List (Fin n) := fun a b => Classical.choose (htrim a b)
    have hspec : ∀ a b : Fin 3,
        N.G.IsPosPath (chosen a b) ∧ 2 ≤ (chosen a b).length ∧
        (∃ u, (chosen a b).head? = some u ∧ N.Bset (inA a) u) ∧
        (∃ v, (chosen a b).getLast? = some v ∧ N.Bset (inB b) v) ∧
        (∀ x ∈ chosen a b, N.Wset (inA a) (inB b) x) ∧
        (∀ x ∈ internalVertices (chosen a b), ¬ N.Bset (inA a) x ∧ ¬ N.Bset (inB b) x) :=
      fun a b => Classical.choose_spec (htrim a b)
    -- Key potential bounds on internal vertices of `chosen a b`:
    -- `p_{inA a}(x) > 1/4`, `p_{inB b}(x) > 1/4`, and `p_t(x) < 1/4` for all `t ∉ {inA a, inB b}`.
    have hint_bounds : ∀ a b : Fin 3, ∀ x ∈ internalVertices (chosen a b),
        (1 : K) / 4 < N.p (inA a) x ∧ (1 : K) / 4 < N.p (inB b) x ∧
        ∀ t : Fin 6, t ≠ inA a → t ≠ inB b → N.p t x < (1 : K) / 4 := by
      intro a b x hx
      have hs := hspec a b
      have hWx : (3 : K) / 4 < N.p (inA a) x + N.p (inB b) x :=
        hs.2.2.2.2.1 x (internalVertices_subset hx)
      have hnotA : ¬ ((1 : K) / 2 < N.p (inA a) x) := (hs.2.2.2.2.2 x hx).1
      have hnotB : ¬ ((1 : K) / 2 < N.p (inB b) x) := (hs.2.2.2.2.2 x hx).2
      have h4ne : (4 : K) ≠ 0 := by have := zero_lt_four (K := K); grind
      have h2ne : (2 : K) ≠ 0 := by have := zero_lt_two (K := K); grind
      have hfrac1 : (3 : K) / 4 - (1 : K) / 2 = (1 : K) / 4 := by grind
      have hfrac2 : (1 : K) - (3 : K) / 4 = (1 : K) / 4 := by grind
      have hpa : (1 : K) / 4 < N.p (inA a) x := by grind
      have hpb : (1 : K) / 4 < N.p (inB b) x := by grind
      refine ⟨hpa, hpb, fun t hta htb => ?_⟩
      -- `p_t(x) + p_{inA a}(x) + p_{inB b}(x) ≤ ∑ r, p_r(x) = 1`
      have hsum3 : N.p t x + (N.p (inA a) x + N.p (inB b) x) ≤ 1 := by
        rw [← N.p_sum_one x]
        have hle : finSum (fun r : Fin 6 =>
            (if r = t then N.p r x else 0) +
            (if r = inA a then N.p r x else 0) +
            (if r = inB b then N.p r x else 0)) ≤ finSum (fun r : Fin 6 => N.p r x) := by
          apply finSum_le_finSum
          intro r
          have hnn := N.p_nonneg r x
          by_cases h1 : r = t
          · subst h1
            simp only [↓reduceIte, hta, htb]
            grind
          · by_cases h2 : r = inA a
            · subst h2
              simp only [h1, ↓reduceIte, inA_ne_inB a b]
              grind
            · by_cases h3 : r = inB b
              · subst h3
                simp only [h1, h2, ↓reduceIte]
                grind
              · simp only [h1, h2, h3, ↓reduceIte]
                grind
        rw [finSum_add, finSum_add, finSum_ite_eq, finSum_ite_eq, finSum_ite_eq] at hle
        grind
      grind
    refine ⟨{
      branch := N.Bset
      branch_nonempty := fun t => ⟨N.T t, N.Bset_mem_term t⟩
      branch_connected := fun t u v hu hv =>
        (N.Bset_connected t hu).symm.trans (N.Bset_connected t hv)
      branch_disjoint := fun t s hts v => N.Bset_disjoint hts v
      path := chosen
      path_valid := fun a b => (hspec a b).1
      path_length := fun a b => (hspec a b).2.1
      path_start := fun a b => (hspec a b).2.2.1
      path_end := fun a b => (hspec a b).2.2.2.1
      path_internal_outside_branch := fun a b x hx t => by
        by_cases hta : t = inA a
        · subst hta; exact ((hspec a b).2.2.2.2.2 x hx).1
        · by_cases htb : t = inB b
          · subst htb; exact ((hspec a b).2.2.2.2.2 x hx).2
          · have hlt := (hint_bounds a b x hx).2.2 t hta htb
            unfold SixTerminalNetwork.Bset
            have h4 : (0 : K) < 4 := zero_lt_four
            have h2 : (0 : K) < 2 := zero_lt_two
            have hinv4 : (0 : K) < (4 : K)⁻¹ := inv_pos h4
            have h14_lt_12 : (1 : K) / 4 < (1 : K) / 2 := by
              have : (1 : K) / 2 - (1 : K) / 4 = (1 : K) / 4 := by grind
              have : (0 : K) < (1 : K) / 4 := div_pos Lean.Grind.OrderedRing.zero_lt_one h4
              grind
            grind
      path_internal_disjoint := fun a1 b1 a2 b2 hne x hx1 hx2 => by
        have hb1 := hint_bounds a1 b1 x hx1
        have hb2 := hint_bounds a2 b2 x hx2
        rcases hne with ha | hb
        · have h1 := hb1.2.2 (inA a2) (fun h => ha (inA_inj h.symm)) (inA_ne_inB a2 b1)
          have h2 := hb2.1
          grind
        · have h1 := hb1.2.2 (inB b2) (inA_ne_inB a1 b2).symm (fun h => hb (inB_inj h.symm))
          have h2 := hb2.2.1
          grind
    }⟩
  · -- Contrapositive: some `(a, b)` is not reachable in `W_{a, b}` (hence `w(T a, T b) = 0`)
    right
    have hex : ∃ a b : Fin 3,
        ¬ N.G.ReachableIn (N.Wset (inA a) (inB b)) (N.T (inA a)) (N.T (inB b)) :=
      Classical.byContradiction fun h =>
        hall (fun a b => Classical.byContradiction fun hnr => h ⟨a, b, hnr⟩)
    rcases hex with ⟨a, b, hnr⟩
    refine ⟨a, b, hnr, ?_⟩
    have hnn := N.G.w_nonneg (N.T (inA a)) (N.T (inB b))
    refine Classical.byContradiction fun hne => ?_
    have hwpos : 0 < N.G.w (N.T (inA a)) (N.T (inB b)) := by grind
    have hreach : N.G.ReachableIn (N.Wset (inA a) (inB b)) (N.T (inA a)) (N.T (inB b)) :=
      (WeightedGraph.ReachableIn.refl (N.Wset_mem_left (inA_ne_inB a b))).step hwpos
        (N.Wset_mem_right (inA_ne_inB a b))
    exact hnr hreach

end HarmonicSeparation

/-! ### 6. 2-Step Discrete Maximum Principle Bound (`k33_free_conductance_bound`) -/

section ConductanceBound

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

omit [LE K] [LT K] [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] in
private theorem finSum6_eq (f : Fin 6 → K) :
    finSum f = f (inA 0) + f (inA 1) + f (inA 2) + f (inB 0) + f (inB 1) + f (inB 2) := by
  have h0 : inA 0 = (0 : Fin 6) := rfl
  have h1 : inA 1 = (1 : Fin 6) := rfl
  have h2 : inA 2 = (2 : Fin 6) := rfl
  have h3 : inB 0 = (3 : Fin 6) := rfl
  have h4 : inB 1 = (4 : Fin 6) := rfl
  have h5 : inB 2 = (5 : Fin 6) := rfl
  rw [h0, h1, h2, h3, h4, h5]
  simp only [finSum]
  grind

omit [LE K] [LT K] [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] in
private theorem finSum3_eq (f : Fin 3 → K) :
    finSum f = f 0 + f 1 + f 2 := by
  simp only [finSum]
  grind

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-- Step 1 of the 2-Step DMP: construct `g = p_{ta} - φ` vanishing on `S2` with `g(T ta) = 1`,
harmonic off `T ∪ S2`, and with total `S2 \ T` flux bounded by `β * S_B`. -/
private theorem step1_build_g {n : Nat} (N : SixTerminalNetwork K n)
    (ta tb : Fin 6) (β : K) (hβ_nn : 0 ≤ β)
    (qB : Fin n → K) (hqB_nn : ∀ v, 0 ≤ qB v)
    (hqB_harm : ∀ v, ¬ N.IsTerm v → N.G.laplacian qB v = 0)
    (hfluxB : finSum (fun u => N.G.w (N.T tb) u * qB u) ≤ N.S_B)
    (S2 : Fin n → Prop) (hS2_not_ta : ¬ S2 (N.T ta))
    (hS2_bound : ∀ v, S2 v → N.p ta v ≤ β * qB v) :
    ∃ g : Fin n → K,
      (∀ v, 0 ≤ g v) ∧
      g (N.T ta) = 1 ∧
      (∀ v, S2 v → g v = 0) ∧
      (∀ v, ¬ (N.IsTerm v ∨ S2 v) → N.G.laplacian g v = 0) ∧
      finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then
        N.p tb v * finSum (fun u => N.G.w v u * g u) else 0) ≤ β * N.S_B := by
  let Bφ : Fin n → Prop := fun v => N.IsTerm v ∨ S2 v
  let bφ : Fin n → K := fun v => if S2 v then N.p ta v else 0
  rcases exists_harmonic_extension N.G Bφ bφ
      (fun v _ => N.hconn.hasPathTo (s := N.T ta) (Or.inl ⟨ta, rfl⟩) v) with
    ⟨φ, hφ_bdy, hφ_harm⟩
  have hφ_term : ∀ s : Fin 6, φ (N.T s) = 0 := by
    intro s
    rw [hφ_bdy (N.T s) (Or.inl ⟨s, rfl⟩)]
    dsimp only [bφ]
    by_cases hs : S2 (N.T s)
    · simp only [hs, ↓reduceIte]
      have hne : ta ≠ s := fun heq => by subst heq; exact hS2_not_ta hs
      rw [N.p_term ta s]; simp [hne]
    · simp [hs]
  have hφ_S2 : ∀ v, S2 v → φ v = N.p ta v := by
    intro v hv
    rw [hφ_bdy v (Or.inr hv)]
    simp [bφ, hv]
  have hφ_le_pa : ∀ v, φ v ≤ N.p ta v := by
    have hdiff := discrete_max_principle N.G Bφ (fun v => N.p ta v - φ v)
      (fun v _ => N.hconn.hasPathTo (s := N.T ta) (Or.inl ⟨ta, rfl⟩) v)
      (fun v hv => by
        have hnt : ¬ N.IsTerm v := fun h => hv (Or.inl h)
        have hneq : ∀ s, v ≠ N.T s := fun s hs => hnt ⟨s, hs⟩
        rw [N.G.laplacian_sub, N.p_harm ta v hneq, hφ_harm v hv]
        grind)
      (fun v hv => by
        dsimp only
        rcases hv with ⟨s, rfl⟩ | hs
        · rw [hφ_term s]; have := N.p_nonneg ta (N.T s); grind
        · rw [hφ_S2 v hs]; grind)
    intro v; have := hdiff v; grind
  have hφ_le_βqB : ∀ v, φ v ≤ β * qB v := by
    have hdiff := discrete_max_principle N.G Bφ (fun v => β * qB v - φ v)
      (fun v _ => N.hconn.hasPathTo (s := N.T ta) (Or.inl ⟨ta, rfl⟩) v)
      (fun v hv => by
        have hnt : ¬ N.IsTerm v := fun h => hv (Or.inl h)
        rw [N.G.laplacian_sub, N.G.laplacian_smul, hqB_harm v hnt, hφ_harm v hv]
        grind)
      (fun v hv => by
        dsimp only
        rcases hv with ⟨s, rfl⟩ | hs
        · rw [hφ_term s]; have := mul_nonneg hβ_nn (hqB_nn (N.T s)); grind
        · rw [hφ_S2 v hs]; have := hS2_bound v hs; grind)
    intro v; have := hdiff v; grind
  let g : Fin n → K := fun v => N.p ta v - φ v
  have hg_nn : ∀ v, 0 ≤ g v := fun v => by dsimp only [g]; have := hφ_le_pa v; grind
  have hg_ta : g (N.T ta) = 1 := by
    dsimp only [g]; rw [N.p_term ta ta, hφ_term ta]; simp only [↓reduceIte]; grind
  have hg_S2 : ∀ v, S2 v → g v = 0 := fun v hv => by
    dsimp only [g]; rw [hφ_S2 v hv]; grind
  have hg_harm : ∀ v, ¬ Bφ v → N.G.laplacian g v = 0 := by
    intro v hv
    have hnt : ¬ N.IsTerm v := fun h => hv (Or.inl h)
    have hneq : ∀ s, v ≠ N.T s := fun s hs => hnt ⟨s, hs⟩
    dsimp only [g]
    rw [N.G.laplacian_sub, N.p_harm ta v hneq, hφ_harm v hv]; grind
  refine ⟨g, hg_nn, hg_ta, hg_S2, hg_harm, ?_⟩
  have hgreen := N.G.green_identity (N.p tb) φ
  have hrhs0 : finSum (fun v => φ v * N.G.laplacian (N.p tb) v) = 0 := by
    calc finSum (fun v => φ v * N.G.laplacian (N.p tb) v)
        = finSum (fun _ : Fin n => (0 : K)) := by
          apply finSum_congr; intro v
          by_cases ht : N.IsTerm v
          · rcases ht with ⟨s, rfl⟩; rw [hφ_term s, Lean.Grind.Semiring.zero_mul]
          · have hneq : ∀ s, v ≠ N.T s := fun s hs => ht ⟨s, hs⟩
            rw [N.p_harm tb v hneq, Lean.Grind.Semiring.mul_zero]
      _ = 0 := finSum_zero
  rw [hrhs0] at hgreen
  have hlhs_split : finSum (fun v => N.p tb v * N.G.laplacian φ v) =
      N.G.laplacian φ (N.T tb) +
      finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then N.p tb v * N.G.laplacian φ v else 0) := by
    rw [finSum_split (fun v => v = N.T tb)]
    congr 1
    · rw [finSum_single (N.T tb) (fun v hv => by simp [hv])]
      simp only [↓reduceIte]
      rw [N.p_term tb tb]; simp [Lean.Grind.Semiring.one_mul]
    · apply finSum_congr; intro v
      by_cases htb : v = N.T tb
      · subst htb
        have ht : N.IsTerm (N.T tb) := ⟨tb, rfl⟩
        simp [ht]
      · simp only [htb, ↓reduceIte]
        by_cases hcond : S2 v ∧ ¬ N.IsTerm v
        · simp [hcond]
        · simp only [hcond, ↓reduceIte]
          by_cases ht : N.IsTerm v
          · rcases ht with ⟨s, rfl⟩
            have hne : tb ≠ s := fun h => htb (congrArg N.T h.symm)
            rw [N.p_term tb s]; simp [hne, Lean.Grind.Semiring.zero_mul]
          · have hns2 : ¬ S2 v := fun hs2 => hcond ⟨hs2, ht⟩
            have hnb : ¬ Bφ v := fun hb => hb.elim ht hns2
            rw [hφ_harm v hnb, Lean.Grind.Semiring.mul_zero]
  rw [hlhs_split] at hgreen
  have hlap_eq : finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then
      N.p tb v * finSum (fun u => N.G.w v u * g u) else 0) =
      finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then N.p tb v * N.G.laplacian φ v else 0) := by
    apply finSum_congr; intro v
    by_cases hcond : S2 v ∧ ¬ N.IsTerm v
    · simp only [hcond]
      congr 1
      have hneq : ∀ s, v ≠ N.T s := fun s hs => hcond.2 ⟨s, hs⟩
      have hpa0 : N.G.laplacian (N.p ta) v = 0 := N.p_harm ta v hneq
      have hlg : N.G.laplacian g v = -N.G.laplacian φ v := by
        dsimp only [g]; rw [N.G.laplacian_sub, hpa0]; grind
      have hlg2 : N.G.laplacian g v = -finSum (fun u => N.G.w v u * g u) := by
        unfold WeightedGraph.laplacian
        rw [← finSum_neg]
        apply finSum_congr; intro u
        rw [hg_S2 v hcond.1]; grind
      grind
    · simp [hcond]
  rw [hlap_eq]
  have hneg_lap : -N.G.laplacian φ (N.T tb) = finSum (fun u => N.G.w (N.T tb) u * φ u) := by
    unfold WeightedGraph.laplacian
    rw [← finSum_neg]
    apply finSum_congr; intro u
    rw [hφ_term tb]; grind
  have hle1 : finSum (fun u => N.G.w (N.T tb) u * φ u) ≤
      finSum (fun u => N.G.w (N.T tb) u * (β * qB u)) :=
    finSum_le_finSum (fun u => mul_le_mul_of_nonneg_left (hφ_le_βqB u) (N.G.w_nonneg _ _))
  have hle2 : finSum (fun u => N.G.w (N.T tb) u * (β * qB u)) =
      β * finSum (fun u => N.G.w (N.T tb) u * qB u) := by
    rw [← finSum_mul_left]
    apply finSum_congr; intro u; exact mul_left_comm _ _ _
  have hle3 : β * finSum (fun u => N.G.w (N.T tb) u * qB u) ≤ β * N.S_B :=
    mul_le_mul_of_nonneg_left hfluxB hβ_nn
  grind

/-- **2-Step Discrete Maximum Principle Bound** for a separated pair `(a, b) ∈ Fin 3 × Fin 3`:
If no positive-weight path in `W_{a, b}` connects `T (inA a)` to `T (inB b)`, then for any
`c ∈ (0, 1/4)`,
`C(inA a, inB b) ≤ (3 / (4 * c)) * S_A + (3 / (4 * (1/4 - c))) * S_B`. -/
theorem conductance_bound_of_separated {n : Nat} (N : SixTerminalNetwork K n)
    (a b : Fin 3)
    (hnr : ¬ N.G.ReachableIn (N.Wset (inA a) (inB b)) (N.T (inA a)) (N.T (inB b)))
    {c : K} (hc0 : 0 < c) (hc1 : c < (1 : K) / 4) :
    N.conductance (inA a) (inB b) ≤
      ((3 : K) / (4 * c)) * N.S_A + ((3 : K) / (4 * ((1 : K) / 4 - c))) * N.S_B := by
  let ta : Fin 6 := inA a
  let tb : Fin 6 := inB b
  let α : K := (3 : K) / (4 * c)
  let β : K := (3 : K) / (4 * ((1 : K) / 4 - c))
  have h4 : (0 : K) < 4 := zero_lt_four
  have h4c_pos : 0 < 4 * c := mul_pos h4 hc0
  have h14mc_pos : 0 < (1 : K) / 4 - c := by grind
  have h4mc_pos : 0 < 4 * ((1 : K) / 4 - c) := mul_pos h4 h14mc_pos
  have h3_pos : (0 : K) < 3 := by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
  have hα_pos : 0 < α := div_pos h3_pos h4c_pos
  have hβ_pos : 0 < β := div_pos h3_pos h4mc_pos
  have hα_nn : 0 ≤ α := by grind
  have hβ_nn : 0 ≤ β := by grind
  -- `qA` = sum of `p_{a'}` for `a' ∈ A \ {a}`; `qB` = sum of `p_{b'}` for `b' ∈ B \ {b}`
  let qA : Fin n → K := fun v => finSum (fun i : Fin 3 => if i = a then 0 else N.p (inA i) v)
  let qB : Fin n → K := fun v => finSum (fun j : Fin 3 => if j = b then 0 else N.p (inB j) v)
  have hqA_nn : ∀ v, 0 ≤ qA v := fun v =>
    finSum_nonneg (fun i => by by_cases hi : i = a <;> simp [hi, Lean.Grind.Preorder.le_refl, N.p_nonneg])
  have hqB_nn : ∀ v, 0 ≤ qB v := fun v =>
    finSum_nonneg (fun j => by by_cases hj : j = b <;> simp [hj, Lean.Grind.Preorder.le_refl, N.p_nonneg])
  have hqA_term_ta : qA (N.T ta) = 0 := by
    dsimp only [qA]
    calc finSum (fun i : Fin 3 => if i = a then 0 else N.p (inA i) (N.T ta))
        = finSum (fun _ : Fin 3 => (0 : K)) := by
          apply finSum_congr; intro i
          by_cases hi : i = a
          · simp [hi]
          · simp only [hi, ↓reduceIte]; rw [N.p_term]
            have hne : inA i ≠ ta := fun h => hi (inA_inj h)
            simp [hne]
      _ = 0 := finSum_zero
  have hqB_term_tb : qB (N.T tb) = 0 := by
    dsimp only [qB]
    calc finSum (fun j : Fin 3 => if j = b then 0 else N.p (inB j) (N.T tb))
        = finSum (fun _ : Fin 3 => (0 : K)) := by
          apply finSum_congr; intro j
          by_cases hj : j = b
          · simp [hj]
          · simp only [hj, ↓reduceIte]; rw [N.p_term]
            have hne : inB j ≠ tb := fun h => hj (inB_inj h)
            simp [hne]
      _ = 0 := finSum_zero
  have hqA_harm : ∀ v, ¬ N.IsTerm v → N.G.laplacian qA v = 0 := by
    intro v hv
    have hneq : ∀ s, v ≠ N.T s := fun s hs => hv ⟨s, hs⟩
    unfold WeightedGraph.laplacian
    dsimp only [qA]
    calc finSum (fun u => N.G.w v u *
            (finSum (fun i : Fin 3 => if i = a then 0 else N.p (inA i) v) -
             finSum (fun i : Fin 3 => if i = a then 0 else N.p (inA i) u)))
        = finSum (fun u => finSum (fun i : Fin 3 =>
            N.G.w v u * ((if i = a then 0 else N.p (inA i) v) -
                         (if i = a then 0 else N.p (inA i) u)))) := by
          apply finSum_congr; intro u; rw [← finSum_sub, ← finSum_mul_left]
      _ = finSum (fun i : Fin 3 => finSum (fun u =>
            N.G.w v u * ((if i = a then 0 else N.p (inA i) v) -
                         (if i = a then 0 else N.p (inA i) u)))) := finSum_comm _
      _ = finSum (fun _ : Fin 3 => (0 : K)) := by
          apply finSum_congr; intro i
          by_cases hi : i = a
          · simp only [hi, ↓reduceIte]
            calc finSum (fun u => N.G.w v u * (0 - 0))
                = finSum (fun _ : Fin n => (0 : K)) := by apply finSum_congr; intro u; grind
              _ = 0 := finSum_zero
          · simp only [hi, ↓reduceIte]
            exact N.p_harm (inA i) v hneq
      _ = 0 := finSum_zero
  have hqB_harm : ∀ v, ¬ N.IsTerm v → N.G.laplacian qB v = 0 := by
    intro v hv
    have hneq : ∀ s, v ≠ N.T s := fun s hs => hv ⟨s, hs⟩
    unfold WeightedGraph.laplacian
    dsimp only [qB]
    calc finSum (fun u => N.G.w v u *
            (finSum (fun j : Fin 3 => if j = b then 0 else N.p (inB j) v) -
             finSum (fun j : Fin 3 => if j = b then 0 else N.p (inB j) u)))
        = finSum (fun u => finSum (fun j : Fin 3 =>
            N.G.w v u * ((if j = b then 0 else N.p (inB j) v) -
                         (if j = b then 0 else N.p (inB j) u)))) := by
          apply finSum_congr; intro u; rw [← finSum_sub, ← finSum_mul_left]
      _ = finSum (fun j : Fin 3 => finSum (fun u =>
            N.G.w v u * ((if j = b then 0 else N.p (inB j) v) -
                         (if j = b then 0 else N.p (inB j) u)))) := finSum_comm _
      _ = finSum (fun _ : Fin 3 => (0 : K)) := by
          apply finSum_congr; intro j
          by_cases hj : j = b
          · simp only [hj, ↓reduceIte]
            calc finSum (fun u => N.G.w v u * (0 - 0))
                = finSum (fun _ : Fin n => (0 : K)) := by apply finSum_congr; intro u; grind
              _ = 0 := finSum_zero
          · simp only [hj, ↓reduceIte]
            exact N.p_harm (inB j) v hneq
      _ = 0 := finSum_zero
  -- Partition of unity: `p_{ta}(v) + p_{tb}(v) + qA(v) + qB(v) = 1`
  have hpart : ∀ v, N.p ta v + N.p tb v + qA v + qB v = 1 := by
    intro v
    have hsum := N.p_sum_one v
    rw [finSum6_eq] at hsum
    have hA : N.p ta v + qA v = N.p (inA 0) v + N.p (inA 1) v + N.p (inA 2) v := by
      dsimp only [qA, ta]
      rw [finSum3_eq]
      rcases fin3_cases a with rfl | rfl | rfl <;> simp <;> grind
    have hB : N.p tb v + qB v = N.p (inB 0) v + N.p (inB 1) v + N.p (inB 2) v := by
      dsimp only [qB, tb]
      rw [finSum3_eq]
      rcases fin3_cases b with rfl | rfl | rfl <;> simp <;> grind
    grind
  -- Flux of `qA` at `T ta` is `≤ S_A`; flux of `qB` at `T tb` is `≤ S_B`
  have hfluxA : finSum (fun u => N.G.w (N.T ta) u * qA u) ≤ N.S_A := by
    have hrewrite : finSum (fun u => N.G.w (N.T ta) u * qA u) =
        finSum (fun i : Fin 3 => if i = a then 0 else N.conductance (inA i) ta) := by
      dsimp only [qA]
      calc finSum (fun u => N.G.w (N.T ta) u * finSum (fun i : Fin 3 => if i = a then 0 else N.p (inA i) u))
          = finSum (fun u => finSum (fun i : Fin 3 => N.G.w (N.T ta) u * (if i = a then 0 else N.p (inA i) u))) := by
            apply finSum_congr; intro u; rw [← finSum_mul_left]
        _ = finSum (fun i : Fin 3 => finSum (fun u => N.G.w (N.T ta) u * (if i = a then 0 else N.p (inA i) u))) :=
            finSum_comm _
        _ = finSum (fun i : Fin 3 => if i = a then 0 else N.conductance (inA i) ta) := by
            apply finSum_congr; intro i
            by_cases hi : i = a
            · simp only [hi, ↓reduceIte]
              calc finSum (fun u => N.G.w (N.T ta) u * 0)
                  = finSum (fun _ : Fin n => (0 : K)) := by apply finSum_congr; intro u; grind
                _ = 0 := finSum_zero
            · simp only [hi, ↓reduceIte]; rfl
    rw [hrewrite, finSum3_eq]
    unfold SixTerminalNetwork.S_A
    have h01 := N.conductance_nonneg (inA 0) (inA 1)
    have h02 := N.conductance_nonneg (inA 0) (inA 2)
    have h12 := N.conductance_nonneg (inA 1) (inA 2)
    have hs10 : N.conductance (inA 1) (inA 0) = N.conductance (inA 0) (inA 1) :=
      N.conductance_symm (by decide)
    have hs20 : N.conductance (inA 2) (inA 0) = N.conductance (inA 0) (inA 2) :=
      N.conductance_symm (by decide)
    have hs21 : N.conductance (inA 2) (inA 1) = N.conductance (inA 1) (inA 2) :=
      N.conductance_symm (by decide)
    dsimp only [ta]
    rcases fin3_cases a with rfl | rfl | rfl <;> simp <;> grind
  have hfluxB : finSum (fun u => N.G.w (N.T tb) u * qB u) ≤ N.S_B := by
    have hrewrite : finSum (fun u => N.G.w (N.T tb) u * qB u) =
        finSum (fun j : Fin 3 => if j = b then 0 else N.conductance (inB j) tb) := by
      dsimp only [qB]
      calc finSum (fun u => N.G.w (N.T tb) u * finSum (fun j : Fin 3 => if j = b then 0 else N.p (inB j) u))
          = finSum (fun u => finSum (fun j : Fin 3 => N.G.w (N.T tb) u * (if j = b then 0 else N.p (inB j) u))) := by
            apply finSum_congr; intro u; rw [← finSum_mul_left]
        _ = finSum (fun j : Fin 3 => finSum (fun u => N.G.w (N.T tb) u * (if j = b then 0 else N.p (inB j) u))) :=
            finSum_comm _
        _ = finSum (fun j : Fin 3 => if j = b then 0 else N.conductance (inB j) tb) := by
            apply finSum_congr; intro j
            by_cases hj : j = b
            · simp only [hj, ↓reduceIte]
              calc finSum (fun u => N.G.w (N.T tb) u * 0)
                  = finSum (fun _ : Fin n => (0 : K)) := by apply finSum_congr; intro u; grind
                _ = 0 := finSum_zero
            · simp only [hj, ↓reduceIte]; rfl
    rw [hrewrite, finSum3_eq]
    unfold SixTerminalNetwork.S_B
    have h01 := N.conductance_nonneg (inB 0) (inB 1)
    have h02 := N.conductance_nonneg (inB 0) (inB 2)
    have h12 := N.conductance_nonneg (inB 1) (inB 2)
    have hs10 : N.conductance (inB 1) (inB 0) = N.conductance (inB 0) (inB 1) :=
      N.conductance_symm (by decide)
    have hs20 : N.conductance (inB 2) (inB 0) = N.conductance (inB 0) (inB 2) :=
      N.conductance_symm (by decide)
    have hs21 : N.conductance (inB 2) (inB 1) = N.conductance (inB 1) (inB 2) :=
      N.conductance_symm (by decide)
    dsimp only [tb]
    rcases fin3_cases b with rfl | rfl | rfl <;> simp <;> grind
  -- Connected component `Ua` of `T ta` in `W_{ta, tb}` and separating sets `Sfull = S1 ⊔ S2`
  let Ua : Fin n → Prop := fun v => N.G.ReachableIn (N.Wset ta tb) (N.T ta) v
  let Sfull : Fin n → Prop := fun v => N.p ta v + N.p tb v ≤ (3 : K) / 4
  let S1 : Fin n → Prop := fun v => Sfull v ∧ c ≤ qA v
  let S2 : Fin n → Prop := fun v => Sfull v ∧ qA v < c
  have hUa_ta : Ua (N.T ta) := WeightedGraph.ReachableIn.refl (N.Wset_mem_left (inA_ne_inB a b))
  have hUa_not_tb : ¬ Ua (N.T tb) := hnr
  have hUa_W : ∀ v, Ua v → N.Wset ta tb v := by
    intro v ⟨γ, _, _, hlast, hW⟩
    exact hW v (List.mem_of_getLast? hlast)
  have hUa_not_Sfull : ∀ v, Ua v → ¬ Sfull v := by
    intro v hv hS
    have hW := hUa_W v hv
    unfold SixTerminalNetwork.Wset at hW
    dsimp only [Sfull] at hS
    grind
  have hUa_only_ta : ∀ v, Ua v → v ≠ N.T ta → ¬ N.IsTerm v := by
    rintro v hv hne ⟨s, rfl⟩
    by_cases hsta : s = ta
    · subst hsta; exact hne rfl
    · by_cases hstb : s = tb
      · subst hstb; exact hUa_not_tb hv
      · have hW := hUa_W (N.T s) hv
        unfold SixTerminalNetwork.Wset at hW
        rw [N.p_term ta s, N.p_term tb s] at hW
        have h1 : ta ≠ s := fun h => hsta h.symm
        have h2 : tb ≠ s := fun h => hstb h.symm
        simp only [h1, h2, ↓reduceIte] at hW
        have h34_pos : (0 : K) < (3 : K) / 4 := div_pos h3_pos h4
        grind
  have hbdy_Sfull : ∀ u v, Ua u → ¬ Ua v → 0 < N.G.w u v → Sfull v := by
    intro u v hu hnv hw
    refine Classical.byContradiction fun hns => ?_
    have hWv : N.Wset ta tb v := by
      unfold SixTerminalNetwork.Wset; dsimp only [Sfull] at hns; grind
    exact hnv (hu.step hw hWv)
  have hS1_bound : ∀ v, S1 v → N.p tb v ≤ α * qA v := by
    rintro v ⟨hS, hq⟩
    have hpb : N.p tb v ≤ (3 : K) / 4 := by
      have hpa := N.p_nonneg ta v; dsimp only [Sfull] at hS; grind
    have hstep : (3 : K) / 4 ≤ α * qA v := by
      have hmul : α * c ≤ α * qA v := mul_le_mul_of_nonneg_left hq hα_nn
      have hαc : α * c = (3 : K) / 4 := by
        dsimp only [α]
        have hc_ne : c ≠ 0 := by grind
        have h4_ne : (4 : K) ≠ 0 := by grind
        grind
      rw [hαc] at hmul
      exact hmul
    grind
  have hS2_bound : ∀ v, S2 v → N.p ta v ≤ β * qB v := by
    rintro v ⟨hS, hq⟩
    have hpa : N.p ta v ≤ (3 : K) / 4 := by
      have hpb := N.p_nonneg tb v; dsimp only [Sfull] at hS; grind
    have hqB_ge : (1 : K) / 4 - c ≤ qB v := by
      have hp := hpart v
      dsimp only [Sfull] at hS
      have h4ne : (4 : K) ≠ 0 := by grind
      have h1 : (1 : K) - (3 : K) / 4 = (1 : K) / 4 := by grind
      grind
    have hstep : (3 : K) / 4 ≤ β * qB v := by
      have hmul : β * ((1 : K) / 4 - c) ≤ β * qB v := mul_le_mul_of_nonneg_left hqB_ge hβ_nn
      have hβc : β * ((1 : K) / 4 - c) = (3 : K) / 4 := by
        dsimp only [β]
        have hm_ne : (1 : K) / 4 - c ≠ 0 := by grind
        have h4_ne : (4 : K) ≠ 0 := by grind
        grind
      rw [hβc] at hmul
      exact hmul
    grind
  -- Step 1: Build `g = p_{ta} - φ` via `step1_build_g`
  let Bφ : Fin n → Prop := fun v => N.IsTerm v ∨ S2 v
  rcases step1_build_g N ta tb β hβ_nn qB hqB_nn hqB_harm hfluxB S2
      (fun h => hUa_not_Sfull (N.T ta) hUa_ta h.1) hS2_bound with
    ⟨g, hg_nn, hg_ta, hg_S2, hg_harm, hS2_flux_le⟩
  -- Step 2: Construct `f2` harmonic on `Ua \ {T ta}` with `f2 = p_{tb}` on `S2` and `0` elsewhere on boundary
  let Bf : Fin n → Prop := fun v => ¬ (Ua v ∧ v ≠ N.T ta)
  let bf : Fin n → K := fun v => if S2 v then N.p tb v else 0
  rcases exists_harmonic_extension N.G Bf bf
      (fun v _ => N.hconn.hasPathTo (s := N.T ta) (fun h => h.2 rfl) v) with
    ⟨f2, hf2_bdy, hf2_harm⟩
  have hf2_ta : f2 (N.T ta) = 0 := by
    rw [hf2_bdy (N.T ta) (fun h => h.2 rfl)]
    have hns2 : ¬ S2 (N.T ta) := fun h => hUa_not_Sfull (N.T ta) hUa_ta h.1
    simp [bf, hns2]
  have hf2_out : ∀ v, ¬ Ua v → f2 v = if S2 v then N.p tb v else 0 := by
    intro v hv
    exact hf2_bdy v (fun h => hv h.1)
  have hf2_nn : ∀ v, 0 ≤ f2 v := by
    refine discrete_max_principle N.G Bf f2
      (fun v _ => N.hconn.hasPathTo (s := N.T ta) (fun h => h.2 rfl) v)
      (fun v hv => by rw [hf2_harm v hv]; exact Lean.Grind.Preorder.le_refl _)
      (fun v hv => ?_)
    rw [hf2_bdy v hv]; dsimp only [bf]
    by_cases hs : S2 v
    · simp only [hs, ↓reduceIte]; exact N.p_nonneg tb v
    · simp only [hs, ↓reduceIte]; exact Lean.Grind.Preorder.le_refl _
  -- Let `f1 := p_{tb} - f2` and bound `f1 ≤ α * qA` on `Ua` and on `∂Ua`
  let f1 : Fin n → K := fun v => N.p tb v - f2 v
  have hf1_le_out : ∀ v, ¬ Ua v → (∃ u, Ua u ∧ 0 < N.G.w u v) → f1 v ≤ α * qA v := by
    intro v hnv ⟨u, hu, hw⟩
    have hSf : Sfull v := hbdy_Sfull u v hu hnv hw
    dsimp only [f1]
    rw [hf2_out v hnv]
    by_cases hs2 : S2 v
    · simp only [hs2, ↓reduceIte]
      have := mul_nonneg hα_nn (hqA_nn v); grind
    · simp only [hs2, ↓reduceIte]
      have hS1v : S1 v := ⟨hSf, by dsimp only [S2] at hs2; grind⟩
      have := hS1_bound v hS1v; grind
  have hf1_le_Ua : ∀ u, Ua u → f1 u ≤ α * qA u := by
    intro u hu
    by_cases huta : u = N.T ta
    · subst huta
      dsimp only [f1]
      rw [N.p_term tb ta, hf2_ta, hqA_term_ta]
      have hne : tb ≠ ta := (inA_ne_inB a b).symm
      simp only [hne, ↓reduceIte]
      grind
    · refine domain_comparison N.G (fun x => Ua x ∧ x ≠ N.T ta)
        (fun x => α * qA x) f1 ?_ ?_ ?_ u ⟨hu, huta⟩
      · intro x _
        exact N.hconn.hasPathTo (s := N.T ta) (fun h => h.2 rfl) x
      · intro x ⟨hxU, hxne⟩
        have hnt : ¬ N.IsTerm x := hUa_only_ta x hxU hxne
        have hneq : ∀ s, x ≠ N.T s := fun s hs => hnt ⟨s, hs⟩
        have hnb : ¬ Bf x := fun h => h ⟨hxU, hxne⟩
        dsimp only [f1]
        rw [N.G.laplacian_sub, N.p_harm tb x hneq, hf2_harm x hnb,
            N.G.laplacian_smul, hqA_harm x hnt]
        grind
      · intro x hxD ⟨w, ⟨hwU, _⟩, hwx⟩
        by_cases hxta : x = N.T ta
        · subst hxta
          dsimp only [f1]
          rw [N.p_term tb ta, hf2_ta, hqA_term_ta]
          have hne : tb ≠ ta := (inA_ne_inB a b).symm
          simp only [hne, ↓reduceIte]
          grind
        · have hnxU : ¬ Ua x := fun hxU => hxD ⟨hxU, hxta⟩
          exact hf1_le_out x hnxU ⟨w, hwU, hwx⟩
  -- Flux bound for `f1` at `T ta`: `∑ u, w(T ta, u) * f1 u ≤ α * S_A`
  have hf1_flux_le : finSum (fun u => N.G.w (N.T ta) u * f1 u) ≤ α * N.S_A := by
    have h1 : finSum (fun u => N.G.w (N.T ta) u * f1 u) ≤
        finSum (fun u => N.G.w (N.T ta) u * (α * qA u)) := by
      apply finSum_le_finSum; intro u
      by_cases hw0 : N.G.w (N.T ta) u = 0
      · rw [hw0, Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.zero_mul]
        exact Lean.Grind.Preorder.le_refl _
      · have hwpos : 0 < N.G.w (N.T ta) u := by have := N.G.w_nonneg (N.T ta) u; grind
        have hle : f1 u ≤ α * qA u := by
          by_cases hu : Ua u
          · exact hf1_le_Ua u hu
          · exact hf1_le_out u hu ⟨N.T ta, hUa_ta, hwpos⟩
        exact mul_le_mul_of_nonneg_left hle (N.G.w_nonneg _ _)
    have h2 : finSum (fun u => N.G.w (N.T ta) u * (α * qA u)) =
        α * finSum (fun u => N.G.w (N.T ta) u * qA u) := by
      rw [← finSum_mul_left]; apply finSum_congr; intro u; exact mul_left_comm _ _ _
    have h3 : α * finSum (fun u => N.G.w (N.T ta) u * qA u) ≤ α * N.S_A :=
      mul_le_mul_of_nonneg_left hfluxA hα_nn
    rw [h2] at h1
    exact Lean.Grind.Preorder.le_trans h1 h3
  -- Flux bound for `f2` at `T ta`: `∑ u, w(T ta, u) * f2 u ≤ β * S_B` via Subset Green's Identity on `Ua`
  have hf2_flux_le : finSum (fun u => N.G.w (N.T ta) u * f2 u) ≤ β * N.S_B := by
    have hgreen := N.G.green_identity_subset Ua g f2
    have hlhs : finSum (fun u => if Ua u then g u * N.G.laplacian f2 u - f2 u * N.G.laplacian g u else 0) =
        -finSum (fun u => N.G.w (N.T ta) u * f2 u) := by
      rw [finSum_single (N.T ta)]
      · simp only [hUa_ta, ↓reduceIte, hg_ta, hf2_ta]
        have hlap : N.G.laplacian f2 (N.T ta) = -finSum (fun u => N.G.w (N.T ta) u * f2 u) := by
          unfold WeightedGraph.laplacian
          rw [← finSum_neg]
          apply finSum_congr; intro u; rw [hf2_ta, zero_sub, mul_neg_eq]
        rw [hlap, one_mul_sub_zero]
      · intro u hne
        by_cases hu : Ua u
        · simp only [hu, ↓reduceIte]
          have hnb_f : ¬ Bf u := fun h => h ⟨hu, hne⟩
          have hnt : ¬ N.IsTerm u := hUa_only_ta u hu hne
          have hns2 : ¬ S2 u := fun hs => hUa_not_Sfull u hu hs.1
          have hnb_φ : ¬ Bφ u := fun hb => hb.elim hnt hns2
          have h1 : N.G.laplacian f2 u = 0 := hf2_harm u hnb_f
          have h2 : N.G.laplacian g u = 0 := hg_harm u hnb_φ
          rw [h1, h2, Lean.Grind.Semiring.mul_zero, Lean.Grind.Semiring.mul_zero, sub_self]
        · simp [hu]
    rw [hlhs] at hgreen
    -- Negate both sides: `∑ u, w(T ta, u) f2 u = ∑_{u ∈ Ua, v ∉ Ua} w(u, v) (g u f2 v - f2 u g v)`
    have hflux_eq : finSum (fun u => N.G.w (N.T ta) u * f2 u) =
        finSum (fun u => finSum (fun v =>
          if Ua u ∧ ¬ Ua v then N.G.w u v * (g u * f2 v - f2 u * g v) else 0)) := by
      have hneg : -finSum (fun u => if Ua u then
          finSum (fun v => if Ua v then 0 else N.G.w u v * (f2 u * g v - g u * f2 v)) else 0) =
          finSum (fun u => finSum (fun v =>
            if Ua u ∧ ¬ Ua v then N.G.w u v * (g u * f2 v - f2 u * g v) else 0)) := by
        rw [← finSum_neg]
        apply finSum_congr; intro u
        by_cases hu : Ua u
        · simp only [hu, ↓reduceIte, true_and]
          rw [← finSum_neg]
          apply finSum_congr; intro v
          by_cases hv : Ua v
          · simp only [hv, not_true_eq_false, ↓reduceIte, neg_zero]
          · simp only [hv, not_false_eq_true, ↓reduceIte]
            rw [← mul_neg_eq, neg_sub]
        · simp only [hu, false_and, ↓reduceIte, finSum_zero, neg_zero]
      rw [← hneg, ← hgreen, neg_neg]
    rw [hflux_eq, finSum_comm]
    -- Bound term-by-term by the `S2 \ T` sum!
    have hbound : finSum (fun v => finSum (fun u =>
        if Ua u ∧ ¬ Ua v then N.G.w u v * (g u * f2 v - f2 u * g v) else 0)) ≤
        finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then
          N.p tb v * finSum (fun u => N.G.w v u * g u) else 0) := by
      apply finSum_le_finSum; intro v
      by_cases hcond : S2 v ∧ ¬ N.IsTerm v
      · simp only [hcond]
        rw [← finSum_mul_left]
        apply finSum_le_finSum; intro u
        by_cases huv : Ua u ∧ ¬ Ua v
        · simp only [huv]
          rw [hf2_out v huv.2, hg_S2 v hcond.1]
          simp only [hcond.1, ↓reduceIte]
          rw [N.G.w_symm u v, mul_sub_zero_eq]
          exact Lean.Grind.Preorder.le_refl _
        · simp only [huv, ↓reduceIte]
          exact mul_nonneg (N.p_nonneg tb v) (mul_nonneg (N.G.w_nonneg v u) (hg_nn u))
      · simp only [hcond, ↓reduceIte]
        have hle0 : finSum (fun u => if Ua u ∧ ¬ Ua v then N.G.w u v * (g u * f2 v - f2 u * g v) else 0) ≤
            finSum (fun _ : Fin n => (0 : K)) := by
          apply finSum_le_finSum; intro u
          by_cases huv : Ua u ∧ ¬ Ua v
          · simp only [huv]
            -- Either `¬ S2 v` (so `f2 v = 0`) or `IsTerm v` (so `v ≠ T tb`, hence `p_{tb}(v) = 0`, so `f2 v = 0`)
            have hf2v0 : f2 v = 0 := by
              rw [hf2_out v huv.2]
              by_cases hs2 : S2 v
              · simp only [hs2, ↓reduceIte]
                have ht : N.IsTerm v := Classical.byContradiction fun hnt => hcond ⟨hs2, hnt⟩
                rcases ht with ⟨s, rfl⟩
                have hne : tb ≠ s := by
                  intro heq; subst heq
                  have hW := N.Wset_mem_right (inA_ne_inB a b)
                  unfold SixTerminalNetwork.Wset at hW
                  have hS := hs2.1; dsimp only [Sfull] at hS
                  exact Lean.Grind.Preorder.lt_irrefl _ (Lean.Grind.Preorder.lt_of_lt_of_le hW hS)
                rw [N.p_term tb s]; simp [hne]
              · simp [hs2]
            rw [hf2v0]
            have hprod : 0 ≤ f2 u * g v := mul_nonneg (hf2_nn u) (hg_nn v)
            exact mul_nonpos_of_nonneg_of_nonpos (N.G.w_nonneg u v) (nonpos_of_zero_sub_nonneg hprod)
          · simp only [huv, ↓reduceIte]; exact Lean.Grind.Preorder.le_refl (0 : K)
        rwa [finSum_zero] at hle0
    have hcongr_S2 : finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then
        N.p tb v * finSum (fun u => N.G.w v u * g u) else 0) =
        finSum (fun v => @ite K (S2 v ∧ ¬ N.IsTerm v)
          (@instDecidableAnd (S2 v) (¬ N.IsTerm v) (Classical.propDecidable (S2 v)) instDecidableNot)
          (N.p tb v * finSum (fun u => N.G.w v u * g u)) 0) := by
      apply finSum_congr; intro v
      by_cases hc : S2 v ∧ ¬ N.IsTerm v <;> simp [hc]
    rw [hcongr_S2] at hbound
    exact Lean.Grind.Preorder.le_trans hbound hS2_flux_le
  -- Combine `f1` and `f2` bounds: `C(ta, tb) = C(tb, ta) = flux(f1) + flux(f2) ≤ α * S_A + β * S_B`
  rw [N.conductance_symm (inA_ne_inB a b)]
  unfold SixTerminalNetwork.conductance
  have hdecomp : finSum (fun u => N.G.w (N.T ta) u * N.p tb u) =
      finSum (fun u => N.G.w (N.T ta) u * f1 u) +
      finSum (fun u => N.G.w (N.T ta) u * f2 u) := by
    rw [← finSum_add]
    apply finSum_congr; intro u
    dsimp only [f1]
    exact (mul_sub_add _ _ _).symm
  rw [hdecomp]
  exact add_le_add hf1_flux_le hf2_flux_le

/-- **Main Theorem (`k33_free_conductance_bound`)**:
For any finite connected 6-terminal weighted graph `N` that is `K_{3,3}`-minor-free, and any
parameter `c ∈ (0, 1/4)`, there exists a cross pair `(a, b) ∈ Fin 3 × Fin 3` such that
`C(inA a, inB b) ≤ (3 / (4 * c)) * S_A + (3 / (4 * (1/4 - c))) * S_B`. -/
theorem k33_free_conductance_bound {n : Nat} (N : SixTerminalNetwork K n)
    (hk33 : ¬ Nonempty (K33Minor N.G))
    {c : K} (hc0 : 0 < c) (hc1 : c < (1 : K) / 4) :
    ∃ a b : Fin 3,
      N.conductance (inA a) (inB b) ≤
        ((3 : K) / (4 * c)) * N.S_A + ((3 : K) / (4 * ((1 : K) / 4 - c))) * N.S_B := by
  rcases harmonic_separation_or_k33_minor N with hminor | ⟨a, b, hnr, _⟩
  · exact absurd hminor hk33
  · exact ⟨a, b, conductance_bound_of_separated N a b hnr hc0 hc1⟩

/-- **Symmetric Corollary (`k33_free_conductance_bound_six`)**:
Instantiating `k33_free_conductance_bound` at `c = 1/8` gives:
if `N.G` is `K_{3,3}`-minor-free, then there exists `(a, b) ∈ Fin 3 × Fin 3` with
**`C(inA a, inB b) ≤ 6 * (S_A + S_B)`**. -/
theorem k33_free_conductance_bound_six {n : Nat} (N : SixTerminalNetwork K n)
    (hk33 : ¬ Nonempty (K33Minor N.G)) :
    ∃ a b : Fin 3, N.conductance (inA a) (inB b) ≤ 6 * (N.S_A + N.S_B) := by
  have h8 : (0 : K) < 8 := zero_lt_eight
  have h4 : (0 : K) < 4 := zero_lt_four
  have hc0 : (0 : K) < (1 : K) / 8 := div_pos Lean.Grind.OrderedRing.zero_lt_one h8
  have hc1 : (1 : K) / 8 < (1 : K) / 4 := by
    have hdiff : (1 : K) / 4 - (1 : K) / 8 = (1 : K) / 8 := by grind
    grind
  rcases k33_free_conductance_bound N hk33 hc0 hc1 with ⟨a, b, hle⟩
  refine ⟨a, b, ?_⟩
  have hcoeff1 : (3 : K) / (4 * ((1 : K) / 8)) = 6 := by grind
  have hcoeff2 : (3 : K) / (4 * ((1 : K) / 4 - (1 : K) / 8)) = 6 := by grind
  rw [hcoeff1, hcoeff2] at hle
  grind

end ConductanceBound

end ElectroidK6
end ReduceIt
