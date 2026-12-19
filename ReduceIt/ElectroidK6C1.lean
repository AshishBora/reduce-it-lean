/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.ElectroidK6Sharp
import ReduceIt.ElectroidKrs

/-!
# Sharpened Ratio-Corridor Bound (`c = 1`, `c_geo = 2`) & Exact Extremal Planar $K_{3,3}$ Lower Bound

This standalone module formalizes and machine-checks (with zero external dependencies, zero
`sorry`s, and standard Lean axioms only):

1. **Method A — Ratio-Corridor Harmonic Separation at `α * β = 1` (`c ≤ 1`, `c_geo ≤ 2`)**:
   For any `α, β > 0` with `1 ≤ α * β`, define the ratio corridor
   $$U_{a,b}^{\alpha,\beta} := \{v \in V : \alpha \cdot q_A(a, v) < p_b(v) \;\wedge\; \beta \cdot q_B(b, v) < p_a(v)\},$$
   $$W_{a,b}^{\alpha,\beta} := \{T(\mathrm{inA}\,a),\, T(\mathrm{inB}\,b)\} \cup U_{a,b}^{\alpha,\beta}.$$
   - **Independent-Pair Disjointness (`Wratio_indep_disjoint`)**: For every independent pair
     (`a1 ≠ a2 ∧ b1 ≠ b2`), `W_{a1,b1}^{α,β} ∩ W_{a2,b2}^{α,β} = ∅`.
   - **Dichotomy (`ratio_corridor_separation_or_nine_indep_paths`)**: Either there exist 9
     positive-weight paths `P_{a,b}` (`a, b : Fin 3`) connecting `T (inA a)` to `T (inB b)`
     whose independent pairs are vertex-disjoint (`NineIndepDisjointPaths N.G N.T`), OR there
     exists `(a, b)` separated by `V \ W_{a,b}^{α,β}`.
   - **2-Step DMP Conductance Bound (`conductance_bound_of_ratio_separated`)**: Separation by
     `V \ W_{a,b}^{α,β}` implies `C(inA a, inB b) ≤ α * S_A + β * S_B` for ALL `0 ≤ α, β`.
   - **Square-Root-Free Geometric Bound (`electroid_k6_c1_geom`, `electroid_k6_c1_geom_min`)**:
     Over ANY ordered field `K` (no square roots required!), whenever
     `¬ Nonempty (NineIndepDisjointPaths N.G N.T)`:
     `∀ m, (∀ a b, m ≤ C(inA a, inB b)) → m * m ≤ 4 * S_A * S_B`,
     and `∃ a b, C(inA a, inB b) * C(inA a, inB b) ≤ 4 * S_A * S_B`.
   - **Linear `c = 1` Bound (`electroid_k6_c1`)**: Instantiating at `α = β = 1` gives
     `∃ a b : Fin 3, C(inA a, inB b) ≤ S_A + S_B` (slashing `5/2` and `1 + √2` down to `1`).
   - **Bridge to `K33Minor`-Free (`electroid_k6_c1_of_k33_free_of_obstruction`)**: Explicitly
     factors the 9-Path Obstruction Lemma (`Nonempty (NineIndepDisjointPaths G T) → Nonempty (K33Minor G)`,
     which on paper follows from Hanani–Tutte + Wagner's Theorem).

2. **Universal $(r, s)$ Generalization (`krs_conductance_bound_c1_geom`, `krs_conductance_bound_c1`)**:
   The exact same ratio-corridor proof generalizes verbatim to `BipartiteTerminalNetwork K r s n`
   for ALL `r, s ≥ 1` under `¬ Nonempty (IndepDisjointPaths r s N.G N.T)`, yielding both the
   local-degree bound `C(inA a, inB b) ≤ α * degA a + β * degB b` and the global bounds
   `m * m ≤ 4 * S_A * S_B` and `C(inA a, inB b) ≤ S_A + S_B`.

3. **Exact Extremal 1-Crossing Planarized $K_{3,3}$ Lower Bound (`planar_k33_crossing_achieves_half`)**:
   Explicitly constructs the 7-vertex, 11-edge planarized 1-crossing $K_{3,3}$ network
   `planarK33CrossingNet M` (6 terminals + 1 degree-4 crossing vertex `w = 6` with conductances
   `1, 1, 1, 1` to `{a0, a1, b0, b1}`, and the 7 non-crossing bipartite edges of conductance `M ≥ 1/4`)
   over ANY ordered field `K`, and proves unconditionally:
   - `¬ Nonempty (K33Minor N.G)` and `¬ Nonempty (NineIndepDisjointPaths N.G N.T)`,
   - `∀ a b : Fin 3, (1 : K) / 4 ≤ C(inA a, inB b)` with `C(inA 0, inB 0) = 1 / 4`,
   - `S_A = 1 / 4` and `S_B = 1 / 4`,
   - Exact attainment of `R = 1/2` (`min C_{ab} = (1 / 2) * (S_A + S_B)`) and
     `R_geo = 1` (`(min C_{ab}) ^ 2 = S_A * S_B`).
-/

set_option autoImplicit false

universe u

namespace ReduceIt
namespace ElectroidK6C1

open Classical
open ReduceIt.ElectroidK6
open ReduceIt.ElectroidK6Sharp

/-! ### 1. Ordered Field & Finite-Sum Helpers -/

section Helpers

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
      have hlt := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left ha hc'
      grind

private theorem mul_le_mul_of_nonneg_right {a b c : K} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h := mul_le_mul_of_nonneg_left hab hc
  grind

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

private theorem mul_nonpos_of_nonneg_of_nonpos {a b : K} (ha : 0 ≤ a) (hb : b ≤ 0) :
    a * b ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left hb ha
  have h0 : a * 0 = 0 := Lean.Grind.Semiring.mul_zero a
  rw [h0] at h
  exact h

private theorem div_pos_of_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hbne : b ≠ 0 := by grind
  by_cases h : 0 < a / b
  · exact h
  · have hle : a / b ≤ 0 := by grind
    have hm := mul_le_mul_of_nonneg_right hle (by grind : 0 ≤ b)
    have hmul : (a / b) * b = a := by grind
    have h0 : (0 : K) * b = 0 := Lean.Grind.Semiring.zero_mul b
    rw [hmul, h0] at hm
    grind

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private theorem fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | ⟨5, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | ⟨6, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

end Helpers

section FieldSumHelpers

variable {K : Type u} [Lean.Grind.Field K]

private theorem finSum3_eq (f : Fin 3 → K) : finSum f = f 0 + f 1 + f 2 := by
  simp only [finSum]
  have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  grind

private theorem finSum7_eq (f : Fin 7 → K) :
    finSum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [finSum]
  have h0 : (⟨0, by omega⟩ : Fin 7) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 7) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 7) = 2 := rfl
  have h3 : (⟨3, by omega⟩ : Fin 7) = 3 := rfl
  have h4 : (⟨4, by omega⟩ : Fin 7) = 4 := rfl
  have h5 : (⟨5, by omega⟩ : Fin 7) = 5 := rfl
  have h6 : (⟨6, by omega⟩ : Fin 7) = 6 := rfl
  grind

end FieldSumHelpers

section Helpers2

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

/-- Abstract square-root-free AM-GM / geometric-mean optimization over any ordered field `K`:
if `0 ≤ m`, `0 ≤ SA`, `0 ≤ SB`, and `m ≤ α * SA + β * SB` for all `α, β > 0` with `α * β = 1`,
then `m * m ≤ 4 * SA * SB`. -/
private theorem sq_le_four_mul_of_hyperbola {m SA SB : K}
    (hm : 0 ≤ m) (hSA : 0 ≤ SA) (hSB : 0 ≤ SB)
    (hbound : ∀ α β : K, 0 < α → 0 < β → 1 ≤ α * β → m ≤ α * SA + β * SB) :
    m * m ≤ 4 * SA * SB := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  by_cases hm0 : m = 0
  · subst hm0
    have h4 : (0 : K) ≤ 4 := by grind
    have hprod : 0 ≤ 4 * SA * SB := mul_nonneg (mul_nonneg h4 hSA) hSB
    grind
  · have hm_pos : 0 < m := by grind
    by_cases hSA0 : SA = 0
    · subst hSA0
      by_cases hSB0 : SB = 0
      · subst hSB0
        have h1 := hbound 1 1 h01 h01 (by grind)
        grind
      · have hSB_pos : 0 < SB := by grind
        have h2SB_pos : 0 < 2 * SB := by grind
        let β : K := m / (2 * SB)
        have hβ_pos : 0 < β := div_pos_of_pos hm_pos h2SB_pos
        let α : K := 1 / β
        have hα_pos : 0 < α := div_pos_of_pos h01 hβ_pos
        have hαβ : 1 ≤ α * β := by
          have hβne : β ≠ 0 := by grind
          have heq : α * β = 1 := by dsimp only [α]; grind
          rw [heq]; exact Lean.Grind.Preorder.le_refl _
        have h1 := hbound α β hα_pos hβ_pos hαβ
        have h2SB_ne : (2 : K) * SB ≠ 0 := by grind
        have h2ne : (2 : K) ≠ 0 := by grind
        have hβSB : β * SB = m / 2 := by dsimp only [β]; grind
        rw [Lean.Grind.Semiring.mul_zero, hβSB] at h1
        have h2pos : (0 : K) < 2 := by grind
        have h1' := mul_le_mul_of_nonneg_right h1 (by grind : (0 : K) ≤ 2)
        have hrhs : (0 + m / 2) * 2 = m := by grind
        rw [hrhs] at h1'
        grind
    · have hSA_pos : 0 < SA := by grind
      have h2SA_pos : 0 < 2 * SA := by grind
      let α : K := m / (2 * SA)
      let β : K := (2 * SA) / m
      have hα_pos : 0 < α := div_pos_of_pos hm_pos h2SA_pos
      have hβ_pos : 0 < β := div_pos_of_pos h2SA_pos hm_pos
      have h2SA_ne : (2 : K) * SA ≠ 0 := by grind
      have hm_ne : m ≠ 0 := by grind
      have hαβ : 1 ≤ α * β := by
        have heq : α * β = 1 := by dsimp only [α, β]; grind
        rw [heq]; exact Lean.Grind.Preorder.le_refl _
      have h1 := hbound α β hα_pos hβ_pos hαβ
      have hαSA : α * SA = m / 2 := by dsimp only [α]; grind
      rw [hαSA] at h1
      have h2m_pos : 0 < 2 * m := by grind
      have h2m_le := mul_le_mul_of_nonneg_right h1 (by grind : 0 ≤ 2 * m)
      have hlhs : m * (2 * m) = 2 * (m * m) := by grind
      have hrhs : (m / 2 + β * SB) * (2 * m) = m * m + 4 * SA * SB := by
        dsimp only [β]; grind
      rw [hlhs, hrhs] at h2m_le
      grind

end Helpers2

/-! ### 2. Method A ($k = 6$): Independent-Pair Disjoint Ratio Corridors (`c = 1`, `c_geo = 2`) -/

section MethodAK6

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

/-- Nine positive-weight paths `P_{a,b}` (`a, b : Fin 3`) connecting `T (inA a)` to `T (inB b)`
such that every **independent** pair (`a1 ≠ a2` and `b1 ≠ b2`) is vertex-disjoint. -/
structure NineIndepDisjointPaths {n : Nat} (G : WeightedGraph K n) (T : Fin 6 → Fin n) where
  path : Fin 3 → Fin 3 → List (Fin n)
  path_valid : ∀ a b : Fin 3, G.IsPosPath (path a b)
  path_start : ∀ a b : Fin 3, (path a b).head? = some (T (inA a))
  path_end : ∀ a b : Fin 3, (path a b).getLast? = some (T (inB b))
  indep_disjoint : ∀ a1 b1 a2 b2 : Fin 3, a1 ≠ a2 → b1 ≠ b2 →
    ∀ x, x ∈ path a1 b1 → x ∉ path a2 b2

/-- Ratio corridor region `W_{a,b}^{α,β} := {T (inA a), T (inB b)} ∪ U_{a,b}^{α,β}`. -/
def Wratio {n : Nat} (N : SixTerminalNetwork K n) (α β : K) (a b : Fin 3) (v : Fin n) : Prop :=
  v = N.T (inA a) ∨ v = N.T (inB b) ∨ Usharp N α β a b v

private theorem qA_nonneg' {n : Nat} (N : SixTerminalNetwork K n) (a : Fin 3) (v : Fin n) :
    0 ≤ qA N a v :=
  finSum_nonneg (fun i => by by_cases hi : i = a <;> simp [hi, Lean.Grind.Preorder.le_refl, N.p_nonneg])

private theorem qB_nonneg' {n : Nat} (N : SixTerminalNetwork K n) (b : Fin 3) (v : Fin n) :
    0 ≤ qB N b v :=
  finSum_nonneg (fun j => by by_cases hj : j = b <;> simp [hj, Lean.Grind.Preorder.le_refl, N.p_nonneg])

private theorem p_le_qA' {n : Nat} (N : SixTerminalNetwork K n) {a a' : Fin 3} (hne : a' ≠ a)
    (v : Fin n) : N.p (inA a') v ≤ qA N a v := by
  unfold qA
  have hge := finSum_ge_single (f := fun i : Fin 3 => if i = a then 0 else N.p (inA i) v)
    (fun i => by by_cases hi : i = a <;> simp [hi, Lean.Grind.Preorder.le_refl, N.p_nonneg]) a'
  simpa [hne] using hge

private theorem p_le_qB' {n : Nat} (N : SixTerminalNetwork K n) {b b' : Fin 3} (hne : b' ≠ b)
    (v : Fin n) : N.p (inB b') v ≤ qB N b v := by
  unfold qB
  have hge := finSum_ge_single (f := fun j : Fin 3 => if j = b then 0 else N.p (inB j) v)
    (fun j => by by_cases hj : j = b <;> simp [hj, Lean.Grind.Preorder.le_refl, N.p_nonneg]) b'
  simpa [hne] using hge

/-- **Independent-Pair Disjointness at `α * β ≥ 1`**: Whenever `0 < α`, `0 < β`, and `1 ≤ α * β`,
for any independent pair `(a1, b1), (a2, b2)` (`a1 ≠ a2 ∧ b1 ≠ b2`), the corridors
`Wratio N α β a1 b1` and `Wratio N α β a2 b2` are completely disjoint! -/
theorem Wratio_indep_disjoint {n : Nat} (N : SixTerminalNetwork K n) {α β : K}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ α * β)
    {a1 b1 a2 b2 : Fin 3} (ha : a1 ≠ a2) (hb : b1 ≠ b2) (v : Fin n) :
    ¬ (Wratio N α β a1 b1 v ∧ Wratio N α β a2 b2 v) := by
  rintro ⟨h1, h2⟩
  have hnotU_term : ∀ (a b : Fin 3) (s : Fin 6), s ≠ inA a → s ≠ inB b →
      ¬ Usharp N α β a b (N.T s) := by
    intro a b s hsa hsb ⟨hU1, _⟩
    have hpb0 : N.p (inB b) (N.T s) = 0 := by rw [N.p_term]; simp [hsb.symm]
    rw [hpb0] at hU1
    have hnn := mul_nonneg (by grind : 0 ≤ α) (qA_nonneg' N a (N.T s))
    grind
  rcases h1 with rfl | rfl | ⟨h1_b, h1_a⟩
  · rcases h2 with heq | heq | hU2
    · exact ha (inA_inj (N.T_inj _ _ heq))
    · exact inA_ne_inB a1 b2 (N.T_inj _ _ heq)
    · exact hnotU_term a2 b2 (inA a1) (fun h => ha (inA_inj h)) (inA_ne_inB a1 b2) hU2
  · rcases h2 with heq | heq | hU2
    · exact (inA_ne_inB a2 b1).symm (N.T_inj _ _ heq)
    · exact hb (inB_inj (N.T_inj _ _ heq))
    · exact hnotU_term a2 b2 (inB b1) (inA_ne_inB a2 b1).symm (fun h => hb (inB_inj h)) hU2
  · rcases h2 with rfl | rfl | ⟨h2_b, _⟩
    · exact hnotU_term a1 b1 (inA a2) (fun h => ha (inA_inj h).symm) (inA_ne_inB a2 b1) ⟨h1_b, h1_a⟩
    · exact hnotU_term a1 b1 (inB b2) (inA_ne_inB a1 b2).symm (fun h => hb (inB_inj h).symm) ⟨h1_b, h1_a⟩
    · have hle1 : N.p (inB b2) v ≤ qB N b1 v := p_le_qB' N (Ne.symm hb) v
      have hle2 : N.p (inA a1) v ≤ qA N a2 v := p_le_qA' N ha v
      have ht1 : β * N.p (inB b2) v < N.p (inA a1) v :=
        Lean.Grind.Preorder.lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle1 (by grind)) h1_a
      have ht2 : α * N.p (inA a1) v < N.p (inB b2) v :=
        Lean.Grind.Preorder.lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle2 (by grind)) h2_b
      have ht3 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left ht2 hβ
      have ht4 : (α * β) * N.p (inA a1) v < N.p (inA a1) v := by
        have heq : β * (α * N.p (inA a1) v) = (α * β) * N.p (inA a1) v := by grind
        rw [heq] at ht3
        exact Lean.Grind.Preorder.lt_trans ht3 ht1
      have hpa_pos : 0 < N.p (inA a1) v :=
        Lean.Grind.Preorder.lt_of_le_of_lt (mul_nonneg (by grind) (N.p_nonneg _ _)) ht1
      have ht5 : 1 * N.p (inA a1) v ≤ (α * β) * N.p (inA a1) v :=
        mul_le_mul_of_nonneg_right hαβ (by grind)
      grind

/-- **Ratio-Corridor Dichotomy at `α * β ≥ 1`**: Either `N.G` admits 9 positive-weight paths
connecting `T (inA a)` to `T (inB b)` whose independent pairs are vertex-disjoint, OR some pair
`(a, b)` is separated by `V \ Wratio N α β a b`. -/
theorem ratio_corridor_separation_or_nine_indep_paths {n : Nat} (N : SixTerminalNetwork K n)
    {α β : K} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ α * β) :
    Nonempty (NineIndepDisjointPaths N.G N.T) ∨
      ∃ a b : Fin 3, ¬ N.G.ReachableIn (Wratio N α β a b) (N.T (inA a)) (N.T (inB b)) := by
  by_cases hall : ∀ a b : Fin 3,
      N.G.ReachableIn (Wratio N α β a b) (N.T (inA a)) (N.T (inB b))
  · left
    let chosen : Fin 3 → Fin 3 → List (Fin n) := fun a b => Classical.choose (hall a b)
    have hspec : ∀ a b : Fin 3,
        N.G.IsPosPath (chosen a b) ∧ (chosen a b).head? = some (N.T (inA a)) ∧
        (chosen a b).getLast? = some (N.T (inB b)) ∧
        (∀ x ∈ chosen a b, Wratio N α β a b x) :=
      fun a b => Classical.choose_spec (hall a b)
    refine ⟨{
      path := chosen
      path_valid := fun a b => (hspec a b).1
      path_start := fun a b => (hspec a b).2.1
      path_end := fun a b => (hspec a b).2.2.1
      indep_disjoint := fun a1 b1 a2 b2 ha hb x hx1 hx2 =>
        Wratio_indep_disjoint N hα hβ hαβ ha hb x
          ⟨(hspec a1 b1).2.2.2 x hx1, (hspec a2 b2).2.2.2 x hx2⟩
    }⟩
  · right
    refine Classical.byContradiction fun hne => hall fun a b =>
      Classical.byContradiction fun hnr => hne ⟨a, b, hnr⟩

private theorem step1_build_g_c1 {n : Nat} (N : SixTerminalNetwork K n)
    (ta tb : Fin 6) (β : K) (hβ_nn : 0 ≤ β)
    (qBfn : Fin n → K) (hqB_nn : ∀ v, 0 ≤ qBfn v)
    (hqB_harm : ∀ v, ¬ N.IsTerm v → N.G.laplacian qBfn v = 0)
    (hfluxB : finSum (fun u => N.G.w (N.T tb) u * qBfn u) ≤ N.S_B)
    (S2 : Fin n → Prop) (hS2_not_ta : ¬ S2 (N.T ta))
    (hS2_bound : ∀ v, S2 v → N.p ta v ≤ β * qBfn v) :
    ∃ g : Fin n → K,
      (∀ v, 0 ≤ g v) ∧
      g (N.T ta) = 1 ∧
      (∀ v, S2 v → g v = 0) ∧
      (∀ v, ¬ (N.IsTerm v ∨ S2 v) → N.G.laplacian g v = 0) ∧
      finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then
        N.p tb v * finSum (fun u => N.G.w v u * g u) else 0) ≤ β * N.S_B := by
  let Bφ : Fin n → Prop := fun v => N.IsTerm v ∨ S2 v
  let bφ : Fin n → K := fun v => if N.IsTerm v then 0 else N.p ta v
  rcases exists_harmonic_extension N.G Bφ bφ
      (fun v _ => N.hconn.hasPathTo (s := N.T ta) (Or.inl ⟨ta, rfl⟩) v) with ⟨φ, hφ_bdy, hφ_harm⟩
  have hφ_term : ∀ s : Fin 6, φ (N.T s) = 0 := by
    intro s
    have h := hφ_bdy (N.T s) (Or.inl ⟨s, rfl⟩)
    dsimp only [bφ] at h
    have ht : N.IsTerm (N.T s) := ⟨s, rfl⟩
    simpa [ht] using h
  have hφ_S2 : ∀ v, S2 v → ¬ N.IsTerm v → φ v = N.p ta v := by
    intro v hs2 hnt
    have h := hφ_bdy v (Or.inr hs2)
    dsimp only [bφ] at h
    simpa [hnt] using h
  have hφ_le_pa : ∀ v, φ v ≤ N.p ta v := by
    intro v
    by_cases hv : Bφ v
    · rw [hφ_bdy v hv]; dsimp only [bφ]
      by_cases ht : N.IsTerm v
      · simp only [ht, ↓reduceIte]; exact N.p_nonneg ta v
      · simp only [ht, ↓reduceIte]; exact Lean.Grind.Preorder.le_refl _
    · refine domain_comparison N.G (fun x => ¬ Bφ x) (N.p ta) φ ?_ ?_ ?_ v hv
      · intro x _
        exact N.hconn.hasPathTo (s := N.T ta) (fun h => h (Or.inl ⟨ta, rfl⟩)) x
      · intro x hx
        have hnt : ¬ N.IsTerm x := fun h => hx (Or.inl h)
        rw [N.p_harm ta x (fun s hs => hnt ⟨s, hs⟩), hφ_harm x hx]
        exact Lean.Grind.Preorder.le_refl _
      · intro x hx _
        have hb : Bφ x := Classical.byContradiction hx
        rw [hφ_bdy x hb]; dsimp only [bφ]
        by_cases ht : N.IsTerm x
        · simp only [ht, ↓reduceIte]; exact N.p_nonneg ta x
        · simp only [ht, ↓reduceIte]; exact Lean.Grind.Preorder.le_refl _
  have hφ_le_βqB : ∀ v, φ v ≤ β * qBfn v := by
    intro v
    by_cases hv : Bφ v
    · rw [hφ_bdy v hv]; dsimp only [bφ]
      by_cases ht : N.IsTerm v
      · simp only [ht, ↓reduceIte]; exact mul_nonneg hβ_nn (hqB_nn v)
      · simp only [ht, ↓reduceIte]; exact hS2_bound v (hv.resolve_left ht)
    · refine domain_comparison N.G (fun x => ¬ Bφ x) (fun x => β * qBfn x) φ ?_ ?_ ?_ v hv
      · intro x _
        exact N.hconn.hasPathTo (s := N.T ta) (fun h => h (Or.inl ⟨ta, rfl⟩)) x
      · intro x hx
        have hnt : ¬ N.IsTerm x := fun h => hx (Or.inl h)
        rw [N.G.laplacian_smul, hqB_harm x hnt, hφ_harm x hx, Lean.Grind.Semiring.mul_zero]
        exact Lean.Grind.Preorder.le_refl _
      · intro x hx _
        have hb : Bφ x := Classical.byContradiction hx
        rw [hφ_bdy x hb]; dsimp only [bφ]
        by_cases ht : N.IsTerm x
        · simp only [ht, ↓reduceIte]; exact mul_nonneg hβ_nn (hqB_nn x)
        · simp only [ht, ↓reduceIte]; exact hS2_bound x (hb.resolve_left ht)
  let g : Fin n → K := fun v => N.p ta v - φ v
  have hg_nn : ∀ v, 0 ≤ g v := fun v => by have := hφ_le_pa v; dsimp only [g]; grind
  have hg_ta : g (N.T ta) = 1 := by
    dsimp only [g]; rw [hφ_term ta, N.p_term ta ta]; simp only [↓reduceIte]; grind
  have hg_S2 : ∀ v, S2 v → g v = 0 := by
    intro v hs2; dsimp only [g]
    by_cases ht : N.IsTerm v
    · rcases ht with ⟨s, rfl⟩
      have hne : ta ≠ s := fun h => hS2_not_ta (h ▸ hs2)
      rw [hφ_term s, N.p_term ta s]; simp only [hne, ↓reduceIte]; grind
    · rw [hφ_S2 v hs2 ht]; grind
  have hg_harm : ∀ v, ¬ Bφ v → N.G.laplacian g v = 0 := by
    intro v hv
    have hnt : ¬ N.IsTerm v := fun h => hv (Or.inl h)
    dsimp only [g]
    rw [N.G.laplacian_sub, N.p_harm ta v (fun s hs => hnt ⟨s, hs⟩), hφ_harm v hv]; grind
  refine ⟨g, hg_nn, hg_ta, hg_S2, hg_harm, ?_⟩
  have hgreen := N.G.green_identity (N.p tb) φ
  have hrhs0 : finSum (fun v => φ v * N.G.laplacian (N.p tb) v) = 0 := by
    calc finSum (fun v => φ v * N.G.laplacian (N.p tb) v)
        = finSum (fun _ : Fin n => (0 : K)) := by
          apply finSum_congr; intro v
          by_cases ht : N.IsTerm v
          · rcases ht with ⟨s, rfl⟩; rw [hφ_term s, Lean.Grind.Semiring.zero_mul]
          · rw [N.p_harm tb v (fun s hs => ht ⟨s, hs⟩), Lean.Grind.Semiring.mul_zero]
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
      · subst htb; have ht : N.IsTerm (N.T tb) := ⟨tb, rfl⟩; simp [ht]
      · simp only [htb, ↓reduceIte]
        by_cases hcond : S2 v ∧ ¬ N.IsTerm v
        · simp [hcond]
        · simp only [hcond, ↓reduceIte]
          by_cases ht : N.IsTerm v
          · rcases ht with ⟨s, rfl⟩
            have hne : tb ≠ s := fun h => htb (congrArg N.T h.symm)
            rw [N.p_term tb s]; simp [hne, Lean.Grind.Semiring.zero_mul]
          · have hnb : ¬ Bφ v := fun hb => hb.elim ht (fun hs2 => hcond ⟨hs2, ht⟩)
            rw [hφ_harm v hnb, Lean.Grind.Semiring.mul_zero]
  rw [hlhs_split] at hgreen
  have hlap_eq : finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then
      N.p tb v * finSum (fun u => N.G.w v u * g u) else 0) =
      finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then N.p tb v * N.G.laplacian φ v else 0) := by
    apply finSum_congr; intro v
    by_cases hcond : S2 v ∧ ¬ N.IsTerm v
    · simp only [hcond]; congr 1
      have hpa0 : N.G.laplacian (N.p ta) v = 0 := N.p_harm ta v (fun s hs => hcond.2 ⟨s, hs⟩)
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
      finSum (fun u => N.G.w (N.T tb) u * (β * qBfn u)) :=
    finSum_le_finSum (fun u => mul_le_mul_of_nonneg_left (hφ_le_βqB u) (N.G.w_nonneg _ _))
  have hle2 : finSum (fun u => N.G.w (N.T tb) u * (β * qBfn u)) =
      β * finSum (fun u => N.G.w (N.T tb) u * qBfn u) := by
    rw [← finSum_mul_left]
    apply finSum_congr; intro u; grind
  have hle3 : β * finSum (fun u => N.G.w (N.T tb) u * qBfn u) ≤ β * N.S_B :=
    mul_le_mul_of_nonneg_left hfluxB hβ_nn
  grind

/-- **2-Step DMP Conductance Bound on `Wratio`**: For ANY `0 ≤ α, β`, if no positive-weight path
in `Wratio N α β a b` connects `T (inA a)` to `T (inB b)`, then
`C(inA a, inB b) ≤ α * S_A + β * S_B`. -/
theorem conductance_bound_of_ratio_separated {n : Nat} (N : SixTerminalNetwork K n)
    {α β : K} (hα_nn : 0 ≤ α) (hβ_nn : 0 ≤ β) (a b : Fin 3)
    (hnr : ¬ N.G.ReachableIn (Wratio N α β a b) (N.T (inA a)) (N.T (inB b))) :
    N.conductance (inA a) (inB b) ≤ α * N.S_A + β * N.S_B := by
  let ta : Fin 6 := inA a
  let tb : Fin 6 := inB b
  let qAfn : Fin n → K := qA N a
  let qBfn : Fin n → K := qB N b
  have hqA_nn : ∀ v, 0 ≤ qAfn v := qA_nonneg' N a
  have hqB_nn : ∀ v, 0 ≤ qBfn v := qB_nonneg' N b
  have hqA_term_ta : qAfn (N.T ta) = 0 := by
    dsimp only [qAfn, qA]
    calc finSum (fun i : Fin 3 => if i = a then 0 else N.p (inA i) (N.T ta))
        = finSum (fun _ : Fin 3 => (0 : K)) := by
          apply finSum_congr; intro i
          by_cases hi : i = a
          · simp [hi]
          · simp only [hi, ↓reduceIte]; rw [N.p_term]
            have hne : inA i ≠ ta := fun h => hi (inA_inj h)
            simp [hne]
      _ = 0 := finSum_zero
  have hqA_harm : ∀ v, ¬ N.IsTerm v → N.G.laplacian qAfn v = 0 := by
    intro v hv
    have hneq : ∀ s, v ≠ N.T s := fun s hs => hv ⟨s, hs⟩
    unfold WeightedGraph.laplacian; dsimp only [qAfn, qA]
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
          · simp only [hi, ↓reduceIte]; exact N.p_harm (inA i) v hneq
      _ = 0 := finSum_zero
  have hqB_harm : ∀ v, ¬ N.IsTerm v → N.G.laplacian qBfn v = 0 := by
    intro v hv
    have hneq : ∀ s, v ≠ N.T s := fun s hs => hv ⟨s, hs⟩
    unfold WeightedGraph.laplacian; dsimp only [qBfn, qB]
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
          · simp only [hj, ↓reduceIte]; exact N.p_harm (inB j) v hneq
      _ = 0 := finSum_zero
  have hfluxA : finSum (fun u => N.G.w (N.T ta) u * qAfn u) ≤ N.S_A := by
    have hrewrite : finSum (fun u => N.G.w (N.T ta) u * qAfn u) =
        finSum (fun i : Fin 3 => if i = a then 0 else N.conductance (inA i) ta) := by
      dsimp only [qAfn, qA]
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
    rw [hrewrite, finSum3_eq]; unfold SixTerminalNetwork.S_A
    have h01 := N.conductance_nonneg (inA 0) (inA 1)
    have h02 := N.conductance_nonneg (inA 0) (inA 2)
    have h12 := N.conductance_nonneg (inA 1) (inA 2)
    have hs10 : N.conductance (inA 1) (inA 0) = N.conductance (inA 0) (inA 1) := N.conductance_symm (by decide)
    have hs20 : N.conductance (inA 2) (inA 0) = N.conductance (inA 0) (inA 2) := N.conductance_symm (by decide)
    have hs21 : N.conductance (inA 2) (inA 1) = N.conductance (inA 1) (inA 2) := N.conductance_symm (by decide)
    dsimp only [ta]
    rcases fin3_cases a with rfl | rfl | rfl <;> simp <;> grind
  have hfluxB : finSum (fun u => N.G.w (N.T tb) u * qBfn u) ≤ N.S_B := by
    have hrewrite : finSum (fun u => N.G.w (N.T tb) u * qBfn u) =
        finSum (fun j : Fin 3 => if j = b then 0 else N.conductance (inB j) tb) := by
      dsimp only [qBfn, qB]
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
    rw [hrewrite, finSum3_eq]; unfold SixTerminalNetwork.S_B
    have h01 := N.conductance_nonneg (inB 0) (inB 1)
    have h02 := N.conductance_nonneg (inB 0) (inB 2)
    have h12 := N.conductance_nonneg (inB 1) (inB 2)
    have hs10 : N.conductance (inB 1) (inB 0) = N.conductance (inB 0) (inB 1) := N.conductance_symm (by decide)
    have hs20 : N.conductance (inB 2) (inB 0) = N.conductance (inB 0) (inB 2) := N.conductance_symm (by decide)
    have hs21 : N.conductance (inB 2) (inB 1) = N.conductance (inB 1) (inB 2) := N.conductance_symm (by decide)
    dsimp only [tb]
    rcases fin3_cases b with rfl | rfl | rfl <;> simp <;> grind
  let Ua : Fin n → Prop := fun v => N.G.ReachableIn (Wratio N α β a b) (N.T ta) v
  let Sfull : Fin n → Prop := fun v => ¬ Wratio N α β a b v
  let S1 : Fin n → Prop := fun v => Sfull v ∧ N.p tb v ≤ α * qAfn v
  let S2 : Fin n → Prop := fun v => Sfull v ∧ α * qAfn v < N.p tb v
  have hUa_ta : Ua (N.T ta) := WeightedGraph.ReachableIn.refl (Or.inl rfl)
  have hUa_not_tb : ¬ Ua (N.T tb) := hnr
  have hUa_W : ∀ v, Ua v → Wratio N α β a b v := by
    intro v ⟨γ, _, _, hlast, hW⟩
    exact hW v (List.mem_of_getLast? hlast)
  have hUa_not_Sfull : ∀ v, Ua v → ¬ Sfull v := fun v hv hS => hS (hUa_W v hv)
  have hUa_only_ta : ∀ v, Ua v → v ≠ N.T ta → ¬ N.IsTerm v := by
    rintro v hv hne ⟨s, rfl⟩
    by_cases hsta : s = ta
    · subst hsta; exact hne rfl
    · by_cases hstb : s = tb
      · subst hstb; exact hUa_not_tb hv
      · have hW := hUa_W (N.T s) hv
        have h2 : tb ≠ s := fun h => hstb h.symm
        have hpb0 : N.p tb (N.T s) = 0 := by rw [N.p_term tb s]; simp [h2]
        rcases hW with heq | heq | ⟨hU1, _⟩
        · exact hne heq
        · exact hstb (N.T_inj _ _ heq)
        · rw [hpb0] at hU1
          have hnn := mul_nonneg hα_nn (hqA_nn (N.T s))
          grind
  have hbdy_Sfull : ∀ u v, Ua u → ¬ Ua v → 0 < N.G.w u v → Sfull v := by
    intro u v hu hnv hw hWv
    exact hnv (hu.step hw hWv)
  have hS1_bound : ∀ v, S1 v → N.p tb v ≤ α * qAfn v := fun _ h => h.2
  have hS2_bound : ∀ v, S2 v → N.p ta v ≤ β * qBfn v := by
    rintro v ⟨hS, hlt⟩
    refine Classical.byContradiction fun hnot => hS (Or.inr (Or.inr ⟨hlt, ?_⟩))
    grind
  rcases step1_build_g_c1 N ta tb β hβ_nn qBfn hqB_nn hqB_harm hfluxB S2
      (fun h => hUa_not_Sfull (N.T ta) hUa_ta h.1) hS2_bound with
    ⟨g, hg_nn, hg_ta, hg_S2, hg_harm, hS2_flux_le⟩
  let Bf : Fin n → Prop := fun v => ¬ (Ua v ∧ v ≠ N.T ta)
  let bf : Fin n → K := fun v => if S2 v then N.p tb v else 0
  rcases exists_harmonic_extension N.G Bf bf
      (fun v _ => N.hconn.hasPathTo (s := N.T ta) (fun h => h.2 rfl) v) with ⟨f2, hf2_bdy, hf2_harm⟩
  have hf2_ta : f2 (N.T ta) = 0 := by
    have h := hf2_bdy (N.T ta) (fun h => h.2 rfl)
    dsimp only [bf] at h
    have hns2 : ¬ S2 (N.T ta) := fun hs => hUa_not_Sfull (N.T ta) hUa_ta hs.1
    simpa [hns2] using h
  have hf2_out : ∀ v, ¬ Ua v → f2 v = if S2 v then N.p tb v else 0 :=
    fun v hnv => hf2_bdy v (fun h => hnv h.1)
  have hf2_nn : ∀ v, 0 ≤ f2 v := by
    intro v
    by_cases hv : Bf v
    · rw [hf2_bdy v hv]; dsimp only [bf]
      by_cases hs2 : S2 v
      · simp only [hs2, ↓reduceIte]; exact N.p_nonneg tb v
      · simp only [hs2, ↓reduceIte]; exact Lean.Grind.Preorder.le_refl _
    · refine domain_max_principle N.G (fun x => ¬ Bf x) f2 ?_ ?_ ?_ v hv
      · intro x _
        exact N.hconn.hasPathTo (s := N.T ta) (fun h => h (fun h' => h'.2 rfl)) x
      · intro x hx; rw [hf2_harm x hx]; exact Lean.Grind.Preorder.le_refl _
      · intro x hx _
        rw [hf2_bdy x (Classical.byContradiction hx)]; dsimp only [bf]
        by_cases hs2 : S2 x
        · simp only [hs2, ↓reduceIte]; exact N.p_nonneg tb x
        · simp only [hs2, ↓reduceIte]; exact Lean.Grind.Preorder.le_refl _
  let f1 : Fin n → K := fun v => N.p tb v - f2 v
  have hf1_le_out : ∀ v, ¬ Ua v → (∃ u, Ua u ∧ 0 < N.G.w u v) → f1 v ≤ α * qAfn v := by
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
  have hf1_le_Ua : ∀ u, Ua u → f1 u ≤ α * qAfn u := by
    intro u hu
    by_cases huta : u = N.T ta
    · subst huta
      dsimp only [f1]
      rw [N.p_term tb ta, hf2_ta, hqA_term_ta]
      have hne : tb ≠ ta := (inA_ne_inB a b).symm
      simp only [hne, ↓reduceIte]; grind
    · refine domain_comparison N.G (fun x => Ua x ∧ x ≠ N.T ta)
        (fun x => α * qAfn x) f1 ?_ ?_ ?_ u ⟨hu, huta⟩
      · intro x _
        exact N.hconn.hasPathTo (s := N.T ta) (fun h => h.2 rfl) x
      · intro x ⟨hxU, hxne⟩
        have hnt : ¬ N.IsTerm x := hUa_only_ta x hxU hxne
        have hnb : ¬ Bf x := fun h => h ⟨hxU, hxne⟩
        dsimp only [f1]
        rw [N.G.laplacian_sub, N.p_harm tb x (fun s hs => hnt ⟨s, hs⟩), hf2_harm x hnb,
            N.G.laplacian_smul, hqA_harm x hnt]
        grind
      · intro x hxD ⟨w, ⟨hwU, _⟩, hwx⟩
        by_cases hxta : x = N.T ta
        · subst hxta
          dsimp only [f1]
          rw [N.p_term tb ta, hf2_ta, hqA_term_ta]
          have hne : tb ≠ ta := (inA_ne_inB a b).symm
          simp only [hne, ↓reduceIte]; grind
        · exact hf1_le_out x (fun hxU => hxD ⟨hxU, hxta⟩) ⟨w, hwU, hwx⟩
  have hf1_flux_le : finSum (fun u => N.G.w (N.T ta) u * f1 u) ≤ α * N.S_A := by
    have h1 : finSum (fun u => N.G.w (N.T ta) u * f1 u) ≤
        finSum (fun u => N.G.w (N.T ta) u * (α * qAfn u)) := by
      apply finSum_le_finSum; intro u
      by_cases hw0 : N.G.w (N.T ta) u = 0
      · rw [hw0, Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.zero_mul]
        exact Lean.Grind.Preorder.le_refl _
      · have hwpos : 0 < N.G.w (N.T ta) u := by have := N.G.w_nonneg (N.T ta) u; grind
        have hle : f1 u ≤ α * qAfn u := by
          by_cases hu : Ua u
          · exact hf1_le_Ua u hu
          · exact hf1_le_out u hu ⟨N.T ta, hUa_ta, hwpos⟩
        exact mul_le_mul_of_nonneg_left hle (N.G.w_nonneg _ _)
    have h2 : finSum (fun u => N.G.w (N.T ta) u * (α * qAfn u)) =
        α * finSum (fun u => N.G.w (N.T ta) u * qAfn u) := by
      rw [← finSum_mul_left]; apply finSum_congr; intro u; grind
    have h3 : α * finSum (fun u => N.G.w (N.T ta) u * qAfn u) ≤ α * N.S_A :=
      mul_le_mul_of_nonneg_left hfluxA hα_nn
    rw [h2] at h1
    exact Lean.Grind.Preorder.le_trans h1 h3
  have hf2_flux_le : finSum (fun u => N.G.w (N.T ta) u * f2 u) ≤ β * N.S_B := by
    have hgreen := N.G.green_identity_subset Ua g f2
    have hlhs : finSum (fun u => if Ua u then g u * N.G.laplacian f2 u - f2 u * N.G.laplacian g u else 0) =
        -finSum (fun u => N.G.w (N.T ta) u * f2 u) := by
      rw [finSum_single (N.T ta)]
      · simp only [hUa_ta, ↓reduceIte, hg_ta, hf2_ta]
        have hlap : N.G.laplacian f2 (N.T ta) = -finSum (fun u => N.G.w (N.T ta) u * f2 u) := by
          unfold WeightedGraph.laplacian
          rw [← finSum_neg]
          apply finSum_congr; intro u; rw [hf2_ta]; grind
        rw [hlap]; grind
      · intro u hne
        by_cases hu : Ua u
        · simp only [hu, ↓reduceIte]
          have hnt : ¬ N.IsTerm u := hUa_only_ta u hu hne
          have hns2 : ¬ S2 u := fun hs => hUa_not_Sfull u hu hs.1
          have hnbg : ¬ (N.IsTerm u ∨ S2 u) := fun h => h.elim hnt hns2
          have hnbf : ¬ Bf u := fun h => h ⟨hu, hne⟩
          rw [hf2_harm u hnbf, hg_harm u hnbg]; grind
        · simp [hu]
    have hflux_eq : finSum (fun u => N.G.w (N.T ta) u * f2 u) =
        finSum (fun v => finSum (fun u => if Ua u ∧ ¬ Ua v then
          N.G.w u v * (g u * f2 v - f2 u * g v) else 0)) := by
      have hrhs_eq : finSum (fun u => if Ua u then finSum (fun v => if Ua v then 0 else
            N.G.w u v * (f2 u * g v - g u * f2 v)) else 0) =
          finSum (fun u => finSum (fun v => if Ua u ∧ ¬ Ua v then
            N.G.w u v * (f2 u * g v - g u * f2 v) else 0)) := by
        apply finSum_congr; intro u
        by_cases hu : Ua u
        · simp only [hu, ↓reduceIte, true_and]
          apply finSum_congr; intro v
          by_cases hv : Ua v <;> simp [hv]
        · simp only [hu, ↓reduceIte, false_and]
          exact finSum_zero.symm
      have hcomm : finSum (fun u => finSum (fun v => if Ua u ∧ ¬ Ua v then
          N.G.w u v * (f2 u * g v - g u * f2 v) else 0)) =
          -finSum (fun v => finSum (fun u => if Ua u ∧ ¬ Ua v then
            N.G.w u v * (g u * f2 v - f2 u * g v) else 0)) := by
        rw [finSum_comm, ← finSum_neg]
        apply finSum_congr; intro v; rw [← finSum_neg]
        apply finSum_congr; intro u
        by_cases huv : Ua u ∧ ¬ Ua v
        · simp only [huv]; grind
        · simp only [huv, ↓reduceIte]; grind
      rw [hlhs, hrhs_eq, hcomm] at hgreen; grind
    have hbound : finSum (fun u => N.G.w (N.T ta) u * f2 u) ≤
        finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then
          N.p tb v * finSum (fun u => N.G.w v u * g u) else 0) := by
      rw [hflux_eq]
      apply finSum_le_finSum; intro v
      by_cases hcond : S2 v ∧ ¬ N.IsTerm v
      · simp only [hcond]
        have hnv : ¬ Ua v := fun hu => hUa_not_Sfull v hu hcond.1.1
        have hf2v : f2 v = N.p tb v := by rw [hf2_out v hnv]; simp [hcond.1]
        have hgv : g v = 0 := hg_S2 v hcond.1
        rw [← finSum_mul_left]
        apply finSum_le_finSum; intro u
        by_cases hu : Ua u
        · simp only [hu, hnv, hf2v, hgv]
          rw [N.G.w_symm u v]; grind
        · simp only [hu, false_and, ↓reduceIte]
          exact mul_nonneg (N.p_nonneg tb v) (mul_nonneg (N.G.w_nonneg v u) (hg_nn u))
      · simp only [hcond, ↓reduceIte]
        have hle0 : finSum (fun u => if Ua u ∧ ¬ Ua v then N.G.w u v * (g u * f2 v - f2 u * g v) else 0) ≤
            finSum (fun _ : Fin n => (0 : K)) := by
          apply finSum_le_finSum; intro u
          by_cases huv : Ua u ∧ ¬ Ua v
          · simp only [huv]
            have hf2v0 : f2 v = 0 := by
              rw [hf2_out v huv.2]
              by_cases hs2 : S2 v
              · simp only [hs2, ↓reduceIte]
                have ht : N.IsTerm v := Classical.byContradiction fun hnt => hcond ⟨hs2, hnt⟩
                rcases ht with ⟨s, rfl⟩
                have hne : tb ≠ s := by
                  intro heq; subst heq
                  exact hs2.1 (Or.inr (Or.inl rfl))
                rw [N.p_term tb s]; simp [hne]
              · simp [hs2]
            rw [hf2v0]
            have hprod : 0 ≤ f2 u * g v := mul_nonneg (hf2_nn u) (hg_nn v)
            exact mul_nonpos_of_nonneg_of_nonpos (N.G.w_nonneg u v) (by grind)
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
  rw [N.conductance_symm (inA_ne_inB a b)]
  unfold SixTerminalNetwork.conductance
  have hdecomp : finSum (fun u => N.G.w (N.T ta) u * N.p tb u) =
      finSum (fun u => N.G.w (N.T ta) u * f1 u) +
      finSum (fun u => N.G.w (N.T ta) u * f2 u) := by
    rw [← finSum_add]
    apply finSum_congr; intro u; dsimp only [f1]; grind
  rw [hdecomp]
  grind

/-- **Method A Parametric Hyperbola Bound (`electroid_k6_c1_alpha_beta`)**:
Whenever `N.G` has no 9 independent-pair-disjoint terminal paths, for ANY `α, β > 0` with
`1 ≤ α * β`, there exists `(a, b) : Fin 3 × Fin 3` with
`C(inA a, inB b) ≤ α * S_A + β * S_B`. -/
theorem electroid_k6_c1_alpha_beta {n : Nat} (N : SixTerminalNetwork K n)
    (hno : ¬ Nonempty (NineIndepDisjointPaths N.G N.T))
    {α β : K} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ α * β) :
    ∃ a b : Fin 3, N.conductance (inA a) (inB b) ≤ α * N.S_A + β * N.S_B := by
  rcases ratio_corridor_separation_or_nine_indep_paths N hα hβ hαβ with hpaths | ⟨a, b, hnr⟩
  · exact absurd hpaths hno
  · exact ⟨a, b, conductance_bound_of_ratio_separated N (by grind) (by grind) a b hnr⟩

/-- **Method A Geometric Bound for any Lower Bound `m` (`electroid_k6_c1_geom_min`)**:
Over ANY ordered field `K` (no square roots needed!), if `¬ Nonempty (NineIndepDisjointPaths N.G N.T)`
and `m ≤ C(inA a, inB b)` for all `a, b : Fin 3`, then `m * m ≤ 4 * S_A * S_B`. -/
theorem electroid_k6_c1_geom_min {n : Nat} (N : SixTerminalNetwork K n)
    (hno : ¬ Nonempty (NineIndepDisjointPaths N.G N.T))
    {m : K} (hm_nn : 0 ≤ m) (hm : ∀ a b : Fin 3, m ≤ N.conductance (inA a) (inB b)) :
    m * m ≤ 4 * N.S_A * N.S_B := by
  have hSA : 0 ≤ N.S_A := by
    unfold SixTerminalNetwork.S_A
    have h01 := N.conductance_nonneg (inA 0) (inA 1)
    have h02 := N.conductance_nonneg (inA 0) (inA 2)
    have h12 := N.conductance_nonneg (inA 1) (inA 2)
    grind
  have hSB : 0 ≤ N.S_B := by
    unfold SixTerminalNetwork.S_B
    have h01 := N.conductance_nonneg (inB 0) (inB 1)
    have h02 := N.conductance_nonneg (inB 0) (inB 2)
    have h12 := N.conductance_nonneg (inB 1) (inB 2)
    grind
  refine sq_le_four_mul_of_hyperbola hm_nn hSA hSB fun α β hα hβ hαβ => ?_
  rcases electroid_k6_c1_alpha_beta N hno hα hβ hαβ with ⟨a, b, hle⟩
  exact Lean.Grind.Preorder.le_trans (hm a b) hle

/-- **Method A Geometric Bound (`electroid_k6_c1_geom`)**:
Over ANY ordered field `K` (no square roots needed!), if `¬ Nonempty (NineIndepDisjointPaths N.G N.T)`,
then there exists `(a, b) : Fin 3 × Fin 3` such that
`C(inA a, inB b) * C(inA a, inB b) ≤ 4 * S_A * S_B`. -/
theorem electroid_k6_c1_geom {n : Nat} (N : SixTerminalNetwork K n)
    (hno : ¬ Nonempty (NineIndepDisjointPaths N.G N.T)) :
    ∃ a b : Fin 3, N.conductance (inA a) (inB b) * N.conductance (inA a) (inB b) ≤
      4 * N.S_A * N.S_B := by
  let f : Fin 9 → K := fun k =>
    N.conductance (inA ⟨k.val / 3, by omega⟩) (inB ⟨k.val % 3, by omega⟩)
  rcases fin_exists_min (fun _ : Fin 9 => True) f ⟨⟨0, by omega⟩, trivial⟩ with ⟨k₀, _, hmin⟩
  let a₀ : Fin 3 := ⟨k₀.val / 3, by omega⟩
  let b₀ : Fin 3 := ⟨k₀.val % 3, by omega⟩
  refine ⟨a₀, b₀, ?_⟩
  refine electroid_k6_c1_geom_min N hno (N.conductance_nonneg (inA a₀) (inB b₀)) ?_
  intro a b
  let k : Fin 9 := ⟨a.val * 3 + b.val, by omega⟩
  have hk := hmin k trivial
  have ha : (⟨k.val / 3, by omega⟩ : Fin 3) = a := Fin.ext (by dsimp [k]; omega)
  have hb : (⟨k.val % 3, by omega⟩ : Fin 3) = b := Fin.ext (by dsimp [k]; omega)
  dsimp only [f] at hk
  rw [ha, hb] at hk
  exact hk

/-- **Method A Linear `c = 1` Bound (`electroid_k6_c1`)**:
Over ANY ordered field `K`, if `¬ Nonempty (NineIndepDisjointPaths N.G N.T)`, then there exists
`(a, b) : Fin 3 × Fin 3` such that **`C(inA a, inB b) ≤ S_A + S_B`**
(slashing the previous Lean-verified constants `6`, `5/2`, and `1 + √2` down to **`1`**!). -/
theorem electroid_k6_c1 {n : Nat} (N : SixTerminalNetwork K n)
    (hno : ¬ Nonempty (NineIndepDisjointPaths N.G N.T)) :
    ∃ a b : Fin 3, N.conductance (inA a) (inB b) ≤ N.S_A + N.S_B := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  rcases electroid_k6_c1_alpha_beta N hno h01 h01 (by grind) with ⟨a, b, hle⟩
  exact ⟨a, b, by grind⟩

/-- **Bridge Corollary (`electroid_k6_c1_of_k33_free_of_obstruction`)**:
Given the 9-Path Obstruction Lemma (`Nonempty (NineIndepDisjointPaths N.G N.T) → Nonempty (K33Minor N.G)`),
both `electroid_k6_c1_geom` and `electroid_k6_c1` follow immediately from `¬ Nonempty (K33Minor N.G)`. -/
theorem electroid_k6_c1_of_k33_free_of_obstruction {n : Nat} (N : SixTerminalNetwork K n)
    (hk33 : ¬ Nonempty (K33Minor N.G))
    (hobs : Nonempty (NineIndepDisjointPaths N.G N.T) → Nonempty (K33Minor N.G)) :
    (∃ a b : Fin 3, N.conductance (inA a) (inB b) * N.conductance (inA a) (inB b) ≤
      4 * N.S_A * N.S_B) ∧
    (∃ a b : Fin 3, N.conductance (inA a) (inB b) ≤ N.S_A + N.S_B) :=
  have hno : ¬ Nonempty (NineIndepDisjointPaths N.G N.T) := fun h => hk33 (hobs h)
  ⟨electroid_k6_c1_geom N hno, electroid_k6_c1 N hno⟩

end MethodAK6

/-! ### 3. Universal $(r, s)$ Generalization (`ElectroidKrs`) -/

section MethodAKrs

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

/-- `r × s` positive-weight paths connecting `T (inA a)` to `T (inB b)` such that every
independent pair (`a1 ≠ a2 ∧ b1 ≠ b2`) is vertex-disjoint. -/
structure IndepDisjointPaths {r s n : Nat} (G : WeightedGraph K n)
    (T : Fin (r + s) → Fin n) where
  path : Fin r → Fin s → List (Fin n)
  path_valid : ∀ a b, G.IsPosPath (path a b)
  path_start : ∀ a b, (path a b).head? = some (T (ElectroidKrs.inA a))
  path_end : ∀ a b, (path a b).getLast? = some (T (ElectroidKrs.inB b))
  indep_disjoint : ∀ a1 b1 a2 b2, a1 ≠ a2 → b1 ≠ b2 →
    ∀ x, x ∈ path a1 b1 → x ∉ path a2 b2

/-- Ratio corridor region for `BipartiteTerminalNetwork K r s n`. -/
def WratioKrs {r s n : Nat} (N : ElectroidKrs.BipartiteTerminalNetwork K r s n)
    (α β : K) (a : Fin r) (b : Fin s) (v : Fin n) : Prop :=
  v = N.T (ElectroidKrs.inA a) ∨ v = N.T (ElectroidKrs.inB b) ∨
    ElectroidKrs.Usharp N α β a b v

private theorem krs_qA_nonneg {r s n : Nat} (N : ElectroidKrs.BipartiteTerminalNetwork K r s n)
    (a : Fin r) (v : Fin n) : 0 ≤ ElectroidKrs.qA N a v :=
  finSum_nonneg (fun i => by by_cases hi : i = a <;> simp [hi, Lean.Grind.Preorder.le_refl, N.p_nonneg])

private theorem krs_qB_nonneg {r s n : Nat} (N : ElectroidKrs.BipartiteTerminalNetwork K r s n)
    (b : Fin s) (v : Fin n) : 0 ≤ ElectroidKrs.qB N b v :=
  finSum_nonneg (fun j => by by_cases hj : j = b <;> simp [hj, Lean.Grind.Preorder.le_refl, N.p_nonneg])

private theorem krs_p_le_qA {r s n : Nat} (N : ElectroidKrs.BipartiteTerminalNetwork K r s n)
    {a a' : Fin r} (hne : a' ≠ a) (v : Fin n) :
    N.p (ElectroidKrs.inA a') v ≤ ElectroidKrs.qA N a v := by
  unfold ElectroidKrs.qA
  have hge := finSum_ge_single (f := fun i : Fin r => if i = a then 0 else N.p (ElectroidKrs.inA i) v)
    (fun i => by by_cases hi : i = a <;> simp [hi, Lean.Grind.Preorder.le_refl, N.p_nonneg]) a'
  simpa [hne] using hge

private theorem krs_p_le_qB {r s n : Nat} (N : ElectroidKrs.BipartiteTerminalNetwork K r s n)
    {b b' : Fin s} (hne : b' ≠ b) (v : Fin n) :
    N.p (ElectroidKrs.inB b') v ≤ ElectroidKrs.qB N b v := by
  unfold ElectroidKrs.qB
  have hge := finSum_ge_single (f := fun j : Fin s => if j = b then 0 else N.p (ElectroidKrs.inB j) v)
    (fun j => by by_cases hj : j = b <;> simp [hj, Lean.Grind.Preorder.le_refl, N.p_nonneg]) b'
  simpa [hne] using hge

/-- Independent-pair disjointness of `WratioKrs` for ALL `r, s ≥ 1` at `α * β ≥ 1`. -/
theorem WratioKrs_indep_disjoint {r s n : Nat} (N : ElectroidKrs.BipartiteTerminalNetwork K r s n)
    {α β : K} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ α * β)
    {a1 a2 : Fin r} {b1 b2 : Fin s} (ha : a1 ≠ a2) (hb : b1 ≠ b2) (v : Fin n) :
    ¬ (WratioKrs N α β a1 b1 v ∧ WratioKrs N α β a2 b2 v) := by
  rintro ⟨h1, h2⟩
  have hnotU_term : ∀ (a : Fin r) (b : Fin s) (t : Fin (r + s)),
      t ≠ ElectroidKrs.inA a → t ≠ ElectroidKrs.inB b →
      ¬ ElectroidKrs.Usharp N α β a b (N.T t) := by
    intro a b t hta htb ⟨hU1, _⟩
    have hpb0 : N.p (ElectroidKrs.inB b) (N.T t) = 0 := by rw [N.p_term]; simp [htb.symm]
    rw [hpb0] at hU1
    have hnn := mul_nonneg (by grind : 0 ≤ α) (krs_qA_nonneg N a (N.T t))
    grind
  rcases h1 with rfl | rfl | ⟨h1_b, h1_a⟩
  · rcases h2 with heq | heq | hU2
    · exact ha (ElectroidKrs.inA_inj (N.T_inj _ _ heq))
    · exact ElectroidKrs.inA_ne_inB a1 b2 (N.T_inj _ _ heq)
    · exact hnotU_term a2 b2 (ElectroidKrs.inA a1)
        (fun h => ha (ElectroidKrs.inA_inj h)) (ElectroidKrs.inA_ne_inB a1 b2) hU2
  · rcases h2 with heq | heq | hU2
    · exact (ElectroidKrs.inA_ne_inB a2 b1).symm (N.T_inj _ _ heq)
    · exact hb (ElectroidKrs.inB_inj (N.T_inj _ _ heq))
    · exact hnotU_term a2 b2 (ElectroidKrs.inB b1)
        (ElectroidKrs.inA_ne_inB a2 b1).symm (fun h => hb (ElectroidKrs.inB_inj h)) hU2
  · rcases h2 with rfl | rfl | ⟨h2_b, _⟩
    · exact hnotU_term a1 b1 (ElectroidKrs.inA a2)
        (fun h => ha (ElectroidKrs.inA_inj h).symm) (ElectroidKrs.inA_ne_inB a2 b1) ⟨h1_b, h1_a⟩
    · exact hnotU_term a1 b1 (ElectroidKrs.inB b2)
        (ElectroidKrs.inA_ne_inB a1 b2).symm (fun h => hb (ElectroidKrs.inB_inj h).symm) ⟨h1_b, h1_a⟩
    · have hle1 : N.p (ElectroidKrs.inB b2) v ≤ ElectroidKrs.qB N b1 v :=
        krs_p_le_qB N (Ne.symm hb) v
      have hle2 : N.p (ElectroidKrs.inA a1) v ≤ ElectroidKrs.qA N a2 v :=
        krs_p_le_qA N ha v
      have ht1 : β * N.p (ElectroidKrs.inB b2) v < N.p (ElectroidKrs.inA a1) v :=
        Lean.Grind.Preorder.lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle1 (by grind)) h1_a
      have ht2 : α * N.p (ElectroidKrs.inA a1) v < N.p (ElectroidKrs.inB b2) v :=
        Lean.Grind.Preorder.lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle2 (by grind)) h2_b
      have ht3 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left ht2 hβ
      have ht4 : (α * β) * N.p (ElectroidKrs.inA a1) v < N.p (ElectroidKrs.inA a1) v := by
        have heq : β * (α * N.p (ElectroidKrs.inA a1) v) = (α * β) * N.p (ElectroidKrs.inA a1) v := by grind
        rw [heq] at ht3
        exact Lean.Grind.Preorder.lt_trans ht3 ht1
      have hpa_pos : 0 < N.p (ElectroidKrs.inA a1) v :=
        Lean.Grind.Preorder.lt_of_le_of_lt (mul_nonneg (by grind) (N.p_nonneg _ _)) ht1
      have ht5 : 1 * N.p (ElectroidKrs.inA a1) v ≤ (α * β) * N.p (ElectroidKrs.inA a1) v :=
        mul_le_mul_of_nonneg_right hαβ (by grind)
      grind

theorem krs_ratio_separation_or_indep_paths {r s n : Nat}
    (N : ElectroidKrs.BipartiteTerminalNetwork K r s n)
    {α β : K} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ α * β) :
    Nonempty (IndepDisjointPaths N.G N.T) ∨
      ∃ (a : Fin r) (b : Fin s),
        ¬ N.G.ReachableIn (WratioKrs N α β a b)
          (N.T (ElectroidKrs.inA a)) (N.T (ElectroidKrs.inB b)) := by
  by_cases hall : ∀ (a : Fin r) (b : Fin s),
      N.G.ReachableIn (WratioKrs N α β a b)
        (N.T (ElectroidKrs.inA a)) (N.T (ElectroidKrs.inB b))
  · left
    let chosen : Fin r → Fin s → List (Fin n) := fun a b => Classical.choose (hall a b)
    have hspec : ∀ (a : Fin r) (b : Fin s),
        N.G.IsPosPath (chosen a b) ∧ (chosen a b).head? = some (N.T (ElectroidKrs.inA a)) ∧
        (chosen a b).getLast? = some (N.T (ElectroidKrs.inB b)) ∧
        (∀ x ∈ chosen a b, WratioKrs N α β a b x) :=
      fun a b => Classical.choose_spec (hall a b)
    refine ⟨{
      path := chosen
      path_valid := fun a b => (hspec a b).1
      path_start := fun a b => (hspec a b).2.1
      path_end := fun a b => (hspec a b).2.2.1
      indep_disjoint := fun a1 b1 a2 b2 ha hb x hx1 hx2 =>
        WratioKrs_indep_disjoint N hα hβ hαβ ha hb x
          ⟨(hspec a1 b1).2.2.2 x hx1, (hspec a2 b2).2.2.2 x hx2⟩
    }⟩
  · right
    refine Classical.byContradiction fun hne => hall fun a b =>
      Classical.byContradiction fun hnr => hne ⟨a, b, hnr⟩

private theorem krs_step1_build_g {r s n : Nat}
    (N : ElectroidKrs.BipartiteTerminalNetwork K r s n)
    (ta tb : Fin (r + s)) (β : K) (hβ_nn : 0 ≤ β)
    (qBfn : Fin n → K) (hqB_nn : ∀ v, 0 ≤ qBfn v)
    (hqB_harm : ∀ v, ¬ N.IsTerm v → N.G.laplacian qBfn v = 0)
    (boundB : K)
    (hfluxB : finSum (fun u => N.G.w (N.T tb) u * qBfn u) ≤ boundB)
    (S2 : Fin n → Prop) (hS2_not_ta : ¬ S2 (N.T ta))
    (hS2_bound : ∀ v, S2 v → N.p ta v ≤ β * qBfn v) :
    ∃ g : Fin n → K,
      (∀ v, 0 ≤ g v) ∧
      g (N.T ta) = 1 ∧
      (∀ v, S2 v → g v = 0) ∧
      (∀ v, ¬ (N.IsTerm v ∨ S2 v) → N.G.laplacian g v = 0) ∧
      finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then
        N.p tb v * finSum (fun u => N.G.w v u * g u) else 0) ≤ β * boundB := by
  let Bφ : Fin n → Prop := fun v => N.IsTerm v ∨ S2 v
  let bφ : Fin n → K := fun v => if N.IsTerm v then 0 else N.p ta v
  rcases exists_harmonic_extension N.G Bφ bφ
      (fun v _ => N.hconn.hasPathTo (s := N.T ta) (Or.inl ⟨ta, rfl⟩) v) with ⟨φ, hφ_bdy, hφ_harm⟩
  have hφ_term : ∀ t : Fin (r + s), φ (N.T t) = 0 := by
    intro t
    have h := hφ_bdy (N.T t) (Or.inl ⟨t, rfl⟩)
    dsimp only [bφ] at h
    have ht : N.IsTerm (N.T t) := ⟨t, rfl⟩
    simpa [ht] using h
  have hφ_S2 : ∀ v, S2 v → ¬ N.IsTerm v → φ v = N.p ta v := by
    intro v hs2 hnt
    have h := hφ_bdy v (Or.inr hs2)
    dsimp only [bφ] at h
    simpa [hnt] using h
  have hφ_le_pa : ∀ v, φ v ≤ N.p ta v := by
    intro v
    by_cases hv : Bφ v
    · rw [hφ_bdy v hv]; dsimp only [bφ]
      by_cases ht : N.IsTerm v
      · simp only [ht, ↓reduceIte]; exact N.p_nonneg ta v
      · simp only [ht, ↓reduceIte]; exact Lean.Grind.Preorder.le_refl _
    · refine domain_comparison N.G (fun x => ¬ Bφ x) (N.p ta) φ ?_ ?_ ?_ v hv
      · intro x _
        exact N.hconn.hasPathTo (s := N.T ta) (fun h => h (Or.inl ⟨ta, rfl⟩)) x
      · intro x hx
        have hnt : ¬ N.IsTerm x := fun h => hx (Or.inl h)
        rw [N.p_harm ta x (fun t ht => hnt ⟨t, ht⟩), hφ_harm x hx]
        exact Lean.Grind.Preorder.le_refl _
      · intro x hx _
        have hb : Bφ x := Classical.byContradiction hx
        rw [hφ_bdy x hb]; dsimp only [bφ]
        by_cases ht : N.IsTerm x
        · simp only [ht, ↓reduceIte]; exact N.p_nonneg ta x
        · simp only [ht, ↓reduceIte]; exact Lean.Grind.Preorder.le_refl _
  have hφ_le_βqB : ∀ v, φ v ≤ β * qBfn v := by
    intro v
    by_cases hv : Bφ v
    · rw [hφ_bdy v hv]; dsimp only [bφ]
      by_cases ht : N.IsTerm v
      · simp only [ht, ↓reduceIte]; exact mul_nonneg hβ_nn (hqB_nn v)
      · simp only [ht, ↓reduceIte]; exact hS2_bound v (hv.resolve_left ht)
    · refine domain_comparison N.G (fun x => ¬ Bφ x) (fun x => β * qBfn x) φ ?_ ?_ ?_ v hv
      · intro x _
        exact N.hconn.hasPathTo (s := N.T ta) (fun h => h (Or.inl ⟨ta, rfl⟩)) x
      · intro x hx
        have hnt : ¬ N.IsTerm x := fun h => hx (Or.inl h)
        rw [N.G.laplacian_smul, hqB_harm x hnt, hφ_harm x hx, Lean.Grind.Semiring.mul_zero]
        exact Lean.Grind.Preorder.le_refl _
      · intro x hx _
        have hb : Bφ x := Classical.byContradiction hx
        rw [hφ_bdy x hb]; dsimp only [bφ]
        by_cases ht : N.IsTerm x
        · simp only [ht, ↓reduceIte]; exact mul_nonneg hβ_nn (hqB_nn x)
        · simp only [ht, ↓reduceIte]; exact hS2_bound x (hb.resolve_left ht)
  let g : Fin n → K := fun v => N.p ta v - φ v
  have hg_nn : ∀ v, 0 ≤ g v := fun v => by have := hφ_le_pa v; dsimp only [g]; grind
  have hg_ta : g (N.T ta) = 1 := by
    dsimp only [g]; rw [hφ_term ta, N.p_term ta ta]; simp only [↓reduceIte]; grind
  have hg_S2 : ∀ v, S2 v → g v = 0 := by
    intro v hs2; dsimp only [g]
    by_cases ht : N.IsTerm v
    · rcases ht with ⟨t, rfl⟩
      have hne : ta ≠ t := fun h => hS2_not_ta (h ▸ hs2)
      rw [hφ_term t, N.p_term ta t]; simp only [hne, ↓reduceIte]; grind
    · rw [hφ_S2 v hs2 ht]; grind
  have hg_harm : ∀ v, ¬ Bφ v → N.G.laplacian g v = 0 := by
    intro v hv
    have hnt : ¬ N.IsTerm v := fun h => hv (Or.inl h)
    dsimp only [g]
    rw [N.G.laplacian_sub, N.p_harm ta v (fun t ht => hnt ⟨t, ht⟩), hφ_harm v hv]; grind
  refine ⟨g, hg_nn, hg_ta, hg_S2, hg_harm, ?_⟩
  have hgreen := N.G.green_identity (N.p tb) φ
  have hrhs0 : finSum (fun v => φ v * N.G.laplacian (N.p tb) v) = 0 := by
    calc finSum (fun v => φ v * N.G.laplacian (N.p tb) v)
        = finSum (fun _ : Fin n => (0 : K)) := by
          apply finSum_congr; intro v
          by_cases ht : N.IsTerm v
          · rcases ht with ⟨t, rfl⟩; rw [hφ_term t, Lean.Grind.Semiring.zero_mul]
          · rw [N.p_harm tb v (fun t ht' => ht ⟨t, ht'⟩), Lean.Grind.Semiring.mul_zero]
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
      · subst htb; have ht : N.IsTerm (N.T tb) := ⟨tb, rfl⟩; simp [ht]
      · simp only [htb, ↓reduceIte]
        by_cases hcond : S2 v ∧ ¬ N.IsTerm v
        · simp [hcond]
        · simp only [hcond, ↓reduceIte]
          by_cases ht : N.IsTerm v
          · rcases ht with ⟨t, rfl⟩
            have hne : tb ≠ t := fun h => htb (congrArg N.T h.symm)
            rw [N.p_term tb t]; simp [hne, Lean.Grind.Semiring.zero_mul]
          · have hnb : ¬ Bφ v := fun hb => hb.elim ht (fun hs2 => hcond ⟨hs2, ht⟩)
            rw [hφ_harm v hnb, Lean.Grind.Semiring.mul_zero]
  rw [hlhs_split] at hgreen
  have hlap_eq : finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then
      N.p tb v * finSum (fun u => N.G.w v u * g u) else 0) =
      finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then N.p tb v * N.G.laplacian φ v else 0) := by
    apply finSum_congr; intro v
    by_cases hcond : S2 v ∧ ¬ N.IsTerm v
    · simp only [hcond]; congr 1
      have hpa0 : N.G.laplacian (N.p ta) v = 0 := N.p_harm ta v (fun t ht => hcond.2 ⟨t, ht⟩)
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
      finSum (fun u => N.G.w (N.T tb) u * (β * qBfn u)) :=
    finSum_le_finSum (fun u => mul_le_mul_of_nonneg_left (hφ_le_βqB u) (N.G.w_nonneg _ _))
  have hle2 : finSum (fun u => N.G.w (N.T tb) u * (β * qBfn u)) =
      β * finSum (fun u => N.G.w (N.T tb) u * qBfn u) := by
    rw [← finSum_mul_left]
    apply finSum_congr; intro u; grind
  have hle3 : β * finSum (fun u => N.G.w (N.T tb) u * qBfn u) ≤ β * boundB :=
    mul_le_mul_of_nonneg_left hfluxB hβ_nn
  grind

/-- **Universal $(r, s)$ Local Conductance Bound on `WratioKrs`**:
If no positive-weight path in `WratioKrs N α β a b` connects `T (inA a)` to `T (inB b)`,
then `C(inA a, inB b) ≤ α * degA a + β * degB b`. -/
theorem krs_conductance_bound_of_ratio_separated_local {r s n : Nat}
    (N : ElectroidKrs.BipartiteTerminalNetwork K r s n)
    {α β : K} (hα_nn : 0 ≤ α) (hβ_nn : 0 ≤ β) (a : Fin r) (b : Fin s)
    (hnr : ¬ N.G.ReachableIn (WratioKrs N α β a b)
      (N.T (ElectroidKrs.inA a)) (N.T (ElectroidKrs.inB b))) :
    N.conductance (ElectroidKrs.inA a) (ElectroidKrs.inB b) ≤ α * N.degA a + β * N.degB b := by
  let ta : Fin (r + s) := ElectroidKrs.inA a
  let tb : Fin (r + s) := ElectroidKrs.inB b
  let qAfn : Fin n → K := ElectroidKrs.qA N a
  let qBfn : Fin n → K := ElectroidKrs.qB N b
  have hqA_nn : ∀ v, 0 ≤ qAfn v := krs_qA_nonneg N a
  have hqB_nn : ∀ v, 0 ≤ qBfn v := krs_qB_nonneg N b
  have hqA_term_ta : qAfn (N.T ta) = 0 := by
    dsimp only [qAfn, ElectroidKrs.qA]
    calc finSum (fun i : Fin r => if i = a then 0 else N.p (ElectroidKrs.inA i) (N.T ta))
        = finSum (fun _ : Fin r => (0 : K)) := by
          apply finSum_congr; intro i
          by_cases hi : i = a
          · simp [hi]
          · simp only [hi, ↓reduceIte]; rw [N.p_term]
            have hne : ElectroidKrs.inA i ≠ ta := fun h => hi (ElectroidKrs.inA_inj h)
            simp [hne]
      _ = 0 := finSum_zero
  have hqA_harm : ∀ v, ¬ N.IsTerm v → N.G.laplacian qAfn v = 0 := by
    intro v hv
    have hneq : ∀ t, v ≠ N.T t := fun t ht => hv ⟨t, ht⟩
    unfold WeightedGraph.laplacian; dsimp only [qAfn, ElectroidKrs.qA]
    calc finSum (fun u => N.G.w v u *
            (finSum (fun i : Fin r => if i = a then 0 else N.p (ElectroidKrs.inA i) v) -
             finSum (fun i : Fin r => if i = a then 0 else N.p (ElectroidKrs.inA i) u)))
        = finSum (fun u => finSum (fun i : Fin r =>
            N.G.w v u * ((if i = a then 0 else N.p (ElectroidKrs.inA i) v) -
                         (if i = a then 0 else N.p (ElectroidKrs.inA i) u)))) := by
          apply finSum_congr; intro u; rw [← finSum_sub, ← finSum_mul_left]
      _ = finSum (fun i : Fin r => finSum (fun u =>
            N.G.w v u * ((if i = a then 0 else N.p (ElectroidKrs.inA i) v) -
                         (if i = a then 0 else N.p (ElectroidKrs.inA i) u)))) := finSum_comm _
      _ = finSum (fun _ : Fin r => (0 : K)) := by
          apply finSum_congr; intro i
          by_cases hi : i = a
          · simp only [hi, ↓reduceIte]
            calc finSum (fun u => N.G.w v u * (0 - 0))
                = finSum (fun _ : Fin n => (0 : K)) := by apply finSum_congr; intro u; grind
              _ = 0 := finSum_zero
          · simp only [hi, ↓reduceIte]; exact N.p_harm (ElectroidKrs.inA i) v hneq
      _ = 0 := finSum_zero
  have hqB_harm : ∀ v, ¬ N.IsTerm v → N.G.laplacian qBfn v = 0 := by
    intro v hv
    have hneq : ∀ t, v ≠ N.T t := fun t ht => hv ⟨t, ht⟩
    unfold WeightedGraph.laplacian; dsimp only [qBfn, ElectroidKrs.qB]
    calc finSum (fun u => N.G.w v u *
            (finSum (fun j : Fin s => if j = b then 0 else N.p (ElectroidKrs.inB j) v) -
             finSum (fun j : Fin s => if j = b then 0 else N.p (ElectroidKrs.inB j) u)))
        = finSum (fun u => finSum (fun j : Fin s =>
            N.G.w v u * ((if j = b then 0 else N.p (ElectroidKrs.inB j) v) -
                         (if j = b then 0 else N.p (ElectroidKrs.inB j) u)))) := by
          apply finSum_congr; intro u; rw [← finSum_sub, ← finSum_mul_left]
      _ = finSum (fun j : Fin s => finSum (fun u =>
            N.G.w v u * ((if j = b then 0 else N.p (ElectroidKrs.inB j) v) -
                         (if j = b then 0 else N.p (ElectroidKrs.inB j) u)))) := finSum_comm _
      _ = finSum (fun _ : Fin s => (0 : K)) := by
          apply finSum_congr; intro j
          by_cases hj : j = b
          · simp only [hj, ↓reduceIte]
            calc finSum (fun u => N.G.w v u * (0 - 0))
                = finSum (fun _ : Fin n => (0 : K)) := by apply finSum_congr; intro u; grind
              _ = 0 := finSum_zero
          · simp only [hj, ↓reduceIte]; exact N.p_harm (ElectroidKrs.inB j) v hneq
      _ = 0 := finSum_zero
  have hfluxA : finSum (fun u => N.G.w (N.T ta) u * qAfn u) ≤ N.degA a := by
    have hrewrite : finSum (fun u => N.G.w (N.T ta) u * qAfn u) = N.degA a := by
      dsimp only [qAfn, ElectroidKrs.qA, ElectroidKrs.BipartiteTerminalNetwork.degA]
      calc finSum (fun u => N.G.w (N.T ta) u * finSum (fun i : Fin r => if i = a then 0 else N.p (ElectroidKrs.inA i) u))
          = finSum (fun u => finSum (fun i : Fin r => N.G.w (N.T ta) u * (if i = a then 0 else N.p (ElectroidKrs.inA i) u))) := by
            apply finSum_congr; intro u; rw [← finSum_mul_left]
        _ = finSum (fun i : Fin r => finSum (fun u => N.G.w (N.T ta) u * (if i = a then 0 else N.p (ElectroidKrs.inA i) u))) :=
            finSum_comm _
        _ = finSum (fun i : Fin r => if i = a then 0 else N.conductance (ElectroidKrs.inA i) (ElectroidKrs.inA a)) := by
            apply finSum_congr; intro i
            by_cases hi : i = a
            · simp only [hi, ↓reduceIte]
              calc finSum (fun u => N.G.w (N.T ta) u * 0)
                  = finSum (fun _ : Fin n => (0 : K)) := by apply finSum_congr; intro u; grind
                _ = 0 := finSum_zero
            · simp only [hi, ↓reduceIte]; rfl
    rw [hrewrite]; exact Lean.Grind.Preorder.le_refl _
  have hfluxB : finSum (fun u => N.G.w (N.T tb) u * qBfn u) ≤ N.degB b := by
    have hrewrite : finSum (fun u => N.G.w (N.T tb) u * qBfn u) = N.degB b := by
      dsimp only [qBfn, ElectroidKrs.qB, ElectroidKrs.BipartiteTerminalNetwork.degB]
      calc finSum (fun u => N.G.w (N.T tb) u * finSum (fun j : Fin s => if j = b then 0 else N.p (ElectroidKrs.inB j) u))
          = finSum (fun u => finSum (fun j : Fin s => N.G.w (N.T tb) u * (if j = b then 0 else N.p (ElectroidKrs.inB j) u))) := by
            apply finSum_congr; intro u; rw [← finSum_mul_left]
        _ = finSum (fun j : Fin s => finSum (fun u => N.G.w (N.T tb) u * (if j = b then 0 else N.p (ElectroidKrs.inB j) u))) :=
            finSum_comm _
        _ = finSum (fun j : Fin s => if j = b then 0 else N.conductance (ElectroidKrs.inB j) (ElectroidKrs.inB b)) := by
            apply finSum_congr; intro j
            by_cases hj : j = b
            · simp only [hj, ↓reduceIte]
              calc finSum (fun u => N.G.w (N.T tb) u * 0)
                  = finSum (fun _ : Fin n => (0 : K)) := by apply finSum_congr; intro u; grind
                _ = 0 := finSum_zero
            · simp only [hj, ↓reduceIte]; rfl
    rw [hrewrite]; exact Lean.Grind.Preorder.le_refl _
  let Ua : Fin n → Prop := fun v => N.G.ReachableIn (WratioKrs N α β a b) (N.T ta) v
  let Sfull : Fin n → Prop := fun v => ¬ WratioKrs N α β a b v
  let S1 : Fin n → Prop := fun v => Sfull v ∧ N.p tb v ≤ α * qAfn v
  let S2 : Fin n → Prop := fun v => Sfull v ∧ α * qAfn v < N.p tb v
  have hUa_ta : Ua (N.T ta) := WeightedGraph.ReachableIn.refl (Or.inl rfl)
  have hUa_not_tb : ¬ Ua (N.T tb) := hnr
  have hUa_W : ∀ v, Ua v → WratioKrs N α β a b v := by
    intro v ⟨γ, _, _, hlast, hW⟩
    exact hW v (List.mem_of_getLast? hlast)
  have hUa_not_Sfull : ∀ v, Ua v → ¬ Sfull v := fun v hv hS => hS (hUa_W v hv)
  have hUa_only_ta : ∀ v, Ua v → v ≠ N.T ta → ¬ N.IsTerm v := by
    rintro v hv hne ⟨t, rfl⟩
    by_cases hsta : t = ta
    · subst hsta; exact hne rfl
    · by_cases hstb : t = tb
      · subst hstb; exact hUa_not_tb hv
      · have hW := hUa_W (N.T t) hv
        have h2 : tb ≠ t := fun h => hstb h.symm
        have hpb0 : N.p tb (N.T t) = 0 := by rw [N.p_term tb t]; simp [h2]
        rcases hW with heq | heq | ⟨hU1, _⟩
        · exact hne heq
        · exact hstb (N.T_inj _ _ heq)
        · rw [hpb0] at hU1
          have hnn := mul_nonneg hα_nn (hqA_nn (N.T t))
          grind
  have hbdy_Sfull : ∀ u v, Ua u → ¬ Ua v → 0 < N.G.w u v → Sfull v := by
    intro u v hu hnv hw hWv
    exact hnv (hu.step hw hWv)
  have hS1_bound : ∀ v, S1 v → N.p tb v ≤ α * qAfn v := fun _ h => h.2
  have hS2_bound : ∀ v, S2 v → N.p ta v ≤ β * qBfn v := by
    rintro v ⟨hS, hlt⟩
    refine Classical.byContradiction fun hnot => hS (Or.inr (Or.inr ⟨hlt, ?_⟩))
    grind
  rcases krs_step1_build_g N ta tb β hβ_nn qBfn hqB_nn hqB_harm (N.degB b) hfluxB S2
      (fun h => hUa_not_Sfull (N.T ta) hUa_ta h.1) hS2_bound with
    ⟨g, hg_nn, hg_ta, hg_S2, hg_harm, hS2_flux_le⟩
  let Bf : Fin n → Prop := fun v => ¬ (Ua v ∧ v ≠ N.T ta)
  let bf : Fin n → K := fun v => if S2 v then N.p tb v else 0
  rcases exists_harmonic_extension N.G Bf bf
      (fun v _ => N.hconn.hasPathTo (s := N.T ta) (fun h => h.2 rfl) v) with ⟨f2, hf2_bdy, hf2_harm⟩
  have hf2_ta : f2 (N.T ta) = 0 := by
    have h := hf2_bdy (N.T ta) (fun h => h.2 rfl)
    dsimp only [bf] at h
    have hns2 : ¬ S2 (N.T ta) := fun hs => hUa_not_Sfull (N.T ta) hUa_ta hs.1
    simpa [hns2] using h
  have hf2_out : ∀ v, ¬ Ua v → f2 v = if S2 v then N.p tb v else 0 :=
    fun v hnv => hf2_bdy v (fun h => hnv h.1)
  have hf2_nn : ∀ v, 0 ≤ f2 v := by
    intro v
    by_cases hv : Bf v
    · rw [hf2_bdy v hv]; dsimp only [bf]
      by_cases hs2 : S2 v
      · simp only [hs2, ↓reduceIte]; exact N.p_nonneg tb v
      · simp only [hs2, ↓reduceIte]; exact Lean.Grind.Preorder.le_refl _
    · refine domain_max_principle N.G (fun x => ¬ Bf x) f2 ?_ ?_ ?_ v hv
      · intro x _
        exact N.hconn.hasPathTo (s := N.T ta) (fun h => h (fun h' => h'.2 rfl)) x
      · intro x hx; rw [hf2_harm x hx]; exact Lean.Grind.Preorder.le_refl _
      · intro x hx _
        rw [hf2_bdy x (Classical.byContradiction hx)]; dsimp only [bf]
        by_cases hs2 : S2 x
        · simp only [hs2, ↓reduceIte]; exact N.p_nonneg tb x
        · simp only [hs2, ↓reduceIte]; exact Lean.Grind.Preorder.le_refl _
  let f1 : Fin n → K := fun v => N.p tb v - f2 v
  have hf1_le_out : ∀ v, ¬ Ua v → (∃ u, Ua u ∧ 0 < N.G.w u v) → f1 v ≤ α * qAfn v := by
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
  have hf1_le_Ua : ∀ u, Ua u → f1 u ≤ α * qAfn u := by
    intro u hu
    by_cases huta : u = N.T ta
    · subst huta
      dsimp only [f1]
      rw [N.p_term tb ta, hf2_ta, hqA_term_ta]
      have hne : tb ≠ ta := (ElectroidKrs.inA_ne_inB a b).symm
      simp only [hne, ↓reduceIte]; grind
    · refine domain_comparison N.G (fun x => Ua x ∧ x ≠ N.T ta)
        (fun x => α * qAfn x) f1 ?_ ?_ ?_ u ⟨hu, huta⟩
      · intro x _
        exact N.hconn.hasPathTo (s := N.T ta) (fun h => h.2 rfl) x
      · intro x ⟨hxU, hxne⟩
        have hnt : ¬ N.IsTerm x := hUa_only_ta x hxU hxne
        have hnb : ¬ Bf x := fun h => h ⟨hxU, hxne⟩
        dsimp only [f1]
        rw [N.G.laplacian_sub, N.p_harm tb x (fun t ht => hnt ⟨t, ht⟩), hf2_harm x hnb,
            N.G.laplacian_smul, hqA_harm x hnt]
        grind
      · intro x hxD ⟨w, ⟨hwU, _⟩, hwx⟩
        by_cases hxta : x = N.T ta
        · subst hxta
          dsimp only [f1]
          rw [N.p_term tb ta, hf2_ta, hqA_term_ta]
          have hne : tb ≠ ta := (ElectroidKrs.inA_ne_inB a b).symm
          simp only [hne, ↓reduceIte]; grind
        · exact hf1_le_out x (fun hxU => hxD ⟨hxU, hxta⟩) ⟨w, hwU, hwx⟩
  have hf1_flux_le : finSum (fun u => N.G.w (N.T ta) u * f1 u) ≤ α * N.degA a := by
    have h1 : finSum (fun u => N.G.w (N.T ta) u * f1 u) ≤
        finSum (fun u => N.G.w (N.T ta) u * (α * qAfn u)) := by
      apply finSum_le_finSum; intro u
      by_cases hw0 : N.G.w (N.T ta) u = 0
      · rw [hw0, Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.zero_mul]
        exact Lean.Grind.Preorder.le_refl _
      · have hwpos : 0 < N.G.w (N.T ta) u := by have := N.G.w_nonneg (N.T ta) u; grind
        have hle : f1 u ≤ α * qAfn u := by
          by_cases hu : Ua u
          · exact hf1_le_Ua u hu
          · exact hf1_le_out u hu ⟨N.T ta, hUa_ta, hwpos⟩
        exact mul_le_mul_of_nonneg_left hle (N.G.w_nonneg _ _)
    have h2 : finSum (fun u => N.G.w (N.T ta) u * (α * qAfn u)) =
        α * finSum (fun u => N.G.w (N.T ta) u * qAfn u) := by
      rw [← finSum_mul_left]; apply finSum_congr; intro u; grind
    have h3 : α * finSum (fun u => N.G.w (N.T ta) u * qAfn u) ≤ α * N.degA a :=
      mul_le_mul_of_nonneg_left hfluxA hα_nn
    rw [h2] at h1
    exact Lean.Grind.Preorder.le_trans h1 h3
  have hf2_flux_le : finSum (fun u => N.G.w (N.T ta) u * f2 u) ≤ β * N.degB b := by
    have hgreen := N.G.green_identity_subset Ua g f2
    have hlhs : finSum (fun u => if Ua u then g u * N.G.laplacian f2 u - f2 u * N.G.laplacian g u else 0) =
        -finSum (fun u => N.G.w (N.T ta) u * f2 u) := by
      rw [finSum_single (N.T ta)]
      · simp only [hUa_ta, ↓reduceIte, hg_ta, hf2_ta]
        have hlap : N.G.laplacian f2 (N.T ta) = -finSum (fun u => N.G.w (N.T ta) u * f2 u) := by
          unfold WeightedGraph.laplacian
          rw [← finSum_neg]
          apply finSum_congr; intro u; rw [hf2_ta]; grind
        rw [hlap]; grind
      · intro u hne
        by_cases hu : Ua u
        · simp only [hu, ↓reduceIte]
          have hnt : ¬ N.IsTerm u := hUa_only_ta u hu hne
          have hns2 : ¬ S2 u := fun hs => hUa_not_Sfull u hu hs.1
          have hnbg : ¬ (N.IsTerm u ∨ S2 u) := fun h => h.elim hnt hns2
          have hnbf : ¬ Bf u := fun h => h ⟨hu, hne⟩
          rw [hf2_harm u hnbf, hg_harm u hnbg]; grind
        · simp [hu]
    have hflux_eq : finSum (fun u => N.G.w (N.T ta) u * f2 u) =
        finSum (fun v => finSum (fun u => if Ua u ∧ ¬ Ua v then
          N.G.w u v * (g u * f2 v - f2 u * g v) else 0)) := by
      have hrhs_eq : finSum (fun u => if Ua u then finSum (fun v => if Ua v then 0 else
            N.G.w u v * (f2 u * g v - g u * f2 v)) else 0) =
          finSum (fun u => finSum (fun v => if Ua u ∧ ¬ Ua v then
            N.G.w u v * (f2 u * g v - g u * f2 v) else 0)) := by
        apply finSum_congr; intro u
        by_cases hu : Ua u
        · simp only [hu, ↓reduceIte, true_and]
          apply finSum_congr; intro v
          by_cases hv : Ua v <;> simp [hv]
        · simp only [hu, ↓reduceIte, false_and]
          exact finSum_zero.symm
      have hcomm : finSum (fun u => finSum (fun v => if Ua u ∧ ¬ Ua v then
          N.G.w u v * (f2 u * g v - g u * f2 v) else 0)) =
          -finSum (fun v => finSum (fun u => if Ua u ∧ ¬ Ua v then
            N.G.w u v * (g u * f2 v - f2 u * g v) else 0)) := by
        rw [finSum_comm, ← finSum_neg]
        apply finSum_congr; intro v; rw [← finSum_neg]
        apply finSum_congr; intro u
        by_cases huv : Ua u ∧ ¬ Ua v
        · simp only [huv]; grind
        · simp only [huv, ↓reduceIte]; grind
      rw [hlhs, hrhs_eq, hcomm] at hgreen; grind
    have hbound : finSum (fun u => N.G.w (N.T ta) u * f2 u) ≤
        finSum (fun v => if S2 v ∧ ¬ N.IsTerm v then
          N.p tb v * finSum (fun u => N.G.w v u * g u) else 0) := by
      rw [hflux_eq]
      apply finSum_le_finSum; intro v
      by_cases hcond : S2 v ∧ ¬ N.IsTerm v
      · simp only [hcond]
        have hnv : ¬ Ua v := fun hu => hUa_not_Sfull v hu hcond.1.1
        have hf2v : f2 v = N.p tb v := by rw [hf2_out v hnv]; simp [hcond.1]
        have hgv : g v = 0 := hg_S2 v hcond.1
        rw [← finSum_mul_left]
        apply finSum_le_finSum; intro u
        by_cases hu : Ua u
        · simp only [hu, hnv, hf2v, hgv]
          rw [N.G.w_symm u v]; grind
        · simp only [hu, false_and, ↓reduceIte]
          exact mul_nonneg (N.p_nonneg tb v) (mul_nonneg (N.G.w_nonneg v u) (hg_nn u))
      · simp only [hcond, ↓reduceIte]
        have hle0 : finSum (fun u => if Ua u ∧ ¬ Ua v then N.G.w u v * (g u * f2 v - f2 u * g v) else 0) ≤
            finSum (fun _ : Fin n => (0 : K)) := by
          apply finSum_le_finSum; intro u
          by_cases huv : Ua u ∧ ¬ Ua v
          · simp only [huv]
            have hf2v0 : f2 v = 0 := by
              rw [hf2_out v huv.2]
              by_cases hs2 : S2 v
              · simp only [hs2, ↓reduceIte]
                have ht : N.IsTerm v := Classical.byContradiction fun hnt => hcond ⟨hs2, hnt⟩
                rcases ht with ⟨t, rfl⟩
                have hne : tb ≠ t := by
                  intro heq; subst heq
                  exact hs2.1 (Or.inr (Or.inl rfl))
                rw [N.p_term tb t]; simp [hne]
              · simp [hs2]
            rw [hf2v0]
            have hprod : 0 ≤ f2 u * g v := mul_nonneg (hf2_nn u) (hg_nn v)
            exact mul_nonpos_of_nonneg_of_nonpos (N.G.w_nonneg u v) (by grind)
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
  rw [N.conductance_symm (ElectroidKrs.inA_ne_inB a b)]
  unfold ElectroidKrs.BipartiteTerminalNetwork.conductance
  have hdecomp : finSum (fun u => N.G.w (N.T ta) u * N.p tb u) =
      finSum (fun u => N.G.w (N.T ta) u * f1 u) +
      finSum (fun u => N.G.w (N.T ta) u * f2 u) := by
    rw [← finSum_add]
    apply finSum_congr; intro u; dsimp only [f1]; grind
  rw [hdecomp]
  grind

/-- **Universal $(r, s)$ Method A Local & Global Parametric Bound**:
For all `r, s ≥ 1` and `α, β > 0` with `1 ≤ α * β`, if `¬ Nonempty (IndepDisjointPaths N.G N.T)`,
then `∃ a b, C(inA a, inB b) ≤ α * degA a + β * degB b ≤ α * S_A + β * S_B`. -/
theorem krs_conductance_bound_c1_alpha_beta {r s n : Nat}
    (N : ElectroidKrs.BipartiteTerminalNetwork K r s n)
    (hno : ¬ Nonempty (IndepDisjointPaths N.G N.T))
    {α β : K} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ α * β) :
    ∃ (a : Fin r) (b : Fin s),
      N.conductance (ElectroidKrs.inA a) (ElectroidKrs.inB b) ≤ α * N.degA a + β * N.degB b ∧
      N.conductance (ElectroidKrs.inA a) (ElectroidKrs.inB b) ≤ α * N.S_A + β * N.S_B := by
  rcases krs_ratio_separation_or_indep_paths N hα hβ hαβ with hpaths | ⟨a, b, hnr⟩
  · exact absurd hpaths hno
  · have hloc := krs_conductance_bound_of_ratio_separated_local N (by grind) (by grind) a b hnr
    have hA := mul_le_mul_of_nonneg_left (N.degA_le_S_A a) (by grind : 0 ≤ α)
    have hB := mul_le_mul_of_nonneg_left (N.degB_le_S_B b) (by grind : 0 ≤ β)
    exact ⟨a, b, hloc, by grind⟩

/-- **Universal $(r, s)$ Method A Geometric Bound (`krs_conductance_bound_c1_geom`)**:
For all `r, s ≥ 1` over ANY ordered field `K`, if `¬ Nonempty (IndepDisjointPaths N.G N.T)`,
then `∃ a b, C(inA a, inB b) * C(inA a, inB b) ≤ 4 * S_A * S_B`. -/
theorem krs_conductance_bound_c1_geom {r s n : Nat}
    (N : ElectroidKrs.BipartiteTerminalNetwork K r s n)
    (hno : ¬ Nonempty (IndepDisjointPaths N.G N.T)) :
    ∃ (a : Fin r) (b : Fin s),
      N.conductance (ElectroidKrs.inA a) (ElectroidKrs.inB b) *
      N.conductance (ElectroidKrs.inA a) (ElectroidKrs.inB b) ≤ 4 * N.S_A * N.S_B := by
  have hrs : 0 < r * s := Nat.mul_pos N.hr N.hs
  have hdiv_lt : ∀ k : Fin (r * s), k.val / s < r := fun k =>
    Nat.div_lt_of_lt_mul (Nat.mul_comm r s ▸ k.isLt)
  let f : Fin (r * s) → K := fun k =>
    N.conductance (ElectroidKrs.inA ⟨k.val / s, hdiv_lt k⟩)
                  (ElectroidKrs.inB ⟨k.val % s, Nat.mod_lt _ N.hs⟩)
  rcases fin_exists_min (fun _ : Fin (r * s) => True) f ⟨⟨0, hrs⟩, trivial⟩ with ⟨k₀, _, hmin⟩
  let a₀ : Fin r := ⟨k₀.val / s, hdiv_lt k₀⟩
  let b₀ : Fin s := ⟨k₀.val % s, Nat.mod_lt _ N.hs⟩
  refine ⟨a₀, b₀, ?_⟩
  have hSA : 0 ≤ N.S_A :=
    Lean.Grind.Preorder.le_trans
      (finSum_nonneg fun i => by by_cases hi : i = a₀ <;> simp [hi, Lean.Grind.Preorder.le_refl, N.conductance_nonneg])
      (N.degA_le_S_A a₀)
  have hSB : 0 ≤ N.S_B :=
    Lean.Grind.Preorder.le_trans
      (finSum_nonneg fun j => by by_cases hj : j = b₀ <;> simp [hj, Lean.Grind.Preorder.le_refl, N.conductance_nonneg])
      (N.degB_le_S_B b₀)
  refine sq_le_four_mul_of_hyperbola (N.conductance_nonneg _ _) hSA hSB fun α β hα hβ hαβ => ?_
  rcases krs_conductance_bound_c1_alpha_beta N hno hα hβ hαβ with ⟨a, b, _, hle⟩
  have hklt : a.val * s + b.val < r * s := by
    calc a.val * s + b.val < a.val * s + s := Nat.add_lt_add_left b.isLt _
      _ = (a.val + 1) * s := by rw [Nat.succ_mul]
      _ ≤ r * s := Nat.mul_le_mul_right s a.isLt
  let k : Fin (r * s) := ⟨a.val * s + b.val, hklt⟩
  have hk := hmin k trivial
  have hdiv : (a.val * s + b.val) / s = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_div N.hs, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hmod : (a.val * s + b.val) % s = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have ha : (⟨k.val / s, hdiv_lt k⟩ : Fin r) = a := Fin.ext hdiv
  have hb : (⟨k.val % s, Nat.mod_lt _ N.hs⟩ : Fin s) = b := Fin.ext hmod
  dsimp only [f] at hk
  rw [ha, hb] at hk
  exact Lean.Grind.Preorder.le_trans hk hle

/-- **Universal $(r, s)$ Method A Linear `c = 1` Bound (`krs_conductance_bound_c1`)**:
For all `r, s ≥ 1` over ANY ordered field `K`, if `¬ Nonempty (IndepDisjointPaths N.G N.T)`,
then `∃ a b, C(inA a, inB b) ≤ degA a + degB b ≤ S_A + S_B`. -/
theorem krs_conductance_bound_c1 {r s n : Nat}
    (N : ElectroidKrs.BipartiteTerminalNetwork K r s n)
    (hno : ¬ Nonempty (IndepDisjointPaths N.G N.T)) :
    ∃ (a : Fin r) (b : Fin s),
      N.conductance (ElectroidKrs.inA a) (ElectroidKrs.inB b) ≤ N.degA a + N.degB b ∧
      N.conductance (ElectroidKrs.inA a) (ElectroidKrs.inB b) ≤ N.S_A + N.S_B := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  rcases krs_conductance_bound_c1_alpha_beta N hno h01 h01 (by grind) with ⟨a, b, hloc, hglob⟩
  exact ⟨a, b, by grind, by grind⟩

end MethodAKrs

/-! ### 4. Exact Extremal 1-Crossing Planarized $K_{3,3}$ Lower Bound (`R = 1/2`, `R_geo = 1`) -/

section ExtremalLowerBound

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

/-- Adjacency predicate of the 7-vertex, 11-edge planarized 1-crossing $K_{3,3}$ graph:
- `0, 1, 2` are terminals `a0, a1, a2`;
- `3, 4, 5` are terminals `b0, b1, b2`;
- `6` is the degree-4 crossing vertex `w` connected to `{0, 1, 3, 4}`;
- the 7 non-crossing bipartite edges are `(0,4), (0,5), (1,3), (1,5), (2,3), (2,4), (2,5)`. -/
def crossingAdj (u v : Fin 7) : Bool :=
  let a := u.val
  let b := v.val
  (a == 6 && (b == 0 || b == 1 || b == 3 || b == 4)) ||
  (b == 6 && (a == 0 || a == 1 || a == 3 || a == 4)) ||
  (a == 0 && (b == 4 || b == 5)) || (b == 0 && (a == 4 || a == 5)) ||
  (a == 1 && (b == 3 || b == 5)) || (b == 1 && (a == 3 || a == 5)) ||
  (a == 2 && (b == 3 || b == 4 || b == 5)) || (b == 2 && (a == 3 || a == 4 || a == 5))

/-- Hub edges incident to the degree-4 crossing vertex `6`. -/
def crossingHubAdj (u v : Fin 7) : Bool :=
  (u.val == 6 && (v.val == 0 || v.val == 1 || v.val == 3 || v.val == 4)) ||
  (v.val == 6 && (u.val == 0 || u.val == 1 || u.val == 3 || u.val == 4))

/-- Weight function for the 7-vertex, 11-edge planarized 1-crossing $K_{3,3}$ resistor network:
the 4 edges incident to crossing vertex `6` have conductance `1`, and the 7 non-crossing bipartite
edges have conductance `M`. -/
def crossingWeight (M : K) (u v : Fin 7) : K :=
  if crossingHubAdj u v then 1
  else if crossingAdj u v then M
  else 0

omit [LE K] [LT K] [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K] in
private theorem crossingWeight_symm (M : K) (u v : Fin 7) :
    crossingWeight M u v = crossingWeight M v u := by
  unfold crossingWeight crossingHubAdj crossingAdj
  rcases fin7_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin7_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem crossingWeight_nonneg {M : K} (hM : 0 ≤ M) (u v : Fin 7) :
    0 ≤ crossingWeight M u v := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  unfold crossingWeight
  by_cases h1 : crossingHubAdj u v = true
  · simp only [h1, ite_true]; grind
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : crossingAdj u v = true
    · simp only [h2, ite_true]; exact hM
    · simp only [h2, Bool.false_eq_true, ite_false]; exact Lean.Grind.Preorder.le_refl _

private theorem crossingHubAdj_imp_adj : ∀ u v : Fin 7, crossingHubAdj u v = true → crossingAdj u v = true := by
  decide

private theorem crossingWeight_pos_iff {M : K} (hM : 0 < M) (u v : Fin 7) :
    0 < crossingWeight M u v ↔ crossingAdj u v = true := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  unfold crossingWeight
  by_cases h1 : crossingHubAdj u v = true
  · have h2 := crossingHubAdj_imp_adj u v h1
    simp [h1, h2, h01]
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : crossingAdj u v = true
    · simp [h2, hM]
    · simp only [h2, Bool.false_eq_true, ite_false, iff_false]
      grind

/-- The 7-vertex, 11-edge planarized 1-crossing $K_{3,3}$ weighted graph. -/
def planarK33CrossingGraph {M : K} (hM : 0 < M) : WeightedGraph K 7 where
  w := crossingWeight M
  w_nonneg := crossingWeight_nonneg (by grind)
  w_symm := crossingWeight_symm M

private theorem planarK33CrossingGraph_connected {M : K} (hM : 0 < M) :
    (planarK33CrossingGraph hM).IsConnected := by
  have hedge : ∀ u v : Fin 7, crossingAdj u v = true →
      (planarK33CrossingGraph hM).ReachableIn (fun _ => True) u v := by
    intro u v hadj
    have hw : 0 < (planarK33CrossingGraph hM).w u v := (crossingWeight_pos_iff hM u v).mpr hadj
    exact (WeightedGraph.ReachableIn.refl trivial).step hw trivial
  have hto6 : ∀ u : Fin 7, (planarK33CrossingGraph hM).ReachableIn (fun _ => True) u 6 := by
    intro u
    rcases fin7_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hedge 0 6 (by decide)
    · exact hedge 1 6 (by decide)
    · exact (hedge 2 3 (by decide)).trans (hedge 3 6 (by decide))
    · exact hedge 3 6 (by decide)
    · exact hedge 4 6 (by decide)
    · exact (hedge 5 0 (by decide)).trans (hedge 0 6 (by decide))
    · exact WeightedGraph.ReachableIn.refl trivial
  intro u v
  exact (hto6 u).trans (hto6 v).symm

/-- Exact closed-form harmonic basis `p : Fin 6 → Fin 7 → K` for `planarK33CrossingGraph`:
`p t 6 = 1/4` for the 4 neighbors `t ∈ {0, 1, 3, 4}` of the crossing vertex `6`, and
`p t 6 = 0` for `t ∈ {2, 5}`. -/
def planarK33CrossingPot (t : Fin 6) (v : Fin 7) : K :=
  if v.val < 6 then
    if t.val == v.val then 1 else 0
  else
    if t.val == 0 || t.val == 1 || t.val == 3 || t.val == 4 then (1 : K) / 4 else 0

/-- The 7-vertex, 11-edge planarized 1-crossing $K_{3,3}$ 6-terminal resistor network. -/
def planarK33CrossingNet {M : K} (hM : 0 < M) : SixTerminalNetwork K 7 where
  G := planarK33CrossingGraph hM
  hconn := planarK33CrossingGraph_connected hM
  T := fun s => ⟨s.val, by omega⟩
  T_inj := fun _ _ h => Fin.ext (congrArg (fun x : Fin 7 => x.val) h)
  p := planarK33CrossingPot
  p_term := fun t s => by
    unfold planarK33CrossingPot
    have hs : s.val < 6 := s.isLt
    simp only [hs, ↓reduceIte]
    by_cases hts : t = s
    · subst hts; simp
    · have hne : t.val ≠ s.val := fun h => hts (Fin.ext h)
      simp [hts, hne]
  p_harm := fun t v hnt => by
    have hv6 : v = 6 := by
      rcases fin7_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl (hnt 0)
      · exact absurd rfl (hnt 1)
      · exact absurd rfl (hnt 2)
      · exact absurd rfl (hnt 3)
      · exact absurd rfl (hnt 4)
      · exact absurd rfl (hnt 5)
      · rfl
    subst hv6
    unfold WeightedGraph.laplacian
    rw [finSum7_eq]
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have h4ne : (4 : K) ≠ 0 := by grind
    have hw60 : (planarK33CrossingGraph hM).w 6 0 = 1 := rfl
    have hw61 : (planarK33CrossingGraph hM).w 6 1 = 1 := rfl
    have hw62 : (planarK33CrossingGraph hM).w 6 2 = 0 := rfl
    have hw63 : (planarK33CrossingGraph hM).w 6 3 = 1 := rfl
    have hw64 : (planarK33CrossingGraph hM).w 6 4 = 1 := rfl
    have hw65 : (planarK33CrossingGraph hM).w 6 5 = 0 := rfl
    have hw66 : (planarK33CrossingGraph hM).w 6 6 = 0 := rfl
    rw [hw60, hw61, hw62, hw63, hw64, hw65, hw66]
    match t with
    | ⟨0, _⟩ =>
      change 1 * ((1 : K) / 4 - 1) + 1 * ((1 : K) / 4 - 0) + 0 * ((1 : K) / 4 - 0) +
             1 * ((1 : K) / 4 - 0) + 1 * ((1 : K) / 4 - 0) + 0 * ((1 : K) / 4 - 0) +
             0 * ((1 : K) / 4 - (1 : K) / 4) = 0
      grind
    | ⟨1, _⟩ =>
      change 1 * ((1 : K) / 4 - 0) + 1 * ((1 : K) / 4 - 1) + 0 * ((1 : K) / 4 - 0) +
             1 * ((1 : K) / 4 - 0) + 1 * ((1 : K) / 4 - 0) + 0 * ((1 : K) / 4 - 0) +
             0 * ((1 : K) / 4 - (1 : K) / 4) = 0
      grind
    | ⟨2, _⟩ =>
      change 1 * ((0 : K) - 0) + 1 * ((0 : K) - 0) + 0 * ((0 : K) - 1) +
             1 * ((0 : K) - 0) + 1 * ((0 : K) - 0) + 0 * ((0 : K) - 0) +
             0 * ((0 : K) - 0) = 0
      grind
    | ⟨3, _⟩ =>
      change 1 * ((1 : K) / 4 - 0) + 1 * ((1 : K) / 4 - 0) + 0 * ((1 : K) / 4 - 0) +
             1 * ((1 : K) / 4 - 1) + 1 * ((1 : K) / 4 - 0) + 0 * ((1 : K) / 4 - 0) +
             0 * ((1 : K) / 4 - (1 : K) / 4) = 0
      grind
    | ⟨4, _⟩ =>
      change 1 * ((1 : K) / 4 - 0) + 1 * ((1 : K) / 4 - 0) + 0 * ((1 : K) / 4 - 0) +
             1 * ((1 : K) / 4 - 0) + 1 * ((1 : K) / 4 - 1) + 0 * ((1 : K) / 4 - 0) +
             0 * ((1 : K) / 4 - (1 : K) / 4) = 0
      grind
    | ⟨5, _⟩ =>
      change 1 * ((0 : K) - 0) + 1 * ((0 : K) - 0) + 0 * ((0 : K) - 0) +
             1 * ((0 : K) - 0) + 1 * ((0 : K) - 0) + 0 * ((0 : K) - 1) +
             0 * ((0 : K) - 0) = 0
      grind

/-- **1-Crossing Planarized $K_{3,3}$ Has No 9 Independent-Pair-Disjoint Paths**:
Every path from `a0 = 0` to `b0 = 3` avoiding `{1, 2, 4, 5}` must visit `6`, and every path
from `a1 = 1` to `b1 = 4` avoiding `{0, 2, 3, 5}` must also visit `6` — contradicting
disjointness of the independent pair `(0, 0)` and `(1, 1)`. -/
theorem planar_k33_crossing_no_nine_indep_paths {M : K} (hM : 0 < M) :
    ¬ Nonempty (NineIndepDisjointPaths (planarK33CrossingNet hM).G (planarK33CrossingNet hM).T) := by
  rintro ⟨P⟩
  have hmem_head : ∀ a b : Fin 3, (planarK33CrossingNet hM).T (inA a) ∈ P.path a b := by
    intro a b
    have hh := P.path_start a b
    cases hγ : P.path a b with
    | nil => rw [hγ] at hh; simp at hh
    | cons x xs => rw [hγ] at hh; simp at hh; subst hh; exact List.mem_cons_self
  have hmem_last : ∀ a b : Fin 3, (planarK33CrossingNet hM).T (inB b) ∈ P.path a b :=
    fun a b => List.mem_of_getLast? (P.path_end a b)
  have h6_in_00 : (6 : Fin 7) ∈ P.path 0 0 := by
    have hvalid := P.path_valid 0 0
    have hhead := P.path_start 0 0
    have hlast := P.path_end 0 0
    have hnot1 : (1 : Fin 7) ∉ P.path 0 0 := fun hm =>
      P.indep_disjoint 0 0 1 1 (by decide) (by decide) 1 hm (hmem_head 1 1)
    have hnot2 : (2 : Fin 7) ∉ P.path 0 0 := fun hm =>
      P.indep_disjoint 0 0 2 1 (by decide) (by decide) 2 hm (hmem_head 2 1)
    have hnot4 : (4 : Fin 7) ∉ P.path 0 0 := fun hm =>
      P.indep_disjoint 0 0 1 1 (by decide) (by decide) 4 hm (hmem_last 1 1)
    have hnot5 : (5 : Fin 7) ∉ P.path 0 0 := fun hm =>
      P.indep_disjoint 0 0 1 2 (by decide) (by decide) 5 hm (hmem_last 1 2)
    cases hγ : P.path 0 0 with
    | nil => rw [hγ] at hhead; simp at hhead
    | cons u rest =>
      rw [hγ] at hhead hlast hvalid hnot1 hnot2 hnot4 hnot5
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have hu0 : u = 0 := hhead
      subst hu0
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        have hv : (0 : Nat) = 3 := congrArg (fun x : Fin 7 => x.val) hlast
        omega
      | cons v rest' =>
        cases hvalid with
        | cons _ _ _ hw _ =>
          have hadj : crossingAdj 0 v = true := (crossingWeight_pos_iff hM 0 v).mp hw
          rcases fin7_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
          · exact absurd (List.mem_cons_of_mem 0 List.mem_cons_self) hnot4
          · exact absurd (List.mem_cons_of_mem 0 List.mem_cons_self) hnot5
          · exact List.mem_cons_of_mem 0 List.mem_cons_self
  have h6_in_11 : (6 : Fin 7) ∈ P.path 1 1 := by
    have hvalid := P.path_valid 1 1
    have hhead := P.path_start 1 1
    have hlast := P.path_end 1 1
    have hnot0 : (0 : Fin 7) ∉ P.path 1 1 := fun hm =>
      P.indep_disjoint 1 1 0 0 (by decide) (by decide) 0 hm (hmem_head 0 0)
    have hnot3 : (3 : Fin 7) ∉ P.path 1 1 := fun hm =>
      P.indep_disjoint 1 1 0 0 (by decide) (by decide) 3 hm (hmem_last 0 0)
    have hnot5 : (5 : Fin 7) ∉ P.path 1 1 := fun hm =>
      P.indep_disjoint 1 1 0 2 (by decide) (by decide) 5 hm (hmem_last 0 2)
    cases hγ : P.path 1 1 with
    | nil => rw [hγ] at hhead; simp at hhead
    | cons u rest =>
      rw [hγ] at hhead hlast hvalid hnot0 hnot3 hnot5
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have hu1 : u = 1 := hhead
      subst hu1
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        have hv : (1 : Nat) = 4 := congrArg (fun x : Fin 7 => x.val) hlast
        omega
      | cons v rest' =>
        cases hvalid with
        | cons _ _ _ hw _ =>
          have hadj : crossingAdj 1 v = true := (crossingWeight_pos_iff hM 1 v).mp hw
          rcases fin7_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
          · exact absurd (List.mem_cons_of_mem 1 List.mem_cons_self) hnot3
          · exact absurd hadj (by decide)
          · exact absurd (List.mem_cons_of_mem 1 List.mem_cons_self) hnot5
          · exact List.mem_cons_of_mem 1 List.mem_cons_self
  exact P.indep_disjoint 0 0 1 1 (by decide) (by decide) 6 h6_in_00 h6_in_11

/-- Fast decidable check (140 cases) for Case 1: 6 singleton branches + 1 optional subdivision
vertex `z` forming a `K_{3,3}` minor in `crossingAdj`. -/
private def hasK33SubdivOn7 : Bool :=
  (List.finRange 7).any fun z =>
  (List.finRange 7).any fun a0 =>
  (List.finRange 7).any fun a1 =>
  (List.finRange 7).any fun a2 =>
    if a0.val < a1.val && a1.val < a2.val && a0 != z && a1 != z && a2 != z then
      let bs := (List.finRange 7).filter (fun x => x != z && x != a0 && x != a1 && x != a2)
      let missing :=
        ([a0, a1, a2].flatMap fun a => bs.map fun b => (a, b)).filter (fun p => !crossingAdj p.1 p.2)
      match missing with
      | [] => true
      | [(u, v)] => crossingAdj u z && crossingAdj z v
      | _ => false
    else false

/-- Fast decidable check (220 cases) for Case 2: 1 branch of size 2 `{u, z}` (with edge `u-z`)
and 5 singleton branches forming a `K_{3,3}` minor in `crossingAdj`. -/
private def hasK33ContractOn7 : Bool :=
  (List.finRange 7).any fun z =>
  (List.finRange 7).any fun u =>
    if u != z && crossingAdj u z then
      (List.finRange 7).any fun a1 =>
      (List.finRange 7).any fun a2 =>
        if a1.val < a2.val && a1 != z && a1 != u && a2 != z && a2 != u then
          let bs := (List.finRange 7).filter (fun x => x != z && x != u && x != a1 && x != a2)
          bs.all fun b =>
            (crossingAdj u b || crossingAdj z b) && crossingAdj a1 b && crossingAdj a2 b
        else false
    else false

private theorem hasK33SubdivOn7_false : hasK33SubdivOn7 = false := by decide
private theorem hasK33ContractOn7_false : hasK33ContractOn7 = false := by decide

private theorem mem_finRange7 : ∀ x : Fin 7, x ∈ List.finRange 7 := by decide
private theorem mem_finRange6 : ∀ x : Fin 6, x ∈ List.finRange 6 := by decide
private theorem nodup_finRange7 : (List.finRange 7).Nodup := by decide

private theorem list_nodup_subset_length {α : Type _} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    have hnd' := List.nodup_cons.mp hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := list_nodup_subset_length hnd'.2 hsub'
    have hlen : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_map_pair (a : Fin 7) :
    ∀ {bs : List (Fin 7)}, bs.Nodup → (bs.map fun b => (a, b)).Nodup
  | [], _ => List.nodup_nil
  | b :: rest, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_pair a hnd'.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b', hb', heq⟩
    exact hnd'.1 ((Prod.mk.inj heq).2 ▸ hb')

/-- Sort 3 distinct `Fin 7` values in strictly ascending order while preserving membership. -/
private theorem sort3_fin7 (x y z : Fin 7) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a0 a1 a2 : Fin 7, a0.val < a1.val ∧ a1.val < a2.val ∧
      (∀ w, w ∈ ([a0, a1, a2] : List (Fin 7)) ↔ w = x ∨ w = y ∨ w = z) := by
  have hne : ∀ u v : Fin 7, u ≠ v → u.val < v.val ∨ v.val < u.val := by
    intro u v h; have : u.val ≠ v.val := fun hv => h (Fin.ext hv); omega
  rcases hne x y hxy with hxy' | hyx'
  · rcases hne y z hyz with hyz' | hzy'
    · exact ⟨x, y, z, hxy', hyz', fun w => by simp⟩
    · rcases hne x z hxz with hxz' | hzx'
      · exact ⟨x, z, y, hxz', hzy', fun w => by simp; grind⟩
      · exact ⟨z, x, y, hzx', hxy', fun w => by simp; grind⟩
  · rcases hne x z hxz with hxz' | hzx'
    · exact ⟨y, x, z, hyx', hxz', fun w => by simp; grind⟩
    · rcases hne y z hyz with hyz' | hzy'
      · exact ⟨y, z, x, hyz', hzx', fun w => by simp; grind⟩
      · exact ⟨z, y, x, hzy', hyx', fun w => by simp; grind⟩

/-- **1-Crossing Planarized $K_{3,3}$ is $K_{3,3}$-Minor-Free (`planar_k33_crossing_k33_minor_free`)**:
Machine-checked directly from `K33Minor` with 0 `sorry`s! -/
theorem planar_k33_crossing_k33_minor_free {M : K} (hM : 0 < M) :
    ¬ Nonempty (K33Minor (planarK33CrossingNet hM).G) := by
  rintro ⟨m⟩
  let rep : Fin 6 → Fin 7 := fun t => Classical.choose (m.branch_nonempty t)
  have hrep : ∀ t : Fin 6, m.branch t (rep t) := fun t => Classical.choose_spec (m.branch_nonempty t)
  have hrep_inj : ∀ t s : Fin 6, rep t = rep s → t = s := by
    intro t s h
    exact Classical.byContradiction fun hne => m.branch_disjoint t s hne (rep t) ⟨hrep t, h ▸ hrep s⟩
  have hr : ∀ i j : Fin 6, i ≠ j → rep i ≠ rep j := fun i j hij h => hij (hrep_inj i j h)
  have hex_z : ∃ z : Fin 7, ∀ t : Fin 6, z ≠ rep t := by
    refine Classical.byContradiction fun hall => ?_
    have hsurj : ∀ z : Fin 7, ∃ t : Fin 6, z = rep t := fun z =>
      Classical.byContradiction fun hne => hall ⟨z, fun t h => hne ⟨t, h⟩⟩
    let inv : Fin 7 → Fin 6 := fun z => Classical.choose (hsurj z)
    have hinv : ∀ z : Fin 7, z = rep (inv z) := fun z => Classical.choose_spec (hsurj z)
    have hinv_inj : ∀ x y : Fin 7, inv x = inv y → x = y := by
      intro x y h; rw [hinv x, hinv y, h]
    have hpair : ∀ x y : Fin 7, x ≠ y → inv x ≠ inv y := fun x y hxy h => hxy (hinv_inj x y h)
    have hnodup : ([inv 0, inv 1, inv 2, inv 3, inv 4, inv 5, inv 6] : List (Fin 6)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 0 3 (by decide),
              hpair 0 4 (by decide), hpair 0 5 (by decide), hpair 0 6 (by decide)⟩,
             ⟨hpair 1 2 (by decide), hpair 1 3 (by decide), hpair 1 4 (by decide),
              hpair 1 5 (by decide), hpair 1 6 (by decide)⟩,
             ⟨hpair 2 3 (by decide), hpair 2 4 (by decide), hpair 2 5 (by decide),
              hpair 2 6 (by decide)⟩,
             ⟨hpair 3 4 (by decide), hpair 3 5 (by decide), hpair 3 6 (by decide)⟩,
             ⟨hpair 4 5 (by decide), hpair 4 6 (by decide)⟩,
             hpair 5 6 (by decide)⟩
    have hsub : ∀ x ∈ ([inv 0, inv 1, inv 2, inv 3, inv 4, inv 5, inv 6] : List (Fin 6)), x ∈ List.finRange 6 :=
      fun x _ => mem_finRange6 x
    have hlen := list_nodup_subset_length hnodup hsub
    simp at hlen
  rcases hex_z with ⟨z, hz_ne⟩
  have hcover : ∀ x : Fin 7, x = z ∨ ∃ t : Fin 6, x = rep t := by
    intro x
    by_cases hxz : x = z
    · exact Or.inl hxz
    · right
      refine Classical.byContradiction fun hnone => ?_
      have hsub : ∀ t ∈ ([rep 0, rep 1, rep 2, rep 3, rep 4, rep 5, z, x] : List (Fin 7)), t ∈ List.finRange 7 :=
        fun t _ => mem_finRange7 t
      have hnodup : ([rep 0, rep 1, rep 2, rep 3, rep 4, rep 5, z, x] : List (Fin 7)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        have hzr : ∀ i : Fin 6, rep i ≠ z := fun i h => hz_ne i h.symm
        have hxr : ∀ i : Fin 6, rep i ≠ x := fun i h => hnone ⟨i, h.symm⟩
        exact ⟨⟨hr 0 1 (by decide), hr 0 2 (by decide), hr 0 3 (by decide), hr 0 4 (by decide),
                hr 0 5 (by decide), hzr 0, hxr 0⟩,
               ⟨hr 1 2 (by decide), hr 1 3 (by decide), hr 1 4 (by decide), hr 1 5 (by decide),
                hzr 1, hxr 1⟩,
               ⟨hr 2 3 (by decide), hr 2 4 (by decide), hr 2 5 (by decide), hzr 2, hxr 2⟩,
               ⟨hr 3 4 (by decide), hr 3 5 (by decide), hzr 3, hxr 3⟩,
               ⟨hr 4 5 (by decide), hzr 4, hxr 4⟩,
               ⟨hzr 5, hxr 5⟩,
               Ne.symm hxz⟩
      have hlen := list_nodup_subset_length hnodup hsub
      simp at hlen
  have hbranch_mem : ∀ t : Fin 6, ∀ x : Fin 7, m.branch t x → x = rep t ∨ x = z := by
    intro t x hx
    rcases hcover x with rfl | ⟨s, rfl⟩
    · exact Or.inr rfl
    · by_cases hts : t = s
      · subst hts; exact Or.inl rfl
      · exact absurd ⟨hx, hrep s⟩ (m.branch_disjoint t s hts (rep s))
  have hadj_symm : ∀ x y : Fin 7, crossingAdj x y = crossingAdj y x := by decide
  by_cases hz_branch : ∃ idx : Fin 6, m.branch idx z
  · -- Case 2: `z` belongs to `m.branch idx` → contradicts `hasK33ContractOn7_false`
    rcases hz_branch with ⟨idx, hbz⟩
    have hadj_rz : crossingAdj (rep idx) z = true := by
      rcases m.branch_connected idx (rep idx) z (hrep idx) hbz with ⟨γ, hp, hhead, hlast, hmem⟩
      have hstep : ∀ {l : List (Fin 7)}, (planarK33CrossingNet hM).G.IsPosPath l →
          l.head? = some (rep idx) → l.getLast? = some z →
          (∀ x ∈ l, x = rep idx ∨ x = z) → crossingAdj (rep idx) z = true := by
        intro l
        induction l with
        | nil => intro _ hh; simp at hh
        | cons a rest ih =>
          intro hp' hh hl hm
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          cases rest with
          | nil => simp at hl; exact absurd hl.symm (hz_ne idx)
          | cons b rest' =>
            cases hp' with
            | cons _ _ _ hw hp'' =>
              rcases hm b (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
              · exact ih hp'' rfl (by simpa using hl)
                  (fun x hx => hm x (List.mem_cons_of_mem _ hx))
              · exact (crossingWeight_pos_iff hM _ _).mp hw
      exact hstep hp hhead hlast (fun x hx => hbranch_mem idx x (hmem x hx))
    -- Every `(ia, ib)` path is a single edge between `m.branch (inA ia)` and `m.branch (inB ib)`
    have hedge_ab : ∀ (ia ib : Fin 3),
        ∃ x y : Fin 7, m.branch (inA ia) x ∧ m.branch (inB ib) y ∧ crossingAdj x y = true := by
      intro ia ib
      have hpath := m.path_valid ia ib
      have hlen := m.path_length ia ib
      rcases m.path_start ia ib with ⟨u, hhead, hbu⟩
      rcases m.path_end ia ib with ⟨v, hlast, hbv⟩
      have hno_int : internalVertices (m.path ia ib) = [] := by
        cases hli : internalVertices (m.path ia ib) with
        | nil => rfl
        | cons w ws =>
          have hw_in : w ∈ internalVertices (m.path ia ib) := by rw [hli]; exact List.mem_cons_self
          rcases hcover w with hwz | ⟨t, hwt⟩
          · rw [hwz] at hw_in; exact absurd hbz (m.path_internal_outside_branch ia ib z hw_in idx)
          · rw [hwt] at hw_in; exact absurd (hrep t) (m.path_internal_outside_branch ia ib (rep t) hw_in t)
      cases hγ : m.path ia ib with
      | nil => rw [hγ] at hlen; simp at hlen
      | cons a rest =>
        cases rest with
        | nil => rw [hγ] at hlen; simp at hlen
        | cons b rest' =>
          cases rest' with
          | nil =>
            rw [hγ] at hhead hlast hpath
            simp only [List.head?_cons, Option.some.injEq] at hhead
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
            subst hhead; subst hlast
            cases hpath with
            | cons _ _ _ hw _ => exact ⟨a, b, hbu, hbv, (crossingWeight_pos_iff hM a b).mp hw⟩
          | cons c rest'' =>
            rw [hγ] at hno_int; simp [internalVertices] at hno_int
    -- Directly check the two cases `idx = inA ia` vs `idx = inB ib`!
    have hedge_pair : ∀ (ia ib : Fin 3),
        (crossingAdj (rep (inA ia)) (rep (inB ib)) = true) ∨
        (inA ia = idx ∧ crossingAdj z (rep (inB ib)) = true) ∨
        (inB ib = idx ∧ crossingAdj (rep (inA ia)) z = true) := by
      intro ia ib
      rcases hedge_ab ia ib with ⟨x, y, hx, hy, hadj⟩
      rcases hbranch_mem (inA ia) x hx with hxr | hxz
      · rw [hxr] at hadj
        rcases hbranch_mem (inB ib) y hy with hyr | hyz
        · rw [hyr] at hadj; exact Or.inl hadj
        · rw [hyz] at hy hadj
          have heq : inB ib = idx := Classical.byContradiction fun hne =>
            m.branch_disjoint (inB ib) idx hne z ⟨hy, hbz⟩
          exact Or.inr (Or.inr ⟨heq, hadj⟩)
      · rw [hxz] at hx hadj
        have heq : inA ia = idx := Classical.byContradiction fun hne =>
          m.branch_disjoint (inA ia) idx hne z ⟨hx, hbz⟩
        rcases hbranch_mem (inB ib) y hy with hyr | hyz
        · rw [hyr] at hadj; exact Or.inr (Or.inl ⟨heq, hadj⟩)
        · rw [hyz] at hy
          exact absurd ⟨hx, hy⟩ (m.branch_disjoint (inA ia) (inB ib) (inA_ne_inB ia ib) z)
    have hidx_cases : (∃ ia : Fin 3, idx = inA ia) ∨ (∃ ib : Fin 3, idx = inB ib) := by
      match idx with
      | ⟨0, _⟩ => exact Or.inl ⟨0, rfl⟩
      | ⟨1, _⟩ => exact Or.inl ⟨1, rfl⟩
      | ⟨2, _⟩ => exact Or.inl ⟨2, rfl⟩
      | ⟨3, _⟩ => exact Or.inr ⟨0, rfl⟩
      | ⟨4, _⟩ => exact Or.inr ⟨1, rfl⟩
      | ⟨5, _⟩ => exact Or.inr ⟨2, rfl⟩
    have htrue : hasK33ContractOn7 = true := by
      unfold hasK33ContractOn7
      rw [List.any_eq_true]; refine ⟨z, mem_finRange7 z, ?_⟩
      rw [List.any_eq_true]; refine ⟨rep idx, mem_finRange7 _, ?_⟩
      have hne_uz : (rep idx != z) = true := by simp [Ne.symm (hz_ne idx)]
      simp only [hne_uz, hadj_rz, Bool.and_self, ↓reduceIte]
      have hfin6_ab : ∀ t : Fin 6, (∃ ia : Fin 3, t = inA ia) ∨ (∃ ib : Fin 3, t = inB ib) := by
        intro t
        match t with
        | ⟨0, _⟩ => exact Or.inl ⟨0, rfl⟩
        | ⟨1, _⟩ => exact Or.inl ⟨1, rfl⟩
        | ⟨2, _⟩ => exact Or.inl ⟨2, rfl⟩
        | ⟨3, _⟩ => exact Or.inr ⟨0, rfl⟩
        | ⟨4, _⟩ => exact Or.inr ⟨1, rfl⟩
        | ⟨5, _⟩ => exact Or.inr ⟨2, rfl⟩
      rcases hidx_cases with ⟨ia0, rfl⟩ | ⟨ib0, rfl⟩
      · -- `idx = inA ia0`: pick the other 2 elements `ia1, ia2` of `Fin 3`
        have hex2 : ∃ ia1 ia2 : Fin 3, ia1 ≠ ia0 ∧ ia2 ≠ ia0 ∧ ia1 ≠ ia2 ∧
            ∀ ia : Fin 3, ia = ia0 ∨ ia = ia1 ∨ ia = ia2 := by
          rcases fin3_cases ia0 with rfl | rfl | rfl
          · exact ⟨1, 2, by decide, by decide, by decide, fun ia => by rcases fin3_cases ia with rfl | rfl | rfl <;> simp⟩
          · exact ⟨0, 2, by decide, by decide, by decide, fun ia => by rcases fin3_cases ia with rfl | rfl | rfl <;> simp⟩
          · exact ⟨0, 1, by decide, by decide, by decide, fun ia => by rcases fin3_cases ia with rfl | rfl | rfl <;> simp⟩
        rcases hex2 with ⟨ia1, ia2, h10, h20, h12, hfinA⟩
        have hne12 : (rep (inA ia1)).val ≠ (rep (inA ia2)).val := fun h =>
          hr (inA ia1) (inA ia2) (fun h' => h12 (inA_inj h')) (Fin.ext h)
        let a1 := if (rep (inA ia1)).val < (rep (inA ia2)).val then rep (inA ia1) else rep (inA ia2)
        let a2 := if (rep (inA ia1)).val < (rep (inA ia2)).val then rep (inA ia2) else rep (inA ia1)
        rw [List.any_eq_true]; refine ⟨a1, mem_finRange7 a1, ?_⟩
        rw [List.any_eq_true]; refine ⟨a2, mem_finRange7 a2, ?_⟩
        have ha_lt : a1.val < a2.val := by
          dsimp only [a1, a2]; by_cases h : (rep (inA ia1)).val < (rep (inA ia2)).val
          · simp [h]
          · simp [h]; omega
        have ha1z : a1 ≠ z := by
          dsimp only [a1]; by_cases h : (rep (inA ia1)).val < (rep (inA ia2)).val <;>
          simp [h, (hz_ne _).symm]
        have ha2z : a2 ≠ z := by
          dsimp only [a2]; by_cases h : (rep (inA ia1)).val < (rep (inA ia2)).val <;>
          simp [h, (hz_ne _).symm]
        have ha1u : a1 ≠ rep (inA ia0) := by
          dsimp only [a1]; by_cases h : (rep (inA ia1)).val < (rep (inA ia2)).val
          · simp only [h, ↓reduceIte]; exact hr _ _ (fun h' => h10 (inA_inj h'))
          · simp only [h, ↓reduceIte]; exact hr _ _ (fun h' => h20 (inA_inj h'))
        have ha2u : a2 ≠ rep (inA ia0) := by
          dsimp only [a2]; by_cases h : (rep (inA ia1)).val < (rep (inA ia2)).val
          · simp only [h, ↓reduceIte]; exact hr _ _ (fun h' => h20 (inA_inj h'))
          · simp only [h, ↓reduceIte]; exact hr _ _ (fun h' => h10 (inA_inj h'))
        have hcond : (decide (a1.val < a2.val) && (a1 != z) && (a1 != rep (inA ia0)) &&
            (a2 != z) && (a2 != rep (inA ia0))) = true := by
          simp [ha_lt, ha1z, ha1u, ha2z, ha2u]
        simp only [hcond, ↓reduceIte]
        rw [List.all_eq_true]; intro b hb
        simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hb
        rcases hb with ⟨_, ⟨⟨⟨hbz, hbu⟩, hba1⟩, hba2⟩⟩
        rcases hcover b with hbz' | ⟨t, rfl⟩
        · exact absurd hbz' hbz
        · have htB : ∃ ib : Fin 3, t = inB ib := by
            rcases hfin6_ab t with ⟨ia, rfl⟩ | ⟨ib, rfl⟩
            · exfalso
              rcases hfinA ia with hia | hia | hia
              · rw [hia] at hbu; exact hbu rfl
              · rw [hia] at hba1 hba2; dsimp only [a1, a2] at hba1 hba2
                by_cases hlt : (rep (inA ia1)).val < (rep (inA ia2)).val
                · simp [hlt] at hba1
                · simp [hlt] at hba2
              · rw [hia] at hba1 hba2; dsimp only [a1, a2] at hba1 hba2
                by_cases hlt : (rep (inA ia1)).val < (rep (inA ia2)).val
                · simp [hlt] at hba2
                · simp [hlt] at hba1
            · exact ⟨ib, rfl⟩
          rcases htB with ⟨ib, rfl⟩
          have h0 : crossingAdj (rep (inA ia0)) (rep (inB ib)) = true ∨
              crossingAdj z (rep (inB ib)) = true := by
            rcases hedge_pair ia0 ib with h | ⟨_, h⟩ | ⟨heq, _⟩
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd heq (inA_ne_inB ia0 ib).symm
          have h1 : crossingAdj (rep (inA ia1)) (rep (inB ib)) = true := by
            rcases hedge_pair ia1 ib with h | ⟨heq, _⟩ | ⟨heq, _⟩
            · exact h
            · exact absurd (inA_inj heq) h10
            · exact absurd heq (inA_ne_inB ia0 ib).symm
          have h2 : crossingAdj (rep (inA ia2)) (rep (inB ib)) = true := by
            rcases hedge_pair ia2 ib with h | ⟨heq, _⟩ | ⟨heq, _⟩
            · exact h
            · exact absurd (inA_inj heq) h20
            · exact absurd heq (inA_ne_inB ia0 ib).symm
          dsimp only [a1, a2]
          by_cases hlt : (rep (inA ia1)).val < (rep (inA ia2)).val
          · simp only [hlt, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true]
            exact ⟨⟨h0, h1⟩, h2⟩
          · simp only [hlt, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true]
            exact ⟨⟨h0, h2⟩, h1⟩
      · -- `idx = inB ib0`: exact symmetric case
        have hex2 : ∃ ib1 ib2 : Fin 3, ib1 ≠ ib0 ∧ ib2 ≠ ib0 ∧ ib1 ≠ ib2 ∧
            ∀ ib : Fin 3, ib = ib0 ∨ ib = ib1 ∨ ib = ib2 := by
          rcases fin3_cases ib0 with rfl | rfl | rfl
          · exact ⟨1, 2, by decide, by decide, by decide, fun ib => by rcases fin3_cases ib with rfl | rfl | rfl <;> simp⟩
          · exact ⟨0, 2, by decide, by decide, by decide, fun ib => by rcases fin3_cases ib with rfl | rfl | rfl <;> simp⟩
          · exact ⟨0, 1, by decide, by decide, by decide, fun ib => by rcases fin3_cases ib with rfl | rfl | rfl <;> simp⟩
        rcases hex2 with ⟨ib1, ib2, h10, h20, h12, hfinB⟩
        have hne12 : (rep (inB ib1)).val ≠ (rep (inB ib2)).val := fun h =>
          hr (inB ib1) (inB ib2) (fun h' => h12 (inB_inj h')) (Fin.ext h)
        let a1 := if (rep (inB ib1)).val < (rep (inB ib2)).val then rep (inB ib1) else rep (inB ib2)
        let a2 := if (rep (inB ib1)).val < (rep (inB ib2)).val then rep (inB ib2) else rep (inB ib1)
        rw [List.any_eq_true]; refine ⟨a1, mem_finRange7 a1, ?_⟩
        rw [List.any_eq_true]; refine ⟨a2, mem_finRange7 a2, ?_⟩
        have ha_lt : a1.val < a2.val := by
          dsimp only [a1, a2]; by_cases h : (rep (inB ib1)).val < (rep (inB ib2)).val
          · simp [h]
          · simp [h]; omega
        have ha1z : a1 ≠ z := by
          dsimp only [a1]; by_cases h : (rep (inB ib1)).val < (rep (inB ib2)).val <;>
          simp [h, (hz_ne _).symm]
        have ha2z : a2 ≠ z := by
          dsimp only [a2]; by_cases h : (rep (inB ib1)).val < (rep (inB ib2)).val <;>
          simp [h, (hz_ne _).symm]
        have ha1u : a1 ≠ rep (inB ib0) := by
          dsimp only [a1]; by_cases h : (rep (inB ib1)).val < (rep (inB ib2)).val
          · simp only [h, ↓reduceIte]; exact hr _ _ (fun h' => h10 (inB_inj h'))
          · simp only [h, ↓reduceIte]; exact hr _ _ (fun h' => h20 (inB_inj h'))
        have ha2u : a2 ≠ rep (inB ib0) := by
          dsimp only [a2]; by_cases h : (rep (inB ib1)).val < (rep (inB ib2)).val
          · simp only [h, ↓reduceIte]; exact hr _ _ (fun h' => h20 (inB_inj h'))
          · simp only [h, ↓reduceIte]; exact hr _ _ (fun h' => h10 (inB_inj h'))
        have hcond : (decide (a1.val < a2.val) && (a1 != z) && (a1 != rep (inB ib0)) &&
            (a2 != z) && (a2 != rep (inB ib0))) = true := by
          simp [ha_lt, ha1z, ha1u, ha2z, ha2u]
        simp only [hcond, ↓reduceIte]
        rw [List.all_eq_true]; intro b hb
        simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hb
        rcases hb with ⟨_, ⟨⟨⟨hbz, hbu⟩, hba1⟩, hba2⟩⟩
        rcases hcover b with hbz' | ⟨t, rfl⟩
        · exact absurd hbz' hbz
        · have htA : ∃ ia : Fin 3, t = inA ia := by
            rcases hfin6_ab t with ⟨ia, rfl⟩ | ⟨ib, rfl⟩
            · exact ⟨ia, rfl⟩
            · exfalso
              rcases hfinB ib with hib | hib | hib
              · rw [hib] at hbu; exact hbu rfl
              · rw [hib] at hba1 hba2; dsimp only [a1, a2] at hba1 hba2
                by_cases hlt : (rep (inB ib1)).val < (rep (inB ib2)).val
                · simp [hlt] at hba1
                · simp [hlt] at hba2
              · rw [hib] at hba1 hba2; dsimp only [a1, a2] at hba1 hba2
                by_cases hlt : (rep (inB ib1)).val < (rep (inB ib2)).val
                · simp [hlt] at hba2
                · simp [hlt] at hba1
          rcases htA with ⟨ia, rfl⟩
          have h0 : crossingAdj (rep (inB ib0)) (rep (inA ia)) = true ∨
              crossingAdj z (rep (inA ia)) = true := by
            rcases hedge_pair ia ib0 with h | ⟨heq, _⟩ | ⟨_, h⟩
            · exact Or.inl (by rw [hadj_symm]; exact h)
            · exact absurd heq (inA_ne_inB ia ib0)
            · exact Or.inr (by rw [hadj_symm]; exact h)
          have h1 : crossingAdj (rep (inB ib1)) (rep (inA ia)) = true := by
            rcases hedge_pair ia ib1 with h | ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [hadj_symm]; exact h
            · exact absurd heq (inA_ne_inB ia ib0)
            · exact absurd (inB_inj heq) h10
          have h2 : crossingAdj (rep (inB ib2)) (rep (inA ia)) = true := by
            rcases hedge_pair ia ib2 with h | ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [hadj_symm]; exact h
            · exact absurd heq (inA_ne_inB ia ib0)
            · exact absurd (inB_inj heq) h20
          dsimp only [a1, a2]
          by_cases hlt : (rep (inB ib1)).val < (rep (inB ib2)).val
          · simp only [hlt, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true]
            exact ⟨⟨h0, h1⟩, h2⟩
          · simp only [hlt, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true]
            exact ⟨⟨h0, h2⟩, h1⟩
    rw [hasK33ContractOn7_false] at htrue
    exact absurd htrue (by decide)
  · -- Case 1: `z` is outside all 6 branches → contradicts `hasK33SubdivOn7_false`
    have hbranch_eq : ∀ t : Fin 6, ∀ x : Fin 7, m.branch t x → x = rep t := by
      intro t x hx
      rcases hbranch_mem t x hx with rfl | rfl
      · rfl
      · exact absurd ⟨t, hx⟩ hz_branch
    have hpair_edge_or_z : ∀ (ia ib : Fin 3),
        crossingAdj (rep (inA ia)) (rep (inB ib)) = true ∨
        (z ∈ internalVertices (m.path ia ib) ∧
         crossingAdj (rep (inA ia)) z = true ∧ crossingAdj z (rep (inB ib)) = true) := by
      intro ia ib
      have hpath := m.path_valid ia ib
      have hlen := m.path_length ia ib
      rcases m.path_start ia ib with ⟨u, hhead, hbu⟩
      rcases m.path_end ia ib with ⟨v, hlast, hbv⟩
      have hu : u = rep (inA ia) := hbranch_eq (inA ia) u hbu
      have hv : v = rep (inB ib) := hbranch_eq (inB ib) v hbv
      subst hu; subst hv
      have hint_z : ∀ w ∈ internalVertices (m.path ia ib), w = z := by
        intro w hw
        rcases hcover w with rfl | ⟨t, rfl⟩
        · rfl
        · exact absurd (hrep t) (m.path_internal_outside_branch ia ib (rep t) hw t)
      cases hγ : m.path ia ib with
      | nil => rw [hγ] at hlen; simp at hlen
      | cons a rest =>
        cases rest with
        | nil => rw [hγ] at hlen; simp at hlen
        | cons b rest' =>
          cases rest' with
          | nil =>
            rw [hγ] at hhead hlast hpath
            simp only [List.head?_cons, Option.some.injEq] at hhead
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
            subst hhead; subst hlast
            cases hpath with
            | cons _ _ _ hw _ => exact Or.inl ((crossingWeight_pos_iff hM _ _).mp hw)
          | cons c rest'' =>
            rw [hγ] at hhead hlast hpath hint_z
            simp only [List.head?_cons, Option.some.injEq] at hhead
            rw [hhead] at hlast hpath hint_z hγ
            have hb_in : b ∈ internalVertices (rep (inA ia) :: b :: c :: rest'') := by
              simp [internalVertices]
            have hbz : b = z := hint_z b hb_in
            rw [hbz] at hlast hpath hint_z hγ hb_in
            cases hpath with
            | cons _ _ _ hw1 hpath' =>
              have hadj1 : crossingAdj (rep (inA ia)) z = true := (crossingWeight_pos_iff hM _ _).mp hw1
              have hadj2 : crossingAdj z (rep (inB ib)) = true := by
                have hlast_step : ∀ {l : List (Fin 7)}, (planarK33CrossingNet hM).G.IsPosPath l →
                    l.head? = some z → l.getLast? = some (rep (inB ib)) →
                    (∀ x ∈ l.dropLast, x = z) → crossingAdj z (rep (inB ib)) = true := by
                  intro l
                  induction l with
                  | nil => intro _ hh; simp at hh
                  | cons x xs ih =>
                    intro hp' hh hl hdrop
                    simp only [List.head?_cons, Option.some.injEq] at hh
                    rw [hh] at hp' hl hdrop
                    cases xs with
                    | nil => simp at hl; exact absurd hl (hz_ne (inB ib))
                    | cons y ys =>
                      cases ys with
                      | nil =>
                        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
                        rw [hl] at hp'
                        cases hp' with
                        | cons _ _ _ hw _ => exact (crossingWeight_pos_iff hM _ _).mp hw
                      | cons w ws =>
                        have hyz : y = z := hdrop y (by simp [List.dropLast_cons_of_ne_nil])
                        cases hp' with
                        | cons _ _ _ _ hp'' =>
                          exact ih hp'' (by simp [hyz]) (by simpa using hl)
                            (fun q hq => hdrop q (by
                              simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y (w :: ws))]
                              exact List.mem_cons_of_mem _ hq))
                refine hlast_step hpath' rfl (by simpa using hlast) ?_
                intro x hx
                rcases List.mem_cons.mp (by simpa [List.dropLast_cons_of_ne_nil] using hx) with rfl | hx'
                · rfl
                · exact hint_z x (by
                    simp only [internalVertices, List.dropLast_cons_of_ne_nil (List.cons_ne_nil c rest'')]
                    exact List.mem_cons_of_mem z hx')
              exact Or.inr ⟨by rw [hhead, hbz]; exact hb_in, hadj1, hadj2⟩
    have hmissing_unique : ∀ (ia1 ib1 ia2 ib2 : Fin 3),
        crossingAdj (rep (inA ia1)) (rep (inB ib1)) = false →
        crossingAdj (rep (inA ia2)) (rep (inB ib2)) = false →
        ia1 = ia2 ∧ ib1 = ib2 := by
      intro ia1 ib1 ia2 ib2 hf1 hf2
      have hz1 : z ∈ internalVertices (m.path ia1 ib1) := by
        rcases hpair_edge_or_z ia1 ib1 with ht | ⟨hz, _, _⟩
        · rw [ht] at hf1; exact absurd hf1 (by decide)
        · exact hz
      have hz2 : z ∈ internalVertices (m.path ia2 ib2) := by
        rcases hpair_edge_or_z ia2 ib2 with ht | ⟨hz, _, _⟩
        · rw [ht] at hf2; exact absurd hf2 (by decide)
        · exact hz
      exact ⟨Classical.byContradiction fun hne =>
               m.path_internal_disjoint ia1 ib1 ia2 ib2 (Or.inl hne) z hz1 hz2,
             Classical.byContradiction fun hne =>
               m.path_internal_disjoint ia1 ib1 ia2 ib2 (Or.inr hne) z hz1 hz2⟩
    rcases sort3_fin7 (rep 0) (rep 1) (rep 2)
        (hr 0 1 (by decide)) (hr 0 2 (by decide)) (hr 1 2 (by decide)) with
      ⟨a0, a1, a2, h01_lt, h12_lt, ha_mem⟩
    have htrue : hasK33SubdivOn7 = true := by
      unfold hasK33SubdivOn7
      rw [List.any_eq_true]; refine ⟨z, mem_finRange7 z, ?_⟩
      rw [List.any_eq_true]; refine ⟨a0, mem_finRange7 a0, ?_⟩
      rw [List.any_eq_true]; refine ⟨a1, mem_finRange7 a1, ?_⟩
      rw [List.any_eq_true]; refine ⟨a2, mem_finRange7 a2, ?_⟩
      have ha_ne_z : ∀ w ∈ ([a0, a1, a2] : List (Fin 7)), w ≠ z := by
        intro w hw
        rcases (ha_mem w).mp hw with rfl | rfl | rfl
        · exact (hz_ne 0).symm
        · exact (hz_ne 1).symm
        · exact (hz_ne 2).symm
      have hcond : (decide (a0.val < a1.val) && decide (a1.val < a2.val) &&
          (a0 != z) && (a1 != z) && (a2 != z)) = true := by
        simp [h01_lt, h12_lt, ha_ne_z a0 (by simp), ha_ne_z a1 (by simp), ha_ne_z a2 (by simp)]
      simp only [hcond, ↓reduceIte]
      let bs := (List.finRange 7).filter (fun x => x != z && x != a0 && x != a1 && x != a2)
      let missing := ([a0, a1, a2].flatMap fun a => bs.map fun b => (a, b)).filter (fun p => !crossingAdj p.1 p.2)
      have hbs_nodup : bs.Nodup := nodup_finRange7.filter _
      have hmiss_idx : ∀ p ∈ missing, ∃ ia ib : Fin 3,
          p = (rep (inA ia), rep (inB ib)) ∧ crossingAdj (rep (inA ia)) (rep (inB ib)) = false := by
        intro p hp
        simp only [missing, List.mem_filter, List.mem_flatMap, List.mem_map, Bool.not_eq_true'] at hp
        rcases hp with ⟨⟨a, ha, b, hb, rfl⟩, hnf⟩
        have hia : ∃ ia : Fin 3, a = rep (inA ia) := by
          rcases (ha_mem a).mp ha with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        have hib : ∃ ib : Fin 3, b = rep (inB ib) := by
          simp only [bs, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hb
          rcases hb with ⟨_, ⟨⟨⟨hbz, hba0⟩, hba1⟩, hba2⟩⟩
          rcases hcover b with hbz' | ⟨t, rfl⟩
          · exact absurd hbz' hbz
          · have hfin6_ab : (∃ ia : Fin 3, t = inA ia) ∨ (∃ ib : Fin 3, t = inB ib) := by
              match t with
              | ⟨0, _⟩ => exact Or.inl ⟨0, rfl⟩
              | ⟨1, _⟩ => exact Or.inl ⟨1, rfl⟩
              | ⟨2, _⟩ => exact Or.inl ⟨2, rfl⟩
              | ⟨3, _⟩ => exact Or.inr ⟨0, rfl⟩
              | ⟨4, _⟩ => exact Or.inr ⟨1, rfl⟩
              | ⟨5, _⟩ => exact Or.inr ⟨2, rfl⟩
            rcases hfin6_ab with ⟨ia, rfl⟩ | ⟨ib, rfl⟩
            · exfalso
              have hm : rep (inA ia) ∈ ([a0, a1, a2] : List (Fin 7)) := by
                rw [ha_mem]
                rcases fin3_cases ia with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with h | h | h
              · exact hba0 h
              · exact hba1 h
              · exact hba2 h
            · exact ⟨ib, rfl⟩
        rcases hia with ⟨ia, rfl⟩
        rcases hib with ⟨ib, rfl⟩
        exact ⟨ia, ib, rfl, hnf⟩
      have hflat_nodup : ([a0, a1, a2].flatMap fun a => bs.map fun b => (a, b)).Nodup := by
        have h01 : a0 ≠ a1 := fun h => by rw [h] at h01_lt; omega
        have h02 : a0 ≠ a2 := fun h => by rw [h] at h01_lt; omega
        have h12 : a1 ≠ a2 := fun h => by rw [h] at h12_lt; omega
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine List.nodup_append.mpr ⟨nodup_map_pair a0 hbs_nodup,
          List.nodup_append.mpr ⟨nodup_map_pair a1 hbs_nodup,
            nodup_map_pair a2 hbs_nodup, ?_⟩, ?_⟩
        · intro p hp1 q hp2 heq
          simp only [List.mem_map] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, rfl⟩
          exact h12 (Prod.mk.inj heq).1
        · intro p hp1 q hp2 heq
          simp only [List.mem_map, List.mem_append] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩
          rcases hp2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · exact h01 (Prod.mk.inj heq).1
          · exact h02 (Prod.mk.inj heq).1
      have hmiss_nodup : missing.Nodup := hflat_nodup.filter _
      generalize hm : (([a0, a1, a2].flatMap fun a =>
        ((List.finRange 7).filter (fun x => x != z && x != a0 && x != a1 && x != a2)).map fun b => (a, b)).filter
          (fun p => !crossingAdj p.1 p.2)) = mlist
      cases mlist with
      | nil => rfl
      | cons p1 rest =>
        cases rest with
        | nil =>
          have hp1_mem : p1 ∈ missing := by dsimp only [missing, bs]; rw [hm]; exact List.mem_cons_self
          rcases hmiss_idx p1 hp1_mem with ⟨ia, ib, rfl, hnf⟩
          rcases hpair_edge_or_z ia ib with ht | ⟨_, hadj1, hadj2⟩
          · rw [ht] at hnf; exact absurd hnf (by decide)
          · simp [hadj1, hadj2]
        | cons p2 rest' =>
          have hp1_mem : p1 ∈ missing := by dsimp only [missing, bs]; rw [hm]; exact List.mem_cons_self
          have hp2_mem : p2 ∈ missing := by
            dsimp only [missing, bs]; rw [hm]; exact List.mem_cons_of_mem _ List.mem_cons_self
          rcases hmiss_idx p1 hp1_mem with ⟨ia1, ib1, hp1_eq, hnf1⟩
          rcases hmiss_idx p2 hp2_mem with ⟨ia2, ib2, hp2_eq, hnf2⟩
          rcases hmissing_unique ia1 ib1 ia2 ib2 hnf1 hnf2 with ⟨rfl, rfl⟩
          have hp12 : p1 = p2 := by rw [hp1_eq, hp2_eq]
          subst hp12
          have hnd : (p1 :: p1 :: rest').Nodup := hm ▸ hmiss_nodup
          exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1
    rw [hasK33SubdivOn7_false] at htrue
    exact absurd htrue (by decide)

/-- Explicit conductance computation on `planarK33CrossingNet`. -/
private theorem planar_k33_crossing_conductance_eval {M : K} (hM : 0 < M) :
    (planarK33CrossingNet hM).conductance (inA 0) (inB 0) = (1 : K) / 4 ∧
    (planarK33CrossingNet hM).conductance (inA 1) (inB 1) = (1 : K) / 4 ∧
    (planarK33CrossingNet hM).conductance (inA 0) (inB 1) = M + (1 : K) / 4 ∧
    (planarK33CrossingNet hM).conductance (inA 1) (inB 0) = M + (1 : K) / 4 ∧
    (planarK33CrossingNet hM).conductance (inA 0) (inB 2) = M ∧
    (planarK33CrossingNet hM).conductance (inA 1) (inB 2) = M ∧
    (planarK33CrossingNet hM).conductance (inA 2) (inB 0) = M ∧
    (planarK33CrossingNet hM).conductance (inA 2) (inB 1) = M ∧
    (planarK33CrossingNet hM).conductance (inA 2) (inB 2) = M ∧
    (planarK33CrossingNet hM).S_A = (1 : K) / 4 ∧
    (planarK33CrossingNet hM).S_B = (1 : K) / 4 := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h4ne : (4 : K) ≠ 0 := by grind
  unfold SixTerminalNetwork.S_A SixTerminalNetwork.S_B SixTerminalNetwork.conductance
  simp only [finSum7_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 * 1 + M * 0 + M * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 1 * ((1 : K) / 4) = (1 : K) / 4; grind
  · change M * 0 + 0 * 1 + M * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 1 * ((1 : K) / 4) = (1 : K) / 4; grind
  · change M * 1 + 0 * 0 + M * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 1 * ((1 : K) / 4) = M + (1 : K) / 4; grind
  · change 0 * 0 + M * 1 + M * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 1 * ((1 : K) / 4) = M + (1 : K) / 4; grind
  · change M * 1 + M * 0 + M * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * ((1 : K) / 4) = M; grind
  · change M * 0 + M * 1 + M * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * ((1 : K) / 4) = M; grind
  · change 0 * 0 + M * 0 + M * 1 + 0 * 0 + 0 * 0 + 0 * 0 + 1 * (0 : K) = M; grind
  · change M * 0 + 0 * 0 + M * 1 + 0 * 0 + 0 * 0 + 0 * 0 + 1 * (0 : K) = M; grind
  · change M * 0 + M * 0 + M * 1 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * (0 : K) = M; grind
  · change (0 * 1 + 0 * 0 + 0 * 0 + M * 0 + 0 * 0 + M * 0 + 1 * ((1 : K) / 4)) +
           (0 * 1 + 0 * 0 + 0 * 0 + M * 0 + M * 0 + M * 0 + 0 * ((1 : K) / 4)) +
           (0 * 0 + 0 * 1 + 0 * 0 + M * 0 + M * 0 + M * 0 + 0 * ((1 : K) / 4)) = (1 : K) / 4; grind
  · change (M * 0 + 0 * 0 + M * 0 + 0 * 1 + 0 * 0 + 0 * 0 + 1 * ((1 : K) / 4)) +
           (M * 0 + M * 0 + M * 0 + 0 * 1 + 0 * 0 + 0 * 0 + 0 * ((1 : K) / 4)) +
           (M * 0 + M * 0 + M * 0 + 0 * 0 + 0 * 1 + 0 * 0 + 0 * ((1 : K) / 4)) = (1 : K) / 4; grind

/-- **Exact Extremal Planar Lower Bound (`planar_k33_crossing_achieves_half`)**:
Over ANY ordered field `K` and ANY `M : K` with `1 / 4 ≤ M`, the 7-vertex, 11-edge planarized
1-crossing $K_{3,3}$ network `N := planarK33CrossingNet hM` is `K_{3,3}`-minor-free (and has
no 9 independent-pair-disjoint paths) and achieves:
- `∀ a b : Fin 3, 1 / 4 ≤ C(inA a, inB b)`, with `C(inA 0, inB 0) = 1 / 4`,
- `S_A = 1 / 4` and `S_B = 1 / 4`,
- **Exact `R = 1/2`**: `C(inA 0, inB 0) = (1 / 2) * (S_A + S_B)`,
- **Exact `R_geo = 1`**: `C(inA 0, inB 0) * C(inA 0, inB 0) = S_A * S_B`. -/
theorem planar_k33_crossing_achieves_half {M : K} (hM_ge : (1 : K) / 4 ≤ M) :
    let h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    let hM : 0 < M := Lean.Grind.Preorder.lt_of_lt_of_le
      (div_pos_of_pos h01 (by grind : (0 : K) < 4)) hM_ge
    let N := planarK33CrossingNet hM
    (¬ Nonempty (K33Minor N.G)) ∧
    (¬ Nonempty (NineIndepDisjointPaths N.G N.T)) ∧
    (∀ a b : Fin 3, (1 : K) / 4 ≤ N.conductance (inA a) (inB b)) ∧
    N.conductance (inA 0) (inB 0) = (1 : K) / 4 ∧
    N.S_A = (1 : K) / 4 ∧
    N.S_B = (1 : K) / 4 ∧
    N.conductance (inA 0) (inB 0) = ((1 : K) / 2) * (N.S_A + N.S_B) ∧
    N.conductance (inA 0) (inB 0) * N.conductance (inA 0) (inB 0) = N.S_A * N.S_B := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h4pos : (0 : K) < 4 := by grind
  have h4ne : (4 : K) ≠ 0 := by grind
  have h2ne : (2 : K) ≠ 0 := by grind
  have hM : 0 < M := Lean.Grind.Preorder.lt_of_lt_of_le (div_pos_of_pos h01 h4pos) hM_ge
  dsimp only
  rcases planar_k33_crossing_conductance_eval hM with
    ⟨h00, h11, h01', h10, h02, h12, h20, h21, h22, hSA, hSB⟩
  refine ⟨planar_k33_crossing_k33_minor_free hM, planar_k33_crossing_no_nine_indep_paths hM,
    ?_, h00, hSA, hSB, ?_, ?_⟩
  · intro a b
    rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl
    · rw [h00]; exact Lean.Grind.Preorder.le_refl _
    · rw [h01']; grind
    · rw [h02]; exact hM_ge
    · rw [h10]; grind
    · rw [h11]; exact Lean.Grind.Preorder.le_refl _
    · rw [h12]; exact hM_ge
    · rw [h20]; exact hM_ge
    · rw [h21]; exact hM_ge
    · rw [h22]; exact hM_ge
  · rw [h00, hSA, hSB]; grind
  · rw [h00, hSA, hSB]

/-- Concrete `M = 1` specialization of `planar_k33_crossing_achieves_half` over ANY ordered field `K`. -/
theorem planar_k33_crossing_unit_achieves_half :
    let h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    let N := planarK33CrossingNet (K := K) h01
    (¬ Nonempty (K33Minor N.G)) ∧
    (¬ Nonempty (NineIndepDisjointPaths N.G N.T)) ∧
    (∀ a b : Fin 3, (1 : K) / 4 ≤ N.conductance (inA a) (inB b)) ∧
    N.conductance (inA 0) (inB 0) = (1 : K) / 4 ∧
    N.S_A = (1 : K) / 4 ∧
    N.S_B = (1 : K) / 4 ∧
    N.conductance (inA 0) (inB 0) = ((1 : K) / 2) * (N.S_A + N.S_B) ∧
    N.conductance (inA 0) (inB 0) * N.conductance (inA 0) (inB 0) = N.S_A * N.S_B := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h4pos : (0 : K) < 4 := by grind
  have h4ne : (4 : K) ≠ 0 := by grind
  have h14 : (1 : K) / 4 ≤ 1 := by
    by_cases h : (1 : K) / 4 ≤ 1
    · exact h
    · have hlt : (1 : K) < (1 : K) / 4 := by grind
      have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hlt h4pos
      grind
  exact planar_k33_crossing_achieves_half h14

end ExtremalLowerBound

end ElectroidK6C1
end ReduceIt
