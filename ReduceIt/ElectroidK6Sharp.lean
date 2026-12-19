/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.ElectroidK6

/-!
# Sharpened $k = 6$ Quantitative Planarity Obstruction (`6 → 5/2` and `1 + √2`)

Improves the Lean-verified $k = 6$ quantitative planarity obstruction from `ReduceIt.ElectroidK6`
(`C(a, b) ≤ 6 * (S_A + S_B)`) by more than **2.4×** over every ordered field `K` (zero external
dependencies, zero `sorry`s, standard axioms only), using a **ratio-based harmonic separation set**:

$$U_{a,b}^{\alpha, \beta} \;:=\; \big\{v \in V : \alpha \cdot q_{A \setminus \{a\}}(v) < p_b(v) \;\wedge\; \beta \cdot q_{B \setminus \{b\}}(v) < p_a(v)\big\},$$
$$W_{a,b}^{\alpha, \beta} \;:=\; B_a \cup B_b \cup U_{a,b}^{\alpha, \beta}.$$

1. **Disjointness on the Hyperbolic Frontier (`Usharp_disjoint`)**:
   Whenever `1 ≤ α`, `1 ≤ β`, `2 * α + 1 ≤ α * β`, and `2 * β + 1 ≤ α * β`:
   - `U_{a,b}^{α,β}` is automatically disjoint from `B_t` for all `t ∉ {a, b}`;
   - the 9 regions `U_{a,b}^{α,β} \ (B_a ∪ B_b)` are pairwise disjoint!
2. **Sharp Harmonic Separation or $K_{3,3}$ Minor (`sharp_harmonic_separation_or_k33_minor`)**:
   If `G` is `K_{3,3}`-minor-free, there exist `a, b : Fin 3` such that `S := V \ W_{a,b}^{α,β}`
   separates `T (inA a)` from `T (inB b)`.
3. **Hyperbolic Frontier Bound (`k33_free_conductance_bound_sharp`)**:
   Every `v ∈ S` directly satisfies `p_b(v) ≤ α * q_A(v)` or `p_a(v) ≤ β * q_B(v)`, so the
   2-step DMP + Green's identity gives:
   `∃ a b : Fin 3, C(inA a, inB b) ≤ α * S_A + β * S_B`.
4. **Sharp Corollaries**:
   - **Rational (`k33_free_conductance_bound_five_halves`)**: at `α = β = 5/2`,
     `∃ a b : Fin 3, C(inA a, inB b) ≤ (5 / 2) * (S_A + S_B)` over ANY ordered field `K`.
   - **Exact Irrational (`k33_free_conductance_bound_one_plus_sqrt2`)**: given `r = √2` (`0 < r`,
     `r * r = 2`), at `α = β = 1 + r`,
     `∃ a b : Fin 3, C(inA a, inB b) ≤ (1 + r) * (S_A + S_B)`.
-/

set_option autoImplicit false

universe u

namespace ReduceIt
namespace ElectroidK6Sharp

open Classical
open ReduceIt.ElectroidK6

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

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

end Helpers

section FieldSumHelpers

variable {K : Type u} [Lean.Grind.Field K]

private theorem finSum3_eq (f : Fin 3 → K) : finSum f = f 0 + f 1 + f 2 := by
  simp only [finSum]
  have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  grind

private theorem finSum6_eq (f : Fin 6 → K) :
    finSum f = f (inA 0) + f (inA 1) + f (inA 2) + f (inB 0) + f (inB 1) + f (inB 2) := by
  have h0 : inA 0 = 0 := rfl
  have h1 : inA 1 = 1 := rfl
  have h2 : inA 2 = 2 := rfl
  have h3 : inB 0 = 3 := rfl
  have h4 : inB 1 = 4 := rfl
  have h5 : inB 2 = 5 := rfl
  rw [h0, h1, h2, h3, h4, h5]
  simp only [finSum]
  have g0 : (⟨0, by omega⟩ : Fin 6) = 0 := rfl
  have g1 : (⟨1, by omega⟩ : Fin 6) = 1 := rfl
  have g2 : (⟨2, by omega⟩ : Fin 6) = 2 := rfl
  have g3 : (⟨3, by omega⟩ : Fin 6) = 3 := rfl
  have g4 : (⟨4, by omega⟩ : Fin 6) = 4 := rfl
  have g5 : (⟨5, by omega⟩ : Fin 6) = 5 := rfl
  grind

end FieldSumHelpers

section SharpMain

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

/-! ### 1. Path-Trimming Helper -/

private theorem trim_last_PA {n : Nat} (G : WeightedGraph K n) (PA : Fin n → Prop)
    {γ : List (Fin n)} (hp : G.IsPosPath γ) (hex : ∃ x ∈ γ, PA x) :
    ∃ π : List (Fin n), G.IsPosPath π ∧
      (∃ u, π.head? = some u ∧ PA u) ∧
      π.getLast? = γ.getLast? ∧
      (∀ x ∈ π, x ∈ γ) ∧
      (∀ x ∈ π.tail, ¬ PA x) := by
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
      rw [hlast₁]; simp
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

private theorem mem_of_mem_dropLast {α : Type _} {xs : List α} {x : α} (h : x ∈ xs.dropLast) :
    x ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons a rest ih =>
    cases rest with
    | nil => simp at h
    | cons b bs =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih h')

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
      have hx_drop : x ∈ (a :: b :: bs).dropLast := by
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)]
        exact List.mem_cons_of_mem a hx
      exact ⟨hnotA₁ x (htail' x hx_tail), hdrop' x hx_drop⟩

/-! ### 2. Ratio-Based Harmonic Separation Set `Wsharp` & Disjointness on the Hyperbolic Frontier -/

/-- Complementary group-$A$ harmonic potential `qA(a, v) = ∑_{i ≠ a} p_{inA i}(v)`. -/
def qA {n : Nat} (N : SixTerminalNetwork K n) (a : Fin 3) (v : Fin n) : K :=
  finSum (fun i : Fin 3 => if i = a then 0 else N.p (inA i) v)

/-- Complementary group-$B$ harmonic potential `qB(b, v) = ∑_{j ≠ b} p_{inB j}(v)`. -/
def qB {n : Nat} (N : SixTerminalNetwork K n) (b : Fin 3) (v : Fin n) : K :=
  finSum (fun j : Fin 3 => if j = b then 0 else N.p (inB j) v)

/-- Ratio-based corridor `U_{a,b}^{α,β} := {v | α * qA(a, v) < p_{inB b}(v) ∧ β * qB(b, v) < p_{inA a}(v)}`. -/
def Usharp {n : Nat} (N : SixTerminalNetwork K n) (α β : K) (a b : Fin 3) (v : Fin n) : Prop :=
  α * qA N a v < N.p (inB b) v ∧ β * qB N b v < N.p (inA a) v

/-- Combined sharp region `W_{a,b}^{α,β} := B_{inA a} ∪ B_{inB b} ∪ U_{a,b}^{α,β}`. -/
def Wsharp {n : Nat} (N : SixTerminalNetwork K n) (α β : K) (a b : Fin 3) (v : Fin n) : Prop :=
  N.Bset (inA a) v ∨ N.Bset (inB b) v ∨ Usharp N α β a b v

private theorem qA_nonneg {n : Nat} (N : SixTerminalNetwork K n) (a : Fin 3) (v : Fin n) :
    0 ≤ qA N a v :=
  finSum_nonneg (fun i => by by_cases hi : i = a <;> simp [hi, Lean.Grind.Preorder.le_refl, N.p_nonneg])

private theorem qB_nonneg {n : Nat} (N : SixTerminalNetwork K n) (b : Fin 3) (v : Fin n) :
    0 ≤ qB N b v :=
  finSum_nonneg (fun j => by by_cases hj : j = b <;> simp [hj, Lean.Grind.Preorder.le_refl, N.p_nonneg])

private theorem p_le_qA {n : Nat} (N : SixTerminalNetwork K n) {a a' : Fin 3} (hne : a' ≠ a)
    (v : Fin n) : N.p (inA a') v ≤ qA N a v := by
  unfold qA
  have hge := finSum_ge_single (f := fun i : Fin 3 => if i = a then 0 else N.p (inA i) v)
    (fun i => by by_cases hi : i = a <;> simp [hi, Lean.Grind.Preorder.le_refl, N.p_nonneg]) a'
  simpa [hne] using hge

private theorem p_le_qB {n : Nat} (N : SixTerminalNetwork K n) {b b' : Fin 3} (hne : b' ≠ b)
    (v : Fin n) : N.p (inB b') v ≤ qB N b v := by
  unfold qB
  have hge := finSum_ge_single (f := fun j : Fin 3 => if j = b then 0 else N.p (inB j) v)
    (fun j => by by_cases hj : j = b <;> simp [hj, Lean.Grind.Preorder.le_refl, N.p_nonneg]) b'
  simpa [hne] using hge

private theorem p_partition_sharp {n : Nat} (N : SixTerminalNetwork K n) (a b : Fin 3) (v : Fin n) :
    N.p (inA a) v + qA N a v + N.p (inB b) v + qB N b v = 1 := by
  have h1 := N.p_sum_one v
  rw [finSum6_eq] at h1
  unfold qA qB
  rw [finSum3_eq, finSum3_eq]
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;> simp <;> grind

/-- `U_{a,b}^{α,β}` is automatically disjoint from `B_t` for every `t ∉ {inA a, inB b}` whenever
`1 ≤ α` and `1 ≤ β`. -/
theorem Usharp_disjoint_Bset {n : Nat} (N : SixTerminalNetwork K n) {α β : K}
    (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (a b : Fin 3) (t : Fin 6)
    (hta : t ≠ inA a) (htb : t ≠ inB b) (v : Fin n) :
    ¬ (Usharp N α β a b v ∧ N.Bset t v) := by
  rintro ⟨⟨hU1, hU2⟩, hBt⟩
  unfold SixTerminalNetwork.Bset at hBt
  have hsum := p_partition_sharp N a b v
  have hpa_nn := N.p_nonneg (inA a) v
  have hpb_nn := N.p_nonneg (inB b) v
  have hqA_nn := qA_nonneg N a v
  have hqB_nn := qB_nonneg N b v
  have ht_cases : (∃ a' : Fin 3, t = inA a' ∧ a' ≠ a) ∨ (∃ b' : Fin 3, t = inB b' ∧ b' ≠ b) := by
    match t with
    | ⟨0, _⟩ => exact Or.inl ⟨0, rfl, fun h => hta (by subst h; rfl)⟩
    | ⟨1, _⟩ => exact Or.inl ⟨1, rfl, fun h => hta (by subst h; rfl)⟩
    | ⟨2, _⟩ => exact Or.inl ⟨2, rfl, fun h => hta (by subst h; rfl)⟩
    | ⟨3, _⟩ => exact Or.inr ⟨0, rfl, fun h => htb (by subst h; rfl)⟩
    | ⟨4, _⟩ => exact Or.inr ⟨1, rfl, fun h => htb (by subst h; rfl)⟩
    | ⟨5, _⟩ => exact Or.inr ⟨2, rfl, fun h => htb (by subst h; rfl)⟩
  rcases ht_cases with ⟨a', rfl, hne⟩ | ⟨b', rfl, hne⟩
  · have hle : N.p (inA a') v ≤ qA N a v := p_le_qA N hne v
    have hqA_gt : (1 : K) / 2 < qA N a v := Lean.Grind.Preorder.lt_of_lt_of_le hBt hle
    have hmul : 1 * qA N a v ≤ α * qA N a v := mul_le_mul_of_nonneg_right hα1 hqA_nn
    have h2ne : (2 : K) ≠ 0 := by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
    grind
  · have hle : N.p (inB b') v ≤ qB N b v := p_le_qB N hne v
    have hqB_gt : (1 : K) / 2 < qB N b v := Lean.Grind.Preorder.lt_of_lt_of_le hBt hle
    have hmul : 1 * qB N b v ≤ β * qB N b v := mul_le_mul_of_nonneg_right hβ1 hqB_nn
    have h2ne : (2 : K) ≠ 0 := by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
    grind

/-- **Hyperbolic Frontier Disjointness**: Whenever `1 ≤ α`, `1 ≤ β`, `2 * α + 1 ≤ α * β`, and
`2 * β + 1 ≤ α * β`, the 9 corridor interiors `U_{a,b}^{α,β} \ (B_{inA a} ∪ B_{inB b})` are
**pairwise disjoint**! -/
theorem Usharp_pairwise_disjoint {n : Nat} (N : SixTerminalNetwork K n) {α β : K}
    (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β)
    (hfrontA : 2 * α + 1 ≤ α * β) (hfrontB : 2 * β + 1 ≤ α * β)
    {a1 b1 a2 b2 : Fin 3} (hne : (a1, b1) ≠ (a2, b2)) (v : Fin n)
    (hU1 : Usharp N α β a1 b1 v) (hU2 : Usharp N α β a2 b2 v)
    (hnB1a : ¬ N.Bset (inA a1) v) (hnB1b : ¬ N.Bset (inB b1) v) : False := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hα_pos : 0 < α := Lean.Grind.Preorder.lt_of_lt_of_le h01 hα1
  have hβ_pos : 0 < β := Lean.Grind.Preorder.lt_of_lt_of_le h01 hβ1
  have hαβ_pos : 0 < α * β := mul_pos hα_pos hβ_pos
  have h2ne : (2 : K) ≠ 0 := by grind
  unfold SixTerminalNetwork.Bset at hnB1a hnB1b
  have hpa1_le : N.p (inA a1) v ≤ (1 : K) / 2 := by grind
  have hpb1_le : N.p (inB b1) v ≤ (1 : K) / 2 := by grind
  rcases hU1 with ⟨h1_b, h1_a⟩
  rcases hU2 with ⟨h2_b, h2_a⟩
  by_cases ha : a1 = a2
  · -- Case 1: `a1 = a2`, `b1 ≠ b2`
    subst ha
    have hb : b1 ≠ b2 := fun h => hne (by subst h; rfl)
    -- Let `PB := p_{b0} + p_{b1} + p_{b2}`
    let PB : K := N.p (inB 0) v + N.p (inB 1) v + N.p (inB 2) v
    have hPB_decomp : N.p (inB b1) v + qB N b1 v = PB := by
      unfold qB; rw [finSum3_eq]
      rcases fin3_cases b1 with rfl | rfl | rfl <;> simp <;> grind
    have hsum1 : N.p (inA a1) v + qA N a1 v + PB = 1 := by
      have h := p_partition_sharp N a1 b1 v; grind
    -- `qB b1 + qB b2 ≥ PB`
    have hqB_sum : PB ≤ qB N b1 v + qB N b2 v := by
      unfold qB; rw [finSum3_eq, finSum3_eq]
      have h0 := N.p_nonneg (inB 0) v
      have h1 := N.p_nonneg (inB 1) v
      have h2 := N.p_nonneg (inB 2) v
      rcases fin3_cases b1 with rfl | rfl | rfl <;>
      rcases fin3_cases b2 with rfl | rfl | rfl <;> simp_all <;> grind
    -- `β * PB < 2 * p_{a1}`
    have hβPB : β * PB < 2 * N.p (inA a1) v := by
      have hle := mul_le_mul_of_nonneg_left hqB_sum (by grind : 0 ≤ β)
      have hlt : β * (qB N b1 v + qB N b2 v) < 2 * N.p (inA a1) v := by grind
      exact Lean.Grind.Preorder.lt_of_le_of_lt hle hlt
    -- `p_{b1} + p_{b2} ≤ PB`
    have hpb_sum : N.p (inB b1) v + N.p (inB b2) v ≤ PB := by
      have h0 := N.p_nonneg (inB 0) v
      have h1 := N.p_nonneg (inB 1) v
      have h2 := N.p_nonneg (inB 2) v
      rcases fin3_cases b1 with rfl | rfl | rfl <;>
      rcases fin3_cases b2 with rfl | rfl | rfl <;> simp_all <;> grind
    -- `2 * α * qA < PB`, hence `α * β * qA < p_{a1}`
    have h2αqA : 2 * (α * qA N a1 v) < PB := by grind
    have hαβqA : α * β * qA N a1 v < N.p (inA a1) v := by
      have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h2αqA hβ_pos
      have h2 : β * (2 * (α * qA N a1 v)) = 2 * (α * β * qA N a1 v) := by grind
      rw [h2] at h1
      have h3 := Lean.Grind.Preorder.lt_trans h1 hβPB
      grind
    -- Multiply `1 = p_{a1} + qA + PB` by `α * β`:
    -- `α * β = α*β*p_{a1} + α*β*qA + α*(β*PB) < (α*β + 1 + 2*α) * p_{a1} ≤ (α*β + 2*α + 1)/2`
    have hαβPB : α * β * PB < 2 * α * N.p (inA a1) v := by
      have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hβPB hα_pos
      grind
    have htot : α * β < (α * β + 2 * α + 1) * N.p (inA a1) v := by
      have heq : α * β = α * β * (N.p (inA a1) v + qA N a1 v + PB) := by rw [hsum1]; grind
      grind
    have hcoeff_nn : 0 ≤ α * β + 2 * α + 1 := by grind
    have hhalf : (α * β + 2 * α + 1) * N.p (inA a1) v ≤ (α * β + 2 * α + 1) * ((1 : K) / 2) :=
      mul_le_mul_of_nonneg_left hpa1_le hcoeff_nn
    have hfin := Lean.Grind.Preorder.lt_of_lt_of_le htot hhalf
    have h2pos : (0 : K) < 2 := by grind
    have hfin2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hfin h2pos
    have hrhs2 : (α * β + 2 * α + 1) * ((1 : K) / 2) * 2 = α * β + 2 * α + 1 := by grind
    rw [hrhs2] at hfin2
    grind
  · by_cases hb : b1 = b2
    · -- Case 2: `b1 = b2`, `a1 ≠ a2` (exact dual of Case 1)
      subst hb
      let PA : K := N.p (inA 0) v + N.p (inA 1) v + N.p (inA 2) v
      have hPA_decomp : N.p (inA a1) v + qA N a1 v = PA := by
        unfold qA; rw [finSum3_eq]
        rcases fin3_cases a1 with rfl | rfl | rfl <;> simp <;> grind
      have hsum1 : PA + N.p (inB b1) v + qB N b1 v = 1 := by
        have h := p_partition_sharp N a1 b1 v; grind
      have hqA_sum : PA ≤ qA N a1 v + qA N a2 v := by
        unfold qA; rw [finSum3_eq, finSum3_eq]
        have h0 := N.p_nonneg (inA 0) v
        have h1 := N.p_nonneg (inA 1) v
        have h2 := N.p_nonneg (inA 2) v
        rcases fin3_cases a1 with rfl | rfl | rfl <;>
        rcases fin3_cases a2 with rfl | rfl | rfl <;> simp_all <;> grind
      have hαPA : α * PA < 2 * N.p (inB b1) v := by
        have hle := mul_le_mul_of_nonneg_left hqA_sum (by grind : 0 ≤ α)
        have hlt : α * (qA N a1 v + qA N a2 v) < 2 * N.p (inB b1) v := by grind
        exact Lean.Grind.Preorder.lt_of_le_of_lt hle hlt
      have hpa_sum : N.p (inA a1) v + N.p (inA a2) v ≤ PA := by
        have h0 := N.p_nonneg (inA 0) v
        have h1 := N.p_nonneg (inA 1) v
        have h2 := N.p_nonneg (inA 2) v
        rcases fin3_cases a1 with rfl | rfl | rfl <;>
        rcases fin3_cases a2 with rfl | rfl | rfl <;> simp_all <;> grind
      have h2βqB : 2 * (β * qB N b1 v) < PA := by grind
      have hαβqB : α * β * qB N b1 v < N.p (inB b1) v := by
        have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h2βqB hα_pos
        have h2 : α * (2 * (β * qB N b1 v)) = 2 * (α * β * qB N b1 v) := by grind
        rw [h2] at h1
        have h3 := Lean.Grind.Preorder.lt_trans h1 hαPA
        grind
      have hαβPA : α * β * PA < 2 * β * N.p (inB b1) v := by
        have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hαPA hβ_pos
        grind
      have htot : α * β < (α * β + 2 * β + 1) * N.p (inB b1) v := by
        have heq : α * β = α * β * (PA + N.p (inB b1) v + qB N b1 v) := by rw [hsum1]; grind
        grind
      have hcoeff_nn : 0 ≤ α * β + 2 * β + 1 := by grind
      have hhalf : (α * β + 2 * β + 1) * N.p (inB b1) v ≤ (α * β + 2 * β + 1) * ((1 : K) / 2) :=
        mul_le_mul_of_nonneg_left hpb1_le hcoeff_nn
      have hfin := Lean.Grind.Preorder.lt_of_lt_of_le htot hhalf
      have h2pos : (0 : K) < 2 := by grind
      have hfin2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hfin h2pos
      have hrhs2 : (α * β + 2 * β + 1) * ((1 : K) / 2) * 2 = α * β + 2 * β + 1 := by grind
      rw [hrhs2] at hfin2
      grind
    · -- Case 3: `a1 ≠ a2` and `b1 ≠ b2`: `p_{a1} > β * p_{b2} > α * β * p_{a1}`
      have hle1 : N.p (inB b2) v ≤ qB N b1 v := p_le_qB N (Ne.symm hb) v
      have hle2 : N.p (inA a1) v ≤ qA N a2 v := p_le_qA N ha v
      have h1 : β * N.p (inB b2) v < N.p (inA a1) v :=
        Lean.Grind.Preorder.lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle1 (by grind)) h1_a
      have h2 : α * N.p (inA a1) v < N.p (inB b2) v :=
        Lean.Grind.Preorder.lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle2 (by grind)) h2_b
      have h3 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h2 hβ_pos
      have h4 : (α * β) * N.p (inA a1) v < N.p (inA a1) v := by
        have heq : β * (α * N.p (inA a1) v) = (α * β) * N.p (inA a1) v := by grind
        rw [heq] at h3
        exact Lean.Grind.Preorder.lt_trans h3 h1
      have hpa_pos : 0 < N.p (inA a1) v :=
        Lean.Grind.Preorder.lt_of_le_of_lt (mul_nonneg (by grind) (N.p_nonneg _ _)) h1
      have hαβ_ge1 : 1 ≤ α * β := by grind
      have h5 : 1 * N.p (inA a1) v ≤ (α * β) * N.p (inA a1) v :=
        mul_le_mul_of_nonneg_right hαβ_ge1 (by grind)
      grind

/-- **Sharp Harmonic Separation Lemma**: On the hyperbolic frontier `1 ≤ α`, `1 ≤ β`,
`2 * α + 1 ≤ α * β`, `2 * β + 1 ≤ α * β`, either `N.G` contains an explicit `K_{3,3}` minor, or
there exist `a, b : Fin 3` such that `T (inA a)` and `T (inB b)` are not connected inside
`Wsharp N α β a b`. -/
theorem sharp_harmonic_separation_or_k33_minor {n : Nat} (N : SixTerminalNetwork K n)
    {α β : K} (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β)
    (hfrontA : 2 * α + 1 ≤ α * β) (hfrontB : 2 * β + 1 ≤ α * β) :
    Nonempty (K33Minor N.G) ∨
      ∃ a b : Fin 3, ¬ N.G.ReachableIn (Wsharp N α β a b) (N.T (inA a)) (N.T (inB b)) := by
  by_cases hall : ∀ a b : Fin 3,
      N.G.ReachableIn (Wsharp N α β a b) (N.T (inA a)) (N.T (inB b))
  · left
    have htrim : ∀ a b : Fin 3,
        ∃ π : List (Fin n), N.G.IsPosPath π ∧ 2 ≤ π.length ∧
          (∃ u, π.head? = some u ∧ N.Bset (inA a) u) ∧
          (∃ v, π.getLast? = some v ∧ N.Bset (inB b) v) ∧
          (∀ x ∈ π, Wsharp N α β a b x) ∧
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
        (∀ x ∈ chosen a b, Wsharp N α β a b x) ∧
        (∀ x ∈ internalVertices (chosen a b), ¬ N.Bset (inA a) x ∧ ¬ N.Bset (inB b) x) :=
      fun a b => Classical.choose_spec (htrim a b)
    have hint_U : ∀ a b : Fin 3, ∀ x ∈ internalVertices (chosen a b), Usharp N α β a b x := by
      intro a b x hx
      have hs := hspec a b
      have hW := hs.2.2.2.2.1 x (internalVertices_subset hx)
      have ⟨hnA, hnB⟩ := hs.2.2.2.2.2 x hx
      rcases hW with hA | hB | hU
      · exact absurd hA hnA
      · exact absurd hB hnB
      · exact hU
    refine ⟨{
      branch := fun t => N.Bset t
      branch_nonempty := fun t => ⟨N.T t, N.Bset_mem_term t⟩
      branch_connected := fun t _ _ hu hv =>
        (N.Bset_connected t hu).symm.trans (N.Bset_connected t hv)
      branch_disjoint := fun _ _ hne v => N.Bset_disjoint hne v
      path := chosen
      path_valid := fun a b => (hspec a b).1
      path_length := fun a b => (hspec a b).2.1
      path_start := fun a b => (hspec a b).2.2.1
      path_end := fun a b => (hspec a b).2.2.2.1
      path_internal_outside_branch := fun a b x hx t hBt => by
        by_cases hta : t = inA a
        · subst hta; exact ((hspec a b).2.2.2.2.2 x hx).1 hBt
        · by_cases htb : t = inB b
          · subst htb; exact ((hspec a b).2.2.2.2.2 x hx).2 hBt
          · exact Usharp_disjoint_Bset N hα1 hβ1 a b t hta htb x ⟨hint_U a b x hx, hBt⟩
      path_internal_disjoint := fun a1 b1 a2 b2 hne x hx1 hx2 => by
        have hpair : (a1, b1) ≠ (a2, b2) := by
          intro heq
          rcases hne with ha | hb
          · exact ha (congrArg Prod.fst heq)
          · exact hb (congrArg Prod.snd heq)
        exact Usharp_pairwise_disjoint N hα1 hβ1 hfrontA hfrontB hpair x
          (hint_U a1 b1 x hx1) (hint_U a2 b2 x hx2)
          ((hspec a1 b1).2.2.2.2.2 x hx1).1 ((hspec a1 b1).2.2.2.2.2 x hx1).2
    }⟩
  · right
    refine Classical.byContradiction fun hne => hall fun a b =>
      Classical.byContradiction fun hnr => hne ⟨a, b, hnr⟩

/-! ### 3. 2-Step DMP Conductance Bound on `S := V \ Wsharp` -/

private theorem step1_build_g {n : Nat} (N : SixTerminalNetwork K n)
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
  have hBφ_ne : ∃ v, Bφ v := ⟨N.T ta, Or.inl ⟨ta, rfl⟩⟩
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

/-- **Sharp 2-Step DMP Conductance Bound**: If no positive-weight path in `Wsharp N α β a b`
connects `T (inA a)` to `T (inB b)` (with `0 ≤ α`, `0 ≤ β`), then
`C(inA a, inB b) ≤ α * S_A + β * S_B`. -/
theorem conductance_bound_of_sharp_separated {n : Nat} (N : SixTerminalNetwork K n)
    {α β : K} (hα_nn : 0 ≤ α) (hβ_nn : 0 ≤ β) (a b : Fin 3)
    (hnr : ¬ N.G.ReachableIn (Wsharp N α β a b) (N.T (inA a)) (N.T (inB b))) :
    N.conductance (inA a) (inB b) ≤ α * N.S_A + β * N.S_B := by
  let ta : Fin 6 := inA a
  let tb : Fin 6 := inB b
  let qAfn : Fin n → K := qA N a
  let qBfn : Fin n → K := qB N b
  have hqA_nn : ∀ v, 0 ≤ qAfn v := qA_nonneg N a
  have hqB_nn : ∀ v, 0 ≤ qBfn v := qB_nonneg N b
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
  -- Component `Ua` of `T ta` in `Wsharp` and separating set `Sfull = ¬ Wsharp = S1 ⊔ S2`
  let Ua : Fin n → Prop := fun v => N.G.ReachableIn (Wsharp N α β a b) (N.T ta) v
  let Sfull : Fin n → Prop := fun v => ¬ Wsharp N α β a b v
  let S1 : Fin n → Prop := fun v => Sfull v ∧ N.p tb v ≤ α * qAfn v
  let S2 : Fin n → Prop := fun v => Sfull v ∧ α * qAfn v < N.p tb v
  have hUa_ta : Ua (N.T ta) := WeightedGraph.ReachableIn.refl (Or.inl (N.Bset_mem_term ta))
  have hUa_not_tb : ¬ Ua (N.T tb) := hnr
  have hUa_W : ∀ v, Ua v → Wsharp N α β a b v := by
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
        have h1 : ta ≠ s := fun h => hsta h.symm
        have h2 : tb ≠ s := fun h => hstb h.symm
        have hpa0 : N.p ta (N.T s) = 0 := by rw [N.p_term ta s]; simp [h1]
        have hpb0 : N.p tb (N.T s) = 0 := by rw [N.p_term tb s]; simp [h2]
        have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
        have h2ne : (2 : K) ≠ 0 := by grind
        have hhalf_pos : (0 : K) < (1 : K) / 2 := by
          have h2pos : (0 : K) < 2 := by grind
          by_cases h : (0 : K) < (1 : K) / 2
          · exact h
          · have hle : (1 : K) / 2 ≤ 0 := by grind
            have hm := mul_le_mul_of_nonneg_left hle (by grind : (0 : K) ≤ 2)
            grind
        rcases hW with hBa | hBb | ⟨hU1, _⟩
        · unfold SixTerminalNetwork.Bset at hBa; rw [hpa0] at hBa; grind
        · unfold SixTerminalNetwork.Bset at hBb; rw [hpb0] at hBb; grind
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
  -- Step 1: Build `g` via `step1_build_g`
  rcases step1_build_g N ta tb β hβ_nn qBfn hqB_nn hqB_harm hfluxB S2
      (fun h => hUa_not_Sfull (N.T ta) hUa_ta h.1) hS2_bound with
    ⟨g, hg_nn, hg_ta, hg_S2, hg_harm, hS2_flux_le⟩
  -- Step 2: Construct `f2` harmonic on `Ua \ {T ta}` with `f2 = p_{tb}` on `S2` and `0` elsewhere on boundary
  let Bf : Fin n → Prop := fun v => ¬ (Ua v ∧ v ≠ N.T ta)
  let bf : Fin n → K := fun v => if S2 v then N.p tb v else 0
  have hBf_ne : ∃ v, Bf v := ⟨N.T ta, fun h => h.2 rfl⟩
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
                  exact hs2.1 (Or.inr (Or.inl (N.Bset_mem_term tb)))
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
  -- Combine `f1` and `f2` bounds
  rw [N.conductance_symm (inA_ne_inB a b)]
  unfold SixTerminalNetwork.conductance
  have hdecomp : finSum (fun u => N.G.w (N.T ta) u * N.p tb u) =
      finSum (fun u => N.G.w (N.T ta) u * f1 u) +
      finSum (fun u => N.G.w (N.T ta) u * f2 u) := by
    rw [← finSum_add]
    apply finSum_congr; intro u; dsimp only [f1]; grind
  rw [hdecomp]
  grind

/-! ### 4. Main Theorems: Hyperbolic Frontier, Rational `5/2`, and Irrational `1 + √2` -/

/-- **Main Hyperbolic Frontier Theorem (`k33_free_conductance_bound_sharp`)**:
For any finite connected 6-terminal weighted graph `N` that is `K_{3,3}`-minor-free, and any
`α, β ∈ K` on the hyperbolic frontier `1 ≤ α`, `1 ≤ β`, `2 * α + 1 ≤ α * β`, `2 * β + 1 ≤ α * β`,
there exists a cross pair `(a, b) ∈ Fin 3 × Fin 3` such that:
**`C(inA a, inB b) ≤ α * S_A + β * S_B`**. -/
theorem k33_free_conductance_bound_sharp {n : Nat} (N : SixTerminalNetwork K n)
    (hk33 : ¬ Nonempty (K33Minor N.G))
    {α β : K} (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β)
    (hfrontA : 2 * α + 1 ≤ α * β) (hfrontB : 2 * β + 1 ≤ α * β) :
    ∃ a b : Fin 3, N.conductance (inA a) (inB b) ≤ α * N.S_A + β * N.S_B := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  rcases sharp_harmonic_separation_or_k33_minor N hα1 hβ1 hfrontA hfrontB with hminor | ⟨a, b, hnr⟩
  · exact absurd hminor hk33
  · exact ⟨a, b, conductance_bound_of_sharp_separated N (by grind) (by grind) a b hnr⟩

/-- **Sharp Rational Corollary (`k33_free_conductance_bound_five_halves`)**:
Instantiating at `α = β = 5/2` (over ANY ordered field `K`, no square roots needed!) gives:
if `N.G` is `K_{3,3}`-minor-free, then there exists `(a, b) ∈ Fin 3 × Fin 3` with
**`C(inA a, inB b) ≤ (5 / 2) * (S_A + S_B)`**
(sharpening `ElectroidK6.k33_free_conductance_bound_six`'s constant `6` down to `5/2 = 2.5`!). -/
theorem k33_free_conductance_bound_five_halves {n : Nat} (N : SixTerminalNetwork K n)
    (hk33 : ¬ Nonempty (K33Minor N.G)) :
    ∃ a b : Fin 3, N.conductance (inA a) (inB b) ≤ ((5 : K) / 2) * (N.S_A + N.S_B) := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h2pos : (0 : K) < 2 := by grind
  have h4pos : (0 : K) < 4 := by grind
  have h2ne : (2 : K) ≠ 0 := by grind
  have h1 : (1 : K) ≤ (5 : K) / 2 := by
    have hm : (1 : K) * 2 ≤ 5 := by grind
    by_cases h : (1 : K) ≤ (5 : K) / 2
    · exact h
    · have hlt : (5 : K) / 2 < 1 := by grind
      have hmul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hlt h2pos
      grind
  have hfront : 2 * ((5 : K) / 2) + 1 ≤ ((5 : K) / 2) * ((5 : K) / 2) := by
    by_cases h : 2 * ((5 : K) / 2) + 1 ≤ ((5 : K) / 2) * ((5 : K) / 2)
    · exact h
    · have hlt : ((5 : K) / 2) * ((5 : K) / 2) < 2 * ((5 : K) / 2) + 1 := by grind
      have hmul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hlt h4pos
      have hlhs : ((5 : K) / 2) * ((5 : K) / 2) * 4 = 25 := by grind
      have hrhs : (2 * ((5 : K) / 2) + 1) * 4 = 24 := by grind
      rw [hlhs, hrhs] at hmul
      grind
  rcases k33_free_conductance_bound_sharp N hk33 h1 h1 hfront hfront with ⟨a, b, hle⟩
  exact ⟨a, b, by grind⟩

/-- **Exact Irrational Corollary (`k33_free_conductance_bound_one_plus_sqrt2`)**:
Over any ordered field `K` containing `r = √2` (`0 < r ∧ r * r = 2`), instantiating at
`α = β = 1 + r` gives:
if `N.G` is `K_{3,3}`-minor-free, then there exists `(a, b) ∈ Fin 3 × Fin 3` with
**`C(inA a, inB b) ≤ (1 + √2) * (S_A + S_B)`**. -/
theorem k33_free_conductance_bound_one_plus_sqrt2 {n : Nat} (N : SixTerminalNetwork K n)
    (hk33 : ¬ Nonempty (K33Minor N.G))
    {r : K} (hr_pos : 0 < r) (hr_sq : r * r = 2) :
    ∃ a b : Fin 3, N.conductance (inA a) (inB b) ≤ (1 + r) * (N.S_A + N.S_B) := by
  have h1 : (1 : K) ≤ 1 + r := by grind
  have hfront : 2 * (1 + r) + 1 ≤ (1 + r) * (1 + r) := by
    have heq : (1 + r) * (1 + r) = 2 * (1 + r) + 1 := by grind
    rw [heq]; exact Lean.Grind.Preorder.le_refl _
  rcases k33_free_conductance_bound_sharp N hk33 h1 h1 hfront hfront with ⟨a, b, hle⟩
  exact ⟨a, b, by grind⟩

end SharpMain

end ElectroidK6Sharp
end ReduceIt
