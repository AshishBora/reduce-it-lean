/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.ElectroidK6Half
import ReduceIt.ElectroidSurface

/-!
# Higher-Genus Quantitative Hanani–Tutte, Symplectic-Rank Genus Thresholds, & Flipped Surface Maps (`ElectroidHigherGenus`)

Standalone Lean 4 formalization (zero external dependencies, zero `sorry`s, standard axioms only)
of the breakthroughs from `OPEN-SURFACE-ELECTROID-HT`:

1. **Theorem A1 — Homology-Conditioned Quantitative Hanani–Tutte Master Theorem
   (`surface_homology_conditioned_ht`, `qht_sum_indep_ge_one`)**:
   For any finite homology group `H`, any $r, s \ge 3$, and any homology-conditioned probability
   distribution `(w, prof)` where every homology profile `prof idx` has at least `N_min`
   odd-crossing $K_{3,3}$ subgraphs (each obeying `ElectroidK6Half.quantitative_hanani_tutte`):
   $$N_{\min} \cdot m^2 \;\le\; 2(r - 2)(s - 2)\, S_A S_B.$$
2. **Theorem A2 — Direct Sharp $\mathbb{RP}^2$ $K_{3,5}$ & $K_{3,6}$ Geometric-Mean Bounds & Exact
   $K_{3,s}$ Formula (`rp2_k3s_exact_odd_count`, `rp2_k35_direct_bound`, `rp2_k36_direct_bound`)**:
   - Exact closed-form count on $\mathbb{RP}^2$: for all $s \ge 3$ and `h : Fin 3 → Fin s → Bool`,
     $$N_{\text{odd}}^{\mathbb{RP}^2}(K_{3,s}; h) + e_3(n_0, n_1, n_2, n_3) = \binom{s}{3}, \qquad 16\, e_3(n_0, n_1, n_2, n_3) \le s^3.$$
   - Direct $K_{3,5}$ bound ($N_{\min} = 3$, using `ElectroidSurface.rp2_hanani_tutte_k35_ge_3`):
     $$m^2 \le 2\, S_A S_B, \qquad 2 m^2 \le (S_A + S_B)^2.$$
   - Direct $K_{3,6}$ bound ($N_{\min} = 8$):
     $$m^2 \le S_A S_B, \qquad 2 m \le S_A + S_B.$$
3. **Theorem A4 — Universal Symplectic-Rank Genus Threshold Theorem
   (`j_sub_i_sq_eq_id`, `symplectic_rank_genus_threshold`, `symplectic_rank_genus_threshold_strong`,
   `universal_genus_master_bound`)**:
   - Over $\mathbb{F}_2$, $(J_{2\varepsilon+2} - I_{2\varepsilon+2})^2 = I_{2\varepsilon+2}$ for all
     $\varepsilon \ge 0$, so no $2\varepsilon + 2$ vectors in $\mathbb{F}_2^{2\varepsilon}$ can have
     Gram matrix $J_{2\varepsilon+2} - I_{2\varepsilon+2}$.
   - For EVERY closed surface $\Sigma$ of Euler genus $\varepsilon \ge 0$ (any symmetric bilinear
     intersection form on $H_1(\Sigma; \mathbb{Z}_2) \cong \mathbb{F}_2^\varepsilon$), every
     homology profile on $K_{3, 2\varepsilon + 3}$ has at least $2\varepsilon + 1$ (and hence
     $\ge 1$) odd-crossing $K_{3,3}$ subgraphs!
   - Plugging into Theorem A1 cancels $(2\varepsilon + 1)$ identically, yielding the universal
     genus-independent bound $m^2 \le 2 S_A S_B$ (and $m^2 \le 2(2\varepsilon + 1) S_A S_B$) for
     $K_{3, 2\varepsilon + 3}$ on EVERY closed surface $\Sigma$ of Euler genus $\varepsilon$.
4. **Theorem A3 — Toroidal $\mathbb{Z}_2$-HT Dichotomy
   (`torus_k45_even_exists`, `torus_k37_min_odd_ge_5`, `torus_k37_direct_bound`)**:
   - `torus_k45_even_exists`: Explicit $4 \times 5$ matrix over $\mathbb{F}_2^2$ with **0 / 40**
     odd-crossing $K_{3,3}$ subgraphs on $\mathbb{T}^2$ (kernel-verified by `decide`).
   - `torus_k37_min_odd_ge_5` & `torus_k37_direct_bound`: Every homology profile on $K_{3,7}$ on
     $\mathbb{T}^2$ has $\ge 5$ odd-crossing $K_{3,3}$ subgraphs (instant corollary of Theorem A4
     at $\varepsilon = 2$), giving $m^2 \le 2 S_A S_B$ and $2 m^2 \le (S_A + S_B)^2$ directly on
     $\mathbb{T}^2$!
5. **Target B — Pachner-Flipped Hub-Chain Triangulations
   (`k7RP2FlipMap`, `k7RP2FlipMap_verified`, `k8T2FlipMap`, `k8T2FlipMap_verified`)**:
   - `k7RP2FlipMap` (`11v-FLIP`): $V = 11, E = 30, F = 20, \chi = 1$, kernel-verified `SignedCombMap` on $\mathbb{RP}^2$.
   - `k8T2FlipMap` (`12v-FLIP`): $V = 12, E = 36, F = 24, \chi = 0$, kernel-verified orientable `CombMap` on $\mathbb{T}^2$.
-/

set_option autoImplicit false

universe u

namespace ReduceIt
namespace ElectroidHigherGenus

open ElectroidSurface
open ElectroidK6Half

/-! ### 1. Ordered Field & Triple-Sum Helpers -/

section FieldHelpers

variable {K : Type u} [Lean.Grind.Field K]

private theorem sumFin_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    ElectroidSurface.sumFin n f = ElectroidSurface.sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ElectroidSurface.sumFin, h (Fin.last n)]
    rw [ih (fun i => h i.castSucc)]

private theorem sumFin_zero (n : Nat) : ElectroidSurface.sumFin n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ElectroidSurface.sumFin, ih]; grind

private theorem sumFin_add {n : Nat} (f g : Fin n → K) :
    ElectroidSurface.sumFin n (fun i => f i + g i) =
      ElectroidSurface.sumFin n f + ElectroidSurface.sumFin n g := by
  induction n with
  | zero => simp only [ElectroidSurface.sumFin]; grind
  | succ n ih => simp only [ElectroidSurface.sumFin, ih]; grind

private theorem sumFin_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    ElectroidSurface.sumFin n (fun i => c * f i) = c * ElectroidSurface.sumFin n f := by
  induction n with
  | zero => simp only [ElectroidSurface.sumFin]; grind
  | succ n ih => simp only [ElectroidSurface.sumFin, ih]; grind

private theorem sumFin_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    ElectroidSurface.sumFin n (fun i => f i * c) = ElectroidSurface.sumFin n f * c := by
  induction n with
  | zero => simp only [ElectroidSurface.sumFin]; grind
  | succ n ih => simp only [ElectroidSurface.sumFin, ih]; grind

private theorem sumFin_const (n : Nat) (c : K) :
    ElectroidSurface.sumFin n (fun _ => c) = natK n * c := by
  induction n with
  | zero => simp only [ElectroidSurface.sumFin, natK]; grind
  | succ n ih => simp only [ElectroidSurface.sumFin, natK, ih]; grind

private theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → K) :
    ElectroidSurface.sumFin m (fun i => ElectroidSurface.sumFin n (fun j => f i j)) =
      ElectroidSurface.sumFin n (fun j => ElectroidSurface.sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp only [ElectroidSurface.sumFin]; exact (sumFin_zero n).symm
  | succ m ih =>
    simp only [ElectroidSurface.sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

private theorem sumFin_ite_eq {n : Nat} (a : Fin n) (c : K) :
    ElectroidSurface.sumFin n (fun i => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [ElectroidSurface.sumFin]
    by_cases ha : a = Fin.last n
    · subst ha
      have h0 : ElectroidSurface.sumFin n (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => (0 : K)) (fun i => by
          have hne : i.castSucc ≠ Fin.last n := fun h => by
            have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
          simp [hne])]
        exact sumFin_zero n
      rw [h0]; simp only [↓reduceIte]; grind
    · have hlt : a.val < n := by
        have := a.isLt; have : a.val ≠ n := fun h => ha (Fin.ext h); omega
      let a' : Fin n := ⟨a.val, hlt⟩
      have ha_eq : a'.castSucc = a := Fin.ext rfl
      have hrec : ElectroidSurface.sumFin n (fun i : Fin n => if i.castSucc = a then c else 0) = c := by
        rw [← ha_eq]
        rw [sumFin_congr (g := fun i : Fin n => if i = a' then c else 0) (fun i => by
          by_cases hi : i = a'
          · subst hi; simp
          · have hne : i.castSucc ≠ a'.castSucc := fun h => hi (Fin.ext (by
              have := congrArg Fin.val h; simpa [Fin.castSucc] using this))
            simp [hi, hne])]
        exact ih a'
      rw [hrec]
      have hne : Fin.last n ≠ a := Ne.symm ha
      simp only [hne, ↓reduceIte]; grind

private theorem sumFin_ite_ne2_const {n : Nat} {a b : Fin n} (hab : a ≠ b) (c : K) :
    ElectroidSurface.sumFin n (fun i => if i ≠ a ∧ i ≠ b then c else 0) = (natK n - 2) * c := by
  have hsplit : ElectroidSurface.sumFin n (fun i =>
      (if i ≠ a ∧ i ≠ b then c else 0) + (if i = a then c else 0) + (if i = b then c else 0)) =
      ElectroidSurface.sumFin n (fun _ => c) := by
    apply sumFin_congr; intro i
    by_cases ha : i = a
    · subst ha; simp [hab]; grind
    · by_cases hb : i = b
      · subst hb; simp [ha]; grind
      · simp [ha, hb]; grind
  rw [sumFin_add, sumFin_add, sumFin_ite_eq, sumFin_ite_eq, sumFin_const] at hsplit
  grind

private theorem natK_add (a b : Nat) : natK (K := K) (a + b) = natK a + natK b := by
  induction b with
  | zero => simp [natK]; grind
  | succ b ih =>
    have : a + (b + 1) = (a + b) + 1 := by omega
    rw [this, natK, natK, ih]; grind

private theorem natK_sumFinNat {n : Nat} (f : Fin n → Nat) :
    natK (K := K) (sumFinNat n f) = ElectroidSurface.sumFin n (fun i => natK (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat, ElectroidSurface.sumFin, natK_add, ih]

/-- Sum over all strictly increasing triples `i < j < k` in `Fin n`. -/
def sumStrictTriples (n : Nat) (g : Fin n → Fin n → Fin n → K) : K :=
  ElectroidSurface.sumFin n (fun i =>
    ElectroidSurface.sumFin n (fun j =>
      ElectroidSurface.sumFin n (fun k =>
        if i.val < j.val ∧ j.val < k.val then g i j k else 0)))

/-- Key double-counting identity: summing `f i j + f i k + f j k` over all strictly increasing
triples `i < j < k` in `Fin n` equals `(n - 2) * sumPairs n f`. -/
private theorem sumStrictTriples_pairs {n : Nat} (f : Fin n → Fin n → K) :
    sumStrictTriples n (fun i j k => f i j + f i k + f j k) =
      (natK n - 2) * sumPairs n f := by
  unfold sumStrictTriples sumPairs
  -- Split into 3 sums corresponding to (i,j), (i,k), (j,k)
  have hsplit :
      ElectroidSurface.sumFin n (fun i => ElectroidSurface.sumFin n (fun j =>
        ElectroidSurface.sumFin n (fun k =>
          if i.val < j.val ∧ j.val < k.val then f i j + f i k + f j k else 0))) =
      ElectroidSurface.sumFin n (fun i => ElectroidSurface.sumFin n (fun j =>
        ElectroidSurface.sumFin n (fun k =>
          if i.val < j.val ∧ j.val < k.val then f i j else 0))) +
      ElectroidSurface.sumFin n (fun i => ElectroidSurface.sumFin n (fun j =>
        ElectroidSurface.sumFin n (fun k =>
          if i.val < j.val ∧ j.val < k.val then f i k else 0))) +
      ElectroidSurface.sumFin n (fun i => ElectroidSurface.sumFin n (fun j =>
        ElectroidSurface.sumFin n (fun k =>
          if i.val < j.val ∧ j.val < k.val then f j k else 0))) := by
    rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro i
    rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro j
    rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro k
    split <;> grind
  rw [hsplit]
  -- Reindex sum 2: (i, j, k) → (u = i, v = k, w = j)
  have h2 :
      ElectroidSurface.sumFin n (fun i => ElectroidSurface.sumFin n (fun j =>
        ElectroidSurface.sumFin n (fun k =>
          if i.val < j.val ∧ j.val < k.val then f i k else 0))) =
      ElectroidSurface.sumFin n (fun u => ElectroidSurface.sumFin n (fun v =>
        ElectroidSurface.sumFin n (fun w =>
          if u.val < w.val ∧ w.val < v.val then f u v else 0))) := by
    apply sumFin_congr; intro u
    rw [sumFin_comm]
  -- Reindex sum 3: (i, j, k) → (u = j, v = k, w = i)
  have h3 :
      ElectroidSurface.sumFin n (fun i => ElectroidSurface.sumFin n (fun j =>
        ElectroidSurface.sumFin n (fun k =>
          if i.val < j.val ∧ j.val < k.val then f j k else 0))) =
      ElectroidSurface.sumFin n (fun u => ElectroidSurface.sumFin n (fun v =>
        ElectroidSurface.sumFin n (fun w =>
          if w.val < u.val ∧ u.val < v.val then f u v else 0))) := by
    rw [sumFin_comm]
    apply sumFin_congr; intro u
    rw [sumFin_comm]
  rw [h2, h3, ← sumFin_add, ← sumFin_add, ← sumFin_mul_left]
  apply sumFin_congr; intro u
  rw [← sumFin_add, ← sumFin_add, ← sumFin_mul_left]
  apply sumFin_congr; intro v
  rw [← sumFin_add, ← sumFin_add]
  by_cases huv : u.val < v.val
  · rw [if_pos huv]
    have hne : u ≠ v := fun h => by subst h; omega
    have hcongr : ElectroidSurface.sumFin n (fun w =>
        (if u.val < v.val ∧ v.val < w.val then f u v else 0) +
        (if u.val < w.val ∧ w.val < v.val then f u v else 0) +
        (if w.val < u.val ∧ u.val < v.val then f u v else 0)) =
        ElectroidSurface.sumFin n (fun w => if w ≠ u ∧ w ≠ v then f u v else 0) := by
      apply sumFin_congr; intro w
      by_cases hwu : w = u
      · subst hwu; simp; grind
      · by_cases hwv : w = v
        · subst hwv; simp; grind
        · have hne1 : w.val ≠ u.val := fun h => hwu (Fin.ext h)
          have hne2 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
          have h1 : (if w ≠ u ∧ w ≠ v then f u v else 0) = f u v := if_pos ⟨hwu, hwv⟩
          rw [h1]
          by_cases c1 : v.val < w.val
          · have c2 : ¬(u.val < w.val ∧ w.val < v.val) := by omega
            have c3 : ¬(w.val < u.val ∧ u.val < v.val) := by omega
            simp [huv, c1, c2]; grind
          · by_cases c2 : u.val < w.val
            · have c1' : ¬(u.val < v.val ∧ v.val < w.val) := by omega
              have c2' : u.val < w.val ∧ w.val < v.val := by omega
              have c3 : ¬(w.val < u.val ∧ u.val < v.val) := by omega
              simp [c1', c2', c3]; grind
            · have c1' : ¬(u.val < v.val ∧ v.val < w.val) := by omega
              have c2' : ¬(u.val < w.val ∧ w.val < v.val) := by omega
              have c3 : w.val < u.val ∧ u.val < v.val := by omega
              simp [c2', c3]; grind
    rw [hcongr, sumFin_ite_ne2_const hne (f u v)]
  · rw [if_neg huv]
    have h0 : ElectroidSurface.sumFin n (fun w =>
        (if u.val < v.val ∧ v.val < w.val then f u v else 0) +
        (if u.val < w.val ∧ w.val < v.val then f u v else 0) +
        (if w.val < u.val ∧ u.val < v.val then f u v else 0)) =
        ElectroidSurface.sumFin n (fun _ => (0 : K)) := by
      apply sumFin_congr; intro w
      have c1 : ¬(u.val < v.val ∧ v.val < w.val) := by omega
      have c2 : ¬(u.val < w.val ∧ w.val < v.val) := by omega
      have c3 : ¬(w.val < u.val ∧ u.val < v.val) := by omega
      simp [c1, c2, c3]; grind
    rw [h0, sumFin_zero]; grind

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
  rw [h1, h2] at h; exact h

private theorem mul_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := mul_le_mul_of_nonneg_left hb ha
  have h0 : a * 0 = 0 := Lean.Grind.Semiring.mul_zero a
  rw [h0] at h; exact h

private theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hb ha
  have h0 : a * 0 = 0 := Lean.Grind.Semiring.mul_zero a
  rw [h0] at h; exact h

private theorem le_of_mul_le_mul_left {a b c : K} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  have hlt : b < a := by grind
  have hmul : c * b < c * a := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hlt hc
  grind

private theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact mul_nonneg ha ha
  · have hneg : 0 ≤ -a := by grind
    have h := mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by grind
    rw [heq] at h; exact h

private theorem natK_mono {a b : Nat} (h : a ≤ b) : natK (K := K) a ≤ natK b := by
  have h1 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  induction h with
  | refl => exact Lean.Grind.Preorder.le_refl _
  | step _ ih => simp only [natK]; grind

private theorem natK_nonneg (n : Nat) : (0 : K) ≤ natK n := by
  simpa [natK] using natK_mono (K := K) (Nat.zero_le n)

private theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) :
    ElectroidSurface.sumFin n f ≤ ElectroidSurface.sumFin n g := by
  induction n with
  | zero => exact Lean.Grind.Preorder.le_refl _
  | succ n ih =>
    simp only [ElectroidSurface.sumFin]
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

/-- AM-GM consequences from `m^2 ≤ 2 * S_A * S_B` and `m^2 ≤ S_A * S_B`. -/
private theorem two_sq_le_sum_sq_of_sq_le_two_mul {m SA SB : K}
    (h : m * m ≤ 2 * SA * SB) :
    2 * (m * m) ≤ (SA + SB) * (SA + SB) := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h2 : 2 * (m * m) ≤ 2 * (2 * SA * SB) :=
    mul_le_mul_of_nonneg_left h (by grind)
  have hsq := sq_nonneg (SA - SB)
  grind

private theorem two_mul_le_sum_of_sq_le_mul {m SA SB : K}
    (hm : 0 < m) (hSA : 0 ≤ SA) (hSB : 0 ≤ SB)
    (h : m * m ≤ SA * SB) :
    2 * m ≤ SA + SB := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  apply Classical.byContradiction
  intro hnot
  have hlt : SA + SB < 2 * m := by grind
  have hsum_nn : 0 ≤ SA + SB := by grind
  have hsq_lt : (SA + SB) * (SA + SB) < (2 * m) * (2 * m) := by
    have h1 : (SA + SB) * (SA + SB) ≤ (SA + SB) * (2 * m) :=
      mul_le_mul_of_nonneg_left (by grind) hsum_nn
    have h2 : (SA + SB) * (2 * m) < (2 * m) * (2 * m) := by
      have hpos : 0 < 2 * m := mul_pos (by grind) hm
      have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hlt hpos
      have hc : (2 * m) * (SA + SB) = (SA + SB) * (2 * m) :=
        Lean.Grind.CommSemiring.mul_comm _ _
      rw [hc] at this; exact this
    grind
  have hAMGM : 4 * (SA * SB) ≤ (SA + SB) * (SA + SB) := by
    have hsq := sq_nonneg (SA - SB); grind
  have h4 : 4 * (m * m) ≤ 4 * (SA * SB) :=
    mul_le_mul_of_nonneg_left h (by grind)
  grind

end OrderedFieldHelpers

/-! ### 2. Theorem A1 — Homology-Conditioned Quantitative Hanani–Tutte Master Theorem -/

section TheoremA1

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

/-- Bridge from `ElectroidK6Half.quantitative_hanani_tutte`: for any odd-crossing $K_{3,3}$
satisfying `SatisfiesFacet`, the sum of `qVal` over all 18 independent pairs (grouped into the 9
$K_{2,2}$ quads) is at least `1`. -/
theorem qht_sum_indep_ge_one
    (c : Edge → Edge → Bool)
    (hc_symm : ∀ e f : Edge, Indep e f → c e f = c f e)
    (hc_odd : indepPairXor c = true)
    (r : Edge → Edge → K)
    (hr : ∀ e : Edge, SatisfiesFacet e r)
    (hq_nn : ∀ e f : Edge, Indep e f → 0 ≤ qVal c r e f) :
    1 ≤ sumQuad (fun Q =>
      qVal c r (quadPair1 Q).1 (quadPair1 Q).2 +
      qVal c r (quadPair2 Q).1 (quadPair2 Q).2) := by
  have hQHT := quantitative_hanani_tutte c hc_symm hc_odd r hr
  have hle : sumQuad (quadMaxQ c r) ≤
      sumQuad (fun Q =>
        qVal c r (quadPair1 Q).1 (quadPair1 Q).2 +
        qVal c r (quadPair2 Q).1 (quadPair2 Q).2) := by
    unfold sumQuad
    apply sumList_le_sumList
    intro Q _
    unfold quadMaxQ maxK
    have h1 := hq_nn _ _ (quadPair1_indep Q)
    have h2 := hq_nn _ _ (quadPair2_indep Q)
    split <;> grind
  exact Lean.Grind.Preorder.le_trans hQHT hle

/-- Sum of `q` over all 18 unordered independent pairs (9 $K_{2,2}$ quads) of the $K_{3,3}$
subgraph induced by `(a₁, a₂, a₃)` and `(b₁, b₂, b₃)`. -/
def k33IndepSum {r s : Nat}
    (q : (Fin r × Fin s) → (Fin r × Fin s) → K)
    (a₁ a₂ a₃ : Fin r) (b₁ b₂ b₃ : Fin s) : K :=
  let pairQ (u₁ u₂ : Fin r) (v₁ v₂ : Fin s) : K :=
    q (u₁, v₁) (u₂, v₂) + q (u₁, v₂) (u₂, v₁)
  (pairQ a₁ a₂ b₁ b₂ + pairQ a₁ a₂ b₁ b₃ + pairQ a₁ a₂ b₂ b₃) +
  (pairQ a₁ a₃ b₁ b₂ + pairQ a₁ a₃ b₁ b₃ + pairQ a₁ a₃ b₂ b₃) +
  (pairQ a₂ a₃ b₁ b₂ + pairQ a₂ a₃ b₁ b₃ + pairQ a₂ a₃ b₂ b₃)

/-- Number of strictly increasing $K_{3,3}$ subgraphs of $K_{r,s}$ satisfying predicate `P`. -/
def countOddK33 (r s : Nat)
    (P : (Fin r × Fin r × Fin r) → (Fin s × Fin s × Fin s) → Bool) : Nat :=
  sumFinNat r fun a₁ => sumFinNat r fun a₂ => sumFinNat r fun a₃ =>
    sumFinNat s fun b₁ => sumFinNat s fun b₂ => sumFinNat s fun b₃ =>
      if a₁.val < a₂.val ∧ a₂.val < a₃.val ∧ b₁.val < b₂.val ∧ b₂.val < b₃.val ∧
         P (a₁, a₂, a₃) (b₁, b₂, b₃) = true then 1 else 0

/-- **Theorem A1 — Homology-Conditioned Quantitative Hanani–Tutte Master Theorem
(`surface_homology_conditioned_ht`)**:
For any finite homology group `H` (representing $H_1(\Sigma; \mathbb{Z}_2)$), any $r, s \ge 3$,
and any homology-conditioned probability distribution `(w, prof)` where:
- every homology profile `prof idx` has at least `N_min` odd-crossing $K_{3,3}$ subgraphs,
- on every odd-crossing $K_{3,3}$ subgraph, `1 ≤ k33IndepSum (q idx) a₁ a₂ a₃ b₁ b₂ b₃`
  (supplied verbatim by `ElectroidK6Half.quantitative_hanani_tutte` / `qht_sum_indep_ge_one`),
- the unconditional expectation of `q` on every independent pair satisfies the Intersecting-Grove
  Bound `≤ C(a₁, a₂) * C(b₁, b₂) / (m * m)`,

averaging over `idx` via the Law of Total Probability eliminates all dependence on `|H|` and proves:
$$N_{\min} \cdot m^2 \;\le\; 2(r - 2)(s - 2)\, S_A S_B.$$ -/
theorem surface_homology_conditioned_ht
    {r s : Nat} (hr : 3 ≤ r) (hs : 3 ≤ s)
    {H : Type _} {numH : Nat}
    (w : Fin numH → K)
    (hw_nonneg : ∀ idx : Fin numH, 0 ≤ w idx)
    (hw_sum : ElectroidSurface.sumFin numH w = 1)
    (prof : Fin numH → Fin r → Fin s → H)
    (isOdd : (Fin r → Fin s → H) → (Fin r × Fin r × Fin r) → (Fin s × Fin s × Fin s) → Bool)
    (N_min : Nat)
    (hN_min : ∀ idx : Fin numH, N_min ≤ countOddK33 r s (isOdd (prof idx)))
    (q : Fin numH → (Fin r × Fin s) → (Fin r × Fin s) → K)
    (hq_nonneg : ∀ idx a₁ a₂ b₁ b₂, a₁.val < a₂.val → b₁.val < b₂.val →
      0 ≤ q idx (a₁, b₁) (a₂, b₂) ∧ 0 ≤ q idx (a₁, b₂) (a₂, b₁))
    (hq_odd : ∀ idx a₁ a₂ a₃ b₁ b₂ b₃,
      a₁.val < a₂.val → a₂.val < a₃.val → b₁.val < b₂.val → b₂.val < b₃.val →
      isOdd (prof idx) (a₁, a₂, a₃) (b₁, b₂, b₃) = true →
      1 ≤ k33IndepSum (q idx) a₁ a₂ a₃ b₁ b₂ b₃)
    (C : Fin (r + s) → Fin (r + s) → K)
    (m : K) (hm_pos : 0 < m)
    (hGrove : ∀ a₁ a₂ b₁ b₂, a₁.val < a₂.val → b₁.val < b₂.val →
      ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₁) (a₂, b₂)) ≤
        (C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂)) / (m * m) ∧
      ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₂) (a₂, b₁)) ≤
        (C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂)) / (m * m)) :
    natK N_min * (m * m) ≤
      2 * (natK r - 2) * (natK s - 2) * sumA C * sumB C := by
  have h_each : ∀ idx : Fin numH,
      natK (K := K) N_min ≤
        (natK r - 2) * (natK s - 2) *
          sumPairs r (fun a₁ a₂ => sumPairs s (fun b₁ b₂ =>
            q idx (a₁, b₁) (a₂, b₂) + q idx (a₁, b₂) (a₂, b₁))) := by
    intro idx
    have hcnt_le : natK (K := K) N_min ≤ natK (countOddK33 r s (isOdd (prof idx))) :=
      natK_mono (hN_min idx)
    have hcnt_eq : natK (K := K) (countOddK33 r s (isOdd (prof idx))) =
        sumStrictTriples r (fun a₁ a₂ a₃ =>
          sumStrictTriples s (fun b₁ b₂ b₃ =>
            if isOdd (prof idx) (a₁, a₂, a₃) (b₁, b₂, b₃) = true then (1 : K) else 0)) := by
      unfold countOddK33 sumStrictTriples
      simp only [natK_sumFinNat]
      apply sumFin_congr; intro a₁
      apply sumFin_congr; intro a₂
      apply sumFin_congr; intro a₃
      by_cases ha : a₁.val < a₂.val ∧ a₂.val < a₃.val
      · rw [if_pos ha]
        apply sumFin_congr; intro b₁
        apply sumFin_congr; intro b₂
        apply sumFin_congr; intro b₃
        by_cases hb : b₁.val < b₂.val ∧ b₂.val < b₃.val
        · rw [if_pos hb]
          by_cases ho : isOdd (prof idx) (a₁, a₂, a₃) (b₁, b₂, b₃) = true
          · rw [if_pos ⟨ha.1, ha.2, hb.1, hb.2, ho⟩, if_pos ho]; simp [natK]; grind
          · rw [if_neg (fun h' => ho h'.2.2.2.2), if_neg ho]; rfl
        · rw [if_neg hb, if_neg (fun h' => hb ⟨h'.2.2.1, h'.2.2.2.1⟩)]; rfl
      · rw [if_neg ha]
        have h0 : ElectroidSurface.sumFin s (fun b₁ => ElectroidSurface.sumFin s (fun b₂ =>
            ElectroidSurface.sumFin s (fun b₃ =>
              natK (K := K) (if a₁.val < a₂.val ∧ a₂.val < a₃.val ∧ b₁.val < b₂.val ∧
                b₂.val < b₃.val ∧ isOdd (prof idx) (a₁, a₂, a₃) (b₁, b₂, b₃) = true then 1 else 0)))) = 0 := by
          rw [sumFin_congr (g := fun _ => (0 : K)) (fun b₁ => by
            rw [sumFin_congr (g := fun _ => (0 : K)) (fun b₂ => by
              rw [sumFin_congr (g := fun _ => (0 : K)) (fun b₃ => by
                rw [if_neg (fun h' => ha ⟨h'.1, h'.2.1⟩)]; rfl)]
              exact sumFin_zero s)]
            exact sumFin_zero s)]
          exact sumFin_zero s
        exact h0
    have hsum_le :
        sumStrictTriples r (fun a₁ a₂ a₃ =>
          sumStrictTriples s (fun b₁ b₂ b₃ =>
            if isOdd (prof idx) (a₁, a₂, a₃) (b₁, b₂, b₃) = true then (1 : K) else 0)) ≤
        sumStrictTriples r (fun a₁ a₂ a₃ =>
          sumStrictTriples s (fun b₁ b₂ b₃ => k33IndepSum (q idx) a₁ a₂ a₃ b₁ b₂ b₃)) := by
      unfold sumStrictTriples
      apply sumFin_le_sumFin; intro a₁
      apply sumFin_le_sumFin; intro a₂
      apply sumFin_le_sumFin; intro a₃
      split
      · rename_i ha
        apply sumFin_le_sumFin; intro b₁
        apply sumFin_le_sumFin; intro b₂
        apply sumFin_le_sumFin; intro b₃
        split
        · rename_i hb
          dsimp only
          by_cases ho : isOdd (prof idx) (a₁, a₂, a₃) (b₁, b₂, b₃) = true
          · rw [if_pos ho]; exact hq_odd idx a₁ a₂ a₃ b₁ b₂ b₃ ha.1 ha.2 hb.1 hb.2 ho
          · rw [if_neg ho]
            unfold k33IndepSum
            have h11 := hq_nonneg idx a₁ a₂ b₁ b₂ ha.1 hb.1
            have h12 := hq_nonneg idx a₁ a₂ b₁ b₃ ha.1 (Nat.lt_trans hb.1 hb.2)
            have h13 := hq_nonneg idx a₁ a₂ b₂ b₃ ha.1 hb.2
            have h21 := hq_nonneg idx a₁ a₃ b₁ b₂ (Nat.lt_trans ha.1 ha.2) hb.1
            have h22 := hq_nonneg idx a₁ a₃ b₁ b₃ (Nat.lt_trans ha.1 ha.2) (Nat.lt_trans hb.1 hb.2)
            have h23 := hq_nonneg idx a₁ a₃ b₂ b₃ (Nat.lt_trans ha.1 ha.2) hb.2
            have h31 := hq_nonneg idx a₂ a₃ b₁ b₂ ha.2 hb.1
            have h32 := hq_nonneg idx a₂ a₃ b₁ b₃ ha.2 (Nat.lt_trans hb.1 hb.2)
            have h33 := hq_nonneg idx a₂ a₃ b₂ b₃ ha.2 hb.2
            grind
        · exact Lean.Grind.Preorder.le_refl _
      · exact Lean.Grind.Preorder.le_refl _
    -- Evaluate the RHS via `sumStrictTriples_pairs` on B then on A!
    let P : Fin r → Fin r → Fin s → Fin s → K := fun a₁ a₂ b₁ b₂ =>
      q idx (a₁, b₁) (a₂, b₂) + q idx (a₁, b₂) (a₂, b₁)
    have hRHS_eq :
        sumStrictTriples r (fun a₁ a₂ a₃ =>
          sumStrictTriples s (fun b₁ b₂ b₃ => k33IndepSum (q idx) a₁ a₂ a₃ b₁ b₂ b₃)) =
        (natK r - 2) * (natK s - 2) *
          sumPairs r (fun a₁ a₂ => sumPairs s (fun b₁ b₂ => P a₁ a₂ b₁ b₂)) := by
      have hinner : ∀ a₁ a₂ a₃ : Fin r,
          sumStrictTriples s (fun b₁ b₂ b₃ => k33IndepSum (q idx) a₁ a₂ a₃ b₁ b₂ b₃) =
          (natK s - 2) *
            (sumPairs s (fun b₁ b₂ => P a₁ a₂ b₁ b₂) +
             sumPairs s (fun b₁ b₂ => P a₁ a₃ b₁ b₂) +
             sumPairs s (fun b₁ b₂ => P a₂ a₃ b₁ b₂)) := by
        intro a₁ a₂ a₃
        have hsplitB :
            sumStrictTriples s (fun b₁ b₂ b₃ => k33IndepSum (q idx) a₁ a₂ a₃ b₁ b₂ b₃) =
            sumStrictTriples s (fun b₁ b₂ b₃ => P a₁ a₂ b₁ b₂ + P a₁ a₂ b₁ b₃ + P a₁ a₂ b₂ b₃) +
            sumStrictTriples s (fun b₁ b₂ b₃ => P a₁ a₃ b₁ b₂ + P a₁ a₃ b₁ b₃ + P a₁ a₃ b₂ b₃) +
            sumStrictTriples s (fun b₁ b₂ b₃ => P a₂ a₃ b₁ b₂ + P a₂ a₃ b₁ b₃ + P a₂ a₃ b₂ b₃) := by
          unfold sumStrictTriples k33IndepSum P
          rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro b₁
          rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro b₂
          rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro b₃
          split <;> grind
        rw [hsplitB, sumStrictTriples_pairs, sumStrictTriples_pairs, sumStrictTriples_pairs]
        grind
      have hcongrA :
          sumStrictTriples r (fun a₁ a₂ a₃ =>
            sumStrictTriples s (fun b₁ b₂ b₃ => k33IndepSum (q idx) a₁ a₂ a₃ b₁ b₂ b₃)) =
          (natK s - 2) *
            sumStrictTriples r (fun a₁ a₂ a₃ =>
              sumPairs s (fun b₁ b₂ => P a₁ a₂ b₁ b₂) +
              sumPairs s (fun b₁ b₂ => P a₁ a₃ b₁ b₂) +
              sumPairs s (fun b₁ b₂ => P a₂ a₃ b₁ b₂)) := by
        unfold sumStrictTriples
        rw [← sumFin_mul_left]; apply sumFin_congr; intro a₁
        rw [← sumFin_mul_left]; apply sumFin_congr; intro a₂
        rw [← sumFin_mul_left]; apply sumFin_congr; intro a₃
        split
        · exact hinner a₁ a₂ a₃
        · grind
      rw [hcongrA, sumStrictTriples_pairs]
      grind
    rw [hcnt_eq] at hcnt_le
    rw [hRHS_eq] at hsum_le
    exact Lean.Grind.Preorder.le_trans hcnt_le hsum_le
  -- Average `h_each` over `idx : Fin numH` with weights `w idx`!
  have hAvg :
      ElectroidSurface.sumFin numH (fun idx => w idx * natK (K := K) N_min) ≤
      ElectroidSurface.sumFin numH (fun idx =>
        w idx * ((natK r - 2) * (natK s - 2) *
          sumPairs r (fun a₁ a₂ => sumPairs s (fun b₁ b₂ =>
            q idx (a₁, b₁) (a₂, b₂) + q idx (a₁, b₂) (a₂, b₁))))) :=
    sumFin_le_sumFin (fun idx => mul_le_mul_of_nonneg_left (h_each idx) (hw_nonneg idx))
  have hAvgL : ElectroidSurface.sumFin numH (fun idx => w idx * natK (K := K) N_min) = natK N_min := by
    rw [sumFin_mul_right, hw_sum]; grind
  -- Swap `sumFin numH` inside `sumPairs r` and `sumPairs s`!
  have hAvgR :
      ElectroidSurface.sumFin numH (fun idx =>
        w idx * ((natK r - 2) * (natK s - 2) *
          sumPairs r (fun a₁ a₂ => sumPairs s (fun b₁ b₂ =>
            q idx (a₁, b₁) (a₂, b₂) + q idx (a₁, b₂) (a₂, b₁))))) =
      (natK r - 2) * (natK s - 2) *
        sumPairs r (fun a₁ a₂ => sumPairs s (fun b₁ b₂ =>
          ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₁) (a₂, b₂)) +
          ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₂) (a₂, b₁)))) := by
    have hfac1 :
        ElectroidSurface.sumFin numH (fun idx =>
          w idx * ((natK r - 2) * (natK s - 2) *
            sumPairs r (fun a₁ a₂ => sumPairs s (fun b₁ b₂ =>
              q idx (a₁, b₁) (a₂, b₂) + q idx (a₁, b₂) (a₂, b₁))))) =
        (natK r - 2) * (natK s - 2) *
          ElectroidSurface.sumFin numH (fun idx =>
            w idx * sumPairs r (fun a₁ a₂ => sumPairs s (fun b₁ b₂ =>
              q idx (a₁, b₁) (a₂, b₂) + q idx (a₁, b₂) (a₂, b₁)))) := by
      rw [← sumFin_mul_left]; apply sumFin_congr; intro idx; grind
    rw [hfac1]; congr 1
    -- Push `w idx` inside `sumPairs r` and `sumPairs s`, then commute `sumFin numH`
    have hpush : ∀ idx : Fin numH,
        w idx * sumPairs r (fun a₁ a₂ => sumPairs s (fun b₁ b₂ =>
          q idx (a₁, b₁) (a₂, b₂) + q idx (a₁, b₂) (a₂, b₁))) =
        sumPairs r (fun a₁ a₂ => sumPairs s (fun b₁ b₂ =>
          w idx * q idx (a₁, b₁) (a₂, b₂) + w idx * q idx (a₁, b₂) (a₂, b₁))) := by
      intro idx; unfold sumPairs
      rw [← sumFin_mul_left]; apply sumFin_congr; intro a₁
      rw [← sumFin_mul_left]; apply sumFin_congr; intro a₂
      split
      · rw [← sumFin_mul_left]; apply sumFin_congr; intro b₁
        rw [← sumFin_mul_left]; apply sumFin_congr; intro b₂
        split <;> grind
      · grind
    rw [sumFin_congr hpush]
    unfold sumPairs
    rw [sumFin_comm]; apply sumFin_congr; intro a₁
    rw [sumFin_comm]; apply sumFin_congr; intro a₂
    by_cases ha : a₁.val < a₂.val
    · simp only [ha, ↓reduceIte]
      rw [sumFin_comm]; apply sumFin_congr; intro b₁
      rw [sumFin_comm]; apply sumFin_congr; intro b₂
      by_cases hb : b₁.val < b₂.val
      · simp only [hb, ↓reduceIte]; exact sumFin_add _ _
      · simp only [hb, ↓reduceIte]; exact sumFin_zero numH
    · simp only [ha, ↓reduceIte]; exact sumFin_zero numH
  rw [hAvgL, hAvgR] at hAvg
  -- Apply the Intersecting-Grove Bound `hGrove`!
  have hGrove_sum :
      sumPairs r (fun a₁ a₂ => sumPairs s (fun b₁ b₂ =>
        ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₁) (a₂, b₂)) +
        ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₂) (a₂, b₁)))) ≤
      sumPairs r (fun a₁ a₂ => sumPairs s (fun b₁ b₂ =>
        2 * ((C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂)) / (m * m)))) := by
    unfold sumPairs
    apply sumFin_le_sumFin; intro a₁
    apply sumFin_le_sumFin; intro a₂
    split
    · rename_i ha
      apply sumFin_le_sumFin; intro b₁
      apply sumFin_le_sumFin; intro b₂
      split
      · rename_i hb
        have hg := hGrove a₁ a₂ b₁ b₂ ha hb
        grind
      · exact Lean.Grind.Preorder.le_refl _
    · exact Lean.Grind.Preorder.le_refl _
  -- Factor `sumPairs r (sumPairs s ...)` as `2 * sumA C * sumB C / (m * m)`
  have hFactor :
      sumPairs r (fun a₁ a₂ => sumPairs s (fun b₁ b₂ =>
        2 * ((C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂)) / (m * m)))) =
      (2 * sumA C * sumB C) / (m * m) := by
    unfold sumA sumB sumPairs
    have hdiv_eq : ∀ x y : K, x / y = x * y⁻¹ := Lean.Grind.Field.div_eq_mul_inv
    simp only [hdiv_eq]
    have hinner : ∀ a₁ a₂ : Fin r,
        ElectroidSurface.sumFin s (fun b₁ => ElectroidSurface.sumFin s (fun b₂ =>
          if b₁.val < b₂.val then 2 * (C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂) * (m * m)⁻¹) else 0)) =
        (2 * C (inlA a₁) (inlA a₂) * (m * m)⁻¹) *
          ElectroidSurface.sumFin s (fun b₁ => ElectroidSurface.sumFin s (fun b₂ =>
            if b₁.val < b₂.val then C (inrB b₁) (inrB b₂) else 0)) := by
      intro a₁ a₂
      rw [← sumFin_mul_left]; apply sumFin_congr; intro b₁
      rw [← sumFin_mul_left]; apply sumFin_congr; intro b₂
      split <;> grind
    have houter :
        ElectroidSurface.sumFin r (fun a₁ => ElectroidSurface.sumFin r (fun a₂ =>
          if a₁.val < a₂.val then
            (2 * C (inlA a₁) (inlA a₂) * (m * m)⁻¹) *
              ElectroidSurface.sumFin s (fun b₁ => ElectroidSurface.sumFin s (fun b₂ =>
                if b₁.val < b₂.val then C (inrB b₁) (inrB b₂) else 0))
          else 0)) =
        (2 * ElectroidSurface.sumFin r (fun a₁ => ElectroidSurface.sumFin r (fun a₂ =>
          if a₁.val < a₂.val then C (inlA a₁) (inlA a₂) else 0)) *
         ElectroidSurface.sumFin s (fun b₁ => ElectroidSurface.sumFin s (fun b₂ =>
          if b₁.val < b₂.val then C (inrB b₁) (inrB b₂) else 0))) * (m * m)⁻¹ := by
      let SB := ElectroidSurface.sumFin s (fun b₁ => ElectroidSurface.sumFin s (fun b₂ =>
        if b₁.val < b₂.val then C (inrB b₁) (inrB b₂) else 0))
      let SA := ElectroidSurface.sumFin r (fun a₁ => ElectroidSurface.sumFin r (fun a₂ =>
        if a₁.val < a₂.val then C (inlA a₁) (inlA a₂) else 0))
      have hre : (2 * SA * SB) * (m * m)⁻¹ = (2 * SB * (m * m)⁻¹) * SA := by grind
      change ElectroidSurface.sumFin r (fun a₁ => ElectroidSurface.sumFin r (fun a₂ =>
          if a₁.val < a₂.val then (2 * C (inlA a₁) (inlA a₂) * (m * m)⁻¹) * SB else 0)) =
        (2 * SA * SB) * (m * m)⁻¹
      rw [hre]
      dsimp only [SA]
      rw [← sumFin_mul_left]; apply sumFin_congr; intro a₁
      rw [← sumFin_mul_left]; apply sumFin_congr; intro a₂
      split <;> grind
    have hcongr :
        ElectroidSurface.sumFin r (fun a₁ => ElectroidSurface.sumFin r (fun a₂ =>
          if a₁.val < a₂.val then
            ElectroidSurface.sumFin s (fun b₁ => ElectroidSurface.sumFin s (fun b₂ =>
              if b₁.val < b₂.val then 2 * (C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂) * (m * m)⁻¹) else 0))
          else 0)) =
        ElectroidSurface.sumFin r (fun a₁ => ElectroidSurface.sumFin r (fun a₂ =>
          if a₁.val < a₂.val then
            (2 * C (inlA a₁) (inlA a₂) * (m * m)⁻¹) *
              ElectroidSurface.sumFin s (fun b₁ => ElectroidSurface.sumFin s (fun b₂ =>
                if b₁.val < b₂.val then C (inrB b₁) (inrB b₂) else 0))
          else 0)) := by
      apply sumFin_congr; intro a₁; apply sumFin_congr; intro a₂
      split
      · exact hinner a₁ a₂
      · rfl
    rw [hcongr, houter]
  have hsub_nn : ∀ n : Nat, 3 ≤ n → (0 : K) ≤ natK n - 2 := by
    intro n hn
    have h2 : (2 : K) = natK 2 := by simp [natK]; grind
    have hle : natK (K := K) 2 ≤ natK n := natK_mono (by omega)
    rw [← h2] at hle; grind
  have hcoeff_nn : (0 : K) ≤ (natK r - 2) * (natK s - 2) :=
    mul_nonneg (hsub_nn r hr) (hsub_nn s hs)
  have hStep := Lean.Grind.Preorder.le_trans hAvg
    (mul_le_mul_of_nonneg_left (by rw [hFactor] at hGrove_sum; exact hGrove_sum) hcoeff_nn)
  have hm2_pos : 0 < m * m := mul_pos hm_pos hm_pos
  have hm2_ne : m * m ≠ 0 := by grind
  have hmul := mul_le_mul_of_nonneg_right hStep (by grind : (0 : K) ≤ m * m)
  have hR : ((natK r - 2) * (natK s - 2) * ((2 * sumA C * sumB C) / (m * m))) * (m * m) =
      2 * (natK r - 2) * (natK s - 2) * sumA C * sumB C := by
    rw [Lean.Grind.Field.div_eq_mul_inv]; grind
  rw [hR] at hmul
  exact hmul

end TheoremA1

/-! ### 3. Theorem A2 — Exact $\mathbb{RP}^2$ $K_{3,s}$ Odd-Count Formula & Direct $K_{3,5}$ / $K_{3,6}$ Bounds -/

section TheoremA2

/-- Gauge-fixed 2-bit column type `(h(1, b) ⊕ h(0, b), h(2, b) ⊕ h(0, b))` of column `b`. -/
def rp2ColType {s : Nat} (h : Fin 3 → Fin s → Bool) (b : Fin s) : Bool × Bool :=
  (xor (h 1 b) (h 0 b), xor (h 2 b) (h 0 b))

/-- Exact 3-distinct-types characterization: a $K_{3,3}$ subgraph on $\mathbb{RP}^2$ has EVEN
crossing parity (`k33QuadForm h = true`) iff its 3 gauge-fixed column types in `Bool × Bool`
are pairwise distinct! -/
theorem k33QuadForm_eq_true_iff_distinct_colTypes (h : Fin 3 → Fin 3 → Bool) :
    k33QuadForm h = true ↔
      rp2ColType h 0 ≠ rp2ColType h 1 ∧
      rp2ColType h 0 ≠ rp2ColType h 2 ∧
      rp2ColType h 1 ≠ rp2ColType h 2 := by
  unfold k33QuadForm rp2ColType
  generalize h 0 0 = a00; generalize h 0 1 = a01; generalize h 0 2 = a02
  generalize h 1 0 = a10; generalize h 1 1 = a11; generalize h 1 2 = a12
  generalize h 2 0 = a20; generalize h 2 1 = a21; generalize h 2 2 = a22
  revert a00 a01 a02 a10 a11 a12 a20 a21 a22; decide

/-- Number of columns in `Fin s` having gauge-fixed type `t : Bool × Bool`. -/
def rp2TypeCount {s : Nat} (h : Fin 3 → Fin s → Bool) (t : Bool × Bool) : Nat :=
  sumFinNat s (fun b => if rp2ColType h b = t then 1 else 0)

/-- Number of odd-crossing $K_{3,3}$ subgraphs of $K_{3,s}$ on $\mathbb{RP}^2$. -/
def oddK33CountRP2K3s (s : Nat) (h : Fin 3 → Fin s → Bool) : Nat :=
  sumFinNat s fun b₁ => sumFinNat s fun b₂ => sumFinNat s fun b₃ =>
    if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧
       k33QuadForm (fun a j =>
         h a (match j with | 0 => b₁ | 1 => b₂ | 2 => b₃)) = false
    then 1 else 0

/-- Number of even-crossing $K_{3,3}$ subgraphs of $K_{3,s}$ on $\mathbb{RP}^2$. -/
def evenK33CountRP2K3s (s : Nat) (h : Fin 3 → Fin s → Bool) : Nat :=
  sumFinNat s fun b₁ => sumFinNat s fun b₂ => sumFinNat s fun b₃ =>
    if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧
       k33QuadForm (fun a j =>
         h a (match j with | 0 => b₁ | 1 => b₂ | 2 => b₃)) = true
    then 1 else 0

private theorem sumFinNat_congr' {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat n f = sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat, h (Fin.last n)]
    rw [ih (fun i => h i.castSucc)]

private theorem sumFinNat_add' {n : Nat} (f g : Fin n → Nat) :
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinNat, ih]; omega

private theorem sumFinNat_zero' (n : Nat) : sumFinNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinNat, ih]

private theorem sumFinNat_const' (n c : Nat) : sumFinNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => simp only [sumFinNat, ih, Nat.succ_mul]

private theorem sumFinNat_mul_left' {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFinNat n (fun i => c * f i) = c * sumFinNat n f := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => simp only [sumFinNat, ih, Nat.mul_add]

private theorem sumFinNat_comm' {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFinNat m (fun i => sumFinNat n (fun j => f i j)) =
      sumFinNat n (fun j => sumFinNat m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumFinNat]; exact (sumFinNat_zero' n).symm
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih (fun i j => f i.castSucc j), ← sumFinNat_add']

private theorem sumFinNat_strictTriples_one (s : Nat) :
    sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
      if b₁.val < b₂.val ∧ b₂.val < b₃.val then 1 else 0))) = s * (s - 1) * (s - 2) / 6 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hsplit :
        sumFinNat (s + 1) (fun b₁ => sumFinNat (s + 1) (fun b₂ => sumFinNat (s + 1) (fun b₃ =>
          if b₁.val < b₂.val ∧ b₂.val < b₃.val then 1 else 0))) =
        sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
          if b₁.val < b₂.val ∧ b₂.val < b₃.val then 1 else 0))) +
        sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => if b₁.val < b₂.val then 1 else 0)) := by
      change sumFinNat s (fun b₁ => sumFinNat (s + 1) (fun b₂ => sumFinNat (s + 1) (fun b₃ =>
          if b₁.castSucc.val < b₂.val ∧ b₂.val < b₃.val then 1 else 0))) +
        sumFinNat (s + 1) (fun b₂ => sumFinNat (s + 1) (fun b₃ =>
          if (Fin.last s).val < b₂.val ∧ b₂.val < b₃.val then 1 else 0)) = _
      have hlast1 : sumFinNat (s + 1) (fun b₂ => sumFinNat (s + 1) (fun b₃ =>
          if (Fin.last s).val < b₂.val ∧ b₂.val < b₃.val then 1 else 0)) = 0 := by
        rw [sumFinNat_congr' (g := fun _ => 0) (fun b₂ => by
          rw [sumFinNat_congr' (g := fun _ => 0) (fun b₃ => by
            have := b₂.isLt; simp [Fin.last]; omega)]
          exact sumFinNat_zero' _)]
        exact sumFinNat_zero' _
      rw [hlast1, Nat.add_zero, ← sumFinNat_add']
      apply sumFinNat_congr'; intro b₁
      change sumFinNat s (fun b₂ => sumFinNat (s + 1) (fun b₃ =>
          if b₁.castSucc.val < b₂.castSucc.val ∧ b₂.castSucc.val < b₃.val then 1 else 0)) +
        sumFinNat (s + 1) (fun b₃ =>
          if b₁.castSucc.val < (Fin.last s).val ∧ (Fin.last s).val < b₃.val then 1 else 0) = _
      have hlast2 : sumFinNat (s + 1) (fun b₃ =>
          if b₁.castSucc.val < (Fin.last s).val ∧ (Fin.last s).val < b₃.val then 1 else 0) = 0 := by
        rw [sumFinNat_congr' (g := fun _ => 0) (fun b₃ => by
          have := b₃.isLt; simp [Fin.last]; omega)]
        exact sumFinNat_zero' _
      rw [hlast2, Nat.add_zero, ← sumFinNat_add']
      apply sumFinNat_congr'; intro b₂
      change sumFinNat s (fun b₃ =>
          if b₁.castSucc.val < b₂.castSucc.val ∧ b₂.castSucc.val < b₃.castSucc.val then 1 else 0) +
        (if b₁.castSucc.val < b₂.castSucc.val ∧ b₂.castSucc.val < (Fin.last s).val then 1 else 0) = _
      simp only [Fin.castSucc, Fin.val_last]
      have hb2 : b₂.val < s := b₂.isLt
      by_cases h12 : b₁.val < b₂.val
      · simp [h12, hb2]
      · simp [h12]
    have hpairs : sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => if b₁.val < b₂.val then 1 else 0)) =
        s * (s - 1) / 2 := by
      clear ih hsplit
      induction s with
      | zero => rfl
      | succ k ihk =>
        change sumFinNat k (fun b₁ => sumFinNat (k + 1) (fun b₂ => if b₁.castSucc.val < b₂.val then 1 else 0)) +
          sumFinNat (k + 1) (fun b₂ => if (Fin.last k).val < b₂.val then 1 else 0) = _
        have hlast : sumFinNat (k + 1) (fun b₂ => if (Fin.last k).val < b₂.val then 1 else 0) = 0 := by
          rw [sumFinNat_congr' (g := fun _ => 0) (fun b₂ => by
            have := b₂.isLt; simp [Fin.last]; omega)]
          exact sumFinNat_zero' _
        rw [hlast, Nat.add_zero]
        have hrow : ∀ b₁ : Fin k,
            sumFinNat (k + 1) (fun b₂ => if b₁.castSucc.val < b₂.val then 1 else 0) =
            sumFinNat k (fun b₂ => if b₁.val < b₂.val then 1 else 0) + 1 := by
          intro b₁
          change sumFinNat k (fun b₂ => if b₁.castSucc.val < b₂.castSucc.val then 1 else 0) +
            (if b₁.castSucc.val < (Fin.last k).val then 1 else 0) = _
          simp [Fin.castSucc, Fin.val_last, b₁.isLt]
        rw [sumFinNat_congr' hrow, sumFinNat_add', ihk, sumFinNat_const']
        have h2 : (k + 1) * k = k * (k - 1) + 2 * k := by
          cases k with
          | zero => rfl
          | succ m =>
            have : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
              rw [Nat.add_mul, Nat.mul_add]; omega
            simpa using this
        have hdvd : 2 ∣ k * (k - 1) := by
          have hmod : (k * (k - 1)) % 2 = 0 := by
            cases k with
            | zero => rfl
            | succ m =>
              rcases show m % 2 = 0 ∨ m % 2 = 1 by omega with h | h <;>
              simp [Nat.mul_mod, Nat.add_mod, h]
          exact Nat.dvd_of_mod_eq_zero hmod
        rcases hdvd with ⟨q, hq⟩
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub, h2, hq]
        omega
    rw [hsplit, ih, hpairs]
    have h6 : 6 ∣ s * (s - 1) * (s - 2) := by
      cases s with
      | zero => exact ⟨0, rfl⟩
      | succ s1 =>
        cases s1 with
        | zero => exact ⟨0, rfl⟩
        | succ s2 =>
          have hmod : ((s2 + 2) * (s2 + 1) * s2) % 6 = 0 := by
            have := Nat.mod_lt s2 (by decide : 0 < 6)
            rcases show s2 % 6 = 0 ∨ s2 % 6 = 1 ∨ s2 % 6 = 2 ∨ s2 % 6 = 3 ∨ s2 % 6 = 4 ∨ s2 % 6 = 5 by omega with
              h | h | h | h | h | h <;>
            simp [Nat.mul_mod, Nat.add_mod, h]
          exact Nat.dvd_of_mod_eq_zero hmod
    have h2 : 2 ∣ s * (s - 1) := by
      have hmod : (s * (s - 1)) % 2 = 0 := by
        cases s with
        | zero => rfl
        | succ k =>
          rcases show k % 2 = 0 ∨ k % 2 = 1 by omega with h | h <;>
          simp [Nat.mul_mod, Nat.add_mod, h]
      exact Nat.dvd_of_mod_eq_zero hmod
    rcases h6 with ⟨q6, hq6⟩
    rcases h2 with ⟨q2, hq2⟩
    have hident : (s + 1) * s * (s - 1) = s * (s - 1) * (s - 2) + 3 * (s * (s - 1)) := by
      cases s with
      | zero => rfl
      | succ s1 =>
        cases s1 with
        | zero => rfl
        | succ s2 =>
          simp only [Nat.add_sub_cancel, show s2 + 1 + 1 - 2 = s2 by omega]
          grind
    have hsub1 : s + 1 - 1 = s := by omega
    have hsub2 : s + 1 - 2 = s - 1 := by omega
    rw [hsub1, hsub2, hident, hq6, hq2]
    omega

private theorem four_mul_le_sq_nat (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  by_cases h : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (a + (a + d)) * (a + (a + d)) = 4 * (a * (a + d)) + d * d := by grind
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ a by omega)
    have : (b + d + b) * (b + d + b) = 4 * ((b + d) * b) + d * d := by grind
    omega

/-- Elementary polynomial inequality: `16 * e₃(a, b, c, d) ≤ (a + b + c + d)^3` for all `Nat`. -/
theorem sixteen_mul_e3_le_cube (a b c d : Nat) :
    16 * (a * b * c + a * b * d + a * c * d + b * c * d) ≤
      (a + b + c + d) * (a + b + c + d) * (a + b + c + d) := by
  have hab : 4 * (a * b) ≤ (a + b) * (a + b) := four_mul_le_sq_nat a b
  have hcd : 4 * (c * d) ≤ (c + d) * (c + d) := four_mul_le_sq_nat c d
  let u := a + b
  let v := c + d
  have huv : 4 * (u * v) ≤ (u + v) * (u + v) := four_mul_le_sq_nat u v
  have h1 : 4 * (a * b * c + a * b * d + a * c * d + b * c * d) ≤ u * v * (u + v) := by
    have hL : 4 * (a * b * c + a * b * d + a * c * d + b * c * d) =
        4 * (a * b) * v + 4 * (c * d) * u := by dsimp [u, v]; grind
    have hR : u * v * (u + v) = u * u * v + v * v * u := by grind
    rw [hL, hR]
    exact Nat.add_le_add (Nat.mul_le_mul_right v hab) (Nat.mul_le_mul_right u hcd)
  have h2 : 16 * (a * b * c + a * b * d + a * c * d + b * c * d) ≤ 4 * (u * v) * (u + v) := by
    have := Nat.mul_le_mul_left 4 h1
    grind
  have h3 : 4 * (u * v) * (u + v) ≤ (u + v) * (u + v) * (u + v) :=
    Nat.mul_le_mul_right (u + v) huv
  have h4 : u + v = a + b + c + d := by dsimp [u, v]; omega
  rw [← h4]
  exact Nat.le_trans h2 h3

/-- **Exact $\mathbb{RP}^2$ $K_{3,s}$ Odd-Count Formula (`rp2_k3s_exact_odd_count`)**:
For EVERY $s \ge 0$ and EVERY crosscap parity assignment `h : Fin 3 → Fin s → Bool`, letting
`n0, n1, n2, n3` be the counts of the 4 gauge-fixed column types in `Bool × Bool`:
1. `n0 + n1 + n2 + n3 = s`,
2. `evenK33CountRP2K3s s h = n0*n1*n2 + n0*n1*n3 + n0*n2*n3 + n1*n2*n3`,
3. `oddK33CountRP2K3s s h + (n0*n1*n2 + n0*n1*n3 + n0*n2*n3 + n1*n2*n3) = s*(s-1)*(s-2)/6`,
4. `16 * (n0*n1*n2 + n0*n1*n3 + n0*n2*n3 + n1*n2*n3) ≤ s^3`. -/
theorem rp2_k3s_exact_odd_count (s : Nat) (h : Fin 3 → Fin s → Bool) :
    let n0 := rp2TypeCount h (false, false)
    let n1 := rp2TypeCount h (false, true)
    let n2 := rp2TypeCount h (true, false)
    let n3 := rp2TypeCount h (true, true)
    let e3 := n0 * n1 * n2 + n0 * n1 * n3 + n0 * n2 * n3 + n1 * n2 * n3
    n0 + n1 + n2 + n3 = s ∧
    evenK33CountRP2K3s s h = e3 ∧
    oddK33CountRP2K3s s h + e3 = s * (s - 1) * (s - 2) / 6 ∧
    16 * e3 ≤ s * s * s := by
  intro n0 n1 n2 n3 e3
  have hsum_n : n0 + n1 + n2 + n3 = s := by
    dsimp only [n0, n1, n2, n3, rp2TypeCount]
    rw [← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add']
    rw [sumFinNat_congr' (g := fun _ => 1) (fun b => by
      cases rp2ColType h b with
      | mk x y => cases x <;> cases y <;> rfl)]
    rw [sumFinNat_const']; omega
  -- Helper: number of unordered triples `{b₁ < b₂ < b₃}` whose 3 types are `{t₁, t₂, t₃}` (pairwise distinct)
  -- equals `rp2TypeCount h t₁ * rp2TypeCount h t₂ * rp2TypeCount h t₃`!
  have htriple_prod : ∀ (t₁ t₂ t₃ : Bool × Bool),
      t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ →
      sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
        if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧
           ((rp2ColType h b₁ = t₁ ∧ rp2ColType h b₂ = t₂ ∧ rp2ColType h b₃ = t₃) ∨
            (rp2ColType h b₁ = t₁ ∧ rp2ColType h b₂ = t₃ ∧ rp2ColType h b₃ = t₂) ∨
            (rp2ColType h b₁ = t₂ ∧ rp2ColType h b₂ = t₁ ∧ rp2ColType h b₃ = t₃) ∨
            (rp2ColType h b₁ = t₂ ∧ rp2ColType h b₂ = t₃ ∧ rp2ColType h b₃ = t₁) ∨
            (rp2ColType h b₁ = t₃ ∧ rp2ColType h b₂ = t₁ ∧ rp2ColType h b₃ = t₂) ∨
            (rp2ColType h b₁ = t₃ ∧ rp2ColType h b₂ = t₂ ∧ rp2ColType h b₃ = t₁))
        then 1 else 0))) =
      rp2TypeCount h t₁ * rp2TypeCount h t₂ * rp2TypeCount h t₃ := by
    intro t₁ t₂ t₃ h12 h13 h23
    -- Express `rp2TypeCount h t₁ * rp2TypeCount h t₂ * rp2TypeCount h t₃` as a triple sum over `(x, y, z)`
    have hprod_sum :
        rp2TypeCount h t₁ * rp2TypeCount h t₂ * rp2TypeCount h t₃ =
        sumFinNat s (fun x => sumFinNat s (fun y => sumFinNat s (fun z =>
          if rp2ColType h x = t₁ ∧ rp2ColType h y = t₂ ∧ rp2ColType h z = t₃ then 1 else 0))) := by
      have hmulR : ∀ (m : Nat) (f : Fin m → Nat) (c : Nat),
          sumFinNat m (fun i => f i * c) = sumFinNat m f * c := by
        intro m f c; induction m with
        | zero => simp [sumFinNat]
        | succ m ih => simp [sumFinNat, ih, Nat.add_mul]
      dsimp only [rp2TypeCount]
      rw [Nat.mul_assoc, ← hmulR]
      apply sumFinNat_congr'; intro x
      rw [← hmulR, ← sumFinNat_mul_left']
      apply sumFinNat_congr'; intro y
      rw [← sumFinNat_mul_left', ← sumFinNat_mul_left']
      apply sumFinNat_congr'; intro z
      by_cases hx : rp2ColType h x = t₁ <;> by_cases hy : rp2ColType h y = t₂ <;>
        by_cases hz : rp2ColType h z = t₃ <;> simp [hx, hy, hz]
    rw [hprod_sum]
    -- Partition the 6 strict orderings of distinct `(x, y, z)`
    let P (x y z : Fin s) : Prop :=
      rp2ColType h x = t₁ ∧ rp2ColType h y = t₂ ∧ rp2ColType h z = t₃
    have hLHS_split :
        sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
          if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧
             (P b₁ b₂ b₃ ∨ P b₁ b₃ b₂ ∨ P b₂ b₁ b₃ ∨ P b₃ b₁ b₂ ∨ P b₂ b₃ b₁ ∨ P b₃ b₂ b₁)
          then 1 else 0))) =
        sumFinNat s (fun x => sumFinNat s (fun y => sumFinNat s (fun z =>
          (if x.val < y.val ∧ y.val < z.val ∧ P x y z then 1 else 0) +
          (if x.val < z.val ∧ z.val < y.val ∧ P x y z then 1 else 0) +
          (if y.val < x.val ∧ x.val < z.val ∧ P x y z then 1 else 0) +
          (if y.val < z.val ∧ z.val < x.val ∧ P x y z then 1 else 0) +
          (if z.val < x.val ∧ x.val < y.val ∧ P x y z then 1 else 0) +
          (if z.val < y.val ∧ y.val < x.val ∧ P x y z then 1 else 0)))) := by
      have hdisj :
          sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
            if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧
               (P b₁ b₂ b₃ ∨ P b₁ b₃ b₂ ∨ P b₂ b₁ b₃ ∨ P b₃ b₁ b₂ ∨ P b₂ b₃ b₁ ∨ P b₃ b₂ b₁)
            then 1 else 0))) =
          sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
            if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₁ b₂ b₃ then 1 else 0))) +
          sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
            if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₁ b₃ b₂ then 1 else 0))) +
          sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
            if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₂ b₁ b₃ then 1 else 0))) +
          sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
            if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₃ b₁ b₂ then 1 else 0))) +
          sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
            if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₂ b₃ b₁ then 1 else 0))) +
          sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
            if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₃ b₂ b₁ then 1 else 0))) := by
        rw [← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add']
        apply sumFinNat_congr'; intro b₁
        rw [← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add']
        apply sumFinNat_congr'; intro b₂
        rw [← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add']
        apply sumFinNat_congr'; intro b₃
        by_cases hord : b₁.val < b₂.val ∧ b₂.val < b₃.val
        · by_cases c1 : P b₁ b₂ b₃
          · have n2 : ¬P b₁ b₃ b₂ := fun h' => h23 (c1.2.1.symm.trans h'.2.2)
            have n3 : ¬P b₂ b₁ b₃ := fun h' => h12 (c1.1.symm.trans h'.2.1)
            have n4 : ¬P b₃ b₁ b₂ := fun h' => h12 (c1.1.symm.trans h'.2.1)
            have n5 : ¬P b₂ b₃ b₁ := fun h' => h13 (c1.1.symm.trans h'.2.2)
            have n6 : ¬P b₃ b₂ b₁ := fun h' => h13 (c1.1.symm.trans h'.2.2)
            simp [hord, c1, n2, n3, n4, n5, n6]
          · by_cases c2 : P b₁ b₃ b₂
            · have n3 : ¬P b₂ b₁ b₃ := fun h' => h12 (c2.1.symm.trans h'.2.1)
              have n4 : ¬P b₃ b₁ b₂ := fun h' => h12 (c2.1.symm.trans h'.2.1)
              have n5 : ¬P b₂ b₃ b₁ := fun h' => h13 (c2.1.symm.trans h'.2.2)
              have n6 : ¬P b₃ b₂ b₁ := fun h' => h13 (c2.1.symm.trans h'.2.2)
              simp [hord, c1, c2, n3, n4, n5, n6]
            · by_cases c3 : P b₂ b₁ b₃
              · have n4 : ¬P b₃ b₁ b₂ := fun h' => h13 (c3.1.symm.trans h'.2.2)
                have n5 : ¬P b₂ b₃ b₁ := fun h' => h23 (c3.2.1.symm.trans h'.2.2)
                have n6 : ¬P b₃ b₂ b₁ := fun h' => h12 (c3.1.symm.trans h'.2.1)
                simp [hord, c1, c2, c3, n4, n5, n6]
              · by_cases c4 : P b₃ b₁ b₂
                · have n5 : ¬P b₂ b₃ b₁ := fun h' => h23 (c4.2.1.symm.trans h'.2.2)
                  have n6 : ¬P b₃ b₂ b₁ := fun h' => h23 (c4.2.1.symm.trans h'.2.2)
                  simp [hord, c1, c2, c3, c4, n5, n6]
                · by_cases c5 : P b₂ b₃ b₁
                  · have n6 : ¬P b₃ b₂ b₁ := fun h' => h12 (c5.1.symm.trans h'.2.1)
                    simp [hord, c1, c2, c3, c4, c5, n6]
                  · by_cases c6 : P b₃ b₂ b₁
                    · simp [hord, c1, c2, c3, c4, c5, c6]
                    · simp [hord, c1, c2, c3, c4, c5, c6]
        · have hno : ∀ Q : Prop, ¬(b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ Q) :=
            fun _ ⟨h1, h2, _⟩ => hord ⟨h1, h2⟩
          simp [hno]
      have p2 :
          sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
            if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₁ b₃ b₂ then 1 else 0))) =
          sumFinNat s (fun x => sumFinNat s (fun y => sumFinNat s (fun z =>
            if x.val < z.val ∧ z.val < y.val ∧ P x y z then 1 else 0))) := by
        apply sumFinNat_congr'; intro x; exact sumFinNat_comm' _
      have p3 :
          sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
            if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₂ b₁ b₃ then 1 else 0))) =
          sumFinNat s (fun x => sumFinNat s (fun y => sumFinNat s (fun z =>
            if y.val < x.val ∧ x.val < z.val ∧ P x y z then 1 else 0))) :=
        sumFinNat_comm' _
      have p4' :
          sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
            if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₃ b₁ b₂ then 1 else 0))) =
          sumFinNat s (fun x => sumFinNat s (fun y => sumFinNat s (fun z =>
            if y.val < z.val ∧ z.val < x.val ∧ P x y z then 1 else 0))) := by
        have hstep1 :
            sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
              if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₃ b₁ b₂ then 1 else 0))) =
            sumFinNat s (fun b₁ => sumFinNat s (fun b₃ => sumFinNat s (fun b₂ =>
              if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₃ b₁ b₂ then 1 else 0))) := by
          apply sumFinNat_congr'; intro b₁; exact sumFinNat_comm' _
        rw [hstep1]; exact sumFinNat_comm' _
      have p5' :
          sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
            if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₂ b₃ b₁ then 1 else 0))) =
          sumFinNat s (fun x => sumFinNat s (fun y => sumFinNat s (fun z =>
            if z.val < x.val ∧ x.val < y.val ∧ P x y z then 1 else 0))) := by
        rw [sumFinNat_comm']
        apply sumFinNat_congr'; intro x; exact sumFinNat_comm' _
      have p6' :
          sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
            if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₃ b₂ b₁ then 1 else 0))) =
          sumFinNat s (fun x => sumFinNat s (fun y => sumFinNat s (fun z =>
            if z.val < y.val ∧ y.val < x.val ∧ P x y z then 1 else 0))) := by
        have hstep1 :
            sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
              if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₃ b₂ b₁ then 1 else 0))) =
            sumFinNat s (fun b₁ => sumFinNat s (fun b₃ => sumFinNat s (fun b₂ =>
              if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P b₃ b₂ b₁ then 1 else 0))) := by
          apply sumFinNat_congr'; intro b₁; exact sumFinNat_comm' _
        rw [hstep1, sumFinNat_comm']
        apply sumFinNat_congr'; intro x; exact sumFinNat_comm' _
      rw [hdisj, p2, p3, p4', p5', p6']
      rw [← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add']
      apply sumFinNat_congr'; intro x
      rw [← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add']
      apply sumFinNat_congr'; intro y
      rw [← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add']
    have hLHS_eq :
        sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
          if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧
             ((rp2ColType h b₁ = t₁ ∧ rp2ColType h b₂ = t₂ ∧ rp2ColType h b₃ = t₃) ∨
              (rp2ColType h b₁ = t₁ ∧ rp2ColType h b₂ = t₃ ∧ rp2ColType h b₃ = t₂) ∨
              (rp2ColType h b₁ = t₂ ∧ rp2ColType h b₂ = t₁ ∧ rp2ColType h b₃ = t₃) ∨
              (rp2ColType h b₁ = t₂ ∧ rp2ColType h b₂ = t₃ ∧ rp2ColType h b₃ = t₁) ∨
              (rp2ColType h b₁ = t₃ ∧ rp2ColType h b₂ = t₁ ∧ rp2ColType h b₃ = t₂) ∨
              (rp2ColType h b₁ = t₃ ∧ rp2ColType h b₂ = t₂ ∧ rp2ColType h b₃ = t₁))
          then 1 else 0))) =
        sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
          if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧
             (P b₁ b₂ b₃ ∨ P b₁ b₃ b₂ ∨ P b₂ b₁ b₃ ∨ P b₃ b₁ b₂ ∨ P b₂ b₃ b₁ ∨ P b₃ b₂ b₁)
          then 1 else 0))) := by
      apply sumFinNat_congr'; intro b₁
      apply sumFinNat_congr'; intro b₂
      apply sumFinNat_congr'; intro b₃
      dsimp only [P]
      have hiff :
          ((rp2ColType h b₁ = t₁ ∧ rp2ColType h b₂ = t₂ ∧ rp2ColType h b₃ = t₃) ∨
           (rp2ColType h b₁ = t₁ ∧ rp2ColType h b₂ = t₃ ∧ rp2ColType h b₃ = t₂) ∨
           (rp2ColType h b₁ = t₂ ∧ rp2ColType h b₂ = t₁ ∧ rp2ColType h b₃ = t₃) ∨
           (rp2ColType h b₁ = t₂ ∧ rp2ColType h b₂ = t₃ ∧ rp2ColType h b₃ = t₁) ∨
           (rp2ColType h b₁ = t₃ ∧ rp2ColType h b₂ = t₁ ∧ rp2ColType h b₃ = t₂) ∨
           (rp2ColType h b₁ = t₃ ∧ rp2ColType h b₂ = t₂ ∧ rp2ColType h b₃ = t₁)) ↔
          ((rp2ColType h b₁ = t₁ ∧ rp2ColType h b₂ = t₂ ∧ rp2ColType h b₃ = t₃) ∨
           (rp2ColType h b₁ = t₁ ∧ rp2ColType h b₃ = t₂ ∧ rp2ColType h b₂ = t₃) ∨
           (rp2ColType h b₂ = t₁ ∧ rp2ColType h b₁ = t₂ ∧ rp2ColType h b₃ = t₃) ∨
           (rp2ColType h b₃ = t₁ ∧ rp2ColType h b₁ = t₂ ∧ rp2ColType h b₂ = t₃) ∨
           (rp2ColType h b₂ = t₁ ∧ rp2ColType h b₃ = t₂ ∧ rp2ColType h b₁ = t₃) ∨
           (rp2ColType h b₃ = t₁ ∧ rp2ColType h b₂ = t₂ ∧ rp2ColType h b₁ = t₃)) := by
        constructor <;> intro h' <;>
        rcases h' with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
        · exact Or.inl ⟨a, b, c⟩
        · exact Or.inr (Or.inl ⟨a, c, b⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨b, a, c⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, a, b⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, c, a⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, b, a⟩))))
        · exact Or.inl ⟨a, b, c⟩
        · exact Or.inr (Or.inl ⟨a, c, b⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨b, a, c⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, c, a⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, a, b⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, b, a⟩))))
      simp only [hiff]
    rw [hLHS_eq, hLHS_split]
    apply sumFinNat_congr'; intro x
    apply sumFinNat_congr'; intro y
    apply sumFinNat_congr'; intro z
    by_cases hP : P x y z
    · have hxy : x.val ≠ y.val := fun heq => h12 (hP.1.symm.trans ((congrArg (rp2ColType h) (Fin.ext heq)).trans hP.2.1))
      have hxz : x.val ≠ z.val := fun heq => h13 (hP.1.symm.trans ((congrArg (rp2ColType h) (Fin.ext heq)).trans hP.2.2))
      have hyz : y.val ≠ z.val := fun heq => h23 (hP.2.1.symm.trans ((congrArg (rp2ColType h) (Fin.ext heq)).trans hP.2.2))
      dsimp only [P] at hP ⊢
      rw [if_pos hP]
      by_cases c1 : x.val < y.val
      · by_cases c2 : y.val < z.val
        · have c3 : x.val < z.val := by omega
          have n1 : ¬(z.val < y.val) := by omega
          have n2 : ¬(y.val < x.val) := by omega
          have n3 : ¬(z.val < x.val) := by omega
          simp [hP, c1, c2, c3, n1, n2, n3]
        · have c2' : z.val < y.val := by omega
          by_cases c3 : x.val < z.val
          · have n1 : ¬(y.val < x.val) := by omega
            have n2 : ¬(z.val < x.val) := by omega
            simp [hP, c1, c2, c2', c3, n1, n2]
          · have c3' : z.val < x.val := by omega
            have n1 : ¬(y.val < x.val) := by omega
            simp [hP, c1, c2, c2', c3, c3', n1]
      · have c1' : y.val < x.val := by omega
        by_cases c3 : x.val < z.val
        · have c2 : y.val < z.val := by omega
          have n1 : ¬(z.val < x.val) := by omega
          have n2 : ¬(z.val < y.val) := by omega
          simp [hP, c1, c1', c2, c3, n1, n2]
        · have c3' : z.val < x.val := by omega
          by_cases c2 : y.val < z.val
          · have n1 : ¬(z.val < y.val) := by omega
            simp [hP, c1, c1', c2, c3, c3', n1]
          · have c2' : z.val < y.val := by omega
            simp [hP, c1, c1', c2, c2', c3, c3']
    · dsimp only [P] at hP ⊢
      simp [hP]
  -- Now sum over the 4 unordered 3-subsets of `Bool × Bool`!
  have heven : evenK33CountRP2K3s s h = e3 := by
    let t0 : Bool × Bool := (false, false)
    let t1 : Bool × Bool := (false, true)
    let t2 : Bool × Bool := (true, false)
    let t3 : Bool × Bool := (true, true)
    dsimp only [e3, n0, n1, n2, n3]
    rw [← htriple_prod t0 t1 t2 (by decide) (by decide) (by decide),
        ← htriple_prod t0 t1 t3 (by decide) (by decide) (by decide),
        ← htriple_prod t0 t2 t3 (by decide) (by decide) (by decide),
        ← htriple_prod t1 t2 t3 (by decide) (by decide) (by decide)]
    unfold evenK33CountRP2K3s
    rw [← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add']
    apply sumFinNat_congr'; intro b₁
    rw [← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add']
    apply sumFinNat_congr'; intro b₂
    rw [← sumFinNat_add', ← sumFinNat_add', ← sumFinNat_add']
    apply sumFinNat_congr'; intro b₃
    by_cases hord : b₁.val < b₂.val ∧ b₂.val < b₃.val
    · have hiff := k33QuadForm_eq_true_iff_distinct_colTypes
        (fun a j => h a (match j with | 0 => b₁ | 1 => b₂ | 2 => b₃))
      have hc0 : rp2ColType (fun a (j : Fin 3) => h a (match j with | 0 => b₁ | 1 => b₂ | 2 => b₃)) 0 = rp2ColType h b₁ := rfl
      have hc1 : rp2ColType (fun a (j : Fin 3) => h a (match j with | 0 => b₁ | 1 => b₂ | 2 => b₃)) 1 = rp2ColType h b₂ := rfl
      have hc2 : rp2ColType (fun a (j : Fin 3) => h a (match j with | 0 => b₁ | 1 => b₂ | 2 => b₃)) 2 = rp2ColType h b₃ := rfl
      rw [hc0, hc1, hc2] at hiff
      simp only [hord, true_and, hiff]
      have hind : ∀ a b c : Bool × Bool,
          (if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) =
          (if (a = t0 ∧ b = t1 ∧ c = t2) ∨ (a = t0 ∧ b = t2 ∧ c = t1) ∨
              (a = t1 ∧ b = t0 ∧ c = t2) ∨ (a = t1 ∧ b = t2 ∧ c = t0) ∨
              (a = t2 ∧ b = t0 ∧ c = t1) ∨ (a = t2 ∧ b = t1 ∧ c = t0) then 1 else 0) +
          (if (a = t0 ∧ b = t1 ∧ c = t3) ∨ (a = t0 ∧ b = t3 ∧ c = t1) ∨
              (a = t1 ∧ b = t0 ∧ c = t3) ∨ (a = t1 ∧ b = t3 ∧ c = t0) ∨
              (a = t3 ∧ b = t0 ∧ c = t1) ∨ (a = t3 ∧ b = t1 ∧ c = t0) then 1 else 0) +
          (if (a = t0 ∧ b = t2 ∧ c = t3) ∨ (a = t0 ∧ b = t3 ∧ c = t2) ∨
              (a = t2 ∧ b = t0 ∧ c = t3) ∨ (a = t2 ∧ b = t3 ∧ c = t0) ∨
              (a = t3 ∧ b = t0 ∧ c = t2) ∨ (a = t3 ∧ b = t2 ∧ c = t0) then 1 else 0) +
          (if (a = t1 ∧ b = t2 ∧ c = t3) ∨ (a = t1 ∧ b = t3 ∧ c = t2) ∨
              (a = t2 ∧ b = t1 ∧ c = t3) ∨ (a = t2 ∧ b = t3 ∧ c = t1) ∨
              (a = t3 ∧ b = t1 ∧ c = t2) ∨ (a = t3 ∧ b = t2 ∧ c = t1) then 1 else 0) := by
        decide
      exact hind (rp2ColType h b₁) (rp2ColType h b₂) (rp2ColType h b₃)
    · have hno : ∀ Q : Prop, ¬(b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ Q) :=
        fun _ ⟨h1, h2, _⟩ => hord ⟨h1, h2⟩
      simp [hno]
  have htotal : oddK33CountRP2K3s s h + evenK33CountRP2K3s s h = s * (s - 1) * (s - 2) / 6 := by
    rw [← sumFinNat_strictTriples_one s]
    unfold oddK33CountRP2K3s evenK33CountRP2K3s
    rw [← sumFinNat_add']; apply sumFinNat_congr'; intro b₁
    rw [← sumFinNat_add']; apply sumFinNat_congr'; intro b₂
    rw [← sumFinNat_add']; apply sumFinNat_congr'; intro b₃
    by_cases hord : b₁.val < b₂.val ∧ b₂.val < b₃.val
    · cases k33QuadForm (fun a j => h a (match j with | 0 => b₁ | 1 => b₂ | 2 => b₃)) <;> simp [hord]
    · have hno : ∀ Q : Prop, ¬(b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ Q) :=
        fun _ ⟨h1, h2, _⟩ => hord ⟨h1, h2⟩
      simp [hord, hno]
  have hineq : 16 * e3 ≤ s * s * s := by
    rw [← hsum_n]; exact sixteen_mul_e3_le_cube n0 n1 n2 n3
  exact ⟨hsum_n, heven, heven ▸ htotal, hineq⟩

/-- Exact $N_{\min}(\mathbb{RP}^2; 3, 6) \ge 8$: every crosscap parity assignment on $K_{3,6}$
leaves at least **8 of 20** $K_{3,3}$ subgraphs odd-crossing! -/
theorem rp2_k36_min_odd_ge_8 (h : Fin 3 → Fin 6 → Bool) :
    8 ≤ oddK33CountRP2K3s 6 h := by
  have hex := rp2_k3s_exact_odd_count 6 h
  dsimp only at hex
  rcases hex with ⟨hsum, _, htot, hineq⟩
  -- `16 * e3 ≤ 216 ⇒ e3 ≤ 13`; in fact `n0+n1+n2+n3 = 6 ⇒ e3 ≤ 12`!
  have he3_le_12 :
      rp2TypeCount h (false, false) * rp2TypeCount h (false, true) * rp2TypeCount h (true, false) +
      rp2TypeCount h (false, false) * rp2TypeCount h (false, true) * rp2TypeCount h (true, true) +
      rp2TypeCount h (false, false) * rp2TypeCount h (true, false) * rp2TypeCount h (true, true) +
      rp2TypeCount h (false, true) * rp2TypeCount h (true, false) * rp2TypeCount h (true, true) ≤ 12 := by
    generalize rp2TypeCount h (false, false) = a at hsum ⊢
    generalize rp2TypeCount h (false, true) = b at hsum ⊢
    generalize rp2TypeCount h (true, false) = c at hsum ⊢
    generalize rp2TypeCount h (true, true) = d at hsum ⊢
    have : ∀ a b c d : Fin 7, a.val + b.val + c.val + d.val = 6 →
        a.val * b.val * c.val + a.val * b.val * d.val +
        a.val * c.val * d.val + b.val * c.val * d.val ≤ 12 := by decide
    exact this ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ hsum
  have h20 : 6 * (6 - 1) * (6 - 2) / 6 = 20 := rfl
  rw [h20] at htot
  omega

/-- Link `countOddK33 3 s` for `rp2IsOdd` to `oddK33CountRP2K3s s`. -/
def rp2IsOdd {s : Nat} (h : Fin 3 → Fin s → Bool)
    (_ : Fin 3 × Fin 3 × Fin 3) (tb : Fin s × Fin s × Fin s) : Bool :=
  !(k33QuadForm (fun a j => h a (match j with | 0 => tb.1 | 1 => tb.2.1 | 2 => tb.2.2)))

private theorem countOddK33_3_eq {s : Nat} (P : (Fin 3 × Fin 3 × Fin 3) → (Fin s × Fin s × Fin s) → Bool) :
    countOddK33 3 s P =
      sumFinNat s fun b₁ => sumFinNat s fun b₂ => sumFinNat s fun b₃ =>
        if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ P (0, 1, 2) (b₁, b₂, b₃) = true then 1 else 0 := by
  unfold countOddK33
  have hsum3 : ∀ f : Fin 3 → Nat, sumFinNat 3 f = f 0 + f 1 + f 2 := by
    intro f
    change (0 + f ⟨0, by omega⟩) + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ = f 0 + f 1 + f 2
    simp only [Nat.zero_add]; rfl
  have hzero : ∀ (a₁ a₂ a₃ : Fin 3), ¬(a₁.val < a₂.val ∧ a₂.val < a₃.val) →
      sumFinNat s (fun b₁ => sumFinNat s (fun b₂ => sumFinNat s (fun b₃ =>
        if a₁.val < a₂.val ∧ a₂.val < a₃.val ∧ b₁.val < b₂.val ∧ b₂.val < b₃.val ∧
           P (a₁, a₂, a₃) (b₁, b₂, b₃) = true then 1 else 0))) = 0 := by
    intro a₁ a₂ a₃ hna
    rw [sumFinNat_congr' (g := fun _ => 0) (fun b₁ => by
      rw [sumFinNat_congr' (g := fun _ => 0) (fun b₂ => by
        rw [sumFinNat_congr' (g := fun _ => 0) (fun b₃ => by
          rw [if_neg (fun h' => hna ⟨h'.1, h'.2.1⟩)])]
        exact sumFinNat_zero' s)]
      exact sumFinNat_zero' s)]
    exact sumFinNat_zero' s
  simp only [hsum3]
  rw [hzero 0 0 0 (by decide), hzero 0 0 1 (by decide), hzero 0 0 2 (by decide),
      hzero 0 1 0 (by decide), hzero 0 1 1 (by decide),
      hzero 0 2 0 (by decide), hzero 0 2 1 (by decide), hzero 0 2 2 (by decide),
      hzero 1 0 0 (by decide), hzero 1 0 1 (by decide), hzero 1 0 2 (by decide),
      hzero 1 1 0 (by decide), hzero 1 1 1 (by decide), hzero 1 1 2 (by decide),
      hzero 1 2 0 (by decide), hzero 1 2 1 (by decide), hzero 1 2 2 (by decide),
      hzero 2 0 0 (by decide), hzero 2 0 1 (by decide), hzero 2 0 2 (by decide),
      hzero 2 1 0 (by decide), hzero 2 1 1 (by decide), hzero 2 1 2 (by decide),
      hzero 2 2 0 (by decide), hzero 2 2 1 (by decide), hzero 2 2 2 (by decide)]
  simp only [Nat.add_zero, Nat.zero_add]
  apply sumFinNat_congr'; intro b₁
  apply sumFinNat_congr'; intro b₂
  apply sumFinNat_congr'; intro b₃
  simp

private theorem countOddK33_rp2_k35_ge_3 (h : Fin 3 → Fin 5 → Bool) :
    3 ≤ countOddK33 3 5 (rp2IsOdd h) := by
  rw [countOddK33_3_eq]
  have heq :
      sumFinNat 5 (fun b₁ => sumFinNat 5 (fun b₂ => sumFinNat 5 (fun b₃ =>
        if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ rp2IsOdd h (0, 1, 2) (b₁, b₂, b₃) = true
        then 1 else 0))) =
      oddK33CountRP2K3s 5 h := by
    unfold oddK33CountRP2K3s rp2IsOdd
    apply sumFinNat_congr'; intro b₁
    apply sumFinNat_congr'; intro b₂
    apply sumFinNat_congr'; intro b₃
    cases k33QuadForm (fun a j => h a (match j with | 0 => b₁ | 1 => b₂ | 2 => b₃)) <;> simp
  rw [heq]
  have hex := rp2_k3s_exact_odd_count 5 h
  dsimp only at hex
  rcases hex with ⟨hsum, _, htot, _⟩
  have he3_le_7 :
      rp2TypeCount h (false, false) * rp2TypeCount h (false, true) * rp2TypeCount h (true, false) +
      rp2TypeCount h (false, false) * rp2TypeCount h (false, true) * rp2TypeCount h (true, true) +
      rp2TypeCount h (false, false) * rp2TypeCount h (true, false) * rp2TypeCount h (true, true) +
      rp2TypeCount h (false, true) * rp2TypeCount h (true, false) * rp2TypeCount h (true, true) ≤ 7 := by
    generalize rp2TypeCount h (false, false) = a at hsum ⊢
    generalize rp2TypeCount h (false, true) = b at hsum ⊢
    generalize rp2TypeCount h (true, false) = c at hsum ⊢
    generalize rp2TypeCount h (true, true) = d at hsum ⊢
    have : ∀ a b c d : Fin 6, a.val + b.val + c.val + d.val = 5 →
        a.val * b.val * c.val + a.val * b.val * d.val +
        a.val * c.val * d.val + b.val * c.val * d.val ≤ 7 := by decide
    exact this ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ hsum
  have h10 : 5 * (5 - 1) * (5 - 2) / 6 = 10 := rfl
  rw [h10] at htot
  omega

/-- **Theorem A2a — Direct Sharp $\mathbb{RP}^2$ $K_{3,5}$ Geometric-Mean Bound
(`rp2_k35_direct_bound`)**:
Combining `surface_homology_conditioned_ht` with `ElectroidSurface.rp2_hanani_tutte_k35_ge_3`
($N_{\min} = 3$) cancels the factor of $3$ identically, yielding directly at $K_{3,5}$:
$$m^2 \;\le\; 2\, S_A S_B \qquad\text{and}\qquad 2 m^2 \;\le\; (S_A + S_B)^2.$$ -/
theorem rp2_k35_direct_bound
    {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
    [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]
    {numH : Nat}
    (w : Fin numH → K)
    (hw_nonneg : ∀ idx : Fin numH, 0 ≤ w idx)
    (hw_sum : ElectroidSurface.sumFin numH w = 1)
    (prof : Fin numH → Fin 3 → Fin 5 → Bool)
    (q : Fin numH → (Fin 3 × Fin 5) → (Fin 3 × Fin 5) → K)
    (hq_nonneg : ∀ idx a₁ a₂ b₁ b₂, a₁.val < a₂.val → b₁.val < b₂.val →
      0 ≤ q idx (a₁, b₁) (a₂, b₂) ∧ 0 ≤ q idx (a₁, b₂) (a₂, b₁))
    (hq_odd : ∀ idx a₁ a₂ a₃ b₁ b₂ b₃,
      a₁.val < a₂.val → a₂.val < a₃.val → b₁.val < b₂.val → b₂.val < b₃.val →
      rp2IsOdd (prof idx) (a₁, a₂, a₃) (b₁, b₂, b₃) = true →
      1 ≤ k33IndepSum (q idx) a₁ a₂ a₃ b₁ b₂ b₃)
    (C : Fin (3 + 5) → Fin (3 + 5) → K)
    (m : K) (hm_pos : 0 < m)
    (hGrove : ∀ a₁ a₂ b₁ b₂, a₁.val < a₂.val → b₁.val < b₂.val →
      ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₁) (a₂, b₂)) ≤
        (C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂)) / (m * m) ∧
      ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₂) (a₂, b₁)) ≤
        (C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂)) / (m * m)) :
    m * m ≤ 2 * sumA C * sumB C ∧
    2 * (m * m) ≤ (sumA C + sumB C) * (sumA C + sumB C) := by
  have hMain := surface_homology_conditioned_ht (Nat.le_refl 3) (by decide : 3 ≤ 5)
    w hw_nonneg hw_sum prof rp2IsOdd 3 (fun idx => countOddK33_rp2_k35_ge_3 (prof idx))
    q hq_nonneg hq_odd C m hm_pos hGrove
  have h3 : natK (K := K) 3 = 3 := by simp [natK]; grind
  have h5 : natK (K := K) 5 = 5 := by simp [natK]; grind
  rw [h3, h5] at hMain
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h3pos : (0 : K) < 3 := by grind
  have hGeom : m * m ≤ 2 * sumA C * sumB C := by
    apply le_of_mul_le_mul_left h3pos
    have hR : 3 * (2 * sumA C * sumB C) = 2 * (3 - 2) * (5 - 2) * sumA C * sumB C := by grind
    rw [hR]; exact hMain
  exact ⟨hGeom, two_sq_le_sum_sq_of_sq_le_two_mul hGeom⟩

/-- **Theorem A2b — Direct Sharp $\mathbb{RP}^2$ $K_{3,6}$ Geometric-Mean Bound
(`rp2_k36_direct_bound`)**:
Combining `surface_homology_conditioned_ht` with `rp2_k36_min_odd_ge_8` ($N_{\min} = 8$) cancels
the factor of $8$ identically, yielding directly at $K_{3,6}$:
$$m^2 \;\le\; S_A S_B \qquad\text{and}\qquad 2 m \;\le\; S_A + S_B.$$ -/
theorem rp2_k36_direct_bound
    {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
    [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]
    {numH : Nat}
    (w : Fin numH → K)
    (hw_nonneg : ∀ idx : Fin numH, 0 ≤ w idx)
    (hw_sum : ElectroidSurface.sumFin numH w = 1)
    (prof : Fin numH → Fin 3 → Fin 6 → Bool)
    (q : Fin numH → (Fin 3 × Fin 6) → (Fin 3 × Fin 6) → K)
    (hq_nonneg : ∀ idx a₁ a₂ b₁ b₂, a₁.val < a₂.val → b₁.val < b₂.val →
      0 ≤ q idx (a₁, b₁) (a₂, b₂) ∧ 0 ≤ q idx (a₁, b₂) (a₂, b₁))
    (hq_odd : ∀ idx a₁ a₂ a₃ b₁ b₂ b₃,
      a₁.val < a₂.val → a₂.val < a₃.val → b₁.val < b₂.val → b₂.val < b₃.val →
      rp2IsOdd (prof idx) (a₁, a₂, a₃) (b₁, b₂, b₃) = true →
      1 ≤ k33IndepSum (q idx) a₁ a₂ a₃ b₁ b₂ b₃)
    (C : Fin (3 + 6) → Fin (3 + 6) → K)
    (hSA_nn : 0 ≤ sumA C) (hSB_nn : 0 ≤ sumB C)
    (m : K) (hm_pos : 0 < m)
    (hGrove : ∀ a₁ a₂ b₁ b₂, a₁.val < a₂.val → b₁.val < b₂.val →
      ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₁) (a₂, b₂)) ≤
        (C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂)) / (m * m) ∧
      ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₂) (a₂, b₁)) ≤
        (C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂)) / (m * m)) :
    m * m ≤ sumA C * sumB C ∧ 2 * m ≤ sumA C + sumB C := by
  have hN : ∀ idx : Fin numH, 8 ≤ countOddK33 3 6 (rp2IsOdd (prof idx)) := by
    intro idx
    rw [countOddK33_3_eq]
    have hge := rp2_k36_min_odd_ge_8 (prof idx)
    have heq :
        sumFinNat 6 (fun b₁ => sumFinNat 6 (fun b₂ => sumFinNat 6 (fun b₃ =>
          if b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ rp2IsOdd (prof idx) (0, 1, 2) (b₁, b₂, b₃) = true
          then 1 else 0))) =
        oddK33CountRP2K3s 6 (prof idx) := by
      unfold oddK33CountRP2K3s rp2IsOdd
      apply sumFinNat_congr'; intro b₁
      apply sumFinNat_congr'; intro b₂
      apply sumFinNat_congr'; intro b₃
      cases k33QuadForm (fun a j => prof idx a (match j with | 0 => b₁ | 1 => b₂ | 2 => b₃)) <;> simp
    rw [heq]; exact hge
  have hMain := surface_homology_conditioned_ht (Nat.le_refl 3) (by decide : 3 ≤ 6)
    w hw_nonneg hw_sum prof rp2IsOdd 8 hN q hq_nonneg hq_odd C m hm_pos hGrove
  have h3 : natK (K := K) 3 = 3 := by simp [natK]; grind
  have h6 : natK (K := K) 6 = 6 := by simp [natK]; grind
  have h8 : natK (K := K) 8 = 8 := by simp [natK]; grind
  rw [h3, h6, h8] at hMain
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h8pos : (0 : K) < 8 := by grind
  have hGeom : m * m ≤ sumA C * sumB C := by
    apply le_of_mul_le_mul_left h8pos
    have hR : 8 * (sumA C * sumB C) = 2 * (3 - 2) * (6 - 2) * sumA C * sumB C := by grind
    rw [hR]; exact hMain
  exact ⟨hGeom, two_mul_le_sum_of_sq_le_mul hm_pos hSA_nn hSB_nn hGeom⟩

end TheoremA2

/-! ### 4. Theorem A4 — Universal Symplectic-Rank Genus Threshold Theorem -/

section TheoremA4

/-- XOR sum over `Fin n` (addition in $\mathbb{F}_2$). -/
def xorFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorFin n (fun i => f i.castSucc)) (f (Fin.last n))

private theorem xorFin_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    xorFin n f = xorFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorFin, h (Fin.last n)]
    rw [ih (fun i => h i.castSucc)]

private theorem xorFin_false (n : Nat) : xorFin n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorFin, ih]

private theorem xorFin_xor {n : Nat} (f g : Fin n → Bool) :
    xorFin n (fun i => xor (f i) (g i)) = xor (xorFin n f) (xorFin n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorFin, ih]
    cases xorFin n (fun i => f i.castSucc) <;> cases xorFin n (fun i => g i.castSucc) <;>
      cases f (Fin.last n) <;> cases g (Fin.last n) <;> rfl

private theorem xorFin_and_left {n : Nat} (c : Bool) (f : Fin n → Bool) :
    xorFin n (fun i => c && f i) = (c && xorFin n f) := by
  cases c
  · simp only [Bool.false_and]; exact xorFin_false n
  · simp only [Bool.true_and]

private theorem xorFin_and_right {n : Nat} (f : Fin n → Bool) (c : Bool) :
    xorFin n (fun i => f i && c) = (xorFin n f && c) := by
  cases c
  · simp only [Bool.and_false]; exact xorFin_false n
  · simp only [Bool.and_true]

private theorem xorFin_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    xorFin m (fun i => xorFin n (fun j => f i j)) =
      xorFin n (fun j => xorFin m (fun i => f i j)) := by
  induction m with
  | zero => simp only [xorFin]; exact (xorFin_false n).symm
  | succ m ih =>
    simp only [xorFin]
    rw [ih (fun i j => f i.castSucc j), ← xorFin_xor]

private theorem xorFin_ite_eq {n : Nat} (a : Fin n) (c : Bool) :
    xorFin n (fun i => if i = a then c else false) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [xorFin]
    by_cases ha : a = Fin.last n
    · subst ha
      have h0 : xorFin n (fun i : Fin n => if i.castSucc = Fin.last n then c else false) = false := by
        rw [xorFin_congr (g := fun _ => false) (fun i => by
          have hne : i.castSucc ≠ Fin.last n := fun h => by
            have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
          simp [hne])]
        exact xorFin_false n
      rw [h0]; simp
    · have hlt : a.val < n := by
        have := a.isLt; have : a.val ≠ n := fun h => ha (Fin.ext h); omega
      let a' : Fin n := ⟨a.val, hlt⟩
      have ha_eq : a'.castSucc = a := Fin.ext rfl
      have hrec : xorFin n (fun i : Fin n => if i.castSucc = a then c else false) = c := by
        rw [← ha_eq]
        rw [xorFin_congr (g := fun i : Fin n => if i = a' then c else false) (fun i => by
          by_cases hi : i = a'
          · subst hi; simp
          · have hne : i.castSucc ≠ a'.castSucc := fun h => hi (Fin.ext (by
              have := congrArg Fin.val h; simpa [Fin.castSucc] using this))
            simp [hi, hne])]
        exact ih a'
      rw [hrec]
      have hne : Fin.last n ≠ a := Ne.symm ha
      simp [hne]

private theorem xorFin_const_even (k : Nat) (c : Bool) :
    xorFin (2 * k) (fun _ => c) = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [xorFin]
    rw [ih]
    cases c <;> rfl

/-- The off-diagonal all-ones matrix $J_n - I_n$ over $\mathbb{F}_2$. -/
def jSubI {n : Nat} (i j : Fin n) : Bool := decide (i ≠ j)

/-- **$\mathbb{F}_2$ Involution Identity (`j_sub_i_sq_eq_id`)**:
For every even size $2k$, $(J_{2k} - I_{2k})^2 = I_{2k}$ over $\mathbb{F}_2$ (so $J_{2k} - I_{2k}$
is invertible and has full $\mathbb{F}_2$-rank $2k$)! -/
theorem j_sub_i_sq_eq_id (k : Nat) (i j : Fin (2 * k)) :
    xorFin (2 * k) (fun r => jSubI i r && jSubI r j) = decide (i = j) := by
  by_cases hij : i = j
  · subst hij
    simp only [decide_true]
    have hsplit : xorFin (2 * k) (fun r => xor (jSubI i r && jSubI r i) (if r = i then true else false)) =
        xorFin (2 * k) (fun _ => true) := by
      apply xorFin_congr; intro r
      unfold jSubI
      by_cases hri : r = i
      · subst hri; simp
      · have hir : i ≠ r := Ne.symm hri; simp [hri, hir]
    rw [xorFin_xor, xorFin_ite_eq, xorFin_const_even] at hsplit
    cases h : xorFin (2 * k) (fun r => jSubI i r && jSubI r i) <;> simp [h] at hsplit ⊢
  · simp only [hij, decide_false]
    have hsplit : xorFin (2 * k) (fun r =>
        xor (xor (jSubI i r && jSubI r j) (if r = i then true else false))
            (if r = j then true else false)) =
        xorFin (2 * k) (fun _ => true) := by
      apply xorFin_congr; intro r
      unfold jSubI
      by_cases hri : r = i
      · subst hri; simp [hij]
      · by_cases hrj : r = j
        · subst hrj; simp [Ne.symm hij]
        · have hir : i ≠ r := Ne.symm hri; simp [hri, hrj, hir]
    rw [xorFin_xor, xorFin_xor, xorFin_ite_eq, xorFin_ite_eq, xorFin_const_even] at hsplit
    cases h : xorFin (2 * k) (fun r => jSubI i r && jSubI r j) <;> simp [h] at hsplit ⊢

/-- Encode a `Bool` vector `Fin k → Bool` as a `Nat < 2 ^ k`. -/
def vecToNat : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, v => 2 * vecToNat (fun i => v i.castSucc) + (if v (Fin.last k) then 1 else 0)

private theorem vecToNat_lt : ∀ {k : Nat} (v : Fin k → Bool), vecToNat v < 2 ^ k
  | 0, _ => by simp [vecToNat]
  | k + 1, v => by
    simp only [vecToNat, Nat.pow_succ]
    have ih := vecToNat_lt (fun i : Fin k => v i.castSucc)
    cases v (Fin.last k) <;> simp <;> omega

private theorem vecToNat_inj : ∀ {k : Nat} (u v : Fin k → Bool), vecToNat u = vecToNat v → u = v
  | 0, _, _, _ => funext (fun i => Fin.elim0 i)
  | k + 1, u, v, h => by
    simp only [vecToNat] at h
    have hlast : u (Fin.last k) = v (Fin.last k) := by
      cases hu : u (Fin.last k) <;> cases hv : v (Fin.last k) <;> simp [hu, hv] at h ⊢ <;> omega
    have hrec : vecToNat (fun i : Fin k => u i.castSucc) = vecToNat (fun i : Fin k => v i.castSucc) := by
      cases hu : u (Fin.last k) <;> cases hv : v (Fin.last k) <;> simp [hu, hv] at h hlast <;> omega
    have hpre := vecToNat_inj _ _ hrec
    funext i
    by_cases hi : i = Fin.last k
    · subst hi; exact hlast
    · have hlt : i.val < k := by
        have := i.isLt; have : i.val ≠ k := fun heq => hi (Fin.ext heq); omega
      have heq : (⟨i.val, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
      rw [← heq]
      exact congrFun hpre ⟨i.val, hlt⟩

/-- Decode a `Nat` into a `Bool` vector `Fin k → Bool`. -/
def natToVec : (k : Nat) → Nat → (Fin k → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, x => fun i =>
    if h : i.val < k then natToVec k (x / 2) ⟨i.val, h⟩
    else (x % 2 == 1)

private theorem vecToNat_natToVec : ∀ (k x : Nat), x < 2 ^ k → vecToNat (natToVec k x) = x
  | 0, x, hx => by simp [vecToNat]; omega
  | k + 1, x, hx => by
    simp only [vecToNat]
    have hcast : (fun i : Fin k => natToVec (k + 1) x i.castSucc) = natToVec k (x / 2) := by
      funext i; simp [natToVec, Fin.castSucc, i.isLt]
    rw [hcast, vecToNat_natToVec k (x / 2) (by rw [Nat.pow_succ] at hx; omega)]
    have hlast : natToVec (k + 1) x (Fin.last k) = (x % 2 == 1) := by
      simp [natToVec, Fin.last]
    rw [hlast]
    by_cases hmod : x % 2 = 1 <;> simp [hmod] <;> omega

private theorem no_inj_fin {a b : Nat} (hab : b < a) (f : Fin a → Fin b)
    (hinj : ∀ x y, f x = f y → x = y) : False := by
  have hsub_len : ∀ {α : Type} [DecidableEq α] (A B : List α),
      A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro α _ A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro B hnd hsub
      rw [List.nodup_cons] at hnd
      have hxB : x ∈ B := hsub x List.mem_cons_self
      have hsub' : ∀ y ∈ xs, y ∈ B.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun h => by subst h; exact hnd.1 hy)).mpr
          (hsub y (List.mem_cons_of_mem x hy))
      have hlen := List.length_erase_of_mem hxB
      have hpos := List.length_pos_of_mem hxB
      have := ih (B.erase x) hnd.2 hsub'
      simp only [List.length_cons]; omega
  have hnodup_map : ∀ {α β : Type} {g : α → β} (hg : ∀ x y, g x = g y → x = y)
      {l : List α}, l.Nodup → (l.map g).Nodup := by
    intro α β g hg l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro hnd; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2⟩
      rcases List.mem_map.mp hm with ⟨y, hy, hgy⟩
      exact hnd.1 ((hg y x hgy) ▸ hy)
  have hnodup_fr : ∀ n : Nat, (List.finRange n).Nodup := by
    intro n; induction n with
    | zero => exact List.nodup_nil
    | succ n ih =>
      rw [List.finRange_succ_last, List.nodup_append]
      refine ⟨hnodup_map (fun x y h => Fin.ext (by have := congrArg Fin.val h; simpa [Fin.castSucc] using this)) ih,
        by simp, ?_⟩
      intro x hx y hy hEq; subst hEq; simp only [List.mem_singleton] at hy; subst hy
      rcases List.mem_map.mp hx with ⟨z, _, hz⟩
      have := congrArg Fin.val hz; simp [Fin.castSucc, Fin.last] at this; omega
  have hmem_fr : ∀ {n : Nat} (i : Fin n), i ∈ List.finRange n := by
    intro n i; induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      rw [List.finRange_succ_last, List.mem_append]
      by_cases hi : i.val < n
      · left; exact List.mem_map.mpr ⟨⟨i.val, hi⟩, ih ⟨i.val, hi⟩, Fin.ext rfl⟩
      · right; have : i = Fin.last n := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega)
        subst this; simp
  have hnd := hnodup_map hinj (hnodup_fr a)
  have hle := hsub_len ((List.finRange a).map f) (List.finRange b) hnd (fun _ _ => hmem_fr _)
  simp only [List.length_map, List.length_finRange] at hle
  omega

/-- No `Bool`-linear combination of `2ε + 2` vectors in `Fin (2ε) → Bool` can have Gram matrix
`J_{2ε+2} - I_{2ε+2}` under ANY left-`Bool`-linear pairing `φ`. -/
theorem no_gram_j_sub_i (ε : Nat)
    (c : Fin (2 * ε + 2) → (Fin (2 * ε) → Bool))
    (φ : (Fin (2 * ε) → Bool) → (Fin (2 * ε) → Bool) → Bool)
    (hφ_zero : ∀ w, φ (fun _ => false) w = false)
    (hφ_add : ∀ u v w, φ (fun t => xor (u t) (v t)) w = xor (φ u w) (φ v w))
    (hgram : ∀ i j : Fin (2 * ε + 2), φ (c i) (c j) = jSubI i j) : False := by
  let linComb : (Fin (2 * ε + 2) → Bool) → (Fin (2 * ε) → Bool) := fun coeff t =>
    xorFin (2 * ε + 2) (fun i => coeff i && c i t)
  have hφ_lin : ∀ (m : Nat) (a : Fin m → Bool) (v : Fin m → (Fin (2 * ε) → Bool))
      (w : Fin (2 * ε) → Bool),
      φ (fun t => xorFin m (fun i => a i && v i t)) w =
        xorFin m (fun i => a i && φ (v i) w) := by
    intro m a v w
    induction m with
    | zero => exact hφ_zero w
    | succ m ih =>
      simp only [xorFin]
      rw [hφ_add, ih (fun i => a i.castSucc) (fun i => v i.castSucc)]
      cases a (Fin.last m)
      · simp [hφ_zero w]
      · simp
  have hker : ∀ coeff : Fin (2 * ε + 2) → Bool,
      linComb coeff = (fun _ => false) → ∀ k : Fin (2 * ε + 2), coeff k = false := by
    intro coeff hzero k
    have hpair : ∀ j : Fin (2 * ε + 2),
        xorFin (2 * ε + 2) (fun i => coeff i && jSubI i j) = false := by
      intro j
      have h1 := congrArg (fun u => φ u (c j)) hzero
      dsimp only [linComb] at h1
      rw [hφ_zero, hφ_lin] at h1
      rw [xorFin_congr (fun i => by rw [hgram i j])] at h1
      exact h1
    have hmul : xorFin (2 * ε + 2) (fun j =>
        xorFin (2 * ε + 2) (fun i => coeff i && jSubI i j) && jSubI j k) = false := by
      rw [xorFin_congr (g := fun _ => false) (fun j => by rw [hpair j]; rfl)]
      exact xorFin_false _
    have hswap : xorFin (2 * ε + 2) (fun j =>
        xorFin (2 * ε + 2) (fun i => coeff i && jSubI i j) && jSubI j k) =
        coeff k := by
      rw [xorFin_congr (fun j => (xorFin_and_right _ _).symm), xorFin_comm]
      have hinner : ∀ i : Fin (2 * ε + 2),
          xorFin (2 * ε + 2) (fun j => (coeff i && jSubI i j) && jSubI j k) =
          (if i = k then coeff k else false) := by
        intro i
        rw [xorFin_congr (fun j => Bool.and_assoc (coeff i) (jSubI i j) (jSubI j k)),
            xorFin_and_left]
        have hsq : xorFin (2 * ε + 2) (fun j => jSubI i j && jSubI j k) = decide (i = k) :=
          j_sub_i_sq_eq_id (ε + 1) i k
        rw [hsq]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      rw [xorFin_congr hinner, xorFin_ite_eq]
    rw [hswap] at hmul
    exact hmul
  have hinj : ∀ x y : Fin (2 * ε + 2) → Bool, linComb x = linComb y → x = y := by
    intro x y hxy
    let d : Fin (2 * ε + 2) → Bool := fun i => xor (x i) (y i)
    have hd0 : linComb d = (fun _ => false) := by
      funext t
      dsimp only [linComb, d]
      rw [xorFin_congr (g := fun i => xor (x i && c i t) (y i && c i t)) (fun i => by
        dsimp only; cases x i <;> cases y i <;> cases c i t <;> rfl), xorFin_xor]
      have ht := congrFun hxy t
      dsimp only [linComb] at ht
      rw [ht]; cases xorFin (2 * ε + 2) (fun i => y i && c i t) <;> rfl
    funext k
    have hdk := hker d hd0 k
    dsimp only [d] at hdk
    cases hx : x k <;> cases hy : y k <;> simp [hx, hy] at hdk ⊢
  -- Induce an injection `Fin (2^(2ε+2)) → Fin (2^(2ε))`
  let f : Fin (2 ^ (2 * ε + 2)) → Fin (2 ^ (2 * ε)) := fun n =>
    ⟨vecToNat (linComb (natToVec (2 * ε + 2) n.val)), vecToNat_lt _⟩
  have hf_inj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [f] at hval
    have hlc := vecToNat_inj _ _ hval
    have hnv := hinj _ _ hlc
    have h1 := vecToNat_natToVec (2 * ε + 2) a.val a.isLt
    have h2 := vecToNat_natToVec (2 * ε + 2) b.val b.isLt
    exact Fin.ext (by rw [← h1, ← h2, hnv])
  have hlt : 2 ^ (2 * ε) < 2 ^ (2 * ε + 2) := by
    have hpow : 2 ^ (2 * ε + 2) = 4 * 2 ^ (2 * ε) := by
      rw [Nat.pow_add]; simp [Nat.mul_comm]
    have hpos : 0 < 2 ^ (2 * ε) := Nat.pow_pos (by decide)
    omega
  exact no_inj_fin hlt f hf_inj

/-- General-surface $\mathbb{Z}_2$ crossing quadratic form on $K_{3,3}$ for any Euler genus `ε`
and intersection pairing `inter : (Fin ε → Bool) → (Fin ε → Bool) → Bool`:
$Q_\Sigma(h) = \bigoplus_{e \perp f} \langle h(e), h(f) \rangle_\Sigma$.
On $\Sigma$, $K_{3,3}$ has **odd** total crossing parity iff `surfaceK33QuadForm inter h = false`. -/
def surfaceK33QuadForm {ε : Nat}
    (inter : (Fin ε → Bool) → (Fin ε → Bool) → Bool)
    (h : Fin 3 → Fin 3 → (Fin ε → Bool)) : Bool :=
  let e00 := h 0 0; let e01 := h 0 1; let e02 := h 0 2
  let e10 := h 1 0; let e11 := h 1 1; let e12 := h 1 2
  let e20 := h 2 0; let e21 := h 2 1; let e22 := h 2 2
  inter e00 e11 ^^ inter e00 e12 ^^ inter e00 e21 ^^ inter e00 e22 ^^
  inter e01 e10 ^^ inter e01 e12 ^^ inter e01 e20 ^^ inter e01 e22 ^^
  inter e02 e10 ^^ inter e02 e11 ^^ inter e02 e20 ^^ inter e02 e21 ^^
  inter e10 e21 ^^ inter e10 e22 ^^
  inter e11 e20 ^^ inter e11 e22 ^^
  inter e12 e20 ^^ inter e12 e21

/-- Alternating bilinear crossing form $\phi((u_1, v_1), (u_2, v_2)) = \langle u_1, v_2 \rangle_\Sigma \oplus \langle u_2, v_1 \rangle_\Sigma$ on $H_1(\Sigma; \mathbb{Z}_2)^2 \cong \mathbb{F}_2^{2\varepsilon}$. -/
def surfaceSympForm {ε : Nat}
    (inter : (Fin ε → Bool) → (Fin ε → Bool) → Bool)
    (x y : Fin (2 * ε) → Bool) : Bool :=
  let u1 : Fin ε → Bool := fun t => x ⟨t.val, by omega⟩
  let v1 : Fin ε → Bool := fun t => x ⟨ε + t.val, by omega⟩
  let u2 : Fin ε → Bool := fun t => y ⟨t.val, by omega⟩
  let v2 : Fin ε → Bool := fun t => y ⟨ε + t.val, by omega⟩
  xor (inter u1 v2) (inter u2 v1)

/-- Gauge-fixed column vector `c_b = (h(1, b) ⊕ h(0, b), h(2, b) ⊕ h(0, b))` in `Fin (2ε) → Bool`. -/
def gaugeColVec {ε s : Nat} (h : Fin 3 → Fin s → (Fin ε → Bool)) (b : Fin s) : Fin (2 * ε) → Bool :=
  fun t =>
    if ht : t.val < ε then xor (h 1 b ⟨t.val, ht⟩) (h 0 b ⟨t.val, ht⟩)
    else xor (h 2 b ⟨t.val - ε, by omega⟩) (h 0 b ⟨t.val - ε, by omega⟩)

/-- Exact reduction of `surfaceK33QuadForm` to `surfaceSympForm` on the 3 gauge-fixed columns! -/
theorem surfaceK33QuadForm_eq_sympForm {ε : Nat}
    (inter : (Fin ε → Bool) → (Fin ε → Bool) → Bool)
    (hSymm : ∀ u v, inter u v = inter v u)
    (hAddL : ∀ u₁ u₂ v, inter (fun t => xor (u₁ t) (u₂ t)) v = xor (inter u₁ v) (inter u₂ v))
    (h : Fin 3 → Fin 3 → (Fin ε → Bool)) :
    surfaceK33QuadForm inter h =
      xor (xor (surfaceSympForm inter (gaugeColVec h 0) (gaugeColVec h 1))
               (surfaceSympForm inter (gaugeColVec h 0) (gaugeColVec h 2)))
          (surfaceSympForm inter (gaugeColVec h 1) (gaugeColVec h 2)) := by
  have hAddR : ∀ u v₁ v₂, inter u (fun t => xor (v₁ t) (v₂ t)) = xor (inter u v₁) (inter u v₂) := by
    intro u v₁ v₂; rw [hSymm, hAddL, hSymm v₁, hSymm v₂]
  have hPair : ∀ b₁ b₂ : Fin 3,
      surfaceSympForm inter (gaugeColVec h b₁) (gaugeColVec h b₂) =
        xor (inter (fun t => xor (h 1 b₁ t) (h 0 b₁ t)) (fun t => xor (h 2 b₂ t) (h 0 b₂ t)))
            (inter (fun t => xor (h 1 b₂ t) (h 0 b₂ t)) (fun t => xor (h 2 b₁ t) (h 0 b₁ t))) := by
    intro b₁ b₂
    unfold surfaceSympForm gaugeColVec
    have hu : ∀ b : Fin 3,
        (fun t : Fin ε => if ht : (⟨t.val, by omega⟩ : Fin (2 * ε)).val < ε
          then xor (h 1 b ⟨t.val, ht⟩) (h 0 b ⟨t.val, ht⟩)
          else xor (h 2 b ⟨t.val - ε, by omega⟩) (h 0 b ⟨t.val - ε, by omega⟩)) =
        (fun t : Fin ε => xor (h 1 b t) (h 0 b t)) := by
      intro b; funext t; simp [t.isLt]
    have hv : ∀ b : Fin 3,
        (fun t : Fin ε => if ht : (⟨ε + t.val, by omega⟩ : Fin (2 * ε)).val < ε
          then xor (h 1 b ⟨ε + t.val, ht⟩) (h 0 b ⟨ε + t.val, ht⟩)
          else xor (h 2 b ⟨(ε + t.val) - ε, by omega⟩) (h 0 b ⟨(ε + t.val) - ε, by omega⟩)) =
        (fun t : Fin ε => xor (h 2 b t) (h 0 b t)) := by
      intro b; funext t
      have hge : ¬(ε + t.val < ε) := by omega
      simp only [hge, ↓reduceDIte]
      have hsub : (⟨ε + t.val - ε, by omega⟩ : Fin ε) = t := Fin.ext (by dsimp; omega)
      rw [hsub]
    rw [hu b₁, hv b₂, hu b₂, hv b₁]
  rw [hPair 0 1, hPair 0 2, hPair 1 2]
  simp only [hAddL, hAddR]
  unfold surfaceK33QuadForm
  dsimp only
  -- Rewrite all `inter (h a b) (h c d)` to canonical order using `hSymm`, then check Bool XOR identity!
  have s01 : inter (h 0 1) (h 0 0) = inter (h 0 0) (h 0 1) := hSymm _ _
  have s02 : inter (h 0 2) (h 0 0) = inter (h 0 0) (h 0 2) := hSymm _ _
  have s12 : inter (h 0 2) (h 0 1) = inter (h 0 1) (h 0 2) := hSymm _ _
  have s10_01 : inter (h 1 0) (h 0 1) = inter (h 0 1) (h 1 0) := hSymm _ _
  have s10_02 : inter (h 1 0) (h 0 2) = inter (h 0 2) (h 1 0) := hSymm _ _
  have s11_00 : inter (h 1 1) (h 0 0) = inter (h 0 0) (h 1 1) := hSymm _ _
  have s11_02 : inter (h 1 1) (h 0 2) = inter (h 0 2) (h 1 1) := hSymm _ _
  have s12_00 : inter (h 1 2) (h 0 0) = inter (h 0 0) (h 1 2) := hSymm _ _
  have s12_01 : inter (h 1 2) (h 0 1) = inter (h 0 1) (h 1 2) := hSymm _ _
  rw [s01, s02, s12, s10_01, s10_02, s11_00, s11_02, s12_00, s12_01]
  -- Every term is now one of 21 Booleans; prove by AC-cancellation of XOR!
  have xor_cancel : ∀ x y : Bool, xor (xor x y) y = x := by decide
  have xor_ac : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := by decide
  have xor_comm' : ∀ a b : Bool, xor a b = xor b a := by decide
  -- Use `Bool` ring/XOR normalization via `bv_decide` or direct rewrites:
  -- Notice the 3 diagonal-0 terms `inter (h 0 0) (h 0 1)`, `inter (h 0 0) (h 0 2)`, `inter (h 0 1) (h 0 2)`
  -- each appear TWICE on the RHS, and all 18 other terms appear ONCE on both sides!
  generalize inter (h 0 0) (h 1 1) = x1;  generalize inter (h 0 0) (h 1 2) = x2
  generalize inter (h 0 0) (h 2 1) = x3;  generalize inter (h 0 0) (h 2 2) = x4
  generalize inter (h 0 1) (h 1 0) = x5;  generalize inter (h 0 1) (h 1 2) = x6
  generalize inter (h 0 1) (h 2 0) = x7;  generalize inter (h 0 1) (h 2 2) = x8
  generalize inter (h 0 2) (h 1 0) = x9;  generalize inter (h 0 2) (h 1 1) = x10
  generalize inter (h 0 2) (h 2 0) = x11; generalize inter (h 0 2) (h 2 1) = x12
  generalize inter (h 1 0) (h 2 1) = x13; generalize inter (h 1 0) (h 2 2) = x14
  generalize inter (h 1 1) (h 2 0) = x15; generalize inter (h 1 1) (h 2 2) = x16
  generalize inter (h 1 2) (h 2 0) = x17; generalize inter (h 1 2) (h 2 1) = x18
  generalize inter (h 0 0) (h 0 1) = y1;  generalize inter (h 0 0) (h 0 2) = y2
  generalize inter (h 0 1) (h 0 2) = y3
  -- Prove the 21-variable XOR identity by `grind` (or `simp only [Bool.xor_assoc, ...]`)!
  -- First cancel y1, y2, y3 in each of the 3 blocks:
  have hb1 : xor (xor (xor x13 x5) (xor x3 y1)) (xor (xor x15 x1) (xor x7 y1)) =
      xor (xor (xor x13 x5) (xor x3 x15)) (xor x1 x7) := by
    revert x13 x5 x3 y1 x15 x1 x7; decide
  have hb2 : xor (xor (xor x14 x9) (xor x4 y2)) (xor (xor x17 x2) (xor x11 y2)) =
      xor (xor (xor x14 x9) (xor x4 x17)) (xor x2 x11) := by
    revert x14 x9 x4 y2 x17 x2 x11; decide
  have hb3 : xor (xor (xor x16 x10) (xor x8 y3)) (xor (xor x18 x6) (xor x12 y3)) =
      xor (xor (xor x16 x10) (xor x8 x18)) (xor x6 x12) := by
    revert x16 x10 x8 y3 x18 x6 x12; decide
  rw [hb1, hb2, hb3]
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  ac_rfl

/-- Surface odd-crossing predicate for $K_{3, s}$ on a surface of Euler genus `ε` with intersection
form `inter`. -/
def surfaceIsOdd {ε s : Nat}
    (inter : (Fin ε → Bool) → (Fin ε → Bool) → Bool)
    (h : Fin 3 → Fin s → (Fin ε → Bool))
    (_ : Fin 3 × Fin 3 × Fin 3) (tb : Fin s × Fin s × Fin s) : Bool :=
  !(surfaceK33QuadForm inter (fun a j =>
    h a (match j with | 0 => tb.1 | 1 => tb.2.1 | 2 => tb.2.2)))

/-- **Theorem A4 (Strong Form) — Universal Symplectic-Rank Genus Threshold Theorem
(`symplectic_rank_genus_threshold_strong`)**:
For EVERY Euler genus $\varepsilon \ge 0$, EVERY symmetric bilinear intersection form
`inter : (Fin ε → Bool) → (Fin ε → Bool) → Bool`, and EVERY homology assignment
`h : Fin 3 → Fin (2 * ε + 3) → (Fin ε → Bool)` on $K_{3, 2\varepsilon + 3}$,
at least **$2\varepsilon + 1$** of the $K_{3,3}$ subgraphs have odd crossing parity!
(This matches the exact values $1, 3, 5$ for $S^2, \mathbb{RP}^2, \mathbb{T}^2$ simultaneously!) -/
theorem symplectic_rank_genus_threshold_strong (ε : Nat)
    (inter : (Fin ε → Bool) → (Fin ε → Bool) → Bool)
    (hZero : ∀ v, inter (fun _ => false) v = false)
    (hSymm : ∀ u v, inter u v = inter v u)
    (hAddL : ∀ u₁ u₂ v, inter (fun t => xor (u₁ t) (u₂ t)) v = xor (inter u₁ v) (inter u₂ v))
    (h : Fin 3 → Fin (2 * ε + 3) → (Fin ε → Bool)) :
    2 * ε + 1 ≤ countOddK33 3 (2 * ε + 3) (surfaceIsOdd inter h) := by
  let s := 2 * ε + 3
  let n := 2 * ε + 2
  let φ := surfaceSympForm inter
  have hφ_zero : ∀ w, φ (fun _ => false) w = false := by
    intro w; unfold φ surfaceSympForm; dsimp only
    rw [hZero, hSymm _ (fun _ => false), hZero]; rfl
  have hφ_symm : ∀ x y, φ x y = φ y x := by
    intro x y; unfold φ surfaceSympForm; dsimp only
    cases inter (fun t => x ⟨t.val, by omega⟩) (fun t => y ⟨ε + t.val, by omega⟩) <;>
      cases inter (fun t => y ⟨t.val, by omega⟩) (fun t => x ⟨ε + t.val, by omega⟩) <;> rfl
  have hφ_self : ∀ x, φ x x = false := by
    intro x; unfold φ surfaceSympForm; dsimp only
    cases inter (fun t => x ⟨t.val, by omega⟩) (fun t => x ⟨ε + t.val, by omega⟩) <;> rfl
  have hφ_addL : ∀ x₁ x₂ y, φ (fun t => xor (x₁ t) (x₂ t)) y = xor (φ x₁ y) (φ x₂ y) := by
    intro x₁ x₂ y; unfold φ surfaceSympForm; dsimp only
    have hAddR : ∀ u v₁ v₂, inter u (fun t => xor (v₁ t) (v₂ t)) = xor (inter u v₁) (inter u v₂) := by
      intro u v₁ v₂; rw [hSymm, hAddL, hSymm v₁, hSymm v₂]
    rw [hAddL, hAddR]
    cases inter (fun t => x₁ ⟨t.val, by omega⟩) (fun t => y ⟨ε + t.val, by omega⟩) <;>
    cases inter (fun t => x₂ ⟨t.val, by omega⟩) (fun t => y ⟨ε + t.val, by omega⟩) <;>
    cases inter (fun t => y ⟨t.val, by omega⟩) (fun t => x₁ ⟨ε + t.val, by omega⟩) <;>
    cases inter (fun t => y ⟨t.val, by omega⟩) (fun t => x₂ ⟨ε + t.val, by omega⟩) <;> rfl
  -- Translate columns by column 0: `w i = gaugeColVec h (i + 1) ⊕ gaugeColVec h 0` for `i : Fin n`
  let c0 : Fin (2 * ε) → Bool := gaugeColVec h 0
  let w : Fin n → (Fin (2 * ε) → Bool) := fun i t =>
    xor (gaugeColVec h ⟨i.val + 1, by omega⟩ t) (c0 t)
  -- Helper: crossing parity of triple `(b₁, b₂, b₃)` in terms of `φ` on `w`!
  have hQ_zero : ∀ i j : Fin n,
      surfaceK33QuadForm inter (fun a k =>
        h a (match k with | 0 => (0 : Fin s) | 1 => ⟨i.val + 1, by omega⟩ | 2 => ⟨j.val + 1, by omega⟩)) =
      φ (w i) (w j) := by
    intro i j
    rw [surfaceK33QuadForm_eq_sympForm inter hSymm hAddL]
    have hφ_addR : ∀ x y₁ y₂, φ x (fun t => xor (y₁ t) (y₂ t)) = xor (φ x y₁) (φ x y₂) := by
      intro x y₁ y₂; rw [hφ_symm, hφ_addL, hφ_symm y₁, hφ_symm y₂]
    dsimp only [w]
    rw [hφ_addL, hφ_addR, hφ_addR, hφ_self c0]
    have hci : gaugeColVec (fun a (k : Fin 3) =>
        h a (match k with | 0 => (0 : Fin s) | 1 => ⟨i.val + 1, by omega⟩ | 2 => ⟨j.val + 1, by omega⟩)) 1 =
        gaugeColVec h ⟨i.val + 1, by omega⟩ := rfl
    have hcj : gaugeColVec (fun a (k : Fin 3) =>
        h a (match k with | 0 => (0 : Fin s) | 1 => ⟨i.val + 1, by omega⟩ | 2 => ⟨j.val + 1, by omega⟩)) 2 =
        gaugeColVec h ⟨j.val + 1, by omega⟩ := rfl
    have hc0' : gaugeColVec (fun a (k : Fin 3) =>
        h a (match k with | 0 => (0 : Fin s) | 1 => ⟨i.val + 1, by omega⟩ | 2 => ⟨j.val + 1, by omega⟩)) 0 = c0 := rfl
    rw [hc0', hci, hcj]
    change xor (xor (φ c0 (gaugeColVec h ⟨i.val + 1, by omega⟩))
                    (φ c0 (gaugeColVec h ⟨j.val + 1, by omega⟩)))
               (φ (gaugeColVec h ⟨i.val + 1, by omega⟩) (gaugeColVec h ⟨j.val + 1, by omega⟩)) = _
    rw [hφ_symm (gaugeColVec h ⟨i.val + 1, by omega⟩) c0]
    cases φ c0 (gaugeColVec h ⟨i.val + 1, by omega⟩) <;>
    cases φ c0 (gaugeColVec h ⟨j.val + 1, by omega⟩) <;>
    cases φ (gaugeColVec h ⟨i.val + 1, by omega⟩) (gaugeColVec h ⟨j.val + 1, by omega⟩) <;> rfl
  have hQ_pos : ∀ i j k : Fin n,
      surfaceK33QuadForm inter (fun a idx =>
        h a (match idx with | 0 => ⟨i.val + 1, by omega⟩ | 1 => ⟨j.val + 1, by omega⟩ | 2 => ⟨k.val + 1, by omega⟩)) =
      xor (xor (φ (w i) (w j)) (φ (w i) (w k))) (φ (w j) (w k)) := by
    intro i j k
    rw [surfaceK33QuadForm_eq_sympForm inter hSymm hAddL]
    have hφ_addR : ∀ x y₁ y₂, φ x (fun t => xor (y₁ t) (y₂ t)) = xor (φ x y₁) (φ x y₂) := by
      intro x y₁ y₂; rw [hφ_symm, hφ_addL, hφ_symm y₁, hφ_symm y₂]
    dsimp only [w]
    rw [hφ_addL, hφ_addR, hφ_addR, hφ_addL, hφ_addR, hφ_addR, hφ_addL, hφ_addR, hφ_addR, hφ_self c0]
    have hci : gaugeColVec (fun a (idx : Fin 3) =>
        h a (match idx with | 0 => ⟨i.val + 1, by omega⟩ | 1 => ⟨j.val + 1, by omega⟩ | 2 => ⟨k.val + 1, by omega⟩)) 0 =
        gaugeColVec h ⟨i.val + 1, by omega⟩ := rfl
    have hcj : gaugeColVec (fun a (idx : Fin 3) =>
        h a (match idx with | 0 => ⟨i.val + 1, by omega⟩ | 1 => ⟨j.val + 1, by omega⟩ | 2 => ⟨k.val + 1, by omega⟩)) 1 =
        gaugeColVec h ⟨j.val + 1, by omega⟩ := rfl
    have hck : gaugeColVec (fun a (idx : Fin 3) =>
        h a (match idx with | 0 => ⟨i.val + 1, by omega⟩ | 1 => ⟨j.val + 1, by omega⟩ | 2 => ⟨k.val + 1, by omega⟩)) 2 =
        gaugeColVec h ⟨k.val + 1, by omega⟩ := rfl
    rw [hci, hcj, hck]
    change xor (xor (φ (gaugeColVec h ⟨i.val + 1, by omega⟩) (gaugeColVec h ⟨j.val + 1, by omega⟩))
                    (φ (gaugeColVec h ⟨i.val + 1, by omega⟩) (gaugeColVec h ⟨k.val + 1, by omega⟩)))
               (φ (gaugeColVec h ⟨j.val + 1, by omega⟩) (gaugeColVec h ⟨k.val + 1, by omega⟩)) = _
    rw [hφ_symm (gaugeColVec h ⟨i.val + 1, by omega⟩) c0,
        hφ_symm (gaugeColVec h ⟨j.val + 1, by omega⟩) c0]
    generalize φ (gaugeColVec h ⟨i.val + 1, by omega⟩) (gaugeColVec h ⟨j.val + 1, by omega⟩) = a
    generalize φ (gaugeColVec h ⟨i.val + 1, by omega⟩) (gaugeColVec h ⟨k.val + 1, by omega⟩) = b
    generalize φ (gaugeColVec h ⟨j.val + 1, by omega⟩) (gaugeColVec h ⟨k.val + 1, by omega⟩) = c
    generalize φ c0 (gaugeColVec h ⟨i.val + 1, by omega⟩) = d
    generalize φ c0 (gaugeColVec h ⟨j.val + 1, by omega⟩) = e
    generalize φ c0 (gaugeColVec h ⟨k.val + 1, by omega⟩) = f
    revert a b c d e f; decide
  -- By `no_gram_j_sub_i`, there MUST exist `u < v` in `Fin n` with `φ (w u) (w v) = false`!
  have hex : ∃ u v : Fin n, u.val < v.val ∧ φ (w u) (w v) = false := by
    apply Classical.byContradiction
    intro hno
    apply no_gram_j_sub_i ε w φ hφ_zero hφ_addL
    intro i j
    unfold jSubI
    by_cases hij : i = j
    · subst hij; simp [hφ_self]
    · simp only [hij, ne_eq, not_false_eq_true, decide_true]
      by_cases hlt : i.val < j.val
      · cases hf : φ (w i) (w j)
        · exact absurd ⟨i, j, hlt, hf⟩ hno
        · rfl
      · have hgt : j.val < i.val := by
          have : i.val ≠ j.val := fun heq => hij (Fin.ext heq); omega
        rw [hφ_symm]
        cases hf : φ (w j) (w i)
        · exact absurd ⟨j, i, hgt, hf⟩ hno
        · rfl
  rcases hex with ⟨u, v, huv, hφ_uv⟩
  -- Build an explicit list of `2ε + 1` pairwise distinct odd triples in `Fin s × Fin s × Fin s`!
  let sort3 (a b c : Fin s) : Fin s × Fin s × Fin s :=
    if a.val < b.val then
      if b.val < c.val then (a, b, c)
      else if a.val < c.val then (a, c, b)
      else (c, a, b)
    else
      if a.val < c.val then (b, a, c)
      else if b.val < c.val then (b, c, a)
      else (c, b, a)
  let up : Fin s := ⟨u.val + 1, by omega⟩
  let vp : Fin s := ⟨v.val + 1, by omega⟩
  -- For each `z : Fin n` with `z ≠ u ∧ z ≠ v`, produce an odd triple:
  -- - if `φ (w u) (w z) = false`, triple `(0, min(u+1, z+1), max(u+1, z+1))`
  -- - else if `φ (w v) (w z) = false`, triple `(0, min(v+1, z+1), max(v+1, z+1))`
  -- - else (both `true`), triple `sort3 (u+1) (v+1) (z+1)`!
  let mkTriple (z : Fin n) : Fin s × Fin s × Fin s :=
    let zp : Fin s := ⟨z.val + 1, by omega⟩
    if φ (w u) (w z) = false then
      if u.val < z.val then (0, up, zp) else (0, zp, up)
    else if φ (w v) (w z) = false then
      if v.val < z.val then (0, vp, zp) else (0, zp, vp)
    else
      sort3 up vp zp
  -- All odd triples list from `countOddK33`:
  let allOdd : List (Fin s × Fin s × Fin s) :=
    (List.finRange s).flatMap fun b₁ =>
      (List.finRange s).flatMap fun b₂ =>
        ((List.finRange s).filter fun b₃ =>
          decide (b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ surfaceIsOdd inter h (0, 1, 2) (b₁, b₂, b₃) = true)).map
          (fun b₃ => (b₁, b₂, b₃))
  have hallOdd_len : allOdd.length = countOddK33 3 s (surfaceIsOdd inter h) := by
    rw [countOddK33_3_eq]
    have hfilt : ∀ (m : Nat) (p : Fin m → Bool),
        ((List.finRange m).filter p).length = sumFinNat m (fun i => if p i = true then 1 else 0) := by
      intro m p; induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_map, List.length_map]
        have hcomp : (p ∘ Fin.castSucc) = (fun i => p i.castSucc) := rfl
        rw [hcomp, ih (fun i => p i.castSucc)]
        simp only [sumFinNat, List.filter_cons, List.filter_nil]
        cases p (Fin.last m) <;> simp
    have hflat : ∀ {α : Type} (m : Nat) (f : Fin m → List α),
        ((List.finRange m).flatMap f).length = sumFinNat m (fun i => (f i).length) := by
      intro α m f; induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.finRange_succ_last, List.flatMap_append, List.length_append, List.flatMap_map,
            ih (fun i => f i.castSucc)]
        simp only [sumFinNat, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    dsimp only [allOdd]
    rw [hflat]; apply sumFinNat_congr'; intro b₁
    rw [hflat]; apply sumFinNat_congr'; intro b₂
    rw [List.length_map, hfilt]; apply sumFinNat_congr'; intro b₃
    by_cases hc : b₁.val < b₂.val ∧ b₂.val < b₃.val ∧ surfaceIsOdd inter h (0, 1, 2) (b₁, b₂, b₃) = true <;>
      simp [hc]
  have hmem_fr : ∀ {m : Nat} (i : Fin m), i ∈ List.finRange m := by
    intro m i; induction m with
    | zero => exact Fin.elim0 i
    | succ m ih =>
      rw [List.finRange_succ_last, List.mem_append]
      by_cases hi : i.val < m
      · left; exact List.mem_map.mpr ⟨⟨i.val, hi⟩, ih ⟨i.val, hi⟩, Fin.ext rfl⟩
      · right; have : i = Fin.last m := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega)
        subst this; simp
  have hmem_allOdd : ∀ b₁ b₂ b₃ : Fin s,
      b₁.val < b₂.val → b₂.val < b₃.val →
      surfaceIsOdd inter h (0, 1, 2) (b₁, b₂, b₃) = true →
      (b₁, b₂, b₃) ∈ allOdd := by
    intro b₁ b₂ b₃ h12 h23 ho
    dsimp only [allOdd]
    refine List.mem_flatMap.mpr ⟨b₁, hmem_fr b₁, List.mem_flatMap.mpr ⟨b₂, hmem_fr b₂,
      List.mem_map.mpr ⟨b₃, List.mem_filter.mpr ⟨hmem_fr b₃, by simp [h12, h23, ho]⟩, rfl⟩⟩⟩
  -- Build the list `others` of `z : Fin n` with `z ≠ u ∧ z ≠ v`, and witness list `(0, up, vp) :: others.map mkTriple`
  let others : List (Fin n) := (List.finRange n).filter (fun z => decide (z ≠ u ∧ z ≠ v))
  let witness : List (Fin s × Fin s × Fin s) := (0, up, vp) :: others.map mkTriple
  -- Helper: `surfaceIsOdd` on `(0, i+1, j+1)` when `φ (w i) (w j) = false`
  have hodd_0 : ∀ i j : Fin n, i.val < j.val → φ (w i) (w j) = false →
      ((0 : Fin s), (⟨i.val + 1, by omega⟩ : Fin s), (⟨j.val + 1, by omega⟩ : Fin s)) ∈ allOdd := by
    intro i j hij hφ
    apply hmem_allOdd _ _ _ (by dsimp; omega) (by dsimp; omega)
    unfold surfaceIsOdd; rw [hQ_zero i j, hφ]; rfl
  -- Helper: `surfaceIsOdd` on `sort3 up vp zp` when `z ≠ u, z ≠ v, φ(w u, w z) = true, φ(w v, w z) = true`
  have hodd_pos : ∀ z : Fin n, z ≠ u → z ≠ v →
      φ (w u) (w z) = true → φ (w v) (w z) = true →
      sort3 up vp ⟨z.val + 1, by omega⟩ ∈ allOdd := by
    intro z hzu hzv huz hvz
    have hzu' : z.val ≠ u.val := fun heq => hzu (Fin.ext heq)
    have hzv' : z.val ≠ v.val := fun heq => hzv (Fin.ext heq)
    have h_uvz : ∀ i j k : Fin n, i.val < j.val → j.val < k.val →
        xor (xor (φ (w i) (w j)) (φ (w i) (w k))) (φ (w j) (w k)) = false →
        ((⟨i.val + 1, by omega⟩ : Fin s), (⟨j.val + 1, by omega⟩ : Fin s),
         (⟨k.val + 1, by omega⟩ : Fin s)) ∈ allOdd := by
      intro i j k hij hjk hxor
      apply hmem_allOdd _ _ _ (by dsimp; omega) (by dsimp; omega)
      unfold surfaceIsOdd; rw [hQ_pos i j k, hxor]; rfl
    dsimp only [sort3, up, vp]
    have huv' : u.val + 1 < v.val + 1 := by omega
    rw [if_pos huv']
    by_cases hvz_lt : v.val + 1 < z.val + 1
    · rw [if_pos hvz_lt]
      exact h_uvz u v z huv (by omega) (by rw [hφ_uv, huz, hvz]; rfl)
    · rw [if_neg hvz_lt]
      by_cases huz_lt : u.val + 1 < z.val + 1
      · rw [if_pos huz_lt]
        exact h_uvz u z v (by omega) (by omega) (by rw [huz, hφ_uv, hφ_symm (w z) (w v), hvz]; rfl)
      · rw [if_neg huz_lt]
        exact h_uvz z u v (by omega) huv (by rw [hφ_symm (w z) (w u), huz, hφ_symm (w z) (w v), hvz, hφ_uv]; rfl)
  -- Every element of `witness` is in `allOdd`
  have hwit_sub : ∀ x ∈ witness, x ∈ allOdd := by
    intro x hx
    simp only [witness, List.mem_cons] at hx
    rcases hx with rfl | hmap
    · exact hodd_0 u v huv hφ_uv
    · rcases List.mem_map.mp hmap with ⟨z, hz, rfl⟩
      have hne := (List.mem_filter.mp hz).2
      simp only [decide_eq_true_eq] at hne
      rcases hne with ⟨hzu, hzv⟩
      have hzu' : z.val ≠ u.val := fun heq => hzu (Fin.ext heq)
      have hzv' : z.val ≠ v.val := fun heq => hzv (Fin.ext heq)
      dsimp only [mkTriple]
      by_cases c1 : φ (w u) (w z) = false
      · rw [if_pos c1]
        by_cases hlt : u.val < z.val
        · rw [if_pos hlt]; exact hodd_0 u z hlt c1
        · rw [if_neg hlt]; exact hodd_0 z u (by omega) (by rw [hφ_symm]; exact c1)
      · rw [if_neg c1]
        have h1 : φ (w u) (w z) = true := by
          cases h' : φ (w u) (w z) with | false => exact absurd h' c1 | true => rfl
        by_cases c2 : φ (w v) (w z) = false
        · rw [if_pos c2]
          by_cases hlt : v.val < z.val
          · rw [if_pos hlt]; exact hodd_0 v z hlt c2
          · rw [if_neg hlt]; exact hodd_0 z v (by omega) (by rw [hφ_symm]; exact c2)
        · rw [if_neg c2]
          have h2 : φ (w v) (w z) = true := by
            cases h' : φ (w v) (w z) with | false => exact absurd h' c2 | true => rfl
          exact hodd_pos z hzu hzv h1 h2
  -- Extract the unique element `∉ {0, up, vp}` from `mkTriple z` to prove `witness.Nodup`!
  have hsort3 : ∀ a b c : Fin s,
      let t := sort3 a b c
      (t.1.val = c.val ∨ t.2.1.val = c.val ∨ t.2.2.val = c.val) ∧
      (∀ x ∈ [t.1.val, t.2.1.val, t.2.2.val], x = a.val ∨ x = b.val ∨ x = c.val) := by
    intro a b c; dsimp only [sort3]
    by_cases h1 : a.val < b.val
    · rw [if_pos h1]
      by_cases h2 : b.val < c.val
      · rw [if_pos h2]; exact ⟨Or.inr (Or.inr rfl), by simp⟩
      · rw [if_neg h2]
        by_cases h3 : a.val < c.val
        · rw [if_pos h3]; exact ⟨Or.inr (Or.inl rfl), by simp⟩
        · rw [if_neg h3]; exact ⟨Or.inl rfl, by simp⟩
    · rw [if_neg h1]
      by_cases h2 : a.val < c.val
      · rw [if_pos h2]; exact ⟨Or.inr (Or.inr rfl), by simp⟩
      · rw [if_neg h2]
        by_cases h3 : b.val < c.val
        · rw [if_pos h3]; exact ⟨Or.inr (Or.inl rfl), by simp⟩
        · rw [if_neg h3]; exact ⟨Or.inl rfl, by simp⟩
  have hrec_z : ∀ z : Fin n, z ≠ u → z ≠ v →
      let t := mkTriple z
      (t.1.val = z.val + 1 ∨ t.2.1.val = z.val + 1 ∨ t.2.2.val = z.val + 1) ∧
      (∀ x ∈ [t.1.val, t.2.1.val, t.2.2.val], x = 0 ∨ x = u.val + 1 ∨ x = v.val + 1 ∨ x = z.val + 1) := by
    intro z _ _
    dsimp only [mkTriple]
    by_cases c1 : φ (w u) (w z) = false
    · rw [if_pos c1]
      by_cases hlt : u.val < z.val
      · rw [if_pos hlt]; exact ⟨Or.inr (Or.inr rfl), by simp [up]⟩
      · rw [if_neg hlt]; exact ⟨Or.inr (Or.inl rfl), by simp [up]⟩
    · rw [if_neg c1]
      by_cases c2 : φ (w v) (w z) = false
      · rw [if_pos c2]
        by_cases hlt : v.val < z.val
        · rw [if_pos hlt]; exact ⟨Or.inr (Or.inr rfl), by simp [vp]⟩
        · rw [if_neg hlt]; exact ⟨Or.inr (Or.inl rfl), by simp [vp]⟩
      · rw [if_neg c2]
        have hs := hsort3 up vp ⟨z.val + 1, by omega⟩
        refine ⟨hs.1, fun x hx => ?_⟩
        rcases hs.2 x hx with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h3))
  have hmk_ne0 : ∀ z ∈ others, mkTriple z ≠ (0, up, vp) := by
    intro z hz hEq
    have hne := (List.mem_filter.mp hz).2
    simp only [decide_eq_true_eq] at hne
    have hr := (hrec_z z hne.1 hne.2).1
    rw [hEq] at hr
    dsimp only [up, vp] at hr
    have h0 : (0 : Fin s).val = 0 := rfl
    rw [h0] at hr
    have hzu' : z.val ≠ u.val := fun h' => hne.1 (Fin.ext h')
    have hzv' : z.val ≠ v.val := fun h' => hne.2 (Fin.ext h')
    omega
  have hmk_inj : ∀ z₁ ∈ others, ∀ z₂ ∈ others, mkTriple z₁ = mkTriple z₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hne1 := (List.mem_filter.mp hz₁).2
    have hne2 := (List.mem_filter.mp hz₂).2
    simp only [decide_eq_true_eq] at hne1 hne2
    have hr1 := (hrec_z z₁ hne1.1 hne1.2).1
    have hr2 := (hrec_z z₂ hne2.1 hne2.2).2
    rw [hEq] at hr1
    have hzu1 : z₁.val ≠ u.val := fun h' => hne1.1 (Fin.ext h')
    have hzv1 : z₁.val ≠ v.val := fun h' => hne1.2 (Fin.ext h')
    have hmem : z₁.val + 1 ∈ [(mkTriple z₂).1.val, (mkTriple z₂).2.1.val, (mkTriple z₂).2.2.val] := by
      rcases hr1 with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    have hor := hr2 (z₁.val + 1) hmem
    exact Fin.ext (by omega)
  have hnodup_fr : (List.finRange n).Nodup := by
    have hnodup_map : ∀ {α β : Type} {g : α → β} (hg : ∀ x y, g x = g y → x = y)
        {l : List α}, l.Nodup → (l.map g).Nodup := by
      intro α β g hg l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2⟩
        rcases List.mem_map.mp hm with ⟨y, hy, hgy⟩
        exact hnd.1 ((hg y x hgy) ▸ hy)
    have hnd : ∀ m : Nat, (List.finRange m).Nodup := by
      intro m; induction m with
      | zero => exact List.nodup_nil
      | succ m ih =>
        rw [List.finRange_succ_last, List.nodup_append]
        refine ⟨hnodup_map (fun x y h => Fin.ext (by have := congrArg Fin.val h; simpa [Fin.castSucc] using this)) ih,
          by simp, ?_⟩
        intro x hx y hy hEq; subst hEq; simp only [List.mem_singleton] at hy; subst hy
        rcases List.mem_map.mp hx with ⟨a, _, ha⟩
        have := congrArg Fin.val ha; simp [Fin.castSucc, Fin.last] at this; omega
    exact hnd n
  have hothers_nd : others.Nodup := hnodup_fr.filter _
  have hwit_nd : witness.Nodup := by
    dsimp only [witness]
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, ?_⟩
    · rcases List.mem_map.mp hm with ⟨z, hz, hEq⟩
      exact hmk_ne0 z hz hEq
    · -- `others.map mkTriple` is Nodup since `mkTriple` is injective on `others`
      have haux : ∀ (l : List (Fin n)), l.Nodup → (∀ z ∈ l, z ∈ others) → (l.map mkTriple).Nodup := by
        intro l hl hsub
        induction l with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          rw [List.nodup_cons] at hl
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hl.2 (fun z hz => hsub z (List.mem_cons_of_mem x hz))⟩
          rcases List.mem_map.mp hm with ⟨y, hy, hEq⟩
          have hyx := hmk_inj y (hsub y (List.mem_cons_of_mem x hy)) x (hsub x List.mem_cons_self) hEq
          exact hl.1 (hyx ▸ hy)
      exact haux others hothers_nd (fun _ hz => hz)
  have hsub_len : ∀ {α : Type} [DecidableEq α] (A B : List α),
      A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro α _ A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro B hnd hsub
      rw [List.nodup_cons] at hnd
      have hxB : x ∈ B := hsub x List.mem_cons_self
      have hsub' : ∀ y ∈ xs, y ∈ B.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun h => by subst h; exact hnd.1 hy)).mpr
          (hsub y (List.mem_cons_of_mem x hy))
      have hlen := List.length_erase_of_mem hxB
      have hpos := List.length_pos_of_mem hxB
      have := ih (B.erase x) hnd.2 hsub'
      simp only [List.length_cons]; omega
  have hothers_len : others.length = 2 * ε := by
    -- `others` is `List.finRange (2ε+2)` minus `{u, v}`
    have hfilt_len : ((List.finRange n).filter (fun z => decide (z ≠ u ∧ z ≠ v))).length =
        sumFinNat n (fun z => if z ≠ u ∧ z ≠ v then 1 else 0) := by
      have hgen : ∀ (m : Nat) (p : Fin m → Bool),
          ((List.finRange m).filter p).length = sumFinNat m (fun i => if p i = true then 1 else 0) := by
        intro m p; induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_map, List.length_map]
          have hcomp : (p ∘ Fin.castSucc) = (fun i => p i.castSucc) := rfl
          rw [hcomp, ih (fun i => p i.castSucc)]
          simp only [sumFinNat, List.filter_cons, List.filter_nil]
          cases p (Fin.last m) <;> simp
      rw [hgen]; apply sumFinNat_congr'; intro z
      by_cases h' : z ≠ u ∧ z ≠ v <;> simp [h']
    dsimp only [others]; rw [hfilt_len]
    have hsplit : sumFinNat n (fun z => (if z ≠ u ∧ z ≠ v then 1 else 0) +
        (if z = u then 1 else 0) + (if z = v then 1 else 0)) = sumFinNat n (fun _ => 1) := by
      apply sumFinNat_congr'; intro z
      have huv_ne : u ≠ v := fun h' => by subst h'; omega
      by_cases hu : z = u
      · subst hu; simp [huv_ne]
      · by_cases hv : z = v
        · subst hv; simp [hu]
        · simp [hu, hv]
    have hite : ∀ (m : Nat) (a : Fin m), sumFinNat m (fun i => if i = a then 1 else 0) = 1 := by
      intro m a; induction m with
      | zero => exact Fin.elim0 a
      | succ m ih =>
        simp only [sumFinNat]
        by_cases ha : a = Fin.last m
        · subst ha
          rw [sumFinNat_congr' (g := fun _ => 0) (fun i => by
            have : i.castSucc ≠ Fin.last m := fun h' => by
              have := congrArg Fin.val h'; simp [Fin.castSucc, Fin.last] at this; omega
            simp [this]), sumFinNat_zero']; simp
        · have hlt : a.val < m := by
            have := a.isLt; have : a.val ≠ m := fun h' => ha (Fin.ext h'); omega
          let a' : Fin m := ⟨a.val, hlt⟩
          rw [sumFinNat_congr' (g := fun i => if i = a' then 1 else 0) (fun i => by
            by_cases hi : i = a'
            · subst hi; have : a'.castSucc = a := Fin.ext rfl; simp [this]
            · have : i.castSucc ≠ a := fun h' => hi (Fin.ext (by
                have := congrArg Fin.val h'; simpa [Fin.castSucc] using this))
              simp [hi, this]), ih a']
          have : Fin.last m ≠ a := Ne.symm ha; simp [this]
    rw [sumFinNat_add', sumFinNat_add', hite n u, hite n v, sumFinNat_const'] at hsplit
    have hn_val : n * 1 = 2 * ε + 2 := by dsimp [n]; omega
    rw [hn_val] at hsplit
    omega
  have hle := hsub_len witness allOdd hwit_nd hwit_sub
  rw [hallOdd_len] at hle
  simp only [witness, List.length_cons, List.length_map, hothers_len] at hle
  omega

/-- **Theorem A4 — Universal Symplectic-Rank Genus Threshold Theorem
(`symplectic_rank_genus_threshold`)**:
For EVERY closed surface $\Sigma$ of Euler genus $\varepsilon \ge 0$, every homology profile on
$K_{3, 2\varepsilon + 3}$ leaves at least **1** (in fact $\ge 2\varepsilon + 1$) odd-crossing
$K_{3,3}$ subgraph! -/
theorem symplectic_rank_genus_threshold (ε : Nat)
    (inter : (Fin ε → Bool) → (Fin ε → Bool) → Bool)
    (hZero : ∀ v, inter (fun _ => false) v = false)
    (hSymm : ∀ u v, inter u v = inter v u)
    (hAddL : ∀ u₁ u₂ v, inter (fun t => xor (u₁ t) (u₂ t)) v = xor (inter u₁ v) (inter u₂ v))
    (h : Fin 3 → Fin (2 * ε + 3) → (Fin ε → Bool)) :
    1 ≤ countOddK33 3 (2 * ε + 3) (surfaceIsOdd inter h) := by
  have hstrong := symplectic_rank_genus_threshold_strong ε inter hZero hSymm hAddL h
  omega

/-- **Universal Genus Master Bound (`universal_genus_master_bound`)**:
For EVERY closed surface $\Sigma$ of Euler genus $\varepsilon \ge 0$, combining Theorem A1
(`surface_homology_conditioned_ht`) with Theorem A4 (`symplectic_rank_genus_threshold_strong`,
$N_{\min} \ge 2\varepsilon + 1$) cancels the factor $(2\varepsilon + 1)$ identically, proving for
$K_{3, 2\varepsilon + 3}$ on $\Sigma$:
1. Genus-independent sharp geometric bound: $m^2 \le 2\, S_A S_B$,
2. Genus-independent linear bound: $2 m^2 \le (S_A + S_B)^2$,
3. And the direct genus-threshold bound: $m^2 \le 2(2\varepsilon + 1)\, S_A S_B$. -/
theorem universal_genus_master_bound
    {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
    [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]
    (ε : Nat)
    (inter : (Fin ε → Bool) → (Fin ε → Bool) → Bool)
    (hZero : ∀ v, inter (fun _ => false) v = false)
    (hSymm : ∀ u v, inter u v = inter v u)
    (hAddL : ∀ u₁ u₂ v, inter (fun t => xor (u₁ t) (u₂ t)) v = xor (inter u₁ v) (inter u₂ v))
    {numH : Nat}
    (w : Fin numH → K)
    (hw_nonneg : ∀ idx : Fin numH, 0 ≤ w idx)
    (hw_sum : ElectroidSurface.sumFin numH w = 1)
    (prof : Fin numH → Fin 3 → Fin (2 * ε + 3) → (Fin ε → Bool))
    (q : Fin numH → (Fin 3 × Fin (2 * ε + 3)) → (Fin 3 × Fin (2 * ε + 3)) → K)
    (hq_nonneg : ∀ idx a₁ a₂ b₁ b₂, a₁.val < a₂.val → b₁.val < b₂.val →
      0 ≤ q idx (a₁, b₁) (a₂, b₂) ∧ 0 ≤ q idx (a₁, b₂) (a₂, b₁))
    (hq_odd : ∀ idx a₁ a₂ a₃ b₁ b₂ b₃,
      a₁.val < a₂.val → a₂.val < a₃.val → b₁.val < b₂.val → b₂.val < b₃.val →
      surfaceIsOdd inter (prof idx) (a₁, a₂, a₃) (b₁, b₂, b₃) = true →
      1 ≤ k33IndepSum (q idx) a₁ a₂ a₃ b₁ b₂ b₃)
    (C : Fin (3 + (2 * ε + 3)) → Fin (3 + (2 * ε + 3)) → K)
    (hSA_nn : 0 ≤ sumA C) (hSB_nn : 0 ≤ sumB C)
    (m : K) (hm_pos : 0 < m)
    (hGrove : ∀ a₁ a₂ b₁ b₂, a₁.val < a₂.val → b₁.val < b₂.val →
      ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₁) (a₂, b₂)) ≤
        (C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂)) / (m * m) ∧
      ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₂) (a₂, b₁)) ≤
        (C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂)) / (m * m)) :
    (m * m ≤ 2 * sumA C * sumB C) ∧
    (2 * (m * m) ≤ (sumA C + sumB C) * (sumA C + sumB C)) ∧
    (m * m ≤ 2 * (2 * natK ε + 1) * sumA C * sumB C) := by
  have hMain := surface_homology_conditioned_ht (Nat.le_refl 3) (by omega : 3 ≤ 2 * ε + 3)
    w hw_nonneg hw_sum prof (surfaceIsOdd inter) (2 * ε + 1)
    (fun idx => symplectic_rank_genus_threshold_strong ε inter hZero hSymm hAddL (prof idx))
    q hq_nonneg hq_odd C m hm_pos hGrove
  have h3 : natK (K := K) 3 = 3 := by simp [natK]; grind
  have h2e1 : natK (K := K) (2 * ε + 1) = 2 * natK ε + 1 := by
    have h2 : 2 * ε = ε + ε := by omega
    rw [natK_add, h2, natK_add]; simp [natK]; grind
  have h2e3 : natK (K := K) (2 * ε + 3) = 2 * natK ε + 3 := by
    have h2 : 2 * ε = ε + ε := by omega
    rw [natK_add, h2, natK_add]; simp [natK]; grind
  rw [h3, h2e1, h2e3] at hMain
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have he_nn : (0 : K) ≤ natK ε := natK_nonneg ε
  have hc_pos : (0 : K) < 2 * natK ε + 1 := by grind
  have hGeom : m * m ≤ 2 * sumA C * sumB C := by
    apply le_of_mul_le_mul_left hc_pos
    have hR : (2 * natK ε + 1) * (2 * sumA C * sumB C) =
        2 * (3 - 2) * (2 * natK ε + 3 - 2) * sumA C * sumB C := by grind
    rw [hR]; exact hMain
  have hLin := two_sq_le_sum_sq_of_sq_le_two_mul hGeom
  have hWeak : m * m ≤ 2 * (2 * natK ε + 1) * sumA C * sumB C := by
    have hprod_nn : 0 ≤ 2 * sumA C * sumB C := mul_nonneg (mul_nonneg (by grind) hSA_nn) hSB_nn
    have hge1 : (1 : K) ≤ 2 * natK ε + 1 := by grind
    have hmul := mul_le_mul_of_nonneg_right hge1 hprod_nn
    have h1 : (2 * natK ε + 1) * (2 * sumA C * sumB C) =
        2 * (2 * natK ε + 1) * sumA C * sumB C := by grind
    rw [h1] at hmul
    have h1L : 1 * (2 * sumA C * sumB C) = 2 * sumA C * sumB C := by grind
    rw [h1L] at hmul
    exact Lean.Grind.Preorder.le_trans hGeom hmul
  exact ⟨hGeom, hLin, hWeak⟩

end TheoremA4

/-! ### 5. Theorem A3 — Toroidal $\mathbb{Z}_2$-HT Dichotomy ($K_{4,5}$ vs $K_{3,7}$ on $\mathbb{T}^2$) -/

section TheoremA3

/-- Standard symplectic intersection form on $H_1(\mathbb{T}^2; \mathbb{Z}_2) = \text{Fin } 2 \to \text{Bool}$:
$\langle u, v \rangle_{\mathbb{T}^2} = u_0 v_1 \oplus u_1 v_0$. -/
def sympT2 (u v : Fin 2 → Bool) : Bool :=
  xor (u 0 && v 1) (u 1 && v 0)

theorem sympT2_zero (v : Fin 2 → Bool) : sympT2 (fun _ => false) v = false := rfl

theorem sympT2_symm (u v : Fin 2 → Bool) : sympT2 u v = sympT2 v u := by
  unfold sympT2; cases u 0 <;> cases u 1 <;> cases v 0 <;> cases v 1 <;> rfl

theorem sympT2_addL (u₁ u₂ v : Fin 2 → Bool) :
    sympT2 (fun t => xor (u₁ t) (u₂ t)) v = xor (sympT2 u₁ v) (sympT2 u₂ v) := by
  unfold sympT2; dsimp only
  cases u₁ 0 <;> cases u₁ 1 <;> cases u₂ 0 <;> cases u₂ 1 <;> cases v 0 <;> cases v 1 <;> rfl

/-- Decode an integer `0..3` into `Fin 2 → Bool` (`0=(0,0), 1=(1,0), 2=(0,1), 3=(1,1)`). -/
def t2Elem (n : Nat) : Fin 2 → Bool
  | ⟨0, _⟩ => (n % 2 == 1)
  | ⟨1, _⟩ => ((n / 2) % 2 == 1)

/-- Explicit $4 \times 5$ matrix over $H_1(\mathbb{T}^2; \mathbb{Z}_2) \cong \mathbb{F}_2^2$
from `REPORT.md` having **0 / 40** odd-crossing $K_{3,3}$ subgraphs on $\mathbb{T}^2$:
```
  0 0 0 0 0
  0 1 0 3 1
  0 0 2 2 3
  0 1 2 1 2
``` -/
def torusK45Witness : Fin 4 → Fin 5 → (Fin 2 → Bool)
  | ⟨0, _⟩, _ => t2Elem 0
  | ⟨1, _⟩, ⟨0, _⟩ => t2Elem 0
  | ⟨1, _⟩, ⟨1, _⟩ => t2Elem 1
  | ⟨1, _⟩, ⟨2, _⟩ => t2Elem 0
  | ⟨1, _⟩, ⟨3, _⟩ => t2Elem 3
  | ⟨1, _⟩, ⟨4, _⟩ => t2Elem 1
  | ⟨2, _⟩, ⟨0, _⟩ => t2Elem 0
  | ⟨2, _⟩, ⟨1, _⟩ => t2Elem 0
  | ⟨2, _⟩, ⟨2, _⟩ => t2Elem 2
  | ⟨2, _⟩, ⟨3, _⟩ => t2Elem 2
  | ⟨2, _⟩, ⟨4, _⟩ => t2Elem 3
  | ⟨3, _⟩, ⟨0, _⟩ => t2Elem 0
  | ⟨3, _⟩, ⟨1, _⟩ => t2Elem 1
  | ⟨3, _⟩, ⟨2, _⟩ => t2Elem 2
  | ⟨3, _⟩, ⟨3, _⟩ => t2Elem 1
  | ⟨3, _⟩, ⟨4, _⟩ => t2Elem 2

/-- Number of the 40 $K_{3,3}$ subgraphs of $K_{4,5}$ having odd $\mathbb{T}^2$ crossing parity. -/
def oddK33CountT2K45 (h : Fin 4 → Fin 5 → (Fin 2 → Bool)) : Nat :=
  let pairs := fin4Triples.flatMap (fun ta => k35Triples.map (fun tb => (ta, tb)))
  (pairs.filter fun p =>
    let aVec : Fin 3 → Fin 4 := fun i => match i with | 0 => p.1.1 | 1 => p.1.2.1 | 2 => p.1.2.2
    let bVec : Fin 3 → Fin 5 := fun j => match j with | 0 => p.2.1 | 1 => p.2.2.1 | 2 => p.2.2.2
    !(surfaceK33QuadForm sympT2 (fun i j => h (aVec i) (bVec j)))).length

/-- **Theorem A3a — Toroidal $K_{4,5}$ Even-Crossing Existence (`torus_k45_even_exists`)**:
There EXISTS a homology assignment `h : Fin 4 → Fin 5 → (Fin 2 → Bool)` on $K_{4,5}$ leaving
**0 out of 40** odd-crossing $K_{3,3}$ subgraphs on $\mathbb{T}^2$! -/
theorem torus_k45_even_exists :
    ∃ h : Fin 4 → Fin 5 → (Fin 2 → Bool), oddK33CountT2K45 h = 0 :=
  ⟨torusK45Witness, by decide⟩

/-- **Theorem A3b — Exact Toroidal $K_{3,7}$ Odd-Crossing Lower Bound (`torus_k37_min_odd_ge_5`)**:
For EVERY homology assignment `h : Fin 3 → Fin 7 → (Fin 2 → Bool)` on $K_{3,7}$ on $\mathbb{T}^2$,
at least **5 of the 35** $K_{3,3}$ subgraphs have odd $\mathbb{T}^2$ crossing parity!
(Instant corollary of `symplectic_rank_genus_threshold_strong` at $\varepsilon = 2$!) -/
theorem torus_k37_min_odd_ge_5 (h : Fin 3 → Fin 7 → (Fin 2 → Bool)) :
    5 ≤ countOddK33 3 7 (surfaceIsOdd sympT2 h) :=
  symplectic_rank_genus_threshold_strong 2 sympT2 sympT2_zero sympT2_symm sympT2_addL h

/-- **Theorem A3c — First Direct Geometric-Mean Bound on the Torus $\mathbb{T}^2$
(`torus_k37_direct_bound`)**:
Combining `surface_homology_conditioned_ht` with `torus_k37_min_odd_ge_5` ($N_{\min} = 5$) cancels
the factor of $5$ identically, yielding directly at $K_{3,7}$ on $\mathbb{T}^2$:
$$m^2 \;\le\; 2\, S_A S_B \qquad\text{and}\qquad 2 m^2 \;\le\; (S_A + S_B)^2.$$ -/
theorem torus_k37_direct_bound
    {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
    [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]
    {numH : Nat}
    (w : Fin numH → K)
    (hw_nonneg : ∀ idx : Fin numH, 0 ≤ w idx)
    (hw_sum : ElectroidSurface.sumFin numH w = 1)
    (prof : Fin numH → Fin 3 → Fin 7 → (Fin 2 → Bool))
    (q : Fin numH → (Fin 3 × Fin 7) → (Fin 3 × Fin 7) → K)
    (hq_nonneg : ∀ idx a₁ a₂ b₁ b₂, a₁.val < a₂.val → b₁.val < b₂.val →
      0 ≤ q idx (a₁, b₁) (a₂, b₂) ∧ 0 ≤ q idx (a₁, b₂) (a₂, b₁))
    (hq_odd : ∀ idx a₁ a₂ a₃ b₁ b₂ b₃,
      a₁.val < a₂.val → a₂.val < a₃.val → b₁.val < b₂.val → b₂.val < b₃.val →
      surfaceIsOdd sympT2 (prof idx) (a₁, a₂, a₃) (b₁, b₂, b₃) = true →
      1 ≤ k33IndepSum (q idx) a₁ a₂ a₃ b₁ b₂ b₃)
    (C : Fin (3 + 7) → Fin (3 + 7) → K)
    (hSA_nn : 0 ≤ sumA C) (hSB_nn : 0 ≤ sumB C)
    (m : K) (hm_pos : 0 < m)
    (hGrove : ∀ a₁ a₂ b₁ b₂, a₁.val < a₂.val → b₁.val < b₂.val →
      ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₁) (a₂, b₂)) ≤
        (C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂)) / (m * m) ∧
      ElectroidSurface.sumFin numH (fun idx => w idx * q idx (a₁, b₂) (a₂, b₁)) ≤
        (C (inlA a₁) (inlA a₂) * C (inrB b₁) (inrB b₂)) / (m * m)) :
    m * m ≤ 2 * sumA C * sumB C ∧
    2 * (m * m) ≤ (sumA C + sumB C) * (sumA C + sumB C) := by
  have h := universal_genus_master_bound 2 sympT2 sympT2_zero sympT2_symm sympT2_addL
    w hw_nonneg hw_sum prof q hq_nonneg hq_odd C hSA_nn hSB_nn m hm_pos hGrove
  exact ⟨h.1, h.2.1⟩

end TheoremA3

/-! ### 6. Target B — Pachner-Flipped Hub-Chain Triangulations (`k7RP2FlipMap`, `k8T2FlipMap`) -/

section FlippedMaps

open CombMap

private def mkFlipCombMap (n : Nat) (sig sigInv : List Nat)
    (h1 : ∀ d ∈ List.range n, (d ^^^ 1) ∈ List.range n)
    (h2 : ∀ d ∈ List.range n, ((d ^^^ 1) ^^^ 1) = d)
    (h3 : ∀ d ∈ List.range n, (d ^^^ 1) ≠ d)
    (h4 : ∀ d ∈ List.range n, sig.getD d 0 ∈ List.range n)
    (h5 : ∀ d ∈ List.range n, sigInv.getD d 0 ∈ List.range n)
    (h6 : ∀ d ∈ List.range n, sigInv.getD (sig.getD d 0) 0 = d)
    (h7 : ∀ d ∈ List.range n, sig.getD (sigInv.getD d 0) 0 = d) : CombMap where
  darts := List.range n
  nodup := List.nodup_range
  alpha := fun d => d ^^^ 1
  sigma := fun d => sig.getD d 0
  sigmaInv := fun d => sigInv.getD d 0
  alpha_mem := fun hd => h1 _ hd
  alpha_invol := fun hd => h2 _ hd
  alpha_ne := fun hd => h3 _ hd
  sigma_mem := fun hd => h4 _ hd
  sigmaInv_mem := fun hd => h5 _ hd
  sigma_left_inv := fun hd => h6 _ hd
  sigma_right_inv := fun hd => h7 _ hd

private def mkFlipSignedCombMap (n : Nat) (sig sigInv : List Nat) (tw : List Bool)
    (h1 : ∀ d ∈ List.range n, (d ^^^ 1) ∈ List.range n)
    (h2 : ∀ d ∈ List.range n, ((d ^^^ 1) ^^^ 1) = d)
    (h3 : ∀ d ∈ List.range n, (d ^^^ 1) ≠ d)
    (h4 : ∀ d ∈ List.range n, sig.getD d 0 ∈ List.range n)
    (h5 : ∀ d ∈ List.range n, sigInv.getD d 0 ∈ List.range n)
    (h6 : ∀ d ∈ List.range n, sigInv.getD (sig.getD d 0) 0 = d)
    (h7 : ∀ d ∈ List.range n, sig.getD (sigInv.getD d 0) 0 = d)
    (h8 : ∀ d ∈ List.range n, tw.getD (d ^^^ 1) false = tw.getD d false) : SignedCombMap where
  toCombMap := mkFlipCombMap n sig sigInv h1 h2 h3 h4 h5 h6 h7
  twist := fun d => tw.getD d false
  twist_alpha := fun hd => h8 _ hd

/-- **`11v-FLIP` ($\mathbb{RP}^2$, $V = 11, E = 30, F = 20, \chi = 1$)**:
Pachner 2-2 flipped hub-chain triangulation obtained from `k7RP2Map` by flipping
`(0, 4) → (8, 9)` and `(1, 5) → (9, 10)`. -/
def k7RP2FlipMap : SignedCombMap :=
  mkFlipSignedCombMap 60
    [8, 14, 4, 50, 0, 13, 2, 53, 6, 15, 12, 24, 1, 23, 16, 58, 10, 25, 22, 28, 18, 29, 11, 31, 20, 55, 30, 38, 32, 52, 19, 37, 26, 39, 36, 46, 27, 45, 40, 56, 34, 57, 44, 54, 35, 51, 48, 41, 42, 59, 43, 5, 3, 33, 21, 49, 7, 9, 47, 17]
    [4, 12, 6, 52, 2, 51, 8, 56, 0, 57, 16, 22, 10, 5, 1, 9, 14, 59, 20, 30, 24, 54, 18, 13, 11, 17, 32, 36, 19, 21, 26, 23, 28, 53, 40, 44, 34, 31, 27, 33, 38, 47, 48, 50, 42, 37, 35, 58, 46, 55, 3, 45, 29, 7, 43, 25, 39, 41, 15, 49]
    [true, true, true, true, true, true, true, true, false, false, false, false, false, false, true, true, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 2000 in
theorem k7RP2FlipMap_verified :
    k7RP2FlipMap.numVertices = 11 ∧
    k7RP2FlipMap.numEdges = 30 ∧
    k7RP2FlipMap.numSignedFaces = 20 ∧
    k7RP2FlipMap.numComponents = 1 ∧
    k7RP2FlipMap.eulerChar = 1 := by
  decide

/-- **`12v-FLIP` ($\mathbb{T}^2$, $V = 12, E = 36, F = 24, \chi = 0$)**:
Pachner 2-2 flipped 4-hub-cycle orientable triangulation obtained from `k8T2Map` by flipping
`(0, 1) → (8, 9)`, `(5, 6) → (9, 10)`, `(3, 6) → (10, 11)`, and `(3, 4) → (11, 8)`. -/
def k8T2FlipMap : CombMap :=
  mkFlipCombMap 72
    [2, 30, 8, 25, 6, 50, 0, 49, 10, 35, 4, 65, 18, 26, 12, 44, 22, 54, 16, 31, 14, 64, 20, 57, 1, 36, 28, 15, 32, 41, 13, 7, 24, 53, 3, 66, 38, 33, 34, 71, 27, 48, 40, 62, 46, 21, 42, 67, 5, 43, 52, 11, 29, 69, 60, 19, 17, 68, 56, 70, 58, 63, 55, 47, 9, 23, 45, 39, 51, 59, 37, 61]
    [6, 24, 0, 34, 10, 48, 4, 31, 2, 64, 8, 51, 14, 30, 20, 27, 18, 56, 12, 55, 22, 45, 16, 65, 32, 3, 13, 40, 26, 52, 1, 19, 28, 37, 38, 9, 25, 70, 36, 67, 42, 29, 46, 49, 15, 66, 44, 63, 41, 7, 5, 68, 50, 33, 17, 62, 58, 23, 60, 69, 54, 71, 43, 61, 21, 11, 35, 47, 57, 53, 59, 39]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem k8T2FlipMap_verified :
    k8T2FlipMap.numVertices = 12 ∧
    k8T2FlipMap.numEdges = 36 ∧
    k8T2FlipMap.numFaces = 24 ∧
    k8T2FlipMap.numComponents = 1 ∧
    (k8T2FlipMap.numVertices : Int) - (k8T2FlipMap.numEdges : Int) + (k8T2FlipMap.numFaces : Int) = 0 := by
  decide

end FlippedMaps

end ElectroidHigherGenus
end ReduceIt
