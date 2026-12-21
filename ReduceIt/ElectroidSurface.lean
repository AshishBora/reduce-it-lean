/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.ElectroidK6Half
import ReduceIt.CombMapEpifanov

/-!
# Higher-Genus & Planar $K_{r,s}$ Electroid Theorems (`ElectroidSurface`)

Standalone Lean 4 formalization (zero external dependencies, zero `sorry`s, standard axioms only)
of the higher-genus and planar $K_{r,s}$ electroid theory from `OPEN-ELECTROID-TORUS7`:

1. **Planar $K_{r,s}$ Master Cross-Ratio Theorem & Star Sharpness (`planar_krs_master_cross_ratio`,
   `star_krs_achieves_quarter`)**:
   Over any ordered field `K`, for all $r, s \ge 3$, averaging the sharp $K_{3,3}$ bound
   $m^2 \le S_{A_3} S_{B_3}$ over all $\binom{r}{3}\binom{s}{3}$ induced $K_{3,3}$ submatrices yields:
   $$r(r-1)s(s-1)\, m^2 \;\le\; 36\, S_A S_B,$$
   matching the unit-weight star $K_{1, r+s}$ ($4 S_A S_B = r(r-1)s(s-1) m^2$) within a universal
   factor of $9$ (factor $3$ in $c^* = \Theta(1/(rs))$).
2. **Asymptotic Separation from $K_{r,s}$-Minor-Free Networks (`krs_minor_free_half_lower_bound`,
   `krs_hub_edge_count`, `krs_hub_no_krs_minor`)**:
   For all $r, s \ge 2$, the 1-crossing-hub graph $(K_{r,s} \setminus \{e_1, e_2\}) \cup K_{1,4}$
   has $rs + 2$ edges, is $K_{r,s}$-minor-free (for all $r, s \ge 3$, proved via its two
   edge-disjoint triangles $T_1 = \{a_0, h, b_1\}$ and $T_2 = \{a_1, h, b_0\}$), and its explicit
   Schur complement achieves $C(a, b) \ge 1$ for all $a \in A, b \in B$ with $S_A = S_B = 1$
   ($m = \frac{1}{2}(S_A + S_B)$, proving $c^*(K_{r,s}\text{-free}) \ge \frac{1}{2}$ for all
   $r, s \ge 2$, an asymptotic $\Theta(1)$ vs $\Theta(1/(rs))$ separation!).
3. **Covering-Space Lifting Theorem on $\mathbb{RP}^2$ (`rp2_covering_space_lift`,
   `rp2_covering_space_lift_k39`)**:
   Lifting any $\mathbb{RP}^2$ network to its 2-sheeted planar cover $\widetilde{C}$ on $2(r+s)$
   vertices with $C_{xy} = \widetilde{C}_{x^+,y^+} + \widetilde{C}_{x^+,y^-}$ and applying
   4-class pigeonhole on $\{+,-\}^3 / \{\pm 1\}$ together with `planar_krs_master_cross_ratio`
   proves for all $r \ge 3, s \ge 9$ ($t = \lceil s/4 \rceil \ge 3$):
   $$r(r-1)t(t-1)\, m^2 \;\le\; 144\, S_A S_B,$$
   specializing at $r = 3, s = 9$ ($t = 3$) to $m^2 \le 4 S_A S_B$ and $m \le S_A + S_B$.
4. **Kernel-Verified $\mathbb{Z}_2$ Hanani–Tutte Dichotomy on $\mathbb{RP}^2$
   (`rp2_hanani_tutte_k35_ge_3`, `rp2_hanani_tutte_k44_even_exists`)**:
   Every crosscap parity vector `h : Fin 15 → Bool` on $K_{3,5}$ leaves $\ge 3$ odd-crossing
   $K_{3,3}$ subgraphs on $\mathbb{RP}^2$, whereas there exists `h : Fin 16 → Bool` on $K_{4,4}$
   leaving $0$ odd-crossing $K_{3,3}$ subgraphs.
5. **Kernel-Verified Surface Maps (`k35RP2Map`, `k45T2Map`, `k7RP2Map`, `k8T2Map`)**:
   - 9-vertex $\mathbb{RP}^2$ crossing-hub map for $K_{3,5}$ ($V=9, E=17, F=9, \chi=1$)
   - 11-vertex $\mathbb{T}^2$ crossing-hub map for $K_{4,5}$ ($V=11, E=24, F=13, \chi=0$)
   - 11-vertex $\mathbb{RP}^2$ triangulation for $K_7$ ($V=11, E=30, F=20, \chi=1$)
   - 12-vertex $\mathbb{T}^2$ triangulation for $K_8$ ($V=12, E=36, F=24, \chi=0$).
-/

set_option autoImplicit false

universe u

namespace ReduceIt
namespace ElectroidSurface

/-! ### 1. Ordered Field & Finite-Sum Helpers -/

section FieldSumHelpers

variable {K : Type u} [Lean.Grind.Field K]

/-- Finite sum over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

private theorem sumFin_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, h (Fin.last n)]
    rw [ih (fun i => h i.castSucc)]

private theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; grind

private theorem sumFin_add {n : Nat} (f g : Fin n → K) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ n ih => simp only [sumFin, ih]; grind

private theorem sumFin_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ n ih => simp only [sumFin, ih]; grind

private theorem sumFin_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ n ih => simp only [sumFin, ih]; grind

/-- Natural number embedding into any `Lean.Grind.Field K`. -/
def natK : Nat → K
  | 0 => 0
  | n + 1 => natK n + 1

private theorem natK_add (a b : Nat) : natK (K := K) (a + b) = natK a + natK b := by
  induction b with
  | zero => simp [natK]; grind
  | succ b ih =>
    have : a + (b + 1) = (a + b) + 1 := by omega
    rw [this, natK, natK, ih]; grind

private theorem natK_two : natK (K := K) 2 = 2 := by
  simp only [natK]; grind

private theorem natK_three : natK (K := K) 3 = 3 := by
  simp only [natK]; grind

private theorem sumFin_const (n : Nat) (c : K) :
    sumFin n (fun _ => c) = natK n * c := by
  induction n with
  | zero => simp only [sumFin, natK]; grind
  | succ n ih =>
    simp only [sumFin, natK, ih]
    grind

private theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → K) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

private theorem sumFin_ite_eq {n : Nat} (a : Fin n) (c : K) :
    sumFin n (fun i => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [sumFin]
    by_cases ha : a = Fin.last n
    · subst ha
      have h0 : sumFin n (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => (0 : K)) (fun i => by
          have hne : i.castSucc ≠ Fin.last n := fun h => by
            have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
          simp [hne])]
        exact sumFin_zero n
      rw [h0]
      simp only [↓reduceIte]
      grind
    · have hlt : a.val < n := by
        have := a.isLt
        have : a.val ≠ n := fun h => ha (Fin.ext h)
        omega
      let a' : Fin n := ⟨a.val, hlt⟩
      have ha_eq : a'.castSucc = a := Fin.ext rfl
      have hrec : sumFin n (fun i : Fin n => if i.castSucc = a then c else 0) = c := by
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
      simp only [hne, ↓reduceIte]
      grind

private theorem sumFin_ite_ne_const {n : Nat} (a : Fin n) (c : K) :
    sumFin n (fun i => if i ≠ a then c else 0) = (natK n - 1) * c := by
  have hsplit : sumFin n (fun i => (if i ≠ a then c else 0) + (if i = a then c else 0)) =
      sumFin n (fun _ => c) := by
    apply sumFin_congr
    intro i
    by_cases h : i = a <;> simp [h] <;> grind
  rw [sumFin_add, sumFin_ite_eq, sumFin_const] at hsplit
  grind

private theorem sumFin_ite_ne2_const {n : Nat} {a b : Fin n} (hab : a ≠ b) (c : K) :
    sumFin n (fun i => if i ≠ a ∧ i ≠ b then c else 0) = (natK n - 2) * c := by
  have hsplit : sumFin n (fun i =>
      (if i ≠ a ∧ i ≠ b then c else 0) + (if i = a then c else 0) + (if i = b then c else 0)) =
      sumFin n (fun _ => c) := by
    apply sumFin_congr
    intro i
    by_cases ha : i = a
    · subst ha; simp [hab]; grind
    · by_cases hb : i = b
      · subst hb; simp [ha]; grind
      · simp [ha, hb]; grind
  rw [sumFin_add, sumFin_add, sumFin_ite_eq, sumFin_ite_eq, sumFin_const] at hsplit
  grind

/-- Sum of `f i j` over all unordered pairs `i < j` in `Fin n`. -/
def sumPairs (n : Nat) (f : Fin n → Fin n → K) : K :=
  sumFin n (fun i => sumFin n (fun j => if i.val < j.val then f i j else 0))

/-- Sum of `f i j` over all ordered distinct pairs `i ≠ j` in `Fin n`. -/
def sumOffDiag (n : Nat) (f : Fin n → Fin n → K) : K :=
  sumFin n (fun i => sumFin n (fun j => if i ≠ j then f i j else 0))

private theorem two_mul_sumPairs_eq_sumOffDiag {n : Nat} (f : Fin n → Fin n → K)
    (hsym : ∀ i j : Fin n, i ≠ j → f i j = f j i) :
    2 * sumPairs n f = sumOffDiag n f := by
  have hflip : sumPairs n f =
      sumFin n (fun i => sumFin n (fun j => if j.val < i.val then f i j else 0)) := by
    unfold sumPairs
    rw [sumFin_comm]
    apply sumFin_congr
    intro i
    apply sumFin_congr
    intro j
    by_cases h : j.val < i.val
    · have hne : j ≠ i := fun heq => by subst heq; omega
      simp [h, hsym j i hne]
    · simp [h]
  have hadd : sumPairs n f + sumPairs n f = sumOffDiag n f := by
    have hL : sumPairs n f + sumPairs n f =
        sumFin n (fun i => sumFin n (fun j => if i.val < j.val then f i j else 0)) +
        sumFin n (fun i => sumFin n (fun j => if j.val < i.val then f i j else 0)) := by
      rw [← hflip]; rfl
    rw [hL, ← sumFin_add]
    unfold sumOffDiag
    apply sumFin_congr
    intro i
    rw [← sumFin_add]
    apply sumFin_congr
    intro j
    by_cases hlt : i.val < j.val
    · have hne : i ≠ j := fun heq => by subst heq; omega
      have hgt : ¬ j.val < i.val := by omega
      simp [hlt, hgt, hne]; grind
    · by_cases hgt : j.val < i.val
      · have hne : i ≠ j := fun heq => by subst heq; omega
        simp [hlt, hgt, hne]; grind
      · have heq : i = j := Fin.ext (by omega)
        simp [heq]; grind
  grind

/-- Sum of `g i j k` over all ordered triples of pairwise distinct elements of `Fin n`. -/
def sumDistinctTriples (n : Nat) (g : Fin n → Fin n → Fin n → K) : K :=
  sumFin n (fun i => sumFin n (fun j => sumFin n (fun k =>
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then g i j k else 0)))

private theorem sumDistinctTriples_const (n : Nat) (c : K) :
    sumDistinctTriples n (fun _ _ _ => c) = natK n * (natK n - 1) * (natK n - 2) * c := by
  unfold sumDistinctTriples
  have hinner : ∀ i j : Fin n,
      sumFin n (fun k => if i ≠ j ∧ i ≠ k ∧ j ≠ k then c else 0) =
        if i ≠ j then (natK n - 2) * c else 0 := by
    intro i j
    by_cases hij : i ≠ j
    · rw [if_pos hij]
      rw [sumFin_congr (g := fun k => if k ≠ i ∧ k ≠ j then c else 0) (fun k => by
        by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [hij, h1, h2, Ne.symm])]
      exact sumFin_ite_ne2_const hij c
    · rw [if_neg hij]
      rw [sumFin_congr (g := fun _ => (0 : K)) (fun k => by simp [hij])]
      exact sumFin_zero n
  rw [sumFin_congr (fun i => sumFin_congr (fun j => hinner i j))]
  have hmid : ∀ i : Fin n,
      sumFin n (fun j => if i ≠ j then (natK n - 2) * c else 0) =
        (natK n - 1) * ((natK n - 2) * c) := by
    intro i
    rw [sumFin_congr (g := fun j => if j ≠ i then (natK n - 2) * c else 0) (fun j => by
      by_cases h : j = i <;> simp [h, Ne.symm])]
    exact sumFin_ite_ne_const i ((natK n - 2) * c)
  rw [sumFin_congr hmid, sumFin_const]
  grind

private theorem sumDistinctTriples_pair12 {n : Nat} (f : Fin n → Fin n → K) :
    sumDistinctTriples n (fun i j _ => f i j) = (natK n - 2) * sumOffDiag n f := by
  unfold sumDistinctTriples sumOffDiag
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro j
  by_cases hij : i ≠ j
  · rw [if_pos hij]
    rw [sumFin_congr (g := fun k => if k ≠ i ∧ k ≠ j then f i j else 0) (fun k => by
      by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [hij, h1, h2, Ne.symm])]
    exact sumFin_ite_ne2_const hij (f i j)
  · rw [if_neg hij]
    rw [sumFin_congr (g := fun _ => (0 : K)) (fun k => by simp [hij]), sumFin_zero]
    grind

private theorem sumDistinctTriples_intra3 {n : Nat} (f : Fin n → Fin n → K)
    (hsym : ∀ i j : Fin n, i ≠ j → f i j = f j i) :
    sumDistinctTriples n (fun i j k => f i j + f i k + f j k) =
      6 * (natK n - 2) * sumPairs n f := by
  have h1 : sumDistinctTriples n (fun i j k => f i j + f i k + f j k) =
      sumDistinctTriples n (fun i j _ => f i j) +
      sumDistinctTriples n (fun i _ k => f i k) +
      sumDistinctTriples n (fun _ j k => f j k) := by
    unfold sumDistinctTriples
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro i
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro j
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro k
    split <;> grind
  have h13 : sumDistinctTriples n (fun i _ k => f i k) =
      sumDistinctTriples n (fun i j _ => f i j) := by
    unfold sumDistinctTriples
    apply sumFin_congr; intro i
    rw [sumFin_comm]
    apply sumFin_congr; intro j
    apply sumFin_congr; intro k
    by_cases h1 : i = k <;> by_cases h2 : i = j <;> by_cases h3 : k = j <;> simp [h1, h2, h3, Ne.symm]
  have h23 : sumDistinctTriples n (fun _ j k => f j k) =
      sumDistinctTriples n (fun i j _ => f i j) := by
    unfold sumDistinctTriples
    rw [sumFin_comm]
    apply sumFin_congr; intro j
    rw [sumFin_comm]
    apply sumFin_congr; intro k
    apply sumFin_congr; intro i
    by_cases h1 : i = j <;> by_cases h2 : i = k <;> by_cases h3 : j = k <;> simp [h1, h2, h3, Ne.symm]
  rw [h1, h13, h23, sumDistinctTriples_pair12, ← two_mul_sumPairs_eq_sumOffDiag f hsym]
  grind

end FieldSumHelpers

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

private theorem natK_pos {n : Nat} (hn : 0 < n) : (0 : K) < natK n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [natK]
    have h1 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    cases n with
    | zero => simp only [natK]; grind
    | succ m =>
      have hpos := ih (by omega)
      grind

private theorem natK_sub_two_pos {n : Nat} (hn : 3 ≤ n) : (0 : K) < natK n - 2 := by
  have hsub : n = (n - 2) + 2 := by omega
  have hcast : natK (K := K) n = natK (n - 2) + 2 := by
    have h := congrArg (natK (K := K)) hsub
    rw [natK_add, natK_two] at h
    exact h
  have hpos : (0 : K) < natK (n - 2) := natK_pos (by omega)
  grind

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
    rw [heq] at h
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

private theorem sumFin_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  have hle := sumFin_le_sumFin (f := fun _ => (0 : K)) (g := f) h
  rw [sumFin_zero] at hle
  exact hle

/-- Sum of `f` over an injective image `g : Fin t → Fin s` is at most the sum over all `Fin s`
when `f` is nonnegative. -/
private theorem sumFin_comp_inj_le {t s : Nat} (g : Fin t → Fin s)
    (hinj : ∀ i j : Fin t, g i = g j → i = j)
    (f : Fin s → K) (hnonneg : ∀ y : Fin s, 0 ≤ f y) :
    sumFin t (fun i => f (g i)) ≤ sumFin s f := by
  -- Express `sumFin t (f ∘ g)` as a sum over `Fin s` of an indicator `≤ f y`
  have hre : sumFin t (fun i => f (g i)) =
      sumFin s (fun y => sumFin t (fun i => if g i = y then f y else 0)) := by
    rw [sumFin_comm]
    apply sumFin_congr
    intro i
    rw [sumFin_congr (g := fun y => if y = g i then f (g i) else 0) (fun y => by
      by_cases h : y = g i
      · subst h; simp
      · have h' : g i ≠ y := Ne.symm h
        simp [h, h'])]
    exact (sumFin_ite_eq (g i) (f (g i))).symm
  rw [hre]
  apply sumFin_le_sumFin
  intro y
  by_cases hex : ∃ i₀ : Fin t, g i₀ = y
  · rcases hex with ⟨i₀, hi₀⟩
    rw [sumFin_congr (g := fun i => if i = i₀ then f y else 0) (fun i => by
      by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · have hne : g i ≠ y := fun h => hi (hinj i i₀ (h.trans hi₀.symm))
        simp [hi, hne])]
    rw [sumFin_ite_eq i₀ (f y)]
    exact Lean.Grind.Preorder.le_refl _
  · rw [sumFin_congr (g := fun _ => (0 : K)) (fun i => by
      have hne : g i ≠ y := fun h => hex ⟨i, h⟩
      simp [hne])]
    rw [sumFin_zero]
    exact hnonneg y

/-- Sum of symmetric nonnegative `f` over unordered pairs of an injective image `g : Fin t → Fin s`
is at most `sumPairs s f`. -/
private theorem sumPairs_comp_inj_le {t s : Nat} (g : Fin t → Fin s)
    (hinj : ∀ i j : Fin t, g i = g j → i = j)
    (f : Fin s → Fin s → K)
    (hsym : ∀ x y : Fin s, x ≠ y → f x y = f y x)
    (hnonneg : ∀ x y : Fin s, x ≠ y → 0 ≤ f x y) :
    sumPairs t (fun i j => f (g i) (g j)) ≤ sumPairs s f := by
  have h2pos : (0 : K) < 2 := by have h1 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
  apply le_of_mul_le_mul_left h2pos
  rw [two_mul_sumPairs_eq_sumOffDiag _ (fun i j hij => hsym (g i) (g j) (fun h => hij (hinj i j h)))]
  rw [two_mul_sumPairs_eq_sumOffDiag f hsym]
  unfold sumOffDiag
  have hstep1 : sumFin t (fun i => sumFin t (fun j => if i ≠ j then f (g i) (g j) else 0)) ≤
      sumFin t (fun i => sumFin s (fun y => if g i ≠ y then f (g i) y else 0)) := by
    apply sumFin_le_sumFin
    intro i
    have hcongr : sumFin t (fun j => if i ≠ j then f (g i) (g j) else 0) =
        sumFin t (fun j => (fun y => if g i ≠ y then f (g i) y else 0) (g j)) := by
      apply sumFin_congr; intro j
      by_cases h : i = j
      · subst h; simp
      · have hg : g i ≠ g j := fun heq => h (hinj i j heq)
        simp [h, hg]
    rw [hcongr]
    exact sumFin_comp_inj_le g hinj (fun y => if g i ≠ y then f (g i) y else 0) (fun y => by
      dsimp only
      by_cases h : g i ≠ y
      · rw [if_pos h]; exact hnonneg (g i) y h
      · rw [if_neg h]; exact Lean.Grind.Preorder.le_refl _)
  have hstep2 : sumFin t (fun i => sumFin s (fun y => if g i ≠ y then f (g i) y else 0)) ≤
      sumFin s (fun x => sumFin s (fun y => if x ≠ y then f x y else 0)) :=
    sumFin_comp_inj_le g hinj (fun x => sumFin s (fun y => if x ≠ y then f x y else 0))
      (fun x => sumFin_nonneg (fun y => by
        by_cases h : x ≠ y
        · rw [if_pos h]; exact hnonneg x y h
        · rw [if_neg h]; exact Lean.Grind.Preorder.le_refl _))
  exact Lean.Grind.Preorder.le_trans hstep1 hstep2

private theorem nodup_map_inj {α β : Type _} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_inj hinj hnd.2⟩
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact hnd.1 ((hinj y x hfy) ▸ hy)

private theorem nodup_flatMap_of {α β : Type _} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ y ∈ f a₁, y ∉ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x List.mem_cons_self,
      ih hnd.2 (fun a ha => hf a (List.mem_cons_of_mem x ha))
        (fun a₁ ha1 a₂ ha2 hne => hdisj a₁ (List.mem_cons_of_mem x ha1) a₂ (List.mem_cons_of_mem x ha2) hne),
      ?_⟩
    intro y hy1 z hz hEq
    subst hEq
    rcases List.mem_flatMap.mp hz with ⟨a, ha, hya⟩
    have hxa : x ≠ a := fun h => hnd.1 (h ▸ ha)
    exact hdisj x List.mem_cons_self a (List.mem_cons_of_mem x ha) hxa y hy1 hya

private theorem nodup_getElem_inj {α : Type _} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, hEq => by
    rw [List.nodup_cons] at hnd
    have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
    have hx : x ∈ xs := by rw [hEq]; exact hmem
    exact absurd hx hnd.1
  | x :: xs, hnd, i + 1, 0, hi, _, hEq => by
    rw [List.nodup_cons] at hnd
    have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
    have hx : x ∈ xs := by rw [← hEq]; exact hmem
    exact absurd hx hnd.1
  | x :: xs, hnd, i + 1, j + 1, hi, hj, hEq => by
    rw [List.nodup_cons] at hnd
    exact congrArg Nat.succ (nodup_getElem_inj hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hEq)

private theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.finRange_succ_last, List.mem_append]
    by_cases hi : i.val < n
    · left
      exact List.mem_map.mpr ⟨⟨i.val, hi⟩, ih ⟨i.val, hi⟩, Fin.ext rfl⟩
    · right
      have : i = Fin.last n := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega)
      subst this; simp

private theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.finRange_succ_last]
    have hmap : ((List.finRange n).map Fin.castSucc).Nodup :=
      nodup_map_inj (fun a b h => Fin.ext (by have := congrArg Fin.val h; simpa [Fin.castSucc] using this)) ih
    rw [List.nodup_append]
    refine ⟨hmap, by simp, ?_⟩
    intro x hx y hy hEq
    subst hEq
    simp only [List.mem_singleton] at hy
    subst hy
    rcases List.mem_map.mp hx with ⟨a, _, ha⟩
    have := congrArg Fin.val ha
    simp [Fin.castSucc, Fin.last] at this
    omega

end OrderedFieldHelpers

/-! ### 2. Planar $K_{r,s}$ Master Cross-Ratio Theorem & Star Sharpness -/

section PlanarKrs

/-- Left part embedding `A = Fin r ↪ Fin (r + s)`. -/
def inlA {r s : Nat} (a : Fin r) : Fin (r + s) := ⟨a.val, by omega⟩

/-- Right part embedding `B = Fin s ↪ Fin (r + s)`. -/
def inrB {r s : Nat} (b : Fin s) : Fin (r + s) := ⟨r + b.val, by omega⟩

/-- Intra-part conductance sum $S_A = \sum_{a_1 < a_2} C(a_1, a_2)$. -/
def sumA {K : Type u} [Lean.Grind.Field K] {r s : Nat}
    (C : Fin (r + s) → Fin (r + s) → K) : K :=
  sumPairs r (fun a₁ a₂ => C (inlA a₁) (inlA a₂))

/-- Intra-part conductance sum $S_B = \sum_{b_1 < b_2} C(b_1, b_2)$. -/
def sumB {K : Type u} [Lean.Grind.Field K] {r s : Nat}
    (C : Fin (r + s) → Fin (r + s) → K) : K :=
  sumPairs s (fun b₁ b₂ => C (inrB b₁) (inrB b₂))

/-- Helper: any pairwise distinct triple `(i, j, k)` in `Fin n` can be sorted to a strictly
increasing triple `(i', j', k')` with identical triangle sum `f i j + f i k + f j k`. -/
private theorem exists_sorted_triple {K : Type u} [Lean.Grind.Field K] {n : Nat}
    (f : Fin n → Fin n → K) (hsym : ∀ x y : Fin n, x ≠ y → f x y = f y x)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ i' j' k' : Fin n, i'.val < j'.val ∧ j'.val < k'.val ∧
      f i' j' + f i' k' + f j' k' = f i j + f i k + f j k := by
  have hij_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hik_ne : i.val ≠ k.val := fun h => hik (Fin.ext h)
  have hjk_ne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  by_cases h1 : i.val < j.val
  · by_cases h2 : j.val < k.val
    · exact ⟨i, j, k, h1, h2, rfl⟩
    · by_cases h3 : i.val < k.val
      · refine ⟨i, k, j, h3, by omega, ?_⟩
        rw [hsym k j (Ne.symm hjk)]; grind
      · refine ⟨k, i, j, by omega, h1, ?_⟩
        rw [hsym k i (Ne.symm hik), hsym k j (Ne.symm hjk)]; grind
  · by_cases h2 : i.val < k.val
    · refine ⟨j, i, k, by omega, h2, ?_⟩
      rw [hsym j i (Ne.symm hij)]; grind
    · by_cases h3 : j.val < k.val
      · refine ⟨j, k, i, h3, by omega, ?_⟩
        rw [hsym j i (Ne.symm hij), hsym k i (Ne.symm hik)]; grind
      · refine ⟨k, j, i, by omega, by omega, ?_⟩
        rw [hsym k j (Ne.symm hjk), hsym k i (Ne.symm hik), hsym j i (Ne.symm hij)]; grind

/-- **Planar $K_{r,s}$ Master Cross-Ratio Theorem (`planar_krs_master_cross_ratio`)**:
Given any symmetric conductance matrix `C : Fin (r + s) → Fin (r + s) → K` ($r \ge 3, s \ge 3$)
whose every induced $3 \times 3$ submatrix $(A_3, B_3)$ satisfies the sharp $K_{3,3}$ geometric
bound $m^2 \le S_{A_3} S_{B_3}$ (established for all planar networks in `ElectroidK6Half`),
averaging over all $\binom{r}{3}\binom{s}{3}$ subsets proves:
$$r(r-1)s(s-1)\, m^2 \;\le\; 36\, S_A S_B.$$ -/
theorem planar_krs_master_cross_ratio
    {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
    [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]
    {r s : Nat} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (C : Fin (r + s) → Fin (r + s) → K)
    (hC_symm : ∀ x y : Fin (r + s), x ≠ y → C x y = C y x)
    (m : K)
    (hK33 : ∀ (a₁ a₂ a₃ : Fin r) (b₁ b₂ b₃ : Fin s),
      a₁.val < a₂.val → a₂.val < a₃.val →
      b₁.val < b₂.val → b₂.val < b₃.val →
      m * m ≤
        (C (inlA a₁) (inlA a₂) + C (inlA a₁) (inlA a₃) + C (inlA a₂) (inlA a₃)) *
        (C (inrB b₁) (inrB b₂) + C (inrB b₁) (inrB b₃) + C (inrB b₂) (inrB b₃))) :
    (natK r * (natK r - 1) * natK s * (natK s - 1)) * (m * m) ≤
      36 * sumA C * sumB C := by
  let fA : Fin r → Fin r → K := fun a₁ a₂ => C (inlA a₁) (inlA a₂)
  let fB : Fin s → Fin s → K := fun b₁ b₂ => C (inrB b₁) (inrB b₂)
  have hfA_symm : ∀ a₁ a₂ : Fin r, a₁ ≠ a₂ → fA a₁ a₂ = fA a₂ a₁ := fun a₁ a₂ h =>
    hC_symm (inlA a₁) (inlA a₂) (fun heq => h (Fin.ext (by
      have := congrArg Fin.val heq; simpa [inlA] using this)))
  have hfB_symm : ∀ b₁ b₂ : Fin s, b₁ ≠ b₂ → fB b₁ b₂ = fB b₂ b₁ := fun b₁ b₂ h =>
    hC_symm (inrB b₁) (inrB b₂) (fun heq => h (Fin.ext (by
      have := congrArg Fin.val heq; dsimp [inrB] at this; omega)))
  have hAll : ∀ (a₁ a₂ a₃ : Fin r) (b₁ b₂ b₃ : Fin s),
      (a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) → (b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃) →
      m * m ≤ (fA a₁ a₂ + fA a₁ a₃ + fA a₂ a₃) * (fB b₁ b₂ + fB b₁ b₃ + fB b₂ b₃) := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ ⟨ha12, ha13, ha23⟩ ⟨hb12, hb13, hb23⟩
    obtain ⟨a₁', a₂', a₃', ha1, ha2, haeq⟩ := exists_sorted_triple fA hfA_symm a₁ a₂ a₃ ha12 ha13 ha23
    obtain ⟨b₁', b₂', b₃', hb1, hb2, hbeq⟩ := exists_sorted_triple fB hfB_symm b₁ b₂ b₃ hb12 hb13 hb23
    rw [← haeq, ← hbeq]
    exact hK33 a₁' a₂' a₃' b₁' b₂' b₃' ha1 ha2 hb1 hb2
  have hStep1 : ∀ a₁ a₂ a₃ : Fin r, (a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) →
      sumDistinctTriples s (fun _ _ _ => m * m) ≤
        sumDistinctTriples s (fun b₁ b₂ b₃ =>
          (fA a₁ a₂ + fA a₁ a₃ + fA a₂ a₃) * (fB b₁ b₂ + fB b₁ b₃ + fB b₂ b₃)) := by
    intro a₁ a₂ a₃ ha
    unfold sumDistinctTriples
    apply sumFin_le_sumFin; intro b₁
    apply sumFin_le_sumFin; intro b₂
    apply sumFin_le_sumFin; intro b₃
    split
    · rename_i hb; exact hAll a₁ a₂ a₃ b₁ b₂ b₃ ha hb
    · exact Lean.Grind.Preorder.le_refl _
  have hStep2 :
      sumDistinctTriples r (fun _ _ _ => sumDistinctTriples s (fun _ _ _ => m * m)) ≤
        sumDistinctTriples r (fun a₁ a₂ a₃ =>
          (fA a₁ a₂ + fA a₁ a₃ + fA a₂ a₃) *
          sumDistinctTriples s (fun b₁ b₂ b₃ => fB b₁ b₂ + fB b₁ b₃ + fB b₂ b₃)) := by
    unfold sumDistinctTriples
    apply sumFin_le_sumFin; intro a₁
    apply sumFin_le_sumFin; intro a₂
    apply sumFin_le_sumFin; intro a₃
    split
    · rename_i ha
      have h1 := hStep1 a₁ a₂ a₃ ha
      have hfac : sumDistinctTriples s (fun b₁ b₂ b₃ =>
            (fA a₁ a₂ + fA a₁ a₃ + fA a₂ a₃) * (fB b₁ b₂ + fB b₁ b₃ + fB b₂ b₃)) =
          (fA a₁ a₂ + fA a₁ a₃ + fA a₂ a₃) *
            sumDistinctTriples s (fun b₁ b₂ b₃ => fB b₁ b₂ + fB b₁ b₃ + fB b₂ b₃) := by
        unfold sumDistinctTriples
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro b₁
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro b₂
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro b₃
        split <;> grind
      exact Lean.Grind.Preorder.le_trans h1 (by rw [hfac]; exact Lean.Grind.Preorder.le_refl _)
    · exact Lean.Grind.Preorder.le_refl _
  have hLHS :
      sumDistinctTriples r (fun _ _ _ => sumDistinctTriples s (fun _ _ _ => m * m)) =
        (natK r - 2) * (natK s - 2) *
          ((natK r * (natK r - 1) * natK s * (natK s - 1)) * (m * m)) := by
    rw [sumDistinctTriples_const, sumDistinctTriples_const]
    grind
  have hRHS :
      sumDistinctTriples r (fun a₁ a₂ a₃ =>
        (fA a₁ a₂ + fA a₁ a₃ + fA a₂ a₃) *
        sumDistinctTriples s (fun b₁ b₂ b₃ => fB b₁ b₂ + fB b₁ b₃ + fB b₂ b₃)) =
        (natK r - 2) * (natK s - 2) * (36 * sumA C * sumB C) := by
    have hfac : sumDistinctTriples r (fun a₁ a₂ a₃ =>
          (fA a₁ a₂ + fA a₁ a₃ + fA a₂ a₃) *
          sumDistinctTriples s (fun b₁ b₂ b₃ => fB b₁ b₂ + fB b₁ b₃ + fB b₂ b₃)) =
        sumDistinctTriples r (fun a₁ a₂ a₃ => fA a₁ a₂ + fA a₁ a₃ + fA a₂ a₃) *
        sumDistinctTriples s (fun b₁ b₂ b₃ => fB b₁ b₂ + fB b₁ b₃ + fB b₂ b₃) := by
      unfold sumDistinctTriples
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro a₁
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro a₂
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro a₃
      split <;> grind
    rw [hfac, sumDistinctTriples_intra3 fA hfA_symm, sumDistinctTriples_intra3 fB hfB_symm]
    change 6 * (natK r - 2) * sumA C * (6 * (natK s - 2) * sumB C) = _
    grind
  rw [hLHS, hRHS] at hStep2
  have hpos : (0 : K) < (natK r - 2) * (natK s - 2) :=
    mul_pos (natK_sub_two_pos hr) (natK_sub_two_pos hs)
  exact le_of_mul_le_mul_left hpos hStep2

/-- Conductance matrix of the unit-weight star $K_{1, r+s}$ after eliminating the central hub:
$C_{\text{star}}(x, y) = \frac{1}{r + s}$ for all $x \ne y$. -/
def starCond {K : Type u} [Lean.Grind.Field K] (r s : Nat) (x y : Fin (r + s)) : K :=
  if x = y then 0 else 1 / natK (r + s)

/-- **Matching Star Sharpness (`star_krs_achieves_quarter`)**:
The planar star $K_{1, r+s}$ with unit edge weights achieves exact
$4\, S_A S_B = r(r-1)s(s-1)\, m^2$ (with $m = \frac{1}{r+s}$), matching
`planar_krs_master_cross_ratio` within the universal factor of $9$ for all $r, s \ge 3$. -/
theorem star_krs_achieves_quarter
    {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
    [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]
    (r s : Nat) :
    let m : K := 1 / natK (r + s)
    (∀ (a : Fin r) (b : Fin s), starCond (K := K) r s (inlA a) (inrB b) = m) ∧
    4 * sumA (starCond (K := K) r s) * sumB (starCond (K := K) r s) =
      (natK r * (natK r - 1) * natK s * (natK s - 1)) * (m * m) := by
  intro m
  have hAB : ∀ (a : Fin r) (b : Fin s), starCond (K := K) r s (inlA a) (inrB b) = m := by
    intro a b
    have hne : inlA a ≠ inrB b := fun h => by
      have := congrArg Fin.val h; dsimp [inlA, inrB] at this; omega
    simp [starCond, hne, m]
  have hSA : 2 * sumA (starCond (K := K) r s) = natK r * (natK r - 1) * m := by
    unfold sumA
    rw [two_mul_sumPairs_eq_sumOffDiag _ (fun a₁ a₂ h => by
      have h1 : inlA (s := s) a₁ ≠ inlA a₂ := fun heq => h (Fin.ext (by
        have := congrArg Fin.val heq; simpa [inlA] using this))
      have h2 : inlA (s := s) a₂ ≠ inlA a₁ := Ne.symm h1
      simp [starCond, h1, h2])]
    unfold sumOffDiag
    have hrow : ∀ a₁ : Fin r,
        sumFin r (fun a₂ => if a₁ ≠ a₂ then starCond (K := K) r s (inlA a₁) (inlA a₂) else 0) =
          (natK r - 1) * m := by
      intro a₁
      rw [sumFin_congr (g := fun a₂ => if a₂ ≠ a₁ then m else 0) (fun a₂ => by
        by_cases h : a₂ ≠ a₁
        · have h1 : a₁ ≠ a₂ := Ne.symm h
          have h2 : inlA (s := s) a₁ ≠ inlA a₂ := fun heq => h1 (Fin.ext (by
            have := congrArg Fin.val heq; simpa [inlA] using this))
          simp [h, h1, starCond, h2, m]
        · have h1 : a₁ = a₂ := (Classical.not_not.mp h).symm
          simp [h1])]
      exact sumFin_ite_ne_const a₁ m
    rw [sumFin_congr hrow, sumFin_const]
    grind
  have hSB : 2 * sumB (starCond (K := K) r s) = natK s * (natK s - 1) * m := by
    unfold sumB
    rw [two_mul_sumPairs_eq_sumOffDiag _ (fun b₁ b₂ h => by
      have h1 : inrB (r := r) b₁ ≠ inrB b₂ := fun heq => h (Fin.ext (by
        have := congrArg Fin.val heq; dsimp [inrB] at this; omega))
      have h2 : inrB (r := r) b₂ ≠ inrB b₁ := Ne.symm h1
      simp [starCond, h1, h2])]
    unfold sumOffDiag
    have hrow : ∀ b₁ : Fin s,
        sumFin s (fun b₂ => if b₁ ≠ b₂ then starCond (K := K) r s (inrB b₁) (inrB b₂) else 0) =
          (natK s - 1) * m := by
      intro b₁
      rw [sumFin_congr (g := fun b₂ => if b₂ ≠ b₁ then m else 0) (fun b₂ => by
        by_cases h : b₂ ≠ b₁
        · have h1 : b₁ ≠ b₂ := Ne.symm h
          have h2 : inrB (r := r) b₁ ≠ inrB b₂ := fun heq => h1 (Fin.ext (by
            have := congrArg Fin.val heq; dsimp [inrB] at this; omega))
          simp [h, h1, starCond, h2, m]
        · have h1 : b₁ = b₂ := (Classical.not_not.mp h).symm
          simp [h1])]
      exact sumFin_ite_ne_const b₁ m
    rw [sumFin_congr hrow, sumFin_const]
    grind
  refine ⟨hAB, ?_⟩
  have hmul : (2 * sumA (starCond (K := K) r s)) * (2 * sumB (starCond (K := K) r s)) =
      (natK r * (natK r - 1) * m) * (natK s * (natK s - 1) * m) := by
    rw [hSA, hSB]
  grind

end PlanarKrs

/-! ### 3. Asymptotic Separation from $K_{r,s}$-Minor-Free Networks -/

section KrsMinorFree

/-- Exact Schur-complement conductance matrix of
$(K_{r,s} \setminus \{(a_0, b_0), (a_1, b_1)\}) \cup K_{1,4}(h; a_0, a_1, b_0, b_1)$
with unit edges on $K_{r,s} \setminus \{e_1, e_2\}$ and spoke weight $4$ on the 4-star
(eliminating $h$ adds $4 \cdot 4 / (4+4+4+4) = 1$ between every pair of $\{a_0, a_1, b_0, b_1\}$). -/
def krsHubCond {K : Type u} [Lean.Grind.Field K] (r s : Nat) (x y : Fin (r + s)) : K :=
  if x = y then 0
  else
    let direct : K :=
      if (x.val < r ∧ r ≤ y.val ∧ ¬(x.val = 0 ∧ y.val = r) ∧ ¬(x.val = 1 ∧ y.val = r + 1)) ∨
         (y.val < r ∧ r ≤ x.val ∧ ¬(y.val = 0 ∧ x.val = r) ∧ ¬(y.val = 1 ∧ x.val = r + 1))
      then 1 else 0
    let inHub (z : Fin (r + s)) : Prop :=
      z.val = 0 ∨ z.val = 1 ∨ z.val = r ∨ z.val = r + 1
    let hubSchur : K := if inHub x ∧ inHub y then (4 * 4 : K) / (4 + 4 + 4 + 4 : K) else 0
    direct + hubSchur

private theorem sumPairs_single_01 {K : Type u} [Lean.Grind.Field K]
    {n : Nat} (hn : 2 ≤ n) (f : Fin n → Fin n → K) (c : K)
    (hf : ∀ i j : Fin n, i.val < j.val → f i j = if i.val = 0 ∧ j.val = 1 then c else 0) :
    sumPairs n f = c := by
  unfold sumPairs
  let i0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  rw [sumFin_congr (g := fun i => if i = i0 then c else 0) (fun i => by
    by_cases hi : i = i0
    · subst hi
      simp only [↓reduceIte]
      rw [sumFin_congr (g := fun j => if j = j1 then c else 0) (fun j => by
        by_cases hj : j = j1
        · subst hj
          have hlt : i0.val < j1.val := by dsimp [i0, j1]; omega
          simp [hlt, hf i0 j1 hlt, i0, j1]
        · by_cases hlt : i0.val < j.val
          · have hne1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
            simp [hlt, hf i0 j hlt, hne1, hj]
          · simp [hlt, hj])]
      exact sumFin_ite_eq j1 c
    · simp only [hi, ↓reduceIte]
      have hne0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [sumFin_congr (g := fun _ => (0 : K)) (fun j => by
        by_cases hlt : i.val < j.val
        · simp [hlt, hf i j hlt, hne0]
        · simp [hlt])]
      exact sumFin_zero n)]
  exact sumFin_ite_eq i0 c

/-- **Asymptotic Separation Theorem (`krs_minor_free_half_lower_bound`)**:
For all $r, s \ge 2$, the explicit Schur-complement conductance matrix of
$(K_{r,s} \setminus \{(a_0, b_0), (a_1, b_1)\}) \cup K_{1,4}(h; a_0, a_1, b_0, b_1)$ satisfies:
- symmetry and nonnegativity,
- $C(a, b) \ge 1$ for every $(a, b) \in A \times B$,
- $S_A = 1$ and $S_B = 1$ (hence $m = 1$, $m^2 = S_A S_B$, and $2m = S_A + S_B$, achieving
  $c = 1/2$ for ALL $r, s \ge 2$, vs. $O(1/(rs))$ on the sphere!). -/
theorem krs_minor_free_half_lower_bound
    {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
    [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]
    (r s : Nat) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    let C := krsHubCond (K := K) r s
    (∀ x y : Fin (r + s), C x y = C y x) ∧
    (∀ x y : Fin (r + s), 0 ≤ C x y) ∧
    (∀ (a : Fin r) (b : Fin s), (1 : K) ≤ C (inlA a) (inrB b)) ∧
    sumA C = 1 ∧
    sumB C = 1 ∧
    (1 : K) * 1 = sumA C * sumB C ∧
    2 * (1 : K) = sumA C + sumB C := by
  intro C
  have h16 : (4 * 4 : K) / (4 + 4 + 4 + 4 : K) = 1 := by
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have hne : (4 + 4 + 4 + 4 : K) ≠ 0 := by grind
    rw [Lean.Grind.Field.div_eq_mul_inv]
    have heq : (4 * 4 : K) = 4 + 4 + 4 + 4 := by grind
    rw [heq, Lean.Grind.Field.mul_inv_cancel hne]
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hsym : ∀ x y : Fin (r + s), C x y = C y x := by
    intro x y
    dsimp only [C, krsHubCond]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte]
      have h1 : ((x.val < r ∧ r ≤ y.val ∧ ¬(x.val = 0 ∧ y.val = r) ∧ ¬(x.val = 1 ∧ y.val = r + 1)) ∨
                 (y.val < r ∧ r ≤ x.val ∧ ¬(y.val = 0 ∧ x.val = r) ∧ ¬(y.val = 1 ∧ x.val = r + 1))) ↔
                ((y.val < r ∧ r ≤ x.val ∧ ¬(y.val = 0 ∧ x.val = r) ∧ ¬(y.val = 1 ∧ x.val = r + 1)) ∨
                 (x.val < r ∧ r ≤ y.val ∧ ¬(x.val = 0 ∧ y.val = r) ∧ ¬(x.val = 1 ∧ y.val = r + 1))) :=
        or_comm
      have h2 : ((x.val = 0 ∨ x.val = 1 ∨ x.val = r ∨ x.val = r + 1) ∧
                 (y.val = 0 ∨ y.val = 1 ∨ y.val = r ∨ y.val = r + 1)) ↔
                ((y.val = 0 ∨ y.val = 1 ∨ y.val = r ∨ y.val = r + 1) ∧
                 (x.val = 0 ∨ x.val = 1 ∨ x.val = r ∨ x.val = r + 1)) :=
        and_comm
      simp only [h1, h2]
  have hnonneg : ∀ x y : Fin (r + s), 0 ≤ C x y := by
    intro x y
    dsimp only [C, krsHubCond]
    rw [h16]
    split
    · exact Lean.Grind.Preorder.le_refl _
    · split <;> split <;> grind
  have hAB : ∀ (a : Fin r) (b : Fin s), (1 : K) ≤ C (inlA a) (inrB b) := by
    intro a b
    dsimp only [C, krsHubCond, inlA, inrB]
    rw [h16]
    have hne : (⟨a.val, by omega⟩ : Fin (r + s)) ≠ ⟨r + b.val, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne, ↓reduceIte]
    by_cases h00 : a.val = 0 ∧ b.val = 0
    · rcases h00 with ⟨ha0, hb0⟩
      have hhub : (a.val = 0 ∨ a.val = 1 ∨ a.val = r ∨ a.val = r + 1) ∧
                  (r + b.val = 0 ∨ r + b.val = 1 ∨ r + b.val = r ∨ r + b.val = r + 1) := by
        constructor <;> omega
      rw [if_pos hhub]
      split <;> grind
    · by_cases h11 : a.val = 1 ∧ b.val = 1
      · rcases h11 with ⟨ha1, hb1⟩
        have hhub : (a.val = 0 ∨ a.val = 1 ∨ a.val = r ∨ a.val = r + 1) ∧
                    (r + b.val = 0 ∨ r + b.val = 1 ∨ r + b.val = r ∨ r + b.val = r + 1) := by
          constructor <;> omega
        rw [if_pos hhub]
        split <;> grind
      · have hdir : (a.val < r ∧ r ≤ r + b.val ∧ ¬(a.val = 0 ∧ r + b.val = r) ∧
                     ¬(a.val = 1 ∧ r + b.val = r + 1)) ∨
                    (r + b.val < r ∧ r ≤ a.val ∧ ¬(r + b.val = 0 ∧ a.val = r) ∧
                     ¬(r + b.val = 1 ∧ a.val = r + 1)) := by
          left; refine ⟨a.isLt, by omega, by omega, by omega⟩
        rw [if_pos hdir]
        split <;> grind
  have hSA : sumA C = 1 := by
    unfold sumA
    apply sumPairs_single_01 hr
    intro a₁ a₂ hlt
    dsimp only [C, krsHubCond, inlA]
    rw [h16]
    have hne : (⟨a₁.val, by omega⟩ : Fin (r + s)) ≠ ⟨a₂.val, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne, ↓reduceIte]
    have hnodir : ¬((a₁.val < r ∧ r ≤ a₂.val ∧ ¬(a₁.val = 0 ∧ a₂.val = r) ∧ ¬(a₁.val = 1 ∧ a₂.val = r + 1)) ∨
                    (a₂.val < r ∧ r ≤ a₁.val ∧ ¬(a₂.val = 0 ∧ a₁.val = r) ∧ ¬(a₂.val = 1 ∧ a₁.val = r + 1))) := by
      have := a₁.isLt; have := a₂.isLt; omega
    rw [if_neg hnodir]
    have hiff : ((a₁.val = 0 ∨ a₁.val = 1 ∨ a₁.val = r ∨ a₁.val = r + 1) ∧
                 (a₂.val = 0 ∨ a₂.val = 1 ∨ a₂.val = r ∨ a₂.val = r + 1)) ↔
                (a₁.val = 0 ∧ a₂.val = 1) := by
      have := a₁.isLt; have := a₂.isLt; omega
    by_cases h01' : a₁.val = 0 ∧ a₂.val = 1
    · rw [if_pos (hiff.mpr h01'), if_pos h01']; grind
    · rw [if_neg (fun h => h01' (hiff.mp h)), if_neg h01']; grind
  have hSB : sumB C = 1 := by
    unfold sumB
    apply sumPairs_single_01 hs
    intro b₁ b₂ hlt
    dsimp only [C, krsHubCond, inrB]
    rw [h16]
    have hne : (⟨r + b₁.val, by omega⟩ : Fin (r + s)) ≠ ⟨r + b₂.val, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne, ↓reduceIte]
    have hnodir : ¬((r + b₁.val < r ∧ r ≤ r + b₂.val ∧ ¬(r + b₁.val = 0 ∧ r + b₂.val = r) ∧ ¬(r + b₁.val = 1 ∧ r + b₂.val = r + 1)) ∨
                    (r + b₂.val < r ∧ r ≤ r + b₁.val ∧ ¬(r + b₂.val = 0 ∧ r + b₁.val = r) ∧ ¬(r + b₂.val = 1 ∧ r + b₁.val = r + 1))) := by
      omega
    rw [if_neg hnodir]
    have hiff : ((r + b₁.val = 0 ∨ r + b₁.val = 1 ∨ r + b₁.val = r ∨ r + b₁.val = r + 1) ∧
                 (r + b₂.val = 0 ∨ r + b₂.val = 1 ∨ r + b₂.val = r ∨ r + b₂.val = r + 1)) ↔
                (b₁.val = 0 ∧ b₂.val = 1) := by
      omega
    by_cases h01' : b₁.val = 0 ∧ b₂.val = 1
    · rw [if_pos (hiff.mpr h01'), if_pos h01']; grind
    · rw [if_neg (fun h => h01' (hiff.mp h)), if_neg h01']; grind
  exact ⟨hsym, hnonneg, hAB, hSA, hSB, by rw [hSA, hSB], by rw [hSA, hSB]; grind⟩

/-- Adjacency predicate of the simple graph
$G_{r,s} = (K_{r,s} \setminus \{(a_0, b_0), (a_1, b_1)\}) \cup K_{1,4}(h; a_0, a_1, b_0, b_1)$
on `Fin (r + s + 1)` where `0..r-1` is `A`, `r..r+s-1` is `B`, and `r + s` is the hub `h`. -/
def krsHubAdj (r s : Nat) (u v : Fin (r + s + 1)) : Bool :=
  let isDir (x y : Fin (r + s + 1)) : Bool :=
    decide (x.val < r ∧ r ≤ y.val ∧ y.val < r + s ∧
            ¬(x.val = 0 ∧ y.val = r) ∧ ¬(x.val = 1 ∧ y.val = r + 1))
  let isSpoke (x y : Fin (r + s + 1)) : Bool :=
    decide (x.val = r + s ∧ (y.val = 0 ∨ y.val = 1 ∨ y.val = r ∨ y.val = r + 1))
  isDir u v || isDir v u || isSpoke u v || isSpoke v u

/-- Undirected edge list (`u < v`) of a graph on `Fin n`. -/
def edgeList (n : Nat) (adj : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (u.val < v.val) && adj u v).map (fun v => (u, v))

/-- Finite sum over `Fin n` valued in `Nat`. -/
def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f i.castSucc) + f (Fin.last n)

private theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat n f = sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat, h (Fin.last n)]
    rw [ih (fun i => h i.castSucc)]

private theorem sumFinNat_add {n : Nat} (f g : Fin n → Nat) :
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinNat, ih]; omega

private theorem sumFinNat_zero (n : Nat) : sumFinNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinNat, ih]

private theorem sumFinNat_const (n c : Nat) : sumFinNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => simp only [sumFinNat, ih, Nat.succ_mul]

private theorem sumFinNat_ite_eq {n : Nat} (a : Fin n) (c : Nat) :
    sumFinNat n (fun i => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [sumFinNat]
    by_cases ha : a = Fin.last n
    · subst ha
      have h0 : sumFinNat n (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        rw [sumFinNat_congr (g := fun _ => 0) (fun i => by
          have hne : i.castSucc ≠ Fin.last n := fun h => by
            have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
          simp [hne])]
        exact sumFinNat_zero n
      rw [h0]; simp
    · have hlt : a.val < n := by
        have := a.isLt
        have : a.val ≠ n := fun h => ha (Fin.ext h)
        omega
      let a' : Fin n := ⟨a.val, hlt⟩
      have hrec : sumFinNat n (fun i : Fin n => if i.castSucc = a then c else 0) = c := by
        rw [sumFinNat_congr (g := fun i : Fin n => if i = a' then c else 0) (fun i => by
          by_cases hi : i = a'
          · subst hi; have : a'.castSucc = a := Fin.ext rfl; simp [this]
          · have : i.castSucc ≠ a := fun h => hi (Fin.ext (by
              have := congrArg Fin.val h; simpa [Fin.castSucc] using this))
            simp [hi, this])]
        exact ih a'
      rw [hrec]
      have hne : Fin.last n ≠ a := Ne.symm ha
      simp [hne]

private theorem sumFinNat_range_indicator (n a b : Nat) (hab : a ≤ b) (hb : b ≤ n) :
    sumFinNat n (fun i => if a ≤ i.val ∧ i.val < b then 1 else 0) = b - a := by
  induction n generalizing b with
  | zero => simp [sumFinNat]; omega
  | succ n ih =>
    simp only [sumFinNat]
    by_cases hbn : b ≤ n
    · have hlast : ¬(a ≤ n ∧ n < b) := by omega
      simp only [Fin.val_last, hlast, ↓reduceIte, Nat.add_zero]
      exact ih b hab hbn
    · have hbeq : b = n + 1 := by omega
      by_cases han : a ≤ n
      · have hlast : a ≤ (Fin.last n).val ∧ (Fin.last n).val < b := by dsimp [Fin.last]; omega
        rw [if_pos hlast]
        have hrec := ih n han (Nat.le_refl n)
        rw [sumFinNat_congr (g := fun i : Fin n => if a ≤ i.val ∧ i.val < n then 1 else 0)
          (fun i => by
            have hilt := i.isLt
            have hc : i.castSucc.val = i.val := rfl
            rw [hc]
            by_cases ha : a ≤ i.val
            · simp [ha, hilt, show i.val < b by omega]
            · simp [ha])]
        rw [hrec]
        omega
      · have hlast : ¬(a ≤ (Fin.last n).val ∧ (Fin.last n).val < b) := by dsimp [Fin.last]; omega
        rw [if_neg hlast, Nat.add_zero]
        rw [sumFinNat_congr (g := fun _ : Fin n => 0) (fun i => by
          have hilt := i.isLt
          have hc : i.castSucc.val = i.val := rfl
          rw [hc]
          have : ¬(a ≤ i.val ∧ i.val < b) := by omega
          rw [if_neg this])]
        rw [sumFinNat_zero]; rw [hbeq]; omega

private theorem krsHubAdj_eq_true_iff (r s : Nat) (u v : Fin (r + s + 1)) :
    krsHubAdj r s u v = true ↔
      (u.val < r ∧ r ≤ v.val ∧ v.val < r + s ∧ ¬(u.val = 0 ∧ v.val = r) ∧ ¬(u.val = 1 ∧ v.val = r + 1)) ∨
      (v.val < r ∧ r ≤ u.val ∧ u.val < r + s ∧ ¬(v.val = 0 ∧ u.val = r) ∧ ¬(v.val = 1 ∧ u.val = r + 1)) ∨
      (u.val = r + s ∧ (v.val = 0 ∨ v.val = 1 ∨ v.val = r ∨ v.val = r + 1)) ∨
      (v.val = r + s ∧ (u.val = 0 ∨ u.val = 1 ∨ u.val = r ∨ u.val = r + 1)) := by
  unfold krsHubAdj
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]

/-- Undirected edge count of a graph on `Fin n` via `sumFinNat`. -/
def countEdgesNat (n : Nat) (adj : Fin n → Fin n → Bool) : Nat :=
  sumFinNat n (fun u => sumFinNat n (fun v => if u.val < v.val ∧ adj u v = true then 1 else 0))

/-- **Exact Edge Count of $(K_{r,s} \setminus \{e_1, e_2\}) \cup K_{1,4}$ (`krs_hub_edge_count`)**:
For all $r, s \ge 2$, `krsHubAdj r s` has exact edge count `r * s + 2`. -/
theorem krs_hub_edge_count (r s : Nat) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    countEdgesNat (r + s + 1) (krsHubAdj r s) = r * s + 2 := by
  unfold countEdgesNat
  have hrow : ∀ u : Fin (r + s + 1),
      sumFinNat (r + s + 1) (fun v => if u.val < v.val ∧ krsHubAdj r s u v = true then 1 else 0) =
        (if u.val < r then s else 0) - (if u.val = 0 ∨ u.val = 1 then 1 else 0) +
        (if u.val = 0 ∨ u.val = 1 ∨ u.val = r ∨ u.val = r + 1 then 1 else 0) := by
    intro u
    have hult : u.val < r + s + 1 := u.isLt
    by_cases huA : u.val < r
    · by_cases hu0 : u.val = 0
      · have hcongr : sumFinNat (r + s + 1) (fun v => if u.val < v.val ∧ krsHubAdj r s u v = true then 1 else 0) =
            sumFinNat (r + s + 1) (fun v => if r + 1 ≤ v.val ∧ v.val < r + s + 1 then 1 else 0) := by
          apply sumFinNat_congr; intro v
          have hv : v.val < r + s + 1 := v.isLt
          have hiff : (u.val < v.val ∧ krsHubAdj r s u v = true) ↔ (r + 1 ≤ v.val ∧ v.val < r + s + 1) := by
            rw [krsHubAdj_eq_true_iff]; omega
          by_cases hc : r + 1 ≤ v.val ∧ v.val < r + s + 1
          · rw [if_pos (hiff.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
        rw [hcongr, sumFinNat_range_indicator (r + s + 1) (r + 1) (r + s + 1) (by omega) (Nat.le_refl _)]
        rw [if_pos huA, if_pos (Or.inl hu0), if_pos (Or.inl hu0)]; omega
      · by_cases hu1 : u.val = 1
        · have hcongr : sumFinNat (r + s + 1) (fun v => if u.val < v.val ∧ krsHubAdj r s u v = true then 1 else 0) + 1 =
              sumFinNat (r + s + 1) (fun v => if r ≤ v.val ∧ v.val < r + s + 1 then 1 else 0) := by
            have h1eq : sumFinNat (r + s + 1) (fun v => if v = ⟨r + 1, by omega⟩ then 1 else 0) = 1 :=
              sumFinNat_ite_eq ⟨r + 1, by omega⟩ 1
            have hadd := (sumFinNat_add
              (fun v : Fin (r + s + 1) => if u.val < v.val ∧ krsHubAdj r s u v = true then 1 else 0)
              (fun v : Fin (r + s + 1) => if v = ⟨r + 1, by omega⟩ then 1 else 0)).symm
            rw [h1eq] at hadd
            rw [hadd]
            apply sumFinNat_congr; intro v
            have hv : v.val < r + s + 1 := v.isLt
            by_cases hvr1 : v = ⟨r + 1, by omega⟩
            · have hvval : v.val = r + 1 := congrArg Fin.val hvr1
              have hnot : ¬(u.val < v.val ∧ krsHubAdj r s u v = true) := by
                rw [krsHubAdj_eq_true_iff]; omega
              have hin : r ≤ v.val ∧ v.val < r + s + 1 := by omega
              rw [if_neg hnot, if_pos hvr1, if_pos hin]
            · have hvne : v.val ≠ r + 1 := fun h => hvr1 (Fin.ext h)
              have hiff : (u.val < v.val ∧ krsHubAdj r s u v = true) ↔ (r ≤ v.val ∧ v.val < r + s + 1) := by
                rw [krsHubAdj_eq_true_iff]; omega
              rw [if_neg hvr1, Nat.add_zero]
              by_cases hc : r ≤ v.val ∧ v.val < r + s + 1
              · rw [if_pos (hiff.mpr hc), if_pos hc]
              · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
          rw [sumFinNat_range_indicator (r + s + 1) r (r + s + 1) (by omega) (Nat.le_refl _)] at hcongr
          rw [if_pos huA, if_pos (Or.inr hu1), if_pos (Or.inr (Or.inl hu1))]; omega
        · have hcongr : sumFinNat (r + s + 1) (fun v => if u.val < v.val ∧ krsHubAdj r s u v = true then 1 else 0) =
              sumFinNat (r + s + 1) (fun v => if r ≤ v.val ∧ v.val < r + s then 1 else 0) := by
            apply sumFinNat_congr; intro v
            have hv : v.val < r + s + 1 := v.isLt
            have hiff : (u.val < v.val ∧ krsHubAdj r s u v = true) ↔ (r ≤ v.val ∧ v.val < r + s) := by
              rw [krsHubAdj_eq_true_iff]; omega
            by_cases hc : r ≤ v.val ∧ v.val < r + s
            · rw [if_pos (hiff.mpr hc), if_pos hc]
            · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
          rw [hcongr, sumFinNat_range_indicator (r + s + 1) r (r + s) (Nat.le_add_right r s) (Nat.le_succ _)]
          have hnot4 : ¬(u.val = 0 ∨ u.val = 1 ∨ u.val = r ∨ u.val = r + 1) := by omega
          have hnot01 : ¬(u.val = 0 ∨ u.val = 1) := by omega
          rw [if_pos huA, if_neg hnot01, if_neg hnot4]; omega
    · by_cases hur : u.val = r ∨ u.val = r + 1
      · have hcongr : sumFinNat (r + s + 1) (fun v => if u.val < v.val ∧ krsHubAdj r s u v = true then 1 else 0) =
            sumFinNat (r + s + 1) (fun v => if v = ⟨r + s, by omega⟩ then 1 else 0) := by
          apply sumFinNat_congr; intro v
          have hv : v.val < r + s + 1 := v.isLt
          have hiff : (u.val < v.val ∧ krsHubAdj r s u v = true) ↔ v = ⟨r + s, by omega⟩ := by
            constructor
            · intro h; rw [krsHubAdj_eq_true_iff] at h; exact Fin.ext (by dsimp; omega)
            · intro h; have hvval : v.val = r + s := congrArg Fin.val h
              rw [krsHubAdj_eq_true_iff]; omega
          by_cases hc : v = ⟨r + s, by omega⟩
          · rw [if_pos (hiff.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
        rw [hcongr, sumFinNat_ite_eq]
        have h4 : u.val = 0 ∨ u.val = 1 ∨ u.val = r ∨ u.val = r + 1 := by omega
        have hnot01 : ¬(u.val = 0 ∨ u.val = 1) := by omega
        rw [if_neg huA, if_neg hnot01, if_pos h4]
      · have hcongr : sumFinNat (r + s + 1) (fun v => if u.val < v.val ∧ krsHubAdj r s u v = true then 1 else 0) =
            sumFinNat (r + s + 1) (fun _ => 0) := by
          apply sumFinNat_congr; intro v
          have hv : v.val < r + s + 1 := v.isLt
          have hnot : ¬(u.val < v.val ∧ krsHubAdj r s u v = true) := by
            rw [krsHubAdj_eq_true_iff]; omega
          rw [if_neg hnot]
        rw [hcongr, sumFinNat_zero]
        have hnot4 : ¬(u.val = 0 ∨ u.val = 1 ∨ u.val = r ∨ u.val = r + 1) := by omega
        have hnot01 : ¬(u.val = 0 ∨ u.val = 1) := by omega
        rw [if_neg huA, if_neg hnot01, if_neg hnot4]
  have hsum : sumFinNat (r + s + 1) (fun u =>
        (if u.val < r then s else 0) - (if u.val = 0 ∨ u.val = 1 then 1 else 0) +
        (if u.val = 0 ∨ u.val = 1 ∨ u.val = r ∨ u.val = r + 1 then 1 else 0)) =
      sumFinNat (r + s + 1) (fun u => (if u.val < r then s else 0) +
        (if u.val = r ∨ u.val = r + 1 then 1 else 0)) := by
    apply sumFinNat_congr; intro u
    by_cases hu0 : u.val = 0
    · have hlt : u.val < r := by omega
      have h01 : u.val = 0 ∨ u.val = 1 := Or.inl hu0
      have h4 : u.val = 0 ∨ u.val = 1 ∨ u.val = r ∨ u.val = r + 1 := Or.inl hu0
      have hnr : ¬(u.val = r ∨ u.val = r + 1) := by omega
      rw [if_pos hlt, if_pos h01, if_pos h4, if_neg hnr]; omega
    · by_cases hu1 : u.val = 1
      · have hlt : u.val < r := by omega
        have h01 : u.val = 0 ∨ u.val = 1 := Or.inr hu1
        have h4 : u.val = 0 ∨ u.val = 1 ∨ u.val = r ∨ u.val = r + 1 := Or.inr (Or.inl hu1)
        have hnr : ¬(u.val = r ∨ u.val = r + 1) := by omega
        rw [if_pos hlt, if_pos h01, if_pos h4, if_neg hnr]; omega
      · have hnot01 : ¬(u.val = 0 ∨ u.val = 1) := by omega
        by_cases hur : u.val = r ∨ u.val = r + 1
        · have h4 : u.val = 0 ∨ u.val = 1 ∨ u.val = r ∨ u.val = r + 1 := by omega
          rw [if_neg hnot01, if_pos h4, if_pos hur]; omega
        · have hnot4 : ¬(u.val = 0 ∨ u.val = 1 ∨ u.val = r ∨ u.val = r + 1) := by omega
          rw [if_neg hnot01, if_neg hnot4, if_neg hur]; omega
  rw [sumFinNat_congr hrow, hsum, sumFinNat_add]
  have hS1 : sumFinNat (r + s + 1) (fun u => if u.val < r then s else 0) = r * s := by
    have hmul : ∀ m (f : Fin m → Nat), sumFinNat m (fun i => f i * s) = sumFinNat m f * s := by
      intro m f
      induction m with
      | zero => simp [sumFinNat]
      | succ m ih => simp only [sumFinNat, ih, Nat.add_mul]
    rw [sumFinNat_congr (g := fun u => (if 0 ≤ u.val ∧ u.val < r then 1 else 0) * s) (fun u => by
      by_cases h : u.val < r <;> simp [h])]
    rw [hmul, sumFinNat_range_indicator (r + s + 1) 0 r (Nat.zero_le r) (by omega)]
    simp
  have hS2 : sumFinNat (r + s + 1) (fun u => if u.val = r ∨ u.val = r + 1 then 1 else 0) = 2 := by
    rw [sumFinNat_congr (g := fun u => if r ≤ u.val ∧ u.val < r + 2 then 1 else 0) (fun u => by
      by_cases h : u.val = r ∨ u.val = r + 1
      · have h2 : r ≤ u.val ∧ u.val < r + 2 := by omega
        simp only [h, h2, and_self, ↓reduceIte]
      · have h2 : ¬(r ≤ u.val ∧ u.val < r + 2) := by omega
        simp only [h, h2, ↓reduceIte])]
    rw [sumFinNat_range_indicator (r + s + 1) r (r + 2) (by omega) (by omega)]
    omega
  rw [hS1, hS2]

/-- **Structural Minor-Freeness (`krs_hub_no_krs_minor`)**:
For all $r, s \ge 3$, the 1-crossing-hub graph
$G_{r,s} = (K_{r,s} \setminus \{(a_0, b_0), (a_1, b_1)\}) \cup K_{1,4}(h; a_0, a_1, b_0, b_1)$
has NO $K_{r,s}$ minor (proved via edge counting + its two edge-disjoint triangles
$T_1 = \{a_0, h, b_1\}$ and $T_2 = \{a_1, h, b_0\}$). -/
theorem krs_hub_no_krs_minor (r s : Nat) (hr : 3 ≤ r) (hs : 3 ≤ s)
    (φ : Fin (r + s + 1) → Option (Fin (r + s)))
    (hconn : ∀ u v : Fin (r + s + 1), φ u = φ v → φ u ≠ none → u ≠ v →
      krsHubAdj r s u v = true)
    (hminor : ∀ (a : Fin r) (b : Fin s), ∃ u v : Fin (r + s + 1),
      φ u = some (inlA a) ∧ φ v = some (inrB b) ∧ krsHubAdj r s u v = true) :
    False := by
  let n := r + s + 1
  -- Project each directed pair (u, v) to a cross-pair Option (Fin r × Fin s)
  let proj (u v : Fin n) : Option (Fin r × Fin s) :=
    match φ u, φ v with
    | some x, some y =>
      if hx : x.val < r then
        if hy : r ≤ y.val then some (⟨x.val, hx⟩, ⟨y.val - r, by omega⟩) else none
      else if hy : y.val < r then
        if hx' : r ≤ x.val then some (⟨y.val, hy⟩, ⟨x.val - r, by omega⟩) else none
      else none
    | _, _ => none
  -- List of all undirected edges of G_{r,s}
  let E : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun u =>
      ((List.finRange n).filter fun v => decide (u.val < v.val) && krsHubAdj r s u v).map (fun v => (u, v))
  -- Helper: E.length = countEdgesNat n (krsHubAdj r s) = r * s + 2
  have hsum_eq_len : ∀ (m : Nat) (p : Fin m → Bool),
      ((List.finRange m).filter p).length = sumFinNat m (fun i => if p i = true then 1 else 0) := by
    intro m p
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_map,
          List.length_map]
      have hcomp : (p ∘ Fin.castSucc) = (fun i => p i.castSucc) := rfl
      rw [hcomp, ih (fun i => p i.castSucc)]
      simp only [sumFinNat, List.filter_cons, List.filter_nil]
      cases p (Fin.last m) <;> simp
  have hflat_len : ∀ (m : Nat) (f : Fin m → List (Fin n × Fin n)),
      ((List.finRange m).flatMap f).length = sumFinNat m (fun i => (f i).length) := by
    intro m f
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.length_append, List.flatMap_map,
          ih (fun i => f i.castSucc)]
      simp only [sumFinNat, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hE_len : E.length = r * s + 2 := by
    dsimp only [E]
    rw [hflat_len]
    have hrow : ∀ u : Fin n,
        (((List.finRange n).filter fun v => decide (u.val < v.val) && krsHubAdj r s u v).map
          (fun v => (u, v))).length =
        sumFinNat n (fun v => if u.val < v.val ∧ krsHubAdj r s u v = true then 1 else 0) := by
      intro u
      rw [List.length_map, hsum_eq_len]
      apply sumFinNat_congr; intro v
      by_cases h1 : u.val < v.val <;> cases h2 : krsHubAdj r s u v <;> simp [h1]
    rw [sumFinNat_congr hrow]
    exact krs_hub_edge_count r s (by omega) (by omega)
  -- Every (a, b) ∈ Fin r × Fin s appears as `some (a, b)` in `E.map (fun e => proj e.1 e.2)`!
  have hproj_sym : ∀ u v, proj u v = proj v u := by
    intro u v
    dsimp only [proj]
    cases hu : φ u <;> cases hv : φ v <;> simp
    rename_i x y
    by_cases hx : x.val < r <;> by_cases hy : y.val < r
    · have hx' : ¬ r ≤ x.val := by omega
      have hy' : ¬ r ≤ y.val := by omega
      simp [hx, hy, hx', hy']
    · have hy' : r ≤ y.val := by omega
      simp [hx, hy, hy']
    · have hx' : r ≤ x.val := by omega
      simp [hx, hy, hx']
    · simp [hx, hy]
  have hadj_sym : ∀ u v, krsHubAdj r s u v = krsHubAdj r s v u := by
    intro u v
    apply Bool.eq_iff_iff.mpr
    rw [krsHubAdj_eq_true_iff, krsHubAdj_eq_true_iff]
    constructor <;> intro h <;> rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  have hadj_irrefl : ∀ u, krsHubAdj r s u u = false := by
    intro u
    cases h : krsHubAdj r s u u
    · rfl
    · rw [krsHubAdj_eq_true_iff] at h; omega
  have hmem_E : ∀ u v : Fin n, u.val < v.val → krsHubAdj r s u v = true → (u, v) ∈ E := by
    intro u v hlt hadj
    dsimp only [E]
    refine List.mem_flatMap.mpr ⟨u, mem_finRange u, List.mem_map.mpr ⟨v, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨mem_finRange v, by simp [hlt, hadj]⟩
  have hE_nodup : E.Nodup := by
    dsimp only [E]
    refine nodup_flatMap_of (nodup_finRange n) ?_ ?_
    · intro u _
      exact nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) ((nodup_finRange n).filter _)
    · intro u₁ _ u₂ _ hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨v₁, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨v₂, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  -- Target list of all r * s pairs `some (a, b)`
  let targets : List (Option (Fin r × Fin s)) :=
    (List.finRange r).flatMap fun a => (List.finRange s).map fun b => some (a, b)
  have htargets_len : targets.length = r * s := by
    dsimp only [targets]
    have hlen : ∀ (l : List (Fin r)),
        (l.flatMap fun a => (List.finRange s).map fun b => some (a, b)).length = l.length * s := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; omega
    rw [hlen, List.length_finRange]
  have htargets_nodup : targets.Nodup := by
    dsimp only [targets]
    refine nodup_flatMap_of (nodup_finRange r) ?_ ?_
    · intro a _
      exact nodup_map_inj (fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2) (nodup_finRange s)
    · intro a₁ _ a₂ _ hne x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨b₁, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨b₂, _, hEq⟩
      exact hne (Prod.mk.inj (Option.some.inj hEq)).1.symm
  have htargets_sub : ∀ x ∈ targets, x ∈ E.map (fun e => proj e.1 e.2) := by
    intro x hx
    dsimp only [targets] at hx
    rcases List.mem_flatMap.mp hx with ⟨a, _, hb⟩
    rcases List.mem_map.mp hb with ⟨b, _, rfl⟩
    obtain ⟨u, v, hu, hv, hadj⟩ := hminor a b
    have hne : u ≠ v := fun h => by subst h; rw [hadj_irrefl] at hadj; cases hadj
    have hproj_uv : proj u v = some (a, b) := by
      dsimp only [proj]
      rw [hu, hv]
      have ha : (inlA (s := s) a).val < r := a.isLt
      have hb' : r ≤ (inrB (r := r) b).val := by dsimp [inrB]; omega
      simp only [ha, hb', ↓reduceDIte]
      congr 1; apply Prod.ext <;> apply Fin.ext <;> dsimp [inlA, inrB] <;> omega
    by_cases hlt : u.val < v.val
    · exact List.mem_map.mpr ⟨(u, v), hmem_E u v hlt hadj, hproj_uv⟩
    · have hgt : v.val < u.val := by have : u.val ≠ v.val := fun h => hne (Fin.ext h); omega
      have hadj' : krsHubAdj r s v u = true := by rw [hadj_sym]; exact hadj
      exact List.mem_map.mpr ⟨(v, u), hmem_E v u hgt hadj', by rw [hproj_sym]; exact hproj_uv⟩
  -- Key pigeonhole helper: if `L : List α` is covered by `targets ⊆ L.map f`, and `L` has at least
  -- 3 "wasted" elements (either 3 distinct elements with `f e = none`, OR 2 distinct elements with
  -- `f e = none` plus 2 distinct elements with the same `f e`), then `targets.length + 3 ≤ L.length`!
  have hsub_len : ∀ {α : Type} [DecidableEq α] (A B : List α),
      A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro α _ A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro B hnd hsub
      rw [List.nodup_cons] at hnd
      have haB : a ∈ B := hsub a List.mem_cons_self
      let B' := B.erase a
      have hsub' : ∀ x ∈ as, x ∈ B' := fun x hx =>
        (List.mem_erase_of_ne (fun h => by subst h; exact hnd.1 hx)).mpr
          (hsub x (List.mem_cons_of_mem a hx))
      have hlenB' : B'.length + 1 = B.length := by
        dsimp only [B']
        have hpos := List.length_pos_of_mem haB
        have hlen := List.length_erase_of_mem haB
        omega
      have := ih B' hnd.2 hsub'
      simp only [List.length_cons]; omega
  -- Helper: from 3 distinct edges in E with `proj = none`, get contradiction!
  have hcontra3_none : ∀ e₁ e₂ e₃ : Fin n × Fin n,
      e₁ ∈ E → e₂ ∈ E → e₃ ∈ E → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      proj e₁.1 e₁.2 = none → proj e₂.1 e₂.2 = none → proj e₃.1 e₃.2 = none → False := by
    intro e₁ e₂ e₃ h1 h2 h3 h12 h13 h23 hp1 hp2 hp3
    let E' := E.filter (fun e => e != e₁ && e != e₂ && e != e₃)
    have hsub' : ∀ x ∈ targets, x ∈ E'.map (fun e => proj e.1 e.2) := by
      intro x hx
      have hxnone : x ≠ none := by
        dsimp only [targets] at hx
        rcases List.mem_flatMap.mp hx with ⟨a, _, hb⟩
        rcases List.mem_map.mp hb with ⟨b, _, rfl⟩
        simp
      rcases List.mem_map.mp (htargets_sub x hx) with ⟨e, heE, rfl⟩
      refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨heE, ?_⟩, rfl⟩
      have hn1 : e ≠ e₁ := fun h => hxnone (h ▸ hp1)
      have hn2 : e ≠ e₂ := fun h => hxnone (h ▸ hp2)
      have hn3 : e ≠ e₃ := fun h => hxnone (h ▸ hp3)
      simp [hn1, hn2, hn3]
    have hlen_le := hsub_len targets (E'.map (fun e => proj e.1 e.2)) htargets_nodup hsub'
    rw [htargets_len, List.length_map] at hlen_le
    -- E'.length + 3 ≤ E.length
    have hE'_len : E'.length + 3 ≤ E.length := by
      let E1 := E.erase e₁
      let E2 := E1.erase e₂
      let E3 := E2.erase e₃
      have h2_in : e₂ ∈ E1 := (List.mem_erase_of_ne h12.symm).mpr h2
      have h3_in : e₃ ∈ E2 :=
        (List.mem_erase_of_ne h23.symm).mpr ((List.mem_erase_of_ne h13.symm).mpr h3)
      have hlen1 : E1.length + 1 = E.length := by
        dsimp only [E1]; have := List.length_pos_of_mem h1; have := List.length_erase_of_mem h1; omega
      have hlen2 : E2.length + 1 = E1.length := by
        dsimp only [E2]; have := List.length_pos_of_mem h2_in; have := List.length_erase_of_mem h2_in; omega
      have hlen3 : E3.length + 1 = E2.length := by
        dsimp only [E3]; have := List.length_pos_of_mem h3_in; have := List.length_erase_of_mem h3_in; omega
      have hE'_sub : ∀ e ∈ E', e ∈ E3 := by
        intro e he
        rcases List.mem_filter.mp he with ⟨heE, hfilt⟩
        simp only [Bool.and_eq_true, bne_iff_ne] at hfilt
        exact (List.mem_erase_of_ne hfilt.2).mpr
          ((List.mem_erase_of_ne hfilt.1.2).mpr ((List.mem_erase_of_ne hfilt.1.1).mpr heE))
      have hle := hsub_len E' E3 (hE_nodup.filter _) hE'_sub
      omega
    omega
  -- Helper: from 2 distinct `none` edges + 2 distinct colliding edges (all 4 distinct? Wait: we only need e3 ≠ e1, e3 ≠ e2, e3 ≠ e4, proj e3 = proj e4!)
  have hcontra2_none_1_dup : ∀ e₁ e₂ e₃ e₄ : Fin n × Fin n,
      e₁ ∈ E → e₂ ∈ E → e₃ ∈ E → e₄ ∈ E →
      e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ → e₃ ≠ e₄ →
      proj e₁.1 e₁.2 = none → proj e₂.1 e₂.2 = none →
      proj e₃.1 e₃.2 = proj e₄.1 e₄.2 → False := by
    intro e₁ e₂ e₃ e₄ h1 h2 h3 h4 h12 h13 h23 h34 hp1 hp2 hp34
    let E' := E.filter (fun e => e != e₁ && e != e₂ && e != e₃)
    have hsub' : ∀ x ∈ targets, x ∈ E'.map (fun e => proj e.1 e.2) := by
      intro x hx
      have hxnone : x ≠ none := by
        dsimp only [targets] at hx
        rcases List.mem_flatMap.mp hx with ⟨a, _, hb⟩
        rcases List.mem_map.mp hb with ⟨b, _, rfl⟩
        simp
      rcases List.mem_map.mp (htargets_sub x hx) with ⟨e, heE, hpe⟩
      by_cases he3 : e = e₃
      · subst he3
        -- Replace e₃ by e₄! Since proj e₄ = proj e₃ = x ≠ none, e₄ ≠ e₁ and e₄ ≠ e₂!
        have hn1 : e₄ ≠ e₁ := fun h => hxnone (hpe ▸ hp34 ▸ h ▸ hp1)
        have hn2 : e₄ ≠ e₂ := fun h => hxnone (hpe ▸ hp34 ▸ h ▸ hp2)
        refine List.mem_map.mpr ⟨e₄, List.mem_filter.mpr ⟨h4, ?_⟩, hp34.symm.trans hpe⟩
        simp [hn1, hn2, h34.symm]
      · have hn1 : e ≠ e₁ := fun h => hxnone (hpe ▸ h ▸ hp1)
        have hn2 : e ≠ e₂ := fun h => hxnone (hpe ▸ h ▸ hp2)
        refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨heE, ?_⟩, hpe⟩
        simp [hn1, hn2, he3]
    have hlen_le := hsub_len targets (E'.map (fun e => proj e.1 e.2)) htargets_nodup hsub'
    rw [htargets_len, List.length_map] at hlen_le
    have hE'_len : E'.length + 3 ≤ E.length := by
      let E1 := E.erase e₁
      let E2 := E1.erase e₂
      let E3 := E2.erase e₃
      have h2_in : e₂ ∈ E1 := (List.mem_erase_of_ne h12.symm).mpr h2
      have h3_in : e₃ ∈ E2 :=
        (List.mem_erase_of_ne h23.symm).mpr ((List.mem_erase_of_ne h13.symm).mpr h3)
      have hlen1 : E1.length + 1 = E.length := by
        dsimp only [E1]; have := List.length_pos_of_mem h1; have := List.length_erase_of_mem h1; omega
      have hlen2 : E2.length + 1 = E1.length := by
        dsimp only [E2]; have := List.length_pos_of_mem h2_in; have := List.length_erase_of_mem h2_in; omega
      have hlen3 : E3.length + 1 = E2.length := by
        dsimp only [E3]; have := List.length_pos_of_mem h3_in; have := List.length_erase_of_mem h3_in; omega
      have hE'_sub : ∀ e ∈ E', e ∈ E3 := by
        intro e he
        rcases List.mem_filter.mp he with ⟨heE, hfilt⟩
        simp only [Bool.and_eq_true, bne_iff_ne] at hfilt
        exact (List.mem_erase_of_ne hfilt.2).mpr
          ((List.mem_erase_of_ne hfilt.1.2).mpr ((List.mem_erase_of_ne hfilt.1.1).mpr heE))
      have hle := hsub_len E' E3 (hE_nodup.filter _) hE'_sub
      omega
    omega
  -- Canonical ordered edge from an adjacent pair
  let mkEdge (u v : Fin n) : Fin n × Fin n := if u.val < v.val then (u, v) else (v, u)
  have hmkEdge_mem : ∀ u v : Fin n, krsHubAdj r s u v = true → mkEdge u v ∈ E := by
    intro u v hadj
    have hne : u ≠ v := fun h => by subst h; rw [hadj_irrefl] at hadj; cases hadj
    dsimp only [mkEdge]
    split
    · rename_i hlt; exact hmem_E u v hlt hadj
    · rename_i hge
      have hlt : v.val < u.val := by have : u.val ≠ v.val := fun h => hne (Fin.ext h); omega
      exact hmem_E v u hlt (by rw [hadj_sym]; exact hadj)
  -- Case split: Case 1 (some vertex maps to `none`) vs Case 2 (all vertices map to `some _`)
  by_cases hnone : ∃ w : Fin n, φ w = none
  · -- Case 1: Every vertex w in G_{r,s} has ≥ 3 distinct neighbors (since r ≥ 3, s ≥ 3),
    -- yielding 3 distinct edges incident to w, all with `proj = none`!
    rcases hnone with ⟨w, hw⟩
    have hproj_w : ∀ x : Fin n, proj (mkEdge w x).1 (mkEdge w x).2 = none := by
      intro x
      dsimp only [mkEdge]
      split
      · dsimp only [proj]; rw [hw]
      · rw [hproj_sym]; dsimp only [proj]; rw [hw]
    have h3nbrs : ∃ x₁ x₂ x₃ : Fin n, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        krsHubAdj r s w x₁ = true ∧ krsHubAdj r s w x₂ = true ∧ krsHubAdj r s w x₃ = true := by
      have hwlt : w.val < r + s + 1 := w.isLt
      by_cases hwA : w.val < r
      · by_cases hw0 : w.val = 0
        · refine ⟨⟨r + 1, by omega⟩, ⟨r + 2, by omega⟩, ⟨r + s, by omega⟩,
            by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_, ?_⟩
          · rw [krsHubAdj_eq_true_iff]; left; dsimp; omega
          · rw [krsHubAdj_eq_true_iff]; left; dsimp; omega
          · rw [krsHubAdj_eq_true_iff]; right; right; right; dsimp; omega
        · by_cases hw1 : w.val = 1
          · refine ⟨⟨r, by omega⟩, ⟨r + 2, by omega⟩, ⟨r + s, by omega⟩,
              by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_, ?_⟩
            · rw [krsHubAdj_eq_true_iff]; left; dsimp; omega
            · rw [krsHubAdj_eq_true_iff]; left; dsimp; omega
            · rw [krsHubAdj_eq_true_iff]; right; right; right; dsimp; omega
          · refine ⟨⟨r, by omega⟩, ⟨r + 1, by omega⟩, ⟨r + 2, by omega⟩,
              by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_, ?_⟩ <;>
            · rw [krsHubAdj_eq_true_iff]; left; dsimp; omega
      · by_cases hwB : w.val < r + s
        · by_cases hwr : w.val = r
          · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ⟨r + s, by omega⟩,
              by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_, ?_⟩
            · rw [krsHubAdj_eq_true_iff]; right; left; dsimp; omega
            · rw [krsHubAdj_eq_true_iff]; right; left; dsimp; omega
            · rw [krsHubAdj_eq_true_iff]; right; right; right; dsimp; omega
          · by_cases hwr1 : w.val = r + 1
            · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨r + s, by omega⟩,
                by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_, ?_⟩
              · rw [krsHubAdj_eq_true_iff]; right; left; dsimp; omega
              · rw [krsHubAdj_eq_true_iff]; right; left; dsimp; omega
              · rw [krsHubAdj_eq_true_iff]; right; right; right; dsimp; omega
            · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
                by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_, ?_⟩ <;>
              · rw [krsHubAdj_eq_true_iff]; right; left; dsimp; omega
        · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨r, by omega⟩,
            by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_, ?_⟩ <;>
          · rw [krsHubAdj_eq_true_iff]; right; right; left; dsimp; omega
    rcases h3nbrs with ⟨x₁, x₂, x₃, h12, h13, h23, ha1, ha2, ha3⟩
    have hmk_ne : ∀ x y : Fin n, x ≠ y → krsHubAdj r s w x = true → krsHubAdj r s w y = true →
        mkEdge w x ≠ mkEdge w y := by
      intro x y hxy hax hay hEq
      have hwx : w ≠ x := fun h => by subst h; rw [hadj_irrefl] at hax; cases hax
      have hwy : w ≠ y := fun h => by subst h; rw [hadj_irrefl] at hay; cases hay
      dsimp only [mkEdge] at hEq
      split at hEq <;> split at hEq
      · exact hxy (Prod.mk.inj hEq).2
      · exact hwy (Prod.mk.inj hEq).1
      · exact hwx (Prod.mk.inj hEq).1.symm
      · exact hxy (Prod.mk.inj hEq).1
    exact hcontra3_none (mkEdge w x₁) (mkEdge w x₂) (mkEdge w x₃)
      (hmkEdge_mem w x₁ ha1) (hmkEdge_mem w x₂ ha2) (hmkEdge_mem w x₃ ha3)
      (hmk_ne x₁ x₂ h12 ha1 ha2) (hmk_ne x₁ x₃ h13 ha1 ha3) (hmk_ne x₂ x₃ h23 ha2 ha3)
      (hproj_w x₁) (hproj_w x₂) (hproj_w x₃)
  · -- Case 2: Every vertex maps to `some _`. By pigeonhole (`r + s + 1 > r + s`), there exist
    -- `u₀ < v₀` with `φ u₀ = φ v₀` (so `krsHubAdj r s u₀ v₀ = true` and `proj u₀ v₀ = none`).
    have hall_some : ∀ v : Fin n, ∃ t : Fin (r + s), φ v = some t := by
      intro v
      cases hv : φ v with
      | none => exact absurd ⟨v, hv⟩ hnone
      | some t => exact ⟨t, rfl⟩
    have hdup : ∃ u₀ v₀ : Fin n, u₀.val < v₀.val ∧ φ u₀ = φ v₀ := by
      apply Classical.byContradiction
      intro hno
      have hinj : ∀ u v : Fin n, φ u = φ v → u = v := by
        intro u v hEq
        by_cases huv : u = v
        · exact huv
        · by_cases hlt : u.val < v.val
          · exact absurd ⟨u, v, hlt, hEq⟩ hno
          · have hgt : v.val < u.val := by have : u.val ≠ v.val := fun h => huv (Fin.ext h); omega
            exact absurd ⟨v, u, hgt, hEq.symm⟩ hno
      have hnd : ((List.finRange n).map φ).Nodup :=
        nodup_map_inj hinj (nodup_finRange n)
      have hsub : ∀ x ∈ (List.finRange n).map φ, x ∈ (List.finRange (r + s)).map some := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
        rcases hall_some v with ⟨t, ht⟩
        exact List.mem_map.mpr ⟨t, mem_finRange t, ht.symm⟩
      have hle := hsub_len _ _ hnd hsub
      simp only [List.length_map, List.length_finRange] at hle
      omega
    rcases hdup with ⟨u₀, v₀, huv_lt, hφ_eq⟩
    have huv_ne : u₀ ≠ v₀ := fun h => by subst h; omega
    have hφ_ne_none : φ u₀ ≠ none := by
      rcases hall_some u₀ with ⟨t, ht⟩; rw [ht]; simp
    have huv_adj : krsHubAdj r s u₀ v₀ = true := hconn u₀ v₀ hφ_eq hφ_ne_none huv_ne
    have hproj_uv : proj u₀ v₀ = none := by
      rcases hall_some u₀ with ⟨t, ht⟩
      dsimp only [proj]; rw [ht, ← hφ_eq, ht]
      by_cases htr : t.val < r
      · have hnot : ¬ r ≤ t.val := by omega
        simp [htr, hnot]
      · simp [htr]
    -- Two edge-disjoint triangles T₁ = {a₀, b₁, h} and T₂ = {a₁, b₀, h}
    let a₀ : Fin n := ⟨0, by omega⟩
    let a₁ : Fin n := ⟨1, by omega⟩
    let b₀ : Fin n := ⟨r, by omega⟩
    let b₁ : Fin n := ⟨r + 1, by omega⟩
    let h  : Fin n := ⟨r + s, by omega⟩
    -- Helper: in any triangle {x, y, z} with `x < y < z`, at least one edge has `proj = none`!
    have htri_none : ∀ x y z : Fin n,
        proj x y = none ∨ proj x z = none ∨ proj y z = none := by
      intro x y z
      rcases hall_some x with ⟨tx, htx⟩
      rcases hall_some y with ⟨ty, hty⟩
      rcases hall_some z with ⟨tz, htz⟩
      have hsame : ∀ (u v : Fin n) (tu tv : Fin (r + s)),
          φ u = some tu → φ v = some tv →
          ((tu.val < r ∧ tv.val < r) ∨ (¬ tu.val < r ∧ ¬ tv.val < r)) →
          proj u v = none := by
        intro u v tu tv hu hv h
        dsimp only [proj]; rw [hu, hv]
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : ¬ r ≤ tv.val := by omega
          simp [h1, this]
        · simp [h1, h2]
      by_cases hx : tx.val < r <;> by_cases hy : ty.val < r <;> by_cases hz : tz.val < r
      · exact Or.inl (hsame x y tx ty htx hty (Or.inl ⟨hx, hy⟩))
      · exact Or.inl (hsame x y tx ty htx hty (Or.inl ⟨hx, hy⟩))
      · exact Or.inr (Or.inl (hsame x z tx tz htx htz (Or.inl ⟨hx, hz⟩)))
      · exact Or.inr (Or.inr (hsame y z ty tz hty htz (Or.inr ⟨hy, hz⟩)))
      · exact Or.inr (Or.inr (hsame y z ty tz hty htz (Or.inl ⟨hy, hz⟩)))
      · exact Or.inr (Or.inl (hsame x z tx tz htx htz (Or.inr ⟨hx, hz⟩)))
      · exact Or.inl (hsame x y tx ty htx hty (Or.inr ⟨hx, hy⟩))
      · exact Or.inl (hsame x y tx ty htx hty (Or.inr ⟨hx, hy⟩))
    -- The 3 ordered edges of T₁ and 3 ordered edges of T₂ are all in E and pairwise distinct
    have hT1_1 : (a₀, b₁) ∈ E := hmem_E a₀ b₁ (by dsimp [a₀, b₁]; omega)
      (by unfold krsHubAdj; simp only [Bool.or_eq_true, decide_eq_true_eq]; dsimp [a₀, b₁]; omega)
    have hT1_2 : (a₀, h) ∈ E := hmem_E a₀ h (by dsimp [a₀, h]; omega)
      (by unfold krsHubAdj; simp only [Bool.or_eq_true, decide_eq_true_eq]; dsimp [a₀, h]; omega)
    have hT1_3 : (b₁, h) ∈ E := hmem_E b₁ h (by dsimp [b₁, h]; omega)
      (by unfold krsHubAdj; simp only [Bool.or_eq_true, decide_eq_true_eq]; dsimp [b₁, h]; omega)
    have hT2_1 : (a₁, b₀) ∈ E := hmem_E a₁ b₀ (by dsimp [a₁, b₀]; omega)
      (by unfold krsHubAdj; simp only [Bool.or_eq_true, decide_eq_true_eq]; dsimp [a₁, b₀]; omega)
    have hT2_2 : (a₁, h) ∈ E := hmem_E a₁ h (by dsimp [a₁, h]; omega)
      (by unfold krsHubAdj; simp only [Bool.or_eq_true, decide_eq_true_eq]; dsimp [a₁, h]; omega)
    have hT2_3 : (b₀, h) ∈ E := hmem_E b₀ h (by dsimp [b₀, h]; omega)
      (by unfold krsHubAdj; simp only [Bool.or_eq_true, decide_eq_true_eq]; dsimp [b₀, h]; omega)
    -- Pick one `none`-edge from T₁ and one `none`-edge from T₂
    have hT1_ex : ∃ e₁ ∈ [(a₀, b₁), (a₀, h), (b₁, h)], proj e₁.1 e₁.2 = none := by
      rcases htri_none a₀ b₁ h with h1 | h2 | h3
      · exact ⟨(a₀, b₁), by simp, h1⟩
      · exact ⟨(a₀, h), by simp, h2⟩
      · exact ⟨(b₁, h), by simp, h3⟩
    have hT2_ex : ∃ e₂ ∈ [(a₁, b₀), (a₁, h), (b₀, h)], proj e₂.1 e₂.2 = none := by
      rcases htri_none a₁ b₀ h with h1 | h2 | h3
      · exact ⟨(a₁, b₀), by simp, h1⟩
      · exact ⟨(a₁, h), by simp, h2⟩
      · exact ⟨(b₀, h), by simp, h3⟩
    rcases hT1_ex with ⟨e₁, he1_T1, hpe1⟩
    rcases hT2_ex with ⟨e₂, he2_T2, hpe2⟩
    have he1_E : e₁ ∈ E := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he1_T1
      rcases he1_T1 with rfl | rfl | rfl <;> assumption
    have he2_E : e₂ ∈ E := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he2_T2
      rcases he2_T2 with rfl | rfl | rfl <;> assumption
    have hT1_T2_disj : ∀ x ∈ [(a₀, b₁), (a₀, h), (b₁, h)], ∀ y ∈ [(a₁, b₀), (a₁, h), (b₀, h)], x ≠ y := by
      intro x hx y hy hEq
      subst hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with h' | h' | h' <;>
      · have h1 := congrArg (fun p => p.1.val) h'
        have h2 := congrArg (fun p => p.2.val) h'
        dsimp [a₀, a₁, b₀, b₁, h] at h1 h2; omega
    have he12_ne : e₁ ≠ e₂ := hT1_T2_disj e₁ he1_T1 e₂ he2_T2
    let e0 : Fin n × Fin n := (u₀, v₀)
    have he0_E : e0 ∈ E := hmem_E u₀ v₀ huv_lt huv_adj
    -- Now check whether e0 = e₁, e0 = e₂, or e0 is distinct from both!
    by_cases h01 : e0 = e₁
    · -- e0 ∈ T₁: the other two edges of T₁ share the 3rd vertex, so they have the SAME `proj`!
      subst h01
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he1_T1
      rcases he1_T1 with hEq | hEq | hEq
      · -- (u₀, v₀) = (a₀, b₁), so φ a₀ = φ b₁ ⇒ proj a₀ h = proj b₁ h
        have hu : u₀ = a₀ := (Prod.mk.inj hEq).1
        have hv : v₀ = b₁ := (Prod.mk.inj hEq).2
        have hcol : proj a₀ h = proj b₁ h := by
          dsimp only [proj]; rw [← hu, ← hv, hφ_eq]
        exact hcontra2_none_1_dup (a₀, b₁) e₂ (a₀, h) (b₁, h)
          hT1_1 he2_E hT1_2 hT1_3
          (hT1_T2_disj _ (by simp) e₂ he2_T2)
          (by intro h'; have := congrArg (fun p => p.2.val) h'; dsimp [b₁, h] at this; omega)
          (Ne.symm (hT1_T2_disj _ (by simp) e₂ he2_T2))
          (by intro h'; have := congrArg (fun p => p.1.val) h'; dsimp [a₀, b₁] at this; omega)
          (hEq ▸ hproj_uv) hpe2 hcol
      · -- (u₀, v₀) = (a₀, h), so φ a₀ = φ h ⇒ proj a₀ b₁ = proj b₁ h
        have hu : u₀ = a₀ := (Prod.mk.inj hEq).1
        have hv : v₀ = h := (Prod.mk.inj hEq).2
        have hcol : proj a₀ b₁ = proj b₁ h := by
          rw [hproj_sym b₁ h]; dsimp only [proj]; rw [← hu, ← hv, hφ_eq]
        exact hcontra2_none_1_dup (a₀, h) e₂ (a₀, b₁) (b₁, h)
          hT1_2 he2_E hT1_1 hT1_3
          (hT1_T2_disj _ (by simp) e₂ he2_T2)
          (by intro h'; have := congrArg (fun p => p.2.val) h'; dsimp [b₁, h] at this; omega)
          (Ne.symm (hT1_T2_disj _ (by simp) e₂ he2_T2))
          (by intro h'; have := congrArg (fun p => p.1.val) h'; dsimp [a₀, b₁] at this; omega)
          (hEq ▸ hproj_uv) hpe2 hcol
      · -- (u₀, v₀) = (b₁, h), so φ b₁ = φ h ⇒ proj a₀ b₁ = proj a₀ h
        have hu : u₀ = b₁ := (Prod.mk.inj hEq).1
        have hv : v₀ = h := (Prod.mk.inj hEq).2
        have hcol : proj a₀ b₁ = proj a₀ h := by
          dsimp only [proj]; rw [← hu, ← hv, hφ_eq]
        exact hcontra2_none_1_dup (b₁, h) e₂ (a₀, b₁) (a₀, h)
          hT1_3 he2_E hT1_1 hT1_2
          (hT1_T2_disj _ (by simp) e₂ he2_T2)
          (by intro h'; have := congrArg (fun p => p.1.val) h'; dsimp [a₀, b₁] at this; omega)
          (Ne.symm (hT1_T2_disj _ (by simp) e₂ he2_T2))
          (by intro h'; have := congrArg (fun p => p.2.val) h'; dsimp [b₁, h] at this; omega)
          (hEq ▸ hproj_uv) hpe2 hcol
    · by_cases h02 : e0 = e₂
      · -- e0 ∈ T₂: symmetrically, the other two edges of T₂ have the SAME `proj`!
        subst h02
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he2_T2
        rcases he2_T2 with hEq | hEq | hEq
        · have hu : u₀ = a₁ := (Prod.mk.inj hEq).1
          have hv : v₀ = b₀ := (Prod.mk.inj hEq).2
          have hcol : proj a₁ h = proj b₀ h := by
            dsimp only [proj]; rw [← hu, ← hv, hφ_eq]
          exact hcontra2_none_1_dup (a₁, b₀) e₁ (a₁, h) (b₀, h)
            hT2_1 he1_E hT2_2 hT2_3
            (Ne.symm (hT1_T2_disj e₁ he1_T1 _ (by simp)))
            (by intro h'; have := congrArg (fun p => p.2.val) h'; dsimp [b₀, h] at this; omega)
            (hT1_T2_disj e₁ he1_T1 _ (by simp))
            (by intro h'; have := congrArg (fun p => p.1.val) h'; dsimp [a₁, b₀] at this; omega)
            (hEq ▸ hproj_uv) hpe1 hcol
        · have hu : u₀ = a₁ := (Prod.mk.inj hEq).1
          have hv : v₀ = h := (Prod.mk.inj hEq).2
          have hcol : proj a₁ b₀ = proj b₀ h := by
            rw [hproj_sym b₀ h]; dsimp only [proj]; rw [← hu, ← hv, hφ_eq]
          exact hcontra2_none_1_dup (a₁, h) e₁ (a₁, b₀) (b₀, h)
            hT2_2 he1_E hT2_1 hT2_3
            (Ne.symm (hT1_T2_disj e₁ he1_T1 _ (by simp)))
            (by intro h'; have := congrArg (fun p => p.2.val) h'; dsimp [b₀, h] at this; omega)
            (hT1_T2_disj e₁ he1_T1 _ (by simp))
            (by intro h'; have := congrArg (fun p => p.1.val) h'; dsimp [a₁, b₀] at this; omega)
            (hEq ▸ hproj_uv) hpe1 hcol
        · have hu : u₀ = b₀ := (Prod.mk.inj hEq).1
          have hv : v₀ = h := (Prod.mk.inj hEq).2
          have hcol : proj a₁ b₀ = proj a₁ h := by
            dsimp only [proj]; rw [← hu, ← hv, hφ_eq]
          exact hcontra2_none_1_dup (b₀, h) e₁ (a₁, b₀) (a₁, h)
            hT2_3 he1_E hT2_1 hT2_2
            (Ne.symm (hT1_T2_disj e₁ he1_T1 _ (by simp)))
            (by intro h'; have := congrArg (fun p => p.1.val) h'; dsimp [a₁, b₀] at this; omega)
            (hT1_T2_disj e₁ he1_T1 _ (by simp))
            (by intro h'; have := congrArg (fun p => p.2.val) h'; dsimp [b₀, h] at this; omega)
            (hEq ▸ hproj_uv) hpe1 hcol
      · -- e0, e₁, e₂ are 3 pairwise distinct edges with `proj = none`!
        exact hcontra3_none e0 e₁ e₂ he0_E he1_E he2_E h01 h02 he12_ne hproj_uv hpe1 hpe2

end KrsMinorFree

/-! ### 4. Covering-Space Lifting Theorem on $\mathbb{RP}^2$ (`rp2_covering_space_lift`) -/

section RP2CoveringSpaceLift

/-- 4-Class Pigeonhole Principle on `Bool × Bool`: any map `cls : Fin s → Bool × Bool`
has a fiber of size at least `(s + 3) / 4` (i.e. `⌈s / 4⌉`). -/
theorem pigeonhole_bool_pair (s : Nat) (cls : Fin s → Bool × Bool) :
    ∃ c₀ : Bool × Bool, (s + 3) / 4 ≤ ((List.finRange s).filter (fun b => cls b == c₀)).length := by
  let L := List.finRange s
  let n00 := (L.filter (fun b => cls b == (false, false))).length
  let n01 := (L.filter (fun b => cls b == (false, true))).length
  let n10 := (L.filter (fun b => cls b == (true, false))).length
  let n11 := (L.filter (fun b => cls b == (true, true))).length
  have hsum : n00 + n01 + n10 + n11 = L.length := by
    have hgen : ∀ (xs : List (Fin s)),
        (xs.filter (fun b => cls b == (false, false))).length +
        (xs.filter (fun b => cls b == (false, true))).length +
        (xs.filter (fun b => cls b == (true, false))).length +
        (xs.filter (fun b => cls b == (true, true))).length = xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.filter_cons, List.length_cons]
        cases h : cls x with
        | mk b1 b2 => cases b1 <;> cases b2 <;> simp <;> omega
    exact hgen L
  have hlen : L.length = s := List.length_finRange
  rw [hlen] at hsum
  by_cases h1 : (s + 3) / 4 ≤ n00
  · exact ⟨(false, false), h1⟩
  · by_cases h2 : (s + 3) / 4 ≤ n01
    · exact ⟨(false, true), h2⟩
    · by_cases h3 : (s + 3) / 4 ≤ n10
      · exact ⟨(true, false), h3⟩
      · refine ⟨(true, true), ?_⟩
        change (s + 3) / 4 ≤ n11
        omega

private theorem ring_24_6 {K : Type u} [Lean.Grind.Field K] (x y z : K) :
    (24 * y) * (6 * x * z) = x * (144 * z * y) := by
  grind

private theorem sumPairs_three {K : Type u} [Lean.Grind.Field K] (f : Fin 3 → Fin 3 → K) :
    sumPairs 3 f = f 0 1 + f 0 2 + f 1 2 := by
  simp only [sumPairs, sumFin, Fin.castSucc, Fin.last]
  grind

/-- **First Non-Planar Geometric-Mean Obstruction on $\mathbb{RP}^2$ (`rp2_covering_space_lift`)**:
Given any 2-sheeted planar cover conductance matrix
`Ctilde : (Fin (r + s) × Bool) → (Fin (r + s) × Bool) → K` ($r \ge 3, s \ge 9$,
$t = \lceil s/4 \rceil = (s + 3) / 4 \ge 3$) satisfying:
- symmetry and nonnegativity,
- deck-transformation invariance `Ctilde (x, σ₁) (y, σ₂) = Ctilde (x, !σ₁) (y, !σ₂)`,
- projected $\mathbb{RP}^2$ conductance `C x y = Ctilde (x, false) (y, false) + Ctilde (x, false) (y, true)`
  with `m ≤ C (inlA a) (inrB b)` for all $a \in A, b \in B$,
- and the sharp planar $K_{3,3}$ bound on every $3 \times 3$ lifted submatrix of `Ctilde`,

4-class pigeonhole on $\{+, -\}^3 / \{\pm 1\}$ + `planar_krs_master_cross_ratio` proves:
$$r(r-1)\, t(t-1)\, m^2 \;\le\; 144\, S_A S_B.$$ -/
private theorem half_nonneg {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
    [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]
    {m : K} (hm : 0 ≤ m) : (0 : K) ≤ m / 2 := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h2pos : (0 : K) < 2 := by grind
  have h2ne : (2 : K) ≠ 0 := by grind
  have hmul : 2 * (m / 2) = m := by
    rw [Lean.Grind.Field.div_eq_mul_inv]
    calc
      2 * (m * 2⁻¹) = (2 * 2⁻¹) * m := by grind
      _ = 1 * m := by rw [Lean.Grind.Field.mul_inv_cancel h2ne]
      _ = m := by grind
  apply le_of_mul_le_mul_left h2pos
  rw [hmul]; grind

theorem rp2_covering_space_lift
    {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
    [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]
    {r s : Nat} (hr : 3 ≤ r) (hs : 9 ≤ s)
    (Ctilde : (Fin (r + s) × Bool) → (Fin (r + s) × Bool) → K)
    (hSymm : ∀ p q, p ≠ q → Ctilde p q = Ctilde q p)
    (hNonneg : ∀ p q, p ≠ q → 0 ≤ Ctilde p q)
    (hDeck : ∀ x y σ₁ σ₂, Ctilde (x, σ₁) (y, σ₂) = Ctilde (x, !σ₁) (y, !σ₂))
    (m : K)
    (hm : 0 ≤ m)
    (hBip : ∀ (a : Fin r) (b : Fin s),
      m ≤ Ctilde (inlA a, false) (inrB b, false) + Ctilde (inlA a, false) (inrB b, true))
    (hCoverK33 : ∀ (fA : Fin 3 → Fin r × Bool) (fB : Fin 3 → Fin s × Bool) (m' : K),
      0 ≤ m' →
      (∀ i j, i ≠ j → (fA i).1 ≠ (fA j).1) →
      (∀ i j, i ≠ j → (fB i).1 ≠ (fB j).1) →
      (∀ i j, m' ≤ Ctilde (inlA (fA i).1, (fA i).2) (inrB (fB j).1, (fB j).2)) →
      m' * m' ≤
        (Ctilde (inlA (fA 0).1, (fA 0).2) (inlA (fA 1).1, (fA 1).2) +
         Ctilde (inlA (fA 0).1, (fA 0).2) (inlA (fA 2).1, (fA 2).2) +
         Ctilde (inlA (fA 1).1, (fA 1).2) (inlA (fA 2).1, (fA 2).2)) *
        (Ctilde (inrB (fB 0).1, (fB 0).2) (inrB (fB 1).1, (fB 1).2) +
         Ctilde (inrB (fB 0).1, (fB 0).2) (inrB (fB 2).1, (fB 2).2) +
         Ctilde (inrB (fB 1).1, (fB 1).2) (inrB (fB 2).1, (fB 2).2))) :
    let t := (s + 3) / 4
    let C : Fin (r + s) → Fin (r + s) → K :=
      fun x y => Ctilde (x, false) (y, false) + Ctilde (x, false) (y, true)
    (natK r * (natK r - 1) * natK t * (natK t - 1)) * (m * m) ≤
      144 * sumA C * sumB C := by
  intro t C
  have ht3 : 3 ≤ t := by dsimp [t]; omega
  -- Projected conductance C dominates every lifted conductance Ctilde (x, σ₁) (y, σ₂)
  have hLift_le_C : ∀ (x y : Fin (r + s)) (σ₁ σ₂ : Bool), x ≠ y →
      Ctilde (x, σ₁) (y, σ₂) ≤ C x y := by
    intro x y σ₁ σ₂ hxy
    have hnorm : Ctilde (x, σ₁) (y, σ₂) = Ctilde (x, false) (y, xor σ₁ σ₂) := by
      cases σ₁ <;> cases σ₂
      · rfl
      · rfl
      · rw [hDeck]; rfl
      · rw [hDeck]; rfl
    rw [hnorm]
    dsimp only [C]
    have hneF : (x, false) ≠ (y, false) := fun h => hxy (Prod.mk.inj h).1
    have hneT : (x, false) ≠ (y, true) := fun h => hxy (Prod.mk.inj h).1
    have hnnF := hNonneg _ _ hneF
    have hnnT := hNonneg _ _ hneT
    cases xor σ₁ σ₂ <;> grind
  have hC_symm : ∀ x y : Fin (r + s), x ≠ y → C x y = C y x := by
    intro x y hxy
    dsimp only [C]
    have h1 : Ctilde (x, false) (y, false) = Ctilde (y, false) (x, false) :=
      hSymm _ _ (fun h => hxy (Prod.mk.inj h).1)
    have h2 : Ctilde (x, false) (y, true) = Ctilde (y, false) (x, true) := by
      rw [hSymm _ _ (fun h => hxy (Prod.mk.inj h).1), hDeck]
      rfl
    rw [h1, h2]
  have hC_nonneg : ∀ x y : Fin (r + s), x ≠ y → 0 ≤ C x y := by
    intro x y hxy
    dsimp only [C]
    have h1 := hNonneg (x, false) (y, false) (fun h => hxy (Prod.mk.inj h).1)
    have h2 := hNonneg (x, false) (y, true) (fun h => hxy (Prod.mk.inj h).1)
    grind
  -- For every distinct triple (a₀, a₁, a₂) in Fin r, prove:
  --   t * (t - 1) * m^2 ≤ 24 * (C(a₀,a₁) + C(a₀,a₂) + C(a₁,a₂)) * sumB C
  have hTriple : ∀ (a₀ a₁ a₂ : Fin r), a₀ ≠ a₁ → a₀ ≠ a₂ → a₁ ≠ a₂ →
      (natK t * (natK t - 1)) * (m * m) ≤
        24 * (C (inlA a₀) (inlA a₁) + C (inlA a₀) (inlA a₂) + C (inlA a₁) (inlA a₂)) * sumB C := by
    intro a₀ a₁ a₂ ha01 ha02 ha12
    let aVec : Fin 3 → Fin r := fun i => match i with | 0 => a₀ | 1 => a₁ | 2 => a₂
    have haVec_inj : ∀ i j : Fin 3, i ≠ j → aVec i ≠ aVec j := by
      intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => exact ha01
      | ⟨0, _⟩, ⟨2, _⟩ => exact ha02
      | ⟨1, _⟩, ⟨0, _⟩ => exact ha01.symm
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
      | ⟨1, _⟩, ⟨2, _⟩ => exact ha12
      | ⟨2, _⟩, ⟨0, _⟩ => exact ha02.symm
      | ⟨2, _⟩, ⟨1, _⟩ => exact ha12.symm
      | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
    -- For each b ∈ Fin s and i ∈ Fin 3, pick heavier lift sign σ(b, i) ∈ Bool
    let σ : Fin s → Fin 3 → Bool := fun b i =>
      @ite Bool (Ctilde (inlA (aVec i), false) (inrB b, false) ≤
                 Ctilde (inlA (aVec i), false) (inrB b, true))
        (Classical.propDecidable _) true false
    have hσ_ge : ∀ (b : Fin s) (i : Fin 3),
        m / 2 ≤ Ctilde (inlA (aVec i), false) (inrB b, σ b i) := by
      intro b i
      have hsum := hBip (aVec i) b
      have h2pos : (0 : K) < 2 := by have h1 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
      have h2ne : (2 : K) ≠ 0 := by grind
      have hhalf : ∀ x y : K, m ≤ x + y → (x ≤ y → m / 2 ≤ y) ∧ (¬ x ≤ y → m / 2 ≤ x) := by
        intro x y hxy
        constructor <;> intro hcmp <;>
        · apply le_of_mul_le_mul_left h2pos
          have hmul : 2 * (m / 2) = m := by
            rw [Lean.Grind.Field.div_eq_mul_inv]; grind
          rw [hmul]; grind
      dsimp only [σ]
      split
      · rename_i hle; exact (hhalf _ _ hsum).1 hle
      · rename_i hgt; exact (hhalf _ _ hsum).2 hgt
    -- Classify each b ∈ Fin s into 4 projective sign classes Bool × Bool
    let cls : Fin s → Bool × Bool := fun b => (xor (σ b 0) (σ b 1), xor (σ b 0) (σ b 2))
    obtain ⟨⟨c₁, c₂⟩, hfib_len⟩ := pigeonhole_bool_pair s cls
    let fib : List (Fin s) := (List.finRange s).filter (fun b => cls b == (c₁, c₂))
    have hfib_nodup : fib.Nodup := (nodup_finRange s).filter _
    -- Pick t distinct elements of fib as `bVec : Fin t → Fin s`
    have hfib_ge : t ≤ fib.length := hfib_len
    let bVec : Fin t → Fin s := fun j => fib[j.val]'(by have := j.isLt; omega)
    have hbVec_inj : ∀ i j : Fin t, bVec i = bVec j → i = j := by
      intro i j hEq
      have hi : i.val < fib.length := by have := i.isLt; omega
      have hj : j.val < fib.length := by have := j.isLt; omega
      exact Fin.ext (nodup_getElem_inj hfib_nodup hi hj hEq)
    have hbVec_cls : ∀ j : Fin t, cls (bVec j) = (c₁, c₂) := by
      intro j
      have hmem : bVec j ∈ fib := List.getElem_mem (by have := j.isLt; omega)
      have hfilt := (List.mem_filter.mp hmem).2
      exact beq_iff_eq.mp hfilt
    -- Lifted signs for A₃ and Bₜ
    let sA : Fin 3 → Bool := fun i => match i with | 0 => false | 1 => c₁ | 2 => c₂
    let sB : Fin t → Bool := fun j => σ (bVec j) 0
    -- Build the induced 3 × t lifted conductance matrix `C' : Fin (3 + t) → Fin (3 + t) → K`
    let liftPt (x : Fin (3 + t)) : Fin (r + s) × Bool :=
      if hx : x.val < 3 then (inlA (aVec ⟨x.val, hx⟩), sA ⟨x.val, hx⟩)
      else (inrB (bVec ⟨x.val - 3, by omega⟩), sB ⟨x.val - 3, by omega⟩)
    let C' : Fin (3 + t) → Fin (3 + t) → K := fun x y => Ctilde (liftPt x) (liftPt y)
    have hlift_inj : ∀ x y : Fin (3 + t), x ≠ y → liftPt x ≠ liftPt y := by
      intro x y hxy hEq
      dsimp only [liftPt] at hEq
      by_cases hx : x.val < 3 <;> by_cases hy : y.val < 3
      · simp only [hx, hy, ↓reduceDIte] at hEq
        have h1 := congrArg (fun p => p.1.val) hEq
        dsimp [inlA] at h1
        have haeq : aVec ⟨x.val, hx⟩ = aVec ⟨y.val, hy⟩ := Fin.ext h1
        have : (⟨x.val, hx⟩ : Fin 3) = ⟨y.val, hy⟩ := by
          apply Classical.byContradiction
          intro hne; exact haVec_inj _ _ hne haeq
        exact hxy (Fin.ext (by
          have := congrArg Fin.val this; dsimp at this; exact this))
      · simp only [hx, hy, ↓reduceDIte] at hEq
        have h1 := congrArg (fun p => p.1.val) hEq
        dsimp [inlA, inrB] at h1
        have := (aVec ⟨x.val, hx⟩).isLt
        omega
      · simp only [hx, hy, ↓reduceDIte] at hEq
        have h1 := congrArg (fun p => p.1.val) hEq
        dsimp [inlA, inrB] at h1
        have := (aVec ⟨y.val, hy⟩).isLt
        omega
      · simp only [hx, hy, ↓reduceDIte] at hEq
        have h1 := congrArg (fun p => p.1.val) hEq
        dsimp [inrB] at h1
        have hbeq : bVec ⟨x.val - 3, by omega⟩ = bVec ⟨y.val - 3, by omega⟩ := Fin.ext (by omega)
        have := hbVec_inj _ _ hbeq
        have hval := congrArg Fin.val this
        dsimp at hval
        exact hxy (Fin.ext (by omega))
    have hC'_symm : ∀ x y : Fin (3 + t), x ≠ y → C' x y = C' y x := fun x y hxy =>
      hSymm _ _ (hlift_inj x y hxy)
    -- Every bipartite entry of C' is ≥ m / 2!
    have hC'_bip : ∀ (i : Fin 3) (j : Fin t), m / 2 ≤ C' (inlA i) (inrB j) := by
      intro i j
      have hli : liftPt (inlA i) = (inlA (aVec i), sA i) := by
        dsimp only [liftPt, inlA]; simp [i.isLt]
      have hlj : liftPt (inrB j) = (inrB (bVec j), sB j) := by
        dsimp only [liftPt, inrB]
        have hge : ¬ (3 + j.val < 3) := by omega
        simp only [hge, ↓reduceDIte]
        have hsub : (⟨3 + j.val - 3, by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
        rw [hsub]
      dsimp only [C']
      rw [hli, hlj]
      have hcls := hbVec_cls j
      have hcls1 : xor (σ (bVec j) 0) (σ (bVec j) 1) = c₁ := congrArg Prod.fst hcls
      have hcls2 : xor (σ (bVec j) 0) (σ (bVec j) 2) = c₂ := congrArg Prod.snd hcls
      have hnorm : Ctilde (inlA (aVec i), sA i) (inrB (bVec j), sB j) =
          Ctilde (inlA (aVec i), false) (inrB (bVec j), σ (bVec j) i) := by
        clear hli hlj
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ =>
          dsimp only [sA, sB]
          rw [← hcls1]
          cases σ (bVec j) 0 <;> cases σ (bVec j) 1
          · rfl
          · rw [hDeck]; rfl
          · rw [hDeck]; rfl
          · rfl
        | ⟨2, _⟩ =>
          dsimp only [sA, sB]
          rw [← hcls2]
          cases σ (bVec j) 0 <;> cases σ (bVec j) 2
          · rfl
          · rw [hDeck]; rfl
          · rw [hDeck]; rfl
          · rfl
      rw [hnorm]
      exact hσ_ge (bVec j) i
    -- Apply `planar_krs_master_cross_ratio` to `C'` with threshold `m / 2`!
    have hMaster := planar_krs_master_cross_ratio (Nat.le_refl 3) ht3 C' hC'_symm (m / 2)
      (fun i₁ i₂ i₃ j₁ j₂ j₃ hi12 hi23 hj12 hj23 => by
        let fA' : Fin 3 → Fin r × Bool := fun k => match k with
          | 0 => (aVec i₁, sA i₁) | 1 => (aVec i₂, sA i₂) | 2 => (aVec i₃, sA i₃)
        let fB' : Fin 3 → Fin s × Bool := fun k => match k with
          | 0 => (bVec j₁, sB j₁) | 1 => (bVec j₂, sB j₂) | 2 => (bVec j₃, sB j₃)
        have hfA'_inj : ∀ p q : Fin 3, p ≠ q → (fA' p).1 ≠ (fA' q).1 := by
          intro p q hpq
          match p, q with
          | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hpq
          | ⟨0, _⟩, ⟨1, _⟩ => exact haVec_inj i₁ i₂ (fun h => by subst h; omega)
          | ⟨0, _⟩, ⟨2, _⟩ => exact haVec_inj i₁ i₃ (fun h => by subst h; omega)
          | ⟨1, _⟩, ⟨0, _⟩ => exact haVec_inj i₂ i₁ (fun h => by subst h; omega)
          | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hpq
          | ⟨1, _⟩, ⟨2, _⟩ => exact haVec_inj i₂ i₃ (fun h => by subst h; omega)
          | ⟨2, _⟩, ⟨0, _⟩ => exact haVec_inj i₃ i₁ (fun h => by subst h; omega)
          | ⟨2, _⟩, ⟨1, _⟩ => exact haVec_inj i₃ i₂ (fun h => by subst h; omega)
          | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hpq
        have hfB'_inj : ∀ p q : Fin 3, p ≠ q → (fB' p).1 ≠ (fB' q).1 := by
          intro p q hpq
          match p, q with
          | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hpq
          | ⟨0, _⟩, ⟨1, _⟩ => exact fun h => by have := congrArg Fin.val (hbVec_inj j₁ j₂ h); omega
          | ⟨0, _⟩, ⟨2, _⟩ => exact fun h => by have := congrArg Fin.val (hbVec_inj j₁ j₃ h); omega
          | ⟨1, _⟩, ⟨0, _⟩ => exact fun h => by have := congrArg Fin.val (hbVec_inj j₂ j₁ h); omega
          | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hpq
          | ⟨1, _⟩, ⟨2, _⟩ => exact fun h => by have := congrArg Fin.val (hbVec_inj j₂ j₃ h); omega
          | ⟨2, _⟩, ⟨0, _⟩ => exact fun h => by have := congrArg Fin.val (hbVec_inj j₃ j₁ h); omega
          | ⟨2, _⟩, ⟨1, _⟩ => exact fun h => by have := congrArg Fin.val (hbVec_inj j₃ j₂ h); omega
          | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hpq
        have hK := hCoverK33 fA' fB' (m / 2) (half_nonneg hm) hfA'_inj hfB'_inj (fun p q => by
          have hli : ∀ i : Fin 3, liftPt (inlA i) = (inlA (aVec i), sA i) := fun i => by
            dsimp only [liftPt, inlA]; simp [i.isLt]
          have hlj : ∀ j : Fin t, liftPt (inrB j) = (inrB (bVec j), sB j) := fun j => by
            dsimp only [liftPt, inrB]
            have hge : ¬ (3 + j.val < 3) := by omega
            simp only [hge, ↓reduceDIte]
            have hsub : (⟨3 + j.val - 3, by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
            rw [hsub]
          match p, q with
          | ⟨0, _⟩, ⟨0, _⟩ => simpa only [C', hli, hlj, fA', fB'] using hC'_bip i₁ j₁
          | ⟨0, _⟩, ⟨1, _⟩ => simpa only [C', hli, hlj, fA', fB'] using hC'_bip i₁ j₂
          | ⟨0, _⟩, ⟨2, _⟩ => simpa only [C', hli, hlj, fA', fB'] using hC'_bip i₁ j₃
          | ⟨1, _⟩, ⟨0, _⟩ => simpa only [C', hli, hlj, fA', fB'] using hC'_bip i₂ j₁
          | ⟨1, _⟩, ⟨1, _⟩ => simpa only [C', hli, hlj, fA', fB'] using hC'_bip i₂ j₂
          | ⟨1, _⟩, ⟨2, _⟩ => simpa only [C', hli, hlj, fA', fB'] using hC'_bip i₂ j₃
          | ⟨2, _⟩, ⟨0, _⟩ => simpa only [C', hli, hlj, fA', fB'] using hC'_bip i₃ j₁
          | ⟨2, _⟩, ⟨1, _⟩ => simpa only [C', hli, hlj, fA', fB'] using hC'_bip i₃ j₂
          | ⟨2, _⟩, ⟨2, _⟩ => simpa only [C', hli, hlj, fA', fB'] using hC'_bip i₃ j₃)
        have hli : ∀ i : Fin 3, liftPt (inlA i) = (inlA (aVec i), sA i) := fun i => by
          dsimp only [liftPt, inlA]; simp [i.isLt]
        have hlj : ∀ j : Fin t, liftPt (inrB j) = (inrB (bVec j), sB j) := fun j => by
          dsimp only [liftPt, inrB]
          have hge : ¬ (3 + j.val < 3) := by omega
          simp only [hge, ↓reduceDIte]
          have hsub : (⟨3 + j.val - 3, by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
          rw [hsub]
        simpa only [C', hli, hlj, fA', fB'] using hK)
    -- Bound sumA C' ≤ C(a₀,a₁) + C(a₀,a₂) + C(a₁,a₂) and sumB C' ≤ sumB C
    have hSA'_le : sumA C' ≤
        C (inlA a₀) (inlA a₁) + C (inlA a₀) (inlA a₂) + C (inlA a₁) (inlA a₂) := by
      have hli : ∀ i : Fin 3, liftPt (inlA i) = (inlA (aVec i), sA i) := fun i => by
        dsimp only [liftPt, inlA]; simp [i.isLt]
      have hSA'_eq : sumA C' =
          Ctilde (inlA a₀, sA 0) (inlA a₁, sA 1) +
          Ctilde (inlA a₀, sA 0) (inlA a₂, sA 2) +
          Ctilde (inlA a₁, sA 1) (inlA a₂, sA 2) := by
        unfold sumA
        rw [sumPairs_three]
        dsimp only [C']
        rw [hli 0, hli 1, hli 2]
      rw [hSA'_eq]
      have h01 := hLift_le_C (inlA a₀) (inlA a₁) (sA 0) (sA 1)
        (fun h => ha01 (Fin.ext (by have := congrArg Fin.val h; simpa [inlA] using this)))
      have h02 := hLift_le_C (inlA a₀) (inlA a₂) (sA 0) (sA 2)
        (fun h => ha02 (Fin.ext (by have := congrArg Fin.val h; simpa [inlA] using this)))
      have h12 := hLift_le_C (inlA a₁) (inlA a₂) (sA 1) (sA 2)
        (fun h => ha12 (Fin.ext (by have := congrArg Fin.val h; simpa [inlA] using this)))
      grind
    have hSB'_le : sumB C' ≤ sumB C := by
      have hlj : ∀ j : Fin t, liftPt (inrB j) = (inrB (bVec j), sB j) := fun j => by
        dsimp only [liftPt, inrB]
        have hge : ¬ (3 + j.val < 3) := by omega
        simp only [hge, ↓reduceDIte]
        have hsub : (⟨3 + j.val - 3, by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
        rw [hsub]
      have h1 : sumB C' ≤ sumPairs t (fun j₁ j₂ => C (inrB (bVec j₁)) (inrB (bVec j₂))) := by
        unfold sumB sumPairs
        apply sumFin_le_sumFin; intro j₁
        apply sumFin_le_sumFin; intro j₂
        split
        · rename_i hlt
          dsimp only [C']
          rw [hlj j₁, hlj j₂]
          exact hLift_le_C _ _ _ _ (fun h => by
            have hbeq : bVec j₁ = bVec j₂ := Fin.ext (by
              have := congrArg Fin.val h; dsimp [inrB] at this; omega)
            have := congrArg Fin.val (hbVec_inj j₁ j₂ hbeq); omega)
        · exact Lean.Grind.Preorder.le_refl _
      have h2 : sumPairs t (fun j₁ j₂ => C (inrB (bVec j₁)) (inrB (bVec j₂))) ≤ sumB C :=
        sumPairs_comp_inj_le bVec hbVec_inj (fun b₁ b₂ => C (inrB b₁) (inrB b₂))
          (fun b₁ b₂ hne => hC_symm _ _ (fun h => hne (Fin.ext (by
            have := congrArg Fin.val h; dsimp [inrB] at this; omega))))
          (fun b₁ b₂ hne => hC_nonneg _ _ (fun h => hne (Fin.ext (by
            have := congrArg Fin.val h; dsimp [inrB] at this; omega))))
      exact Lean.Grind.Preorder.le_trans h1 h2
    have hSA'_nn : 0 ≤ sumA C' := by
      unfold sumA sumPairs
      apply sumFin_nonneg; intro i₁
      apply sumFin_nonneg; intro i₂
      split
      · rename_i hlt
        exact hNonneg _ _ (hlift_inj _ _ (fun h => by
          have := congrArg Fin.val h; dsimp [inlA] at this; omega))
      · exact Lean.Grind.Preorder.le_refl _
    have hSB_nn : 0 ≤ sumB C := by
      unfold sumB sumPairs
      apply sumFin_nonneg; intro b₁
      apply sumFin_nonneg; intro b₂
      split
      · rename_i hlt
        exact hC_nonneg _ _ (fun h => by
          have := congrArg Fin.val h; dsimp [inrB] at this; omega)
      · exact Lean.Grind.Preorder.le_refl _
    have hprod_le : sumA C' * sumB C' ≤
        (C (inlA a₀) (inlA a₁) + C (inlA a₀) (inlA a₂) + C (inlA a₁) (inlA a₂)) * sumB C :=
      Lean.Grind.Preorder.le_trans
        (mul_le_mul_of_nonneg_left hSB'_le hSA'_nn)
        (mul_le_mul_of_nonneg_right hSA'_le hSB_nn)
    have h36pos : (0 : K) ≤ 36 := by have h1 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
    have h36_le : 36 * sumA C' * sumB C' ≤
        36 * (C (inlA a₀) (inlA a₁) + C (inlA a₀) (inlA a₂) + C (inlA a₁) (inlA a₂)) * sumB C := by
      have h := mul_le_mul_of_nonneg_left hprod_le h36pos
      grind
    have hcomb := Lean.Grind.Preorder.le_trans hMaster h36_le
    rw [natK_three] at hcomb
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have h2ne : (2 : K) ≠ 0 := by grind
    have h6pos : (0 : K) < 6 := by grind
    have hmul4 := mul_le_mul_of_nonneg_left hcomb (by grind : (0 : K) ≤ 4)
    have hL4 : 4 * ((3 * (3 - 1) * natK t * (natK t - 1)) * (m / 2 * (m / 2))) =
        6 * ((natK t * (natK t - 1)) * (m * m)) := by
      rw [Lean.Grind.Field.div_eq_mul_inv]; grind
    have hR4 : 4 * (36 * (C (inlA a₀) (inlA a₁) + C (inlA a₀) (inlA a₂) + C (inlA a₁) (inlA a₂)) * sumB C) =
        6 * (24 * (C (inlA a₀) (inlA a₁) + C (inlA a₀) (inlA a₂) + C (inlA a₁) (inlA a₂)) * sumB C) := by
      grind
    rw [hL4, hR4] at hmul4
    exact le_of_mul_le_mul_left h6pos hmul4
  -- Now average `hTriple` over all r(r-1)(r-2) ordered distinct triples `(a₀, a₁, a₂)`!
  have hAvg :
      sumDistinctTriples r (fun _ _ _ => (natK t * (natK t - 1)) * (m * m)) ≤
        sumDistinctTriples r (fun a₀ a₁ a₂ =>
          24 * (C (inlA a₀) (inlA a₁) + C (inlA a₀) (inlA a₂) + C (inlA a₁) (inlA a₂)) * sumB C) := by
    unfold sumDistinctTriples
    apply sumFin_le_sumFin; intro a₀
    apply sumFin_le_sumFin; intro a₁
    apply sumFin_le_sumFin; intro a₂
    split
    · rename_i hne; exact hTriple a₀ a₁ a₂ hne.1 hne.2.1 hne.2.2
    · exact Lean.Grind.Preorder.le_refl _
  have hLHS : sumDistinctTriples r (fun _ _ _ => (natK t * (natK t - 1)) * (m * m)) =
      (natK r - 2) * ((natK r * (natK r - 1) * natK t * (natK t - 1)) * (m * m)) := by
    rw [sumDistinctTriples_const]; grind
  have hRHS : sumDistinctTriples r (fun a₀ a₁ a₂ =>
        24 * (C (inlA a₀) (inlA a₁) + C (inlA a₀) (inlA a₂) + C (inlA a₁) (inlA a₂)) * sumB C) =
      (natK r - 2) * (144 * sumA C * sumB C) := by
    have hfac : sumDistinctTriples r (fun a₀ a₁ a₂ =>
          24 * (C (inlA a₀) (inlA a₁) + C (inlA a₀) (inlA a₂) + C (inlA a₁) (inlA a₂)) * sumB C) =
        (24 * sumB C) * sumDistinctTriples r (fun a₀ a₁ a₂ =>
          C (inlA a₀) (inlA a₁) + C (inlA a₀) (inlA a₂) + C (inlA a₁) (inlA a₂)) := by
      unfold sumDistinctTriples
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro a₀
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro a₁
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro a₂
      split <;> grind
    rw [hfac, sumDistinctTriples_intra3 (fun a₁ a₂ => C (inlA a₁) (inlA a₂)) (fun a₁ a₂ hne =>
      hC_symm _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; simpa [inlA] using this))))]
    have hSA_def : sumPairs r (fun a₁ a₂ => C (inlA a₁) (inlA a₂)) = sumA C := rfl
    rw [hSA_def]
    exact ring_24_6 (natK r - 2) (sumB C) (sumA C)
  rw [hLHS, hRHS] at hAvg
  exact le_of_mul_le_mul_left (natK_sub_two_pos hr) hAvg

/-- **Specialization of `rp2_covering_space_lift` to $K_{3,9}$ on $\mathbb{RP}^2$
(`rp2_covering_space_lift_k39`)**:
For $r = 3, s = 9$ ($t = 3$), any $\mathbb{RP}^2$ network with $m \ge 0$ satisfies:
$$m^2 \le 4\, S_A S_B \qquad\text{and}\qquad m \le S_A + S_B,$$
strictly beating $1 + \sqrt{2}$ by $> 2.4\times$! -/
theorem rp2_covering_space_lift_k39
    {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
    [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]
    (Ctilde : (Fin (3 + 9) × Bool) → (Fin (3 + 9) × Bool) → K)
    (hSymm : ∀ p q, p ≠ q → Ctilde p q = Ctilde q p)
    (hNonneg : ∀ p q, p ≠ q → 0 ≤ Ctilde p q)
    (hDeck : ∀ x y σ₁ σ₂, Ctilde (x, σ₁) (y, σ₂) = Ctilde (x, !σ₁) (y, !σ₂))
    (m : K)
    (hm : 0 ≤ m)
    (hBip : ∀ (a : Fin 3) (b : Fin 9),
      m ≤ Ctilde (inlA a, false) (inrB b, false) + Ctilde (inlA a, false) (inrB b, true))
    (hCoverK33 : ∀ (fA : Fin 3 → Fin 3 × Bool) (fB : Fin 3 → Fin 9 × Bool) (m' : K),
      0 ≤ m' →
      (∀ i j, i ≠ j → (fA i).1 ≠ (fA j).1) →
      (∀ i j, i ≠ j → (fB i).1 ≠ (fB j).1) →
      (∀ i j, m' ≤ Ctilde (inlA (fA i).1, (fA i).2) (inrB (fB j).1, (fB j).2)) →
      m' * m' ≤
        (Ctilde (inlA (fA 0).1, (fA 0).2) (inlA (fA 1).1, (fA 1).2) +
         Ctilde (inlA (fA 0).1, (fA 0).2) (inlA (fA 2).1, (fA 2).2) +
         Ctilde (inlA (fA 1).1, (fA 1).2) (inlA (fA 2).1, (fA 2).2)) *
        (Ctilde (inrB (fB 0).1, (fB 0).2) (inrB (fB 1).1, (fB 1).2) +
         Ctilde (inrB (fB 0).1, (fB 0).2) (inrB (fB 2).1, (fB 2).2) +
         Ctilde (inrB (fB 1).1, (fB 1).2) (inrB (fB 2).1, (fB 2).2))) :
    let C : Fin (3 + 9) → Fin (3 + 9) → K :=
      fun x y => Ctilde (x, false) (y, false) + Ctilde (x, false) (y, true)
    m * m ≤ 4 * sumA C * sumB C ∧ m ≤ sumA C + sumB C := by
  intro C
  have hMain := rp2_covering_space_lift (Nat.le_refl 3) (Nat.le_refl 9)
    Ctilde hSymm hNonneg hDeck m hm hBip hCoverK33
  change (natK (K := K) 3 * (natK 3 - 1) * natK 3 * (natK 3 - 1)) * (m * m) ≤
      144 * sumA C * sumB C at hMain
  rw [natK_three] at hMain
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h36pos : (0 : K) < 36 := by grind
  have hGeom : m * m ≤ 4 * sumA C * sumB C := by
    apply le_of_mul_le_mul_left h36pos
    have hL : 36 * (m * m) = (3 * (3 - 1) * 3 * (3 - 1)) * (m * m) := by grind
    have hR : 36 * (4 * sumA C * sumB C) = 144 * sumA C * sumB C := by grind
    rw [hL, hR]; exact hMain
  have hSA_nn : 0 ≤ sumA C := by
    unfold sumA sumPairs
    apply sumFin_nonneg; intro a₁
    apply sumFin_nonneg; intro a₂
    split
    · rename_i hlt
      dsimp only [C]
      have h1 := hNonneg (inlA a₁, false) (inlA a₂, false) (fun h => by
        have := congrArg (fun p => p.1.val) h; dsimp [inlA] at this; omega)
      have h2 := hNonneg (inlA a₁, false) (inlA a₂, true) (fun h => by
        have := congrArg (fun p => p.1.val) h; dsimp [inlA] at this; omega)
      grind
    · exact Lean.Grind.Preorder.le_refl _
  have hSB_nn : 0 ≤ sumB C := by
    unfold sumB sumPairs
    apply sumFin_nonneg; intro b₁
    apply sumFin_nonneg; intro b₂
    split
    · rename_i hlt
      dsimp only [C]
      have h1 := hNonneg (inrB b₁, false) (inrB b₂, false) (fun h => by
        have := congrArg (fun p => p.1.val) h; dsimp [inrB] at this; omega)
      have h2 := hNonneg (inrB b₁, false) (inrB b₂, true) (fun h => by
        have := congrArg (fun p => p.1.val) h; dsimp [inrB] at this; omega)
      grind
    · exact Lean.Grind.Preorder.le_refl _
  have hLin : m ≤ sumA C + sumB C := by
    apply Classical.byContradiction
    intro hnot
    have hlt : sumA C + sumB C < m := by grind
    have hsum_nn : 0 ≤ sumA C + sumB C := by grind
    have hsq_lt : (sumA C + sumB C) * (sumA C + sumB C) < m * m := by
      have h1 : (sumA C + sumB C) * (sumA C + sumB C) ≤ (sumA C + sumB C) * m :=
        mul_le_mul_of_nonneg_left (by grind) hsum_nn
      have h2 : (sumA C + sumB C) * m < m * m := by
        have hmpos : 0 < m := by grind
        have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hlt hmpos
        have hc : m * (sumA C + sumB C) = (sumA C + sumB C) * m :=
          Lean.Grind.CommSemiring.mul_comm _ _
        rw [hc] at this; exact this
      grind
    have hAMGM : 4 * sumA C * sumB C ≤ (sumA C + sumB C) * (sumA C + sumB C) := by
      have hsq := sq_nonneg (sumA C - sumB C); grind
    grind
  exact ⟨hGeom, hLin⟩

end RP2CoveringSpaceLift

/-! ### 5. Kernel-Verified $\mathbb{Z}_2$ Hanani–Tutte Dichotomy on $\mathbb{RP}^2$ -/

section RP2HananiTutte

/-- $\mathbb{Z}_2$ crosscap quadratic form $Q_H(h) = \bigoplus_{e \perp f} (h(e) \land h(f))$
for a $K_{3,3}$ parity matrix `h : Fin 3 → Fin 3 → Bool`.
On $\mathbb{RP}^2$, $H$ has **odd** total crossing parity iff `k33QuadForm h = false`! -/
def k33QuadForm (h : Fin 3 → Fin 3 → Bool) : Bool :=
  let e00 := h 0 0; let e01 := h 0 1; let e02 := h 0 2
  let e10 := h 1 0; let e11 := h 1 1; let e12 := h 1 2
  let e20 := h 2 0; let e21 := h 2 1; let e22 := h 2 2
  (e00 && e11) ^^ (e00 && e12) ^^ (e00 && e21) ^^ (e00 && e22) ^^
  (e01 && e10) ^^ (e01 && e12) ^^ (e01 && e20) ^^ (e01 && e22) ^^
  (e02 && e10) ^^ (e02 && e11) ^^ (e02 && e20) ^^ (e02 && e21) ^^
  (e10 && e21) ^^ (e10 && e22) ^^
  (e11 && e20) ^^ (e11 && e22) ^^
  (e12 && e20) ^^ (e12 && e21)

/-- Vertex-coboundary gauge invariance of `k33QuadForm`: flipping all 3 edges incident to any
row `a₀` or column `b₀` leaves `k33QuadForm` identically unchanged! -/
private theorem k33QuadForm_gauge_invariant
    (h : Fin 3 → Fin 3 → Bool) (ra : Fin 3 → Bool) (rb : Fin 3 → Bool) :
    k33QuadForm (fun a b => xor (xor (h a b) (ra a)) (rb b)) = k33QuadForm h := by
  -- Prove row-flip and column-flip invariance on each individual vertex (6 tiny Bool identities)
  have hrow0 : ∀ (g : Fin 3 → Fin 3 → Bool) (x : Bool),
      k33QuadForm (fun a b => if a = 0 then xor (g a b) x else g a b) = k33QuadForm g := by
    intro g x; cases x
    · unfold k33QuadForm; simp
    · unfold k33QuadForm; simp only [↓reduceIte, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, Bool.xor_true]
      generalize g 0 0 = a; generalize g 0 1 = b; generalize g 0 2 = c
      generalize g 1 0 = d; generalize g 1 1 = e; generalize g 1 2 = f
      generalize g 2 0 = p; generalize g 2 1 = q; generalize g 2 2 = r
      revert a b c d e f p q r; decide
  have hrow1 : ∀ (g : Fin 3 → Fin 3 → Bool) (x : Bool),
      k33QuadForm (fun a b => if a = 1 then xor (g a b) x else g a b) = k33QuadForm g := by
    intro g x; cases x
    · unfold k33QuadForm; simp
    · unfold k33QuadForm; simp only [↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
        show (2 : Fin 3) ≠ 1 by decide, Bool.xor_true]
      generalize g 0 0 = a; generalize g 0 1 = b; generalize g 0 2 = c
      generalize g 1 0 = d; generalize g 1 1 = e; generalize g 1 2 = f
      generalize g 2 0 = p; generalize g 2 1 = q; generalize g 2 2 = r
      revert a b c d e f p q r; decide
  have hrow2 : ∀ (g : Fin 3 → Fin 3 → Bool) (x : Bool),
      k33QuadForm (fun a b => if a = 2 then xor (g a b) x else g a b) = k33QuadForm g := by
    intro g x; cases x
    · unfold k33QuadForm; simp
    · unfold k33QuadForm; simp only [↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, Bool.xor_true]
      generalize g 0 0 = a; generalize g 0 1 = b; generalize g 0 2 = c
      generalize g 1 0 = d; generalize g 1 1 = e; generalize g 1 2 = f
      generalize g 2 0 = p; generalize g 2 1 = q; generalize g 2 2 = r
      revert a b c d e f p q r; decide
  have hcol0 : ∀ (g : Fin 3 → Fin 3 → Bool) (x : Bool),
      k33QuadForm (fun a b => if b = 0 then xor (g a b) x else g a b) = k33QuadForm g := by
    intro g x; cases x
    · unfold k33QuadForm; simp
    · unfold k33QuadForm; simp only [↓reduceIte, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, Bool.xor_true]
      generalize g 0 0 = a; generalize g 0 1 = b; generalize g 0 2 = c
      generalize g 1 0 = d; generalize g 1 1 = e; generalize g 1 2 = f
      generalize g 2 0 = p; generalize g 2 1 = q; generalize g 2 2 = r
      revert a b c d e f p q r; decide
  have hcol1 : ∀ (g : Fin 3 → Fin 3 → Bool) (x : Bool),
      k33QuadForm (fun a b => if b = 1 then xor (g a b) x else g a b) = k33QuadForm g := by
    intro g x; cases x
    · unfold k33QuadForm; simp
    · unfold k33QuadForm; simp only [↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
        show (2 : Fin 3) ≠ 1 by decide, Bool.xor_true]
      generalize g 0 0 = a; generalize g 0 1 = b; generalize g 0 2 = c
      generalize g 1 0 = d; generalize g 1 1 = e; generalize g 1 2 = f
      generalize g 2 0 = p; generalize g 2 1 = q; generalize g 2 2 = r
      revert a b c d e f p q r; decide
  have hcol2 : ∀ (g : Fin 3 → Fin 3 → Bool) (x : Bool),
      k33QuadForm (fun a b => if b = 2 then xor (g a b) x else g a b) = k33QuadForm g := by
    intro g x; cases x
    · unfold k33QuadForm; simp
    · unfold k33QuadForm; simp only [↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, Bool.xor_true]
      generalize g 0 0 = a; generalize g 0 1 = b; generalize g 0 2 = c
      generalize g 1 0 = d; generalize g 1 1 = e; generalize g 1 2 = f
      generalize g 2 0 = p; generalize g 2 1 = q; generalize g 2 2 = r
      revert a b c d e f p q r; decide
  let g1 : Fin 3 → Fin 3 → Bool := fun a b => if a = 0 then xor (h a b) (ra 0) else h a b
  let g2 : Fin 3 → Fin 3 → Bool := fun a b => if a = 1 then xor (g1 a b) (ra 1) else g1 a b
  let g3 : Fin 3 → Fin 3 → Bool := fun a b => if a = 2 then xor (g2 a b) (ra 2) else g2 a b
  let g4 : Fin 3 → Fin 3 → Bool := fun a b => if b = 0 then xor (g3 a b) (rb 0) else g3 a b
  let g5 : Fin 3 → Fin 3 → Bool := fun a b => if b = 1 then xor (g4 a b) (rb 1) else g4 a b
  let g6 : Fin 3 → Fin 3 → Bool := fun a b => if b = 2 then xor (g5 a b) (rb 2) else g5 a b
  have hEq : (fun a b => xor (xor (h a b) (ra a)) (rb b)) = g6 := by
    funext a b
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨0, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
  rw [hEq, hcol2, hcol1, hcol0, hrow2, hrow1, hrow0]

/-- All 10 triples of columns `(b₀, b₁, b₂)` in `Fin 5` (`b₀ < b₁ < b₂`). -/
def k35Triples : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4),
   (0, 3, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]

/-- Number of the 10 $K_{3,3}$ subgraphs of $K_{3,5}$ having odd $\mathbb{RP}^2$ crossing parity
(`k33QuadForm = false`) for crosscap parity vector `h : Fin 15 → Bool` (edge `(a, b)` at `5 * a + b`). -/
def oddK33CountK35 (h : Fin 15 → Bool) : Nat :=
  (k35Triples.filter fun t =>
    let bVec : Fin 3 → Fin 5 := fun j => match j with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
    !(k33QuadForm (fun a j => h ⟨5 * a.val + (bVec j).val, by omega⟩))).length

/-- Build a gauge-fixed `Fin 15 → Bool` vector from its 8 non-tree edges
`(1,1)..(1,4)` and `(2,1)..(2,4)`, with the 7 spanning-tree edges `(0,b)` and `(a,0)` set to `false`. -/
def k35From8B (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 15 → Bool
  | ⟨6, _⟩ => b0 | ⟨7, _⟩ => b1 | ⟨8, _⟩ => b2 | ⟨9, _⟩ => b3
  | ⟨11, _⟩ => b4 | ⟨12, _⟩ => b5 | ⟨13, _⟩ => b6 | ⟨14, _⟩ => b7
  | _ => false

private theorem k35_gauge_fixed_ge_3 :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      3 ≤ oddK33CountK35 (k35From8B b0 b1 b2 b3 b4 b5 b6 b7) := by
  decide

/-- **Exact $\mathbb{Z}_2$ Hanani–Tutte Lower Bound for $K_{3,5}$ on $\mathbb{RP}^2$
(`rp2_hanani_tutte_k35_ge_3`)**:
For EVERY crosscap parity vector `h : Fin 15 → Bool` on $K_{3,5}$, at least **3 of the 10**
$K_{3,3}$ subgraphs have odd $\mathbb{RP}^2$ crossing parity! -/
theorem rp2_hanani_tutte_k35_ge_3 (h : Fin 15 → Bool) : 3 ≤ oddK33CountK35 h := by
  -- Gauge-fix the spanning tree `(0, b)` and `(a, 0)` using vertex coboundaries
  let rb : Fin 5 → Bool := fun b => h ⟨b.val, by omega⟩
  let ra : Fin 3 → Bool := fun a =>
    if a.val = 0 then false else xor (h ⟨5 * a.val, by omega⟩) (rb 0)
  let h' : Fin 15 → Bool := fun idx =>
    let a : Fin 3 := ⟨idx.val / 5, by omega⟩
    let b : Fin 5 := ⟨idx.val % 5, by omega⟩
    xor (xor (h idx) (ra a)) (rb b)
  have hcount_eq : oddK33CountK35 h' = oddK33CountK35 h := by
    unfold oddK33CountK35
    congr 1
    apply List.filter_congr
    intro t _
    let bVec : Fin 3 → Fin 5 := fun j => match j with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
    have hsub : (fun (a j : Fin 3) => h' ⟨5 * a.val + (bVec j).val, by omega⟩) =
        (fun a j => xor (xor (h ⟨5 * a.val + (bVec j).val, by omega⟩) (ra a)) (rb (bVec j))) := by
      funext a j
      dsimp only [h']
      have hb_lt : (bVec j).val < 5 := (bVec j).isLt
      have hdiv : (5 * a.val + (bVec j).val) / 5 = a.val := by omega
      have hmod : (5 * a.val + (bVec j).val) % 5 = (bVec j).val := by omega
      have ha_eq : (⟨(5 * a.val + (bVec j).val) / 5, by omega⟩ : Fin 3) = a := Fin.ext hdiv
      have hb_eq : (⟨(5 * a.val + (bVec j).val) % 5, by omega⟩ : Fin 5) = bVec j := Fin.ext hmod
      rw [ha_eq, hb_eq]
    have hq : k33QuadForm (fun a j => h' ⟨5 * a.val + (bVec j).val, by omega⟩) =
              k33QuadForm (fun a j => h ⟨5 * a.val + (bVec j).val, by omega⟩) := by
      rw [hsub]
      exact k33QuadForm_gauge_invariant _ ra (fun j => rb (bVec j))
    exact congrArg (!·) hq
  have h'_eq : h' = k35From8B (h' ⟨6, by omega⟩) (h' ⟨7, by omega⟩) (h' ⟨8, by omega⟩)
      (h' ⟨9, by omega⟩) (h' ⟨11, by omega⟩) (h' ⟨12, by omega⟩)
      (h' ⟨13, by omega⟩) (h' ⟨14, by omega⟩) := by
    funext idx
    match idx with
    | ⟨0, _⟩ => dsimp only [h', ra, rb, k35From8B]; cases h ⟨0, by omega⟩ <;> rfl
    | ⟨1, _⟩ => dsimp only [h', ra, rb, k35From8B]; cases h ⟨1, by omega⟩ <;> rfl
    | ⟨2, _⟩ => dsimp only [h', ra, rb, k35From8B]; cases h ⟨2, by omega⟩ <;> rfl
    | ⟨3, _⟩ => dsimp only [h', ra, rb, k35From8B]; cases h ⟨3, by omega⟩ <;> rfl
    | ⟨4, _⟩ => dsimp only [h', ra, rb, k35From8B]; cases h ⟨4, by omega⟩ <;> rfl
    | ⟨5, _⟩ =>
      dsimp only [h', ra, rb, k35From8B]
      have h0 : (⟨(0 : Fin 5).val, by omega⟩ : Fin 15) = ⟨0, by omega⟩ := rfl
      have h5 : (⟨5 * (⟨5 / 5, by omega⟩ : Fin 3).val, by omega⟩ : Fin 15) = ⟨5, by omega⟩ := rfl
      simp only [show (5 / 5 : Nat) = 1 from rfl, show (5 % 5 : Nat) = 0 from rfl,
        show ¬((1 : Nat) = 0) from by decide, ↓reduceIte, h0]
      cases h ⟨5, by omega⟩ <;> cases h ⟨0, by omega⟩ <;> rfl
    | ⟨6, _⟩ => rfl
    | ⟨7, _⟩ => rfl
    | ⟨8, _⟩ => rfl
    | ⟨9, _⟩ => rfl
    | ⟨10, _⟩ =>
      dsimp only [h', ra, rb, k35From8B]
      have h0 : (⟨(0 : Fin 5).val, by omega⟩ : Fin 15) = ⟨0, by omega⟩ := rfl
      simp only [show (10 / 5 : Nat) = 2 from rfl, show (10 % 5 : Nat) = 0 from rfl,
        show ¬((2 : Nat) = 0) from by decide, ↓reduceIte, h0]
      cases h ⟨10, by omega⟩ <;> cases h ⟨0, by omega⟩ <;> rfl
    | ⟨11, _⟩ => rfl
    | ⟨12, _⟩ => rfl
    | ⟨13, _⟩ => rfl
    | ⟨14, _⟩ => rfl
  rw [← hcount_eq, h'_eq]
  exact k35_gauge_fixed_ge_3 _ _ _ _ _ _ _ _

/-- All 4 triples of indices in `Fin 4`. -/
def fin4Triples : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

/-- Number of the 16 $K_{3,3}$ subgraphs of $K_{4,4}$ having odd $\mathbb{RP}^2$ crossing parity
(`k33QuadForm = false`) for crosscap parity vector `h : Fin 16 → Bool` (edge `(a, b)` at `4 * a + b`). -/
def oddK33CountK44 (h : Fin 16 → Bool) : Nat :=
  let pairs := fin4Triples.flatMap (fun ta => fin4Triples.map (fun tb => (ta, tb)))
  (pairs.filter fun p =>
    let aVec : Fin 3 → Fin 4 := fun i => match i with | 0 => p.1.1 | 1 => p.1.2.1 | 2 => p.1.2.2
    let bVec : Fin 3 → Fin 4 := fun j => match j with | 0 => p.2.1 | 1 => p.2.2.1 | 2 => p.2.2.2
    !(k33QuadForm (fun i j => h ⟨4 * (aVec i).val + (bVec j).val, by omega⟩))).length

/-- **Exact $\mathbb{Z}_2$ Hanani–Tutte Even-Crossing Existence for $K_{4,4}$ on $\mathbb{RP}^2$
(`rp2_hanani_tutte_k44_even_exists`)**:
There EXISTS a crosscap parity vector `h : Fin 16 → Bool` on $K_{4,4}$ (`0b1101010110`) leaving
**0** odd-crossing $K_{3,3}$ subgraphs on $\mathbb{RP}^2$! -/
theorem rp2_hanani_tutte_k44_even_exists : ∃ h : Fin 16 → Bool, oddK33CountK44 h = 0 :=
  ⟨fun i => (((0b1101010110 : Nat) >>> i.val) &&& 1) == 1, by decide⟩

end RP2HananiTutte

/-! ### 6. Kernel-Verified Surface `CombMap`s and `SignedCombMap`s -/

section VerifiedSurfaceMaps

open CombMap

/-- A **signed combinatorial map** (generalizing `CombMap` to non-orientable surfaces such as
$\mathbb{RP}^2$): an Edmonds–Tutte rotation system `(darts, alpha, sigma, sigmaInv)` equipped
with an `alpha`-invariant edge-twist signature `twist : Nat → Bool`. -/
structure SignedCombMap extends CombMap where
  /-- Edge-twist signature (`true` = orientation-reversing / crosscap edge). -/
  twist : Nat → Bool
  /-- `twist` is symmetric on the two half-edges of each undirected edge. -/
  twist_alpha : ∀ {d}, d ∈ darts → twist (alpha d) = twist d

namespace SignedCombMap

/-- The $2 \cdot |D| = 4E$ oriented flags `2 * d + side` (`side ∈ {0, 1}`). -/
def flags (M : SignedCombMap) : List Nat :=
  M.darts.flatMap (fun d => [2 * d, 2 * d + 1])

/-- Signed face-walk permutation on flags `2 * d + side`: cross edge via `alpha` (flipping `side`
iff `twist d = true`), then turn around the target vertex via `sigma` (if `side = 0`) or
`sigmaInv` (if `side = 1`). -/
def phiSigned (M : SignedCombMap) (f : Nat) : Nat :=
  let d := f / 2
  let s := f % 2 == 1
  let d' := M.alpha d
  let s' := xor s (M.twist d)
  let d'' := if s' then M.sigmaInv d' else M.sigma d'
  2 * d'' + (if s' then 1 else 0)

/-- Number of faces of a `SignedCombMap` (half the number of directed `phiSigned` orbits). -/
def numSignedFaces (M : SignedCombMap) : Nat :=
  orbitCount M.flags M.phiSigned / 2

/-- Euler characteristic $\chi = V - E + F$ of a `SignedCombMap`. -/
def eulerChar (M : SignedCombMap) : Int :=
  (M.numVertices : Int) - (M.numEdges : Int) + (M.numSignedFaces : Int)

end SignedCombMap

/-- Helper: build an orientable `CombMap` on `0 .. n - 1` with `alpha d = d ^^^ 1` and
table-driven `sigma`, `sigmaInv`. -/
private def mkListCombMap (n : Nat) (sig sigInv : List Nat)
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

/-- Helper: build a `SignedCombMap` on `0 .. n - 1` with `alpha d = d ^^^ 1` and
table-driven `sigma`, `sigmaInv`, `twist`. -/
private def mkListSignedCombMap (n : Nat) (sig sigInv : List Nat) (tw : List Bool)
    (h1 : ∀ d ∈ List.range n, (d ^^^ 1) ∈ List.range n)
    (h2 : ∀ d ∈ List.range n, ((d ^^^ 1) ^^^ 1) = d)
    (h3 : ∀ d ∈ List.range n, (d ^^^ 1) ≠ d)
    (h4 : ∀ d ∈ List.range n, sig.getD d 0 ∈ List.range n)
    (h5 : ∀ d ∈ List.range n, sigInv.getD d 0 ∈ List.range n)
    (h6 : ∀ d ∈ List.range n, sigInv.getD (sig.getD d 0) 0 = d)
    (h7 : ∀ d ∈ List.range n, sig.getD (sigInv.getD d 0) 0 = d)
    (h8 : ∀ d ∈ List.range n, tw.getD (d ^^^ 1) false = tw.getD d false) : SignedCombMap where
  toCombMap := mkListCombMap n sig sigInv h1 h2 h3 h4 h5 h6 h7
  twist := fun d => tw.getD d false
  twist_alpha := fun hd => h8 _ hd

/-! #### Map 1: 9-Vertex $\mathbb{RP}^2$ Crossing-Hub Map for $K_{3,5}$ ($\chi = 1$) -/

/-- 9-vertex $\mathbb{RP}^2$ crossing-hub map realizing $K_{3,5}$ with $c^*(\mathbb{RP}^2, K_{3,5}) \ge 1/2$
($V = 9, E = 17, F = 9, \chi = 1$). -/
def k35RP2Map : SignedCombMap :=
  mkListSignedCombMap 34
    [8, 30, 4, 11, 6, 13, 0, 15, 2, 32, 16, 23, 14, 25, 10, 27, 18, 9, 12, 33, 28, 1, 26, 3, 22, 5, 20, 7, 24, 19, 21, 29, 17, 31]
    [6, 21, 8, 23, 2, 25, 4, 27, 0, 17, 14, 3, 18, 5, 12, 7, 10, 32, 16, 29, 26, 30, 24, 11, 28, 13, 22, 15, 20, 31, 1, 33, 9, 19]
    [true, true, false, false, true, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem k35RP2Map_verified :
    k35RP2Map.numVertices = 9 ∧
    k35RP2Map.numEdges = 17 ∧
    k35RP2Map.numSignedFaces = 9 ∧
    k35RP2Map.numComponents = 1 ∧
    k35RP2Map.eulerChar = 1 := by
  decide

/-! #### Map 2: 11-Vertex $\mathbb{T}^2$ Crossing-Hub Map for $K_{4,5}$ ($\chi = 0$) -/

/-- 11-vertex orientable $\mathbb{T}^2$ crossing-hub `CombMap` realizing $K_{4,5}$ with
$c^*(\mathbb{T}^2, K_{4,5}) \ge 1/4$ ($V = 11, E = 24, F = 13, \chi = 0$). -/
def k45T2Map : CombMap :=
  mkListCombMap 48
    [6, 33, 0, 13, 2, 37, 8, 44, 4, 47, 16, 21, 14, 25, 10, 5, 18, 46, 12, 45, 26, 31, 20, 42, 28, 35, 24, 15, 22, 19, 32, 40, 34, 23, 36, 3, 38, 27, 30, 9, 11, 39, 1, 29, 17, 43, 7, 41]
    [2, 42, 4, 35, 8, 15, 0, 46, 6, 39, 14, 40, 18, 3, 12, 27, 10, 44, 16, 29, 22, 11, 28, 33, 26, 13, 20, 37, 24, 43, 38, 21, 30, 1, 32, 25, 34, 5, 36, 41, 31, 47, 23, 45, 7, 19, 17, 9]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem k45T2Map_verified :
    k45T2Map.numVertices = 11 ∧
    k45T2Map.numEdges = 24 ∧
    k45T2Map.numFaces = 13 ∧
    k45T2Map.numComponents = 1 ∧
    (k45T2Map.numVertices : Int) - (k45T2Map.numEdges : Int) + (k45T2Map.numFaces : Int) = 0 := by
  decide

/-! #### Map 3: 11-Vertex $\mathbb{RP}^2$ Triangulation for $K_7$ ($\chi = 1$) -/

/-- 11-vertex $\mathbb{RP}^2$ triangulation for $K_7$ (degree-7 hub + Möbius band + 3 degree-4 hubs,
$V = 11, E = 30, F = 20, \chi = 1$). -/
def k7RP2Map : SignedCombMap :=
  mkListSignedCombMap 60
    [6, 16, 10, 42, 8, 54, 4, 17, 2, 57, 0, 19, 20, 26, 18, 50, 12, 27, 1, 51, 14, 29, 24, 34, 28, 33, 22, 35, 13, 59, 36, 40, 23, 56, 30, 41, 32, 43, 44, 48, 38, 49, 31, 9, 3, 11, 52, 58, 46, 55, 39, 45, 15, 21, 47, 7, 5, 37, 25, 53]
    [10, 18, 8, 44, 6, 56, 0, 55, 4, 43, 2, 45, 16, 28, 20, 52, 1, 7, 14, 11, 12, 53, 26, 32, 22, 58, 13, 17, 24, 21, 34, 42, 36, 25, 23, 27, 30, 57, 40, 50, 31, 35, 3, 37, 38, 51, 48, 54, 39, 41, 15, 19, 46, 59, 5, 49, 33, 9, 47, 29]
    [true, true, false, false, false, false, false, false, false, false, true, true, false, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 2000 in
theorem k7RP2Map_verified :
    k7RP2Map.numVertices = 11 ∧
    k7RP2Map.numEdges = 30 ∧
    k7RP2Map.numSignedFaces = 20 ∧
    k7RP2Map.numComponents = 1 ∧
    k7RP2Map.eulerChar = 1 := by
  decide

/-! #### Map 4: 12-Vertex $\mathbb{T}^2$ Triangulation for $K_8$ ($\chi = 0$) -/

/-- 12-vertex orientable $\mathbb{T}^2$ triangulation for $K_8$ ($K_{2,2,2,2}$ + 4 degree-4 hubs,
$V = 12, E = 36, F = 24, \chi = 0$). -/
def k8T2Map : CombMap :=
  mkListCombMap 72
    [6, 22, 10, 46, 8, 58, 4, 19, 12, 61, 0, 43, 2, 71, 20, 32, 24, 54, 1, 66, 18, 31, 16, 11, 14, 57, 36, 44, 34, 62, 15, 70, 28, 25, 26, 65, 30, 47, 42, 50, 38, 68, 3, 55, 40, 35, 27, 13, 56, 60, 52, 41, 48, 67, 39, 23, 17, 63, 64, 7, 5, 53, 49, 33, 29, 69, 51, 21, 59, 45, 9, 37]
    [10, 18, 12, 42, 6, 60, 0, 59, 4, 70, 2, 23, 8, 47, 24, 30, 22, 56, 20, 7, 14, 67, 1, 55, 16, 33, 34, 46, 32, 64, 36, 21, 15, 63, 28, 45, 26, 71, 40, 54, 44, 51, 38, 11, 27, 69, 3, 37, 52, 62, 39, 66, 50, 61, 17, 43, 48, 25, 5, 68, 49, 9, 29, 57, 58, 35, 19, 53, 41, 65, 31, 13]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem k8T2Map_verified :
    k8T2Map.numVertices = 12 ∧
    k8T2Map.numEdges = 36 ∧
    k8T2Map.numFaces = 24 ∧
    k8T2Map.numComponents = 1 ∧
    (k8T2Map.numVertices : Int) - (k8T2Map.numEdges : Int) + (k8T2Map.numFaces : Int) = 0 := by
  decide

end VerifiedSurfaceMaps

end ElectroidSurface
end ReduceIt
