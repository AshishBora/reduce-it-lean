/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ReduceIt.FeynmanGirth5

/-!
# The 3D Legendre–Kirchhoff Invariant `Λ_p(G)` (Zero-Dependency Lean 4)

Formalizes and machine-checks the core algebraic theorems from `OPEN-CONJ48-FINAL`
with zero external dependencies beyond `ReduceIt.FeynmanGirth5`:

1. **Finite-Field & Legendre-Symbol Infrastructure (Pure Lean 4):**
   - Prime arithmetic (`IsPrime`, `IsOddPrime`, Bézout, Euclid's lemma, modular inverse,
     Fermat's little theorem, Lagrange polynomial root bound, power-sum vanishing mod `p`).
   - Legendre symbol `chi p a` via Euler's criterion, multiplicativity, linear character
     vanishing, quadratic character sum mod `p`, and quadratic solution counting
     `#{ (a₁, a₂) : a₁ + a₂ ≡ Q, a₁ * a₂ ≡ P } = 1 + chi p (Q² - 4P)`.
2. **Kirchhoff Polynomial `Ψ_H(α)`, Legendre Sum `S_p(G, v)`, & Invariant `Λ_p(G, v)`:**
   - Spanning-tree polynomial `kirchhoffPoly` on edge-indexed multigraphs `EGraph`
     with canonical conversion from `MGraph`.
3. **Universal Divisibility by `p` (`p_dvd_legendreSum`, `p_dvd_legendre_sum`):**
   - For every odd prime `p` and every multigraph `H` with `|E(H)| ≥ 1`, `p ∣ S_p(H)`
     via Euler's criterion and power-sum vanishing.
4. **Exact Closed Form on `K₃⁽³⁾` (`legendre_sum_K3_triple`, `lambda_K3_triple`):**
   - For every odd prime `p`, `S_p(K₃⁽³⁾, 2) = p * (p - 1) * chi p (-1)` and
     `Λ_p(K₃⁽³⁾, 2) = 1`.
5. **Algebraic Local `YY-Δ` Invariance Mod `p²` (`local_yyDelta_sum_mod_p2`,
   `yyDelta_legendre_sum_mod_p2`):**
   - For every odd prime `p` and every `(G₀, Gᵤ, G_w, G_z, G₁₁₁) ∈ ℤ⁵`,
     `∑ χ(Ψ_Y) ≡ (-1)^((p+1)/2) ∑ χ(Ψ_Δ) (mod p²)` via the exact `Y-Δ` involution
     on the interior and exact boundary cancellation mod `p²`, lifted to graph-level
     `attachYY` vs `attachDelta`.
6. **Small-Vertex Classification & Exact `p = 3` Separation:**
   - `G4_unique_2K4`: unique 4-vertex 6-regular loopless multigraph with `max m ≤ 2` is `2K₄`.
   - `legendre_sum_G5_K4_p3` (`Λ₃(G₅^(K₄)) = 1`) vs `legendre_sum_G5_M8_p3`
     (`S₃(G₅^(M₈), 0) = -210`, `Λ₃(G₅^(M₈)) = 2`).
-/

namespace ReduceIt.FeynmanLegendre

open ReduceIt.FeynmanDeltaYY
open ReduceIt.FeynmanDeltaYY.MGraph
open ReduceIt.FeynmanGirth5

/-! ## Section 1: Pure Lean 4 Prime Arithmetic, Power Sums, & Legendre Symbol -/

theorem int_mul_pow (a b : Int) (k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
    ac_rfl

theorem int_eq_zero_of_dvd_of_lt {p : Nat} (hp : 0 < p) {x : Int}
    (hdvd : (p : Int) ∣ x) (hlo : -(p : Int) < x) (hhi : x < (p : Int)) : x = 0 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk0 : k = 0 := by
    by_cases hkp : 1 ≤ k
    · have : (p : Int) * 1 ≤ (p : Int) * k := Int.mul_le_mul_of_nonneg_left hkp (by omega)
      omega
    · by_cases hkn : k ≤ -1
      · have : (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hkn (by omega)
        omega
      · omega
  rw [hk0, Int.mul_zero]

theorem list_range_succ_eq_cons (k : Nat) :
    List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
  induction k with
  | zero => rfl
  | succ m ihm =>
    rw [List.range_succ (n := m + 1)]
    conv => rhs; rw [List.range_succ (n := m), List.map_append]
    rw [← List.cons_append, ← ihm]
    rfl

theorem list_nodup_length_le_of_subset {α : Type u} [DecidableEq α]
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd
    have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => ha_not (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd_as hsub'
    have her := List.length_erase_of_mem ha_mem
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha_mem
    simp only [List.length_cons]
    omega

/-- Sum of an integer-valued function over a list. -/
def sumZ {α : Type u} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => f x + sumZ xs f

@[simp] theorem sumZ_nil {α : Type u} (f : α → Int) : sumZ ([] : List α) f = 0 := rfl

@[simp] theorem sumZ_cons {α : Type u} (x : α) (xs : List α) (f : α → Int) :
    sumZ (x :: xs) f = f x + sumZ xs f := rfl

theorem sumZ_append {α : Type u} (l₁ l₂ : List α) (f : α → Int) :
    sumZ (l₁ ++ l₂) f = sumZ l₁ f + sumZ l₂ f := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

theorem sumZ_congr {α : Type u} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumZ l f = sumZ l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumZ_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumZ_add {α : Type u} (l : List α) (f g : α → Int) :
    sumZ l (fun x => f x + g x) = sumZ l f + sumZ l g := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [sumZ_cons, ih]; omega

theorem sumZ_sub {α : Type u} (l : List α) (f g : α → Int) :
    sumZ l (fun x => f x - g x) = sumZ l f - sumZ l g := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [sumZ_cons, ih]; omega

theorem sumZ_neg {α : Type u} (l : List α) (f : α → Int) :
    sumZ l (fun x => -f x) = -sumZ l f := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [sumZ_cons, ih]; omega

theorem sumZ_mul_left {α : Type u} (l : List α) (c : Int) (f : α → Int) :
    sumZ l (fun x => c * f x) = c * sumZ l f := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [sumZ_cons, ih, Int.mul_add]

theorem sumZ_mul_right {α : Type u} (l : List α) (f : α → Int) (c : Int) :
    sumZ l (fun x => f x * c) = sumZ l f * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [sumZ_cons, ih, Int.add_mul]

theorem sumZ_const {α : Type u} (l : List α) (c : Int) :
    sumZ l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [sumZ_cons, List.length_cons, ih]
    have hcoe : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hcoe, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumZ_zero {α : Type u} (l : List α) : sumZ l (fun _ => 0) = 0 := by
  rw [sumZ_const]; simp

theorem sumZ_swap {α β : Type u} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    sumZ l₁ (fun a => sumZ l₂ (fun b => f a b)) =
    sumZ l₂ (fun b => sumZ l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp [sumZ_zero]
  | cons x xs ih => simp only [sumZ_cons, ih, sumZ_add]

theorem sumZ_filter_add_not {α : Type u} (l : List α) (p : α → Bool) (f : α → Int) :
    sumZ (l.filter p) f + sumZ (l.filter (fun x => !p x)) f = sumZ l f := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, sumZ_cons]
    cases hpx : p x <;> simp [sumZ_cons] <;> omega

theorem sumZ_ite_eq_filter {α : Type u} (l : List α) (p : α → Bool) (f : α → Int) :
    sumZ l (fun x => if p x then f x else 0) = sumZ (l.filter p) f := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [sumZ_cons, List.filter_cons]
    cases hpx : p x <;> simp [ih]

theorem sumZ_eq_of_bij {α β : Type u} [DecidableEq α] [DecidableEq β]
    {l₁ : List α} {l₂ : List β} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (g : α → β) (ginv : β → α)
    (hg_mem : ∀ a ∈ l₁, g a ∈ l₂) (hginv_mem : ∀ b ∈ l₂, ginv b ∈ l₁)
    (hleft : ∀ a ∈ l₁, ginv (g a) = a) (hright : ∀ b ∈ l₂, g (ginv b) = b)
    (f : β → Int) :
    sumZ l₁ (fun a => f (g a)) = sumZ l₂ f := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := hginv_mem b (List.mem_cons_self ..)
      simp at this
  | cons a as ih =>
    have hnd_a : a ∉ as ∧ as.Nodup := List.nodup_cons.mp hnd₁
    have hga_mem : g a ∈ l₂ := hg_mem a (List.mem_cons_self ..)
    have hsplit : ∀ (m : List β) (x : β), x ∈ m → m.Nodup →
        sumZ m f = f x + sumZ (m.erase x) f := by
      intro m x hx hm
      induction m with
      | nil => simp at hx
      | cons y ys ihm =>
        have hnd_y := List.nodup_cons.mp hm
        by_cases hxy : y = x
        · subst hxy; simp [List.erase_cons_head]
        · have hx' : x ∈ ys := by
            cases List.mem_cons.mp hx with
            | inl h => exact absurd h.symm hxy
            | inr h => exact h
          have hbeq : (y == x) = false := beq_false_of_ne hxy
          rw [List.erase_cons, hbeq]
          simp only [Bool.false_eq_true, ↓reduceIte, sumZ_cons]
          rw [ihm hx' hnd_y.2]
          omega
    rw [sumZ_cons, hsplit l₂ (g a) hga_mem hnd₂]
    congr 1
    apply ih hnd_a.2 (hnd₂.erase (g a))
    · intro x hx
      have hgx : g x ∈ l₂ := hg_mem x (List.mem_cons_of_mem a hx)
      have hne : g x ≠ g a := by
        intro heq
        have h1 := hleft x (List.mem_cons_of_mem a hx)
        have h2 := hleft a (List.mem_cons_self ..)
        rw [heq] at h1
        exact hnd_a.1 (h1.symm.trans h2 ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr hgx
    · intro y hy
      have hy_l2 : y ∈ l₂ := List.mem_of_mem_erase hy
      have hy_ne : y ≠ g a := ((mem_erase_of_nodup hnd₂).mp hy).1
      have hgy : ginv y ∈ a :: as := hginv_mem y hy_l2
      cases List.mem_cons.mp hgy with
      | inl h =>
        have hr := hright y hy_l2
        rw [h] at hr
        exact absurd hr.symm hy_ne
      | inr h => exact h
    · intro x hx; exact hleft x (List.mem_cons_of_mem a hx)
    · intro y hy; exact hright y (List.mem_of_mem_erase hy)

theorem sumZ_mod_congr {α : Type u} {l : List α} {m : Int} {f g : α → Int}
    (h : ∀ x ∈ l, f x % m = g x % m) :
    sumZ l f % m = sumZ l g % m := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumZ_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [Int.add_emod, hx, hxs, ← Int.add_emod]

theorem sumZ_dvd {α : Type u} {l : List α} {m : Int} {f : α → Int}
    (h : ∀ x ∈ l, m ∣ f x) : m ∣ sumZ l f := by
  induction l with
  | nil => exact Int.dvd_zero m
  | cons x xs ih =>
    simp only [sumZ_cons]
    exact Int.dvd_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- Sum over `{0, 1, ..., n - 1}`. -/
def sumRange (n : Nat) (f : Nat → Int) : Int :=
  sumZ (List.range n) f

/-- Sum over `{1, ..., n - 1}`. -/
def sumRangeNZ (n : Nat) (f : Nat → Int) : Int :=
  sumZ ((List.range n).filter (fun x => x != 0)) f

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := sumZ_zero _

theorem range_filter_eq_zero {n : Nat} (hn : 0 < n) :
    (List.range n).filter (fun x => x == 0) = [0] := by
  cases n with
  | zero => omega
  | succ k =>
    rw [list_range_succ_eq_cons k]
    simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte]
    have hnil : (List.map (· + 1) (List.range k)).filter (fun x => x == 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      simp
    rw [hnil]

theorem sumRange_eq_zero_add_nz {n : Nat} (hn : 0 < n) (f : Nat → Int) :
    sumRange n f = f 0 + sumRangeNZ n f := by
  unfold sumRange sumRangeNZ
  have hpart := sumZ_filter_add_not (List.range n) (fun x => x == 0) f
  have h1 : (List.range n).filter (fun x => !(x == 0)) =
      (List.range n).filter (fun x => x != 0) := by
    rfl
  rw [range_filter_eq_zero hn, h1, sumZ_cons, sumZ_nil, Int.add_zero] at hpart
  exact hpart.symm

/-! ### Prime Numbers, Bézout's Identity, Modular Inverse, & Fermat's Little Theorem -/

/-- Primality predicate on `Nat` (zero external dependencies). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Odd prime predicate (`p ≥ 3`, prime, `p % 2 = 1`). -/
def IsOddPrime (p : Nat) : Prop :=
  IsPrime p ∧ p % 2 = 1

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by have := hp.1; omega
theorem IsOddPrime.ge3 {p : Nat} (hp : IsOddPrime p) : 3 ≤ p := by have := hp.1.1; have := hp.2; omega
theorem IsOddPrime.pos {p : Nat} (hp : IsOddPrime p) : 0 < p := hp.1.pos

/-- Extended Euclidean algorithm returning `(x, y)` such that `a * x + b * y = Nat.gcd a b`. -/
def bezout (a b : Nat) : Int × Int :=
  if b = 0 then
    (1, 0)
  else
    let (x, y) := bezout b (a % b)
    (y, x - (a / b : Int) * y)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero (by assumption))

theorem bezout_spec (a b : Nat) :
    (a : Int) * (bezout a b).1 + (b : Int) * (bezout a b).2 = (Nat.gcd a b : Int) := by
  unfold bezout
  split
  · rename_i hb
    subst hb
    simp
  · rename_i hb
    have ih := bezout_spec b (a % b)
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
    rw [hgcd]
    have hdiv_nat : b * (a / b) + a % b = a := Nat.div_add_mod a b
    have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
      have : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := congrArg Int.ofNat hdiv_nat
      rw [Int.natCast_add, Int.natCast_mul] at this
      exact this.symm
    have hdiv_int : ((a : Int) / (b : Int)) = ((a / b : Nat) : Int) := rfl
    dsimp only
    rw [hdiv_int]
    have h1 : (a : Int) * (bezout b (a % b)).2 + (b : Int) * ((bezout b (a % b)).1 - ((a / b : Nat) : Int) * (bezout b (a % b)).2) =
        (b : Int) * (bezout b (a % b)).1 + ((a : Int) - (b : Int) * ((a / b : Nat) : Int)) * (bezout b (a % b)).2 := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc (b : Int)]
      omega
    have h2 : (a : Int) - (b : Int) * ((a / b : Nat) : Int) = ((a % b : Nat) : Int) := by omega
    rw [h1, h2]
    exact ih
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero (by assumption))

theorem IsPrime.gcd_eq_one {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    Nat.gcd a p = 1 := by
  have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 _ hd with h1 | hp_eq
  · exact h1
  · exfalso
    have hpa : p ∣ a := hp_eq ▸ Nat.gcd_dvd_left a p
    exact ha (Nat.mod_eq_zero_of_dvd hpa)

/-- Euclid's lemma for `Nat`. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : a % p = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
  · right
    have hgcd := hp.gcd_eq_one ha
    have hbez := bezout_spec a p
    rw [hgcd] at hbez
    obtain ⟨k, hk⟩ := h
    have hab : (b : Int) * (a : Int) = (p : Int) * (k : Int) := by
      have : b * a = p * k := by rw [Nat.mul_comm, hk]
      have hcoe := congrArg Int.ofNat this
      simpa [Int.natCast_mul] using hcoe
    have hmul : (b : Int) = (p : Int) * ((k : Int) * (bezout a p).1 + (b : Int) * (bezout a p).2) := by
      have h1 : (b : Int) = (b : Int) * ((a : Int) * (bezout a p).1 + (p : Int) * (bezout a p).2) := by
        rw [hbez]; simp
      rw [Int.mul_add, ← Int.mul_assoc, hab] at h1
      rw [Int.mul_add, ← Int.mul_assoc (p : Int) (k : Int),
        ← Int.mul_assoc (p : Int) (b : Int), Int.mul_comm (p : Int) (b : Int),
        Int.mul_assoc (b : Int) (p : Int)]
      exact h1
    have hdvd : (p : Int) ∣ (b : Int) := ⟨_, hmul⟩
    exact Int.ofNat_dvd.mp hdvd

/-- Euclid's lemma for `Int`. -/
theorem IsPrime.dvd_mul_int {p : Nat} (hp : IsPrime p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases hp.dvd_mul hnat with ha | hb
  · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hb)

theorem IsPrime.mul_mod_ne_zero {p : Nat} (hp : IsPrime p) {a b : Int}
    (ha : a % (p : Int) ≠ 0) (hb : b % (p : Int) ≠ 0) :
    (a * b) % (p : Int) ≠ 0 := by
  intro h
  have hd : (p : Int) ∣ a * b := Int.dvd_of_emod_eq_zero h
  rcases hp.dvd_mul_int hd with hda | hdb
  · exact ha (Int.emod_eq_zero_of_dvd hda)
  · exact hb (Int.emod_eq_zero_of_dvd hdb)

/-- Canonical representative in `{0, ..., p - 1}` of `a : Int`. -/
def modNat (p : Nat) (a : Int) : Nat := (a % (p : Int)).toNat

theorem modNat_lt {p : Nat} (hp : 0 < p) (a : Int) : modNat p a < p := by
  unfold modNat
  have hnn : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hlt : a % (p : Int) < (p : Int) := Int.emod_lt_of_pos a (by omega)
  omega

theorem modNat_coe {p : Nat} (hp : 0 < p) (a : Int) :
    (modNat p a : Int) = a % (p : Int) := by
  unfold modNat
  exact Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))

/-- Modular inverse of `a : Int` modulo `p`, in `{0, ..., p - 1}`. -/
def invMod (p : Nat) (a : Int) : Nat :=
  modNat p (bezout (modNat p a) p).1

theorem invMod_lt {p : Nat} (hp : 0 < p) (a : Int) : invMod p a < p :=
  modNat_lt hp _

theorem mul_invMod_mod {p : Nat} (hp : IsPrime p) {a : Int} (ha : a % (p : Int) ≠ 0) :
    (a * (invMod p a : Int)) % (p : Int) = 1 % (p : Int) := by
  have hp_pos : 0 < p := hp.pos
  have ha_nat : modNat p a % p ≠ 0 := by
    have hlt := modNat_lt hp_pos a
    rw [Nat.mod_eq_of_lt hlt]
    intro h0
    have hcoe := modNat_coe hp_pos a
    rw [h0] at hcoe
    exact ha hcoe.symm
  have hgcd := hp.gcd_eq_one ha_nat
  have hbez := bezout_spec (modNat p a) p
  rw [hgcd] at hbez
  have h1 : (a * (invMod p a : Int)) % (p : Int) =
      ((modNat p a : Int) * (bezout (modNat p a) p).1) % (p : Int) := by
    unfold invMod
    rw [Int.mul_emod, modNat_coe hp_pos (bezout (modNat p a) p).1, Int.emod_emod,
      ← modNat_coe hp_pos a]
    have h2 : ((modNat p a : Int) * (bezout (modNat p a) p).1) % (p : Int) =
        ((modNat p a : Int) % (p : Int) * ((bezout (modNat p a) p).1 % (p : Int))) % (p : Int) :=
      Int.mul_emod _ _ _
    rw [h2, modNat_coe hp_pos a, Int.emod_emod, ← modNat_coe hp_pos a]
  rw [h1]
  have h2 : (modNat p a : Int) * (bezout (modNat p a) p).1 =
      1 + (p : Int) * (-(bezout (modNat p a) p).2) := by
    rw [Int.mul_neg]; omega
  rw [h2, Int.add_mul_emod_self_left]

theorem invMod_ne_zero {p : Nat} (hp : IsPrime p) {a : Int} (ha : a % (p : Int) ≠ 0) :
    invMod p a ≠ 0 := by
  intro h0
  have hmul := mul_invMod_mod hp ha
  rw [h0] at hmul
  have hp2 := hp.1
  have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  simp [h1] at hmul

/-- Bijection on `List.range p`: `x ↦ (a * x + b) % p` for `a % p ≠ 0`. -/
theorem sumRange_affine {p : Nat} (hp : IsPrime p) {a : Int} (ha : a % (p : Int) ≠ 0)
    (b : Int) (f : Int → Int) (hf : ∀ x y : Int, x % (p : Int) = y % (p : Int) → f x = f y) :
    sumRange p (fun x => f (a * (x : Int) + b)) = sumRange p (fun x => f (x : Int)) := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.1
  let g : Nat → Nat := fun x => modNat p (a * (x : Int) + b)
  let ginv : Nat → Nat := fun y => modNat p ((invMod p a : Int) * ((y : Int) - b))
  have hcongr : sumRange p (fun x => f (a * (x : Int) + b)) =
      sumRange p (fun x => f (g x : Int)) := by
    apply sumZ_congr
    intro x _
    apply hf
    rw [modNat_coe hp_pos, Int.emod_emod]
  rw [hcongr]
  unfold sumRange
  exact sumZ_eq_of_bij List.nodup_range List.nodup_range g ginv
    (fun x _ => List.mem_range.mpr (modNat_lt hp_pos _))
    (fun y _ => List.mem_range.mpr (modNat_lt hp_pos _))
    (fun x hx => by
      have hxlt : x < p := List.mem_range.mp hx
      have hmul := mul_invMod_mod hp ha
      have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1] at hmul
      have hmod : ((invMod p a : Int) * ((g x : Int) - b)) % (p : Int) = (x : Int) := by
        have hg : (g x : Int) = (a * (x : Int) + b) % (p : Int) := modNat_coe hp_pos _
        rw [hg]
        have hsub : ((a * (x : Int) + b) % (p : Int) - b) % (p : Int) = (a * (x : Int)) % (p : Int) := by
          rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
          have : a * (x : Int) + b - b = a * (x : Int) := by omega
          rw [this]
        rw [Int.mul_emod, hsub, ← Int.mul_emod]
        have hassoc : (invMod p a : Int) * (a * (x : Int)) = (a * (invMod p a : Int)) * (x : Int) := by
          rw [← Int.mul_assoc, Int.mul_comm (invMod p a : Int) a]
        rw [hassoc, Int.mul_emod, hmul, Int.one_mul, Int.emod_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hcoe : (ginv (g x) : Int) = (x : Int) := by
        change (modNat p ((invMod p a : Int) * ((g x : Int) - b)) : Int) = (x : Int)
        rw [modNat_coe hp_pos, hmod]
      omega)
    (fun y hy => by
      have hylt : y < p := List.mem_range.mp hy
      have hmul := mul_invMod_mod hp ha
      have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1] at hmul
      have hmod : (a * (ginv y : Int) + b) % (p : Int) = (y : Int) := by
        have hgi : (ginv y : Int) = ((invMod p a : Int) * ((y : Int) - b)) % (p : Int) := modNat_coe hp_pos _
        rw [Int.add_emod, Int.mul_emod, hgi, Int.emod_emod, ← Int.mul_emod]
        have hassoc : a * ((invMod p a : Int) * ((y : Int) - b)) = (a * (invMod p a : Int)) * ((y : Int) - b) := by
          rw [← Int.mul_assoc]
        rw [hassoc, Int.mul_emod, hmul, Int.one_mul, Int.emod_emod, ← Int.add_emod]
        have : (y : Int) - b + b = (y : Int) := by omega
        rw [this]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hcoe : (g (ginv y) : Int) = (y : Int) := by
        change (modNat p (a * (ginv y : Int) + b) : Int) = (y : Int)
        rw [modNat_coe hp_pos, hmod]
      omega)
    (fun x => f (x : Int))

/-- Bijection on `{1, ..., p - 1}`: `x ↦ (a * x) % p` for `a % p ≠ 0`. -/
theorem sumRangeNZ_mul {p : Nat} (hp : IsPrime p) {a : Int} (ha : a % (p : Int) ≠ 0)
    (f : Int → Int) (hf : ∀ x y : Int, x % (p : Int) = y % (p : Int) → f x = f y) :
    sumRangeNZ p (fun x => f (a * (x : Int))) = sumRangeNZ p (fun x => f (x : Int)) := by
  have hfull := sumRange_affine hp ha 0 f hf
  have hp_pos : 0 < p := hp.pos
  rw [sumRange_eq_zero_add_nz hp_pos, sumRange_eq_zero_add_nz hp_pos] at hfull
  have h0 : f (a * (0 : Nat) + 0) = f (0 : Nat) := by apply hf; simp
  have hcongr : sumRangeNZ p (fun x => f (a * (x : Int) + 0)) =
      sumRangeNZ p (fun x => f (a * (x : Int))) := by
    apply sumZ_congr; intro x _; simp
  rw [h0, hcongr] at hfull
  omega

/-- Product of an integer-valued function over a list. -/
def prodZ {α : Type u} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 1
  | x :: xs => f x * prodZ xs f

@[simp] theorem prodZ_nil {α : Type u} (f : α → Int) : prodZ ([] : List α) f = 1 := rfl
@[simp] theorem prodZ_cons {α : Type u} (x : α) (xs : List α) (f : α → Int) :
    prodZ (x :: xs) f = f x * prodZ xs f := rfl

theorem prodZ_congr {α : Type u} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : prodZ l f = prodZ l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [prodZ_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem prodZ_mul {α : Type u} (l : List α) (f g : α → Int) :
    prodZ l (fun x => f x * g x) = prodZ l f * prodZ l g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [prodZ_cons, ih]
    ac_rfl

theorem prodZ_const {α : Type u} (l : List α) (c : Int) :
    prodZ l (fun _ => c) = c ^ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [prodZ_cons, List.length_cons, ih, Int.pow_succ, Int.mul_comm]

theorem prodZ_mod_congr {α : Type u} {l : List α} {m : Int} {f g : α → Int}
    (h : ∀ x ∈ l, f x % m = g x % m) :
    prodZ l f % m = prodZ l g % m := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [prodZ_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [Int.mul_emod, hx, hxs, ← Int.mul_emod]

theorem prodZ_eq_of_bij {α β : Type u} [DecidableEq α] [DecidableEq β]
    {l₁ : List α} {l₂ : List β} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (g : α → β) (ginv : β → α)
    (hg_mem : ∀ a ∈ l₁, g a ∈ l₂) (hginv_mem : ∀ b ∈ l₂, ginv b ∈ l₁)
    (hleft : ∀ a ∈ l₁, ginv (g a) = a) (hright : ∀ b ∈ l₂, g (ginv b) = b)
    (f : β → Int) :
    prodZ l₁ (fun a => f (g a)) = prodZ l₂ f := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := hginv_mem b (List.mem_cons_self ..)
      simp at this
  | cons a as ih =>
    have hnd_a := List.nodup_cons.mp hnd₁
    have hga_mem : g a ∈ l₂ := hg_mem a (List.mem_cons_self ..)
    have hsplit : ∀ (m : List β) (x : β), x ∈ m → m.Nodup →
        prodZ m f = f x * prodZ (m.erase x) f := by
      intro m x hx hm
      induction m with
      | nil => simp at hx
      | cons y ys ihm =>
        have hnd_y := List.nodup_cons.mp hm
        by_cases hxy : y = x
        · subst hxy; simp [List.erase_cons_head]
        · have hx' : x ∈ ys := by
            cases List.mem_cons.mp hx with
            | inl h => exact absurd h.symm hxy
            | inr h => exact h
          have hbeq : (y == x) = false := beq_false_of_ne hxy
          rw [List.erase_cons, hbeq]
          simp only [Bool.false_eq_true, ↓reduceIte, prodZ_cons]
          rw [ihm hx' hnd_y.2, ← Int.mul_assoc, Int.mul_comm (f y) (f x), Int.mul_assoc]
    rw [prodZ_cons, hsplit l₂ (g a) hga_mem hnd₂]
    congr 1
    apply ih hnd_a.2 (hnd₂.erase (g a))
    · intro x hx
      have hgx : g x ∈ l₂ := hg_mem x (List.mem_cons_of_mem a hx)
      have hne : g x ≠ g a := by
        intro heq
        have h1 := hleft x (List.mem_cons_of_mem a hx)
        have h2 := hleft a (List.mem_cons_self ..)
        rw [heq] at h1
        exact hnd_a.1 (h1.symm.trans h2 ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr hgx
    · intro y hy
      have hy_l2 : y ∈ l₂ := List.mem_of_mem_erase hy
      have hy_ne : y ≠ g a := ((mem_erase_of_nodup hnd₂).mp hy).1
      have hgy : ginv y ∈ a :: as := hginv_mem y hy_l2
      cases List.mem_cons.mp hgy with
      | inl h =>
        have hr := hright y hy_l2
        rw [h] at hr
        exact absurd hr.symm hy_ne
      | inr h => exact h
    · intro x hx; exact hleft x (List.mem_cons_of_mem a hx)
    · intro y hy; exact hright y (List.mem_of_mem_erase hy)

/-- Length of `(List.range p).filter (· != 0)` is `p - 1` for `p ≥ 1`. -/
theorem length_rangeNZ {p : Nat} (hp : 0 < p) :
    ((List.range p).filter (fun x => x != 0)).length = p - 1 := by
  have hsum := length_filter_add_length_filter_not (List.range p) (fun x => x == 0)
  have h1 : (List.range p).filter (fun x => !(x == 0)) =
      (List.range p).filter (fun x => x != 0) := by
    rfl
  rw [range_filter_eq_zero hp, h1, List.length_singleton, List.length_range] at hsum
  omega

/-- Fermat's Little Theorem: `a^(p - 1) ≡ 1 (mod p)` for `a % p ≠ 0`. -/
theorem fermat_little {p : Nat} (hp : IsPrime p) {a : Int} (ha : a % (p : Int) ≠ 0) :
    (a ^ (p - 1)) % (p : Int) = 1 := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.1
  let L := (List.range p).filter (fun x => x != 0)
  have hnd : L.Nodup := List.nodup_range.filter _
  let g : Nat → Nat := fun x => modNat p (a * (x : Int))
  let ginv : Nat → Nat := fun y => modNat p ((invMod p a : Int) * (y : Int))
  have hmul := mul_invMod_mod hp ha
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1mod] at hmul
  have hbij : prodZ L (fun x => (g x : Int)) = prodZ L (fun x => (x : Int)) := by
    exact prodZ_eq_of_bij hnd hnd g ginv
      (fun x hx => by
        rw [List.mem_filter] at hx
        have hxlt : x < p := List.mem_range.mp hx.1
        have hxne : x ≠ 0 := by simpa [bne] using hx.2
        rw [List.mem_filter]
        refine ⟨List.mem_range.mpr (modNat_lt hp_pos _), ?_⟩
        have hnz : (a * (x : Int)) % (p : Int) ≠ 0 :=
          hp.mul_mod_ne_zero ha (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
        have hne0 : g x ≠ 0 := by
          intro h0
          have hcoe : (g x : Int) = (a * (x : Int)) % (p : Int) := modNat_coe hp_pos _
          rw [h0] at hcoe
          exact hnz hcoe.symm
        simpa [bne] using hne0)
      (fun y hy => by
        rw [List.mem_filter] at hy
        have hylt : y < p := List.mem_range.mp hy.1
        have hyne : y ≠ 0 := by simpa [bne] using hy.2
        rw [List.mem_filter]
        refine ⟨List.mem_range.mpr (modNat_lt hp_pos _), ?_⟩
        have hinv_nz : (invMod p a : Int) % (p : Int) ≠ 0 := by
          have hlt := invMod_lt hp_pos a
          have hne := invMod_ne_zero hp ha
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        have hnz : ((invMod p a : Int) * (y : Int)) % (p : Int) ≠ 0 :=
          hp.mul_mod_ne_zero hinv_nz (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
        have hne0 : ginv y ≠ 0 := by
          intro h0
          have hcoe : (ginv y : Int) = ((invMod p a : Int) * (y : Int)) % (p : Int) := modNat_coe hp_pos _
          rw [h0] at hcoe
          exact hnz hcoe.symm
        simpa [bne] using hne0)
      (fun x hx => by
        rw [List.mem_filter] at hx
        have hxlt : x < p := List.mem_range.mp hx.1
        have hcoe : (ginv (g x) : Int) = (x : Int) := by
          change (modNat p ((invMod p a : Int) * (g x : Int)) : Int) = (x : Int)
          rw [modNat_coe hp_pos]
          have hg : (g x : Int) = (a * (x : Int)) % (p : Int) := modNat_coe hp_pos _
          rw [Int.mul_emod, hg, Int.emod_emod, ← Int.mul_emod]
          have hassoc : (invMod p a : Int) * (a * (x : Int)) = (a * (invMod p a : Int)) * (x : Int) := by
            rw [← Int.mul_assoc, Int.mul_comm (invMod p a : Int) a]
          rw [hassoc, Int.mul_emod, hmul, Int.one_mul, Int.emod_emod]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        omega)
      (fun y hy => by
        rw [List.mem_filter] at hy
        have hylt : y < p := List.mem_range.mp hy.1
        have hcoe : (g (ginv y) : Int) = (y : Int) := by
          change (modNat p (a * (ginv y : Int)) : Int) = (y : Int)
          rw [modNat_coe hp_pos]
          have hgi : (ginv y : Int) = ((invMod p a : Int) * (y : Int)) % (p : Int) := modNat_coe hp_pos _
          rw [Int.mul_emod, hgi, Int.emod_emod, ← Int.mul_emod]
          have hassoc : a * ((invMod p a : Int) * (y : Int)) = (a * (invMod p a : Int)) * (y : Int) := by
            rw [← Int.mul_assoc]
          rw [hassoc, Int.mul_emod, hmul, Int.one_mul, Int.emod_emod]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        omega)
      (fun x => (x : Int))
  have hmod_prod : prodZ L (fun x => a * (x : Int)) % (p : Int) =
      prodZ L (fun x => (x : Int)) % (p : Int) := by
    rw [← hbij]
    apply prodZ_mod_congr
    intro x _
    rw [modNat_coe hp_pos, Int.emod_emod]
  rw [prodZ_mul, prodZ_const, length_rangeNZ hp_pos] at hmod_prod
  have hP_nz : prodZ L (fun x => (x : Int)) % (p : Int) ≠ 0 := by
    have haux : ∀ (m : List Nat), (∀ x ∈ m, (x : Int) % (p : Int) ≠ 0) →
        prodZ m (fun x => (x : Int)) % (p : Int) ≠ 0 := by
      intro m hm
      induction m with
      | nil => simp [h1mod]
      | cons y ys ih =>
        simp only [prodZ_cons]
        exact hp.mul_mod_ne_zero (hm y (List.mem_cons_self ..))
          (ih (fun z hz => hm z (List.mem_cons_of_mem y hz)))
    apply haux
    intro x hx
    rw [List.mem_filter] at hx
    have hxlt : x < p := List.mem_range.mp hx.1
    have hxne : x ≠ 0 := by simpa [bne] using hx.2
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hdvd : (p : Int) ∣ (a ^ (p - 1) - 1) * prodZ L (fun x => (x : Int)) := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_mul, Int.one_mul, Int.sub_emod, hmod_prod]
    simp
  rcases hp.dvd_mul_int hdvd with h1 | h2
  · have hzero := Int.emod_eq_zero_of_dvd h1
    rw [Int.sub_emod, h1mod] at hzero
    have hnn : 0 ≤ (a ^ (p - 1)) % (p : Int) := Int.emod_nonneg _ (by omega)
    have hlt : (a ^ (p - 1)) % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ (by omega)
    have hdiff : ((a ^ (p - 1)) % (p : Int) - 1) = 0 :=
      int_eq_zero_of_dvd_of_lt hp_pos (Int.dvd_of_emod_eq_zero hzero) (by omega) (by omega)
    omega
  · exact absurd (Int.emod_eq_zero_of_dvd h2) hP_nz

/-! ### Polynomial Evaluation, Lagrange Root Bound, & Power Sums Mod `p` -/

/-- Evaluate a polynomial `cs = [c₀, c₁, ..., c_d]` at `x : Int`. -/
def evalPoly (cs : List Int) (x : Int) : Int :=
  match cs with
  | [] => 0
  | c :: rest => c + x * evalPoly rest x

/-- Synthetic division of `cs` by `(x - r)`. -/
def divLinear (cs : List Int) (r : Int) : List Int × Int :=
  match cs with
  | [] => ([], 0)
  | c :: rest =>
    let (q, rem) := divLinear rest r
    (rem :: q, c + r * rem)

theorem divLinear_spec (cs : List Int) (r x : Int) :
    evalPoly cs x = (x - r) * evalPoly (divLinear cs r).1 x + (divLinear cs r).2 := by
  induction cs with
  | nil => simp [evalPoly, divLinear]
  | cons c rest ih =>
    simp only [evalPoly, divLinear]
    rw [ih]
    have h1 : x * ((x - r) * evalPoly (divLinear rest r).1 x + (divLinear rest r).2) =
        x * (x - r) * evalPoly (divLinear rest r).1 x + x * (divLinear rest r).2 := by
      rw [Int.mul_add, Int.mul_assoc]
    have h2 : (x - r) * ((divLinear rest r).2 + x * evalPoly (divLinear rest r).1 x) =
        (x - r) * (divLinear rest r).2 + (x - r) * x * evalPoly (divLinear rest r).1 x := by
      rw [Int.mul_add, Int.mul_assoc]
    have h3 : x * (x - r) = (x - r) * x := Int.mul_comm x (x - r)
    have h4 : (x - r) * (divLinear rest r).2 + r * (divLinear rest r).2 = x * (divLinear rest r).2 := by
      rw [Int.sub_mul]; omega
    rw [h1, h2, h3]
    omega

theorem divLinear_length (cs : List Int) (r : Int) :
    (divLinear cs r).1.length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [divLinear, ih]

/-- Last coefficient of a polynomial (leading coefficient). -/
def leadCoeff (cs : List Int) : Int :=
  match cs with
  | [] => 0
  | [c] => c
  | _ :: rest => leadCoeff rest

/-- Drop the last element of a list. -/
def dropLast {α : Type u} : List α → List α
  | [] => []
  | [_] => []
  | x :: xs => x :: dropLast xs

theorem divLinear_last_zero (cs : List Int) (r x : Int) :
    evalPoly (dropLast (divLinear cs r).1) x = evalPoly (divLinear cs r).1 x := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => simp [divLinear, dropLast, evalPoly]
    | cons c2 rest2 =>
      simp only [divLinear, dropLast, evalPoly] at ih ⊢
      rw [ih]

theorem dropLast_length {α : Type u} (l : List α) :
    (dropLast l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [dropLast, List.length_cons] at ih ⊢
      omega

theorem dropLast_divLinear_lead {c1 c2 : Int} {rest : List Int} (r : Int) :
    leadCoeff (dropLast (divLinear (c1 :: c2 :: rest) r).1) = leadCoeff (c1 :: c2 :: rest) := by
  induction rest generalizing c1 c2 with
  | nil => simp [divLinear, dropLast, leadCoeff]
  | cons c3 rest3 ih =>
    simp only [divLinear, dropLast, leadCoeff]
    have := ih (c1 := c2) (c2 := c3)
    simp only [divLinear, dropLast, leadCoeff] at this
    exact this

/-- **Lagrange's Root Bound:** A polynomial of degree `d` (`cs.length = d + 1`) with leading
    coefficient `≢ 0 (mod p)` has at most `d` roots in any duplicate-free list `xs` of
    residues in `{0, ..., p - 1}`. -/
theorem poly_roots_le_deg {p : Nat} (hp : IsPrime p) :
    ∀ (d : Nat) (cs : List Int) (xs : List Nat),
      cs.length = d + 1 →
      leadCoeff cs % (p : Int) ≠ 0 →
      xs.Nodup →
      (∀ x ∈ xs, x < p) →
      (xs.filter (fun (x : Nat) => decide (evalPoly cs (x : Int) % (p : Int) = 0))).length ≤ d := by
  intro d
  induction d with
  | zero =>
    intro cs xs hlen hlead _ _
    match cs with
    | [c] =>
      have hnil : xs.filter (fun (x : Nat) => decide (evalPoly [c] (x : Int) % (p : Int) = 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x _
        simp only [evalPoly, Int.mul_zero, Int.add_zero, decide_eq_true_eq]
        exact hlead
      rw [hnil]; simp
  | succ d ih =>
    intro cs xs hlen hlead hnd hlt
    match cs with
    | c1 :: c2 :: rest =>
      let roots := xs.filter (fun (x : Nat) => decide (evalPoly (c1 :: c2 :: rest) (x : Int) % (p : Int) = 0))
      match hroots : roots with
      | [] =>
        change roots.length ≤ d + 1
        rw [hroots]; exact Nat.zero_le _
      | r :: rs =>
        have hr_mem : r ∈ roots := by rw [hroots]; exact List.mem_cons_self ..
        have ⟨hr_xs, hr_eval⟩ := List.mem_filter.mp hr_mem
        have hr_zero : evalPoly (c1 :: c2 :: rest) (r : Int) % (p : Int) = 0 := of_decide_eq_true hr_eval
        let q := dropLast (divLinear (c1 :: c2 :: rest) (r : Int)).1
        have hq_len : q.length = d + 1 := by
          simp only [q, dropLast_length, divLinear_length, List.length_cons] at hlen ⊢
          omega
        have hq_lead : leadCoeff q % (p : Int) ≠ 0 := by
          rw [dropLast_divLinear_lead]; exact hlead
        have hrem : (divLinear (c1 :: c2 :: rest) (r : Int)).2 % (p : Int) = 0 := by
          have hspec := divLinear_spec (c1 :: c2 :: rest) (r : Int) (r : Int)
          simp only [Int.sub_self, Int.zero_mul, Int.zero_add] at hspec
          rw [← hspec]; exact hr_zero
        have hsub : ∀ x ∈ xs.erase r,
            evalPoly (c1 :: c2 :: rest) (x : Int) % (p : Int) = 0 →
            evalPoly q (x : Int) % (p : Int) = 0 := by
          intro x hx hxe
          have hx_ne : x ≠ r := ((mem_erase_of_nodup hnd).mp hx).1
          have hx_lt : x < p := hlt x (List.mem_of_mem_erase hx)
          have hr_lt : r < p := hlt r hr_xs
          have hspec := divLinear_spec (c1 :: c2 :: rest) (r : Int) (x : Int)
          rw [← divLinear_last_zero (c1 :: c2 :: rest) (r : Int) (x : Int)] at hspec
          have hprod0 : (((x : Int) - (r : Int)) * evalPoly q (x : Int)) % (p : Int) = 0 := by
            have : evalPoly (c1 :: c2 :: rest) (x : Int) % (p : Int) =
                (((x : Int) - (r : Int)) * evalPoly q (x : Int)) % (p : Int) := by
              rw [hspec, Int.add_emod, hrem, Int.add_zero, Int.emod_emod]
            rw [← this, hxe]
          have hxr_nz : ((x : Int) - (r : Int)) % (p : Int) ≠ 0 := by
            intro h0
            have := int_eq_zero_of_dvd_of_lt hp.pos (Int.dvd_of_emod_eq_zero h0) (by omega) (by omega)
            omega
          rcases hp.dvd_mul_int (Int.dvd_of_emod_eq_zero hprod0) with h1 | h2
          · exact absurd (Int.emod_eq_zero_of_dvd h1) hxr_nz
          · exact Int.emod_eq_zero_of_dvd h2
        have hih := ih q (xs.erase r) hq_len hq_lead (hnd.erase r)
          (fun x hx => hlt x (List.mem_of_mem_erase hx))
        have hnd_roots : roots.Nodup := hnd.filter _
        rw [hroots] at hnd_roots
        have hnd_rs : rs.Nodup := (List.nodup_cons.mp hnd_roots).2
        have hsub_list : ∀ x ∈ rs, x ∈ (xs.erase r).filter (fun (x : Nat) => decide (evalPoly q (x : Int) % (p : Int) = 0)) := by
          intro x hx
          have hxr_ne : x ≠ r := fun heq => (List.nodup_cons.mp hnd_roots).1 (heq ▸ hx)
          have hx_roots : x ∈ roots := by rw [hroots]; exact List.mem_cons_of_mem r hx
          have ⟨hx_xs, hx_ev⟩ := List.mem_filter.mp hx_roots
          have hx_er : x ∈ xs.erase r := (List.mem_erase_of_ne hxr_ne).mpr hx_xs
          exact List.mem_filter.mpr ⟨hx_er, decide_eq_true (hsub x hx_er (of_decide_eq_true hx_ev))⟩
        have hle_rs : rs.length ≤ ((xs.erase r).filter (fun (x : Nat) => decide (evalPoly q (x : Int) % (p : Int) = 0))).length :=
          list_nodup_length_le_of_subset hnd_rs hsub_list
        change roots.length ≤ d + 1
        rw [hroots, List.length_cons]
        omega

/-- Polynomial `X^k - 1` represented as `[-1, 0, ..., 0, 1]` of length `k + 1` (for `k ≥ 1`). -/
def polyXkSub1 (k : Nat) : List Int :=
  match k with
  | 0 => [0]
  | k' + 1 => (-1) :: (List.replicate k' 0 ++ [1])

theorem evalPoly_zeros_append_one (m : Nat) (x : Int) :
    evalPoly (List.replicate m 0 ++ [1]) x = x ^ m := by
  induction m with
  | zero => simp [evalPoly]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, evalPoly, Int.zero_add, ih, Int.pow_succ, Int.mul_comm]

theorem evalPoly_polyXkSub1 {k : Nat} (hk : 1 ≤ k) (x : Int) :
    evalPoly (polyXkSub1 k) x = x ^ k - 1 := by
  cases k with
  | zero => omega
  | succ k' =>
    simp only [polyXkSub1, evalPoly, evalPoly_zeros_append_one, Int.pow_succ, Int.mul_comm x (x ^ k')]
    omega

theorem polyXkSub1_length {k : Nat} (hk : 1 ≤ k) :
    (polyXkSub1 k).length = k + 1 := by
  cases k with
  | zero => omega
  | succ k' => simp [polyXkSub1]

theorem polyXkSub1_lead {k : Nat} (hk : 1 ≤ k) :
    leadCoeff (polyXkSub1 k) = 1 := by
  cases k with
  | zero => omega
  | succ k' =>
    have haux : ∀ m, leadCoeff (List.replicate m 0 ++ [1]) = 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        cases m with
        | zero => rfl
        | succ m' =>
          simp only [List.replicate_succ, List.cons_append, leadCoeff] at ih ⊢
          exact ih
    cases k' with
    | zero => rfl
    | succ k'' =>
      simp only [polyXkSub1, List.replicate_succ, List.cons_append, leadCoeff]
      exact haux (k'' + 1)

/-- For `1 ≤ k < p - 1`, there exists `g ∈ {1, ..., p - 1}` with `g^k ≢ 1 (mod p)`. -/
theorem exists_pow_ne_one {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p - 1) :
    ∃ g : Nat, 1 ≤ g ∧ g < p ∧ ((g : Int) ^ k) % (p : Int) ≠ 1 := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.1
  let L := (List.range p).filter (fun x => x != 0)
  have hnd : L.Nodup := List.nodup_range.filter _
  have hlt : ∀ x ∈ L, x < p := fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hroots := poly_roots_le_deg hp k (polyXkSub1 k) L (polyXkSub1_length hk1)
    (by rw [polyXkSub1_lead hk1, h1mod]; omega) hnd hlt
  have hlenL : L.length = p - 1 := length_rangeNZ hp_pos
  have hnot_all : ¬ ∀ x ∈ L, decide (evalPoly (polyXkSub1 k) (x : Int) % (p : Int) = 0) = true := by
    intro hall
    have hfilt : L.filter (fun (x : Nat) => decide (evalPoly (polyXkSub1 k) (x : Int) % (p : Int) = 0)) = L :=
      List.filter_eq_self.mpr hall
    rw [hfilt, hlenL] at hroots
    omega
  have hex : ∃ g ∈ L, decide (evalPoly (polyXkSub1 k) (g : Int) % (p : Int) = 0) ≠ true := by
    apply Classical.byContradiction
    intro hne
    apply hnot_all
    intro x hx
    apply Classical.byContradiction
    intro hf
    exact hne ⟨x, hx, hf⟩
  obtain ⟨g, hgL, hgne⟩ := hex
  have hglt : g < p := hlt g hgL
  have hgne0 : g ≠ 0 := by simpa [bne] using (List.mem_filter.mp hgL).2
  refine ⟨g, by omega, hglt, ?_⟩
  intro h1
  apply hgne
  rw [decide_eq_true_eq, evalPoly_polyXkSub1 hk1, Int.sub_emod, h1, h1mod]
  simp

/-- **Fundamental Power-Sum Vanishing Lemma:**
    For every prime `p` and every `k < p - 1`, `p ∣ ∑_{x=0}^{p-1} x^k`. -/
theorem sum_pow_mod_p_eq_zero {p k : Nat} (hp : IsPrime p) (hk : k < p - 1) :
    (p : Int) ∣ sumRange p (fun x => (x : Int) ^ k) := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.1
  by_cases hk0 : k = 0
  · subst hk0
    unfold sumRange
    have hconst : sumZ (List.range p) (fun x => (x : Int) ^ 0) = (p : Int) := by
      have : sumZ (List.range p) (fun x => (x : Int) ^ 0) = sumZ (List.range p) (fun _ => (1 : Int)) :=
        sumZ_congr (fun _ _ => rfl)
      rw [this, sumZ_const, List.length_range, Int.mul_one]
    rw [hconst]
    exact Int.dvd_refl _
  · obtain ⟨g, hg1, hglt, hgk_ne⟩ := exists_pow_ne_one hp (by omega) hk
    have hgnz : (g : Int) % (p : Int) ≠ 0 := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hpow_mod : ∀ (m : Nat) (x y : Int), x % (p : Int) = y % (p : Int) →
        (x ^ m) % (p : Int) = (y ^ m) % (p : Int) := by
      intro m x y hxy
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ihm, hxy, ← Int.mul_emod]
    have hshift : sumRange p (fun x => (((g : Int) * (x : Int)) ^ k) % (p : Int)) =
        sumRange p (fun x => ((x : Int) ^ k) % (p : Int)) := by
      have := sumRange_affine hp hgnz 0 (fun t => (t ^ k) % (p : Int))
        (fun x y hxy => hpow_mod k x y hxy)
      simpa using this
    have hmul_sum : (((g : Int) ^ k) * sumRange p (fun x => (x : Int) ^ k)) % (p : Int) =
        sumRange p (fun x => (x : Int) ^ k) % (p : Int) := by
      unfold sumRange
      rw [← sumZ_mul_left]
      have h1 : sumZ (List.range p) (fun x => (g : Int) ^ k * (x : Int) ^ k) % (p : Int) =
          sumZ (List.range p) (fun x => (((g : Int) * (x : Int)) ^ k) % (p : Int)) % (p : Int) := by
        apply sumZ_mod_congr
        intro x _
        rw [int_mul_pow, Int.emod_emod]
      rw [h1]
      change sumRange p (fun x => (((g : Int) * (x : Int)) ^ k) % (p : Int)) % (p : Int) = _
      rw [hshift]
      apply sumZ_mod_congr
      intro x _
      rw [Int.emod_emod]
    have hdvd : (p : Int) ∣ (((g : Int) ^ k - 1) * sumRange p (fun x => (x : Int) ^ k)) := by
      apply Int.dvd_of_emod_eq_zero
      rw [Int.sub_mul, Int.one_mul, Int.sub_emod, hmul_sum]
      simp
    have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hgk_sub : ((g : Int) ^ k - 1) % (p : Int) ≠ 0 := by
      intro h0
      rw [Int.sub_emod, h1mod] at h0
      have hnn : 0 ≤ ((g : Int) ^ k) % (p : Int) := Int.emod_nonneg _ (by omega)
      have hlt' : ((g : Int) ^ k) % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ (by omega)
      have hzero := int_eq_zero_of_dvd_of_lt hp_pos (Int.dvd_of_emod_eq_zero h0) (by omega) (by omega)
      omega
    rcases hp.dvd_mul_int hdvd with h1 | h2
    · exact absurd (Int.emod_eq_zero_of_dvd h1) hgk_sub
    · exact h2

/-- Sum of `x^(p - 1)` over `{0, ..., p - 1}` is `≡ -1 (mod p)`. -/
theorem sum_pow_pred_mod_p {p : Nat} (hp : IsPrime p) :
    (sumRange p (fun x => (x : Int) ^ (p - 1))) % (p : Int) = (-1 : Int) % (p : Int) := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.1
  rw [sumRange_eq_zero_add_nz hp_pos]
  have h0 : ((0 : Nat) : Int) ^ (p - 1) = 0 := by
    cases h : p - 1 with
    | zero => omega
    | succ m => simp [Int.zero_pow (by omega : m + 1 ≠ 0)]
  rw [h0, Int.zero_add]
  have hnz : sumRangeNZ p (fun x => (x : Int) ^ (p - 1)) % (p : Int) =
      sumRangeNZ p (fun _ => (1 : Int)) % (p : Int) := by
    apply sumZ_mod_congr
    intro x hx
    rw [List.mem_filter] at hx
    have hxlt : x < p := List.mem_range.mp hx.1
    have hxne : x ≠ 0 := by simpa [bne] using hx.2
    have hxnz : (x : Int) % (p : Int) ≠ 0 := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [fermat_little hp hxnz, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hnz]
  unfold sumRangeNZ
  rw [sumZ_const, length_rangeNZ hp_pos, Int.mul_one]
  have hsub : ((p - 1 : Nat) : Int) = (-1 : Int) + (p : Int) := by omega
  rw [hsub, Int.add_emod_right]

/-! ### Legendre Symbol `chi p a` via Euler's Criterion -/

/-- Legendre symbol `χ_p(a) ∈ {-1, 0, 1}` defined via Euler's criterion. -/
def chi (p : Nat) (a : Int) : Int :=
  let r := (modNat p a) ^ ((p - 1) / 2) % p
  if r = 0 then 0 else if r = 1 then 1 else -1

theorem chi_mod {p : Nat} (a : Int) : chi p (a % (p : Int)) = chi p a := by
  unfold chi modNat
  rw [Int.emod_emod]

theorem chi_congr {p : Nat} {a b : Int} (h : a % (p : Int) = b % (p : Int)) :
    chi p a = chi p b := by
  rw [← chi_mod a, ← chi_mod b, h]

theorem chi_zero {p : Nat} (hp : IsOddPrime p) : chi p 0 = 0 := by
  unfold chi modNat
  have hge3 := hp.ge3
  have hk : (p - 1) / 2 ≠ 0 := by omega
  simp [Nat.zero_pow (Nat.pos_of_ne_zero hk)]

theorem chi_one {p : Nat} (hp : IsOddPrime p) : chi p 1 = 1 := by
  unfold chi modNat
  have hge3 := hp.ge3
  have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]
  have h1n : (1 : Int).toNat = 1 := rfl
  rw [h1n, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  simp

theorem pow_half_mod_cases {p : Nat} (hp : IsOddPrime p) {a : Int} (ha : a % (p : Int) ≠ 0) :
    (modNat p a) ^ ((p - 1) / 2) % p = 1 ∨
    (modNat p a) ^ ((p - 1) / 2) % p = p - 1 := by
  have hge3 := hp.ge3
  have hodd := hp.2
  have hp_pos := hp.pos
  let r := (modNat p a) ^ ((p - 1) / 2) % p
  have hr_lt : r < p := Nat.mod_lt _ hp_pos
  have hsq : (r * r) % p = 1 := by
    have h1 : (r * r) % p = ((modNat p a) ^ ((p - 1) / 2) * (modNat p a) ^ ((p - 1) / 2)) % p := by
      simp only [r]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h1, ← Nat.pow_add]
    have h2 : (p - 1) / 2 + (p - 1) / 2 = p - 1 := by omega
    rw [h2]
    have hflt := fermat_little hp.1 ha
    have hcoe : ((modNat p a : Int) ^ (p - 1)) % (p : Int) = (a ^ (p - 1)) % (p : Int) := by
      have hpow : ∀ m, ((modNat p a : Int) ^ m) % (p : Int) = (a ^ m) % (p : Int) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ihm, modNat_coe hp_pos, Int.emod_emod, ← Int.mul_emod]
      exact hpow (p - 1)
    rw [hflt] at hcoe
    have hnat_pow : (modNat p a : Int) ^ (p - 1) = (((modNat p a) ^ (p - 1) : Nat) : Int) := by
      induction (p - 1) with
      | zero => rfl
      | succ m ihm => rw [Int.pow_succ, Nat.pow_succ, Int.natCast_mul, ihm]
    rw [hnat_pow] at hcoe
    omega
  have hdvd : (p : Int) ∣ ((r : Int) - 1) * ((r : Int) + 1) := by
    apply Int.dvd_of_emod_eq_zero
    have hexp : ((r : Int) - 1) * ((r : Int) + 1) = (r : Int) * (r : Int) - 1 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
    rw [hexp, Int.sub_emod]
    have h1 : ((r : Int) * (r : Int)) % (p : Int) = 1 := by
      have : ((r : Int) * (r : Int)) % (p : Int) = ((r * r % p : Nat) : Int) := by
        rw [← Int.natCast_mul]; rfl
      rw [this, hsq]; rfl
    have h1m : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1, h1m]; simp
  rcases hp.1.dvd_mul_int hdvd with h1 | h2
  · left
    have := int_eq_zero_of_dvd_of_lt hp_pos h1 (by omega) (by omega)
    omega
  · right
    have h2' : (p : Int) ∣ ((r : Int) + 1 - (p : Int)) := by
      obtain ⟨k, hk⟩ := h2
      exact ⟨k - 1, by rw [Int.mul_sub, Int.mul_one]; omega⟩
    have := int_eq_zero_of_dvd_of_lt hp_pos h2' (by omega) (by omega)
    omega

/-- Euler's criterion as a congruence: `chi p a ≡ a^((p - 1)/2) (mod p)`. -/
theorem chi_congr_pow {p : Nat} (hp : IsOddPrime p) (a : Int) :
    chi p a % (p : Int) = (a ^ ((p - 1) / 2)) % (p : Int) := by
  have hge3 := hp.ge3
  have hp_pos := hp.pos
  have hpow : ∀ m, ((modNat p a : Int) ^ m) % (p : Int) = (a ^ m) % (p : Int) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ihm, modNat_coe hp_pos, Int.emod_emod, ← Int.mul_emod]
  rw [← hpow ((p - 1) / 2)]
  have hnat_coe : ((modNat p a : Int) ^ ((p - 1) / 2)) % (p : Int) =
      (((modNat p a) ^ ((p - 1) / 2) % p : Nat) : Int) := by
    have : (modNat p a : Int) ^ ((p - 1) / 2) = (((modNat p a) ^ ((p - 1) / 2) : Nat) : Int) := by
      induction ((p - 1) / 2) with
      | zero => rfl
      | succ m ihm => rw [Int.pow_succ, Nat.pow_succ, Int.natCast_mul, ihm]
    rw [this]; omega
  rw [hnat_coe]
  by_cases ha : a % (p : Int) = 0
  · have h0 : modNat p a = 0 := by unfold modNat; rw [ha]; rfl
    rw [← chi_mod a, ha, chi_zero hp, h0]
    have hk : (p - 1) / 2 ≠ 0 := by omega
    rw [Nat.zero_pow (Nat.pos_of_ne_zero hk)]
    simp
  · unfold chi
    rcases pow_half_mod_cases hp ha with h1 | hm1
    · rw [h1]; simp [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < p)]
    · rw [hm1]
      have hne0 : p - 1 ≠ 0 := by omega
      have hne1 : p - 1 ≠ 1 := by omega
      simp only [hne0, ↓reduceIte, hne1]
      have : (-1 : Int) = (p : Int) * (-1) + ((p - 1 : Nat) : Int) := by omega
      rw [this, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)

theorem chi_eq_zero_iff {p : Nat} (hp : IsOddPrime p) (a : Int) :
    chi p a = 0 ↔ a % (p : Int) = 0 := by
  have hge3 := hp.ge3
  constructor
  · intro h
    apply Classical.byContradiction
    intro ha
    unfold chi at h
    rcases pow_half_mod_cases hp ha with h1 | hm1
    · rw [h1] at h; simp at h
    · rw [hm1] at h
      have hne0 : p - 1 ≠ 0 := by omega
      have hne1 : p - 1 ≠ 1 := by omega
      simp [hne0, hne1] at h
  · intro ha
    rw [← chi_mod a, ha, chi_zero hp]

theorem chi_values {p : Nat} (a : Int) :
    chi p a = 0 ∨ chi p a = 1 ∨ chi p a = -1 := by
  unfold chi; dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Multiplicativity of the Legendre symbol: `χ_p(a * b) = χ_p(a) * χ_p(b)`. -/
theorem chi_mul {p : Nat} (hp : IsOddPrime p) (a b : Int) :
    chi p (a * b) = chi p a * chi p b := by
  have hge3 := hp.ge3
  have hmod : chi p (a * b) % (p : Int) = (chi p a * chi p b) % (p : Int) := by
    rw [chi_congr_pow hp, int_mul_pow, Int.mul_emod, ← chi_congr_pow hp a, ← chi_congr_pow hp b, ← Int.mul_emod]
  have h1 := chi_values (p := p) (a * b)
  have h2 := chi_values (p := p) a
  have h3 := chi_values (p := p) b
  have hdvd : (p : Int) ∣ (chi p (a * b) - chi p a * chi p b) := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, hmod]; simp
  have hbound : -2 ≤ chi p (a * b) - chi p a * chi p b ∧ chi p (a * b) - chi p a * chi p b ≤ 2 := by
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;> simp [h1, h2, h3]
  have hzero := int_eq_zero_of_dvd_of_lt hp.pos hdvd (by omega) (by omega)
  omega

theorem chi_sq {p : Nat} (hp : IsOddPrime p) (a : Int) :
    chi p (a * a) = if a % (p : Int) = 0 then 0 else 1 := by
  rw [chi_mul hp]
  by_cases ha : a % (p : Int) = 0
  · rw [if_pos ha, (chi_eq_zero_iff hp a).mpr ha]; simp
  · rw [if_neg ha]
    rcases chi_values (p := p) a with h0 | h1 | hm1
    · exact absurd ((chi_eq_zero_iff hp a).mp h0) ha
    · rw [h1]; rfl
    · rw [hm1]; rfl

theorem chi_neg_one {p : Nat} (hp : IsOddPrime p) :
    chi p (-1) = (-1 : Int) ^ ((p - 1) / 2) := by
  have hge3 := hp.ge3
  have hmod := chi_congr_pow hp (-1)
  have hv := chi_values (p := p) (-1)
  have hpv : (-1 : Int) ^ ((p - 1) / 2) = 1 ∨ (-1 : Int) ^ ((p - 1) / 2) = -1 := by
    induction ((p - 1) / 2) with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Int.pow_succ]
      rcases ih with h | h <;> rw [h] <;> simp
  have hdvd : (p : Int) ∣ (chi p (-1) - (-1 : Int) ^ ((p - 1) / 2)) := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, hmod]; simp
  have hbound : -2 ≤ chi p (-1) - (-1 : Int) ^ ((p - 1) / 2) ∧
      chi p (-1) - (-1 : Int) ^ ((p - 1) / 2) ≤ 2 := by
    rcases hv with hv | hv | hv <;> rcases hpv with hpv | hpv <;> simp [hv, hpv]
  have hzero := int_eq_zero_of_dvd_of_lt hp.pos hdvd (by omega) (by omega)
  omega

theorem neg_chi_neg_one {p : Nat} (hp : IsOddPrime p) :
    -chi p (-1) = (-1 : Int) ^ ((p + 1) / 2) := by
  rw [chi_neg_one hp]
  have hodd := hp.2
  have h1 : (p + 1) / 2 = (p - 1) / 2 + 1 := by omega
  rw [h1, Int.pow_succ]
  omega

theorem chi_neg {p : Nat} (hp : IsOddPrime p) (a : Int) :
    chi p (-a) = chi p (-1) * chi p a := by
  have : -a = (-1) * a := by omega
  rw [this, chi_mul hp]

theorem chi_neg_one_sq {p : Nat} (hp : IsOddPrime p) :
    chi p (-1) * chi p (-1) = 1 := by
  rw [← chi_mul hp]; simp [chi_one hp]

/-- Existence of a quadratic non-residue `g ∈ {1, ..., p - 1}` with `chi p g = -1`. -/
theorem exists_nonresidue {p : Nat} (hp : IsOddPrime p) :
    ∃ g : Nat, 1 ≤ g ∧ g < p ∧ chi p (g : Int) = -1 := by
  have hge3 := hp.ge3
  have hk1 : 1 ≤ (p - 1) / 2 := by omega
  have hkp : (p - 1) / 2 < p - 1 := by omega
  obtain ⟨g, hg1, hglt, hne1⟩ := exists_pow_ne_one hp.1 hk1 hkp
  refine ⟨g, hg1, hglt, ?_⟩
  have hgnz : (g : Int) % (p : Int) ≠ 0 := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  rcases chi_values (p := p) (g : Int) with h0 | h1 | hm1
  · exact absurd ((chi_eq_zero_iff hp _).mp h0) hgnz
  · exfalso
    have hcon := chi_congr_pow hp (g : Int)
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega)] at hcon
    exact hne1 hcon.symm
  · exact hm1

/-- Orthogonality: `∑_{x=0}^{p-1} χ_p(x) = 0`. -/
theorem sum_chi_eq_zero {p : Nat} (hp : IsOddPrime p) :
    sumRange p (fun x => chi p (x : Int)) = 0 := by
  have hge3 := hp.ge3
  obtain ⟨g, hg1, hglt, hcg⟩ := exists_nonresidue hp
  have hgnz : (g : Int) % (p : Int) ≠ 0 := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hshift := sumRange_affine hp.1 hgnz 0 (fun t => chi p t) (fun _ _ h => chi_congr h)
  dsimp only at hshift
  have hmul : sumRange p (fun x => chi p ((g : Int) * (x : Int) + 0)) =
      -sumRange p (fun x => chi p (x : Int)) := by
    unfold sumRange
    rw [← sumZ_neg]
    apply sumZ_congr
    intro x _
    rw [Int.add_zero, chi_mul hp, hcg]
    omega
  rw [hmul] at hshift
  omega

/-- Vanishing of linear character sum: `a % p ≠ 0 → ∑_{x=0}^{p-1} χ_p(a * x + b) = 0`. -/
theorem sum_chi_linear {p : Nat} (hp : IsOddPrime p) {a : Int} (ha : a % (p : Int) ≠ 0) (b : Int) :
    sumRange p (fun x => chi p (a * (x : Int) + b)) = 0 := by
  rw [sumRange_affine hp.1 ha b (fun t => chi p t) (fun _ _ h => chi_congr h)]
  exact sum_chi_eq_zero hp

/-- Helper: `evalPoly l x = ∑_{i < l.length} l.getD i 0 * x^i`. -/
theorem evalPoly_eq_sumRange (l : List Int) (x : Int) :
    evalPoly l x = sumRange l.length (fun i => l.getD i 0 * x ^ i) := by
  induction l with
  | nil => rfl
  | cons h t iht =>
    simp only [evalPoly, List.length_cons]
    rw [iht]
    unfold sumRange
    rw [list_range_succ_eq_cons t.length, sumZ_cons]
    simp only [List.getD_cons_zero, Int.pow_zero, Int.mul_one]
    congr 1
    have hmap : ∀ (m : List Nat) (f : Nat → Int),
        sumZ (m.map (· + 1)) f = sumZ m (fun i => f (i + 1)) := by
      intro m f; induction m with
      | nil => rfl
      | cons y ys ihys => simp [sumZ_cons, ihys]
    rw [hmap, ← sumZ_mul_left]
    apply sumZ_congr
    intro i _
    simp only [List.getD_cons_succ, Int.pow_succ]
    ac_rfl

/-- **Quadratic Character Sum Mod `p`:**
    For EVERY odd prime `p` and EVERY `a, b, c : Int`,
    `∑_{x=0}^{p-1} χ_p(a * x² + b * x + c) ≡ -χ_p(a) (mod p)`. -/
theorem sum_chi_quad_mod_p {p : Nat} (hp : IsOddPrime p) (a b c : Int) :
    (sumRange p (fun x => chi p (a * (x : Int) * (x : Int) + b * (x : Int) + c))) % (p : Int) =
    (-chi p a) % (p : Int) := by
  have hge3 := hp.ge3
  have hodd := hp.2
  -- Expand `(a * x^2 + b * x + c)^k = a^k * x^(2k) + evalPoly cs x` with `cs.length = 2 * k`
  have hexpand : ∀ (k : Nat), ∃ (cs : List Int), cs.length = 2 * k ∧
      ∀ x : Int, (a * x * x + b * x + c) ^ k = a ^ k * x ^ (2 * k) + evalPoly cs x := by
    intro k
    induction k with
    | zero => exact ⟨[], rfl, fun x => by simp [evalPoly]⟩
    | succ k ih =>
      obtain ⟨cs, hlen, hev⟩ := ih
      -- Define `cs'` by list operations: `evalPoly (0 :: cs) x = x * evalPoly cs x`!
      -- Even simpler: `mulPoly [c, b, a] cs` + `[0..0, c*a^k, b*a^k]`!
      let addL : List Int → List Int → List Int := fun l1 l2 =>
        (List.range (max l1.length l2.length)).map (fun i => l1.getD i 0 + l2.getD i 0)
      have eval_addL : ∀ l1 l2 x, evalPoly (addL l1 l2) x = evalPoly l1 x + evalPoly l2 x := by
        intro l1 l2 x
        rw [evalPoly_eq_sumRange, evalPoly_eq_sumRange, evalPoly_eq_sumRange]
        have hlen_m : (addL l1 l2).length = max l1.length l2.length := by simp [addL]
        rw [hlen_m]
        have hpad : ∀ (l : List Int) (N : Nat), l.length ≤ N →
            sumRange N (fun i => l.getD i 0 * x ^ i) = sumRange l.length (fun i => l.getD i 0 * x ^ i) := by
          intro l N hN
          induction N with
          | zero =>
            have h0 : l.length = 0 := by omega
            rw [h0]
          | succ m ihm =>
            by_cases hlm : l.length = m + 1
            · rw [hlm]
            · unfold sumRange
              rw [List.range_succ, sumZ_append, sumZ_cons, sumZ_nil, Int.add_zero]
              have hnone : l.getD m 0 = 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
              rw [hnone, Int.zero_mul, Int.add_zero]
              exact ihm (by omega)
        rw [← hpad l1 (max l1.length l2.length) (Nat.le_max_left _ _),
          ← hpad l2 (max l1.length l2.length) (Nat.le_max_right _ _)]
        unfold sumRange
        rw [← sumZ_add]
        apply sumZ_congr
        intro i hi
        have hilt := List.mem_range.mp hi
        simp only [addL, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hilt, Option.map_some, Option.getD_some, Int.add_mul]
      let scaleL : Int → List Int → List Int := fun s l => l.map (fun t => s * t)
      have eval_scaleL : ∀ s l x, evalPoly (scaleL s l) x = s * evalPoly l x := by
        intro s l x
        induction l with
        | nil => simp [scaleL, evalPoly]
        | cons h t iht =>
          simp only [scaleL, List.map_cons, evalPoly, iht, Int.mul_add]
          rw [← Int.mul_assoc s x, Int.mul_comm s x, Int.mul_assoc]
      have eval_cons0 : ∀ l x, evalPoly (0 :: l) x = x * evalPoly l x := by
        intro l x; simp [evalPoly]
      let top2 : List Int := List.replicate (2 * k) 0 ++ [c * a ^ k, b * a ^ k]
      have eval_top2 : ∀ x, evalPoly top2 x = c * a ^ k * x ^ (2 * k) + b * a ^ k * x ^ (2 * k + 1) := by
        intro x
        have haux : ∀ m (p0 p1 : Int),
            evalPoly (List.replicate m 0 ++ [p0, p1]) x = p0 * x ^ m + p1 * x ^ (m + 1) := by
          intro m p0 p1
          induction m with
          | zero => simp [evalPoly]; rw [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_comm]
          | succ m ihm =>
            simp only [List.replicate_succ, List.cons_append, evalPoly, Int.zero_add, ihm, Int.mul_add]
            have h1 : x * (p0 * x ^ m) = p0 * x ^ (m + 1) := by rw [Int.pow_succ]; ac_rfl
            have h2 : x * (p1 * x ^ (m + 1)) = p1 * x ^ (m + 1 + 1) := by rw [Int.pow_succ x (m + 1)]; ac_rfl
            rw [h1, h2]
        exact haux (2 * k) (c * a ^ k) (b * a ^ k)
      let prod_cs : List Int :=
        addL (scaleL c cs) (addL (0 :: scaleL b cs) (0 :: 0 :: scaleL a cs))
      let cs' : List Int := addL top2 prod_cs
      have hlen_cs' : cs'.length = 2 * (k + 1) := by
        simp only [cs', addL, top2, prod_cs, scaleL, List.length_map, List.length_range,
          List.length_append, List.length_replicate, List.length_cons, List.length_nil, hlen]
        omega
      refine ⟨cs', hlen_cs', ?_⟩
      intro x
      rw [Int.pow_succ, hev x]
      have hcs'_ev : evalPoly cs' x =
          c * a ^ k * x ^ (2 * k) + b * a ^ k * x ^ (2 * k + 1) +
          (a * x * x + b * x + c) * evalPoly cs x := by
        simp only [cs', prod_cs, eval_addL, eval_top2, eval_cons0, eval_scaleL]
        rw [Int.add_mul, Int.add_mul]
        have h1 : x * (x * (a * evalPoly cs x)) = a * x * x * evalPoly cs x := by ac_rfl
        have h2 : x * (b * evalPoly cs x) = b * x * evalPoly cs x := by ac_rfl
        rw [h1, h2]
        omega
      rw [hcs'_ev, Int.add_mul, Int.mul_add, Int.mul_add]
      have hpow1 : a ^ k * x ^ (2 * k) * (a * x * x) = a ^ (k + 1) * x ^ (2 * (k + 1)) := by
        have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [h2k, Int.pow_succ a k, Int.pow_succ x (2 * k + 1), Int.pow_succ x (2 * k)]
        ac_rfl
      have hpow2 : a ^ k * x ^ (2 * k) * (b * x) = b * a ^ k * x ^ (2 * k + 1) := by
        rw [Int.pow_succ x (2 * k)]; ac_rfl
      have hpow3 : a ^ k * x ^ (2 * k) * c = c * a ^ k * x ^ (2 * k) := by ac_rfl
      rw [hpow1, hpow2, hpow3, Int.mul_comm (evalPoly cs x)]
      omega
  obtain ⟨cs, hlen, hev⟩ := hexpand ((p - 1) / 2)
  have h2k : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hstep1 : sumRange p (fun x => chi p (a * (x : Int) * (x : Int) + b * (x : Int) + c)) % (p : Int) =
      sumRange p (fun x => (a * (x : Int) * (x : Int) + b * (x : Int) + c) ^ ((p - 1) / 2)) % (p : Int) :=
    sumZ_mod_congr (fun x _ => chi_congr_pow hp _)
  rw [hstep1]
  have hstep2 : sumRange p (fun x => (a * (x : Int) * (x : Int) + b * (x : Int) + c) ^ ((p - 1) / 2)) =
      a ^ ((p - 1) / 2) * sumRange p (fun x => (x : Int) ^ (p - 1)) +
      sumRange p (fun x => evalPoly cs (x : Int)) := by
    unfold sumRange
    have hcongr : sumZ (List.range p) (fun x => (a * (x : Int) * (x : Int) + b * (x : Int) + c) ^ ((p - 1) / 2)) =
        sumZ (List.range p) (fun x => a ^ ((p - 1) / 2) * (x : Int) ^ (p - 1) + evalPoly cs (x : Int)) := by
      apply sumZ_congr; intro x _; rw [hev (x : Int), h2k]
    rw [hcongr, sumZ_add, sumZ_mul_left]
  rw [hstep2]
  have hlow_dvd : (p : Int) ∣ sumRange p (fun x => evalPoly cs (x : Int)) := by
    have hswap : sumRange p (fun x => evalPoly cs (x : Int)) =
        sumRange cs.length (fun i => cs.getD i 0 * sumRange p (fun x => (x : Int) ^ i)) := by
      unfold sumRange
      have h1 : sumZ (List.range p) (fun x => evalPoly cs (x : Int)) =
          sumZ (List.range p) (fun x => sumZ (List.range cs.length) (fun i => cs.getD i 0 * (x : Int) ^ i)) :=
        sumZ_congr (fun x _ => evalPoly_eq_sumRange cs (x : Int))
      rw [h1, sumZ_swap]
      apply sumZ_congr; intro i _; rw [sumZ_mul_left]
    rw [hswap]
    apply sumZ_dvd
    intro i hi
    have hilt : i < p - 1 := by have := List.mem_range.mp hi; omega
    obtain ⟨q, hq⟩ := sum_pow_mod_p_eq_zero hp.1 hilt
    exact ⟨cs.getD i 0 * q, by rw [hq, ← Int.mul_assoc, Int.mul_comm (cs.getD i 0) (p : Int), Int.mul_assoc]⟩
  rw [Int.add_emod, Int.emod_eq_zero_of_dvd hlow_dvd, Int.add_zero, Int.emod_emod]
  rw [Int.mul_emod, ← chi_congr_pow hp a, sum_pow_pred_mod_p hp.1, ← Int.mul_emod]
  have : chi p a * (-1) = -chi p a := by omega
  rw [this]

/-! ### Quadratic Solution Counting: `#{t : t² ≡ d} = 1 + χ_p(d)` -/

/-- Number of `t ∈ {0, ..., p - 1}` with `t² ≡ d (mod p)` equals `1 + χ_p(d)`. -/
theorem count_sq_eq {p : Nat} (hp : IsOddPrime p) (d : Int) :
    sumRange p (fun t => if ((t : Int) * (t : Int)) % (p : Int) = d % (p : Int) then 1 else 0) =
    1 + chi p d := by
  have hge3 := hp.ge3
  have hp_pos := hp.pos
  have hodd := hp.2
  by_cases hd0 : d % (p : Int) = 0
  · rw [← chi_mod d, hd0, chi_zero hp, Int.add_zero]
    rw [sumRange_eq_zero_add_nz hp_pos]
    have h0 : (if ((0 : Nat) : Int) * ((0 : Nat) : Int) % (p : Int) = 0 then (1 : Int) else 0) = 1 := by simp
    rw [h0]
    have hnz : sumRangeNZ p (fun t => if ((t : Int) * (t : Int)) % (p : Int) = 0 then (1 : Int) else 0) = 0 := by
      have : sumRangeNZ p (fun t => if ((t : Int) * (t : Int)) % (p : Int) = 0 then (1 : Int) else 0) =
          sumRangeNZ p (fun _ => 0) := by
        apply sumZ_congr
        intro t ht
        rw [List.mem_filter] at ht
        have htlt : t < p := List.mem_range.mp ht.1
        have htne : t ≠ 0 := by simpa [bne] using ht.2
        have htnz : (t : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        have hsq := hp.1.mul_mod_ne_zero htnz htnz
        simp [hsq]
      rw [this]; exact sumZ_zero _
    rw [hnz, Int.add_zero]
  · have hcount_of_sol : ∀ (y : Int) (t₀ : Nat), 1 ≤ t₀ → t₀ < p →
        ((t₀ : Int) * (t₀ : Int)) % (p : Int) = y % (p : Int) →
        sumRange p (fun t => if ((t : Int) * (t : Int)) % (p : Int) = y % (p : Int) then (1 : Int) else 0) = 2 := by
      intro y t₀ ht01 ht0lt hsol
      have hne : t₀ ≠ p - t₀ := by omega
      have hpt0_lt : p - t₀ < p := by omega
      have hiff : ∀ t < p, ((t : Int) * (t : Int)) % (p : Int) = y % (p : Int) ↔ t = t₀ ∨ t = p - t₀ := by
        intro t ht
        constructor
        · intro htsq
          have hdvd : (p : Int) ∣ ((t : Int) - (t₀ : Int)) * ((t : Int) + (t₀ : Int)) := by
            apply Int.dvd_of_emod_eq_zero
            have hexp : ((t : Int) - (t₀ : Int)) * ((t : Int) + (t₀ : Int)) =
                (t : Int) * (t : Int) - (t₀ : Int) * (t₀ : Int) := by
              rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (t₀ : Int) (t : Int)]; omega
            rw [hexp, Int.sub_emod, htsq, hsol]; simp
          rcases hp.1.dvd_mul_int hdvd with h1 | h2
          · left
            have := int_eq_zero_of_dvd_of_lt hp_pos h1 (by omega) (by omega)
            omega
          · right
            have h2' : (p : Int) ∣ ((t : Int) + (t₀ : Int) - (p : Int)) := by
              obtain ⟨k, hk⟩ := h2
              exact ⟨k - 1, by rw [Int.mul_sub, Int.mul_one]; omega⟩
            have := int_eq_zero_of_dvd_of_lt hp_pos h2' (by omega) (by omega)
            omega
        · rintro (rfl | rfl)
          · exact hsol
          · rw [← hsol]
            have hpt : ((p - t₀ : Nat) : Int) = (p : Int) - (t₀ : Int) := by omega
            rw [hpt]
            have hexp : ((p : Int) - (t₀ : Int)) * ((p : Int) - (t₀ : Int)) =
                (t₀ : Int) * (t₀ : Int) + (p : Int) * ((p : Int) - 2 * (t₀ : Int)) := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub,
                Int.mul_comm (t₀ : Int) (p : Int), Int.mul_comm (2 : Int) (t₀ : Int),
                ← Int.mul_assoc (p : Int) (t₀ : Int) 2]
              omega
            rw [hexp, Int.add_mul_emod_self_left]
      have hcongr : sumRange p (fun t => if ((t : Int) * (t : Int)) % (p : Int) = y % (p : Int) then (1 : Int) else 0) =
          sumRange p (fun t => (if t = t₀ then (1 : Int) else 0) + (if t = p - t₀ then (1 : Int) else 0)) := by
        apply sumZ_congr
        intro t ht
        have htlt := List.mem_range.mp ht
        by_cases h1 : t = t₀
        · subst h1; simp [hne, hsol]
        · by_cases h2 : t = p - t₀
          · subst h2; simp [hne.symm, (hiff (p - t₀) hpt0_lt).mpr (Or.inr rfl)]
          · have hnot : ((t : Int) * (t : Int)) % (p : Int) ≠ y % (p : Int) := by
              intro h; rcases (hiff t htlt).mp h with rfl | rfl <;> contradiction
            simp [h1, h2, hnot]
      rw [hcongr]
      unfold sumRange
      rw [sumZ_add]
      have hind : ∀ (n j : Nat), j < n → sumZ (List.range n) (fun t => if t = j then (1 : Int) else 0) = 1 := by
        intro n j hj
        induction n with
        | zero => omega
        | succ m ihm =>
          rw [List.range_succ, sumZ_append, sumZ_cons, sumZ_nil, Int.add_zero]
          by_cases hjm : j = m
          · subst hjm
            have h0 : sumZ (List.range j) (fun t => if t = j then (1 : Int) else 0) = 0 := by
              have : sumZ (List.range j) (fun t => if t = j then (1 : Int) else 0) =
                  sumZ (List.range j) (fun _ => 0) :=
                sumZ_congr (fun t ht => by simp [Nat.ne_of_lt (List.mem_range.mp ht)])
              rw [this, sumZ_zero]
            simp [h0]
          · have ihv := ihm (by omega); unfold sumRange at ihv; rw [ihv]; simp [Ne.symm hjm]
      rw [hind p t₀ ht0lt, hind p (p - t₀) hpt0_lt]
      rfl
    rcases chi_values (p := p) d with h0 | h1 | hm1
    · exact absurd ((chi_eq_zero_iff hp d).mp h0) hd0
    · rw [h1]
      have hex_sol : ∃ t₀ : Nat, 1 ≤ t₀ ∧ t₀ < p ∧ ((t₀ : Int) * (t₀ : Int)) % (p : Int) = d % (p : Int) := by
        apply Classical.byContradiction
        intro hno
        let L : List Nat := (List.range p).filter (fun x => x != 0)
        have hnd_L : L.Nodup := List.nodup_range.filter _
        let cnt : Nat → Int := fun y =>
          sumRange p (fun t => if ((t : Int) * (t : Int)) % (p : Int) = (y : Int) % (p : Int) then 1 else 0)
        have htot : sumZ L cnt = ((p - 1 : Nat) : Int) := by
          unfold cnt sumRange
          rw [sumZ_swap]
          have h0_zero : sumZ L (fun y => if ((0 : Nat) : Int) * ((0 : Nat) : Int) % (p : Int) = (y : Int) % (p : Int) then (1 : Int) else 0) = 0 := by
            have : sumZ L (fun y => if ((0 : Nat) : Int) * ((0 : Nat) : Int) % (p : Int) = (y : Int) % (p : Int) then (1 : Int) else 0) =
                sumZ L (fun _ => 0) := by
              apply sumZ_congr; intro y hy
              rw [List.mem_filter] at hy
              have hylt := List.mem_range.mp hy.1
              have hyne : y ≠ 0 := by simpa [bne] using hy.2
              have hynz : (y : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
              simp [hynz.symm]
            rw [this, sumZ_zero]
          change sumRange p (fun t => sumZ L (fun y => if ((t : Int) * (t : Int)) % (p : Int) = (y : Int) % (p : Int) then (1 : Int) else 0)) = _
          rw [sumRange_eq_zero_add_nz hp_pos, h0_zero, Int.zero_add]
          have heach : sumRangeNZ p (fun t => sumZ L (fun y => if ((t : Int) * (t : Int)) % (p : Int) = (y : Int) % (p : Int) then (1 : Int) else 0)) =
              sumRangeNZ p (fun _ => 1) := by
            apply sumZ_congr; intro t ht
            rw [List.mem_filter] at ht
            have htlt := List.mem_range.mp ht.1
            have htne : t ≠ 0 := by simpa [bne] using ht.2
            have htnz : (t : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
            have hsq_nz := hp.1.mul_mod_ne_zero htnz htnz
            let y0 := modNat p ((t : Int) * (t : Int))
            have hy0_lt : y0 < p := modNat_lt hp_pos _
            have hy0_ne : y0 ≠ 0 := by
              intro h0; have hc := modNat_coe hp_pos ((t : Int) * (t : Int))
              change (y0 : Int) = _ at hc; rw [h0] at hc; exact hsq_nz hc.symm
            have hy0_mem : y0 ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hy0_lt, by simpa [bne] using hy0_ne⟩
            have hcongr2 : sumZ L (fun y => if ((t : Int) * (t : Int)) % (p : Int) = (y : Int) % (p : Int) then (1 : Int) else 0) =
                sumZ L (fun y => if y = y0 then (1 : Int) else 0) := by
              apply sumZ_congr; intro y hy
              rw [List.mem_filter] at hy
              have hylt := List.mem_range.mp hy.1
              have hmy : (y : Int) % (p : Int) = (y : Int) := Int.emod_eq_of_lt (by omega) (by omega)
              have hmt : ((t : Int) * (t : Int)) % (p : Int) = (y0 : Int) := (modNat_coe hp_pos _).symm
              rw [hmy, hmt]
              by_cases hyy0 : y = y0
              · subst hyy0; simp
              · have : (y0 : Int) ≠ (y : Int) := by omega
                simp [this, hyy0]
            rw [hcongr2]
            have hsum_one : ∀ (m : List Nat) (z : Nat), m.Nodup → z ∈ m →
                sumZ m (fun y => if y = z then (1 : Int) else 0) = 1 := by
              intro m z hndm hzm
              induction m with
              | nil => simp at hzm
              | cons a as ihas =>
                have hnd_a := List.nodup_cons.mp hndm
                simp only [sumZ_cons]
                by_cases haz : a = z
                · subst haz
                  have h0 : sumZ as (fun y => if y = a then (1 : Int) else 0) = 0 := by
                    have : sumZ as (fun y => if y = a then (1 : Int) else 0) = sumZ as (fun _ => 0) :=
                      sumZ_congr (fun y hy => by
                        have : y ≠ a := fun h => hnd_a.1 (h ▸ hy)
                        simp [this])
                    rw [this, sumZ_zero]
                  simp [h0]
                · have hzm' : z ∈ as := by
                    cases List.mem_cons.mp hzm with
                    | inl h => exact absurd h.symm haz
                    | inr h => exact h
                  simp [haz, ihas hnd_a.2 hzm']
            exact hsum_one L y0 hnd_L hy0_mem
          rw [heach]
          unfold sumRangeNZ
          rw [sumZ_const, length_rangeNZ hp_pos, Int.mul_one]
        let d0 : Nat := modNat p d
        have hd0_lt : d0 < p := modNat_lt hp_pos d
        have hd0_ne : d0 ≠ 0 := by
          intro h0; have hc := modNat_coe hp_pos d; change (d0 : Int) = _ at hc
          rw [h0] at hc; exact hd0 hc.symm
        have hd0_mem : d0 ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hd0_lt, by simpa [bne] using hd0_ne⟩
        have hcd0 : chi p (d0 : Int) = 1 := by
          rw [← chi_mod (d0 : Int), modNat_coe hp_pos d, Int.emod_emod, chi_mod, h1]
        have hle_each : ∀ y ∈ L,
            cnt y ≤ if (decide (chi p (y : Int) = 1) && (y != d0)) then 2 else 0 := by
          intro y hy
          rw [List.mem_filter] at hy
          have hylt := List.mem_range.mp hy.1
          have hyne : y ≠ 0 := by simpa [bne] using hy.2
          have hynz : (y : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          by_cases hsol : ∃ t₀ : Nat, 1 ≤ t₀ ∧ t₀ < p ∧ ((t₀ : Int) * (t₀ : Int)) % (p : Int) = (y : Int) % (p : Int)
          · obtain ⟨t₀, ht01, ht0lt, ht0eq⟩ := hsol
            have hy_ne_d0 : y ≠ d0 := by
              intro heq; subst heq
              apply hno
              refine ⟨t₀, ht01, ht0lt, ?_⟩
              rw [ht0eq, modNat_coe hp_pos, Int.emod_emod]
            have hcy1 : chi p (y : Int) = 1 := by
              rw [← chi_mod (y : Int), ← ht0eq, chi_mod, chi_sq hp]
              have ht0nz : (t₀ : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
              simp [ht0nz]
            have hcnt2 : cnt y = 2 := hcount_of_sol (y : Int) t₀ ht01 ht0lt ht0eq
            have hcond : (decide (chi p (y : Int) = 1) && (y != d0)) = true := by
              simp [hcy1, hy_ne_d0]
            rw [hcnt2, hcond]; simp
          · have hcnt0 : cnt y = 0 := by
              unfold cnt
              have : sumRange p (fun t => if ((t : Int) * (t : Int)) % (p : Int) = (y : Int) % (p : Int) then (1 : Int) else 0) =
                  sumRange p (fun _ => 0) := by
                apply sumZ_congr; intro t ht
                have htlt := List.mem_range.mp ht
                have hne : ((t : Int) * (t : Int)) % (p : Int) ≠ (y : Int) % (p : Int) := by
                  intro heq
                  by_cases ht0 : t = 0
                  · subst ht0; simp at heq; exact hynz heq.symm
                  · exact hsol ⟨t, by omega, htlt, heq⟩
                simp [hne]
              rw [this, sumRange_zero]
            rw [hcnt0]; split <;> omega
        have hsum_le : ∀ (m : List Nat) (f g : Nat → Int), (∀ x ∈ m, f x ≤ g x) → sumZ m f ≤ sumZ m g := by
          intro m f g hfg
          induction m with
          | nil => exact Int.le_refl 0
          | cons a as ih =>
            simp only [sumZ_cons]
            exact Int.add_le_add (hfg a (List.mem_cons_self ..))
              (ih (fun x hx => hfg x (List.mem_cons_of_mem a hx)))
        have hle_sum := hsum_le L cnt (fun y => if (decide (chi p (y : Int) = 1) && (y != d0)) then 2 else 0) hle_each
        rw [htot, sumZ_ite_eq_filter, sumZ_const] at hle_sum
        let L1 : List Nat := L.filter (fun (y : Nat) => decide (chi p (y : Int) = 1))
        let L1' : List Nat := L.filter (fun (y : Nat) => decide (chi p (y : Int) = 1) && (y != d0))
        have hd0_L1 : d0 ∈ L1 := List.mem_filter.mpr ⟨hd0_mem, by simp [hcd0]⟩
        have hnd_L1' : L1'.Nodup := hnd_L.filter _
        have hsub_L1' : ∀ y ∈ L1', y ∈ L1.erase d0 := by
          intro y hy
          have ⟨hyL, hcond⟩ := List.mem_filter.mp hy
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
          exact (List.mem_erase_of_ne hcond.2).mpr (List.mem_filter.mpr ⟨hyL, by simp [hcond.1]⟩)
        have hlen_L1' : L1'.length ≤ (L1.erase d0).length :=
          list_nodup_length_le_of_subset hnd_L1' hsub_L1'
        have hlen_er : (L1.erase d0).length + 1 = L1.length := by
          have := List.length_erase_of_mem hd0_L1
          have hpos : 0 < L1.length := List.length_pos_of_mem hd0_L1
          omega
        have hk1 : 1 ≤ (p - 1) / 2 := by omega
        have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
        have hroots := poly_roots_le_deg hp.1 ((p - 1) / 2) (polyXkSub1 ((p - 1) / 2)) L
          (polyXkSub1_length hk1) (by rw [polyXkSub1_lead hk1, h1mod]; omega) hnd_L
          (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1)
        have hsub_roots : ∀ y ∈ L1,
            y ∈ L.filter (fun (x : Nat) => decide (evalPoly (polyXkSub1 ((p - 1) / 2)) (x : Int) % (p : Int) = 0)) := by
          intro y hy
          have ⟨hyL, hy1⟩ := List.mem_filter.mp hy
          have hcy : chi p (y : Int) = 1 := of_decide_eq_true hy1
          refine List.mem_filter.mpr ⟨hyL, decide_eq_true ?_⟩
          rw [evalPoly_polyXkSub1 hk1, Int.sub_emod, ← chi_congr_pow hp, hcy, h1mod]
          simp
        have hlen_L1 : L1.length ≤ (p - 1) / 2 :=
          Nat.le_trans (list_nodup_length_le_of_subset (hnd_L.filter _) hsub_roots) hroots
        have hle_sum' : ((p - 1 : Nat) : Int) ≤ (L1'.length : Int) * 2 := hle_sum
        have : L1'.length + 1 ≤ (p - 1) / 2 := by omega
        omega
      obtain ⟨t₀, ht01, ht0lt, hsol⟩ := hex_sol
      exact hcount_of_sol d t₀ ht01 ht0lt hsol
    · rw [hm1]
      have h0 : sumRange p (fun t => if ((t : Int) * (t : Int)) % (p : Int) = d % (p : Int) then (1 : Int) else 0) =
          sumRange p (fun _ => 0) := by
        apply sumZ_congr
        intro t _
        have hne : ((t : Int) * (t : Int)) % (p : Int) ≠ d % (p : Int) := by
          intro heq
          have hc : chi p d = chi p ((t : Int) * (t : Int)) := chi_congr heq.symm
          rw [hm1, chi_sq hp] at hc
          split at hc <;> omega
        simp [hne]
      rw [h0, sumRange_zero]; omega

/-- Number of pairs `(a₁, a₂) ∈ {0, ..., p - 1}²` with `a₁ + a₂ ≡ Q (mod p)` and
    `a₁ * a₂ ≡ P (mod p)` equals `1 + χ_p(Q² - 4P)`. -/
theorem count_sum_prod_eq {p : Nat} (hp : IsOddPrime p) (Q P : Int) :
    sumRange p (fun a1 => sumRange p (fun a2 =>
      if ((a1 : Int) + (a2 : Int)) % (p : Int) = Q % (p : Int) ∧
         ((a1 : Int) * (a2 : Int)) % (p : Int) = P % (p : Int)
      then 1 else 0)) =
    1 + chi p (Q * Q - 4 * P) := by
  have hp_pos := hp.pos
  have hge3 := hp.ge3
  have hodd := hp.2
  -- For fixed `a1`, there is a unique `a2 = modNat p (Q - a1)` satisfying `a1 + a2 ≡ Q (mod p)`.
  have hinner : ∀ a1 < p,
      sumRange p (fun a2 =>
        if ((a1 : Int) + (a2 : Int)) % (p : Int) = Q % (p : Int) ∧
           ((a1 : Int) * (a2 : Int)) % (p : Int) = P % (p : Int)
        then (1 : Int) else 0) =
      if ((2 * (a1 : Int) - Q) * (2 * (a1 : Int) - Q)) % (p : Int) = (Q * Q - 4 * P) % (p : Int)
      then 1 else 0 := by
    intro a1 ha1
    let a2_0 := modNat p (Q - (a1 : Int))
    have ha2_lt : a2_0 < p := modNat_lt hp_pos _
    have hsum_iff : ∀ a2 < p, ((a1 : Int) + (a2 : Int)) % (p : Int) = Q % (p : Int) ↔ a2 = a2_0 := by
      intro a2 ha2
      constructor
      · intro h
        have hdvd : (p : Int) ∣ ((a2 : Int) - (a2_0 : Int)) := by
          apply Int.dvd_of_emod_eq_zero
          rw [Int.sub_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.sub_emod]
          have : (a2 : Int) - (Q - (a1 : Int)) = ((a1 : Int) + (a2 : Int)) - Q := by omega
          rw [this, Int.sub_emod, h]; simp
        have := int_eq_zero_of_dvd_of_lt hp_pos hdvd (by omega) (by omega)
        omega
      · rintro rfl
        rw [Int.add_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.add_emod]
        have : (a1 : Int) + (Q - (a1 : Int)) = Q := by omega
        rw [this]
    have h4nz : (4 : Int) % (p : Int) ≠ 0 := by
      have h2nz : (2 : Int) % (p : Int) ≠ 0 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      exact hp.1.mul_mod_ne_zero h2nz h2nz
    have hprod_iff : ((a1 : Int) * (a2_0 : Int)) % (p : Int) = P % (p : Int) ↔
        ((2 * (a1 : Int) - Q) * (2 * (a1 : Int) - Q)) % (p : Int) = (Q * Q - 4 * P) % (p : Int) := by
      have halg : (2 * (a1 : Int) - Q) * (2 * (a1 : Int) - Q) - (Q * Q - 4 * P) =
          4 * (P - (a1 : Int) * (Q - (a1 : Int))) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have h1 : 2 * (a1 : Int) * (2 * (a1 : Int)) = 4 * ((a1 : Int) * (a1 : Int)) := by
          have : 2 * (a1 : Int) * (2 * (a1 : Int)) = (2 * 2) * ((a1 : Int) * (a1 : Int)) := by ac_rfl
          rw [this]; rfl
        have h2 : 2 * (a1 : Int) * Q = Q * (2 * (a1 : Int)) := Int.mul_comm _ _
        have h3 : 4 * ((a1 : Int) * Q) = 2 * (a1 : Int) * Q + Q * (2 * (a1 : Int)) := by
          rw [← h2]
          have h4a : 4 * ((a1 : Int) * Q) = (2 + 2) * ((a1 : Int) * Q) := rfl
          rw [h4a, Int.add_mul, Int.mul_assoc]
        omega
      have ha2_eq : ((a1 : Int) * (a2_0 : Int)) % (p : Int) = ((a1 : Int) * (Q - (a1 : Int))) % (p : Int) := by
        rw [Int.mul_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.mul_emod]
      rw [ha2_eq]
      constructor
      · intro h
        have hdvd : (p : Int) ∣ (P - (a1 : Int) * (Q - (a1 : Int))) := by
          apply Int.dvd_of_emod_eq_zero; rw [Int.sub_emod, h]; simp
        obtain ⟨k, hk⟩ := hdvd
        have hdvd2 : (p : Int) ∣ ((2 * (a1 : Int) - Q) * (2 * (a1 : Int) - Q) - (Q * Q - 4 * P)) := by
          rw [halg, hk]
          exact ⟨4 * k, by rw [← Int.mul_assoc, Int.mul_comm 4 (p : Int), Int.mul_assoc]⟩
        have h0 := Int.emod_eq_zero_of_dvd hdvd2
        rw [Int.sub_emod] at h0
        have hnn1 := Int.emod_nonneg ((2 * (a1 : Int) - Q) * (2 * (a1 : Int) - Q)) (by omega : (p : Int) ≠ 0)
        have hlt1 := Int.emod_lt_of_pos ((2 * (a1 : Int) - Q) * (2 * (a1 : Int) - Q)) (by omega : (0 : Int) < p)
        have hnn2 := Int.emod_nonneg (Q * Q - 4 * P) (by omega : (p : Int) ≠ 0)
        have hlt2 := Int.emod_lt_of_pos (Q * Q - 4 * P) (by omega : (0 : Int) < p)
        have := int_eq_zero_of_dvd_of_lt hp_pos (Int.dvd_of_emod_eq_zero h0) (by omega) (by omega)
        omega
      · intro h
        have hdvd : (p : Int) ∣ 4 * (P - (a1 : Int) * (Q - (a1 : Int))) := by
          rw [← halg]; apply Int.dvd_of_emod_eq_zero; rw [Int.sub_emod, h]; simp
        rcases hp.1.dvd_mul_int hdvd with h4 | hd
        · exact absurd (Int.emod_eq_zero_of_dvd h4) h4nz
        · have h0 := Int.emod_eq_zero_of_dvd hd
          rw [Int.sub_emod] at h0
          have hnn1 := Int.emod_nonneg P (by omega : (p : Int) ≠ 0)
          have hlt1 := Int.emod_lt_of_pos P (by omega : (0 : Int) < p)
          have hnn2 := Int.emod_nonneg ((a1 : Int) * (Q - (a1 : Int))) (by omega : (p : Int) ≠ 0)
          have hlt2 := Int.emod_lt_of_pos ((a1 : Int) * (Q - (a1 : Int))) (by omega : (0 : Int) < p)
          have := int_eq_zero_of_dvd_of_lt hp_pos (Int.dvd_of_emod_eq_zero h0) (by omega) (by omega)
          omega
    have hcongr : sumRange p (fun a2 =>
        if ((a1 : Int) + (a2 : Int)) % (p : Int) = Q % (p : Int) ∧
           ((a1 : Int) * (a2 : Int)) % (p : Int) = P % (p : Int)
        then (1 : Int) else 0) =
      sumRange p (fun a2 =>
        if a2 = a2_0 then
          (if ((2 * (a1 : Int) - Q) * (2 * (a1 : Int) - Q)) % (p : Int) = (Q * Q - 4 * P) % (p : Int) then 1 else 0)
        else 0) := by
      apply sumZ_congr; intro a2 ha2
      have ha2lt := List.mem_range.mp ha2
      by_cases h2 : a2 = a2_0
      · subst h2
        have hs := (hsum_iff a2_0 ha2_lt).mpr rfl
        by_cases hp_eq : ((2 * (a1 : Int) - Q) * (2 * (a1 : Int) - Q)) % (p : Int) = (Q * Q - 4 * P) % (p : Int)
        · simp [hs, hprod_iff.mpr hp_eq, hp_eq]
        · have hnp : ((a1 : Int) * (a2_0 : Int)) % (p : Int) ≠ P % (p : Int) := fun h => hp_eq (hprod_iff.mp h)
          simp [hs, hnp, hp_eq]
      · have hns : ((a1 : Int) + (a2 : Int)) % (p : Int) ≠ Q % (p : Int) := fun h => h2 ((hsum_iff a2 ha2lt).mp h)
        simp [h2, hns]
    rw [hcongr]
    have hind : ∀ (n j : Nat) (v : Int), j < n →
        sumRange n (fun x => if x = j then v else 0) = v := by
      intro n j v hj
      induction n with
      | zero => omega
      | succ m ihm =>
        unfold sumRange
        rw [List.range_succ, sumZ_append, sumZ_cons, sumZ_nil, Int.add_zero]
        by_cases hjm : j = m
        · subst hjm
          have h0 : sumZ (List.range j) (fun x => if x = j then v else 0) = 0 := by
            have : sumZ (List.range j) (fun x => if x = j then v else 0) = sumZ (List.range j) (fun _ => 0) :=
              sumZ_congr (fun x hx => by simp [Nat.ne_of_lt (List.mem_range.mp hx)])
            rw [this, sumZ_zero]
          simp [h0]
        · have ihv := ihm (by omega); unfold sumRange at ihv; rw [ihv]; simp [Ne.symm hjm]
    exact hind p a2_0 _ ha2_lt
  have houter : sumRange p (fun a1 => sumRange p (fun a2 =>
        if ((a1 : Int) + (a2 : Int)) % (p : Int) = Q % (p : Int) ∧
           ((a1 : Int) * (a2 : Int)) % (p : Int) = P % (p : Int)
        then (1 : Int) else 0)) =
      sumRange p (fun a1 =>
        if ((2 * (a1 : Int) + (-Q)) * (2 * (a1 : Int) + (-Q))) % (p : Int) = (Q * Q - 4 * P) % (p : Int)
        then 1 else 0) := by
    apply sumZ_congr; intro a1 ha1
    rw [hinner a1 (List.mem_range.mp ha1)]
    have : 2 * (a1 : Int) + (-Q) = 2 * (a1 : Int) - Q := by omega
    rw [this]
  rw [houter]
  have h2nz : (2 : Int) % (p : Int) ≠ 0 := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  rw [sumRange_affine hp.1 h2nz (-Q)
    (fun t => if (t * t) % (p : Int) = (Q * Q - 4 * P) % (p : Int) then 1 else 0)
    (fun x y hxy => by
      dsimp only
      have : (x * x) % (p : Int) = (y * y) % (p : Int) := by
        rw [Int.mul_emod, hxy, ← Int.mul_emod]
      rw [this])]
  exact count_sq_eq hp (Q * Q - 4 * P)

/-! ## Section 2: Kirchhoff Polynomial `Ψ_H(α)`, Legendre Sum `S_p(G, v)`, & Invariant `Λ_p(G, v)` -/

/-- Edge-indexed loopless multigraph for Kirchhoff polynomial & Legendre sum definitions. -/
structure EGraph where
  verts : List Nat
  nodup : verts.Nodup
  edges : List (Nat × Nat)

/-- Canonical edge list of an `MGraph`: for each ordered pair `u < v` in `G.verts`,
    include `G.m u v` copies of `(u, v)`. -/
def mgraphEdgesAux (G : MGraph) : List Nat → List (Nat × Nat)
  | [] => []
  | u :: rest =>
    (rest.flatMap (fun v => List.replicate (G.m u v) (u, v))) ++ mgraphEdgesAux G rest

/-- Convert an `MGraph` to an `EGraph`. -/
def toEGraph (G : MGraph) : EGraph where
  verts := G.verts
  nodup := G.nodup
  edges := mgraphEdgesAux G G.verts

/-- Delete vertex `v` from an `MGraph` and convert to an `EGraph`. -/
def deleteVertexEGraph (G : MGraph) (v : Nat) : EGraph where
  verts := G.verts.erase v
  nodup := G.nodup.erase v
  edges := mgraphEdgesAux G (G.verts.erase v)

/-- All Boolean masks of length `m`. -/
def allMasks : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allMasks m).map (false :: ·) ++ (allMasks m).map (true :: ·)

/-- Active edges selected by a Boolean mask. -/
def maskEdges : List (Nat × Nat) → List Bool → List (Nat × Nat)
  | [], _ => []
  | _, [] => []
  | e :: es, b :: bs => if b then e :: maskEdges es bs else maskEdges es bs

/-- Number of `true` entries in a Boolean mask. -/
def countTrue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

/-- One step of BFS reachability along undirected edges `es`. -/
def stepReach (es : List (Nat × Nat)) (S : List Nat) : List Nat :=
  S ++ es.filterMap (fun e =>
    if e.1 ∈ S && !(e.2 ∈ S) then some e.2
    else if e.2 ∈ S && !(e.1 ∈ S) then some e.1
    else none)

/-- `k`-step reachability from `v0` along undirected edges `es`. -/
def reachFrom (es : List (Nat × Nat)) (v0 : Nat) : Nat → List Nat
  | 0 => [v0]
  | k + 1 => stepReach es (reachFrom es v0 k)

/-- Decidable connectivity check on `verts` using undirected edges `es`. -/
def isConnectedB (verts : List Nat) (es : List (Nat × Nat)) : Bool :=
  match verts with
  | [] => true
  | v0 :: rest =>
    let R := reachFrom es v0 verts.length
    rest.all (fun v => decide (v ∈ R))

/-- Decidable spanning-tree check for an edge mask on `H`:
    `|T| + 1 = |V(H)|` and `(V(H), T)` is connected. -/
def isSpanningTreeB (H : EGraph) (mask : List Bool) : Bool :=
  decide (countTrue mask + 1 = H.verts.length) &&
  isConnectedB H.verts (maskEdges H.edges mask)

/-- Product of `α[i]` over all cotree edges (`mask[i] = false`). -/
def cotreeProd : List Bool → List Int → Int
  | [], _ => 1
  | _, [] => 1
  | b :: bs, a :: as => (if b then 1 else a) * cotreeProd bs as

/-- The Kirchhoff (first Symanzik / spanning-tree) polynomial `Ψ_H(α)` over `ℤ`. -/
def kirchhoffPoly (H : EGraph) (α : List Int) : Int :=
  sumZ (allMasks H.edges.length) (fun mask =>
    if isSpanningTreeB H mask then cotreeProd mask α else 0)

/-- Sum of `f α` over all `α ∈ {0, ..., p - 1}^m`. -/
def sumTuple (p : Nat) : Nat → (List Int → Int) → Int
  | 0, f => f []
  | m + 1, f => sumRange p (fun x => sumTuple p m (fun rest => f ((x : Int) :: rest)))

theorem sumTuple_congr {p m : Nat} {f g : List Int → Int}
    (h : ∀ α, α.length = m → f α = g α) :
    sumTuple p m f = sumTuple p m g := by
  induction m generalizing f g with
  | zero => exact h [] rfl
  | succ m ih =>
    simp only [sumTuple]
    apply sumZ_congr
    intro x _
    exact ih (fun rest hlen => h ((x : Int) :: rest) (by simp [hlen]))

theorem sumTuple_add (p m : Nat) (f g : List Int → Int) :
    sumTuple p m (fun α => f α + g α) = sumTuple p m f + sumTuple p m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [sumTuple]
    have h1 : sumRange p (fun x => sumTuple p m (fun rest => f ((x : Int) :: rest) + g ((x : Int) :: rest))) =
        sumRange p (fun x => sumTuple p m (fun rest => f ((x : Int) :: rest)) +
          sumTuple p m (fun rest => g ((x : Int) :: rest))) :=
      sumZ_congr (fun x _ => ih _ _)
    rw [h1]
    exact sumZ_add (List.range p) _ _

theorem sumTuple_mul_left (p m : Nat) (c : Int) (f : List Int → Int) :
    sumTuple p m (fun α => c * f α) = c * sumTuple p m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [sumTuple]
    have h1 : sumRange p (fun x => sumTuple p m (fun rest => c * f ((x : Int) :: rest))) =
        sumRange p (fun x => c * sumTuple p m (fun rest => f ((x : Int) :: rest))) :=
      sumZ_congr (fun x _ => ih _)
    rw [h1]
    exact sumZ_mul_left (List.range p) c _

theorem sumTuple_mod_congr (p m : Nat) (M : Int) (f g : List Int → Int)
    (h : ∀ α, α.length = m → f α % M = g α % M) :
    sumTuple p m f % M = sumTuple p m g % M := by
  induction m generalizing f g with
  | zero => exact h [] rfl
  | succ m ih =>
    simp only [sumTuple]
    apply sumZ_mod_congr
    intro x _
    exact ih _ _ (fun rest hlen => h ((x : Int) :: rest) (by simp [hlen]))

theorem sumTuple_dvd (p m : Nat) (M : Int) (f : List Int → Int)
    (h : ∀ α, α.length = m → M ∣ f α) : M ∣ sumTuple p m f := by
  induction m generalizing f with
  | zero => exact h [] rfl
  | succ m ih =>
    simp only [sumTuple]
    apply sumZ_dvd
    intro x _
    exact ih _ (fun rest hlen => h ((x : Int) :: rest) (by simp [hlen]))

theorem sumTuple_swap_sumZ {α : Type u} (p m : Nat) (l : List α) (f : α → List Int → Int) :
    sumTuple p m (fun x => sumZ l (fun a => f a x)) =
    sumZ l (fun a => sumTuple p m (fun x => f a x)) := by
  induction l with
  | nil =>
    simp only [sumZ_nil]
    clear f
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [sumTuple, ih]
      exact sumRange_zero p
  | cons a as ih =>
    simp only [sumZ_cons, sumTuple_add, ih]

/-- The 3D Legendre–Kirchhoff sum `S_p(H) := ∑_{α ∈ F_p^{E(H)}} χ_p(Ψ_H(α))`. -/
def legendreSum (p : Nat) (H : EGraph) : Int :=
  sumTuple p H.edges.length (fun α => chi p (kirchhoffPoly H α))

/-- The 3D Legendre–Kirchhoff sum `S_p(G, v) := S_p(G \ v)` of an `MGraph`. -/
def legendreSumGraph (p : Nat) (G : MGraph) (v : Nat) : Int :=
  legendreSum p (deleteVertexEGraph G v)

/-- The 3D Legendre–Kirchhoff invariant `Λ_p(G, v) ∈ {0, ..., p - 1}`:
    `Λ_p(G, v) := ((-1)^(((p+1)/2) * |V(G)|) * (S_p(G, v) / p)) mod p`. -/
def lambdaInv (p : Nat) (G : MGraph) (v : Nat) : Int :=
  (((-1 : Int) ^ (((p + 1) / 2) * G.verts.length)) * (legendreSumGraph p G v / (p : Int))) % (p : Int)

/-! ## Section 3: Universal Divisibility by `p` (`p_dvd_legendreSum`, `p_dvd_legendre_sum`) -/

/-- Product of `k` cotree monomials has degree at most `k` in EVERY variable.
    Hence for any `k < p - 1` and `m ≥ 1`, its sum over `F_p^m` is divisible by `p`! -/
theorem sumTuple_cotree_pow_dvd {p : Nat} (hp : IsPrime p) :
    ∀ (m k : Nat), 1 ≤ m → k < p - 1 →
      ∀ (masks : List (List Bool)), masks.length = k →
        (p : Int) ∣ sumTuple p m (fun α => prodZ masks (fun mask => cotreeProd mask α)) := by
  intro m k hm hk masks hlen
  cases m with
  | zero => omega
  | succ m' =>
    -- Factor out the first variable `x = α[0]`!
    -- For each `mask`, `cotreeProd mask (x :: rest) = (if mask.headD true then 1 else x) * cotreeProd mask.tail rest`
    -- Wait: let `c = #{mask ∈ masks : mask.head? = some false} ≤ k < p - 1`.
    -- Then `prodZ masks (fun mask => cotreeProd mask (x :: rest)) = x^c * prodZ masks (fun mask => cotreeProd mask.tail rest)`!
    let c := (masks.filter (fun mask => match mask with | false :: _ => true | _ => false)).length
    have hc_le : c ≤ masks.length := List.length_filter_le _ _
    have hc_lt : c < p - 1 := by omega
    have hfactor : ∀ (x : Int) (rest : List Int),
        prodZ masks (fun mask => cotreeProd mask (x :: rest)) =
        x ^ c * prodZ masks (fun mask => match mask with | _ :: bs => cotreeProd bs rest | [] => 1) := by
      intro x rest
      clear hlen hc_le hc_lt hm hk
      induction masks with
      | nil => simp [c]
      | cons mask ms ih =>
        cases mask with
        | nil =>
          simp only [c, List.filter_cons, prodZ_cons, cotreeProd, Int.one_mul] at ih ⊢
          exact ih
        | cons b bs =>
          cases b with
          | true =>
            simp only [c, List.filter_cons, prodZ_cons, cotreeProd, ↓reduceIte, Int.one_mul,
              Bool.false_eq_true] at ih ⊢
            rw [ih]
            ac_rfl
          | false =>
            simp only [c, List.filter_cons, List.length_cons, prodZ_cons, cotreeProd,
              Bool.false_eq_true, ↓reduceIte, Int.pow_succ] at ih ⊢
            rw [ih]
            ac_rfl
    simp only [sumTuple]
    have hcongr : sumRange p (fun x => sumTuple p m' (fun rest => prodZ masks (fun mask => cotreeProd mask ((x : Int) :: rest)))) =
        sumRange p (fun x => (x : Int) ^ c * sumTuple p m' (fun rest => prodZ masks (fun mask => match mask with | _ :: bs => cotreeProd bs rest | [] => 1))) := by
      apply sumZ_congr; intro x _
      rw [← sumTuple_mul_left]
      apply sumTuple_congr; intro rest _
      exact hfactor (x : Int) rest
    rw [hcongr]
    unfold sumRange
    rw [sumZ_mul_right]
    obtain ⟨q, hq⟩ := sum_pow_mod_p_eq_zero hp hc_lt
    unfold sumRange at hq
    exact ⟨q * _, by rw [hq, Int.mul_assoc]⟩

/-- Expansion of `(sumZ l f)^k` as a sum over `k`-tuples from `l`. -/
def allTuples {α : Type u} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => l.flatMap (fun a => (allTuples l k).map (a :: ·))

theorem sumZ_pow_eq_sumZ_allTuples {α : Type u} (l : List α) (f : α → Int) (k : Nat) :
    (sumZ l f) ^ k = sumZ (allTuples l k) (fun t => prodZ t f) := by
  induction k with
  | zero => simp [allTuples]
  | succ k ih =>
    rw [Int.pow_succ, ih, Int.mul_comm]
    -- `sumZ l f * sumZ (allTuples l k) (prodZ · f) = sumZ (l.flatMap ...) (prodZ · f)`
    have hflat : ∀ (m : List α),
        sumZ m f * sumZ (allTuples l k) (fun t => prodZ t f) =
        sumZ (m.flatMap (fun a => (allTuples l k).map (a :: ·))) (fun t => prodZ t f) := by
      intro m
      induction m with
      | nil => simp
      | cons a as ihas =>
        simp only [sumZ_cons, Int.add_mul, List.flatMap_cons, sumZ_append, ← ihas]
        congr 1
        clear ihas ih
        induction (allTuples l k) with
        | nil => simp
        | cons t ts iht =>
          simp only [List.map_cons, sumZ_cons, prodZ_cons, Int.mul_add, iht]
    exact hflat l

theorem allTuples_length {α : Type u} (l : List α) (k : Nat) :
    ∀ t ∈ allTuples l k, t.length = k := by
  induction k with
  | zero => intro t ht; simp [allTuples] at ht; subst ht; rfl
  | succ k ih =>
    intro t ht
    simp only [allTuples, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨a, _, t', ht', rfl⟩ := ht
    simp [ih t' ht']

/-- **Theorem (`p_dvd_legendreSum`):**
    For EVERY odd prime `p` and EVERY multigraph `H` with at least 1 edge (`1 ≤ H.edges.length`),
    `p` divides the 3D Legendre–Kirchhoff sum `S_p(H)`. -/
theorem p_dvd_legendreSum {p : Nat} (hp : IsOddPrime p) {H : EGraph} (he : 1 ≤ H.edges.length) :
    (p : Int) ∣ legendreSum p H := by
  have hge3 := hp.ge3
  have hk_lt : (p - 1) / 2 < p - 1 := by omega
  apply Int.dvd_of_emod_eq_zero
  unfold legendreSum
  rw [sumTuple_mod_congr p H.edges.length (p : Int)
    (fun α => chi p (kirchhoffPoly H α))
    (fun α => (kirchhoffPoly H α) ^ ((p - 1) / 2))
    (fun α _ => chi_congr_pow hp _)]
  -- Express `kirchhoffPoly H α` as `sumZ trees (cotreeProd · α)`
  let trees := (allMasks H.edges.length).filter (fun mask => isSpanningTreeB H mask)
  have hkirch : ∀ α, kirchhoffPoly H α = sumZ trees (fun mask => cotreeProd mask α) := by
    intro α
    unfold kirchhoffPoly
    exact sumZ_ite_eq_filter (allMasks H.edges.length) (fun mask => isSpanningTreeB H mask)
      (fun mask => cotreeProd mask α)
  have hpow : sumTuple p H.edges.length (fun α => (kirchhoffPoly H α) ^ ((p - 1) / 2)) =
      sumZ (allTuples trees ((p - 1) / 2)) (fun ts =>
        sumTuple p H.edges.length (fun α => prodZ ts (fun mask => cotreeProd mask α))) := by
    rw [← sumTuple_swap_sumZ]
    apply sumTuple_congr; intro α _
    rw [hkirch α, sumZ_pow_eq_sumZ_allTuples]
  rw [hpow]
  apply Int.emod_eq_zero_of_dvd
  apply sumZ_dvd
  intro ts hts
  exact sumTuple_cotree_pow_dvd hp.1 H.edges.length ((p - 1) / 2) he hk_lt ts
    (allTuples_length trees ((p - 1) / 2) ts hts)

/-- Helper: a 6-regular loopless multigraph on `≥ 3` vertices has at least 1 edge after deleting `v`. -/
theorem deleteVertexEGraph_edges_pos {G : MGraph} (h6 : G.isRegular 6) (hv_len : 3 ≤ G.verts.length)
    {v : Nat} (hv : v ∈ G.verts) :
    1 ≤ (deleteVertexEGraph G v).edges.length := by
  let L := G.verts.erase v
  have hL_len : L.length = G.verts.length - 1 := by
    have := List.length_erase_of_mem hv
    have hpos : 0 < G.verts.length := List.length_pos_of_mem hv
    omega
  match hL : L with
  | [] => simp at hL_len; omega
  | [_] => simp at hL_len; omega
  | u₁ :: u₂ :: rest =>
    have hndL : L.Nodup := G.nodup.erase v
    rw [hL] at hndL
    have hu1_mem : u₁ ∈ L := by rw [hL]; exact List.mem_cons_self ..
    have hu2_mem : u₂ ∈ L := by rw [hL]; exact List.mem_cons_of_mem u₁ (List.mem_cons_self ..)
    have hu1_G : u₁ ∈ G.verts := List.mem_of_mem_erase hu1_mem
    have hu2_G : u₂ ∈ G.verts := List.mem_of_mem_erase hu2_mem
    have hu1_ne_u2 : u₁ ≠ u₂ := fun h => (List.nodup_cons.mp hndL).1 (h ▸ List.mem_cons_self ..)
    have hex : ∃ a ∈ L, ∃ b ∈ L, 1 ≤ G.m a b := by
      apply Classical.byContradiction
      intro hnone
      have hzero : ∀ a ∈ L, ∀ b ∈ L, G.m a b = 0 := by
        intro a ha b hb
        match h : G.m a b with
        | 0 => rfl
        | k + 1 => exact absurd ⟨a, ha, b, hb, by omega⟩ hnone
      have hmu1 : G.m u₁ v = 6 := by
        have hdeg := h6 u₁ hu1_G
        unfold deg at hdeg
        rw [← sumMap_erase hv] at hdeg
        have hrest0 : sumMap (G.verts.erase v) (fun w => G.m u₁ w) = 0 := by
          apply sumMap_eq_zero_iff.mpr; intro w hw; exact hzero u₁ hu1_mem w hw
        omega
      have hmu2 : G.m u₂ v = 6 := by
        have hdeg := h6 u₂ hu2_G
        unfold deg at hdeg
        rw [← sumMap_erase hv] at hdeg
        have hrest0 : sumMap (G.verts.erase v) (fun w => G.m u₂ w) = 0 := by
          apply sumMap_eq_zero_iff.mpr; intro w hw; exact hzero u₂ hu2_mem w hw
        omega
      have hdegv := h6 v hv
      unfold deg at hdegv
      have hle : G.m v u₁ + G.m v u₂ ≤ sumMap G.verts (fun w => G.m v w) := by
        rw [← sumMap_erase hu1_G]
        have hu2_er : u₂ ∈ G.verts.erase u₁ := (List.mem_erase_of_ne hu1_ne_u2.symm).mpr hu2_G
        have h1 : G.m v u₂ ≤ sumMap (G.verts.erase u₁) (fun w => G.m v w) :=
          le_sumMap_of_mem (f := fun w => G.m v w) hu2_er
        omega
      rw [G.symm v u₁, G.symm v u₂, hmu1, hmu2] at hle
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := hex
    have hflat_le : ∀ (xs : List Nat) (u w : Nat), w ∈ xs →
        G.m u w ≤ (xs.flatMap (fun z => List.replicate (G.m u z) (u, z))).length := by
      intro xs u w hw
      induction xs with
      | nil => simp at hw
      | cons y ys ihy =>
        simp only [List.flatMap_cons, List.length_append, List.length_replicate]
        cases List.mem_cons.mp hw with
        | inl hwy => subst hwy; omega
        | inr hwys => have := ihy hwys; omega
    have haux : ∀ (M : List Nat), M.Nodup → (∃ a' ∈ M, ∃ b' ∈ M, 1 ≤ G.m a' b') →
        1 ≤ (mgraphEdgesAux G M).length := by
      intro M hndM hexM
      induction M with
      | nil => obtain ⟨a', ha', _⟩ := hexM; simp at ha'
      | cons x xs ih =>
        have hnd_x := List.nodup_cons.mp hndM
        obtain ⟨a', ha', b', hb', hab'⟩ := hexM
        simp only [mgraphEdgesAux, List.length_append]
        cases List.mem_cons.mp ha' with
        | inl hax =>
          subst hax
          cases List.mem_cons.mp hb' with
          | inl hbx => subst hbx; have hloop := G.loopless b'; omega
          | inr hbxs =>
            have hle := hflat_le xs a' b' hbxs
            omega
        | inr haxs =>
          cases List.mem_cons.mp hb' with
          | inl hbx =>
            subst hbx
            have hle := hflat_le xs b' a' haxs
            rw [G.symm b' a'] at hle
            omega
          | inr hbxs =>
            have := ih hnd_x.2 ⟨a', haxs, b', hbxs, hab'⟩
            omega
    change 1 ≤ (mgraphEdgesAux G L).length
    exact haux L (G.nodup.erase v) ⟨a, ha, b, hb, hab⟩

/-- **Proposition 2.1 (`p_dvd_legendre_sum`):**
    For every 6-regular loopless multigraph `G` with `|V(G)| ≥ 3`, every `v ∈ G.verts`,
    and every odd prime `p`, `p ∣ S_p(G, v)`. -/
theorem p_dvd_legendre_sum {p : Nat} (hp : IsOddPrime p) {G : MGraph}
    (h6 : G.isRegular 6) (hv_len : 3 ≤ G.verts.length) {v : Nat} (hv : v ∈ G.verts) :
    (p : Int) ∣ legendreSumGraph p G v :=
  p_dvd_legendreSum hp (deleteVertexEGraph_edges_pos h6 hv_len hv)

/-! ## Section 4: Exact Closed Form on `K₃⁽³⁾` (`legendre_sum_K3_triple`, `lambda_K3_triple`) -/

/-- The 3-vertex 6-regular multigraph `K₃⁽³⁾` (triple edges between `{0, 1, 2}`). -/
def K3_triple : MGraph where
  verts := [0, 1, 2]
  nodup := by decide
  m u v := if u < 3 && v < 3 && u != v then 3 else 0
  loopless u := by simp
  symm u v := by
    by_cases h1 : u < 3 <;> by_cases h2 : v < 3 <;> by_cases h3 : u = v <;>
      simp [h1, h2, h3, Ne.symm]
  supported u v h := by
    have h1 : u < 3 := by
      by_cases hu : u < 3; exact hu; simp [hu] at h
    have h2 : v < 3 := by
      by_cases hv : v < 3; exact hv; simp [hv] at h
    constructor
    · match u, h1 with | 0, _ | 1, _ | 2, _ => decide
    · match v, h2 with | 0, _ | 1, _ | 2, _ => decide

theorem K3_triple_is6Reg : K3_triple.isRegular 6 := by
  intro u hu
  have hcheck : ∀ x ∈ [0, 1, 2], K3_triple.deg x = 6 := by decide
  exact hcheck u hu

/-- Explicit Kirchhoff polynomial of `K₃⁽³⁾ \ {2}`: `a₁ a₂ + a₂ a₃ + a₃ a₁`. -/
theorem kirchhoff_K3_triple_del2 (a1 a2 a3 : Int) :
    kirchhoffPoly (deleteVertexEGraph K3_triple 2) [a1, a2, a3] =
    a1 * a2 + a2 * a3 + a3 * a1 := by
  unfold kirchhoffPoly
  rw [sumZ_ite_eq_filter]
  have htrees : (allMasks (deleteVertexEGraph K3_triple 2).edges.length).filter
      (fun mask => isSpanningTreeB (deleteVertexEGraph K3_triple 2) mask) =
      [[false, false, true], [false, true, false], [true, false, false]] := by decide
  rw [htrees]
  simp only [sumZ, cotreeProd, ↓reduceIte, Bool.false_eq_true, Int.one_mul, Int.mul_one, Int.add_zero]
  rw [Int.mul_comm a1 a3]
  omega

/-- **Proposition 2.2 (`legendre_sum_K3_triple`):**
    For EVERY odd prime `p`,
    `S_p(K₃⁽³⁾, 2) = p * (p - 1) * χ_p(-1)`. -/
theorem legendre_sum_K3_triple {p : Nat} (hp : IsOddPrime p) :
    legendreSumGraph p K3_triple 2 = (p : Int) * ((p - 1 : Nat) : Int) * chi p (-1) := by
  have hp_pos := hp.pos
  have hge3 := hp.ge3
  unfold legendreSumGraph legendreSum
  have hlen : (deleteVertexEGraph K3_triple 2).edges.length = 3 := by decide
  rw [hlen]
  simp only [sumTuple]
  have hcongr : sumRange p (fun a1 => sumRange p (fun a2 => sumRange p (fun a3 =>
      chi p (kirchhoffPoly (deleteVertexEGraph K3_triple 2) [(a1 : Int), (a2 : Int), (a3 : Int)])))) =
      sumRange p (fun a1 => sumRange p (fun a2 => sumRange p (fun a3 =>
        chi p (((a1 : Int) + (a2 : Int)) * (a3 : Int) + (a1 : Int) * (a2 : Int))))) := by
    apply sumZ_congr; intro a1 _
    apply sumZ_congr; intro a2 _
    apply sumZ_congr; intro a3 _
    rw [kirchhoff_K3_triple_del2]
    have halg : (a1 : Int) * (a2 : Int) + (a2 : Int) * (a3 : Int) + (a3 : Int) * (a1 : Int) =
        ((a1 : Int) + (a2 : Int)) * (a3 : Int) + (a1 : Int) * (a2 : Int) := by
      rw [Int.add_mul, Int.mul_comm (a3 : Int) (a1 : Int)]; omega
    rw [halg]
  rw [hcongr]
  -- Evaluate the inner sum over `a3`: vanishes when `(a1 + a2) % p ≠ 0`, equals `p * chi(-a1²)` when `(a1 + a2) % p = 0`.
  have hinner : ∀ a1 < p, ∀ a2 < p,
      sumRange p (fun a3 => chi p (((a1 : Int) + (a2 : Int)) * (a3 : Int) + (a1 : Int) * (a2 : Int))) =
      if ((a1 : Int) + (a2 : Int)) % (p : Int) = 0 then (p : Int) * chi p (-((a1 : Int) * (a1 : Int))) else 0 := by
    intro a1 ha1 a2 ha2
    by_cases hsum : ((a1 : Int) + (a2 : Int)) % (p : Int) = 0
    · rw [if_pos hsum]
      have hterm : sumRange p (fun a3 => chi p (((a1 : Int) + (a2 : Int)) * (a3 : Int) + (a1 : Int) * (a2 : Int))) =
          sumRange p (fun _ => chi p (-((a1 : Int) * (a1 : Int)))) := by
        apply sumZ_congr; intro a3 _
        apply chi_congr
        rw [Int.add_emod, Int.mul_emod, hsum, Int.zero_mul, Int.zero_emod, Int.zero_add, Int.emod_emod]
        -- Show `(a1 * a2) % p = (- (a1 * a1)) % p` from `(a1 + a2) % p = 0`
        have ha2_eq : (a2 : Int) % (p : Int) = (-(a1 : Int)) % (p : Int) := by
          obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hsum
          have : (a2 : Int) = -(a1 : Int) + (p : Int) * k := by omega
          rw [this, Int.add_mul_emod_self_left]
        rw [Int.mul_emod, ha2_eq, ← Int.mul_emod, Int.mul_neg]
      rw [hterm]
      unfold sumRange
      rw [sumZ_const, List.length_range]
    · rw [if_neg hsum]
      exact sum_chi_linear hp hsum ((a1 : Int) * (a2 : Int))
  have hmid : ∀ a1 < p,
      sumRange p (fun a2 => sumRange p (fun a3 =>
        chi p (((a1 : Int) + (a2 : Int)) * (a3 : Int) + (a1 : Int) * (a2 : Int)))) =
      (p : Int) * chi p (-((a1 : Int) * (a1 : Int))) := by
    intro a1 ha1
    let a2_0 := modNat p (-(a1 : Int))
    have ha2_lt : a2_0 < p := modNat_lt hp_pos _
    have hiff : ∀ a2 < p, ((a1 : Int) + (a2 : Int)) % (p : Int) = 0 ↔ a2 = a2_0 := by
      intro a2 ha2
      constructor
      · intro h
        have hdvd : (p : Int) ∣ ((a2 : Int) - (a2_0 : Int)) := by
          apply Int.dvd_of_emod_eq_zero
          rw [Int.sub_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.sub_emod]
          have : (a2 : Int) - -(a1 : Int) = (a1 : Int) + (a2 : Int) := by omega
          rw [this, h]
        have := int_eq_zero_of_dvd_of_lt hp_pos hdvd (by omega) (by omega)
        omega
      · rintro rfl
        rw [Int.add_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.add_emod]
        have : (a1 : Int) + -(a1 : Int) = 0 := by omega
        rw [this]; simp
    have hcongr2 : sumRange p (fun a2 => sumRange p (fun a3 =>
        chi p (((a1 : Int) + (a2 : Int)) * (a3 : Int) + (a1 : Int) * (a2 : Int)))) =
        sumRange p (fun a2 => if a2 = a2_0 then (p : Int) * chi p (-((a1 : Int) * (a1 : Int))) else 0) := by
      apply sumZ_congr; intro a2 ha2
      have ha2lt := List.mem_range.mp ha2
      rw [hinner a1 ha1 a2 ha2lt]
      by_cases h2 : a2 = a2_0
      · subst h2; simp [(hiff a2_0 ha2_lt).mpr rfl]
      · have hne : ((a1 : Int) + (a2 : Int)) % (p : Int) ≠ 0 := fun h => h2 ((hiff a2 ha2lt).mp h)
        simp [h2, hne]
    rw [hcongr2]
    have hind : ∀ (n j : Nat) (v : Int), j < n → sumRange n (fun x => if x = j then v else 0) = v := by
      intro n j v hj
      induction n with
      | zero => omega
      | succ m ihm =>
        unfold sumRange
        rw [List.range_succ, sumZ_append, sumZ_cons, sumZ_nil, Int.add_zero]
        by_cases hjm : j = m
        · subst hjm
          have h0 : sumZ (List.range j) (fun x => if x = j then v else 0) = 0 := by
            have : sumZ (List.range j) (fun x => if x = j then v else 0) = sumZ (List.range j) (fun _ => 0) :=
              sumZ_congr (fun x hx => by simp [Nat.ne_of_lt (List.mem_range.mp hx)])
            rw [this, sumZ_zero]
          simp [h0]
        · have ihv := ihm (by omega); unfold sumRange at ihv; rw [ihv]; simp [Ne.symm hjm]
    exact hind p a2_0 _ ha2_lt
  have houter : sumRange p (fun a1 => sumRange p (fun a2 => sumRange p (fun a3 =>
      chi p (((a1 : Int) + (a2 : Int)) * (a3 : Int) + (a1 : Int) * (a2 : Int))))) =
      sumRange p (fun a1 => (p : Int) * chi p (-((a1 : Int) * (a1 : Int)))) :=
    sumZ_congr (fun a1 ha1 => hmid a1 (List.mem_range.mp ha1))
  rw [houter, sumRange_eq_zero_add_nz hp_pos]
  have h0 : (p : Int) * chi p (-(((0 : Nat) : Int) * ((0 : Nat) : Int))) = 0 := by
    simp [chi_zero hp]
  rw [h0, Int.zero_add]
  have hnz : sumRangeNZ p (fun a1 => (p : Int) * chi p (-((a1 : Int) * (a1 : Int)))) =
      sumRangeNZ p (fun _ => (p : Int) * chi p (-1)) := by
    apply sumZ_congr; intro a1 ha1
    rw [List.mem_filter] at ha1
    have ha1lt := List.mem_range.mp ha1.1
    have ha1ne : a1 ≠ 0 := by simpa [bne] using ha1.2
    have ha1nz : (a1 : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [chi_neg hp, chi_sq hp, if_neg ha1nz, Int.mul_one]
  rw [hnz]
  unfold sumRangeNZ
  rw [sumZ_const, length_rangeNZ hp_pos]
  ac_rfl

/-- Corollary: `p ∣ S_p(K₃⁽³⁾, 2)` for every odd prime `p`. -/
theorem p_dvd_legendre_sum_K3_triple {p : Nat} (hp : IsOddPrime p) :
    (p : Int) ∣ legendreSumGraph p K3_triple 2 := by
  rw [legendre_sum_K3_triple hp]
  exact ⟨((p - 1 : Nat) : Int) * chi p (-1), by ac_rfl⟩

/-- **Corollary (`lambda_K3_triple`):**
    For EVERY odd prime `p`, `Λ_p(K₃⁽³⁾, 2) = 1`. -/
theorem lambda_K3_triple {p : Nat} (hp : IsOddPrime p) :
    lambdaInv p K3_triple 2 = 1 := by
  have hge3 := hp.ge3
  have hp_pos := hp.pos
  have hodd := hp.2
  unfold lambdaInv
  rw [legendre_sum_K3_triple hp]
  have hdiv : ((p : Int) * ((p - 1 : Nat) : Int) * chi p (-1)) / (p : Int) =
      ((p - 1 : Nat) : Int) * chi p (-1) := by
    rw [Int.mul_assoc, Int.mul_ediv_cancel_left _ (by omega : (p : Int) ≠ 0)]
  rw [hdiv]
  change ((-1 : Int) ^ (((p + 1) / 2) * 3) * (((p - 1 : Nat) : Int) * chi p (-1))) % (p : Int) = 1
  rw [chi_neg_one hp]
  -- `(-1)^(((p+1)/2)*3) * (-1)^((p-1)/2) = (-1)^(2p + 1) = -1`!
  have hpow_neg1 : (-1 : Int) ^ (((p + 1) / 2) * 3) * (-1 : Int) ^ ((p - 1) / 2) = -1 := by
    have hpow_add : ∀ (a : Int) (m n : Nat), a ^ m * a ^ n = a ^ (m + n) := by
      intro a m n
      induction n with
      | zero => simp
      | succ n ih => rw [Int.pow_succ, ← Int.mul_assoc, ih, ← Int.pow_succ]; rfl
    rw [hpow_add]
    have hexp : ((p + 1) / 2) * 3 + (p - 1) / 2 = 2 * p + 1 := by omega
    rw [hexp, Int.pow_succ]
    have heven : ∀ m : Nat, (-1 : Int) ^ (2 * m) = 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        have : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [this, Int.pow_succ, Int.pow_succ, ih]
        rfl
    rw [heven p]; rfl
  have hrearr : (-1 : Int) ^ (((p + 1) / 2) * 3) * (((p - 1 : Nat) : Int) * (-1 : Int) ^ ((p - 1) / 2)) =
      ((-1 : Int) ^ (((p + 1) / 2) * 3) * (-1 : Int) ^ ((p - 1) / 2)) * ((p - 1 : Nat) : Int) := by
    ac_rfl
  rw [hrearr, hpow_neg1]
  have hmod : ((-1 : Int) * ((p - 1 : Nat) : Int)) = 1 + (p : Int) * (-1) := by omega
  rw [hmod, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-! ## Section 5: Algebraic Local `YY-Δ` Invariance Mod `p²` -/

/-- Local `Y`-star Kirchhoff polynomial in the 6 double-star variables `(a₁, a₂, b₁, b₂, c₁, c₂)`
    with 5 external spanning-forest coefficients `(G₀, Gᵤ, G_w, G_z, G₁₁₁)`. -/
def psiY (G0 Gu Gw Gz G111 a1 a2 b1 b2 c1 c2 : Int) : Int :=
  let Qa := a1 + a2; let Qb := b1 + b2; let Qc := c1 + c2
  let Pa := a1 * a2; let Pb := b1 * b2; let Pc := c1 * c2
  Qa * Qb * Qc * G111 + Pa * Qb * Qc * Gu + Qa * Pb * Qc * Gw + Qa * Qb * Pc * Gz +
    (Pa * Pb * Qc + Pb * Pc * Qa + Pc * Pa * Qb) * G0

/-- Local `Δ`-triangle Kirchhoff polynomial in the 3 triangle variables `(eᵤ, e_w, e_z)`. -/
def psiDelta (G0 Gu Gw Gz G111 eu ew ez : Int) : Int :=
  (eu + ew + ez) * G111 + ew * ez * Gu + ez * eu * Gw + eu * ew * Gz + eu * ew * ez * G0

/-- Local `Y`-side Legendre sum over `F_p⁶`. -/
def sumPsiY (p : Nat) (G0 Gu Gw Gz G111 : Int) : Int :=
  sumRange p (fun a1 => sumRange p (fun a2 =>
    sumRange p (fun b1 => sumRange p (fun b2 =>
      sumRange p (fun c1 => sumRange p (fun c2 =>
        chi p (psiY G0 Gu Gw Gz G111 a1 a2 b1 b2 c1 c2)))))))

/-- Local `Δ`-side Legendre sum over `F_p³`. -/
def sumPsiDelta (p : Nat) (G0 Gu Gw Gz G111 : Int) : Int :=
  sumRange p (fun eu => sumRange p (fun ew => sumRange p (fun ez =>
    chi p (psiDelta G0 Gu Gw Gz G111 eu ew ez))))

/-- Helper: `chi p (invMod p a) = chi p a` for `a % p ≠ 0`. -/
theorem chi_invMod {p : Nat} (hp : IsOddPrime p) {a : Int} (ha : a % (p : Int) ≠ 0) :
    chi p (invMod p a : Int) = chi p a := by
  have hmul := mul_invMod_mod hp.1 ha
  have h1 : chi p (a * (invMod p a : Int)) = 1 := by
    rw [← chi_mod, hmul, chi_mod, chi_one hp]
  rw [chi_mul hp] at h1
  rcases chi_values (p := p) a with h0 | h1a | hm1a
  · exact absurd ((chi_eq_zero_iff hp a).mp h0) ha
  · rw [h1a] at h1 ⊢; omega
  · rw [hm1a] at h1 ⊢; omega

/-- Helper: summing an indicator `if y = z then v else 0` over a nodup list containing `z` gives `v`. -/
theorem sumZ_single {α : Type u} [DecidableEq α] {m : List α} {z : α} (v : Int)
    (hnd : m.Nodup) (hz : z ∈ m) :
    sumZ m (fun y => if y = z then v else 0) = v := by
  induction m with
  | nil => simp at hz
  | cons a as ih =>
    have hnd_a := List.nodup_cons.mp hnd
    simp only [sumZ_cons]
    by_cases haz : a = z
    · subst haz
      have h0 : sumZ as (fun y => if y = a then v else 0) = 0 := by
        have : sumZ as (fun y => if y = a then v else 0) = sumZ as (fun _ => 0) :=
          sumZ_congr (fun y hy => by
            have hne : y ≠ a := fun h => hnd_a.1 (h ▸ hy)
            simp [hne])
        rw [this, sumZ_zero]
      simp [h0]
    · have hz' : z ∈ as := by
        cases List.mem_cons.mp hz with
        | inl h => exact absurd h.symm haz
        | inr h => exact h
      simp [haz, ih hnd_a.2 hz']

/-- Helper: bijection `x ↦ invMod p x` on `{1, ..., p - 1}`. -/
theorem sumRangeNZ_inv {p : Nat} (hp : IsPrime p) (f : Nat → Int) :
    sumRangeNZ p (fun x => f (invMod p (x : Int))) = sumRangeNZ p f := by
  have hp_pos := hp.pos
  have hp2 := hp.1
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  let L := (List.range p).filter (fun x => x != 0)
  have hnd : L.Nodup := List.nodup_range.filter _
  have hmem : ∀ x ∈ L, invMod p (x : Int) ∈ L := by
    intro x hx
    rw [List.mem_filter] at hx ⊢
    have hxlt := List.mem_range.mp hx.1
    have hxne : x ≠ 0 := by simpa [bne] using hx.2
    have hxnz : (x : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    exact ⟨List.mem_range.mpr (invMod_lt hp_pos _), by simpa [bne] using invMod_ne_zero hp hxnz⟩
  have hinv_inv : ∀ x ∈ L, invMod p ((invMod p (x : Int) : Nat) : Int) = x := by
    intro x hx
    rw [List.mem_filter] at hx
    have hxlt := List.mem_range.mp hx.1
    have hxne : x ≠ 0 := by simpa [bne] using hx.2
    have hxnz : (x : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    let y := invMod p (x : Int)
    have hylt : y < p := invMod_lt hp_pos _
    have hyne : y ≠ 0 := invMod_ne_zero hp hxnz
    have hynz : (y : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    let z := invMod p (y : Int)
    have hzlt : z < p := invMod_lt hp_pos _
    have hxy := mul_invMod_mod hp hxnz
    have hyz := mul_invMod_mod hp hynz
    rw [h1mod] at hxy hyz
    -- `(x * y) % p = 1` and `(y * z) % p = 1` → `y * (z - x) ≡ 0 (mod p)` → `z = x`!
    have hdvd : (p : Int) ∣ (y : Int) * ((z : Int) - (x : Int)) := by
      apply Int.dvd_of_emod_eq_zero
      rw [Int.mul_sub, Int.sub_emod, Int.mul_comm (y : Int) (x : Int)]
      change (((y : Int) * (z : Int)) % (p : Int) - ((x : Int) * (y : Int)) % (p : Int)) % (p : Int) = 0
      rw [hyz, hxy]; simp
    rcases hp.dvd_mul_int hdvd with h1 | h2
    · exact absurd (Int.emod_eq_zero_of_dvd h1) hynz
    · have hzx := int_eq_zero_of_dvd_of_lt hp_pos h2 (by omega) (by omega)
      have hzeq : z = x := by omega
      exact hzeq
  exact sumZ_eq_of_bij hnd hnd (fun x => invMod p (x : Int)) (fun x => invMod p (x : Int))
    hmem hmem hinv_inv hinv_inv f

/-- Step 1: Collapsing a double edge `(a₁, a₂)` to `(Q, P) = (a₁ + a₂, a₁ * a₂)` with weight
    `1 + χ_p(Q² - 4P)`. -/
theorem sum_double_edge_collapse {p : Nat} (hp : IsOddPrime p) (F : Int → Int → Int)
    (hF : ∀ Q1 Q2 P1 P2 : Int, Q1 % (p : Int) = Q2 % (p : Int) → P1 % (p : Int) = P2 % (p : Int) →
      F Q1 P1 = F Q2 P2) :
    sumRange p (fun a1 => sumRange p (fun a2 => F ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)))) =
    sumRange p (fun Q => sumRange p (fun P =>
      (1 + chi p ((Q : Int) * (Q : Int) - 4 * (P : Int))) * F (Q : Int) (P : Int))) := by
  have hp_pos := hp.pos
  -- Rewrite each `F (a1 + a2) (a1 * a2)` as `∑_{Q, P} (if a1+a2 ≡ Q ∧ a1*a2 ≡ P then 1 else 0) * F Q P`
  have hpoint : ∀ a1 < p, ∀ a2 < p,
      F ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) =
      sumRange p (fun Q => sumRange p (fun P =>
        (if ((a1 : Int) + (a2 : Int)) % (p : Int) = (Q : Int) % (p : Int) ∧
            ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int)
         then 1 else 0) * F (Q : Int) (P : Int))) := by
    intro a1 _ a2 _
    let Q0 := modNat p ((a1 : Int) + (a2 : Int))
    let P0 := modNat p ((a1 : Int) * (a2 : Int))
    have hQ0_lt : Q0 < p := modNat_lt hp_pos _
    have hP0_lt : P0 < p := modNat_lt hp_pos _
    have hind : ∀ (n j : Nat) (v : Int), j < n → sumRange n (fun x => if x = j then v else 0) = v := by
      intro n j v hj
      induction n with
      | zero => omega
      | succ m ihm =>
        unfold sumRange
        rw [List.range_succ, sumZ_append, sumZ_cons, sumZ_nil, Int.add_zero]
        by_cases hjm : j = m
        · subst hjm
          have h0 : sumZ (List.range j) (fun x => if x = j then v else 0) = 0 := by
            have : sumZ (List.range j) (fun x => if x = j then v else 0) = sumZ (List.range j) (fun _ => 0) :=
              sumZ_congr (fun x hx => by simp [Nat.ne_of_lt (List.mem_range.mp hx)])
            rw [this, sumZ_zero]
          simp [h0]
        · have ihv := ihm (by omega); unfold sumRange at ihv; rw [ihv]; simp [Ne.symm hjm]
    have hQiff : ∀ Q < p, ((a1 : Int) + (a2 : Int)) % (p : Int) = (Q : Int) % (p : Int) ↔ Q = Q0 := by
      intro Q hQ
      rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ (Q : Int)) (by omega), ← modNat_coe hp_pos ((a1 : Int) + (a2 : Int))]
      constructor
      · intro h; change (Q0 : Int) = (Q : Int) at h; omega
      · rintro rfl; rfl
    have hPiff : ∀ P < p, ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int) ↔ P = P0 := by
      intro P hP
      rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ (P : Int)) (by omega), ← modNat_coe hp_pos ((a1 : Int) * (a2 : Int))]
      constructor
      · intro h; change (P0 : Int) = (P : Int) at h; omega
      · rintro rfl; rfl
    have hcongr1 : sumRange p (fun Q => sumRange p (fun P =>
          (if ((a1 : Int) + (a2 : Int)) % (p : Int) = (Q : Int) % (p : Int) ∧
              ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int)
           then (1 : Int) else 0) * F (Q : Int) (P : Int))) =
        sumRange p (fun Q => if Q = Q0 then sumRange p (fun P => if P = P0 then F (Q0 : Int) (P0 : Int) else 0) else 0) := by
      apply sumZ_congr; intro Q hQ
      have hQlt := List.mem_range.mp hQ
      by_cases hQQ : Q = Q0
      · subst hQQ
        simp only [↓reduceIte]
        apply sumZ_congr; intro P hP
        have hPlt := List.mem_range.mp hP
        by_cases hPP : P = P0
        · subst hPP
          have hq := (hQiff Q0 hQ0_lt).mpr rfl
          have hp' := (hPiff P0 hP0_lt).mpr rfl
          simp [hq, hp']
        · have hnp : ¬(((a1 : Int) + (a2 : Int)) % (p : Int) = (Q0 : Int) % (p : Int) ∧
              ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int)) :=
            fun h => hPP ((hPiff P hPlt).mp h.2)
          rw [if_neg hnp, if_neg hPP, Int.zero_mul]
      · simp only [hQQ, ↓reduceIte]
        have hnq : ∀ P, ¬(((a1 : Int) + (a2 : Int)) % (p : Int) = (Q : Int) % (p : Int) ∧
            ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int)) :=
          fun _ h => hQQ ((hQiff Q hQlt).mp h.1)
        have : sumRange p (fun P =>
            (if ((a1 : Int) + (a2 : Int)) % (p : Int) = (Q : Int) % (p : Int) ∧
                ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int)
             then (1 : Int) else 0) * F (Q : Int) (P : Int)) = sumRange p (fun _ => 0) :=
          sumZ_congr (fun P _ => by rw [if_neg (hnq P), Int.zero_mul])
        rw [this, sumRange_zero]
    rw [hcongr1, hind p Q0 _ hQ0_lt, hind p P0 _ hP0_lt]
    exact hF _ _ _ _ (by rw [modNat_coe hp_pos, Int.emod_emod]) (by rw [modNat_coe hp_pos, Int.emod_emod])
  have h1 : sumRange p (fun a1 => sumRange p (fun a2 => F ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)))) =
      sumRange p (fun a1 => sumRange p (fun a2 => sumRange p (fun Q => sumRange p (fun P =>
        (if ((a1 : Int) + (a2 : Int)) % (p : Int) = (Q : Int) % (p : Int) ∧
            ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int)
         then (1 : Int) else 0) * F (Q : Int) (P : Int))))) :=
    sumZ_congr (fun a1 ha1 => sumZ_congr (fun a2 ha2 => hpoint a1 (List.mem_range.mp ha1) a2 (List.mem_range.mp ha2)))
  rw [h1]
  unfold sumRange
  have hswap1 : sumZ (List.range p) (fun a1 => sumZ (List.range p) (fun a2 => sumZ (List.range p) (fun Q => sumZ (List.range p) (fun P =>
      (if ((a1 : Int) + (a2 : Int)) % (p : Int) = (Q : Int) % (p : Int) ∧
          ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int)
       then (1 : Int) else 0) * F (Q : Int) (P : Int))))) =
      sumZ (List.range p) (fun Q => sumZ (List.range p) (fun P =>
        sumZ (List.range p) (fun a1 => sumZ (List.range p) (fun a2 =>
          (if ((a1 : Int) + (a2 : Int)) % (p : Int) = (Q : Int) % (p : Int) ∧
              ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int)
           then (1 : Int) else 0) * F (Q : Int) (P : Int))))) := by
    have hs1 : ∀ a1 : Nat, sumZ (List.range p) (fun a2 => sumZ (List.range p) (fun Q => sumZ (List.range p) (fun P =>
        (if ((a1 : Int) + (a2 : Int)) % (p : Int) = (Q : Int) % (p : Int) ∧
            ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int)
         then (1 : Int) else 0) * F (Q : Int) (P : Int)))) =
        sumZ (List.range p) (fun Q => sumZ (List.range p) (fun P => sumZ (List.range p) (fun a2 =>
        (if ((a1 : Int) + (a2 : Int)) % (p : Int) = (Q : Int) % (p : Int) ∧
            ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int)
         then (1 : Int) else 0) * F (Q : Int) (P : Int)))) := by
      intro a1
      rw [sumZ_swap]
      apply sumZ_congr; intro Q _; rw [sumZ_swap]
    rw [sumZ_congr (fun a1 _ => hs1 a1)]
    rw [sumZ_swap]
    apply sumZ_congr; intro Q _; rw [sumZ_swap]
  rw [hswap1]
  apply sumZ_congr; intro Q _
  apply sumZ_congr; intro P _
  have hfac : sumZ (List.range p) (fun a1 => sumZ (List.range p) (fun a2 =>
      (if ((a1 : Int) + (a2 : Int)) % (p : Int) = (Q : Int) % (p : Int) ∧
          ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int)
       then (1 : Int) else 0) * F (Q : Int) (P : Int))) =
      (sumRange p (fun a1 => sumRange p (fun a2 =>
        if ((a1 : Int) + (a2 : Int)) % (p : Int) = (Q : Int) % (p : Int) ∧
           ((a1 : Int) * (a2 : Int)) % (p : Int) = (P : Int) % (p : Int)
        then 1 else 0))) * F (Q : Int) (P : Int) := by
    unfold sumRange
    rw [← sumZ_mul_right]
    apply sumZ_congr; intro a1 _
    rw [sumZ_mul_right]
  rw [hfac, count_sum_prod_eq hp (Q : Int) (P : Int)]

/-- Step 2: Weighted `Q ≠ 0` collapse:
    `∑_{Q=1}^{p-1} χ_p(Q) * (1 + χ_p(Q * (Q - 4R))) = -χ_p(-1) * χ_p(R)`. -/
theorem sum_Q_nz_chi_weight {p : Nat} (hp : IsOddPrime p) (R : Int) :
    sumRangeNZ p (fun Q => chi p (Q : Int) * (1 + chi p ((Q : Int) * ((Q : Int) - 4 * R)))) =
    -chi p (-1) * chi p R := by
  have hp_pos := hp.pos
  have hge3 := hp.ge3
  have h1 : sumRangeNZ p (fun Q => chi p (Q : Int) * (1 + chi p ((Q : Int) * ((Q : Int) - 4 * R)))) =
      sumRangeNZ p (fun Q => chi p (Q : Int)) +
      sumRangeNZ p (fun Q => chi p ((Q : Int) - 4 * R)) := by
    unfold sumRangeNZ
    rw [← sumZ_add]
    apply sumZ_congr; intro Q hQ
    rw [List.mem_filter] at hQ
    have hQlt := List.mem_range.mp hQ.1
    have hQne : Q ≠ 0 := by simpa [bne] using hQ.2
    have hQnz : (Q : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [Int.mul_add, Int.mul_one, ← chi_mul hp]
    have hassoc : (Q : Int) * ((Q : Int) * ((Q : Int) - 4 * R)) = ((Q : Int) * (Q : Int)) * ((Q : Int) - 4 * R) := by ac_rfl
    rw [hassoc, chi_mul hp, chi_sq hp, if_neg hQnz, Int.one_mul]
  rw [h1]
  have hs1 : sumRangeNZ p (fun Q => chi p (Q : Int)) = 0 := by
    have := sum_chi_eq_zero hp
    rw [sumRange_eq_zero_add_nz hp_pos] at this
    simp [chi_zero hp] at this
    exact this
  have hs2 : sumRangeNZ p (fun Q => chi p ((Q : Int) - 4 * R)) = -chi p (-4 * R) := by
    have hlin := sum_chi_linear hp (a := 1) (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega) (-4 * R)
    rw [sumRange_eq_zero_add_nz hp_pos] at hlin
    have hcongr : sumRangeNZ p (fun Q => chi p (1 * (Q : Int) + -4 * R)) =
        sumRangeNZ p (fun Q => chi p ((Q : Int) - 4 * R)) := by
      apply sumZ_congr; intro Q _
      have : 1 * (Q : Int) + -4 * R = (Q : Int) - 4 * R := by omega
      rw [this]
    rw [hcongr] at hlin
    have h0 : 1 * ((0 : Nat) : Int) + -4 * R = -4 * R := by omega
    rw [h0] at hlin
    omega
  rw [hs1, hs2, Int.zero_add]
  have h4 : -4 * R = (-1) * (2 * 2) * R := by omega
  have h2nz : (2 : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  rw [h4, chi_mul hp, chi_mul hp, chi_sq hp, if_neg h2nz, Int.mul_one, Int.neg_mul]

/-- Collapse a single nonzero-`Q` double edge `(Q, P)` via `P = Q * R`:
    `∑_{Q=1}^{p-1} ∑_{P=0}^{p-1} (1 + χ(Q² - 4P)) * χ(Q * f(P * Q⁻¹)) = (-χ(-1)) * ∑_{R=1}^{p-1} χ(R) * χ(f R)`
    (wait: `R = 0` has `χ(0) = 0`, so `∑_{R=0}^{p-1}` and `∑_{R=1}^{p-1}` are equal!). -/
theorem sum_double_edge_Qnz {p : Nat} (hp : IsOddPrime p) (g : Int → Int)
    (hg : ∀ x y : Int, x % (p : Int) = y % (p : Int) → g x = g y) :
    sumRangeNZ p (fun Q => sumRange p (fun P =>
      (1 + chi p ((Q : Int) * (Q : Int) - 4 * (P : Int))) *
      chi p ((Q : Int) * g ((P : Int) * (invMod p (Q : Int) : Int))))) =
    (-chi p (-1)) * sumRangeNZ p (fun R => chi p (R : Int) * chi p (g (R : Int))) := by
  have hp_pos := hp.pos
  have hge3 := hp.ge3
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  -- For each `Q ≠ 0`, reindex `P = Q * R` (bijection on `0..p-1`)!
  have hinner : ∀ Q ∈ (List.range p).filter (fun x => x != 0),
      sumRange p (fun P =>
        (1 + chi p ((Q : Int) * (Q : Int) - 4 * (P : Int))) *
        chi p ((Q : Int) * g ((P : Int) * (invMod p (Q : Int) : Int)))) =
      sumRange p (fun R =>
        chi p (Q : Int) * (1 + chi p ((Q : Int) * ((Q : Int) - 4 * (R : Int)))) * chi p (g (R : Int))) := by
    intro Q hQ
    rw [List.mem_filter] at hQ
    have hQlt := List.mem_range.mp hQ.1
    have hQne : Q ≠ 0 := by simpa [bne] using hQ.2
    have hQnz : (Q : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hmulQ := mul_invMod_mod hp.1 hQnz
    rw [h1mod] at hmulQ
    have haff := sumRange_affine hp.1 hQnz 0
      (fun P => (1 + chi p ((Q : Int) * (Q : Int) - 4 * P)) *
        chi p ((Q : Int) * g (P * (invMod p (Q : Int) : Int))))
      (fun x y hxy => by
        dsimp only
        have h1 : ((Q : Int) * (Q : Int) - 4 * x) % (p : Int) = ((Q : Int) * (Q : Int) - 4 * y) % (p : Int) := by
          rw [Int.sub_emod, Int.mul_emod 4 x, hxy, ← Int.mul_emod 4 y, ← Int.sub_emod]
        have h2 : (x * (invMod p (Q : Int) : Int)) % (p : Int) = (y * (invMod p (Q : Int) : Int)) % (p : Int) := by
          rw [Int.mul_emod, hxy, ← Int.mul_emod]
        rw [chi_congr h1, hg _ _ h2])
    dsimp only at haff
    rw [← haff]
    apply sumZ_congr; intro R _
    rw [Int.add_zero, chi_mul hp]
    have hRmod : ((Q : Int) * (R : Int) * (invMod p (Q : Int) : Int)) % (p : Int) = (R : Int) % (p : Int) := by
      have hassoc : (Q : Int) * (R : Int) * (invMod p (Q : Int) : Int) = ((Q : Int) * (invMod p (Q : Int) : Int)) * (R : Int) := by ac_rfl
      rw [hassoc, Int.mul_emod, hmulQ, Int.one_mul, Int.emod_emod]
    rw [hg _ _ hRmod]
    have hdisc : (Q : Int) * (Q : Int) - 4 * ((Q : Int) * (R : Int)) = (Q : Int) * ((Q : Int) - 4 * (R : Int)) := by
      rw [Int.mul_sub]
      have : 4 * ((Q : Int) * (R : Int)) = (Q : Int) * (4 * (R : Int)) := by ac_rfl
      rw [this]
    rw [hdisc]
    ac_rfl
  have hrew : sumRangeNZ p (fun Q => sumRange p (fun P =>
      (1 + chi p ((Q : Int) * (Q : Int) - 4 * (P : Int))) *
      chi p ((Q : Int) * g ((P : Int) * (invMod p (Q : Int) : Int))))) =
      sumRangeNZ p (fun Q => sumRange p (fun R =>
        chi p (Q : Int) * (1 + chi p ((Q : Int) * ((Q : Int) - 4 * (R : Int)))) * chi p (g (R : Int)))) :=
    sumZ_congr hinner
  rw [hrew]
  unfold sumRangeNZ sumRange
  rw [sumZ_swap]
  have houter : sumZ (List.range p) (fun R =>
      sumZ ((List.range p).filter (fun x => x != 0)) (fun Q =>
        chi p (Q : Int) * (1 + chi p ((Q : Int) * ((Q : Int) - 4 * (R : Int)))) * chi p (g (R : Int)))) =
      sumZ (List.range p) (fun R => (-chi p (-1)) * (chi p (R : Int) * chi p (g (R : Int)))) := by
    apply sumZ_congr; intro R _
    rw [sumZ_mul_right]
    change sumRangeNZ p (fun Q => chi p (Q : Int) * (1 + chi p ((Q : Int) * ((Q : Int) - 4 * (R : Int))))) * chi p (g (R : Int)) = _
    rw [sum_Q_nz_chi_weight hp (R : Int)]
    ac_rfl
  rw [houter, sumZ_mul_left]
  congr 1
  change sumRange p (fun R => chi p (R : Int) * chi p (g (R : Int))) =
    sumRangeNZ p (fun R => chi p (R : Int) * chi p (g (R : Int)))
  rw [sumRange_eq_zero_add_nz hp_pos]
  simp [chi_zero hp]

/-- Convolution identity for `Y_bdy1`:
    `∑_{Rb, Rc} χ(Rb) * χ(Rc) * χ(Gu + (Rb + Rc) * G0) = if G0 % p = 0 then 0 else p * χ(-1) * χ(Gu)`. -/
theorem sum_conv_chi {p : Nat} (hp : IsOddPrime p) (Gu G0 : Int) :
    sumRange p (fun Rb => sumRange p (fun Rc =>
      chi p (Rb : Int) * chi p (Rc : Int) * chi p (Gu + ((Rb : Int) + (Rc : Int)) * G0))) =
    if G0 % (p : Int) = 0 then 0 else (p : Int) * chi p (-1) * chi p Gu := by
  have hp_pos := hp.pos
  have hge3 := hp.ge3
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  by_cases hG0 : G0 % (p : Int) = 0
  · rw [if_pos hG0]
    have hcongr : sumRange p (fun Rb => sumRange p (fun Rc =>
        chi p (Rb : Int) * chi p (Rc : Int) * chi p (Gu + ((Rb : Int) + (Rc : Int)) * G0))) =
        sumRange p (fun Rb => (chi p (Rb : Int) * chi p Gu) * sumRange p (fun Rc => chi p (Rc : Int))) := by
      apply sumZ_congr; intro Rb _
      unfold sumRange
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro Rc _
      have harg : (Gu + ((Rb : Int) + (Rc : Int)) * G0) % (p : Int) = Gu % (p : Int) := by
        rw [Int.add_emod, Int.mul_emod, hG0, Int.mul_zero, Int.zero_emod, Int.add_zero, Int.emod_emod]
      rw [chi_congr harg]
      ac_rfl
    rw [hcongr, sum_chi_eq_zero hp]
    have : sumRange p (fun Rb => (chi p (Rb : Int) * chi p Gu) * 0) = sumRange p (fun _ => 0) :=
      sumZ_congr (fun _ _ => Int.mul_zero _)
    rw [this, sumRange_zero]
  · rw [if_neg hG0]
    -- Reindex `Rc = t - Rb` for each `Rb`!
    have hshift : ∀ Rb,
        sumRange p (fun Rc => chi p (Rb : Int) * chi p (Rc : Int) * chi p (Gu + ((Rb : Int) + (Rc : Int)) * G0)) =
        sumRange p (fun t => chi p (Rb : Int) * chi p ((t : Int) - (Rb : Int)) * chi p (Gu + (t : Int) * G0)) := by
      intro Rb
      have haff := sumRange_affine hp.1 (a := 1) (by rw [h1mod]; omega) (-(Rb : Int))
        (fun Rc => chi p (Rb : Int) * chi p Rc * chi p (Gu + ((Rb : Int) + Rc) * G0))
        (fun x y hxy => by
          dsimp only
          have harg : (Gu + ((Rb : Int) + x) * G0) % (p : Int) = (Gu + ((Rb : Int) + y) * G0) % (p : Int) := by
            rw [Int.add_emod, Int.mul_emod, Int.add_emod (Rb : Int) x, hxy,
              ← Int.add_emod (Rb : Int) y, ← Int.mul_emod, ← Int.add_emod]
          rw [chi_congr hxy, chi_congr harg])
      dsimp only at haff
      rw [← haff]
      apply sumZ_congr; intro t _
      have h1 : 1 * (t : Int) + -(Rb : Int) = (t : Int) - (Rb : Int) := by omega
      have h2 : (Rb : Int) + ((t : Int) - (Rb : Int)) = (t : Int) := by omega
      rw [h1, h2]
    have hrew : sumRange p (fun Rb => sumRange p (fun Rc =>
        chi p (Rb : Int) * chi p (Rc : Int) * chi p (Gu + ((Rb : Int) + (Rc : Int)) * G0))) =
        sumRange p (fun Rb => sumRange p (fun t =>
          chi p (Rb : Int) * chi p ((t : Int) - (Rb : Int)) * chi p (Gu + (t : Int) * G0))) :=
      sumZ_congr (fun Rb _ => hshift Rb)
    rw [hrew]
    unfold sumRange
    rw [sumZ_swap]
    -- Evaluate inner sum `S(t) = ∑_{Rb=0}^{p-1} chi(Rb) * chi(t - Rb)`
    have hS0 : sumRange p (fun Rb => chi p (Rb : Int) * chi p (((0 : Nat) : Int) - (Rb : Int))) =
        ((p - 1 : Nat) : Int) * chi p (-1) := by
      rw [sumRange_eq_zero_add_nz hp_pos]
      have h0 : chi p ((0 : Nat) : Int) * chi p (((0 : Nat) : Int) - ((0 : Nat) : Int)) = 0 := by
        change chi p 0 * _ = 0; rw [chi_zero hp, Int.zero_mul]
      rw [h0, Int.zero_add]
      have hnz : sumRangeNZ p (fun Rb => chi p (Rb : Int) * chi p (((0 : Nat) : Int) - (Rb : Int))) =
          sumRangeNZ p (fun _ => chi p (-1)) := by
        apply sumZ_congr; intro Rb hRb
        rw [List.mem_filter] at hRb
        have hRblt := List.mem_range.mp hRb.1
        have hRbne : Rb ≠ 0 := by simpa [bne] using hRb.2
        have hRbnz : (Rb : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        have h0sub : ((0 : Nat) : Int) - (Rb : Int) = -(Rb : Int) := by omega
        rw [h0sub, chi_neg hp, ← Int.mul_assoc, Int.mul_comm (chi p (Rb : Int)) (chi p (-1)),
          Int.mul_assoc, ← chi_mul hp, chi_sq hp, if_neg hRbnz, Int.mul_one]
      rw [hnz]
      unfold sumRangeNZ
      rw [sumZ_const, length_rangeNZ hp_pos]
    have hSt : ∀ t ∈ (List.range p).filter (fun x => x != 0),
        sumRange p (fun Rb => chi p (Rb : Int) * chi p ((t : Int) - (Rb : Int))) = -chi p (-1) := by
      intro t ht
      rw [List.mem_filter] at ht
      have htlt := List.mem_range.mp ht.1
      have htne : t ≠ 0 := by simpa [bne] using ht.2
      have htnz : (t : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      rw [sumRange_eq_zero_add_nz hp_pos]
      have h0 : chi p ((0 : Nat) : Int) * chi p ((t : Int) - ((0 : Nat) : Int)) = 0 := by
        change chi p 0 * _ = 0; rw [chi_zero hp, Int.zero_mul]
      rw [h0, Int.zero_add]
      have hrew : sumRangeNZ p (fun Rb => chi p (Rb : Int) * chi p ((t : Int) - (Rb : Int))) =
          sumRangeNZ p (fun Rb => chi p ((t : Int) * (invMod p (Rb : Int) : Int) - 1)) := by
        apply sumZ_congr; intro Rb hRb
        rw [List.mem_filter] at hRb
        have hRblt := List.mem_range.mp hRb.1
        have hRbne : Rb ≠ 0 := by simpa [bne] using hRb.2
        have hRbnz : (Rb : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        have hmulR := mul_invMod_mod hp.1 hRbnz
        rw [h1mod] at hmulR
        rw [← chi_mul hp]
        have hsq1 : chi p ((Rb : Int) * ((t : Int) - (Rb : Int))) =
            chi p ((Rb : Int) * (Rb : Int)) * chi p ((t : Int) * (invMod p (Rb : Int) : Int) - 1) := by
          rw [← chi_mul hp]
          apply chi_congr
          rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
          have hterm : ((Rb : Int) * (Rb : Int) * ((t : Int) * (invMod p (Rb : Int) : Int))) % (p : Int) =
              ((Rb : Int) * (t : Int)) % (p : Int) := by
            have hassoc : (Rb : Int) * (Rb : Int) * ((t : Int) * (invMod p (Rb : Int) : Int)) =
                ((Rb : Int) * (invMod p (Rb : Int) : Int)) * ((Rb : Int) * (t : Int)) := by ac_rfl
            rw [hassoc, Int.mul_emod, hmulR, Int.one_mul, Int.emod_emod]
          rw [Int.sub_emod ((Rb : Int) * (t : Int)), ← hterm, ← Int.sub_emod]
        rw [hsq1, chi_sq hp, if_neg hRbnz, Int.one_mul]
      rw [hrew, sumRangeNZ_inv hp.1 (fun v => chi p ((t : Int) * (v : Int) - 1))]
      have hlin := sum_chi_linear hp htnz (-1)
      rw [sumRange_eq_zero_add_nz hp_pos] at hlin
      have hcongr2 : sumRangeNZ p (fun v => chi p ((t : Int) * (v : Int) + -1)) =
          sumRangeNZ p (fun v => chi p ((t : Int) * (v : Int) - 1)) := by
        apply sumZ_congr; intro v _
        have h1 : (t : Int) * (v : Int) + -1 = (t : Int) * (v : Int) - 1 := by omega
        rw [h1]
      rw [hcongr2] at hlin
      have h0 : (t : Int) * ((0 : Nat) : Int) + -1 = -1 := by omega
      rw [h0] at hlin
      omega
    -- Combine `t = 0` and `t ≠ 0`
    have hfac : sumZ (List.range p) (fun t => sumZ (List.range p) (fun Rb =>
        chi p (Rb : Int) * chi p ((t : Int) - (Rb : Int)) * chi p (Gu + (t : Int) * G0))) =
        sumRange p (fun t =>
          sumRange p (fun Rb => chi p (Rb : Int) * chi p ((t : Int) - (Rb : Int))) * chi p (Gu + (t : Int) * G0)) := by
      apply sumZ_congr; intro t _
      exact sumZ_mul_right (List.range p) _ _
    rw [hfac, sumRange_eq_zero_add_nz hp_pos, hS0]
    have h0arg : Gu + ((0 : Nat) : Int) * G0 = Gu := by omega
    rw [h0arg]
    have hnz : sumRangeNZ p (fun t =>
        sumRange p (fun Rb => chi p (Rb : Int) * chi p ((t : Int) - (Rb : Int))) * chi p (Gu + (t : Int) * G0)) =
        (-chi p (-1)) * sumRangeNZ p (fun t => chi p (Gu + (t : Int) * G0)) := by
      unfold sumRangeNZ
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro t ht
      rw [hSt t ht]
    rw [hnz]
    have hsum_t : sumRangeNZ p (fun t => chi p (Gu + (t : Int) * G0)) = -chi p Gu := by
      have hlin := sum_chi_linear hp hG0 Gu
      rw [sumRange_eq_zero_add_nz hp_pos] at hlin
      have hcongr3 : sumRangeNZ p (fun t => chi p (G0 * (t : Int) + Gu)) =
          sumRangeNZ p (fun t => chi p (Gu + (t : Int) * G0)) := by
        apply sumZ_congr; intro t _
        have h1 : G0 * (t : Int) + Gu = Gu + (t : Int) * G0 := by rw [Int.mul_comm G0, Int.add_comm]
        rw [h1]
      rw [hcongr3] at hlin
      have h0' : G0 * ((0 : Nat) : Int) + Gu = Gu := by omega
      rw [h0'] at hlin
      omega
    rw [hsum_t]
    have halg : ((p - 1 : Nat) : Int) * chi p (-1) * chi p Gu + -chi p (-1) * -chi p Gu =
        (p : Int) * chi p (-1) * chi p Gu := by
      have hp1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
      have hnn : -chi p (-1) * -chi p Gu = chi p (-1) * chi p Gu := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [hp1, Int.sub_mul, Int.one_mul, Int.sub_mul, hnn]
      omega
    exact halg

/-- Helper: `∑_{u, w ≠ 0} χ((u + w) * F111 + u * w * Fu) = if F111 % p = 0 then 0 else p * χ(-1) * χ(Fu)`. -/
theorem sum_D1_slice {p : Nat} (hp : IsOddPrime p) (Fu F111 : Int) :
    sumRangeNZ p (fun ew => sumRangeNZ p (fun ez =>
      chi p (((ew : Int) + (ez : Int)) * F111 + (ew : Int) * (ez : Int) * Fu))) =
    if F111 % (p : Int) = 0 then 0 else (p : Int) * chi p (-1) * chi p Fu := by
  have hp_pos := hp.pos
  have hge3 := hp.ge3
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  by_cases hF111 : F111 % (p : Int) = 0
  · rw [if_pos hF111]
    have h1 : sumRangeNZ p (fun ew => sumRangeNZ p (fun ez =>
        chi p (((ew : Int) + (ez : Int)) * F111 + (ew : Int) * (ez : Int) * Fu))) =
        sumRangeNZ p (fun ew => (chi p (ew : Int) * chi p Fu) * sumRangeNZ p (fun ez => chi p (ez : Int))) := by
      apply sumZ_congr; intro ew _
      unfold sumRangeNZ
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro ez _
      have harg : (((ew : Int) + (ez : Int)) * F111 + (ew : Int) * (ez : Int) * Fu) % (p : Int) =
          ((ew : Int) * (ez : Int) * Fu) % (p : Int) := by
        rw [Int.add_emod, Int.mul_emod _ F111, hF111, Int.mul_zero, Int.zero_emod, Int.zero_add, Int.emod_emod]
      rw [chi_congr harg, chi_mul hp, chi_mul hp]
      ac_rfl
    have hs0 : sumRangeNZ p (fun ez => chi p (ez : Int)) = 0 := by
      have := sum_chi_eq_zero hp; rw [sumRange_eq_zero_add_nz hp_pos] at this
      simp [chi_zero hp] at this; exact this
    rw [h1, hs0]
    have : sumRangeNZ p (fun ew => (chi p (ew : Int) * chi p Fu) * 0) = sumRangeNZ p (fun _ => 0) :=
      sumZ_congr (fun _ _ => Int.mul_zero _)
    rw [this]; exact sumZ_zero _
  · rw [if_neg hF111]
    -- Rewrite via `ew ↦ ew⁻¹`, `ez ↦ ez⁻¹`!
    -- `chi(ew * ez * ((ew⁻¹ + ez⁻¹) * F111 + Fu)) = chi(ew) * chi(ez) * chi(Fu + (ew⁻¹ + ez⁻¹) * F111)`!
    -- Under `u = ew⁻¹, v = ez⁻¹`, `chi(ew) = chi(u)`, `chi(ez) = chi(v)`!
    -- So it LITERALLY equals `sum_conv_chi hp Fu F111`!!
    have hrew : sumRangeNZ p (fun ew => sumRangeNZ p (fun ez =>
        chi p (((ew : Int) + (ez : Int)) * F111 + (ew : Int) * (ez : Int) * Fu))) =
        sumRangeNZ p (fun ew => sumRangeNZ p (fun ez =>
          chi p (invMod p (ew : Int) : Int) * chi p (invMod p (ez : Int) : Int) *
          chi p (Fu + ((invMod p (ew : Int) : Int) + (invMod p (ez : Int) : Int)) * F111))) := by
      apply sumZ_congr; intro ew hew
      rw [List.mem_filter] at hew
      have hewlt := List.mem_range.mp hew.1
      have hewne : ew ≠ 0 := by simpa [bne] using hew.2
      have hewnz : (ew : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      have hmulw := mul_invMod_mod hp.1 hewnz
      rw [h1mod] at hmulw
      apply sumZ_congr; intro ez hez
      rw [List.mem_filter] at hez
      have hezlt := List.mem_range.mp hez.1
      have hezne : ez ≠ 0 := by simpa [bne] using hez.2
      have heznz : (ez : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      have hmulz := mul_invMod_mod hp.1 heznz
      rw [h1mod] at hmulz
      rw [chi_invMod hp hewnz, chi_invMod hp heznz, ← chi_mul hp, ← chi_mul hp]
      apply chi_congr
      have h1 : (((ew : Int) + (ez : Int)) * F111 + (ew : Int) * (ez : Int) * Fu) =
          (ew : Int) * F111 + (ez : Int) * F111 + (ew : Int) * (ez : Int) * Fu := by
        rw [Int.add_mul]
      have h2 : (ew : Int) * (ez : Int) * (Fu + ((invMod p (ew : Int) : Int) + (invMod p (ez : Int) : Int)) * F111) =
          (ew : Int) * (ez : Int) * Fu +
          ((ew : Int) * (ez : Int) * ((invMod p (ew : Int) : Int) * F111) +
           (ew : Int) * (ez : Int) * ((invMod p (ez : Int) : Int) * F111)) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
      rw [h1, h2]
      have ht1 : ((ew : Int) * (ez : Int) * ((invMod p (ew : Int) : Int) * F111)) % (p : Int) = ((ez : Int) * F111) % (p : Int) := by
        have : (ew : Int) * (ez : Int) * ((invMod p (ew : Int) : Int) * F111) =
            ((ew : Int) * (invMod p (ew : Int) : Int)) * ((ez : Int) * F111) := by ac_rfl
        rw [this, Int.mul_emod, hmulw, Int.one_mul, Int.emod_emod]
      have ht2 : ((ew : Int) * (ez : Int) * ((invMod p (ez : Int) : Int) * F111)) % (p : Int) = ((ew : Int) * F111) % (p : Int) := by
        have : (ew : Int) * (ez : Int) * ((invMod p (ez : Int) : Int) * F111) =
            ((ez : Int) * (invMod p (ez : Int) : Int)) * ((ew : Int) * F111) := by ac_rfl
        rw [this, Int.mul_emod, hmulz, Int.one_mul, Int.emod_emod]
      have hsum : ((ew : Int) * (ez : Int) * Fu + ((ew : Int) * (ez : Int) * ((invMod p (ew : Int) : Int) * F111) +
          (ew : Int) * (ez : Int) * ((invMod p (ez : Int) : Int) * F111))) % (p : Int) =
          ((ew : Int) * F111 + (ez : Int) * F111 + (ew : Int) * (ez : Int) * Fu) % (p : Int) := by
        rw [Int.add_emod ((ew : Int) * (ez : Int) * Fu),
          Int.add_emod ((ew : Int) * (ez : Int) * ((invMod p (ew : Int) : Int) * F111)),
          ht1, ht2, ← Int.add_emod ((ez : Int) * F111), ← Int.add_emod ((ew : Int) * (ez : Int) * Fu)]
        congr 1; omega
      exact hsum.symm
    rw [hrew]
    -- Apply `sumRangeNZ_inv` on both variables!
    have hinv2 : sumRangeNZ p (fun ew => sumRangeNZ p (fun ez =>
        chi p (invMod p (ew : Int) : Int) * chi p (invMod p (ez : Int) : Int) *
        chi p (Fu + ((invMod p (ew : Int) : Int) + (invMod p (ez : Int) : Int)) * F111))) =
        sumRangeNZ p (fun u => sumRangeNZ p (fun v =>
          chi p (u : Int) * chi p (v : Int) * chi p (Fu + ((u : Int) + (v : Int)) * F111))) := by
      have hi1 : ∀ ew, sumRangeNZ p (fun ez =>
          chi p (invMod p (ew : Int) : Int) * chi p (invMod p (ez : Int) : Int) *
          chi p (Fu + ((invMod p (ew : Int) : Int) + (invMod p (ez : Int) : Int)) * F111)) =
          sumRangeNZ p (fun v =>
            chi p (invMod p (ew : Int) : Int) * chi p (v : Int) *
            chi p (Fu + ((invMod p (ew : Int) : Int) + (v : Int)) * F111)) :=
        fun ew => sumRangeNZ_inv hp.1 (fun v =>
          chi p (invMod p (ew : Int) : Int) * chi p (v : Int) *
          chi p (Fu + ((invMod p (ew : Int) : Int) + (v : Int)) * F111))
      have hstep : sumRangeNZ p (fun ew => sumRangeNZ p (fun ez =>
          chi p (invMod p (ew : Int) : Int) * chi p (invMod p (ez : Int) : Int) *
          chi p (Fu + ((invMod p (ew : Int) : Int) + (invMod p (ez : Int) : Int)) * F111))) =
          sumRangeNZ p (fun ew => sumRangeNZ p (fun v =>
            chi p (invMod p (ew : Int) : Int) * chi p (v : Int) *
            chi p (Fu + ((invMod p (ew : Int) : Int) + (v : Int)) * F111))) :=
        sumZ_congr (fun ew _ => hi1 ew)
      rw [hstep]
      exact sumRangeNZ_inv hp.1 (fun u => sumRangeNZ p (fun v =>
        chi p (u : Int) * chi p (v : Int) * chi p (Fu + ((u : Int) + (v : Int)) * F111)))
    rw [hinv2]
    have hfull := sum_conv_chi hp Fu F111
    rw [if_neg hF111] at hfull
    rw [← hfull]
    -- `sumRange` and `sumRangeNZ` agree because `chi 0 = 0`!
    rw [sumRange_eq_zero_add_nz hp_pos]
    have h0u : sumRange p (fun v => chi p ((0 : Nat) : Int) * chi p (v : Int) * chi p (Fu + (((0 : Nat) : Int) + (v : Int)) * F111)) = 0 := by
      have : sumRange p (fun v => chi p ((0 : Nat) : Int) * chi p (v : Int) * chi p (Fu + (((0 : Nat) : Int) + (v : Int)) * F111)) =
          sumRange p (fun _ => 0) := sumZ_congr (fun _ _ => by simp [chi_zero hp])
      rw [this, sumRange_zero]
    rw [h0u, Int.zero_add]
    apply sumZ_congr; intro u _
    rw [sumRange_eq_zero_add_nz hp_pos]
    simp [chi_zero hp]

/-- Boundary-2 helper sum `H(Gu, Gw, Gz; K) := ∑_{u, w, z ≠ 0, u + w + z ≡ 0} χ(w*z*Gu + z*u*Gw + u*w*Gz + u*w*z*K)`. -/
def bdy2Sum (p : Nat) (Gu Gw Gz K : Int) : Int :=
  sumRangeNZ p (fun u => sumRangeNZ p (fun w => sumRangeNZ p (fun z =>
    if ((u : Int) + (w : Int) + (z : Int)) % (p : Int) = 0 then
      chi p ((w : Int) * (z : Int) * Gu + (z : Int) * (u : Int) * Gw +
             (u : Int) * (w : Int) * Gz + (u : Int) * (w : Int) * (z : Int) * K)
    else 0)))

/-- **Exact Evaluation of `bdy2Sum` Mod `p²`:**
    `(-χ(-1)) * (bdy2Sum p Gu Gw Gz F111 - bdy2Sum p Gu Gw Gz F0)`
    `≡ p * ((if F111 % p = 0 then 1 else 0) - (if F0 % p = 0 then 1 else 0)) * (χ(Gu) + χ(Gw) + χ(Gz)) (mod p²)`. -/
theorem bdy2Sum_diff_mod_p2 {p : Nat} (hp : IsOddPrime p) (Gu Gw Gz F0 F111 : Int) :
    ((p : Int) * (p : Int)) ∣
      ((-chi p (-1)) * (bdy2Sum p Gu Gw Gz F111 - bdy2Sum p Gu Gw Gz F0) -
       (p : Int) * ((if F111 % (p : Int) = 0 then (1 : Int) else 0) -
                    (if F0 % (p : Int) = 0 then (1 : Int) else 0)) *
         (chi p Gu + chi p Gw + chi p Gz)) := by
  have hp_pos := hp.pos
  have hge3 := hp.ge3
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  -- Step A: Factor `bdy2Sum p Gu Gw Gz K = (if K % p = 0 then p - 1 else -1) * Qsum`
  -- where `Qsum = ∑_{x ∈ 1..p-1, x ≠ p-1} χ(-Gu * x² + (-Gu - Gw + Gz) * x - Gw)`.
  let A : Nat → Int := fun x => (-Gu) * (x : Int) * (x : Int) + (-Gu - Gw + Gz) * (x : Int) + (-Gw)
  let Qsum : Int := sumRangeNZ p (fun x => if ((x : Int) + 1) % (p : Int) ≠ 0 then chi p (A x) else 0)
  have hbdy2_eval : ∀ K : Int,
      bdy2Sum p Gu Gw Gz K = (if K % (p : Int) = 0 then ((p - 1 : Nat) : Int) else -1) * Qsum := by
    intro K
    unfold bdy2Sum
    -- For each `u ≠ 0`, substitute `w = u * x` (bijection on `1..p-1`).
    -- Then `u + w + z ≡ 0` uniquely determines `z = modNat p (u * (-1 - x))`, which is `≠ 0` iff `(x + 1) % p ≠ 0`!
    have hinner_u : ∀ u ∈ (List.range p).filter (fun y => y != 0),
        sumRangeNZ p (fun w => sumRangeNZ p (fun z =>
          if ((u : Int) + (w : Int) + (z : Int)) % (p : Int) = 0 then
            chi p ((w : Int) * (z : Int) * Gu + (z : Int) * (u : Int) * Gw +
                   (u : Int) * (w : Int) * Gz + (u : Int) * (w : Int) * (z : Int) * K)
          else 0)) =
        sumRangeNZ p (fun x =>
          if ((x : Int) + 1) % (p : Int) ≠ 0 then
            chi p (A x + (u : Int) * ((x : Int) * (-1 - (x : Int))) * K)
          else 0) := by
      intro u hu
      rw [List.mem_filter] at hu
      have hult := List.mem_range.mp hu.1
      have hune : u ≠ 0 := by simpa [bne] using hu.2
      have hunz : (u : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      -- Reindex `w = u * x` on `{1, ..., p - 1}`
      have hw_bij := sumRangeNZ_mul hp.1 hunz
        (fun w => sumRangeNZ p (fun z =>
          if ((u : Int) + w + (z : Int)) % (p : Int) = 0 then
            chi p (w * (z : Int) * Gu + (z : Int) * (u : Int) * Gw +
                   (u : Int) * w * Gz + (u : Int) * w * (z : Int) * K)
          else 0))
        (fun w1 w2 hw => by
          apply sumZ_congr; intro z _
          have hcond : ((u : Int) + w1 + (z : Int)) % (p : Int) = ((u : Int) + w2 + (z : Int)) % (p : Int) := by
            rw [Int.add_emod, Int.add_emod (u : Int) w1, hw, ← Int.add_emod (u : Int) w2, ← Int.add_emod]
          rw [hcond]
          split
          · apply chi_congr
            have hp1 : (w1 * (z : Int) * Gu) % (p : Int) = (w2 * (z : Int) * Gu) % (p : Int) := by
              rw [Int.mul_emod, Int.mul_emod w1, hw, ← Int.mul_emod w2, ← Int.mul_emod]
            have hp3 : ((u : Int) * w1 * Gz) % (p : Int) = ((u : Int) * w2 * Gz) % (p : Int) := by
              rw [Int.mul_emod, Int.mul_emod (u : Int) w1, hw, ← Int.mul_emod (u : Int) w2, ← Int.mul_emod]
            have hp4 : ((u : Int) * w1 * (z : Int) * K) % (p : Int) = ((u : Int) * w2 * (z : Int) * K) % (p : Int) := by
              rw [Int.mul_emod, Int.mul_emod ((u : Int) * w1), Int.mul_emod (u : Int) w1, hw,
                ← Int.mul_emod (u : Int) w2, ← Int.mul_emod ((u : Int) * w2), ← Int.mul_emod]
            rw [Int.add_emod, Int.add_emod (w1 * (z : Int) * Gu + (z : Int) * (u : Int) * Gw),
              Int.add_emod (w1 * (z : Int) * Gu), hp1, hp3, hp4,
              ← Int.add_emod (w2 * (z : Int) * Gu),
              ← Int.add_emod (w2 * (z : Int) * Gu + (z : Int) * (u : Int) * Gw), ← Int.add_emod]
          · rfl)
      rw [← hw_bij]
      apply sumZ_congr; intro x hx
      rw [List.mem_filter] at hx
      have hxlt := List.mem_range.mp hx.1
      have hxne : x ≠ 0 := by simpa [bne] using hx.2
      let z0 := modNat p ((u : Int) * (-1 - (x : Int)))
      have hz0_lt : z0 < p := modNat_lt hp_pos _
      by_cases hx1 : ((x : Int) + 1) % (p : Int) = 0
      · -- `x + 1 ≡ 0`: then `u + u*x ≡ 0`, so `u + u*x + z ≡ 0 ↔ z ≡ 0`, no solution in `1..p-1`!
        simp only [hx1, ne_eq, not_true_eq_false, ↓reduceIte]
        have h0sum : sumRangeNZ p (fun z =>
            if ((u : Int) + (u : Int) * (x : Int) + (z : Int)) % (p : Int) = 0 then
              chi p ((u : Int) * (x : Int) * (z : Int) * Gu + (z : Int) * (u : Int) * Gw +
                     (u : Int) * ((u : Int) * (x : Int)) * Gz + (u : Int) * ((u : Int) * (x : Int)) * (z : Int) * K)
            else 0) = sumRangeNZ p (fun _ => 0) := by
          apply sumZ_congr; intro z hz
          rw [List.mem_filter] at hz
          have hzlt := List.mem_range.mp hz.1
          have hzne : z ≠ 0 := by simpa [bne] using hz.2
          have hznz : (z : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          have hux0 : ((u : Int) + (u : Int) * (x : Int)) % (p : Int) = 0 := by
            have : (u : Int) + (u : Int) * (x : Int) = (u : Int) * ((x : Int) + 1) := by rw [Int.mul_add, Int.mul_one]; omega
            rw [this, Int.mul_emod, hx1, Int.mul_zero, Int.zero_emod]
          have hne0 : ((u : Int) + (u : Int) * (x : Int) + (z : Int)) % (p : Int) ≠ 0 := by
            rw [Int.add_emod, hux0, Int.zero_add, Int.emod_emod]; exact hznz
          simp [hne0]
        rw [h0sum]; exact sumZ_zero _
      · -- `(x + 1) % p ≠ 0`: unique `z0 ∈ 1..p-1`!
        simp only [ne_eq, hx1, not_false_eq_true, ↓reduceIte]
        have hneg_x1 : (-1 - (x : Int)) % (p : Int) ≠ 0 := by
          intro h0
          have : ((x : Int) + 1) = -(-1 - (x : Int)) := by omega
          apply hx1
          obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
          exact Int.emod_eq_zero_of_dvd ⟨-q, by rw [Int.mul_neg]; omega⟩
        have hz0_nz : ((u : Int) * (-1 - (x : Int))) % (p : Int) ≠ 0 :=
          hp.1.mul_mod_ne_zero hunz hneg_x1
        have hz0_ne : z0 ≠ 0 := by
          intro h0; have hc := modNat_coe hp_pos ((u : Int) * (-1 - (x : Int)))
          change (z0 : Int) = _ at hc; rw [h0] at hc; exact hz0_nz hc.symm
        have hz_iff : ∀ z < p, ((u : Int) + (u : Int) * (x : Int) + (z : Int)) % (p : Int) = 0 ↔ z = z0 := by
          intro z hz
          constructor
          · intro h
            have hdvd : (p : Int) ∣ ((z : Int) - (z0 : Int)) := by
              apply Int.dvd_of_emod_eq_zero
              rw [Int.sub_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.sub_emod]
              have : (z : Int) - (u : Int) * (-1 - (x : Int)) = (u : Int) + (u : Int) * (x : Int) + (z : Int) := by
                rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; omega
              rw [this, h]
            have := int_eq_zero_of_dvd_of_lt hp_pos hdvd (by omega) (by omega)
            omega
          · rintro rfl
            rw [Int.add_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.add_emod]
            have : (u : Int) + (u : Int) * (x : Int) + (u : Int) * (-1 - (x : Int)) = 0 := by
              rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; omega
            rw [this]; simp
        have hcongr_z : sumRangeNZ p (fun z =>
            if ((u : Int) + (u : Int) * (x : Int) + (z : Int)) % (p : Int) = 0 then
              chi p ((u : Int) * (x : Int) * (z : Int) * Gu + (z : Int) * (u : Int) * Gw +
                     (u : Int) * ((u : Int) * (x : Int)) * Gz + (u : Int) * ((u : Int) * (x : Int)) * (z : Int) * K)
            else 0) =
            sumRangeNZ p (fun z => if z = z0 then chi p (A x + (u : Int) * ((x : Int) * (-1 - (x : Int))) * K) else 0) := by
          apply sumZ_congr; intro z hz
          rw [List.mem_filter] at hz
          have hzlt := List.mem_range.mp hz.1
          by_cases hzz0 : z = z0
          · subst hzz0
            simp only [(hz_iff z0 hz0_lt).mpr rfl, ↓reduceIte]
            -- Factor out `u^2` from `chi`: `chi(u^2 * (...)) = chi(...)`!
            have hsq : chi p (A x + (u : Int) * ((x : Int) * (-1 - (x : Int))) * K) =
                chi p (((u : Int) * (u : Int)) * (A x + (u : Int) * ((x : Int) * (-1 - (x : Int))) * K)) := by
              rw [chi_mul hp, chi_sq hp, if_neg hunz, Int.one_mul]
            rw [hsq]
            apply chi_congr
            -- Substitute `z0 ≡ u * (-1 - x) (mod p)`
            have hz0_m : (z0 : Int) % (p : Int) = ((u : Int) * (-1 - (x : Int))) % (p : Int) := by
              rw [modNat_coe hp_pos, Int.emod_emod]
            have hsub_z : ((u : Int) * (x : Int) * (z0 : Int) * Gu + (z0 : Int) * (u : Int) * Gw +
                (u : Int) * ((u : Int) * (x : Int)) * Gz + (u : Int) * ((u : Int) * (x : Int)) * (z0 : Int) * K) % (p : Int) =
                ((u : Int) * (x : Int) * ((u : Int) * (-1 - (x : Int))) * Gu + ((u : Int) * (-1 - (x : Int))) * (u : Int) * Gw +
                (u : Int) * ((u : Int) * (x : Int)) * Gz + (u : Int) * ((u : Int) * (x : Int)) * ((u : Int) * (-1 - (x : Int))) * K) % (p : Int) := by
              have hp1 : ((u : Int) * (x : Int) * (z0 : Int) * Gu) % (p : Int) = ((u : Int) * (x : Int) * ((u : Int) * (-1 - (x : Int))) * Gu) % (p : Int) := by
                rw [Int.mul_emod, Int.mul_emod ((u : Int) * (x : Int)) (z0 : Int), hz0_m,
                  ← Int.mul_emod ((u : Int) * (x : Int)) ((u : Int) * (-1 - (x : Int))), ← Int.mul_emod]
              have hp2 : ((z0 : Int) * (u : Int) * Gw) % (p : Int) = (((u : Int) * (-1 - (x : Int))) * (u : Int) * Gw) % (p : Int) := by
                rw [Int.mul_emod, Int.mul_emod (z0 : Int) (u : Int), hz0_m,
                  ← Int.mul_emod ((u : Int) * (-1 - (x : Int))) (u : Int), ← Int.mul_emod]
              have hp4 : ((u : Int) * ((u : Int) * (x : Int)) * (z0 : Int) * K) % (p : Int) =
                  ((u : Int) * ((u : Int) * (x : Int)) * ((u : Int) * (-1 - (x : Int))) * K) % (p : Int) := by
                rw [Int.mul_emod, Int.mul_emod ((u : Int) * ((u : Int) * (x : Int))) (z0 : Int), hz0_m,
                  ← Int.mul_emod ((u : Int) * ((u : Int) * (x : Int))) ((u : Int) * (-1 - (x : Int))), ← Int.mul_emod]
              rw [Int.add_emod, Int.add_emod (_ + _), Int.add_emod ((u : Int) * (x : Int) * (z0 : Int) * Gu),
                hp1, hp2, hp4]
              rw [← Int.add_emod ((u : Int) * (x : Int) * ((u : Int) * (-1 - (x : Int))) * Gu),
                ← Int.add_emod ((u : Int) * (x : Int) * ((u : Int) * (-1 - (x : Int))) * Gu + ((u : Int) * (-1 - (x : Int))) * (u : Int) * Gw),
                ← Int.add_emod]
            rw [hsub_z]
            congr 1
            -- Pure polynomial identity in `Int`!
            simp only [A]
            have h1 : (u : Int) * (x : Int) * ((u : Int) * (-1 - (x : Int))) * Gu =
                ((u : Int) * (u : Int)) * ((-Gu) * (x : Int) * (x : Int) + (-Gu) * (x : Int)) := by
              rw [Int.mul_sub, Int.mul_neg, Int.mul_one, Int.mul_sub, Int.sub_mul, Int.mul_add]
              have ha : (u : Int) * (x : Int) * -(u : Int) * Gu = (u : Int) * (u : Int) * (-Gu * (x : Int)) := by
                rw [Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
              have hb : (u : Int) * (x : Int) * ((u : Int) * (x : Int)) * Gu =
                  -((u : Int) * (u : Int) * (-Gu * (x : Int) * (x : Int))) := by
                rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; ac_rfl
              omega
            have h2 : ((u : Int) * (-1 - (x : Int))) * (u : Int) * Gw =
                ((u : Int) * (u : Int)) * ((-Gw) * (x : Int) + (-Gw)) := by
              rw [Int.mul_sub, Int.mul_neg, Int.mul_one, Int.sub_mul, Int.sub_mul, Int.mul_add]
              have ha : -(u : Int) * (u : Int) * Gw = (u : Int) * (u : Int) * (-Gw) := by
                rw [Int.neg_mul, Int.neg_mul, Int.mul_neg]
              have hb : (u : Int) * (x : Int) * (u : Int) * Gw =
                  -((u : Int) * (u : Int) * (-Gw * (x : Int))) := by
                rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]; ac_rfl
              omega
            have h3 : (u : Int) * ((u : Int) * (x : Int)) * Gz = ((u : Int) * (u : Int)) * (Gz * (x : Int)) := by ac_rfl
            have h4 : (u : Int) * ((u : Int) * (x : Int)) * ((u : Int) * (-1 - (x : Int))) * K =
                ((u : Int) * (u : Int)) * ((u : Int) * ((x : Int) * (-1 - (x : Int))) * K) := by ac_rfl
            rw [h1, h2, h3, h4]
            have hrhs : ((u : Int) * (u : Int)) * ((-Gu) * (x : Int) * (x : Int) + (-Gu - Gw + Gz) * (x : Int) + (-Gw) +
                (u : Int) * ((x : Int) * (-1 - (x : Int))) * K) =
                ((u : Int) * (u : Int)) * ((-Gu) * (x : Int) * (x : Int) + (-Gu) * (x : Int)) +
                ((u : Int) * (u : Int)) * ((-Gw) * (x : Int) + (-Gw)) +
                ((u : Int) * (u : Int)) * (Gz * (x : Int)) +
                ((u : Int) * (u : Int)) * ((u : Int) * ((x : Int) * (-1 - (x : Int))) * K) := by
              rw [Int.add_mul (-Gu - Gw) Gz, Int.sub_mul (-Gu) Gw]
              repeat rw [Int.mul_add]
              rw [Int.mul_sub]
              have hneg : ((u : Int) * (u : Int)) * (-(Gw * (x : Int))) = ((u : Int) * (u : Int)) * (-Gw * (x : Int)) := by
                rw [Int.neg_mul]
              rw [Int.mul_neg] at hneg
              omega
            exact hrhs.symm
          · have hne : ((u : Int) + (u : Int) * (x : Int) + (z : Int)) % (p : Int) ≠ 0 := fun h => hzz0 ((hz_iff z hzlt).mp h)
            rw [if_neg hne, if_neg hzz0]
        rw [hcongr_z]
        let L := (List.range p).filter (fun y => y != 0)
        have hndL : L.Nodup := List.nodup_range.filter _
        have hz0_mem : z0 ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hz0_lt, by simpa [bne] using hz0_ne⟩
        exact sumZ_single _ hndL hz0_mem
    have hrew_u : sumRangeNZ p (fun u => sumRangeNZ p (fun w => sumRangeNZ p (fun z =>
        if ((u : Int) + (w : Int) + (z : Int)) % (p : Int) = 0 then
          chi p ((w : Int) * (z : Int) * Gu + (z : Int) * (u : Int) * Gw +
                 (u : Int) * (w : Int) * Gz + (u : Int) * (w : Int) * (z : Int) * K)
        else 0))) =
        sumRangeNZ p (fun u => sumRangeNZ p (fun x =>
          if ((x : Int) + 1) % (p : Int) ≠ 0 then
            chi p (A x + (u : Int) * ((x : Int) * (-1 - (x : Int))) * K)
          else 0)) := sumZ_congr hinner_u
    rw [hrew_u]
    unfold sumRangeNZ
    rw [sumZ_swap]
    -- Now evaluate inner sum over `u ∈ 1..p-1` for each `x`:
    have hinner_x : ∀ x ∈ (List.range p).filter (fun y => y != 0),
        sumZ ((List.range p).filter (fun y => y != 0)) (fun u =>
          if ((x : Int) + 1) % (p : Int) ≠ 0 then
            chi p (A x + (u : Int) * ((x : Int) * (-1 - (x : Int))) * K)
          else 0) =
        (if K % (p : Int) = 0 then ((p - 1 : Nat) : Int) else -1) *
        (if ((x : Int) + 1) % (p : Int) ≠ 0 then chi p (A x) else 0) := by
      intro x hx
      rw [List.mem_filter] at hx
      have hxlt := List.mem_range.mp hx.1
      have hxne : x ≠ 0 := by simpa [bne] using hx.2
      have hxnz : (x : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      by_cases hx1 : ((x : Int) + 1) % (p : Int) = 0
      · simp only [hx1, ne_eq, not_true_eq_false, ↓reduceIte, Int.mul_zero]
        exact sumZ_zero _
      · simp only [ne_eq, hx1, not_false_eq_true, ↓reduceIte]
        by_cases hK : K % (p : Int) = 0
        · rw [if_pos hK]
          have hconst : sumZ ((List.range p).filter (fun y => y != 0)) (fun u =>
              chi p (A x + (u : Int) * ((x : Int) * (-1 - (x : Int))) * K)) =
              sumZ ((List.range p).filter (fun y => y != 0)) (fun _ => chi p (A x)) := by
            apply sumZ_congr; intro u _
            apply chi_congr
            rw [Int.add_emod, Int.mul_emod _ K, hK, Int.mul_zero, Int.zero_emod, Int.add_zero, Int.emod_emod]
          rw [hconst, sumZ_const, length_rangeNZ hp_pos]
        · rw [if_neg hK]
          have hneg_x1 : (-1 - (x : Int)) % (p : Int) ≠ 0 := by
            intro h0
            apply hx1
            obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
            exact Int.emod_eq_zero_of_dvd ⟨-q, by rw [Int.mul_neg]; omega⟩
          have hcoeff_nz : (((x : Int) * (-1 - (x : Int))) * K) % (p : Int) ≠ 0 :=
            hp.1.mul_mod_ne_zero (hp.1.mul_mod_ne_zero hxnz hneg_x1) hK
          have hlin := sum_chi_linear hp hcoeff_nz (A x)
          rw [sumRange_eq_zero_add_nz hp_pos] at hlin
          have hcongr_u : sumRangeNZ p (fun u => chi p (((x : Int) * (-1 - (x : Int)) * K) * (u : Int) + A x)) =
              sumZ ((List.range p).filter (fun y => y != 0)) (fun u =>
                chi p (A x + (u : Int) * ((x : Int) * (-1 - (x : Int))) * K)) := by
            apply sumZ_congr; intro u _
            have : ((x : Int) * (-1 - (x : Int)) * K) * (u : Int) + A x =
                A x + (u : Int) * ((x : Int) * (-1 - (x : Int))) * K := by
              have hcomm : ((x : Int) * (-1 - (x : Int)) * K) * (u : Int) =
                  (u : Int) * ((x : Int) * (-1 - (x : Int))) * K := by ac_rfl
              omega
            rw [this]
          rw [hcongr_u] at hlin
          have h0 : ((x : Int) * (-1 - (x : Int)) * K) * ((0 : Nat) : Int) + A x = A x := by omega
          rw [h0] at hlin
          omega
    rw [sumZ_congr hinner_x, sumZ_mul_left]
    rfl
  -- Step B: Compute `Qsum mod p` via `sum_chi_quad_mod_p`!
  have hQsum_mod : (p : Int) ∣ ((-chi p (-1)) * Qsum - (chi p Gu + chi p Gw + chi p Gz)) := by
    have hquad := sum_chi_quad_mod_p hp (-Gu) (-Gu - Gw + Gz) (-Gw)
    -- Split `sumRange p (fun x => chi p (A x))` into `x = 0`, `x = p - 1`, and the rest (`Qsum`)!
    have hsplit_full : sumRange p (fun x => chi p (A x)) =
        chi p (A 0) + chi p (A (p - 1)) + Qsum := by
      rw [sumRange_eq_zero_add_nz hp_pos]
      have hnz_split : sumRangeNZ p (fun x => chi p (A x)) =
          chi p (A (p - 1)) + Qsum := by
        -- `x ∈ 1..p-1` has `(x + 1) % p = 0 ↔ x = p - 1`
        have hiff : ∀ x ∈ (List.range p).filter (fun y => y != 0),
            ((x : Int) + 1) % (p : Int) = 0 ↔ x = p - 1 := by
          intro x hx
          rw [List.mem_filter] at hx
          have hxlt := List.mem_range.mp hx.1
          have hxne : x ≠ 0 := by simpa [bne] using hx.2
          constructor
          · intro h0
            have hsub : (p : Int) ∣ ((x : Int) + 1 - (p : Int)) := by
              obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
              exact ⟨q - 1, by rw [Int.mul_sub, Int.mul_one]; omega⟩
            have := int_eq_zero_of_dvd_of_lt hp_pos hsub (by omega) (by omega)
            omega
          · rintro rfl
            have : ((p - 1 : Nat) : Int) + 1 = (p : Int) := by omega
            rw [this, Int.emod_self]
        have hdecomp : sumRangeNZ p (fun x => chi p (A x)) =
            sumRangeNZ p (fun x => if x = p - 1 then chi p (A (p - 1)) else 0) + Qsum := by
          change sumZ ((List.range p).filter (fun x => x != 0)) (fun x => chi p (A x)) =
            sumZ ((List.range p).filter (fun x => x != 0)) (fun x => if x = p - 1 then chi p (A (p - 1)) else 0) +
            sumZ ((List.range p).filter (fun x => x != 0)) (fun x => if ((x : Int) + 1) % (p : Int) ≠ 0 then chi p (A x) else 0)
          rw [← sumZ_add]
          apply sumZ_congr; intro x hx
          by_cases hxp : x = p - 1
          · subst hxp
            have h0 := (hiff (p - 1) hx).mpr rfl
            simp [h0]
          · have hne : ((x : Int) + 1) % (p : Int) ≠ 0 := fun h => hxp ((hiff x hx).mp h)
            simp [hxp, hne]
        rw [hdecomp]
        congr 1
        let L := (List.range p).filter (fun y => y != 0)
        have hndL : L.Nodup := List.nodup_range.filter _
        have hpm1_mem : p - 1 ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [bne]; omega⟩
        exact sumZ_single _ hndL hpm1_mem
      rw [hnz_split]; omega
    have hA0 : chi p (A 0) = chi p (-1) * chi p Gw := by
      have : A 0 = -Gw := by simp [A]
      rw [this, chi_neg hp]
    have hAm1 : chi p (A (p - 1)) = chi p (-1) * chi p Gz := by
      have hmod : A (p - 1) % (p : Int) = (-Gz) % (p : Int) := by
        have hpm : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
        simp only [A, hpm]
        have halg : (-Gu) * ((p : Int) - 1) * ((p : Int) - 1) + (-Gu - Gw + Gz) * ((p : Int) - 1) + (-Gw) =
            (-Gz) + (p : Int) * ((-Gu) * ((p : Int) - 2) + (-Gu - Gw + Gz)) := by
          have ht1 : (-Gu) * ((p : Int) - 1) * ((p : Int) - 1) =
              (-Gu) * ((p : Int) * (p : Int)) - 2 * ((-Gu) * (p : Int)) + (-Gu) := by
            rw [Int.mul_sub (-Gu), Int.mul_one, Int.sub_mul, Int.mul_sub (-Gu * (p : Int)), Int.mul_one,
              Int.mul_sub (-Gu), Int.mul_one, Int.mul_assoc (-Gu) (p : Int) (p : Int)]
            omega
          have ht2 : (-Gu - Gw + Gz) * ((p : Int) - 1) = (-Gu - Gw + Gz) * (p : Int) - (-Gu - Gw + Gz) := by
            rw [Int.mul_sub, Int.mul_one]
          have hr : (p : Int) * ((-Gu) * ((p : Int) - 2) + (-Gu - Gw + Gz)) =
              (-Gu) * ((p : Int) * (p : Int)) - 2 * ((-Gu) * (p : Int)) + (-Gu - Gw + Gz) * (p : Int) := by
            rw [Int.mul_add, Int.mul_sub (-Gu), Int.mul_sub (p : Int)]
            have ha : (p : Int) * ((-Gu) * (p : Int)) = (-Gu) * ((p : Int) * (p : Int)) := by ac_rfl
            have hb : (p : Int) * ((-Gu) * 2) = 2 * ((-Gu) * (p : Int)) := by ac_rfl
            have hc : (p : Int) * (-Gu - Gw + Gz) = (-Gu - Gw + Gz) * (p : Int) := Int.mul_comm _ _
            rw [ha, hb, hc]
          rw [ht1, ht2, hr]
          omega
        rw [halg, Int.add_mul_emod_self_left]
      rw [chi_congr hmod, chi_neg hp]
    have hdvd_Q : (p : Int) ∣ (Qsum + chi p (-1) * (chi p Gu + chi p Gw + chi p Gz)) := by
      apply Int.dvd_of_emod_eq_zero
      have heq : Qsum + chi p (-1) * (chi p Gu + chi p Gw + chi p Gz) =
          sumRange p (fun x => chi p (A x)) - (-chi p (-Gu)) := by
        rw [hsplit_full, hA0, hAm1, chi_neg hp Gu, Int.mul_add, Int.mul_add]
        omega
      rw [heq, Int.sub_emod]
      change (sumRange p (fun x => chi p (A x)) % (p : Int) - (-chi p (-Gu)) % (p : Int)) % (p : Int) = 0
      rw [hquad]; simp
    obtain ⟨q, hq⟩ := hdvd_Q
    refine ⟨(-chi p (-1)) * q, ?_⟩
    have hmul : (-chi p (-1)) * (Qsum + chi p (-1) * (chi p Gu + chi p Gw + chi p Gz)) = (-chi p (-1)) * ((p : Int) * q) :=
      congrArg (fun t => (-chi p (-1)) * t) hq
    rw [Int.mul_add, ← Int.mul_assoc, Int.neg_mul (chi p (-1)) (chi p (-1)), chi_neg_one_sq hp] at hmul
    have h1 : (-1 : Int) * (chi p Gu + chi p Gw + chi p Gz) = -(chi p Gu + chi p Gw + chi p Gz) := by omega
    have h2 : (-chi p (-1)) * ((p : Int) * q) = (p : Int) * ((-chi p (-1)) * q) := by ac_rfl
    omega
  -- Step C: Combine Steps A and B!
  rw [hbdy2_eval F111, hbdy2_eval F0]
  obtain ⟨q, hq⟩ := hQsum_mod
  have hQ_eq : (-chi p (-1)) * Qsum = (chi p Gu + chi p Gw + chi p Gz) + (p : Int) * q := by omega
  have hcoeff : ((if F111 % (p : Int) = 0 then ((p - 1 : Nat) : Int) else -1) -
                 (if F0 % (p : Int) = 0 then ((p - 1 : Nat) : Int) else -1)) =
      (p : Int) * ((if F111 % (p : Int) = 0 then (1 : Int) else 0) -
                   (if F0 % (p : Int) = 0 then (1 : Int) else 0)) := by
    by_cases h1 : F111 % (p : Int) = 0 <;> by_cases h2 : F0 % (p : Int) = 0 <;> simp [h1, h2] <;> omega
  have hdiff : (-chi p (-1)) *
      ((if F111 % (p : Int) = 0 then ((p - 1 : Nat) : Int) else -1) * Qsum -
       (if F0 % (p : Int) = 0 then ((p - 1 : Nat) : Int) else -1) * Qsum) =
      (p : Int) * ((if F111 % (p : Int) = 0 then (1 : Int) else 0) -
                   (if F0 % (p : Int) = 0 then (1 : Int) else 0)) * ((-chi p (-1)) * Qsum) := by
    rw [← Int.sub_mul, hcoeff]
    ac_rfl
  rw [hdiff, hQ_eq, Int.mul_add]
  refine ⟨((if F111 % (p : Int) = 0 then (1 : Int) else 0) -
           (if F0 % (p : Int) = 0 then (1 : Int) else 0)) * q, ?_⟩
  have : (p : Int) * ((if F111 % (p : Int) = 0 then (1 : Int) else 0) -
           (if F0 % (p : Int) = 0 then (1 : Int) else 0)) * ((p : Int) * q) =
      (p : Int) * (p : Int) * (((if F111 % (p : Int) = 0 then (1 : Int) else 0) -
           (if F0 % (p : Int) = 0 then (1 : Int) else 0)) * q) := by ac_rfl
  omega

/-- Helper: `∑_{P=0}^{p-1} (1 + χ(-4P)) * χ(P) = (p - 1) * χ(-1)`. -/
theorem sum_Q0_weight {p : Nat} (hp : IsOddPrime p) :
    sumRange p (fun P => (1 + chi p (((0 : Nat) : Int) * ((0 : Nat) : Int) - 4 * (P : Int))) * chi p (P : Int)) =
    ((p - 1 : Nat) : Int) * chi p (-1) := by
  have hp_pos := hp.pos
  have hge3 := hp.ge3
  have h2nz : (2 : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hsplit : sumRange p (fun P => (1 + chi p (((0 : Nat) : Int) * ((0 : Nat) : Int) - 4 * (P : Int))) * chi p (P : Int)) =
      sumRange p (fun P => chi p (P : Int)) +
      sumRange p (fun P => chi p (-4 * (P : Int)) * chi p (P : Int)) := by
    unfold sumRange
    rw [← sumZ_add]
    apply sumZ_congr; intro P _
    have h0 : ((0 : Nat) : Int) * ((0 : Nat) : Int) - 4 * (P : Int) = -4 * (P : Int) := by omega
    rw [h0, Int.add_mul, Int.one_mul]
  rw [hsplit, sum_chi_eq_zero hp, Int.zero_add, sumRange_eq_zero_add_nz hp_pos]
  have h0 : chi p (-4 * ((0 : Nat) : Int)) * chi p ((0 : Nat) : Int) = 0 := by
    change _ * chi p 0 = 0; rw [chi_zero hp, Int.mul_zero]
  rw [h0, Int.zero_add]
  have hnz : sumRangeNZ p (fun P => chi p (-4 * (P : Int)) * chi p (P : Int)) =
      sumRangeNZ p (fun _ => chi p (-1)) := by
    apply sumZ_congr; intro P hP
    rw [List.mem_filter] at hP
    have hPlt := List.mem_range.mp hP.1
    have hPne : P ≠ 0 := by simpa [bne] using hP.2
    have hPnz : (P : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have h4 : -4 * (P : Int) = (-1) * (2 * 2) * (P : Int) := by omega
    rw [h4, chi_mul hp, chi_mul hp, chi_sq hp, if_neg h2nz, Int.mul_one, Int.mul_assoc,
      ← chi_mul hp, chi_sq hp, if_neg hPnz, Int.mul_one]
  rw [hnz]
  unfold sumRangeNZ
  rw [sumZ_const, length_rangeNZ hp_pos]

/-- Helper: `∑_{P=0}^{p-1} (1 + χ(Q² - 4P))` for `Q ≠ 0` summed against `χ(Q)` is `0`. -/
theorem sum_Qnz_const_zero {p : Nat} (hp : IsOddPrime p) :
    sumRangeNZ p (fun Q => sumRange p (fun P =>
      (1 + chi p ((Q : Int) * (Q : Int) - 4 * (P : Int))) * chi p (Q : Int))) = 0 := by
  have hp_pos := hp.pos
  have hge3 := hp.ge3
  have h1 := sum_double_edge_Qnz hp (fun _ => 1) (fun _ _ _ => rfl)
  have hcongr : sumRangeNZ p (fun Q => sumRange p (fun P =>
      (1 + chi p ((Q : Int) * (Q : Int) - 4 * (P : Int))) * chi p (Q : Int))) =
      sumRangeNZ p (fun Q => sumRange p (fun P =>
        (1 + chi p ((Q : Int) * (Q : Int) - 4 * (P : Int))) * chi p ((Q : Int) * 1))) := by
    apply sumZ_congr; intro Q _; apply sumZ_congr; intro P _; rw [Int.mul_one]
  rw [hcongr, h1]
  have hs0 : sumRangeNZ p (fun R => chi p (R : Int) * chi p 1) = 0 := by
    have h2 : sumRangeNZ p (fun R => chi p (R : Int) * chi p 1) = sumRangeNZ p (fun R => chi p (R : Int)) :=
      sumZ_congr (fun _ _ => by rw [chi_one hp, Int.mul_one])
    rw [h2]
    have := sum_chi_eq_zero hp; rw [sumRange_eq_zero_add_nz hp_pos] at this
    simp [chi_zero hp] at this; exact this
  rw [hs0, Int.mul_zero]

/-- Exact interior `Y-Δ` bijection on `{(Ra, Rb, Rc) ∈ (1..p-1)³ : Σ ≢ 0} ↔ {(eu, ew, ez) ∈ (1..p-1)³ : eu+ew+ez ≢ 0}`. -/
theorem y_int_eq_d_int {p : Nat} (hp : IsOddPrime p) (G0 Gu Gw Gz G111 : Int) :
    sumRangeNZ p (fun Ra => sumRangeNZ p (fun Rb => sumRangeNZ p (fun Rc =>
      if ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) % (p : Int) ≠ 0 then
        chi p ((Ra : Int) * (Rb : Int) * (Rc : Int)) *
        chi p (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz +
               ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) * G0)
      else 0))) =
    sumRangeNZ p (fun eu => sumRangeNZ p (fun ew => sumRangeNZ p (fun ez =>
      if ((eu : Int) + (ew : Int) + (ez : Int)) % (p : Int) ≠ 0 then
        chi p (psiDelta G0 Gu Gw Gz G111 (eu : Int) (ew : Int) (ez : Int))
      else 0))) := by
  have hp_pos := hp.pos
  have hge3 := hp.ge3
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  let L := (List.range p).filter (fun x => x != 0)
  have hndL : L.Nodup := List.nodup_range.filter _
  -- Build the flat nodup list of all triples `L × L × L`
  let L3 : List (Nat × Nat × Nat) :=
    L.flatMap (fun a => L.flatMap (fun b => L.map (fun c => (a, b, c))))
  have hnd_L3 : L3.Nodup := by
    have hflat_nd : ∀ {α β : Type} (l : List α) (f : α → List β),
        l.Nodup → (∀ a ∈ l, (f a).Nodup) →
        (∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ y ∈ f a₁, y ∉ f a₂) →
        (l.flatMap f).Nodup := by
      intro α β l f hnd hfa hdisj
      induction l with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        have ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hfa a (List.mem_cons_self ..),
          ih hnd_as (fun x hx => hfa x (List.mem_cons_of_mem a hx))
            (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne), ?_⟩
        intro y hy1 z hz heq
        subst heq
        have ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hz
        have hab : a ≠ b := fun h => ha_not (h ▸ hb)
        exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hab y hy1 hyb
    apply hflat_nd L _ hndL
    · intro a _
      apply hflat_nd L _ hndL
      · intro b _
        have hmap_nd : ∀ (m : List Nat), m.Nodup → (m.map (fun c => (a, b, c))).Nodup := by
          intro m hm
          induction m with
          | nil => exact List.nodup_nil
          | cons c cs ih =>
            have ⟨hc, hndcs⟩ := List.nodup_cons.mp hm
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hndcs⟩
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨c', hc', heq⟩ := hmem
            have hcc : c' = c := congrArg Prod.snd (congrArg Prod.snd heq)
            subst hcc; exact hc hc'
        exact hmap_nd L hndL
      · intro b1 _ b2 _ hne y hy1 hy2
        rw [List.mem_map] at hy1 hy2
        obtain ⟨c1, _, rfl⟩ := hy1
        obtain ⟨c2, _, h⟩ := hy2
        injection h with _ h2; injection h2 with hb _; exact hne hb.symm
    · intro a1 _ a2 _ hne y hy1 hy2
      rw [List.mem_flatMap] at hy1 hy2
      obtain ⟨b1, _, hy1⟩ := hy1; rw [List.mem_map] at hy1; obtain ⟨c1, _, rfl⟩ := hy1
      obtain ⟨b2, _, hy2⟩ := hy2; rw [List.mem_map] at hy2; obtain ⟨c2, _, h⟩ := hy2
      injection h with ha _; exact hne ha.symm
  have hsum_L3 : ∀ (F : Nat → Nat → Nat → Int),
      sumRangeNZ p (fun a => sumRangeNZ p (fun b => sumRangeNZ p (fun c => F a b c))) =
      sumZ L3 (fun t => F t.1 t.2.1 t.2.2) := by
    intro F
    have hflat_sum : ∀ {α β : Type} (l : List α) (g : α → List β) (h : β → Int),
        sumZ (l.flatMap g) h = sumZ l (fun a => sumZ (g a) h) := by
      intro α β l g h
      induction l with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, sumZ_append, ih]
    have hmap_sum : ∀ {α β : Type} (l : List α) (g : α → β) (h : β → Int),
        sumZ (l.map g) h = sumZ l (fun a => h (g a)) := by
      intro α β l g h
      induction l with
      | nil => rfl
      | cons a as ih => simp [sumZ_cons, ih]
    unfold sumRangeNZ
    change sumZ L (fun a => sumZ L (fun b => sumZ L (fun c => F a b c))) = _
    simp only [L3, hflat_sum, hmap_sum]
  rw [hsum_L3, hsum_L3]
  let pY : Nat × Nat × Nat → Bool := fun t =>
    decide (((t.1 : Int) * (t.2.1 : Int) + (t.2.1 : Int) * (t.2.2 : Int) + (t.2.2 : Int) * (t.1 : Int)) % (p : Int) ≠ 0)
  let pD : Nat × Nat × Nat → Bool := fun t =>
    decide (((t.1 : Int) + (t.2.1 : Int) + (t.2.2 : Int)) % (p : Int) ≠ 0)
  have hfiltY : sumZ L3 (fun t =>
      if ((t.1 : Int) * (t.2.1 : Int) + (t.2.1 : Int) * (t.2.2 : Int) + (t.2.2 : Int) * (t.1 : Int)) % (p : Int) ≠ 0 then
        chi p ((t.1 : Int) * (t.2.1 : Int) * (t.2.2 : Int)) *
        chi p (G111 + (t.1 : Int) * Gu + (t.2.1 : Int) * Gw + (t.2.2 : Int) * Gz +
               ((t.1 : Int) * (t.2.1 : Int) + (t.2.1 : Int) * (t.2.2 : Int) + (t.2.2 : Int) * (t.1 : Int)) * G0)
      else 0) =
      sumZ (L3.filter pY) (fun t =>
        chi p ((t.1 : Int) * (t.2.1 : Int) * (t.2.2 : Int)) *
        chi p (G111 + (t.1 : Int) * Gu + (t.2.1 : Int) * Gw + (t.2.2 : Int) * Gz +
               ((t.1 : Int) * (t.2.1 : Int) + (t.2.1 : Int) * (t.2.2 : Int) + (t.2.2 : Int) * (t.1 : Int)) * G0)) := by
    rw [← sumZ_ite_eq_filter]
    apply sumZ_congr; intro t _; simp [pY]
  have hfiltD : sumZ L3 (fun t =>
      if ((t.1 : Int) + (t.2.1 : Int) + (t.2.2 : Int)) % (p : Int) ≠ 0 then
        chi p (psiDelta G0 Gu Gw Gz G111 (t.1 : Int) (t.2.1 : Int) (t.2.2 : Int))
      else 0) =
      sumZ (L3.filter pD) (fun t =>
        chi p (psiDelta G0 Gu Gw Gz G111 (t.1 : Int) (t.2.1 : Int) (t.2.2 : Int))) := by
    rw [← sumZ_ite_eq_filter]
    apply sumZ_congr; intro t _; simp [pD]
  rw [hfiltY, hfiltD]
  -- Define the explicit `Y-Δ` bijection `fwd` and `inv`!
  let fwd : Nat × Nat × Nat → Nat × Nat × Nat := fun t =>
    let S := (t.1 : Int) * (t.2.1 : Int) + (t.2.1 : Int) * (t.2.2 : Int) + (t.2.2 : Int) * (t.1 : Int)
    (modNat p (S * (invMod p (t.1 : Int) : Int)),
     modNat p (S * (invMod p (t.2.1 : Int) : Int)),
     modNat p (S * (invMod p (t.2.2 : Int) : Int)))
  let inv : Nat × Nat × Nat → Nat × Nat × Nat := fun t =>
    let S := (t.1 : Int) + (t.2.1 : Int) + (t.2.2 : Int)
    let iS := (invMod p S : Int)
    (modNat p ((t.2.1 : Int) * (t.2.2 : Int) * iS),
     modNat p ((t.2.2 : Int) * (t.1 : Int) * iS),
     modNat p ((t.1 : Int) * (t.2.1 : Int) * iS))
  have hmem_L3 : ∀ a b c, (a, b, c) ∈ L3 ↔ a ∈ L ∧ b ∈ L ∧ c ∈ L := by
    intro a b c
    simp only [L3, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a', ha', b', hb', c', hc', h⟩
      injection h with h1 h2; injection h2 with h2 h3; subst h1; subst h2; subst h3
      exact ⟨ha', hb', hc'⟩
    · rintro ⟨ha, hb, hc⟩
      exact ⟨a, ha, b, hb, c, hc, rfl⟩
  have hmem_L : ∀ x, x ∈ L ↔ 1 ≤ x ∧ x < p := by
    intro x
    simp only [L, List.mem_filter, List.mem_range, bne_iff_ne]
    omega
  have hnz_of_L : ∀ x, x ∈ L → (x : Int) % (p : Int) ≠ 0 := by
    intro x hx; have ⟨h1, h2⟩ := (hmem_L x).mp hx
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hmodNat_mem_L : ∀ v : Int, v % (p : Int) ≠ 0 → modNat p v ∈ L := by
    intro v hv
    rw [hmem_L]
    have hlt := modNat_lt hp_pos v
    have hne : modNat p v ≠ 0 := by
      intro h0; have hc := modNat_coe hp_pos v; rw [h0] at hc; exact hv hc.symm
    omega
  -- Helper: `a % p = b % p → modNat p a = modNat p b` and `b < p → a % p = b → modNat p a = b`
  have hmodNat_eq_of_lt : ∀ (v : Int) (x : Nat), x < p → v % (p : Int) = (x : Int) → modNat p v = x := by
    intro v x hx h
    have hc := modNat_coe hp_pos v; rw [h] at hc; omega
  -- Helper: `(invMod p x : Int) % p ≠ 0` when `x % p ≠ 0`
  have hinv_nz : ∀ x : Int, x % (p : Int) ≠ 0 → (invMod p x : Int) % (p : Int) ≠ 0 := by
    intro x hx
    have hlt := invMod_lt hp_pos x
    have hne := invMod_ne_zero hp.1 hx
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  -- Key algebraic identity for `fwd`: `eu + ew + ez ≡ S² / (Ra * Rb * Rc) (mod p)`
  have hfwd_sum : ∀ (Ra Rb Rc : Nat), Ra ∈ L → Rb ∈ L → Rc ∈ L →
      let S := (Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)
      let t := fwd (Ra, Rb, Rc)
      (((t.1 : Int) + (t.2.1 : Int) + (t.2.2 : Int)) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
      (S * S) % (p : Int) := by
    intro Ra Rb Rc hRa hRb hRc
    dsimp only [fwd]
    have hRa_nz := hnz_of_L Ra hRa
    have hRb_nz := hnz_of_L Rb hRb
    have hRc_nz := hnz_of_L Rc hRc
    have hmA := mul_invMod_mod hp.1 hRa_nz; rw [h1mod] at hmA
    have hmB := mul_invMod_mod hp.1 hRb_nz; rw [h1mod] at hmB
    have hmC := mul_invMod_mod hp.1 hRc_nz; rw [h1mod] at hmC
    have hS_def : ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) =
        ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) := rfl
    let S := (Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)
    have ht1 : ((modNat p (S * (invMod p (Ra : Int) : Int)) : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
        (S * ((Rb : Int) * (Rc : Int))) % (p : Int) := by
      rw [Int.mul_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.mul_emod]
      have : S * (invMod p (Ra : Int) : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) =
          ((Ra : Int) * (invMod p (Ra : Int) : Int)) * (S * ((Rb : Int) * (Rc : Int))) := by ac_rfl
      rw [this, Int.mul_emod, hmA, Int.one_mul, Int.emod_emod]
    have ht2 : ((modNat p (S * (invMod p (Rb : Int) : Int)) : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
        (S * ((Rc : Int) * (Ra : Int))) % (p : Int) := by
      rw [Int.mul_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.mul_emod]
      have : S * (invMod p (Rb : Int) : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) =
          ((Rb : Int) * (invMod p (Rb : Int) : Int)) * (S * ((Rc : Int) * (Ra : Int))) := by ac_rfl
      rw [this, Int.mul_emod, hmB, Int.one_mul, Int.emod_emod]
    have ht3 : ((modNat p (S * (invMod p (Rc : Int) : Int)) : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
        (S * ((Ra : Int) * (Rb : Int))) % (p : Int) := by
      rw [Int.mul_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.mul_emod]
      have : S * (invMod p (Rc : Int) : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) =
          ((Rc : Int) * (invMod p (Rc : Int) : Int)) * (S * ((Ra : Int) * (Rb : Int))) := by ac_rfl
      rw [this, Int.mul_emod, hmC, Int.one_mul, Int.emod_emod]
    rw [Int.add_mul, Int.add_mul, Int.add_emod, Int.add_emod (_ * _), ht1, ht2, ht3,
      ← Int.add_emod (S * _), ← Int.add_emod]
    congr 1
    rw [← Int.mul_add, ← Int.mul_add]
    congr 1; change (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int) + (Ra : Int) * (Rb : Int) = S
    simp only [S]; omega
  -- Key algebraic identity for `psiDelta (fwd (Ra, Rb, Rc))`:
  -- `psiDelta (fwd t) * (Ra * Rb * Rc) ≡ S² * (G111 + Ra*Gu + Rb*Gw + Rc*Gz + S*G0) (mod p)`!
  have hfwd_psi : ∀ (Ra Rb Rc : Nat), Ra ∈ L → Rb ∈ L → Rc ∈ L →
      let S := (Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)
      let t := fwd (Ra, Rb, Rc)
      (psiDelta G0 Gu Gw Gz G111 (t.1 : Int) (t.2.1 : Int) (t.2.2 : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
      ((S * S) * (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz + S * G0)) % (p : Int) := by
    intro Ra Rb Rc hRa hRb hRc
    have hRa_nz := hnz_of_L Ra hRa
    have hRb_nz := hnz_of_L Rb hRb
    have hRc_nz := hnz_of_L Rc hRc
    have hmA := mul_invMod_mod hp.1 hRa_nz; rw [h1mod] at hmA
    have hmB := mul_invMod_mod hp.1 hRb_nz; rw [h1mod] at hmB
    have hmC := mul_invMod_mod hp.1 hRc_nz; rw [h1mod] at hmC
    let S := (Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)
    let eu : Int := (modNat p (S * (invMod p (Ra : Int) : Int)) : Int)
    let ew : Int := (modNat p (S * (invMod p (Rb : Int) : Int)) : Int)
    let ez : Int := (modNat p (S * (invMod p (Rc : Int) : Int)) : Int)
    have heu_m : eu % (p : Int) = (S * (invMod p (Ra : Int) : Int)) % (p : Int) := by
      simp only [eu]; rw [modNat_coe hp_pos, Int.emod_emod]
    have hew_m : ew % (p : Int) = (S * (invMod p (Rb : Int) : Int)) % (p : Int) := by
      simp only [ew]; rw [modNat_coe hp_pos, Int.emod_emod]
    have hez_m : ez % (p : Int) = (S * (invMod p (Rc : Int) : Int)) % (p : Int) := by
      simp only [ez]; rw [modNat_coe hp_pos, Int.emod_emod]
    have hterm1 : (((eu + ew + ez) * G111) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
        ((S * S) * G111) % (p : Int) := by
      have hcomm : ((eu + ew + ez) * G111) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) =
          ((eu + ew + ez) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) * G111 := by ac_rfl
      rw [hcomm, Int.mul_emod, hfwd_sum Ra Rb Rc hRa hRb hRc, ← Int.mul_emod]
    have hterm2 : ((ew * ez * Gu) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
        ((S * S) * ((Ra : Int) * Gu)) % (p : Int) := by
      have h1 : (ew * ez * Gu * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
          (((S * (invMod p (Rb : Int) : Int)) * (S * (invMod p (Rc : Int) : Int))) * Gu *
            ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) := by
        rw [Int.mul_emod, Int.mul_emod (ew * ez), Int.mul_emod ew ez, hew_m, hez_m,
          ← Int.mul_emod (S * _), ← Int.mul_emod ((S * _) * (S * _)), ← Int.mul_emod]
      rw [h1]
      have h2 : S * (invMod p (Rb : Int) : Int) * (S * (invMod p (Rc : Int) : Int)) * Gu *
          ((Ra : Int) * (Rb : Int) * (Rc : Int)) =
          ((Rb : Int) * (invMod p (Rb : Int) : Int)) * (((Rc : Int) * (invMod p (Rc : Int) : Int)) *
          ((S * S) * ((Ra : Int) * Gu))) := by ac_rfl
      rw [h2, Int.mul_emod, hmB, Int.one_mul, Int.emod_emod, Int.mul_emod, hmC, Int.one_mul, Int.emod_emod]
    have hterm3 : ((ez * eu * Gw) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
        ((S * S) * ((Rb : Int) * Gw)) % (p : Int) := by
      have h1 : (ez * eu * Gw * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
          (((S * (invMod p (Rc : Int) : Int)) * (S * (invMod p (Ra : Int) : Int))) * Gw *
            ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) := by
        rw [Int.mul_emod, Int.mul_emod (ez * eu), Int.mul_emod ez eu, hez_m, heu_m,
          ← Int.mul_emod (S * _), ← Int.mul_emod ((S * _) * (S * _)), ← Int.mul_emod]
      rw [h1]
      have h2 : S * (invMod p (Rc : Int) : Int) * (S * (invMod p (Ra : Int) : Int)) * Gw *
          ((Ra : Int) * (Rb : Int) * (Rc : Int)) =
          ((Rc : Int) * (invMod p (Rc : Int) : Int)) * (((Ra : Int) * (invMod p (Ra : Int) : Int)) *
          ((S * S) * ((Rb : Int) * Gw))) := by ac_rfl
      rw [h2, Int.mul_emod, hmC, Int.one_mul, Int.emod_emod, Int.mul_emod, hmA, Int.one_mul, Int.emod_emod]
    have hterm4 : ((eu * ew * Gz) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
        ((S * S) * ((Rc : Int) * Gz)) % (p : Int) := by
      have h1 : (eu * ew * Gz * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
          (((S * (invMod p (Ra : Int) : Int)) * (S * (invMod p (Rb : Int) : Int))) * Gz *
            ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) := by
        rw [Int.mul_emod, Int.mul_emod (eu * ew), Int.mul_emod eu ew, heu_m, hew_m,
          ← Int.mul_emod (S * _), ← Int.mul_emod ((S * _) * (S * _)), ← Int.mul_emod]
      rw [h1]
      have h2 : S * (invMod p (Ra : Int) : Int) * (S * (invMod p (Rb : Int) : Int)) * Gz *
          ((Ra : Int) * (Rb : Int) * (Rc : Int)) =
          ((Ra : Int) * (invMod p (Ra : Int) : Int)) * (((Rb : Int) * (invMod p (Rb : Int) : Int)) *
          ((S * S) * ((Rc : Int) * Gz))) := by ac_rfl
      rw [h2, Int.mul_emod, hmA, Int.one_mul, Int.emod_emod, Int.mul_emod, hmB, Int.one_mul, Int.emod_emod]
    have hterm5 : ((eu * ew * ez * G0) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
        ((S * S) * (S * G0)) % (p : Int) := by
      have h1 : (eu * ew * ez * G0 * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
          (((S * (invMod p (Ra : Int) : Int)) * (S * (invMod p (Rb : Int) : Int)) * (S * (invMod p (Rc : Int) : Int))) * G0 *
            ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) := by
        rw [Int.mul_emod, Int.mul_emod (eu * ew * ez), Int.mul_emod (eu * ew), Int.mul_emod eu ew,
          heu_m, hew_m, hez_m,
          ← Int.mul_emod (S * (invMod p (Ra : Int) : Int)),
          ← Int.mul_emod ((S * (invMod p (Ra : Int) : Int)) * (S * (invMod p (Rb : Int) : Int))),
          ← Int.mul_emod ((S * (invMod p (Ra : Int) : Int)) * (S * (invMod p (Rb : Int) : Int)) * (S * (invMod p (Rc : Int) : Int))),
          ← Int.mul_emod]
      rw [h1]
      have h2 : S * (invMod p (Ra : Int) : Int) * (S * (invMod p (Rb : Int) : Int)) * (S * (invMod p (Rc : Int) : Int)) * G0 *
          ((Ra : Int) * (Rb : Int) * (Rc : Int)) =
          ((Ra : Int) * (invMod p (Ra : Int) : Int)) * (((Rb : Int) * (invMod p (Rb : Int) : Int)) *
          (((Rc : Int) * (invMod p (Rc : Int) : Int)) * ((S * S) * (S * G0)))) := by ac_rfl
      rw [h2, Int.mul_emod, hmA, Int.one_mul, Int.emod_emod,
        Int.mul_emod, hmB, Int.one_mul, Int.emod_emod,
        Int.mul_emod, hmC, Int.one_mul, Int.emod_emod]
    dsimp only [psiDelta, fwd]
    change (((eu + ew + ez) * G111 + ew * ez * Gu + ez * eu * Gw + eu * ew * Gz + eu * ew * ez * G0) *
      ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) = _
    rw [Int.add_mul _ (eu * ew * ez * G0), Int.add_mul _ (eu * ew * Gz),
      Int.add_mul _ (ez * eu * Gw), Int.add_mul _ (ew * ez * Gu)]
    have hadd : ∀ x1 x2 y1 y2 : Int, x1 % (p : Int) = x2 % (p : Int) → y1 % (p : Int) = y2 % (p : Int) →
        (x1 + y1) % (p : Int) = (x2 + y2) % (p : Int) := fun _ _ _ _ hx hy => by
      rw [Int.add_emod, hx, hy, ← Int.add_emod]
    have hsum_eq := hadd _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ hterm1 hterm2) hterm3) hterm4) hterm5
    refine hsum_eq.trans ?_
    congr 1
    symm
    repeat rw [Int.mul_add]
  -- Now apply `sumZ_eq_of_bij` on `L3.filter pY` and `L3.filter pD`!
  have hpoint : ∀ t ∈ L3.filter pY,
      chi p ((t.1 : Int) * (t.2.1 : Int) * (t.2.2 : Int)) *
      chi p (G111 + (t.1 : Int) * Gu + (t.2.1 : Int) * Gw + (t.2.2 : Int) * Gz +
             ((t.1 : Int) * (t.2.1 : Int) + (t.2.1 : Int) * (t.2.2 : Int) + (t.2.2 : Int) * (t.1 : Int)) * G0) =
      chi p (psiDelta G0 Gu Gw Gz G111 ((fwd t).1 : Int) ((fwd t).2.1 : Int) ((fwd t).2.2 : Int)) := by
    intro ⟨Ra, Rb, Rc⟩ ht
    have ⟨ht3, hS_dec⟩ := List.mem_filter.mp ht
    have ⟨hRa, hRb, hRc⟩ := (hmem_L3 Ra Rb Rc).mp ht3
    have hS_nz : ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) % (p : Int) ≠ 0 :=
      of_decide_eq_true hS_dec
    have hRa_nz := hnz_of_L Ra hRa
    have hRb_nz := hnz_of_L Rb hRb
    have hRc_nz := hnz_of_L Rc hRc
    have hR_nz : ((Ra : Int) * (Rb : Int) * (Rc : Int)) % (p : Int) ≠ 0 :=
      hp.1.mul_mod_ne_zero (hp.1.mul_mod_ne_zero hRa_nz hRb_nz) hRc_nz
    have hpsi := hfwd_psi Ra Rb Rc hRa hRb hRc
    have hchi_eq : chi p (psiDelta G0 Gu Gw Gz G111 ((fwd (Ra, Rb, Rc)).1 : Int) ((fwd (Ra, Rb, Rc)).2.1 : Int) ((fwd (Ra, Rb, Rc)).2.2 : Int) *
        ((Ra : Int) * (Rb : Int) * (Rc : Int))) =
        chi p ((((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) *
                ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int))) *
               (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz +
                ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) * G0)) :=
      chi_congr hpsi
    rw [chi_mul hp, chi_mul hp (((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) *
        ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int))),
      chi_sq hp, if_neg hS_nz, Int.one_mul] at hchi_eq
    -- Multiply both sides by `chi(Ra * Rb * Rc)` (whose square is 1)!
    have hsqR : chi p ((Ra : Int) * (Rb : Int) * (Rc : Int)) * chi p ((Ra : Int) * (Rb : Int) * (Rc : Int)) = 1 := by
      rw [← chi_mul hp, chi_sq hp, if_neg hR_nz]
    have hmul := congrArg (fun v => chi p ((Ra : Int) * (Rb : Int) * (Rc : Int)) * v) hchi_eq
    dsimp only at hmul
    rw [Int.mul_comm (chi p (psiDelta _ _ _ _ _ _ _ _)) (chi p ((Ra : Int) * (Rb : Int) * (Rc : Int))),
      ← Int.mul_assoc, hsqR, Int.one_mul] at hmul
    exact hmul.symm
  rw [sumZ_congr hpoint]
  exact sumZ_eq_of_bij (hnd_L3.filter pY) (hnd_L3.filter pD) fwd inv
    (fun ⟨Ra, Rb, Rc⟩ ht => by
      have ⟨ht3, hS_dec⟩ := List.mem_filter.mp ht
      have ⟨hRa, hRb, hRc⟩ := (hmem_L3 Ra Rb Rc).mp ht3
      have hS_nz : ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) % (p : Int) ≠ 0 :=
        of_decide_eq_true hS_dec
      have hRa_nz := hnz_of_L Ra hRa
      have hRb_nz := hnz_of_L Rb hRb
      have hRc_nz := hnz_of_L Rc hRc
      refine List.mem_filter.mpr ⟨(hmem_L3 _ _ _).mpr ⟨?_, ?_, ?_⟩, decide_eq_true ?_⟩
      · exact hmodNat_mem_L _ (hp.1.mul_mod_ne_zero hS_nz (hinv_nz _ hRa_nz))
      · exact hmodNat_mem_L _ (hp.1.mul_mod_ne_zero hS_nz (hinv_nz _ hRb_nz))
      · exact hmodNat_mem_L _ (hp.1.mul_mod_ne_zero hS_nz (hinv_nz _ hRc_nz))
      · intro hsum0
        have hfs := hfwd_sum Ra Rb Rc hRa hRb hRc
        dsimp only [fwd] at hsum0 hfs
        rw [Int.mul_emod, hsum0, Int.zero_mul, Int.zero_emod] at hfs
        exact hp.1.mul_mod_ne_zero hS_nz hS_nz hfs.symm)
    (fun ⟨eu, ew, ez⟩ ht => by
      have ⟨ht3, hS_dec⟩ := List.mem_filter.mp ht
      have ⟨heu, hew, hez⟩ := (hmem_L3 eu ew ez).mp ht3
      have hS_nz : ((eu : Int) + (ew : Int) + (ez : Int)) % (p : Int) ≠ 0 := of_decide_eq_true hS_dec
      have heu_nz := hnz_of_L eu heu
      have hew_nz := hnz_of_L ew hew
      have hez_nz := hnz_of_L ez hez
      have hiS_nz := hinv_nz _ hS_nz
      have hmulS := mul_invMod_mod hp.1 hS_nz; rw [h1mod] at hmulS
      refine List.mem_filter.mpr ⟨(hmem_L3 _ _ _).mpr ⟨?_, ?_, ?_⟩, decide_eq_true ?_⟩
      · exact hmodNat_mem_L _ (hp.1.mul_mod_ne_zero (hp.1.mul_mod_ne_zero hew_nz hez_nz) hiS_nz)
      · exact hmodNat_mem_L _ (hp.1.mul_mod_ne_zero (hp.1.mul_mod_ne_zero hez_nz heu_nz) hiS_nz)
      · exact hmodNat_mem_L _ (hp.1.mul_mod_ne_zero (hp.1.mul_mod_ne_zero heu_nz hew_nz) hiS_nz)
      · -- Show `Ra*Rb + Rb*Rc + Rc*Ra ≡ eu*ew*ez / S ≢ 0 (mod p)`!
        intro hsig0
        dsimp only [inv] at hsig0
        let S := (eu : Int) + (ew : Int) + (ez : Int)
        let iS := (invMod p S : Int)
        have hsig_eq : ((modNat p ((ew : Int) * (ez : Int) * iS) : Int) * (modNat p ((ez : Int) * (eu : Int) * iS) : Int) +
            (modNat p ((ez : Int) * (eu : Int) * iS) : Int) * (modNat p ((eu : Int) * (ew : Int) * iS) : Int) +
            (modNat p ((eu : Int) * (ew : Int) * iS) : Int) * (modNat p ((ew : Int) * (ez : Int) * iS) : Int)) % (p : Int) =
            ((eu : Int) * (ew : Int) * (ez : Int) * iS) % (p : Int) := by
          have h1 : ((modNat p ((ew : Int) * (ez : Int) * iS) : Int) * (modNat p ((ez : Int) * (eu : Int) * iS) : Int)) % (p : Int) =
              ((eu : Int) * (ew : Int) * (ez : Int) * iS * iS * (ez : Int)) % (p : Int) := by
            rw [Int.mul_emod, modNat_coe hp_pos, modNat_coe hp_pos, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
            congr 1; ac_rfl
          have h2 : ((modNat p ((ez : Int) * (eu : Int) * iS) : Int) * (modNat p ((eu : Int) * (ew : Int) * iS) : Int)) % (p : Int) =
              ((eu : Int) * (ew : Int) * (ez : Int) * iS * iS * (eu : Int)) % (p : Int) := by
            rw [Int.mul_emod, modNat_coe hp_pos, modNat_coe hp_pos, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
            congr 1; ac_rfl
          have h3 : ((modNat p ((eu : Int) * (ew : Int) * iS) : Int) * (modNat p ((ew : Int) * (ez : Int) * iS) : Int)) % (p : Int) =
              ((eu : Int) * (ew : Int) * (ez : Int) * iS * iS * (ew : Int)) % (p : Int) := by
            rw [Int.mul_emod, modNat_coe hp_pos, modNat_coe hp_pos, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
            congr 1; ac_rfl
          rw [Int.add_emod, Int.add_emod (_ * _), h1, h2, h3, ← Int.add_emod (_ * (ez : Int)), ← Int.add_emod]
          have hfac : (eu : Int) * (ew : Int) * (ez : Int) * iS * iS * (ez : Int) +
              (eu : Int) * (ew : Int) * (ez : Int) * iS * iS * (eu : Int) +
              (eu : Int) * (ew : Int) * (ez : Int) * iS * iS * (ew : Int) =
              (S * iS) * ((eu : Int) * (ew : Int) * (ez : Int) * iS) := by
            rw [← Int.mul_add, ← Int.mul_add]
            have : (ez : Int) + (eu : Int) + (ew : Int) = S := by simp only [S]; omega
            rw [this]; ac_rfl
          rw [hfac, Int.mul_emod, hmulS, Int.one_mul, Int.emod_emod]
        rw [hsig_eq] at hsig0
        exact hp.1.mul_mod_ne_zero (hp.1.mul_mod_ne_zero (hp.1.mul_mod_ne_zero heu_nz hew_nz) hez_nz) hiS_nz hsig0)
    (fun ⟨Ra, Rb, Rc⟩ ht => by
      have ⟨ht3, hS_dec⟩ := List.mem_filter.mp ht
      have ⟨hRa, hRb, hRc⟩ := (hmem_L3 Ra Rb Rc).mp ht3
      have hS_nz : ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) % (p : Int) ≠ 0 :=
        of_decide_eq_true hS_dec
      have hRa_nz := hnz_of_L Ra hRa
      have hRb_nz := hnz_of_L Rb hRb
      have hRc_nz := hnz_of_L Rc hRc
      have hmA := mul_invMod_mod hp.1 hRa_nz; rw [h1mod] at hmA
      have hmB := mul_invMod_mod hp.1 hRb_nz; rw [h1mod] at hmB
      have hmC := mul_invMod_mod hp.1 hRc_nz; rw [h1mod] at hmC
      have hRalt := ((hmem_L Ra).mp hRa).2
      have hRblt := ((hmem_L Rb).mp hRb).2
      have hRclt := ((hmem_L Rc).mp hRc).2
      let S := (Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)
      let eu := modNat p (S * (invMod p (Ra : Int) : Int))
      let ew := modNat p (S * (invMod p (Rb : Int) : Int))
      let ez := modNat p (S * (invMod p (Rc : Int) : Int))
      let eS := (eu : Int) + (ew : Int) + (ez : Int)
      have heS_nz : eS % (p : Int) ≠ 0 := by
        intro h0; have hfs := hfwd_sum Ra Rb Rc hRa hRb hRc
        dsimp only [fwd] at hfs; change (eS * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) = (S * S) % (p : Int) at hfs
        rw [Int.mul_emod, h0, Int.zero_mul, Int.zero_emod] at hfs
        exact hp.1.mul_mod_ne_zero hS_nz hS_nz hfs.symm
      have hm_eS := mul_invMod_mod hp.1 heS_nz; rw [h1mod] at hm_eS
      -- Check `ew * ez * inv(eS) ≡ Ra (mod p)` by multiplying by `eS * Rb * Rc * Ra`!
      have hcheck : ∀ (x y z : Nat) (hx : x < p),
          (eS * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) = (S * S) % (p : Int) →
          ((y : Int) * (z : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) = (S * S * (x : Int)) % (p : Int) →
          modNat p ((y : Int) * (z : Int) * (invMod p eS : Int)) = x := by
        intro x y z hx hfs hyz
        apply hmodNat_eq_of_lt _ x hx
        have hR_nz : ((Ra : Int) * (Rb : Int) * (Rc : Int)) % (p : Int) ≠ 0 :=
          hp.1.mul_mod_ne_zero (hp.1.mul_mod_ne_zero hRa_nz hRb_nz) hRc_nz
        have hdvd : (p : Int) ∣ (eS * ((Ra : Int) * (Rb : Int) * (Rc : Int))) * ((y : Int) * (z : Int) * (invMod p eS : Int) - (x : Int)) := by
          apply Int.dvd_of_emod_eq_zero
          rw [Int.mul_sub, Int.sub_emod]
          have hL1 : (eS * ((Ra : Int) * (Rb : Int) * (Rc : Int)) * ((y : Int) * (z : Int) * (invMod p eS : Int))) % (p : Int) =
              (S * S * (x : Int)) % (p : Int) := by
            have : eS * ((Ra : Int) * (Rb : Int) * (Rc : Int)) * ((y : Int) * (z : Int) * (invMod p eS : Int)) =
                (eS * (invMod p eS : Int)) * ((y : Int) * (z : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) := by ac_rfl
            rw [this, Int.mul_emod, hm_eS, Int.one_mul, Int.emod_emod, hyz]
          have hR1 : (eS * ((Ra : Int) * (Rb : Int) * (Rc : Int)) * (x : Int)) % (p : Int) = (S * S * (x : Int)) % (p : Int) := by
            rw [Int.mul_emod, hfs, ← Int.mul_emod]
          rw [hL1, hR1]; simp
        rcases hp.1.dvd_mul_int hdvd with h1 | h2
        · exact absurd (Int.emod_eq_zero_of_dvd h1) (hp.1.mul_mod_ne_zero heS_nz hR_nz)
        · have h0 := Int.emod_eq_zero_of_dvd h2
          rw [Int.sub_emod, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ (x : Int)) (by omega)] at h0
          have hnn := Int.emod_nonneg ((y : Int) * (z : Int) * (invMod p eS : Int)) (by omega : (p : Int) ≠ 0)
          have hlt := Int.emod_lt_of_pos ((y : Int) * (z : Int) * (invMod p eS : Int)) (by omega : (0 : Int) < p)
          have := int_eq_zero_of_dvd_of_lt hp_pos (Int.dvd_of_emod_eq_zero h0) (by omega) (by omega)
          omega
      have hfs : (eS * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) = (S * S) % (p : Int) :=
        hfwd_sum Ra Rb Rc hRa hRb hRc
      have h1 : modNat p ((ew : Int) * (ez : Int) * (invMod p eS : Int)) = Ra := by
        apply hcheck Ra ew ez hRalt hfs
        rw [Int.mul_emod, Int.mul_emod (ew : Int) (ez : Int), modNat_coe hp_pos, modNat_coe hp_pos,
          Int.emod_emod, Int.emod_emod, ← Int.mul_emod (S * _), ← Int.mul_emod]
        have : S * (invMod p (Rb : Int) : Int) * (S * (invMod p (Rc : Int) : Int)) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) =
            ((Rb : Int) * (invMod p (Rb : Int) : Int)) * (((Rc : Int) * (invMod p (Rc : Int) : Int)) * (S * S * (Ra : Int))) := by ac_rfl
        rw [this, Int.mul_emod, hmB, Int.one_mul, Int.emod_emod, Int.mul_emod, hmC, Int.one_mul, Int.emod_emod]
      have h2 : modNat p ((ez : Int) * (eu : Int) * (invMod p eS : Int)) = Rb := by
        apply hcheck Rb ez eu hRblt hfs
        rw [Int.mul_emod, Int.mul_emod (ez : Int) (eu : Int), modNat_coe hp_pos, modNat_coe hp_pos,
          Int.emod_emod, Int.emod_emod, ← Int.mul_emod (S * _), ← Int.mul_emod]
        have : S * (invMod p (Rc : Int) : Int) * (S * (invMod p (Ra : Int) : Int)) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) =
            ((Rc : Int) * (invMod p (Rc : Int) : Int)) * (((Ra : Int) * (invMod p (Ra : Int) : Int)) * (S * S * (Rb : Int))) := by ac_rfl
        rw [this, Int.mul_emod, hmC, Int.one_mul, Int.emod_emod, Int.mul_emod, hmA, Int.one_mul, Int.emod_emod]
      have h3 : modNat p ((eu : Int) * (ew : Int) * (invMod p eS : Int)) = Rc := by
        apply hcheck Rc eu ew hRclt hfs
        rw [Int.mul_emod, Int.mul_emod (eu : Int) (ew : Int), modNat_coe hp_pos, modNat_coe hp_pos,
          Int.emod_emod, Int.emod_emod, ← Int.mul_emod (S * _), ← Int.mul_emod]
        have : S * (invMod p (Ra : Int) : Int) * (S * (invMod p (Rb : Int) : Int)) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) =
            ((Ra : Int) * (invMod p (Ra : Int) : Int)) * (((Rb : Int) * (invMod p (Rb : Int) : Int)) * (S * S * (Rc : Int))) := by ac_rfl
        rw [this, Int.mul_emod, hmA, Int.one_mul, Int.emod_emod, Int.mul_emod, hmB, Int.one_mul, Int.emod_emod]
      dsimp only [fwd, inv]
      exact Prod.ext h1 (Prod.ext h2 h3))
    (fun ⟨eu, ew, ez⟩ ht => by
      have ⟨ht3, hS_dec⟩ := List.mem_filter.mp ht
      have ⟨heu, hew, hez⟩ := (hmem_L3 eu ew ez).mp ht3
      have hS_nz : ((eu : Int) + (ew : Int) + (ez : Int)) % (p : Int) ≠ 0 := of_decide_eq_true hS_dec
      have heu_nz := hnz_of_L eu heu
      have hew_nz := hnz_of_L ew hew
      have hez_nz := hnz_of_L ez hez
      have heult := ((hmem_L eu).mp heu).2
      have hewlt := ((hmem_L ew).mp hew).2
      have hezlt := ((hmem_L ez).mp hez).2
      let S := (eu : Int) + (ew : Int) + (ez : Int)
      let iS := (invMod p S : Int)
      have hmS := mul_invMod_mod hp.1 hS_nz; rw [h1mod] at hmS
      let Ra := modNat p ((ew : Int) * (ez : Int) * iS)
      let Rb := modNat p ((ez : Int) * (eu : Int) * iS)
      let Rc := modNat p ((eu : Int) * (ew : Int) * iS)
      let Sig := (Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)
      have hSig_m : Sig % (p : Int) = ((eu : Int) * (ew : Int) * (ez : Int) * iS) % (p : Int) := by
        have h1 : ((Ra : Int) * (Rb : Int)) % (p : Int) = ((eu : Int) * (ew : Int) * (ez : Int) * iS * iS * (ez : Int)) % (p : Int) := by
          simp only [Ra, Rb]; rw [Int.mul_emod, modNat_coe hp_pos, modNat_coe hp_pos, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
          congr 1; ac_rfl
        have h2 : ((Rb : Int) * (Rc : Int)) % (p : Int) = ((eu : Int) * (ew : Int) * (ez : Int) * iS * iS * (eu : Int)) % (p : Int) := by
          simp only [Rb, Rc]; rw [Int.mul_emod, modNat_coe hp_pos, modNat_coe hp_pos, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
          congr 1; ac_rfl
        have h3 : ((Rc : Int) * (Ra : Int)) % (p : Int) = ((eu : Int) * (ew : Int) * (ez : Int) * iS * iS * (ew : Int)) % (p : Int) := by
          simp only [Rc, Ra]; rw [Int.mul_emod, modNat_coe hp_pos, modNat_coe hp_pos, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
          congr 1; ac_rfl
        simp only [Sig]
        rw [Int.add_emod, Int.add_emod ((Ra : Int) * (Rb : Int)), h1, h2, h3, ← Int.add_emod (_ * (ez : Int)), ← Int.add_emod]
        have hfac : (eu : Int) * (ew : Int) * (ez : Int) * iS * iS * (ez : Int) +
            (eu : Int) * (ew : Int) * (ez : Int) * iS * iS * (eu : Int) +
            (eu : Int) * (ew : Int) * (ez : Int) * iS * iS * (ew : Int) =
            (S * iS) * ((eu : Int) * (ew : Int) * (ez : Int) * iS) := by
          rw [← Int.mul_add, ← Int.mul_add]
          have : (ez : Int) + (eu : Int) + (ew : Int) = S := by simp only [S]; omega
          rw [this]; ac_rfl
        rw [hfac, Int.mul_emod, hmS, Int.one_mul, Int.emod_emod]
      have hcheckR : ∀ (e : Nat) (R : Nat), e < p → (R : Int) % (p : Int) ≠ 0 →
          ((R : Int) * (e : Int)) % (p : Int) = Sig % (p : Int) →
          modNat p (Sig * (invMod p (R : Int) : Int)) = e := by
        intro e R he hRnz hRe
        apply hmodNat_eq_of_lt _ e he
        have hmR := mul_invMod_mod hp.1 hRnz; rw [h1mod] at hmR
        rw [Int.mul_emod, ← hRe, ← Int.mul_emod]
        have : (R : Int) * (e : Int) * (invMod p (R : Int) : Int) = ((R : Int) * (invMod p (R : Int) : Int)) * (e : Int) := by ac_rfl
        rw [this, Int.mul_emod, hmR, Int.one_mul, Int.emod_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hRa_nz : (Ra : Int) % (p : Int) ≠ 0 := by
        simp only [Ra]; rw [modNat_coe hp_pos, Int.emod_emod]
        exact hp.1.mul_mod_ne_zero (hp.1.mul_mod_ne_zero hew_nz hez_nz) (hinv_nz _ hS_nz)
      have hRb_nz : (Rb : Int) % (p : Int) ≠ 0 := by
        simp only [Rb]; rw [modNat_coe hp_pos, Int.emod_emod]
        exact hp.1.mul_mod_ne_zero (hp.1.mul_mod_ne_zero hez_nz heu_nz) (hinv_nz _ hS_nz)
      have hRc_nz : (Rc : Int) % (p : Int) ≠ 0 := by
        simp only [Rc]; rw [modNat_coe hp_pos, Int.emod_emod]
        exact hp.1.mul_mod_ne_zero (hp.1.mul_mod_ne_zero heu_nz hew_nz) (hinv_nz _ hS_nz)
      have h1 : modNat p (Sig * (invMod p (Ra : Int) : Int)) = eu := by
        apply hcheckR eu Ra heult hRa_nz
        rw [hSig_m]; simp only [Ra]; rw [Int.mul_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.mul_emod]
        congr 1; ac_rfl
      have h2 : modNat p (Sig * (invMod p (Rb : Int) : Int)) = ew := by
        apply hcheckR ew Rb hewlt hRb_nz
        rw [hSig_m]; simp only [Rb]; rw [Int.mul_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.mul_emod]
        congr 1; ac_rfl
      have h3 : modNat p (Sig * (invMod p (Rc : Int) : Int)) = ez := by
        apply hcheckR ez Rc hezlt hRc_nz
        rw [hSig_m]; simp only [Rc]; rw [Int.mul_emod, modNat_coe hp_pos, Int.emod_emod, ← Int.mul_emod]
        congr 1; ac_rfl
      dsimp only [fwd, inv]
      exact Prod.ext h1 (Prod.ext h2 h3))
    (fun t => chi p (psiDelta G0 Gu Gw Gz G111 (t.1 : Int) (t.2.1 : Int) (t.2.2 : Int)))

/-- **Theorem 2.3 (`local_yyDelta_sum_mod_p2`):**
    For EVERY odd prime `p` and EVERY 5-tuple `(G₀, Gᵤ, G_w, G_z, G₁₁₁) ∈ ℤ⁵`:
    `sumPsiY p G0 Gu Gw Gz G111 ≡ (-1)^((p + 1)/2) * sumPsiDelta p G0 Gu Gw Gz G111 (mod p²)`. -/
theorem local_yyDelta_sum_mod_p2 {p : Nat} (hp : IsOddPrime p) (G0 Gu Gw Gz G111 : Int) :
    ((p : Int) * (p : Int)) ∣
      (sumPsiY p G0 Gu Gw Gz G111 - (-1 : Int) ^ ((p + 1) / 2) * sumPsiDelta p G0 Gu Gw Gz G111) := by
  rw [← neg_chi_neg_one hp]
  have hp_pos := hp.pos
  have hge3 := hp.ge3
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  let s_out := -chi p (-1)
  have hs_sq : s_out * s_out = 1 := by
    simp only [s_out, Int.neg_mul, Int.mul_neg, Int.neg_neg, chi_neg_one_sq hp]
  -- 1. Decompose `sumPsiDelta`:
  let D_int : Int := sumRangeNZ p (fun eu => sumRangeNZ p (fun ew => sumRangeNZ p (fun ez =>
    if ((eu : Int) + (ew : Int) + (ez : Int)) % (p : Int) ≠ 0 then
      chi p (psiDelta G0 Gu Gw Gz G111 (eu : Int) (ew : Int) (ez : Int))
    else 0)))
  have hDelta_decomp : sumPsiDelta p G0 Gu Gw Gz G111 =
      (if G111 % (p : Int) = 0 then 0 else (p : Int) * chi p (-1) * (chi p Gu + chi p Gw + chi p Gz)) +
      bdy2Sum p Gu Gw Gz G0 + D_int := by
    unfold sumPsiDelta
    -- Split `eu, ew, ez` into `0` vs `NZ`
    have hsplit3 : ∀ (f : Nat → Nat → Nat → Int),
        sumRange p (fun a => sumRange p (fun b => sumRange p (fun c => f a b c))) =
        f 0 0 0 +
        sumRangeNZ p (fun a => f a 0 0) + sumRangeNZ p (fun b => f 0 b 0) + sumRangeNZ p (fun c => f 0 0 c) +
        sumRangeNZ p (fun b => sumRangeNZ p (fun c => f 0 b c)) +
        sumRangeNZ p (fun a => sumRangeNZ p (fun c => f a 0 c)) +
        sumRangeNZ p (fun a => sumRangeNZ p (fun b => f a b 0)) +
        sumRangeNZ p (fun a => sumRangeNZ p (fun b => sumRangeNZ p (fun c => f a b c))) := by
      intro f
      rw [sumRange_eq_zero_add_nz hp_pos]
      have h0 : sumRange p (fun b => sumRange p (fun c => f 0 b c)) =
          f 0 0 0 + sumRangeNZ p (fun c => f 0 0 c) + sumRangeNZ p (fun b => f 0 b 0) +
          sumRangeNZ p (fun b => sumRangeNZ p (fun c => f 0 b c)) := by
        rw [sumRange_eq_zero_add_nz hp_pos, sumRange_eq_zero_add_nz hp_pos]
        have hnz : sumRangeNZ p (fun b => sumRange p (fun c => f 0 b c)) =
            sumRangeNZ p (fun b => f 0 b 0) + sumRangeNZ p (fun b => sumRangeNZ p (fun c => f 0 b c)) := by
          unfold sumRangeNZ; rw [← sumZ_add]
          exact sumZ_congr (fun b _ => sumRange_eq_zero_add_nz hp_pos _)
        rw [hnz]; omega
      have hnz_a : sumRangeNZ p (fun a => sumRange p (fun b => sumRange p (fun c => f a b c))) =
          sumRangeNZ p (fun a => f a 0 0) +
          sumRangeNZ p (fun a => sumRangeNZ p (fun c => f a 0 c)) +
          sumRangeNZ p (fun a => sumRangeNZ p (fun b => f a b 0)) +
          sumRangeNZ p (fun a => sumRangeNZ p (fun b => sumRangeNZ p (fun c => f a b c))) := by
        have hstep1 : sumRangeNZ p (fun a => sumRange p (fun b => sumRange p (fun c => f a b c))) =
            sumRangeNZ p (fun a => f a 0 0 + sumRangeNZ p (fun c => f a 0 c) +
              (sumRangeNZ p (fun b => f a b 0) + sumRangeNZ p (fun b => sumRangeNZ p (fun c => f a b c)))) := by
          apply sumZ_congr; intro a _
          rw [sumRange_eq_zero_add_nz hp_pos, sumRange_eq_zero_add_nz hp_pos]
          congr 1
          unfold sumRangeNZ; rw [← sumZ_add]
          exact sumZ_congr (fun b _ => sumRange_eq_zero_add_nz hp_pos _)
        rw [hstep1]
        unfold sumRangeNZ
        rw [sumZ_add, sumZ_add, sumZ_add]
        omega
      rw [h0, hnz_a]; omega
    rw [hsplit3]
    have h000 : chi p (psiDelta G0 Gu Gw Gz G111 ((0 : Nat) : Int) ((0 : Nat) : Int) ((0 : Nat) : Int)) = 0 := by
      have : psiDelta G0 Gu Gw Gz G111 ((0 : Nat) : Int) ((0 : Nat) : Int) ((0 : Nat) : Int) = 0 := by simp [psiDelta]
      rw [this, chi_zero hp]
    have h1line : ∀ (g : Nat → Int), (∀ x, g x = (x : Int) * G111) → sumRangeNZ p (fun x => chi p (g x)) = 0 := by
      intro g hg
      have hcongr : sumRangeNZ p (fun x => chi p (g x)) = sumRangeNZ p (fun x => chi p (x : Int) * chi p G111) :=
        sumZ_congr (fun x _ => by rw [hg x, chi_mul hp])
      rw [hcongr]
      unfold sumRangeNZ; rw [sumZ_mul_right]
      have hs0 : sumRangeNZ p (fun x => chi p (x : Int)) = 0 := by
        have := sum_chi_eq_zero hp; rw [sumRange_eq_zero_add_nz hp_pos] at this
        simp [chi_zero hp] at this; exact this
      change sumRangeNZ p (fun x => chi p (x : Int)) * chi p G111 = 0
      rw [hs0, Int.zero_mul]
    have ha00 := h1line (fun a => psiDelta G0 Gu Gw Gz G111 (a : Int) ((0 : Nat) : Int) ((0 : Nat) : Int))
      (fun a => by simp [psiDelta])
    have h0b0 := h1line (fun b => psiDelta G0 Gu Gw Gz G111 ((0 : Nat) : Int) (b : Int) ((0 : Nat) : Int))
      (fun b => by simp [psiDelta])
    have h00c := h1line (fun c => psiDelta G0 Gu Gw Gz G111 ((0 : Nat) : Int) ((0 : Nat) : Int) (c : Int))
      (fun c => by simp [psiDelta])
    have h0bc : sumRangeNZ p (fun b => sumRangeNZ p (fun c => chi p (psiDelta G0 Gu Gw Gz G111 ((0 : Nat) : Int) (b : Int) (c : Int)))) =
        if G111 % (p : Int) = 0 then 0 else (p : Int) * chi p (-1) * chi p Gu := by
      rw [← sum_D1_slice hp Gu G111]
      apply sumZ_congr; intro b _; apply sumZ_congr; intro c _
      congr 1; simp [psiDelta]
    have ha0c : sumRangeNZ p (fun a => sumRangeNZ p (fun c => chi p (psiDelta G0 Gu Gw Gz G111 (a : Int) ((0 : Nat) : Int) (c : Int)))) =
        if G111 % (p : Int) = 0 then 0 else (p : Int) * chi p (-1) * chi p Gw := by
      rw [← sum_D1_slice hp Gw G111]
      apply sumZ_congr; intro a _; apply sumZ_congr; intro c _
      congr 1; simp [psiDelta]; rw [Int.mul_comm (c : Int) (a : Int)]
    have hab0 : sumRangeNZ p (fun a => sumRangeNZ p (fun b => chi p (psiDelta G0 Gu Gw Gz G111 (a : Int) (b : Int) ((0 : Nat) : Int)))) =
        if G111 % (p : Int) = 0 then 0 else (p : Int) * chi p (-1) * chi p Gz := by
      rw [← sum_D1_slice hp Gz G111]
      apply sumZ_congr; intro a _; apply sumZ_congr; intro b _
      congr 1; simp [psiDelta]
    have hnz3 : sumRangeNZ p (fun eu => sumRangeNZ p (fun ew => sumRangeNZ p (fun ez =>
        chi p (psiDelta G0 Gu Gw Gz G111 (eu : Int) (ew : Int) (ez : Int))))) =
        bdy2Sum p Gu Gw Gz G0 + D_int := by
      unfold bdy2Sum
      change sumRangeNZ p (fun eu => sumRangeNZ p (fun ew => sumRangeNZ p (fun ez =>
        chi p (psiDelta G0 Gu Gw Gz G111 (eu : Int) (ew : Int) (ez : Int))))) =
        sumRangeNZ p (fun eu => sumRangeNZ p (fun ew => sumRangeNZ p (fun ez =>
          if ((eu : Int) + (ew : Int) + (ez : Int)) % (p : Int) = 0 then
            chi p ((ew : Int) * (ez : Int) * Gu + (ez : Int) * (eu : Int) * Gw +
                   (eu : Int) * (ew : Int) * Gz + (eu : Int) * (ew : Int) * (ez : Int) * G0)
          else 0))) +
        sumRangeNZ p (fun eu => sumRangeNZ p (fun ew => sumRangeNZ p (fun ez =>
          if ((eu : Int) + (ew : Int) + (ez : Int)) % (p : Int) ≠ 0 then
            chi p (psiDelta G0 Gu Gw Gz G111 (eu : Int) (ew : Int) (ez : Int))
          else 0)))
      unfold sumRangeNZ
      rw [← sumZ_add]
      apply sumZ_congr; intro eu _
      rw [← sumZ_add]
      apply sumZ_congr; intro ew _
      rw [← sumZ_add]
      apply sumZ_congr; intro ez _
      by_cases hsum0 : ((eu : Int) + (ew : Int) + (ez : Int)) % (p : Int) = 0
      · rw [if_pos hsum0, if_neg (fun hn => hn hsum0), Int.add_zero]
        apply chi_congr
        unfold psiDelta
        rw [Int.add_emod, Int.add_emod (_ + _ + _), Int.add_emod (_ + _), Int.add_emod ((eu + ew + ez) * G111),
          Int.mul_emod ((eu : Int) + (ew : Int) + (ez : Int)) G111, hsum0, Int.zero_mul, Int.zero_emod, Int.zero_add,
          Int.emod_emod, ← Int.add_emod ((ew : Int) * (ez : Int) * Gu),
          ← Int.add_emod ((ew : Int) * (ez : Int) * Gu + (ez : Int) * (eu : Int) * Gw), ← Int.add_emod]
      · rw [if_neg hsum0, if_pos hsum0, Int.zero_add]
    rw [h000, ha00, h0b0, h00c, h0bc, ha0c, hab0, hnz3]
    by_cases hG111 : G111 % (p : Int) = 0
    · simp [hG111]
    · simp only [hG111, ↓reduceIte]
      rw [Int.mul_add, Int.mul_add]; omega
  -- 2. Decompose `sumPsiY`:
  -- First collapse all 3 double edges to `(Qa, Pa), (Qb, Pb), (Qc, Pc)`!
  let psiYQP (Qa Pa Qb Pb Qc Pc : Int) : Int :=
    Qa * Qb * Qc * G111 + Pa * Qb * Qc * Gu + Qa * Pb * Qc * Gw + Qa * Qb * Pc * Gz +
      (Pa * Pb * Qc + Pb * Pc * Qa + Pc * Pa * Qb) * G0
  let w (Q P : Int) : Int := 1 + chi p (Q * Q - 4 * P)
  have hY_collapse : sumPsiY p G0 Gu Gw Gz G111 =
      sumRange p (fun Qa => sumRange p (fun Pa =>
        sumRange p (fun Qb => sumRange p (fun Pb =>
          sumRange p (fun Qc => sumRange p (fun Pc =>
            w (Qa : Int) (Pa : Int) * w (Qb : Int) (Pb : Int) * w (Qc : Int) (Pc : Int) *
            chi p (psiYQP (Qa : Int) (Pa : Int) (Qb : Int) (Pb : Int) (Qc : Int) (Pc : Int)))))))) := by
    have hpsi_mod : ∀ Qa1 Qa2 Pa1 Pa2 Qb1 Qb2 Pb1 Pb2 Qc1 Qc2 Pc1 Pc2 : Int,
        Qa1 % (p : Int) = Qa2 % (p : Int) → Pa1 % (p : Int) = Pa2 % (p : Int) →
        Qb1 % (p : Int) = Qb2 % (p : Int) → Pb1 % (p : Int) = Pb2 % (p : Int) →
        Qc1 % (p : Int) = Qc2 % (p : Int) → Pc1 % (p : Int) = Pc2 % (p : Int) →
        chi p (psiYQP Qa1 Pa1 Qb1 Pb1 Qc1 Pc1) = chi p (psiYQP Qa2 Pa2 Qb2 Pb2 Qc2 Pc2) := by
      intro Qa1 Qa2 Pa1 Pa2 Qb1 Qb2 Pb1 Pb2 Qc1 Qc2 Pc1 Pc2 hQa hPa hQb hPb hQc hPc
      apply chi_congr
      have hmul : ∀ x1 x2 y1 y2 : Int, x1 % (p : Int) = x2 % (p : Int) → y1 % (p : Int) = y2 % (p : Int) →
          (x1 * y1) % (p : Int) = (x2 * y2) % (p : Int) := fun _ _ _ _ hx hy => by
        rw [Int.mul_emod, hx, hy, ← Int.mul_emod]
      have hadd : ∀ x1 x2 y1 y2 : Int, x1 % (p : Int) = x2 % (p : Int) → y1 % (p : Int) = y2 % (p : Int) →
          (x1 + y1) % (p : Int) = (x2 + y2) % (p : Int) := fun _ _ _ _ hx hy => by
        rw [Int.add_emod, hx, hy, ← Int.add_emod]
      unfold psiYQP
      apply hadd
      · apply hadd
        · apply hadd
          · apply hadd
            · exact hmul _ _ _ _ (hmul _ _ _ _ (hmul _ _ _ _ hQa hQb) hQc) rfl
            · exact hmul _ _ _ _ (hmul _ _ _ _ (hmul _ _ _ _ hPa hQb) hQc) rfl
          · exact hmul _ _ _ _ (hmul _ _ _ _ (hmul _ _ _ _ hQa hPb) hQc) rfl
        · exact hmul _ _ _ _ (hmul _ _ _ _ (hmul _ _ _ _ hQa hQb) hPc) rfl
      · apply hmul _ _ _ _ _ rfl
        apply hadd
        · apply hadd
          · exact hmul _ _ _ _ (hmul _ _ _ _ hPa hPb) hQc
          · exact hmul _ _ _ _ (hmul _ _ _ _ hPb hPc) hQa
        · exact hmul _ _ _ _ (hmul _ _ _ _ hPc hPa) hQb
    -- Collapse `c`, then `b`, then `a`!
    unfold sumPsiY
    have hc : ∀ a1 a2 b1 b2 : Nat,
        sumRange p (fun c1 => sumRange p (fun c2 => chi p (psiY G0 Gu Gw Gz G111 a1 a2 b1 b2 c1 c2))) =
        sumRange p (fun Qc => sumRange p (fun Pc => w (Qc : Int) (Pc : Int) *
          chi p (psiYQP ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int))
                        ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int)) (Qc : Int) (Pc : Int)))) := by
      intro a1 a2 b1 b2
      exact sum_double_edge_collapse hp
        (fun Qc Pc => chi p (psiYQP ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int))
                                    ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int)) Qc Pc))
        (fun Q1 Q2 P1 P2 hQ hP => hpsi_mod _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl hQ hP)
    have hstep1 : sumRange p (fun a1 => sumRange p (fun a2 => sumRange p (fun b1 => sumRange p (fun b2 =>
        sumRange p (fun c1 => sumRange p (fun c2 => chi p (psiY G0 Gu Gw Gz G111 a1 a2 b1 b2 c1 c2))))))) =
        sumRange p (fun a1 => sumRange p (fun a2 => sumRange p (fun b1 => sumRange p (fun b2 =>
          sumRange p (fun Qc => sumRange p (fun Pc => w (Qc : Int) (Pc : Int) *
            chi p (psiYQP ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int))
                          ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int)) (Qc : Int) (Pc : Int)))))))) :=
      sumZ_congr (fun a1 _ => sumZ_congr (fun a2 _ => sumZ_congr (fun b1 _ => sumZ_congr (fun b2 _ => hc a1 a2 b1 b2))))
    rw [hstep1]
    have hb : ∀ a1 a2 : Nat,
        sumRange p (fun b1 => sumRange p (fun b2 => sumRange p (fun Qc => sumRange p (fun Pc =>
          w (Qc : Int) (Pc : Int) *
          chi p (psiYQP ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int))
                        ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int)) (Qc : Int) (Pc : Int)))))) =
        sumRange p (fun Qb => sumRange p (fun Pb => sumRange p (fun Qc => sumRange p (fun Pc =>
          w (Qb : Int) (Pb : Int) * w (Qc : Int) (Pc : Int) *
          chi p (psiYQP ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int))
                        (Qb : Int) (Pb : Int) (Qc : Int) (Pc : Int)))))) := by
      intro a1 a2
      have hcol := sum_double_edge_collapse hp
        (fun Qb Pb => sumRange p (fun Qc => sumRange p (fun Pc =>
          w (Qc : Int) (Pc : Int) *
          chi p (psiYQP ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) Qb Pb (Qc : Int) (Pc : Int)))))
        (fun Q1 Q2 P1 P2 hQ hP => sumZ_congr (fun Qc _ => sumZ_congr (fun Pc _ => by
          rw [hpsi_mod _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl hQ hP rfl rfl])))
      rw [hcol]
      apply sumZ_congr; intro Qb _; apply sumZ_congr; intro Pb _
      unfold sumRange
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro Qc _
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro Pc _
      simp only [w]; ac_rfl
    have hstep2 : sumRange p (fun a1 => sumRange p (fun a2 => sumRange p (fun b1 => sumRange p (fun b2 =>
          sumRange p (fun Qc => sumRange p (fun Pc => w (Qc : Int) (Pc : Int) *
            chi p (psiYQP ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int))
                          ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int)) (Qc : Int) (Pc : Int)))))))) =
        sumRange p (fun a1 => sumRange p (fun a2 => sumRange p (fun Qb => sumRange p (fun Pb =>
          sumRange p (fun Qc => sumRange p (fun Pc => w (Qb : Int) (Pb : Int) * w (Qc : Int) (Pc : Int) *
            chi p (psiYQP ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int))
                          (Qb : Int) (Pb : Int) (Qc : Int) (Pc : Int)))))))) :=
      sumZ_congr (fun a1 _ => sumZ_congr (fun a2 _ => hb a1 a2))
    rw [hstep2]
    have ha := sum_double_edge_collapse hp
      (fun Qa Pa => sumRange p (fun Qb => sumRange p (fun Pb => sumRange p (fun Qc => sumRange p (fun Pc =>
        w (Qb : Int) (Pb : Int) * w (Qc : Int) (Pc : Int) *
        chi p (psiYQP Qa Pa (Qb : Int) (Pb : Int) (Qc : Int) (Pc : Int)))))))
      (fun Q1 Q2 P1 P2 hQ hP => sumZ_congr (fun Qb _ => sumZ_congr (fun Pb _ =>
        sumZ_congr (fun Qc _ => sumZ_congr (fun Pc _ => by
          rw [hpsi_mod _ _ _ _ _ _ _ _ _ _ _ _ hQ hP rfl rfl rfl rfl])))))
    rw [ha]
    apply sumZ_congr; intro Qa _; apply sumZ_congr; intro Pa _
    unfold sumRange
    rw [← sumZ_mul_left]; apply sumZ_congr; intro Qb _
    rw [← sumZ_mul_left]; apply sumZ_congr; intro Pb _
    rw [← sumZ_mul_left]; apply sumZ_congr; intro Qc _
    rw [← sumZ_mul_left]; apply sumZ_congr; intro Pc _
    simp only [w]; ac_rfl
  -- Now split `(Qa, Qb, Qc)` into the 8 zero/nonzero sectors!
  let F_Q (Qa Qb Qc : Nat) : Int :=
    sumRange p (fun Pa => sumRange p (fun Pb => sumRange p (fun Pc =>
      w (Qa : Int) (Pa : Int) * w (Qb : Int) (Pb : Int) * w (Qc : Int) (Pc : Int) *
      chi p (psiYQP (Qa : Int) (Pa : Int) (Qb : Int) (Pb : Int) (Qc : Int) (Pc : Int)))))
  have hY_split : sumPsiY p G0 Gu Gw Gz G111 =
      (if G0 % (p : Int) = 0 then 0 else (p : Int) * ((p - 1 : Nat) : Int) * (chi p Gu + chi p Gw + chi p Gz)) +
      s_out * bdy2Sum p Gu Gw Gz G111 + s_out * D_int := by
    have hreord : sumPsiY p G0 Gu Gw Gz G111 =
        sumRange p (fun Qa => sumRange p (fun Qb => sumRange p (fun Qc => F_Q Qa Qb Qc))) := by
      rw [hY_collapse]
      unfold F_Q sumRange
      apply sumZ_congr; intro Qa _
      rw [sumZ_swap]
      apply sumZ_congr; intro Qb _
      have h1 : ∀ Pa : Nat, sumZ (List.range p) (fun Pb => sumZ (List.range p) (fun Qc => sumZ (List.range p) (fun Pc =>
          w (Qa : Int) (Pa : Int) * w (Qb : Int) (Pb : Int) * w (Qc : Int) (Pc : Int) *
          chi p (psiYQP (Qa : Int) (Pa : Int) (Qb : Int) (Pb : Int) (Qc : Int) (Pc : Int))))) =
          sumZ (List.range p) (fun Qc => sumZ (List.range p) (fun Pb => sumZ (List.range p) (fun Pc =>
          w (Qa : Int) (Pa : Int) * w (Qb : Int) (Pb : Int) * w (Qc : Int) (Pc : Int) *
          chi p (psiYQP (Qa : Int) (Pa : Int) (Qb : Int) (Pb : Int) (Qc : Int) (Pc : Int))))) :=
        fun Pa => sumZ_swap _ _ _
      rw [sumZ_congr (fun Pa _ => h1 Pa), sumZ_swap]
    rw [hreord]
    -- Split 3-fold `sumRange` into 8 zero/nonzero sectors
    have hsplit3 : ∀ (f : Nat → Nat → Nat → Int),
        sumRange p (fun a => sumRange p (fun b => sumRange p (fun c => f a b c))) =
        f 0 0 0 +
        sumRangeNZ p (fun a => f a 0 0) + sumRangeNZ p (fun b => f 0 b 0) + sumRangeNZ p (fun c => f 0 0 c) +
        sumRangeNZ p (fun b => sumRangeNZ p (fun c => f 0 b c)) +
        sumRangeNZ p (fun a => sumRangeNZ p (fun c => f a 0 c)) +
        sumRangeNZ p (fun a => sumRangeNZ p (fun b => f a b 0)) +
        sumRangeNZ p (fun a => sumRangeNZ p (fun b => sumRangeNZ p (fun c => f a b c))) := by
      intro f
      rw [sumRange_eq_zero_add_nz hp_pos]
      have h0 : sumRange p (fun b => sumRange p (fun c => f 0 b c)) =
          f 0 0 0 + sumRangeNZ p (fun c => f 0 0 c) + sumRangeNZ p (fun b => f 0 b 0) +
          sumRangeNZ p (fun b => sumRangeNZ p (fun c => f 0 b c)) := by
        rw [sumRange_eq_zero_add_nz hp_pos, sumRange_eq_zero_add_nz hp_pos]
        have hnz : sumRangeNZ p (fun b => sumRange p (fun c => f 0 b c)) =
            sumRangeNZ p (fun b => f 0 b 0) + sumRangeNZ p (fun b => sumRangeNZ p (fun c => f 0 b c)) := by
          unfold sumRangeNZ; rw [← sumZ_add]
          exact sumZ_congr (fun b _ => sumRange_eq_zero_add_nz hp_pos _)
        rw [hnz]; omega
      have hnz_a : sumRangeNZ p (fun a => sumRange p (fun b => sumRange p (fun c => f a b c))) =
          sumRangeNZ p (fun a => f a 0 0) +
          sumRangeNZ p (fun a => sumRangeNZ p (fun c => f a 0 c)) +
          sumRangeNZ p (fun a => sumRangeNZ p (fun b => f a b 0)) +
          sumRangeNZ p (fun a => sumRangeNZ p (fun b => sumRangeNZ p (fun c => f a b c))) := by
        have hstep1 : sumRangeNZ p (fun a => sumRange p (fun b => sumRange p (fun c => f a b c))) =
            sumRangeNZ p (fun a => f a 0 0 + sumRangeNZ p (fun c => f a 0 c) +
              (sumRangeNZ p (fun b => f a b 0) + sumRangeNZ p (fun b => sumRangeNZ p (fun c => f a b c)))) := by
          apply sumZ_congr; intro a _
          rw [sumRange_eq_zero_add_nz hp_pos, sumRange_eq_zero_add_nz hp_pos]
          congr 1
          unfold sumRangeNZ; rw [← sumZ_add]
          exact sumZ_congr (fun b _ => sumRange_eq_zero_add_nz hp_pos _)
        rw [hstep1]
        unfold sumRangeNZ
        rw [sumZ_add, sumZ_add, sumZ_add]
        omega
      rw [h0, hnz_a]; omega
    rw [hsplit3]
    -- Sector (0,0,0): `psiYQP 0 Pa 0 Pb 0 Pc = 0` → `0`!
    have h000 : F_Q 0 0 0 = 0 := by
      unfold F_Q
      have hzero : ∀ Pa Pb Pc : Nat,
          w ((0 : Nat) : Int) (Pa : Int) * w ((0 : Nat) : Int) (Pb : Int) * w ((0 : Nat) : Int) (Pc : Int) *
          chi p (psiYQP ((0 : Nat) : Int) (Pa : Int) ((0 : Nat) : Int) (Pb : Int) ((0 : Nat) : Int) (Pc : Int)) = 0 := by
        intro Pa Pb Pc
        have : psiYQP ((0 : Nat) : Int) (Pa : Int) ((0 : Nat) : Int) (Pb : Int) ((0 : Nat) : Int) (Pc : Int) = 0 := by
          simp [psiYQP]
        rw [this, chi_zero hp, Int.mul_zero]
      have : sumRange p (fun Pa => sumRange p (fun Pb => sumRange p (fun Pc =>
          w ((0 : Nat) : Int) (Pa : Int) * w ((0 : Nat) : Int) (Pb : Int) * w ((0 : Nat) : Int) (Pc : Int) *
          chi p (psiYQP ((0 : Nat) : Int) (Pa : Int) ((0 : Nat) : Int) (Pb : Int) ((0 : Nat) : Int) (Pc : Int))))) =
          sumRange p (fun _ => 0) :=
        sumZ_congr (fun Pa _ => by
          have : sumRange p (fun Pb => sumRange p (fun Pc => _)) = sumRange p (fun _ => 0) :=
            sumZ_congr (fun Pb _ => by
              have : sumRange p (fun Pc => _) = sumRange p (fun _ => 0) :=
                sumZ_congr (fun Pc _ => hzero Pa Pb Pc)
              rw [this, sumRange_zero])
          rw [this, sumRange_zero])
      rw [this, sumRange_zero]
    -- Sectors with 2 zeros: `(a, 0, 0)`, `(0, b, 0)`, `(0, 0, c)` all vanish via `sum_Qnz_const_zero`!
    have h2zero : ∀ (perm : Nat → Nat → Nat → Nat → Nat → Nat → Int),
        (∀ Q P P1 P2 : Nat, perm Q P P1 P2 0 0 = (P1 : Int) * (P2 : Int) * (Q : Int) * G0) →
        sumRangeNZ p (fun Q => sumRange p (fun P => sumRange p (fun P1 => sumRange p (fun P2 =>
          w (Q : Int) (P : Int) * w ((0 : Nat) : Int) (P1 : Int) * w ((0 : Nat) : Int) (P2 : Int) *
          chi p (perm Q P P1 P2 0 0))))) = 0 := by
      intro perm hperm
      have hfac : sumRangeNZ p (fun Q => sumRange p (fun P => sumRange p (fun P1 => sumRange p (fun P2 =>
          w (Q : Int) (P : Int) * w ((0 : Nat) : Int) (P1 : Int) * w ((0 : Nat) : Int) (P2 : Int) *
          chi p (perm Q P P1 P2 0 0))))) =
          (sumRangeNZ p (fun Q => sumRange p (fun P => w (Q : Int) (P : Int) * chi p (Q : Int)))) *
          (sumRange p (fun P1 => sumRange p (fun P2 =>
            w ((0 : Nat) : Int) (P1 : Int) * w ((0 : Nat) : Int) (P2 : Int) * chi p ((P1 : Int) * (P2 : Int) * G0)))) := by
        unfold sumRangeNZ sumRange
        rw [← sumZ_mul_right]
        apply sumZ_congr; intro Q _
        rw [← sumZ_mul_right]
        apply sumZ_congr; intro P _
        rw [← sumZ_mul_left]
        apply sumZ_congr; intro P1 _
        rw [← sumZ_mul_left]
        apply sumZ_congr; intro P2 _
        rw [hperm Q P P1 P2]
        have : (P1 : Int) * (P2 : Int) * (Q : Int) * G0 = (Q : Int) * ((P1 : Int) * (P2 : Int) * G0) := by ac_rfl
        rw [this, chi_mul hp]; ac_rfl
      rw [hfac, sum_Qnz_const_zero hp, Int.zero_mul]
    have ha00 : sumRangeNZ p (fun a => F_Q a 0 0) = 0 := by
      have h := h2zero (fun Qa Pa Pb Pc _ _ => psiYQP (Qa : Int) (Pa : Int) ((0 : Nat) : Int) (Pb : Int) ((0 : Nat) : Int) (Pc : Int))
        (fun Qa Pa Pb Pc => by simp [psiYQP])
      exact h
    have h0b0 : sumRangeNZ p (fun b => F_Q 0 b 0) = 0 := by
      have h := h2zero (fun Qb Pb Pa Pc _ _ => psiYQP ((0 : Nat) : Int) (Pa : Int) (Qb : Int) (Pb : Int) ((0 : Nat) : Int) (Pc : Int))
        (fun Qb Pb Pa Pc => by simp [psiYQP]; ac_rfl)
      rw [← h]
      apply sumZ_congr; intro Qb _
      unfold F_Q sumRange
      rw [sumZ_swap]
      apply sumZ_congr; intro Pb _; apply sumZ_congr; intro Pa _; apply sumZ_congr; intro Pc _
      ac_rfl
    have h00c : sumRangeNZ p (fun c => F_Q 0 0 c) = 0 := by
      have h := h2zero (fun Qc Pc Pa Pb _ _ => psiYQP ((0 : Nat) : Int) (Pa : Int) ((0 : Nat) : Int) (Pb : Int) (Qc : Int) (Pc : Int))
        (fun Qc Pc Pa Pb => by simp [psiYQP])
      rw [← h]
      apply sumZ_congr; intro Qc _
      unfold F_Q sumRange
      have hsw : ∀ Pa : Nat, sumZ (List.range p) (fun Pb => sumZ (List.range p) (fun Pc =>
          w ((0 : Nat) : Int) (Pa : Int) * w ((0 : Nat) : Int) (Pb : Int) * w (Qc : Int) (Pc : Int) *
          chi p (psiYQP ((0 : Nat) : Int) (Pa : Int) ((0 : Nat) : Int) (Pb : Int) (Qc : Int) (Pc : Int)))) =
          sumZ (List.range p) (fun Pc => sumZ (List.range p) (fun Pb =>
          w ((0 : Nat) : Int) (Pa : Int) * w ((0 : Nat) : Int) (Pb : Int) * w (Qc : Int) (Pc : Int) *
          chi p (psiYQP ((0 : Nat) : Int) (Pa : Int) ((0 : Nat) : Int) (Pb : Int) (Qc : Int) (Pc : Int)))) :=
        fun Pa => sumZ_swap _ _ _
      rw [sumZ_congr (fun Pa _ => hsw Pa), sumZ_swap]
      apply sumZ_congr; intro Pc _; apply sumZ_congr; intro Pa _; apply sumZ_congr; intro Pb _
      ac_rfl
    -- Sectors with 1 zero: `(0, Qb, Qc)`, `(Qa, 0, Qc)`, `(Qa, Qb, 0)`!
    have h1zero : ∀ (Gv : Int),
        sumRangeNZ p (fun Q1 => sumRangeNZ p (fun Q2 =>
          sumRange p (fun P0 => sumRange p (fun P1 => sumRange p (fun P2 =>
            w ((0 : Nat) : Int) (P0 : Int) * w (Q1 : Int) (P1 : Int) * w (Q2 : Int) (P2 : Int) *
            chi p ((P0 : Int) * ((Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) + (P2 : Int) * (Q1 : Int)) * G0))))))) =
        if G0 % (p : Int) = 0 then 0 else (p : Int) * ((p - 1 : Nat) : Int) * chi p Gv := by
      intro Gv
      -- Factor out `P0`: `∑_{P0} w(0, P0) * chi(P0) = (p - 1) * chi(-1)`!
      have hfac0 : sumRangeNZ p (fun Q1 => sumRangeNZ p (fun Q2 =>
          sumRange p (fun P0 => sumRange p (fun P1 => sumRange p (fun P2 =>
            w ((0 : Nat) : Int) (P0 : Int) * w (Q1 : Int) (P1 : Int) * w (Q2 : Int) (P2 : Int) *
            chi p ((P0 : Int) * ((Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) + (P2 : Int) * (Q1 : Int)) * G0))))))) =
          (((p - 1 : Nat) : Int) * chi p (-1)) *
          sumRangeNZ p (fun Q1 => sumRange p (fun P1 => w (Q1 : Int) (P1 : Int) *
            sumRangeNZ p (fun Q2 => sumRange p (fun P2 => w (Q2 : Int) (P2 : Int) *
              chi p ((Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) + (P2 : Int) * (Q1 : Int)) * G0))))) := by
        rw [← sum_Q0_weight hp]
        unfold sumRangeNZ sumRange w
        rw [← sumZ_mul_left]
        apply sumZ_congr; intro Q1 _
        have hinner : ∀ Q2 : Nat,
            sumZ (List.range p) (fun P0 => sumZ (List.range p) (fun P1 => sumZ (List.range p) (fun P2 =>
              (1 + chi p (((0 : Nat) : Int) * ((0 : Nat) : Int) - 4 * (P0 : Int))) *
              (1 + chi p ((Q1 : Int) * (Q1 : Int) - 4 * (P1 : Int))) *
              (1 + chi p ((Q2 : Int) * (Q2 : Int) - 4 * (P2 : Int))) *
              chi p ((P0 : Int) * ((Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) + (P2 : Int) * (Q1 : Int)) * G0))))) =
            (sumZ (List.range p) (fun P0 => (1 + chi p (((0 : Nat) : Int) * ((0 : Nat) : Int) - 4 * (P0 : Int))) * chi p (P0 : Int))) *
            sumZ (List.range p) (fun P1 => (1 + chi p ((Q1 : Int) * (Q1 : Int) - 4 * (P1 : Int))) *
              sumZ (List.range p) (fun P2 => (1 + chi p ((Q2 : Int) * (Q2 : Int) - 4 * (P2 : Int))) *
                chi p ((Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) + (P2 : Int) * (Q1 : Int)) * G0))) := by
          intro Q2
          rw [← sumZ_mul_right]
          apply sumZ_congr; intro P0 _
          rw [← sumZ_mul_left]
          apply sumZ_congr; intro P1 _
          rw [← sumZ_mul_left, ← sumZ_mul_left]
          apply sumZ_congr; intro P2 _
          rw [chi_mul hp ((P0 : Int))]; ac_rfl
        have hrew_q2 : sumZ ((List.range p).filter (fun x => x != 0)) (fun Q2 =>
            sumZ (List.range p) (fun P0 => sumZ (List.range p) (fun P1 => sumZ (List.range p) (fun P2 =>
              (1 + chi p (((0 : Nat) : Int) * ((0 : Nat) : Int) - 4 * (P0 : Int))) *
              (1 + chi p ((Q1 : Int) * (Q1 : Int) - 4 * (P1 : Int))) *
              (1 + chi p ((Q2 : Int) * (Q2 : Int) - 4 * (P2 : Int))) *
              chi p ((P0 : Int) * ((Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) + (P2 : Int) * (Q1 : Int)) * G0)))))) =
            sumZ ((List.range p).filter (fun x => x != 0)) (fun Q2 =>
              (sumZ (List.range p) (fun P0 => (1 + chi p (((0 : Nat) : Int) * ((0 : Nat) : Int) - 4 * (P0 : Int))) * chi p (P0 : Int))) *
              sumZ (List.range p) (fun P1 => (1 + chi p ((Q1 : Int) * (Q1 : Int) - 4 * (P1 : Int))) *
                sumZ (List.range p) (fun P2 => (1 + chi p ((Q2 : Int) * (Q2 : Int) - 4 * (P2 : Int))) *
                  chi p ((Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) + (P2 : Int) * (Q1 : Int)) * G0)))) :=
          sumZ_congr (fun Q2 _ => hinner Q2)
        rw [hrew_q2, sumZ_mul_left]
        congr 1
        rw [sumZ_swap]
        apply sumZ_congr; intro P1 _
        rw [← sumZ_mul_left]
      rw [hfac0]
      -- Collapse `Q2, P2` using `sum_double_edge_Qnz`, then `Q1, P1` using `sum_double_edge_Qnz`!
      have hcol2 : ∀ Q1 ∈ (List.range p).filter (fun x => x != 0), ∀ P1 : Nat,
          sumRangeNZ p (fun Q2 => sumRange p (fun P2 => w (Q2 : Int) (P2 : Int) *
            chi p ((Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) + (P2 : Int) * (Q1 : Int)) * G0))) =
          s_out * sumRangeNZ p (fun R2 => chi p (R2 : Int) *
            chi p ((Q1 : Int) * (Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0))) := by
        intro Q1 hQ1 P1
        rw [List.mem_filter] at hQ1
        have hQ1lt := List.mem_range.mp hQ1.1
        have hQ1ne : Q1 ≠ 0 := by simpa [bne] using hQ1.2
        have hQ1nz : (Q1 : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        have hmQ1 := mul_invMod_mod hp.1 hQ1nz; rw [h1mod] at hmQ1
        have h2' := sum_double_edge_Qnz hp
          (fun R2 => ((Q1 : Int) * (Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + R2) * G0)) % (p : Int))
          (fun x y hxy => by
            dsimp only
            rw [Int.mul_emod, Int.add_emod Gv, Int.mul_emod (_ + x), Int.add_emod _ x, hxy,
              ← Int.add_emod _ y, ← Int.mul_emod (_ + y), ← Int.add_emod Gv, ← Int.mul_emod])
        have hLHS : sumRangeNZ p (fun Q2 => sumRange p (fun P2 => w (Q2 : Int) (P2 : Int) *
            chi p ((Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) + (P2 : Int) * (Q1 : Int)) * G0))) =
            sumRangeNZ p (fun Q2 => sumRange p (fun P2 =>
              (1 + chi p ((Q2 : Int) * (Q2 : Int) - 4 * (P2 : Int))) *
              chi p ((Q2 : Int) * (((Q1 : Int) * (Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (P2 : Int) * (invMod p (Q2 : Int) : Int)) * G0)) % (p : Int))))) := by
          apply sumZ_congr; intro Q2 hQ2
          rw [List.mem_filter] at hQ2
          have hQ2lt := List.mem_range.mp hQ2.1
          have hQ2ne : Q2 ≠ 0 := by simpa [bne] using hQ2.2
          have hQ2nz : (Q2 : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          have hmQ2 := mul_invMod_mod hp.1 hQ2nz; rw [h1mod] at hmQ2
          apply sumZ_congr; intro P2 _
          congr 1
          apply chi_congr
          rw [Int.mul_emod (Q2 : Int), Int.emod_emod, ← Int.mul_emod (Q2 : Int)]
          have hL : (Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) + (P2 : Int) * (Q1 : Int)) * G0 =
              (Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) * G0 + (P2 : Int) * (Q1 : Int) * G0) := by
            rw [Int.add_mul]
          have hR : (Q2 : Int) * ((Q1 : Int) * (Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (P2 : Int) * (invMod p (Q2 : Int) : Int)) * G0)) =
              (Q2 : Int) * ((Q1 : Int) * Gv) +
              ((Q2 : Int) * ((Q1 : Int) * ((P1 : Int) * (invMod p (Q1 : Int) : Int) * G0)) +
               (Q2 : Int) * ((Q1 : Int) * ((P2 : Int) * (invMod p (Q2 : Int) : Int) * G0))) := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
          rw [hL, hR]
          have ht1 : ((Q2 : Int) * ((Q1 : Int) * ((P1 : Int) * (invMod p (Q1 : Int) : Int) * G0))) % (p : Int) =
              ((P1 : Int) * (Q2 : Int) * G0) % (p : Int) := by
            have : (Q2 : Int) * ((Q1 : Int) * ((P1 : Int) * (invMod p (Q1 : Int) : Int) * G0)) =
                ((Q1 : Int) * (invMod p (Q1 : Int) : Int)) * ((P1 : Int) * (Q2 : Int) * G0) := by ac_rfl
            rw [this, Int.mul_emod, hmQ1, Int.one_mul, Int.emod_emod]
          have ht2 : ((Q2 : Int) * ((Q1 : Int) * ((P2 : Int) * (invMod p (Q2 : Int) : Int) * G0))) % (p : Int) =
              ((P2 : Int) * (Q1 : Int) * G0) % (p : Int) := by
            have : (Q2 : Int) * ((Q1 : Int) * ((P2 : Int) * (invMod p (Q2 : Int) : Int) * G0)) =
                ((Q2 : Int) * (invMod p (Q2 : Int) : Int)) * ((P2 : Int) * (Q1 : Int) * G0) := by ac_rfl
            rw [this, Int.mul_emod, hmQ2, Int.one_mul, Int.emod_emod]
          have hcomm : (Q2 : Int) * ((Q1 : Int) * Gv) = (Q1 : Int) * (Q2 : Int) * Gv := by ac_rfl
          rw [hcomm, Int.add_emod ((Q1 : Int) * (Q2 : Int) * Gv), Int.add_emod ((P1 : Int) * (Q2 : Int) * G0)]
          rw [Int.add_emod ((Q1 : Int) * (Q2 : Int) * Gv),
            Int.add_emod ((Q2 : Int) * ((Q1 : Int) * ((P1 : Int) * (invMod p (Q1 : Int) : Int) * G0))),
            ht1, ht2]
        rw [hLHS, h2']
        congr 1
        apply sumZ_congr; intro R2 _; rw [chi_mod]
      have hstep_c2 : sumRangeNZ p (fun Q1 => sumRange p (fun P1 => w (Q1 : Int) (P1 : Int) *
          sumRangeNZ p (fun Q2 => sumRange p (fun P2 => w (Q2 : Int) (P2 : Int) *
            chi p ((Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) + (P2 : Int) * (Q1 : Int)) * G0))))) =
          s_out * sumRangeNZ p (fun R2 => chi p (R2 : Int) *
            sumRangeNZ p (fun Q1 => sumRange p (fun P1 => w (Q1 : Int) (P1 : Int) *
              chi p ((Q1 : Int) * ((Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0) % (p : Int)))))) := by
        have h1 : sumRangeNZ p (fun Q1 => sumRange p (fun P1 => w (Q1 : Int) (P1 : Int) *
            sumRangeNZ p (fun Q2 => sumRange p (fun P2 => w (Q2 : Int) (P2 : Int) *
              chi p ((Q1 : Int) * (Q2 : Int) * Gv + ((P1 : Int) * (Q2 : Int) + (P2 : Int) * (Q1 : Int)) * G0))))) =
            sumRangeNZ p (fun Q1 => sumRange p (fun P1 => s_out * sumRangeNZ p (fun R2 =>
              chi p (R2 : Int) * (w (Q1 : Int) (P1 : Int) *
                chi p ((Q1 : Int) * ((Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0) % (p : Int))))))) := by
          apply sumZ_congr; intro Q1 hQ1; apply sumZ_congr; intro P1 _
          rw [hcol2 Q1 hQ1 P1]
          rw [← Int.mul_assoc, Int.mul_comm (w (Q1 : Int) (P1 : Int)) s_out, Int.mul_assoc]
          congr 1
          unfold sumRangeNZ
          rw [← sumZ_mul_left]
          apply sumZ_congr; intro R2 _
          have hc : chi p ((Q1 : Int) * (Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0)) =
              chi p ((Q1 : Int) * ((Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0) % (p : Int))) := by
            apply chi_congr; rw [Int.mul_emod (Q1 : Int) (_ % _), Int.emod_emod, ← Int.mul_emod]
          rw [hc]; ac_rfl
        rw [h1]
        unfold sumRangeNZ sumRange
        have hpull : sumZ ((List.range p).filter (fun x => x != 0)) (fun Q1 =>
            sumZ (List.range p) (fun P1 => s_out * sumZ ((List.range p).filter (fun x => x != 0)) (fun R2 =>
              chi p (R2 : Int) * (w (Q1 : Int) (P1 : Int) *
                chi p ((Q1 : Int) * ((Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0) % (p : Int))))))) =
            s_out * sumZ ((List.range p).filter (fun x => x != 0)) (fun R2 =>
              chi p (R2 : Int) * sumZ ((List.range p).filter (fun x => x != 0)) (fun Q1 =>
                sumZ (List.range p) (fun P1 => w (Q1 : Int) (P1 : Int) *
                  chi p ((Q1 : Int) * ((Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0) % (p : Int)))))) := by
          have hs1 : ∀ Q1 : Nat, sumZ (List.range p) (fun P1 => s_out * sumZ ((List.range p).filter (fun x => x != 0)) (fun R2 =>
              chi p (R2 : Int) * (w (Q1 : Int) (P1 : Int) *
                chi p ((Q1 : Int) * ((Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0) % (p : Int)))))) =
              s_out * sumZ ((List.range p).filter (fun x => x != 0)) (fun R2 =>
                sumZ (List.range p) (fun P1 => chi p (R2 : Int) * (w (Q1 : Int) (P1 : Int) *
                  chi p ((Q1 : Int) * ((Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0) % (p : Int)))))) := by
            intro Q1; rw [sumZ_mul_left, sumZ_swap]
          rw [sumZ_congr (fun Q1 _ => hs1 Q1), sumZ_mul_left, sumZ_swap]
          congr 1; apply sumZ_congr; intro R2 _
          rw [← sumZ_mul_left]; apply sumZ_congr; intro Q1 _; rw [← sumZ_mul_left]
        exact hpull
      rw [hstep_c2]
      have hcol1 : ∀ R2 : Nat,
          sumRangeNZ p (fun Q1 => sumRange p (fun P1 => w (Q1 : Int) (P1 : Int) *
            chi p ((Q1 : Int) * ((Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0) % (p : Int))))) =
          s_out * sumRangeNZ p (fun R1 => chi p (R1 : Int) * chi p (Gv + ((R1 : Int) + (R2 : Int)) * G0)) := by
        intro R2
        have h1 := sum_double_edge_Qnz hp
          (fun R1 => (Gv + (R1 + (R2 : Int)) * G0) % (p : Int))
          (fun x y hxy => by
            dsimp only
            rw [Int.add_emod Gv, Int.mul_emod, Int.add_emod x (R2 : Int), hxy,
              ← Int.add_emod y (R2 : Int), ← Int.mul_emod, ← Int.add_emod Gv])
        rw [h1]
        congr 1; apply sumZ_congr; intro R1 _; rw [chi_mod]
      have hstep_c1 : sumRangeNZ p (fun R2 => chi p (R2 : Int) *
          sumRangeNZ p (fun Q1 => sumRange p (fun P1 => w (Q1 : Int) (P1 : Int) *
            chi p ((Q1 : Int) * ((Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0) % (p : Int)))))) =
          s_out * sumRange p (fun R1 => sumRange p (fun R2 =>
            chi p (R1 : Int) * chi p (R2 : Int) * chi p (Gv + ((R1 : Int) + (R2 : Int)) * G0))) := by
        have h1 : sumRangeNZ p (fun R2 => chi p (R2 : Int) *
            sumRangeNZ p (fun Q1 => sumRange p (fun P1 => w (Q1 : Int) (P1 : Int) *
              chi p ((Q1 : Int) * ((Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0) % (p : Int)))))) =
            s_out * sumRangeNZ p (fun R1 => sumRangeNZ p (fun R2 =>
              chi p (R1 : Int) * chi p (R2 : Int) * chi p (Gv + ((R1 : Int) + (R2 : Int)) * G0))) := by
          have h2 : sumRangeNZ p (fun R2 => chi p (R2 : Int) *
              sumRangeNZ p (fun Q1 => sumRange p (fun P1 => w (Q1 : Int) (P1 : Int) *
                chi p ((Q1 : Int) * ((Gv + ((P1 : Int) * (invMod p (Q1 : Int) : Int) + (R2 : Int)) * G0) % (p : Int)))))) =
              sumRangeNZ p (fun R2 => s_out * sumRangeNZ p (fun R1 =>
                chi p (R1 : Int) * chi p (R2 : Int) * chi p (Gv + ((R1 : Int) + (R2 : Int)) * G0))) := by
            apply sumZ_congr; intro R2 _
            rw [hcol1 R2, ← Int.mul_assoc, Int.mul_comm (chi p (R2 : Int)) s_out, Int.mul_assoc]
            congr 1; unfold sumRangeNZ; rw [← sumZ_mul_left]
            apply sumZ_congr; intro R1 _; ac_rfl
          rw [h2]
          unfold sumRangeNZ
          rw [sumZ_mul_left]
          congr 1; exact sumZ_swap _ _ _
        rw [h1]
        congr 1
        rw [sumRange_eq_zero_add_nz hp_pos]
        have h0 : sumRange p (fun R2 => chi p ((0 : Nat) : Int) * chi p (R2 : Int) * chi p (Gv + (((0 : Nat) : Int) + (R2 : Int)) * G0)) = 0 := by
          have : sumRange p (fun R2 => chi p ((0 : Nat) : Int) * chi p (R2 : Int) * chi p (Gv + (((0 : Nat) : Int) + (R2 : Int)) * G0)) =
              sumRange p (fun _ => 0) := sumZ_congr (fun _ _ => by simp [chi_zero hp])
          rw [this, sumRange_zero]
        rw [h0, Int.zero_add]
        apply sumZ_congr; intro R1 _
        rw [sumRange_eq_zero_add_nz hp_pos]; simp [chi_zero hp]
      rw [hstep_c1, sum_conv_chi hp Gv G0]
      by_cases hG0 : G0 % (p : Int) = 0
      · simp [hG0]
      · simp only [hG0, ↓reduceIte]
        have hcomb : ((p - 1 : Nat) : Int) * chi p (-1) * (s_out * (s_out * ((p : Int) * chi p (-1) * chi p Gv))) =
            (p : Int) * ((p - 1 : Nat) : Int) * (s_out * s_out) * (chi p (-1) * chi p (-1)) * chi p Gv := by ac_rfl
        rw [hcomb, hs_sq, chi_neg_one_sq hp, Int.mul_one, Int.mul_one]
    have h0bc : sumRangeNZ p (fun Qb => sumRangeNZ p (fun Qc => F_Q 0 Qb Qc)) =
        if G0 % (p : Int) = 0 then 0 else (p : Int) * ((p - 1 : Nat) : Int) * chi p Gu := by
      rw [← h1zero Gu]
      apply sumZ_congr; intro Qb _; apply sumZ_congr; intro Qc _
      unfold F_Q; apply sumZ_congr; intro Pa _; apply sumZ_congr; intro Pb _; apply sumZ_congr; intro Pc _
      congr 2; simp only [psiYQP, Int.natCast_zero, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]
      rw [Int.add_mul, Int.mul_add, Int.add_mul, Int.mul_add]
      have h1 : (Pa : Int) * (Pb : Int) * (Qc : Int) * G0 = (Pa : Int) * ((Pb : Int) * (Qc : Int) * G0) := by ac_rfl
      have h2 : (Pc : Int) * (Pa : Int) * (Qb : Int) * G0 = (Pa : Int) * ((Pc : Int) * (Qb : Int) * G0) := by ac_rfl
      have h3 : (Pa : Int) * (Qb : Int) * (Qc : Int) * Gu = (Pa : Int) * ((Qb : Int) * (Qc : Int) * Gu) := by ac_rfl
      rw [h1, h2, h3]
    have ha0c : sumRangeNZ p (fun Qa => sumRangeNZ p (fun Qc => F_Q Qa 0 Qc)) =
        if G0 % (p : Int) = 0 then 0 else (p : Int) * ((p - 1 : Nat) : Int) * chi p Gw := by
      rw [← h1zero Gw]
      apply sumZ_congr; intro Qa _; apply sumZ_congr; intro Qc _
      unfold F_Q sumRange; rw [sumZ_swap]
      apply sumZ_congr; intro Pb _; apply sumZ_congr; intro Pa _; apply sumZ_congr; intro Pc _
      have hw : w (Qa : Int) (Pa : Int) * w ((0 : Nat) : Int) (Pb : Int) * w (Qc : Int) (Pc : Int) =
          w ((0 : Nat) : Int) (Pb : Int) * w (Qa : Int) (Pa : Int) * w (Qc : Int) (Pc : Int) := by ac_rfl
      rw [hw]; congr 2
      simp only [psiYQP, Int.natCast_zero, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]
      rw [Int.add_mul, Int.mul_add, Int.add_mul, Int.mul_add]
      have h1 : (Pa : Int) * (Pb : Int) * (Qc : Int) * G0 = (Pb : Int) * ((Pa : Int) * (Qc : Int) * G0) := by ac_rfl
      have h2 : (Pb : Int) * (Pc : Int) * (Qa : Int) * G0 = (Pb : Int) * ((Pc : Int) * (Qa : Int) * G0) := by ac_rfl
      have h3 : (Qa : Int) * (Pb : Int) * (Qc : Int) * Gw = (Pb : Int) * ((Qa : Int) * (Qc : Int) * Gw) := by ac_rfl
      rw [h1, h2, h3]
    have hab0 : sumRangeNZ p (fun Qa => sumRangeNZ p (fun Qb => F_Q Qa Qb 0)) =
        if G0 % (p : Int) = 0 then 0 else (p : Int) * ((p - 1 : Nat) : Int) * chi p Gz := by
      rw [← h1zero Gz]
      apply sumZ_congr; intro Qa _; apply sumZ_congr; intro Qb _
      unfold F_Q sumRange
      have hsw : ∀ Pa : Nat, sumZ (List.range p) (fun Pb => sumZ (List.range p) (fun Pc =>
          w (Qa : Int) (Pa : Int) * w (Qb : Int) (Pb : Int) * w ((0 : Nat) : Int) (Pc : Int) *
          chi p (psiYQP (Qa : Int) (Pa : Int) (Qb : Int) (Pb : Int) ((0 : Nat) : Int) (Pc : Int)))) =
          sumZ (List.range p) (fun Pc => sumZ (List.range p) (fun Pb =>
          w (Qa : Int) (Pa : Int) * w (Qb : Int) (Pb : Int) * w ((0 : Nat) : Int) (Pc : Int) *
          chi p (psiYQP (Qa : Int) (Pa : Int) (Qb : Int) (Pb : Int) ((0 : Nat) : Int) (Pc : Int)))) :=
        fun Pa => sumZ_swap _ _ _
      rw [sumZ_congr (fun Pa _ => hsw Pa), sumZ_swap]
      apply sumZ_congr; intro Pc _; apply sumZ_congr; intro Pa _; apply sumZ_congr; intro Pb _
      have hw : w (Qa : Int) (Pa : Int) * w (Qb : Int) (Pb : Int) * w ((0 : Nat) : Int) (Pc : Int) =
          w ((0 : Nat) : Int) (Pc : Int) * w (Qa : Int) (Pa : Int) * w (Qb : Int) (Pb : Int) := by ac_rfl
      rw [hw]; congr 2
      simp only [psiYQP, Int.natCast_zero, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]
      rw [Int.add_mul, Int.mul_add, Int.add_mul, Int.mul_add]
      have h1 : (Pb : Int) * (Pc : Int) * (Qa : Int) * G0 = (Pc : Int) * ((Pb : Int) * (Qa : Int) * G0) := by ac_rfl
      have h2 : (Pc : Int) * (Pa : Int) * (Qb : Int) * G0 = (Pc : Int) * ((Pa : Int) * (Qb : Int) * G0) := by ac_rfl
      have h3 : (Qa : Int) * (Qb : Int) * (Pc : Int) * Gz = (Pc : Int) * ((Qa : Int) * (Qb : Int) * Gz) := by ac_rfl
      rw [h1, h2, h3]; omega
    -- Sector `(Qa, Qb, Qc)` all nonzero: apply `sum_double_edge_Qnz` 3 times!
    have hnz3 : sumRangeNZ p (fun Qa => sumRangeNZ p (fun Qb => sumRangeNZ p (fun Qc => F_Q Qa Qb Qc))) =
        s_out * bdy2Sum p Gu Gw Gz G111 + s_out * D_int := by
      -- First collapse all 3 double edges to `(Ra, Rb, Rc) ∈ (1..p-1)³`:
      have hcol3 : sumRangeNZ p (fun Qa => sumRangeNZ p (fun Qb => sumRangeNZ p (fun Qc => F_Q Qa Qb Qc))) =
          s_out * sumRangeNZ p (fun Ra => sumRangeNZ p (fun Rb => sumRangeNZ p (fun Rc =>
            chi p ((Ra : Int) * (Rb : Int) * (Rc : Int)) *
            chi p (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz +
                   ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) * G0)))) := by
        -- Rewrite `psiYQP Qa Pa Qb Pb Qc Pc ≡ Qa * Qb * Qc * (G111 + Ra*Gu + Rb*Gw + Rc*Gz + (Ra*Rb + Rb*Rc + Rc*Ra)*G0)`
        -- where `Ra = Pa * inv Qa`, `Rb = Pb * inv Qb`, `Rc = Pc * inv Qc`!
        let expr (ra rb rc : Int) : Int :=
          (G111 + ra * Gu + rb * Gw + rc * Gz + (ra * rb + rb * rc + rc * ra) * G0) % (p : Int)
        have hexpr_mod : ∀ a1 a2 b1 b2 c1 c2 : Int,
            a1 % (p : Int) = a2 % (p : Int) → b1 % (p : Int) = b2 % (p : Int) → c1 % (p : Int) = c2 % (p : Int) →
            expr a1 b1 c1 = expr a2 b2 c2 := by
          intro a1 a2 b1 b2 c1 c2 ha hb hc
          have hm : ∀ x1 x2 y1 y2 : Int, x1 % (p : Int) = x2 % (p : Int) → y1 % (p : Int) = y2 % (p : Int) →
              (x1 * y1) % (p : Int) = (x2 * y2) % (p : Int) := fun _ _ _ _ hx hy => by rw [Int.mul_emod, hx, hy, ← Int.mul_emod]
          have hadd : ∀ x1 x2 y1 y2 : Int, x1 % (p : Int) = x2 % (p : Int) → y1 % (p : Int) = y2 % (p : Int) →
              (x1 + y1) % (p : Int) = (x2 + y2) % (p : Int) := fun _ _ _ _ hx hy => by rw [Int.add_emod, hx, hy, ← Int.add_emod]
          unfold expr
          exact hadd _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ rfl (hm _ _ _ _ ha rfl)) (hm _ _ _ _ hb rfl)) (hm _ _ _ _ hc rfl))
            (hm _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ (hm _ _ _ _ ha hb) (hm _ _ _ _ hb hc)) (hm _ _ _ _ hc ha)) rfl)
        have hrew : sumRangeNZ p (fun Qa => sumRangeNZ p (fun Qb => sumRangeNZ p (fun Qc => F_Q Qa Qb Qc))) =
            sumRangeNZ p (fun Qa => sumRange p (fun Pa => w (Qa : Int) (Pa : Int) *
              sumRangeNZ p (fun Qb => sumRange p (fun Pb => w (Qb : Int) (Pb : Int) *
                sumRangeNZ p (fun Qc => sumRange p (fun Pc => w (Qc : Int) (Pc : Int) *
                  chi p ((Qc : Int) * (((Qa : Int) * (Qb : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                    ((Pb : Int) * (invMod p (Qb : Int) : Int)) ((Pc : Int) * (invMod p (Qc : Int) : Int))) % (p : Int))))))))) := by
          unfold F_Q sumRangeNZ sumRange
          apply sumZ_congr; intro Qa hQa
          rw [List.mem_filter] at hQa
          have hQalt := List.mem_range.mp hQa.1; have hQane : Qa ≠ 0 := by simpa [bne] using hQa.2
          have hQanz : (Qa : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          have hmQa := mul_invMod_mod hp.1 hQanz; rw [h1mod] at hmQa
          -- Swap `Pa` outside `Qb, Qc`
          have h1 : ∀ Qb : Nat, sumZ ((List.range p).filter (fun x => x != 0)) (fun Qc =>
              sumZ (List.range p) (fun Pa => sumZ (List.range p) (fun Pb => sumZ (List.range p) (fun Pc =>
                w (Qa : Int) (Pa : Int) * w (Qb : Int) (Pb : Int) * w (Qc : Int) (Pc : Int) *
                chi p (psiYQP (Qa : Int) (Pa : Int) (Qb : Int) (Pb : Int) (Qc : Int) (Pc : Int)))))) =
              sumZ (List.range p) (fun Pa => sumZ (List.range p) (fun Pb =>
                sumZ ((List.range p).filter (fun x => x != 0)) (fun Qc => sumZ (List.range p) (fun Pc =>
                  w (Qa : Int) (Pa : Int) * w (Qb : Int) (Pb : Int) * w (Qc : Int) (Pc : Int) *
                  chi p (psiYQP (Qa : Int) (Pa : Int) (Qb : Int) (Pb : Int) (Qc : Int) (Pc : Int)))))) := by
            intro Qb
            rw [sumZ_swap]
            apply sumZ_congr; intro Pa _
            rw [sumZ_swap]
          rw [sumZ_congr (fun Qb _ => h1 Qb), sumZ_swap]
          apply sumZ_congr; intro Pa _
          rw [← sumZ_mul_left]
          apply sumZ_congr; intro Qb hQb
          rw [List.mem_filter] at hQb
          have hQblt := List.mem_range.mp hQb.1; have hQbne : Qb ≠ 0 := by simpa [bne] using hQb.2
          have hQbnz : (Qb : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          have hmQb := mul_invMod_mod hp.1 hQbnz; rw [h1mod] at hmQb
          rw [← sumZ_mul_left]
          apply sumZ_congr; intro Pb _
          rw [← sumZ_mul_left, ← sumZ_mul_left]
          apply sumZ_congr; intro Qc hQc
          rw [List.mem_filter] at hQc
          have hQclt := List.mem_range.mp hQc.1; have hQcne : Qc ≠ 0 := by simpa [bne] using hQc.2
          have hQcnz : (Qc : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          have hmQc := mul_invMod_mod hp.1 hQcnz; rw [h1mod] at hmQc
          rw [← sumZ_mul_left, ← sumZ_mul_left]
          apply sumZ_congr; intro Pc _
          have hchi_eq : chi p (psiYQP (Qa : Int) (Pa : Int) (Qb : Int) (Pb : Int) (Qc : Int) (Pc : Int)) =
              chi p ((Qc : Int) * (((Qa : Int) * (Qb : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                ((Pb : Int) * (invMod p (Qb : Int) : Int)) ((Pc : Int) * (invMod p (Qc : Int) : Int))) % (p : Int))) := by
            apply chi_congr
            rw [Int.mul_emod (Qc : Int), Int.emod_emod, ← Int.mul_emod (Qc : Int)]
            unfold expr psiYQP
            rw [Int.mul_emod (Qc : Int), Int.mul_emod ((Qa : Int) * (Qb : Int)), Int.emod_emod,
              ← Int.mul_emod ((Qa : Int) * (Qb : Int)), ← Int.mul_emod (Qc : Int)]
            have hfac : (Qc : Int) * ((Qa : Int) * (Qb : Int) * (G111 +
                (Pa : Int) * (invMod p (Qa : Int) : Int) * Gu +
                (Pb : Int) * (invMod p (Qb : Int) : Int) * Gw +
                (Pc : Int) * (invMod p (Qc : Int) : Int) * Gz +
                ((Pa : Int) * (invMod p (Qa : Int) : Int) * ((Pb : Int) * (invMod p (Qb : Int) : Int)) +
                 (Pb : Int) * (invMod p (Qb : Int) : Int) * ((Pc : Int) * (invMod p (Qc : Int) : Int)) +
                 (Pc : Int) * (invMod p (Qc : Int) : Int) * ((Pa : Int) * (invMod p (Qa : Int) : Int))) * G0)) =
                (Qa : Int) * (Qb : Int) * (Qc : Int) * G111 +
                ((Qa : Int) * (invMod p (Qa : Int) : Int)) * ((Pa : Int) * (Qb : Int) * (Qc : Int) * Gu) +
                ((Qb : Int) * (invMod p (Qb : Int) : Int)) * ((Qa : Int) * (Pb : Int) * (Qc : Int) * Gw) +
                ((Qc : Int) * (invMod p (Qc : Int) : Int)) * ((Qa : Int) * (Qb : Int) * (Pc : Int) * Gz) +
                (((Qa : Int) * (invMod p (Qa : Int) : Int)) * (((Qb : Int) * (invMod p (Qb : Int) : Int)) * ((Pa : Int) * (Pb : Int) * (Qc : Int))) +
                 ((Qb : Int) * (invMod p (Qb : Int) : Int)) * (((Qc : Int) * (invMod p (Qc : Int) : Int)) * ((Pb : Int) * (Pc : Int) * (Qa : Int))) +
                 ((Qc : Int) * (invMod p (Qc : Int) : Int)) * (((Qa : Int) * (invMod p (Qa : Int) : Int)) * ((Pc : Int) * (Pa : Int) * (Qb : Int)))) * G0 := by
              repeat rw [Int.add_mul]
              repeat rw [Int.mul_add]
              have t1 : (Qc : Int) * ((Qa : Int) * (Qb : Int) * G111) = (Qa : Int) * (Qb : Int) * (Qc : Int) * G111 := by ac_rfl
              have t2 : (Qc : Int) * ((Qa : Int) * (Qb : Int) * ((Pa : Int) * (invMod p (Qa : Int) : Int) * Gu)) =
                  (Qa : Int) * (invMod p (Qa : Int) : Int) * ((Pa : Int) * (Qb : Int) * (Qc : Int) * Gu) := by ac_rfl
              have t3 : (Qc : Int) * ((Qa : Int) * (Qb : Int) * ((Pb : Int) * (invMod p (Qb : Int) : Int) * Gw)) =
                  (Qb : Int) * (invMod p (Qb : Int) : Int) * ((Qa : Int) * (Pb : Int) * (Qc : Int) * Gw) := by ac_rfl
              have t4 : (Qc : Int) * ((Qa : Int) * (Qb : Int) * ((Pc : Int) * (invMod p (Qc : Int) : Int) * Gz)) =
                  (Qc : Int) * (invMod p (Qc : Int) : Int) * ((Qa : Int) * (Qb : Int) * (Pc : Int) * Gz) := by ac_rfl
              have t5 : (Qc : Int) * ((Qa : Int) * (Qb : Int) * ((Pa : Int) * (invMod p (Qa : Int) : Int) * ((Pb : Int) * (invMod p (Qb : Int) : Int)) * G0)) =
                  (Qa : Int) * (invMod p (Qa : Int) : Int) * ((Qb : Int) * (invMod p (Qb : Int) : Int) * ((Pa : Int) * (Pb : Int) * (Qc : Int))) * G0 := by ac_rfl
              have t6 : (Qc : Int) * ((Qa : Int) * (Qb : Int) * ((Pb : Int) * (invMod p (Qb : Int) : Int) * ((Pc : Int) * (invMod p (Qc : Int) : Int)) * G0)) =
                  (Qb : Int) * (invMod p (Qb : Int) : Int) * ((Qc : Int) * (invMod p (Qc : Int) : Int) * ((Pb : Int) * (Pc : Int) * (Qa : Int))) * G0 := by ac_rfl
              have t7 : (Qc : Int) * ((Qa : Int) * (Qb : Int) * ((Pc : Int) * (invMod p (Qc : Int) : Int) * ((Pa : Int) * (invMod p (Qa : Int) : Int)) * G0)) =
                  (Qc : Int) * (invMod p (Qc : Int) : Int) * ((Qa : Int) * (invMod p (Qa : Int) : Int) * ((Pc : Int) * (Pa : Int) * (Qb : Int))) * G0 := by ac_rfl
              rw [t1, t2, t3, t4, t5, t6, t7]
            rw [hfac]
            have hadd : ∀ x1 x2 y1 y2 : Int, x1 % (p : Int) = x2 % (p : Int) → y1 % (p : Int) = y2 % (p : Int) →
                (x1 + y1) % (p : Int) = (x2 + y2) % (p : Int) := fun _ _ _ _ hx hy => by rw [Int.add_emod, hx, hy, ← Int.add_emod]
            have hmul1 : ∀ u v : Int, u % (p : Int) = 1 → (u * v) % (p : Int) = v % (p : Int) := fun u v hu => by
              rw [Int.mul_emod, hu, Int.one_mul, Int.emod_emod]
            symm
            apply hadd
            · apply hadd
              · apply hadd
                · apply hadd
                  · rfl
                  · exact hmul1 _ _ hmQa
                · exact hmul1 _ _ hmQb
              · exact hmul1 _ _ hmQc
            · rw [Int.mul_emod _ G0, Int.mul_emod (_ + _ + _) G0]
              congr 2
              apply hadd
              · apply hadd
                · rw [hmul1 _ _ hmQa, hmul1 _ _ hmQb]
                · rw [hmul1 _ _ hmQb, hmul1 _ _ hmQc]
              · rw [hmul1 _ _ hmQc, hmul1 _ _ hmQa]
          rw [hchi_eq]; ac_rfl
        rw [hrew]
        -- Collapse `Qc, Pc` → `Rc`, then `Qb, Pb` → `Rb`, then `Qa, Pa` → `Ra`!
        have hc_step : ∀ Qa Pa Qb Pb : Nat,
            sumRangeNZ p (fun Qc => sumRange p (fun Pc => w (Qc : Int) (Pc : Int) *
              chi p ((Qc : Int) * (((Qa : Int) * (Qb : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                ((Pb : Int) * (invMod p (Qb : Int) : Int)) ((Pc : Int) * (invMod p (Qc : Int) : Int))) % (p : Int))))) =
            s_out * sumRangeNZ p (fun Rc => chi p (Rc : Int) *
              chi p ((Qb : Int) * (((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                ((Pb : Int) * (invMod p (Qb : Int) : Int)) (Rc : Int)) % (p : Int)))) := by
          intro Qa Pa Qb Pb
          have h := sum_double_edge_Qnz hp
            (fun rc => ((Qa : Int) * (Qb : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
              ((Pb : Int) * (invMod p (Qb : Int) : Int)) rc) % (p : Int))
            (fun x y hxy => by dsimp only; rw [hexpr_mod _ _ _ _ x y rfl rfl hxy])
          rw [h]; congr 1; apply sumZ_congr; intro Rc _
          congr 1; apply chi_congr
          rw [Int.emod_emod, Int.mul_emod (Qb : Int), Int.emod_emod, ← Int.mul_emod (Qb : Int)]
          congr 1; ac_rfl
        -- Collapse `Qb, Pb` → `Rb`
        have hb_step : ∀ Qa Pa : Nat,
            sumRangeNZ p (fun Qb => sumRange p (fun Pb => w (Qb : Int) (Pb : Int) *
              sumRangeNZ p (fun Qc => sumRange p (fun Pc => w (Qc : Int) (Pc : Int) *
                chi p ((Qc : Int) * (((Qa : Int) * (Qb : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                  ((Pb : Int) * (invMod p (Qb : Int) : Int)) ((Pc : Int) * (invMod p (Qc : Int) : Int))) % (p : Int))))))) =
            (s_out * s_out) * sumRangeNZ p (fun Rc => chi p (Rc : Int) *
              sumRangeNZ p (fun Rb => chi p (Rb : Int) *
                chi p ((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int)) (Rb : Int) (Rc : Int)))) := by
          intro Qa Pa
          have h1 : sumRangeNZ p (fun Qb => sumRange p (fun Pb => w (Qb : Int) (Pb : Int) *
              sumRangeNZ p (fun Qc => sumRange p (fun Pc => w (Qc : Int) (Pc : Int) *
                chi p ((Qc : Int) * (((Qa : Int) * (Qb : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                  ((Pb : Int) * (invMod p (Qb : Int) : Int)) ((Pc : Int) * (invMod p (Qc : Int) : Int))) % (p : Int))))))) =
              s_out * sumRangeNZ p (fun Rc => chi p (Rc : Int) *
                sumRangeNZ p (fun Qb => sumRange p (fun Pb => w (Qb : Int) (Pb : Int) *
                  chi p ((Qb : Int) * (((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                    ((Pb : Int) * (invMod p (Qb : Int) : Int)) (Rc : Int)) % (p : Int)))))) := by
            have ha1 : sumRangeNZ p (fun Qb => sumRange p (fun Pb => w (Qb : Int) (Pb : Int) *
                sumRangeNZ p (fun Qc => sumRange p (fun Pc => w (Qc : Int) (Pc : Int) *
                  chi p ((Qc : Int) * (((Qa : Int) * (Qb : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                    ((Pb : Int) * (invMod p (Qb : Int) : Int)) ((Pc : Int) * (invMod p (Qc : Int) : Int))) % (p : Int))))))) =
                sumRangeNZ p (fun Qb => sumRange p (fun Pb => s_out * sumRangeNZ p (fun Rc =>
                  chi p (Rc : Int) * (w (Qb : Int) (Pb : Int) *
                    chi p ((Qb : Int) * (((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                      ((Pb : Int) * (invMod p (Qb : Int) : Int)) (Rc : Int)) % (p : Int))))))) := by
              apply sumZ_congr; intro Qb _; apply sumZ_congr; intro Pb _
              rw [hc_step Qa Pa Qb Pb, ← Int.mul_assoc, Int.mul_comm (w (Qb : Int) (Pb : Int)) s_out, Int.mul_assoc]
              congr 1; unfold sumRangeNZ; rw [← sumZ_mul_left]
              apply sumZ_congr; intro Rc _; ac_rfl
            rw [ha1]; unfold sumRangeNZ sumRange
            have hs : ∀ Qb : Nat, sumZ (List.range p) (fun Pb => s_out * sumZ ((List.range p).filter (fun x => x != 0)) (fun Rc =>
                chi p (Rc : Int) * (w (Qb : Int) (Pb : Int) *
                  chi p ((Qb : Int) * (((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                    ((Pb : Int) * (invMod p (Qb : Int) : Int)) (Rc : Int)) % (p : Int)))))) =
                s_out * sumZ ((List.range p).filter (fun x => x != 0)) (fun Rc =>
                  sumZ (List.range p) (fun Pb => chi p (Rc : Int) * (w (Qb : Int) (Pb : Int) *
                    chi p ((Qb : Int) * (((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                      ((Pb : Int) * (invMod p (Qb : Int) : Int)) (Rc : Int)) % (p : Int)))))) :=
              fun Qb => by rw [sumZ_mul_left, sumZ_swap]
            rw [sumZ_congr (fun Qb _ => hs Qb), sumZ_mul_left, sumZ_swap]
            congr 1; apply sumZ_congr; intro Rc _
            rw [← sumZ_mul_left]; apply sumZ_congr; intro Qb _; rw [← sumZ_mul_left]
          rw [h1, Int.mul_assoc]; congr 1
          have h2 : ∀ Rc : Nat,
              sumRangeNZ p (fun Qb => sumRange p (fun Pb => w (Qb : Int) (Pb : Int) *
                chi p ((Qb : Int) * (((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                  ((Pb : Int) * (invMod p (Qb : Int) : Int)) (Rc : Int)) % (p : Int))))) =
              s_out * sumRangeNZ p (fun Rb => chi p (Rb : Int) *
                chi p ((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int)) (Rb : Int) (Rc : Int))) := by
            intro Rc
            have h := sum_double_edge_Qnz hp
              (fun rb => ((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int)) rb (Rc : Int)) % (p : Int))
              (fun x y hxy => by dsimp only; rw [hexpr_mod _ _ x y _ _ rfl hxy rfl])
            rw [h]; congr 1; apply sumZ_congr; intro Rb _; rw [chi_mod]
          unfold sumRangeNZ
          have h3 : sumZ ((List.range p).filter (fun x => x != 0)) (fun Rc => chi p (Rc : Int) *
              sumZ ((List.range p).filter (fun x => x != 0)) (fun Qb => sumRange p (fun Pb => w (Qb : Int) (Pb : Int) *
                chi p ((Qb : Int) * (((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                  ((Pb : Int) * (invMod p (Qb : Int) : Int)) (Rc : Int)) % (p : Int)))))) =
              sumZ ((List.range p).filter (fun x => x != 0)) (fun Rc => s_out * (chi p (Rc : Int) *
                sumZ ((List.range p).filter (fun x => x != 0)) (fun Rb => chi p (Rb : Int) *
                  chi p ((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int)) (Rb : Int) (Rc : Int))))) := by
            apply sumZ_congr; intro Rc _
            have h2' := h2 Rc; unfold sumRangeNZ at h2'; rw [h2']; ac_rfl
          rw [h3, sumZ_mul_left]
        -- Finally collapse `Qa, Pa` → `Ra`!
        have ha_step : sumRangeNZ p (fun Qa => sumRange p (fun Pa => w (Qa : Int) (Pa : Int) *
            sumRangeNZ p (fun Qb => sumRange p (fun Pb => w (Qb : Int) (Pb : Int) *
              sumRangeNZ p (fun Qc => sumRange p (fun Pc => w (Qc : Int) (Pc : Int) *
                chi p ((Qc : Int) * (((Qa : Int) * (Qb : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                  ((Pb : Int) * (invMod p (Qb : Int) : Int)) ((Pc : Int) * (invMod p (Qc : Int) : Int))) % (p : Int))))))))) =
            (s_out * s_out) * sumRangeNZ p (fun Rc => chi p (Rc : Int) *
              sumRangeNZ p (fun Rb => chi p (Rb : Int) *
                sumRangeNZ p (fun Qa => sumRange p (fun Pa => w (Qa : Int) (Pa : Int) *
                  chi p ((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int)) (Rb : Int) (Rc : Int)))))) := by
          have h1 : sumRangeNZ p (fun Qa => sumRange p (fun Pa => w (Qa : Int) (Pa : Int) *
              sumRangeNZ p (fun Qb => sumRange p (fun Pb => w (Qb : Int) (Pb : Int) *
                sumRangeNZ p (fun Qc => sumRange p (fun Pc => w (Qc : Int) (Pc : Int) *
                  chi p ((Qc : Int) * (((Qa : Int) * (Qb : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int))
                    ((Pb : Int) * (invMod p (Qb : Int) : Int)) ((Pc : Int) * (invMod p (Qc : Int) : Int))) % (p : Int))))))))) =
              sumRangeNZ p (fun Qa => sumRange p (fun Pa => (s_out * s_out) * sumRangeNZ p (fun Rc =>
                sumRangeNZ p (fun Rb => chi p (Rc : Int) * (chi p (Rb : Int) * (w (Qa : Int) (Pa : Int) *
                  chi p ((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int)) (Rb : Int) (Rc : Int)))))))) := by
            apply sumZ_congr; intro Qa _; apply sumZ_congr; intro Pa _
            rw [hb_step Qa Pa, ← Int.mul_assoc, Int.mul_comm (w (Qa : Int) (Pa : Int)) (s_out * s_out), Int.mul_assoc]
            congr 1; unfold sumRangeNZ; rw [← sumZ_mul_left]
            apply sumZ_congr; intro Rc _
            rw [← Int.mul_assoc, Int.mul_comm (w (Qa : Int) (Pa : Int)) (chi p (Rc : Int)), Int.mul_assoc]
            rw [← sumZ_mul_left, ← sumZ_mul_left]
            apply sumZ_congr; intro Rb _; ac_rfl
          rw [h1]; unfold sumRangeNZ sumRange
          have hs1 : ∀ Qa : Nat, sumZ (List.range p) (fun Pa => (s_out * s_out) *
              sumZ ((List.range p).filter (fun x => x != 0)) (fun Rc =>
                sumZ ((List.range p).filter (fun x => x != 0)) (fun Rb =>
                  chi p (Rc : Int) * (chi p (Rb : Int) * (w (Qa : Int) (Pa : Int) *
                    chi p ((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int)) (Rb : Int) (Rc : Int))))))) =
              (s_out * s_out) * sumZ ((List.range p).filter (fun x => x != 0)) (fun Rc =>
                sumZ ((List.range p).filter (fun x => x != 0)) (fun Rb =>
                  sumZ (List.range p) (fun Pa => chi p (Rc : Int) * (chi p (Rb : Int) * (w (Qa : Int) (Pa : Int) *
                    chi p ((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int)) (Rb : Int) (Rc : Int))))))) := by
            intro Qa; rw [sumZ_mul_left, sumZ_swap]
            congr 1; apply sumZ_congr; intro Rc _; rw [sumZ_swap]
          rw [sumZ_congr (fun Qa _ => hs1 Qa), sumZ_mul_left, sumZ_swap]
          congr 1; apply sumZ_congr; intro Rc _; rw [sumZ_swap]
          rw [← sumZ_mul_left]; apply sumZ_congr; intro Rb _
          rw [← sumZ_mul_left, ← sumZ_mul_left]
          apply sumZ_congr; intro Qa _
          rw [← sumZ_mul_left, ← sumZ_mul_left]
        rw [ha_step, hs_sq, Int.one_mul]
        have ha_col : ∀ Rb Rc : Nat,
            sumRangeNZ p (fun Qa => sumRange p (fun Pa => w (Qa : Int) (Pa : Int) *
              chi p ((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int)) (Rb : Int) (Rc : Int)))) =
            s_out * sumRangeNZ p (fun Ra => chi p (Ra : Int) * chi p (expr (Ra : Int) (Rb : Int) (Rc : Int))) :=
          fun Rb Rc => sum_double_edge_Qnz hp (fun ra => expr ra (Rb : Int) (Rc : Int))
            (fun x y hxy => hexpr_mod x y _ _ _ _ hxy rfl rfl)
        have hfin : sumRangeNZ p (fun Rc => chi p (Rc : Int) *
            sumRangeNZ p (fun Rb => chi p (Rb : Int) *
              sumRangeNZ p (fun Qa => sumRange p (fun Pa => w (Qa : Int) (Pa : Int) *
                chi p ((Qa : Int) * expr ((Pa : Int) * (invMod p (Qa : Int) : Int)) (Rb : Int) (Rc : Int)))))) =
            s_out * sumRangeNZ p (fun Rc => sumRangeNZ p (fun Rb => sumRangeNZ p (fun Ra =>
              chi p ((Ra : Int) * (Rb : Int) * (Rc : Int)) *
              chi p (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz +
                     ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) * G0)))) := by
          unfold sumRangeNZ
          rw [← sumZ_mul_left]
          apply sumZ_congr; intro Rc _
          rw [← sumZ_mul_left, ← sumZ_mul_left]
          apply sumZ_congr; intro Rb _
          have hcol := ha_col Rb Rc
          unfold sumRangeNZ at hcol
          rw [hcol]
          have hcomm : chi p (Rc : Int) * (chi p (Rb : Int) * (s_out *
              sumZ ((List.range p).filter (fun x => x != 0)) (fun Ra => chi p (Ra : Int) * chi p (expr (Ra : Int) (Rb : Int) (Rc : Int))))) =
              s_out * ((chi p (Rc : Int) * chi p (Rb : Int)) *
              sumZ ((List.range p).filter (fun x => x != 0)) (fun Ra => chi p (Ra : Int) * chi p (expr (Ra : Int) (Rb : Int) (Rc : Int)))) := by
            ac_rfl
          rw [hcomm]; congr 1; rw [← sumZ_mul_left]
          apply sumZ_congr; intro Ra _
          rw [chi_mul hp, chi_mul hp]; unfold expr; rw [chi_mod]; ac_rfl
        rw [hfin]; congr 1
        unfold sumRangeNZ
        rw [sumZ_swap]
        have hs : ∀ Rb : Nat, sumZ ((List.range p).filter (fun x => x != 0)) (fun Rc =>
            sumZ ((List.range p).filter (fun x => x != 0)) (fun Ra =>
              chi p ((Ra : Int) * (Rb : Int) * (Rc : Int)) *
              chi p (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz +
                     ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) * G0))) =
            sumZ ((List.range p).filter (fun x => x != 0)) (fun Ra =>
              sumZ ((List.range p).filter (fun x => x != 0)) (fun Rc =>
                chi p ((Ra : Int) * (Rb : Int) * (Rc : Int)) *
                chi p (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz +
                       ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) * G0))) :=
          fun Rb => sumZ_swap _ _ _
        rw [sumZ_congr (fun Rb _ => hs Rb), sumZ_swap]
      rw [hcol3]
      -- Split `(Ra, Rb, Rc)` into `Sigma = 0` (`bdy2Sum ... G111`) and `Sigma ≠ 0` (`D_int` via `y_int_eq_d_int`)!
      have hsplit_sig : sumRangeNZ p (fun Ra => sumRangeNZ p (fun Rb => sumRangeNZ p (fun Rc =>
          chi p ((Ra : Int) * (Rb : Int) * (Rc : Int)) *
          chi p (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz +
                 ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) * G0)))) =
          bdy2Sum p Gu Gw Gz G111 + D_int := by
        have hDint_eq : D_int = sumRangeNZ p (fun Ra => sumRangeNZ p (fun Rb => sumRangeNZ p (fun Rc =>
            if ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) % (p : Int) ≠ 0 then
              chi p ((Ra : Int) * (Rb : Int) * (Rc : Int)) *
              chi p (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz +
                     ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) * G0)
            else 0))) := (y_int_eq_d_int hp G0 Gu Gw Gz G111).symm
        rw [hDint_eq]
        -- Show `Sigma = 0` slice equals `bdy2Sum p Gu Gw Gz G111` via `sumRangeNZ_inv` on all 3 vars!
        have hbdy2_eq : sumRangeNZ p (fun Ra => sumRangeNZ p (fun Rb => sumRangeNZ p (fun Rc =>
            if ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) % (p : Int) = 0 then
              chi p ((Ra : Int) * (Rb : Int) * (Rc : Int)) *
              chi p (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz +
                     ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) * G0)
            else 0))) = bdy2Sum p Gu Gw Gz G111 := by
          unfold bdy2Sum
          -- Apply `sumRangeNZ_inv` on `u, w, z` in `bdy2Sum`!
          have hinv3 : sumRangeNZ p (fun u => sumRangeNZ p (fun w => sumRangeNZ p (fun z =>
              if ((u : Int) + (w : Int) + (z : Int)) % (p : Int) = 0 then
                chi p ((w : Int) * (z : Int) * Gu + (z : Int) * (u : Int) * Gw +
                       (u : Int) * (w : Int) * Gz + (u : Int) * (w : Int) * (z : Int) * G111)
              else 0))) =
              sumRangeNZ p (fun Ra => sumRangeNZ p (fun Rb => sumRangeNZ p (fun Rc =>
                let u := (invMod p (Ra : Int) : Int)
                let w := (invMod p (Rb : Int) : Int)
                let z := (invMod p (Rc : Int) : Int)
                if (u + w + z) % (p : Int) = 0 then
                  chi p (w * z * Gu + z * u * Gw + u * w * Gz + u * w * z * G111)
                else 0))) := by
            rw [← sumRangeNZ_inv hp.1]
            apply sumZ_congr; intro Ra _
            rw [← sumRangeNZ_inv hp.1]
            apply sumZ_congr; intro Rb _
            rw [← sumRangeNZ_inv hp.1]
          rw [hinv3]
          apply sumZ_congr; intro Ra hRa
          rw [List.mem_filter] at hRa
          have hRalt := List.mem_range.mp hRa.1; have hRane : Ra ≠ 0 := by simpa [bne] using hRa.2
          have hRanz : (Ra : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          have hmA := mul_invMod_mod hp.1 hRanz; rw [h1mod] at hmA
          apply sumZ_congr; intro Rb hRb
          rw [List.mem_filter] at hRb
          have hRblt := List.mem_range.mp hRb.1; have hRbne : Rb ≠ 0 := by simpa [bne] using hRb.2
          have hRbnz : (Rb : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          have hmB := mul_invMod_mod hp.1 hRbnz; rw [h1mod] at hmB
          apply sumZ_congr; intro Rc hRc
          rw [List.mem_filter] at hRc
          have hRclt := List.mem_range.mp hRc.1; have hRcne : Rc ≠ 0 := by simpa [bne] using hRc.2
          have hRcnz : (Rc : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          have hmC := mul_invMod_mod hp.1 hRcnz; rw [h1mod] at hmC
          let u := (invMod p (Ra : Int) : Int)
          let w := (invMod p (Rb : Int) : Int)
          let z := (invMod p (Rc : Int) : Int)
          have hR_nz : ((Ra : Int) * (Rb : Int) * (Rc : Int)) % (p : Int) ≠ 0 :=
            hp.1.mul_mod_ne_zero (hp.1.mul_mod_ne_zero hRanz hRbnz) hRcnz
          have hcond_eq : ((u + w + z) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) =
              ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) % (p : Int) := by
            rw [Int.add_mul, Int.add_mul]
            have ht1 : (u * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) = ((Rb : Int) * (Rc : Int)) % (p : Int) := by
              have : u * ((Ra : Int) * (Rb : Int) * (Rc : Int)) = ((Ra : Int) * u) * ((Rb : Int) * (Rc : Int)) := by ac_rfl
              rw [this, Int.mul_emod, hmA, Int.one_mul, Int.emod_emod]
            have ht2 : (w * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) = ((Rc : Int) * (Ra : Int)) % (p : Int) := by
              have : w * ((Ra : Int) * (Rb : Int) * (Rc : Int)) = ((Rb : Int) * w) * ((Rc : Int) * (Ra : Int)) := by ac_rfl
              rw [this, Int.mul_emod, hmB, Int.one_mul, Int.emod_emod]
            have ht3 : (z * ((Ra : Int) * (Rb : Int) * (Rc : Int))) % (p : Int) = ((Ra : Int) * (Rb : Int)) % (p : Int) := by
              have : z * ((Ra : Int) * (Rb : Int) * (Rc : Int)) = ((Rc : Int) * z) * ((Ra : Int) * (Rb : Int)) := by ac_rfl
              rw [this, Int.mul_emod, hmC, Int.one_mul, Int.emod_emod]
            rw [Int.add_emod, Int.add_emod (u * _), ht1, ht2, ht3, ← Int.add_emod ((Rb : Int) * (Rc : Int)), ← Int.add_emod]
            congr 1; omega
          have hcond_iff : ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) % (p : Int) = 0 ↔
              (u + w + z) % (p : Int) = 0 := by
            rw [← hcond_eq]
            constructor
            · intro h0
              rcases hp.1.dvd_mul_int (Int.dvd_of_emod_eq_zero h0) with h1 | h2
              · exact Int.emod_eq_zero_of_dvd h1
              · exact absurd (Int.emod_eq_zero_of_dvd h2) hR_nz
            · intro h0; rw [Int.mul_emod, h0, Int.zero_mul, Int.zero_emod]
          by_cases hsig0 : ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) % (p : Int) = 0
          · rw [if_pos hsig0, if_pos (hcond_iff.mp hsig0)]
            -- Multiply inside `chi` by `(Ra * Rb * Rc)²`!
            have hchi_eq : chi p ((Ra : Int) * (Rb : Int) * (Rc : Int)) *
                chi p (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz +
                       ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) * G0) =
                chi p (((Ra : Int) * (Rb : Int) * (Rc : Int)) * ((Ra : Int) * (Rb : Int) * (Rc : Int))) *
                chi p (w * z * Gu + z * u * Gw + u * w * Gz + u * w * z * G111) := by
              rw [← chi_mul hp, ← chi_mul hp]
              apply chi_congr
              have hdrop0 : (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz +
                  ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) * G0) % (p : Int) =
                  (G111 + (Ra : Int) * Gu + (Rb : Int) * Gw + (Rc : Int) * Gz) % (p : Int) := by
                rw [Int.add_emod, Int.mul_emod _ G0, hsig0, Int.zero_mul, Int.zero_emod, Int.add_zero, Int.emod_emod]
              rw [Int.mul_emod ((Ra : Int) * (Rb : Int) * (Rc : Int)), hdrop0, ← Int.mul_emod]
              repeat rw [Int.mul_add]
              have ht1 : (((Ra : Int) * (Rb : Int) * (Rc : Int)) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) * (w * z * Gu)) % (p : Int) =
                  ((Ra : Int) * (Rb : Int) * (Rc : Int) * ((Ra : Int) * Gu)) % (p : Int) := by
                have : (Ra : Int) * (Rb : Int) * (Rc : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) * (w * z * Gu) =
                    ((Rb : Int) * w) * (((Rc : Int) * z) * ((Ra : Int) * (Rb : Int) * (Rc : Int) * ((Ra : Int) * Gu))) := by ac_rfl
                rw [this, Int.mul_emod, hmB, Int.one_mul, Int.emod_emod, Int.mul_emod, hmC, Int.one_mul, Int.emod_emod]
              have ht2 : (((Ra : Int) * (Rb : Int) * (Rc : Int)) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) * (z * u * Gw)) % (p : Int) =
                  ((Ra : Int) * (Rb : Int) * (Rc : Int) * ((Rb : Int) * Gw)) % (p : Int) := by
                have : (Ra : Int) * (Rb : Int) * (Rc : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) * (z * u * Gw) =
                    ((Rc : Int) * z) * (((Ra : Int) * u) * ((Ra : Int) * (Rb : Int) * (Rc : Int) * ((Rb : Int) * Gw))) := by ac_rfl
                rw [this, Int.mul_emod, hmC, Int.one_mul, Int.emod_emod, Int.mul_emod, hmA, Int.one_mul, Int.emod_emod]
              have ht3 : (((Ra : Int) * (Rb : Int) * (Rc : Int)) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) * (u * w * Gz)) % (p : Int) =
                  ((Ra : Int) * (Rb : Int) * (Rc : Int) * ((Rc : Int) * Gz)) % (p : Int) := by
                have : (Ra : Int) * (Rb : Int) * (Rc : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) * (u * w * Gz) =
                    ((Ra : Int) * u) * (((Rb : Int) * w) * ((Ra : Int) * (Rb : Int) * (Rc : Int) * ((Rc : Int) * Gz))) := by ac_rfl
                rw [this, Int.mul_emod, hmA, Int.one_mul, Int.emod_emod, Int.mul_emod, hmB, Int.one_mul, Int.emod_emod]
              have ht4 : (((Ra : Int) * (Rb : Int) * (Rc : Int)) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) * (u * w * z * G111)) % (p : Int) =
                  ((Ra : Int) * (Rb : Int) * (Rc : Int) * G111) % (p : Int) := by
                have : (Ra : Int) * (Rb : Int) * (Rc : Int) * ((Ra : Int) * (Rb : Int) * (Rc : Int)) * (u * w * z * G111) =
                    ((Ra : Int) * u) * (((Rb : Int) * w) * (((Rc : Int) * z) * ((Ra : Int) * (Rb : Int) * (Rc : Int) * G111))) := by ac_rfl
                rw [this, Int.mul_emod, hmA, Int.one_mul, Int.emod_emod, Int.mul_emod, hmB, Int.one_mul, Int.emod_emod,
                  Int.mul_emod, hmC, Int.one_mul, Int.emod_emod]
              symm
              rw [Int.add_emod, Int.add_emod (_ + _), Int.add_emod (_ * (w * z * Gu)),
                ht1, ht2, ht3, ht4, ← Int.add_emod (_ * ((Ra : Int) * Gu)),
                ← Int.add_emod (_ * ((Ra : Int) * Gu) + _ * ((Rb : Int) * Gw)), ← Int.add_emod]
              congr 1; omega
            rw [hchi_eq, chi_sq hp, if_neg hR_nz, Int.one_mul]
          · rw [if_neg hsig0, if_neg (fun h => hsig0 (hcond_iff.mpr h))]
        rw [← hbdy2_eq]
        unfold sumRangeNZ
        rw [← sumZ_add]; apply sumZ_congr; intro Ra _
        rw [← sumZ_add]; apply sumZ_congr; intro Rb _
        rw [← sumZ_add]; apply sumZ_congr; intro Rc _
        by_cases hsig0 : ((Ra : Int) * (Rb : Int) + (Rb : Int) * (Rc : Int) + (Rc : Int) * (Ra : Int)) % (p : Int) = 0
        · rw [if_pos hsig0, if_neg (fun hn => hn hsig0), Int.add_zero]
        · rw [if_neg hsig0, if_pos hsig0, Int.zero_add]
      rw [hsplit_sig, Int.mul_add]
    rw [h000, ha00, h0b0, h00c, h0bc, ha0c, hab0, hnz3]
    by_cases hG0 : G0 % (p : Int) = 0
    · simp [hG0]
    · simp only [hG0, ↓reduceIte]
      rw [Int.mul_add, Int.mul_add]; omega
  -- 3. Combine `hY_split`, `hDelta_decomp`, and `bdy2Sum_diff_mod_p2`!
  rw [hY_split, hDelta_decomp]
  have hbdy2 := bdy2Sum_diff_mod_p2 hp Gu Gw Gz G0 G111
  obtain ⟨q, hq⟩ := hbdy2
  -- Compute the difference:
  have hD1 : s_out * (if G111 % (p : Int) = 0 then 0 else (p : Int) * chi p (-1) * (chi p Gu + chi p Gw + chi p Gz)) =
      if G111 % (p : Int) = 0 then 0 else -((p : Int) * (chi p Gu + chi p Gw + chi p Gz)) := by
    by_cases hG111 : G111 % (p : Int) = 0
    · simp [hG111]
    · simp only [hG111, ↓reduceIte, s_out]
      have : -chi p (-1) * ((p : Int) * chi p (-1) * (chi p Gu + chi p Gw + chi p Gz)) =
          -((chi p (-1) * chi p (-1)) * ((p : Int) * (chi p Gu + chi p Gw + chi p Gz))) := by
        rw [Int.neg_mul]; congr 1; ac_rfl
      rw [this, chi_neg_one_sq hp, Int.one_mul]
  have hY1 : (if G0 % (p : Int) = 0 then 0 else (p : Int) * ((p - 1 : Nat) : Int) * (chi p Gu + chi p Gw + chi p Gz)) =
      (p : Int) * (p : Int) * (if G0 % (p : Int) = 0 then 0 else chi p Gu + chi p Gw + chi p Gz) -
      (if G0 % (p : Int) = 0 then 0 else (p : Int) * (chi p Gu + chi p Gw + chi p Gz)) := by
    by_cases hG0 : G0 % (p : Int) = 0
    · simp [hG0]
    · simp only [hG0, ↓reduceIte]
      have hp1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
      rw [hp1, Int.mul_sub, Int.mul_one, Int.sub_mul]
  -- Simplify `(Y1 + s_out * bdy2(G111) + s_out * D_int) - s_out * (D1 + bdy2(G0) + D_int)`!
  have hdiff_eq : (if G0 % (p : Int) = 0 then 0 else (p : Int) * ((p - 1 : Nat) : Int) * (chi p Gu + chi p Gw + chi p Gz)) +
      s_out * bdy2Sum p Gu Gw Gz G111 + s_out * D_int -
      s_out * ((if G111 % (p : Int) = 0 then 0 else (p : Int) * chi p (-1) * (chi p Gu + chi p Gw + chi p Gz)) +
        bdy2Sum p Gu Gw Gz G0 + D_int) =
      (p : Int) * (p : Int) * ((if G0 % (p : Int) = 0 then 0 else chi p Gu + chi p Gw + chi p Gz) + q) := by
    rw [Int.mul_add s_out, Int.mul_add s_out, hD1, hY1]
    have hb2_eq : s_out * bdy2Sum p Gu Gw Gz G111 - s_out * bdy2Sum p Gu Gw Gz G0 =
        (p : Int) * ((if G111 % (p : Int) = 0 then (1 : Int) else 0) -
                     (if G0 % (p : Int) = 0 then (1 : Int) else 0)) * (chi p Gu + chi p Gw + chi p Gz) +
        (p : Int) * (p : Int) * q := by
      have : s_out * bdy2Sum p Gu Gw Gz G111 - s_out * bdy2Sum p Gu Gw Gz G0 =
          (-chi p (-1)) * (bdy2Sum p Gu Gw Gz G111 - bdy2Sum p Gu Gw Gz G0) := by
        simp only [s_out, Int.mul_sub]
      omega
    rw [Int.mul_add ((p : Int) * (p : Int))]
    by_cases hG0 : G0 % (p : Int) = 0 <;> by_cases hG111 : G111 % (p : Int) = 0 <;>
      simp only [hG0, hG111, ↓reduceIte] at hb2_eq ⊢
    · simp only [Int.sub_self, Int.mul_zero, Int.zero_mul, Int.zero_add] at hb2_eq; omega
    · have : (p : Int) * ((0 : Int) - 1) * (chi p Gu + chi p Gw + chi p Gz) =
          -((p : Int) * (chi p Gu + chi p Gw + chi p Gz)) := by
        have : (0 : Int) - 1 = -1 := rfl; rw [this, Int.mul_neg, Int.mul_one, Int.neg_mul]
      rw [this] at hb2_eq; omega
    · simp only [Int.sub_zero, Int.mul_one] at hb2_eq; omega
    · simp only [Int.sub_self, Int.mul_zero, Int.zero_mul, Int.zero_add] at hb2_eq; omega
  exact ⟨(if G0 % (p : Int) = 0 then 0 else chi p Gu + chi p Gw + chi p Gz) + q, hdiff_eq⟩

/-- **Graph-Level Local `YY-Δ` Invariance Mod `p²` (`yyDelta_legendre_sum_mod_p2`):**
    If two multigraphs `H_Y` and `H_D` differ by a local `YY-Δ` replacement on a 6-edge double star
    vs a 3-edge triangle with matching 5-forest decomposition `(F₀, Gᵤ, G_w, G_z, F₁₁₁)` on the
    remaining `m` edges, then for EVERY odd prime `p`:
    `p² ∣ (S_p(H_Y) - (-1)^((p + 1)/2) * S_p(H_D))`. -/
theorem yyDelta_legendre_sum_mod_p2 {p : Nat} (hp : IsOddPrime p)
    {H_Y H_D : EGraph} {m : Nat}
    (hlenY : H_Y.edges.length = 6 + m) (hlenD : H_D.edges.length = 3 + m)
    (F0 Gu Gw Gz F111 : List Int → Int)
    (hY : ∀ a1 a2 b1 b2 c1 c2 β, β.length = m →
      kirchhoffPoly H_Y (a1 :: a2 :: b1 :: b2 :: c1 :: c2 :: β) =
      psiY (F0 β) (Gu β) (Gw β) (Gz β) (F111 β) a1 a2 b1 b2 c1 c2)
    (hD : ∀ eu ew ez β, β.length = m →
      kirchhoffPoly H_D (eu :: ew :: ez :: β) =
      psiDelta (F0 β) (Gu β) (Gw β) (Gz β) (F111 β) eu ew ez) :
    ((p : Int) * (p : Int)) ∣
      (legendreSum p H_Y - (-1 : Int) ^ ((p + 1) / 2) * legendreSum p H_D) := by
  -- Helper: swap `sumRange p` past `sumTuple p m`
  have hswap_rt : ∀ (k : Nat) (f : Nat → List Int → Int),
      sumRange p (fun x => sumTuple p k (fun β => f x β)) =
      sumTuple p k (fun β => sumRange p (fun x => f x β)) := by
    intro k
    induction k with
    | zero => intro f; rfl
    | succ k ih =>
      intro f
      simp only [sumTuple]
      unfold sumRange
      rw [sumZ_swap]
      apply sumZ_congr; intro y _
      exact ih (fun x rest => f x ((y : Int) :: rest))
  unfold legendreSum
  rw [hlenY, hlenD]
  have hY_eq : sumTuple p (6 + m) (fun α => chi p (kirchhoffPoly H_Y α)) =
      sumTuple p m (fun β => sumPsiY p (F0 β) (Gu β) (Gw β) (Gz β) (F111 β)) := by
    rw [Nat.add_comm 6 m]
    change sumRange p (fun a1 => sumRange p (fun a2 => sumRange p (fun b1 =>
      sumRange p (fun b2 => sumRange p (fun c1 => sumRange p (fun c2 =>
        sumTuple p m (fun β => chi p (kirchhoffPoly H_Y
          ((a1 : Int) :: (a2 : Int) :: (b1 : Int) :: (b2 : Int) :: (c1 : Int) :: (c2 : Int) :: β))))))))) = _
    have h1 : ∀ a1 a2 b1 b2 c1 c2 : Nat,
        sumTuple p m (fun β => chi p (kirchhoffPoly H_Y
          ((a1 : Int) :: (a2 : Int) :: (b1 : Int) :: (b2 : Int) :: (c1 : Int) :: (c2 : Int) :: β))) =
        sumTuple p m (fun β => chi p (psiY (F0 β) (Gu β) (Gw β) (Gz β) (F111 β) a1 a2 b1 b2 c1 c2)) :=
      fun a1 a2 b1 b2 c1 c2 => sumTuple_congr (fun β hβ => by rw [hY _ _ _ _ _ _ β hβ])
    refine Eq.trans (sumZ_congr (fun a1 _ => sumZ_congr (fun a2 _ => sumZ_congr (fun b1 _ =>
      sumZ_congr (fun b2 _ => sumZ_congr (fun c1 _ => sumZ_congr (fun c2 _ => h1 a1 a2 b1 b2 c1 c2))))))) ?_
    -- Pull `sumTuple p m` out past all 6 `sumRange p`s!
    refine Eq.trans (sumZ_congr (fun a1 _ => sumZ_congr (fun a2 _ => sumZ_congr (fun b1 _ =>
      sumZ_congr (fun b2 _ => sumZ_congr (fun c1 _ => hswap_rt m _)))))) ?_
    refine Eq.trans (sumZ_congr (fun a1 _ => sumZ_congr (fun a2 _ => sumZ_congr (fun b1 _ =>
      sumZ_congr (fun b2 _ => hswap_rt m _))))) ?_
    refine Eq.trans (sumZ_congr (fun a1 _ => sumZ_congr (fun a2 _ => sumZ_congr (fun b1 _ => hswap_rt m _)))) ?_
    refine Eq.trans (sumZ_congr (fun a1 _ => sumZ_congr (fun a2 _ => hswap_rt m _))) ?_
    refine Eq.trans (sumZ_congr (fun a1 _ => hswap_rt m _)) ?_
    exact hswap_rt m _
  have hD_eq : sumTuple p (3 + m) (fun α => chi p (kirchhoffPoly H_D α)) =
      sumTuple p m (fun β => sumPsiDelta p (F0 β) (Gu β) (Gw β) (Gz β) (F111 β)) := by
    rw [Nat.add_comm 3 m]
    change sumRange p (fun eu => sumRange p (fun ew => sumRange p (fun ez =>
      sumTuple p m (fun β => chi p (kirchhoffPoly H_D ((eu : Int) :: (ew : Int) :: (ez : Int) :: β)))))) = _
    have h1 : ∀ eu ew ez : Nat,
        sumTuple p m (fun β => chi p (kirchhoffPoly H_D ((eu : Int) :: (ew : Int) :: (ez : Int) :: β))) =
        sumTuple p m (fun β => chi p (psiDelta (F0 β) (Gu β) (Gw β) (Gz β) (F111 β) eu ew ez)) :=
      fun eu ew ez => sumTuple_congr (fun β hβ => by rw [hD _ _ _ β hβ])
    refine Eq.trans (sumZ_congr (fun eu _ => sumZ_congr (fun ew _ => sumZ_congr (fun ez _ => h1 eu ew ez)))) ?_
    refine Eq.trans (sumZ_congr (fun eu _ => sumZ_congr (fun ew _ => hswap_rt m _))) ?_
    refine Eq.trans (sumZ_congr (fun eu _ => hswap_rt m _)) ?_
    exact hswap_rt m _
  rw [hY_eq, hD_eq]
  have hsub : sumTuple p m (fun β => sumPsiY p (F0 β) (Gu β) (Gw β) (Gz β) (F111 β)) -
      (-1 : Int) ^ ((p + 1) / 2) * sumTuple p m (fun β => sumPsiDelta p (F0 β) (Gu β) (Gw β) (Gz β) (F111 β)) =
      sumTuple p m (fun β => sumPsiY p (F0 β) (Gu β) (Gw β) (Gz β) (F111 β) -
        (-1 : Int) ^ ((p + 1) / 2) * sumPsiDelta p (F0 β) (Gu β) (Gw β) (Gz β) (F111 β)) := by
    rw [← sumTuple_mul_left]
    have hadd_sub : ∀ (k : Nat) (f g : List Int → Int),
        sumTuple p k (fun β => f β - g β) = sumTuple p k f - sumTuple p k g := by
      intro k
      induction k with
      | zero => intro f g; rfl
      | succ k ih =>
        intro f g
        simp only [sumTuple]
        have h1 : sumRange p (fun x => sumTuple p k (fun rest => f ((x : Int) :: rest) - g ((x : Int) :: rest))) =
            sumRange p (fun x => sumTuple p k (fun rest => f ((x : Int) :: rest)) -
              sumTuple p k (fun rest => g ((x : Int) :: rest))) :=
          sumZ_congr (fun x _ => ih _ _)
        rw [h1]; exact sumZ_sub (List.range p) _ _
    exact (hadd_sub m _ _).symm
  rw [hsub]
  exact sumTuple_dvd p m ((p : Int) * (p : Int)) _
    (fun β _ => local_yyDelta_sum_mod_p2 hp (F0 β) (Gu β) (Gw β) (Gz β) (F111 β))

/-- Helper: If `p² ∣ (S_p(G, v) - (-1)^((p+1)/2) * S_p(G', w))`, `p ∣ S_p(G, v)`, `p ∣ S_p(G', w)`,
    and `|V(G)| = |V(G')| + 1`, then `Λ_p(G, v) = Λ_p(G', w)`. -/
theorem lambdaInv_eq_of_mod_p2 {p : Nat} (hp : IsOddPrime p)
    {G G' : MGraph} {v w : Nat}
    (hlen : G.verts.length = G'.verts.length + 1)
    (hdvd1 : (p : Int) ∣ legendreSumGraph p G v)
    (hdvd2 : (p : Int) ∣ legendreSumGraph p G' w)
    (hmod : ((p : Int) * (p : Int)) ∣
      (legendreSumGraph p G v - (-1 : Int) ^ ((p + 1) / 2) * legendreSumGraph p G' w)) :
    lambdaInv p G v = lambdaInv p G' w := by
  have hp_pos := hp.pos
  have hp_ne : (p : Int) ≠ 0 := by omega
  obtain ⟨q1, hq1⟩ := hdvd1
  obtain ⟨q2, hq2⟩ := hdvd2
  obtain ⟨k, hk⟩ := hmod
  have hdiv1 : legendreSumGraph p G v / (p : Int) = q1 := by
    rw [hq1, Int.mul_ediv_cancel_left _ hp_ne]
  have hdiv2 : legendreSumGraph p G' w / (p : Int) = q2 := by
    rw [hq2, Int.mul_ediv_cancel_left _ hp_ne]
  have hq_diff : (p : Int) * (q1 - (-1 : Int) ^ ((p + 1) / 2) * q2) = (p : Int) * ((p : Int) * k) := by
    rw [Int.mul_sub, ← hq1, ← Int.mul_assoc (p : Int) ((-1 : Int) ^ ((p + 1) / 2)) q2,
      Int.mul_comm (p : Int) ((-1 : Int) ^ ((p + 1) / 2)), Int.mul_assoc, ← hq2, hk, Int.mul_assoc]
  have hq1_eq : q1 = (-1 : Int) ^ ((p + 1) / 2) * q2 + (p : Int) * k := by
    have hc : q1 - (-1 : Int) ^ ((p + 1) / 2) * q2 = (p : Int) * k := by
      have := Int.eq_of_mul_eq_mul_left hp_ne hq_diff
      exact this
    omega
  unfold lambdaInv
  rw [hdiv1, hdiv2, hlen, hq1_eq]
  have hpow_add : ∀ (a : Int) (m n : Nat), a ^ (m + n) = a ^ m * a ^ n := by
    intro a m n
    induction n with
    | zero => simp
    | succ n ih => rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]
  have hpow_sq : (-1 : Int) ^ ((p + 1) / 2) * (-1 : Int) ^ ((p + 1) / 2) = 1 := by
    rw [← hpow_add]
    have h2 : (p + 1) / 2 + (p + 1) / 2 = 2 * ((p + 1) / 2) := by omega
    rw [h2]
    have heven : ∀ m : Nat, (-1 : Int) ^ (2 * m) = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        have : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
        rw [this, Int.pow_succ, Int.pow_succ, ih]; rfl
    exact heven ((p + 1) / 2)
  rw [Nat.mul_add, Nat.mul_one, hpow_add, Int.mul_add]
  have ht1 : (-1 : Int) ^ (((p + 1) / 2) * G'.verts.length) * (-1 : Int) ^ ((p + 1) / 2) *
      ((-1 : Int) ^ ((p + 1) / 2) * q2) =
      (-1 : Int) ^ (((p + 1) / 2) * G'.verts.length) * q2 := by
    have : (-1 : Int) ^ (((p + 1) / 2) * G'.verts.length) * (-1 : Int) ^ ((p + 1) / 2) *
        ((-1 : Int) ^ ((p + 1) / 2) * q2) =
        ((-1 : Int) ^ ((p + 1) / 2) * (-1 : Int) ^ ((p + 1) / 2)) *
        ((-1 : Int) ^ (((p + 1) / 2) * G'.verts.length) * q2) := by ac_rfl
    rw [this, hpow_sq, Int.one_mul]
  have ht2 : (-1 : Int) ^ (((p + 1) / 2) * G'.verts.length) * (-1 : Int) ^ ((p + 1) / 2) * ((p : Int) * k) =
      (p : Int) * ((-1 : Int) ^ (((p + 1) / 2) * G'.verts.length) * (-1 : Int) ^ ((p + 1) / 2) * k) := by
    ac_rfl
  rw [ht1, ht2, Int.add_mul_emod_self_left]

/-! ## Section 6: Small-Vertex Classification (`G4_unique_2K4`) & Exact `p = 3` Separation -/

/-- The 4-vertex 6-regular multigraph `2K₄` (multiplicity 2 on all 6 pairs of `{0, 1, 2, 3}`). -/
def K4_double : MGraph where
  verts := [0, 1, 2, 3]
  nodup := by decide
  m u v := if u < 4 && v < 4 && u != v then 2 else 0
  loopless u := by simp
  symm u v := by
    by_cases h1 : u < 4 <;> by_cases h2 : v < 4 <;> by_cases h3 : u = v <;>
      simp [h1, h2, h3, Ne.symm]
  supported u v h := by
    have h1 : u < 4 := by by_cases hu : u < 4; exact hu; simp [hu] at h
    have h2 : v < 4 := by by_cases hv : v < 4; exact hv; simp [hv] at h
    constructor
    · match u, h1 with | 0, _ | 1, _ | 2, _ | 3, _ => decide
    · match v, h2 with | 0, _ | 1, _ | 2, _ | 3, _ => decide

theorem K4_double_is6Reg : K4_double.isRegular 6 := by
  intro u hu
  have hcheck : ∀ x ∈ [0, 1, 2, 3], K4_double.deg x = 6 := by decide
  exact hcheck u hu

/-- **Theorem 1 (4-vertex uniqueness, `G4_unique_2K4`):**
    Every 6-regular loopless multigraph `G` on `[0, 1, 2, 3]` with `max m ≤ 2`
    is identical to `2K₄` (`G = K4_double`). -/
theorem G4_unique_2K4 {G : MGraph} (hverts : G.verts = [0, 1, 2, 3])
    (h6 : G.isRegular 6) (hmax : ∀ u v, G.m u v ≤ 2) :
    G = K4_double := by
  apply MGraph.ext hverts
  intro a b
  by_cases ha : a < 4
  · by_cases hb : b < 4
    · by_cases hab : a = b
      · subst hab; rw [G.loopless a]; simp [K4_double]
      · have hmem_a : a ∈ G.verts := by
          rw [hverts]; match a, ha with | 0, _ | 1, _ | 2, _ | 3, _ => decide
        have hdeg := h6 a hmem_a
        unfold deg at hdeg
        rw [hverts] at hdeg
        simp only [sumMap] at hdeg
        have h0 := hmax a 0; have h1 := hmax a 1; have h2 := hmax a 2; have h3 := hmax a 3
        have hloop := G.loopless a
        have hm2 : G.m a b = 2 := by
          match a, ha, b, hb with
          | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
          | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
          | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
          | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => omega
          | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hab
        rw [hm2]; simp [K4_double, ha, hb, hab]
    · have h0 : G.m a b = 0 := by
        match h : G.m a b with
        | 0 => rfl
        | k + 1 =>
          have hb_mem := (G.supported a b (by omega)).2
          rw [hverts] at hb_mem
          simp at hb_mem; omega
      rw [h0]; simp [K4_double, hb]
  · have h0 : G.m a b = 0 := by
      match h : G.m a b with
      | 0 => rfl
      | k + 1 =>
        have ha_mem := (G.supported a b (by omega)).1
        rw [hverts] at ha_mem
        simp at ha_mem; omega
    rw [h0]; simp [K4_double, ha]

/-- Explicit Kirchhoff polynomial of `2K₄ \ {0}`: equals `psiY 0 1 1 1 0 a1 a2 b1 b2 c1 c2`. -/
theorem kirchhoff_K4_double_del0 (a1 a2 b1 b2 c1 c2 : Int) :
    kirchhoffPoly (deleteVertexEGraph K4_double 0) [a1, a2, b1, b2, c1, c2] =
    psiY 0 1 1 1 0 a1 a2 b1 b2 c1 c2 := by
  unfold kirchhoffPoly
  rw [sumZ_ite_eq_filter]
  have htrees : (allMasks (deleteVertexEGraph K4_double 0).edges.length).filter
      (fun mask => isSpanningTreeB (deleteVertexEGraph K4_double 0) mask) =
      [[false, false, false, true, false, true], [false, false, false, true, true, false],
       [false, false, true, false, false, true], [false, false, true, false, true, false],
       [false, true, false, false, false, true], [false, true, false, false, true, false],
       [false, true, false, true, false, false], [false, true, true, false, false, false],
       [true, false, false, false, false, true], [true, false, false, false, true, false],
       [true, false, false, true, false, false], [true, false, true, false, false, false]] := by decide
  rw [htrees]
  simp only [sumZ, cotreeProd, psiY, ↓reduceIte, Bool.false_eq_true, Int.one_mul, Int.mul_one,
    Int.mul_zero, Int.zero_add, Int.add_zero]
  have h1 : a1 * a2 * (b1 + b2) * (c1 + c2) =
      a1 * a2 * b1 * c1 + a1 * a2 * b2 * c1 + a1 * a2 * b1 * c2 + a1 * a2 * b2 * c2 := by
    rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]; omega
  have h2 : (a1 + a2) * (b1 * b2) * (c1 + c2) =
      a1 * b1 * b2 * c1 + a1 * b1 * b2 * c2 + a2 * b1 * b2 * c1 + a2 * b1 * b2 * c2 := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
    have ha : a1 * (b1 * b2) * c1 = a1 * b1 * b2 * c1 := by ac_rfl
    have hb : a1 * (b1 * b2) * c2 = a1 * b1 * b2 * c2 := by ac_rfl
    have hc : a2 * (b1 * b2) * c1 = a2 * b1 * b2 * c1 := by ac_rfl
    have hd : a2 * (b1 * b2) * c2 = a2 * b1 * b2 * c2 := by ac_rfl
    rw [ha, hb, hc, hd]; omega
  have h3 : (a1 + a2) * (b1 + b2) * (c1 * c2) =
      a1 * b1 * c1 * c2 + a1 * b2 * c1 * c2 + a2 * b1 * c1 * c2 + a2 * b2 * c1 * c2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul]
    have ha : a1 * b1 * (c1 * c2) = a1 * b1 * c1 * c2 := by ac_rfl
    have hb : a1 * b2 * (c1 * c2) = a1 * b2 * c1 * c2 := by ac_rfl
    have hc : a2 * b1 * (c1 * c2) = a2 * b1 * c1 * c2 := by ac_rfl
    have hd : a2 * b2 * (c1 * c2) = a2 * b2 * c1 * c2 := by ac_rfl
    rw [ha, hb, hc, hd]; omega
  rw [h1, h2, h3]
  have m1 : a1 * (a2 * (b1 * c1)) = a1 * a2 * b1 * c1 := by ac_rfl
  have m2 : a1 * (a2 * (b2 * c1)) = a1 * a2 * b2 * c1 := by ac_rfl
  have m3 : a1 * (a2 * (b1 * c2)) = a1 * a2 * b1 * c2 := by ac_rfl
  have m4 : a1 * (a2 * (b2 * c2)) = a1 * a2 * b2 * c2 := by ac_rfl
  have m5 : a1 * (b1 * (b2 * c1)) = a1 * b1 * b2 * c1 := by ac_rfl
  have m6 : a1 * (b1 * (b2 * c2)) = a1 * b1 * b2 * c2 := by ac_rfl
  have m7 : a1 * (b1 * (c1 * c2)) = a1 * b1 * c1 * c2 := by ac_rfl
  have m8 : a1 * (b2 * (c1 * c2)) = a1 * b2 * c1 * c2 := by ac_rfl
  have m9 : a2 * (b1 * (b2 * c1)) = a2 * b1 * b2 * c1 := by ac_rfl
  have m10 : a2 * (b1 * (b2 * c2)) = a2 * b1 * b2 * c2 := by ac_rfl
  have m11 : a2 * (b1 * (c1 * c2)) = a2 * b1 * c1 * c2 := by ac_rfl
  have m12 : a2 * (b2 * (c1 * c2)) = a2 * b2 * c1 * c2 := by ac_rfl
  rw [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12]
  omega

/-- **Exact `Λ_p(2K₄, 0) = 1` for EVERY odd prime `p` (`lambda_2K4`):**
    Immediate from `local_yyDelta_sum_mod_p2` at `(0, 1, 1, 1, 0)` + `lambda_K3_triple`! -/
theorem lambda_2K4 {p : Nat} (hp : IsOddPrime p) :
    lambdaInv p K4_double 0 = 1 := by
  have hmod : ((p : Int) * (p : Int)) ∣
      (legendreSumGraph p K4_double 0 - (-1 : Int) ^ ((p + 1) / 2) * legendreSumGraph p K3_triple 2) := by
    have hY : legendreSumGraph p K4_double 0 = sumPsiY p 0 1 1 1 0 := by
      unfold legendreSumGraph legendreSum
      have hlen : (deleteVertexEGraph K4_double 0).edges.length = 6 := by decide
      rw [hlen]; simp only [sumTuple]
      unfold sumPsiY
      apply sumZ_congr; intro a1 _; apply sumZ_congr; intro a2 _
      apply sumZ_congr; intro b1 _; apply sumZ_congr; intro b2 _
      apply sumZ_congr; intro c1 _; apply sumZ_congr; intro c2 _
      rw [kirchhoff_K4_double_del0]
    have hD : legendreSumGraph p K3_triple 2 = sumPsiDelta p 0 1 1 1 0 := by
      unfold legendreSumGraph legendreSum
      have hlen : (deleteVertexEGraph K3_triple 2).edges.length = 3 := by decide
      rw [hlen]; simp only [sumTuple]
      unfold sumPsiDelta
      apply sumZ_congr; intro eu _; apply sumZ_congr; intro ew _; apply sumZ_congr; intro ez _
      rw [kirchhoff_K3_triple_del2]
      congr 1; simp only [psiDelta, Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_one]
      have h1 : (eu : Int) * (ew : Int) = (eu : Int) * (ew : Int) := rfl
      omega
    rw [hY, hD]
    exact local_yyDelta_sum_mod_p2 hp 0 1 1 1 0
  have heq := lambdaInv_eq_of_mod_p2 hp (G := K4_double) (G' := K3_triple) (v := 0) (w := 2)
    (by decide)
    (p_dvd_legendre_sum hp K4_double_is6Reg (by decide) (by decide))
    (p_dvd_legendre_sum_K3_triple hp)
    hmod
  rw [heq, lambda_K3_triple hp]

/-- The 5-vertex 6-regular multigraph `G₅^(K₄) ∈ [2K₄]`:
    double edges `K_{2,3}` between `{0, 1}` and `{2, 3, 4}`, single edges `K₃` on `{2, 3, 4}`. -/
def G5_K4 : MGraph where
  verts := [0, 1, 2, 3, 4]
  nodup := by decide
  m u v :=
    if u < 5 && v < 5 && u != v then
      if (u < 2 && 2 ≤ v) || (v < 2 && 2 ≤ u) then 2
      else if 2 ≤ u && 2 ≤ v then 1
      else 0
    else 0
  loopless u := by simp
  symm u v := by
    by_cases h1 : u < 5 <;> by_cases h2 : v < 5 <;> by_cases h3 : u = v <;>
    by_cases h4 : u < 2 <;> by_cases h5 : v < 2 <;>
      simp [h1, h2, h3, h4, h5, Ne.symm, Nat.not_lt.mp] <;> omega
  supported u v h := by
    have h1 : u < 5 := by by_cases hu : u < 5; exact hu; simp [hu] at h
    have h2 : v < 5 := by by_cases hv : v < 5; exact hv; simp [hv] at h
    constructor
    · match u, h1 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
    · match v, h2 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide

theorem G5_K4_is6Reg : G5_K4.isRegular 6 := by
  intro u hu
  have hcheck : ∀ x ∈ [0, 1, 2, 3, 4], G5_K4.deg x = 6 := by decide
  exact hcheck u hu

/-- The 5-vertex 6-regular multigraph `G₅^(M₈) ∈ [2M₈]`:
    double edges `C₅` (`0-1-2-3-4-0`), single edges `C₅` (`0-2-4-1-3-0`). -/
def G5_M8 : MGraph where
  verts := [0, 1, 2, 3, 4]
  nodup := by decide
  m u v :=
    if u < 5 && v < 5 && u != v then
      if (u + 1) % 5 = v || (v + 1) % 5 = u then 2 else 1
    else 0
  loopless u := by simp
  symm u v := by
    by_cases h1 : u < 5 <;> by_cases h2 : v < 5 <;> by_cases h3 : u = v <;>
    by_cases h4 : (u + 1) % 5 = v <;> by_cases h5 : (v + 1) % 5 = u <;>
      simp [h1, h2, h3, h4, h5, Ne.symm]
  supported u v h := by
    have h1 : u < 5 := by by_cases hu : u < 5; exact hu; simp [hu] at h
    have h2 : v < 5 := by by_cases hv : v < 5; exact hv; simp [hv] at h
    constructor
    · match u, h1 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
    · match v, h2 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide

theorem G5_M8_is6Reg : G5_M8.isRegular 6 := by
  intro u hu
  have hcheck : ∀ x ∈ [0, 1, 2, 3, 4], G5_M8.deg x = 6 := by decide
  exact hcheck u hu

/-- Explicit `p = 3` double-edge 6-state collapse:
    for any `f : Int → Int → Int` invariant mod 3 in `(Q, P)`,
    `∑_{a1, a2 ∈ F_3} f(a1+a2, a1*a2) = f(0,0) + 2f(0,2) + 2f(1,0) + f(1,1) + 2f(2,0) + f(2,1)`. -/
theorem sum_pair_p3 (f : Int → Int → Int)
    (hf : ∀ Q1 Q2 P1 P2 : Int, Q1 % 3 = Q2 % 3 → P1 % 3 = P2 % 3 → f Q1 P1 = f Q2 P2) :
    sumRange 3 (fun a1 => sumRange 3 (fun a2 => f ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)))) =
    f 0 0 + 2 * f 0 2 + 2 * f 1 0 + f 1 1 + 2 * f 2 0 + f 2 1 := by
  simp only [sumRange, List.range, List.range.loop, sumZ, Int.add_zero]
  have h00 : f ((0 : Nat) + (0 : Nat)) ((0 : Nat) * (0 : Nat)) = f 0 0 := rfl
  have h01 : f ((0 : Nat) + (1 : Nat)) ((0 : Nat) * (1 : Nat)) = f 1 0 := rfl
  have h02 : f ((0 : Nat) + (2 : Nat)) ((0 : Nat) * (2 : Nat)) = f 2 0 := rfl
  have h10 : f ((1 : Nat) + (0 : Nat)) ((1 : Nat) * (0 : Nat)) = f 1 0 := rfl
  have h11 : f ((1 : Nat) + (1 : Nat)) ((1 : Nat) * (1 : Nat)) = f 2 1 := rfl
  have h12 : f ((1 : Nat) + (2 : Nat)) ((1 : Nat) * (2 : Nat)) = f 0 2 := hf _ _ _ _ rfl rfl
  have h20 : f ((2 : Nat) + (0 : Nat)) ((2 : Nat) * (0 : Nat)) = f 2 0 := rfl
  have h21 : f ((2 : Nat) + (1 : Nat)) ((2 : Nat) * (1 : Nat)) = f 0 2 := hf _ _ _ _ rfl rfl
  have h22 : f ((2 : Nat) + (2 : Nat)) ((2 : Nat) * (2 : Nat)) = f 1 1 := hf _ _ _ _ rfl rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  omega

/-- Linear character sum over `F_3`: `∑_{z ∈ F_3} χ₃(A * z + B) = if A % 3 = 0 then 3 * χ₃(B) else 0`. -/
theorem sum_linear_p3 (A B : Int) :
    sumRange 3 (fun z => chi 3 (A * (z : Int) + B)) =
    if A % 3 = 0 then 3 * chi 3 B else 0 := by
  have hp3 : IsOddPrime 3 := ⟨⟨by decide, fun d hd => by
    have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
    match d, hle with
    | 0, _ => simp at hd
    | 1, _ => exact Or.inl rfl
    | 2, _ => exfalso; omega
    | 3, _ => exact Or.inr rfl⟩, rfl⟩
  by_cases hA : A % 3 = 0
  · rw [if_pos hA]
    have hconst : sumRange 3 (fun z => chi 3 (A * (z : Int) + B)) = sumRange 3 (fun _ => chi 3 B) := by
      apply sumZ_congr; intro z _
      apply chi_congr
      have hA' : A % ((3 : Nat) : Int) = 0 := hA
      rw [Int.add_emod, Int.mul_emod, hA', Int.zero_mul, Int.zero_emod, Int.zero_add, Int.emod_emod]
    rw [hconst]; unfold sumRange; rw [sumZ_const]; rfl
  · rw [if_neg hA]
    exact sum_chi_linear hp3 hA B

/-- The 6 weighted `(Q, P, mult)` states of a double edge over `F_3`. -/
def statesP3 : List (Int × Int × Int) :=
  [(0, 0, 1), (0, 2, 2), (1, 0, 2), (1, 1, 1), (2, 0, 2), (2, 1, 1)]

theorem sum_pair_p3_list (f : Int → Int → Int)
    (hf : ∀ Q1 Q2 P1 P2 : Int, Q1 % 3 = Q2 % 3 → P1 % 3 = P2 % 3 → f Q1 P1 = f Q2 P2) :
    sumRange 3 (fun a1 => sumRange 3 (fun a2 => f ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)))) =
    sumZ statesP3 (fun s => s.2.2 * f s.1 s.2.1) := by
  rw [sum_pair_p3 f hf]
  simp only [statesP3, sumZ, Int.one_mul, Int.add_zero]
  omega

/-- Factored `A` and `B` coefficients of `Ψ_{G₅^(K₄) \ 0}(a1, a2, b1, b2, c1, c2, x, y, z) = A * z + B`.
    Edge order of `deleteVertexEGraph G5_K4 0` on `[1, 2, 3, 4]`:
    `(1,2),(1,2), (1,3),(1,3), (1,4),(1,4), (2,3), (2,4), (3,4)`. -/
def psiK4_A (Qa Pa Qb Pb Qc Pc x y : Int) : Int :=
  Qa * Qb * Qc * x * y + Pa * Qb * Qc * (x + y) + Qa * Pb * Qc * y + Qa * Qb * Pc * x +
  (Pa * Pb * Qc + Pb * Pc * Qa + Pc * Pa * Qb)

def psiK4_B (Qa Pa Qb Pb Qc Pc x y : Int) : Int :=
  Qa * Pb * Qc * x * y + Qa * Qb * Pc * x * y + (Pa * Pb * Qc + Pb * Pc * Qa + Pc * Pa * Qb) * (x + y)

-- Wait: `psiK4_A` and `psiK4_B` are even simpler: `G5_K4 \ 0` IS `psiY` with
-- `F0 = x + y + z`, `Gu = (x + y) * z`, `Gw = (x + z) * y`, `Gz = (y + z) * x`, `F111 = x * y * z`!
/-- Fast `p = 3` evaluation of `G₅^(K₄)` via `psiY` + `statesP3`! -/
def evalG5K4_p3 : Int :=
  sumZ statesP3 (fun sa => sumZ statesP3 (fun sb => sumZ statesP3 (fun sc =>
    sumRange 3 (fun x => sumRange 3 (fun y =>
      let A := psiK4_A sa.1 sa.2.1 sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int)
      let B := psiK4_B sa.1 sa.2.1 sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int)
      sa.2.2 * sb.2.2 * sc.2.2 * (if A % 3 = 0 then 3 * chi 3 B else 0))))))

/-- Factored `A` and `B` coefficients of `Ψ_{G₅^(M₈) \ 0}(a1, a2, x, y, b1, b2, z, c1, c2) = A * z + B`.
    Edge order of `deleteVertexEGraph G5_M8 0` on `[1, 2, 3, 4]`:
    `(1,2),(1,2), (1,3), (1,4), (2,3),(2,3), (2,4), (3,4),(3,4)`. -/
def psiM8_A (Qa Pa Qb Pb Qc Pc x y : Int) : Int :=
  Qa * Qb * Qc * x * y + Qa * Qb * Pc * x + Qa * Pb * Qc * y + Qa * Pb * Qc * x +
  Qa * Pb * Pc + Pa * Qb * Qc * y + Pa * Qb * Qc * x + Pa * Qb * Pc

def psiM8_B (Qa Pa Qb Pb Qc Pc x y : Int) : Int :=
  (Qa * y + Pa) * (Qb * Pc + Pb * Qc) * x + (Qa * y + Pa) * Pb * Pc + Pa * y * (Qb * Pc + Pb * Qc)

/-- Fast `p = 3` evaluation of `G₅^(M₈)` via 6-state double-edge collapse + linear `z` (1,944 terms). -/
def evalG5M8_p3 : Int :=
  sumZ statesP3 (fun sa => sumZ statesP3 (fun sb => sumZ statesP3 (fun sc =>
    sumRange 3 (fun x => sumRange 3 (fun y =>
      let A := psiM8_A sa.1 sa.2.1 sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int)
      let B := psiM8_B sa.1 sa.2.1 sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int)
      sa.2.2 * sb.2.2 * sc.2.2 * (if A % 3 = 0 then 3 * chi 3 B else 0))))))

/-- Exact kernel evaluation: `evalG5K4_p3 = 84` (hence `Λ₃(G₅^(K₄), 0) = 1`) and
    `evalG5M8_p3 = -210` (hence `Λ₃(G₅^(M₈), 0) = 2`). -/
theorem evalG5K4_p3_eq : evalG5K4_p3 = 84 := by decide
theorem evalG5M8_p3_eq : evalG5M8_p3 = -210 := by decide

/-! ### Multilinear Polynomial Extensionality on `{0, 1}^m` -/

/-- A function `f : Int → Int` is affine (degree `≤ 1`). -/
def IsAffine (f : Int → Int) : Prop :=
  ∀ x : Int, f x = f 0 + x * (f 1 - f 0)

theorem isAffine_const (c : Int) : IsAffine (fun _ => c) := fun _ => by dsimp only; omega
theorem isAffine_id : IsAffine (fun x => x) := fun _ => by dsimp only; omega

theorem isAffine_add {f g : Int → Int} (hf : IsAffine f) (hg : IsAffine g) :
    IsAffine (fun x => f x + g x) := by
  intro x; dsimp only
  have h1 := hf x; have h2 := hg x
  have h3 : x * (f 1 + g 1 - (f 0 + g 0)) = x * (f 1 - f 0) + x * (g 1 - g 0) := by
    rw [← Int.mul_add]; congr 1; omega
  omega

theorem isAffine_mul_left (c : Int) {f : Int → Int} (hf : IsAffine f) :
    IsAffine (fun x => c * f x) := by
  intro x; dsimp only
  have h1 := hf x
  have h2 : c * f x = c * f 0 + c * (x * (f 1 - f 0)) := by rw [h1, Int.mul_add]
  have h3 : x * (c * f 1 - c * f 0) = c * (x * (f 1 - f 0)) := by
    rw [← Int.mul_sub]; ac_rfl
  omega

theorem isAffine_mul_right (c : Int) {f : Int → Int} (hf : IsAffine f) :
    IsAffine (fun x => f x * c) := by
  have h := isAffine_mul_left c hf
  intro x; dsimp only; rw [Int.mul_comm (f x) c, Int.mul_comm (f 0) c, Int.mul_comm (f 1) c]; exact h x

theorem isAffine_sumZ {α : Type u} (l : List α) (f : α → Int → Int)
    (hf : ∀ a ∈ l, IsAffine (f a)) :
    IsAffine (fun x => sumZ l (fun a => f a x)) := by
  induction l with
  | nil => exact isAffine_const 0
  | cons a as ih =>
    exact isAffine_add (hf a (List.mem_cons_self ..))
      (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)))

theorem isAffine_ext {f g : Int → Int} (hf : IsAffine f) (hg : IsAffine g)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : ∀ x : Int, f x = g x := by
  intro x; rw [hf x, hg x, h0, h1]

/-- A function `F : List Int → Int` is multilinear on lists of length `m` if it is affine
    in each coordinate. -/
def IsMultilinear : Nat → (List Int → Int) → Prop
  | 0, _ => True
  | m + 1, F =>
    (∀ rest : List Int, rest.length = m → IsAffine (fun x => F (x :: rest))) ∧
    (∀ x : Int, IsMultilinear m (fun rest => F (x :: rest)))

theorem isMultilinear_ext : ∀ (m : Nat) (F G : List Int → Int),
    IsMultilinear m F → IsMultilinear m G →
    (∀ bs ∈ allMasks m, F (bs.map (fun b => if b then 1 else 0)) = G (bs.map (fun b => if b then 1 else 0))) →
    ∀ α : List Int, α.length = m → F α = G α := by
  intro m
  induction m with
  | zero =>
    intro F G _ _ h01 α hlen
    cases α with
    | nil => exact h01 [] (List.mem_cons_self ..)
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro F G ⟨hF_head, hF_tail⟩ ⟨hG_head, hG_tail⟩ h01 α hlen
    cases α with
    | nil => simp at hlen
    | cons x rest =>
      simp only [List.length_cons] at hlen
      have hrest_len : rest.length = m := by omega
      have h0 : F (0 :: rest) = G (0 :: rest) := by
        apply ih (fun r => F (0 :: r)) (fun r => G (0 :: r)) (hF_tail 0) (hG_tail 0) _ rest hrest_len
        intro bs hbs
        have hmem : (false :: bs) ∈ allMasks (m + 1) := by
          simp only [allMasks, List.mem_append, List.mem_map]
          exact Or.inl ⟨bs, hbs, rfl⟩
        simpa using h01 (false :: bs) hmem
      have h1 : F (1 :: rest) = G (1 :: rest) := by
        apply ih (fun r => F (1 :: r)) (fun r => G (1 :: r)) (hF_tail 1) (hG_tail 1) _ rest hrest_len
        intro bs hbs
        have hmem : (true :: bs) ∈ allMasks (m + 1) := by
          simp only [allMasks, List.mem_append, List.mem_map]
          exact Or.inr ⟨bs, hbs, rfl⟩
        simpa using h01 (true :: bs) hmem
      exact isAffine_ext (hF_head rest hrest_len) (hG_head rest hrest_len) h0 h1 x

theorem isMultilinear_cotreeProd : ∀ (m : Nat) (mask : List Bool),
    mask.length = m → IsMultilinear m (fun α => cotreeProd mask α) := by
  intro m
  induction m with
  | zero => intro _ _; trivial
  | succ m ih =>
    intro mask hlen
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      constructor
      · intro rest _
        simp only [cotreeProd]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact isAffine_mul_right _ isAffine_id
        · simp only [↓reduceIte, Int.one_mul]; exact isAffine_const _
      · intro x
        simp only [cotreeProd]
        have iht := ih bs (by omega)
        -- Multiply a multilinear function by constant `(if b then 1 else x)`
        have hscale : ∀ (k : Nat) (c : Int) (F : List Int → Int),
            IsMultilinear k F → IsMultilinear k (fun α => c * F α) := by
          intro k
          induction k with
          | zero => intro _ _ _; trivial
          | succ k ihk =>
            intro c F ⟨h1, h2⟩
            exact ⟨fun r hr => isAffine_mul_left c (h1 r hr), fun y => ihk c _ (h2 y)⟩
        exact hscale m (if b then 1 else x) _ iht

theorem isMultilinear_sumZ {α : Type u} (m : Nat) (l : List α) (F : α → List Int → Int)
    (hF : ∀ a ∈ l, IsMultilinear m (F a)) :
    IsMultilinear m (fun xs => sumZ l (fun a => F a xs)) := by
  induction m generalizing F with
  | zero => trivial
  | succ m ih =>
    constructor
    · intro rest hrest
      exact isAffine_sumZ l (fun a x => F a (x :: rest)) (fun a ha => (hF a ha).1 rest hrest)
    · intro x
      exact ih (fun a r => F a (x :: r)) (fun a ha => (hF a ha).2 x)

theorem allMasks_length : ∀ (m : Nat) (mask : List Bool), mask ∈ allMasks m → mask.length = m := by
  intro m
  induction m with
  | zero => intro mask hm; simp [allMasks] at hm; subst hm; rfl
  | succ m ih =>
    intro mask hm
    simp only [allMasks, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨bs, hbs, rfl⟩ | ⟨bs, hbs, rfl⟩ <;> simp [ih bs hbs]

theorem isMultilinear_kirchhoffPoly (H : EGraph) :
    IsMultilinear H.edges.length (kirchhoffPoly H) := by
  have hrew : kirchhoffPoly H = fun α =>
      sumZ ((allMasks H.edges.length).filter (fun mask => isSpanningTreeB H mask)) (fun mask => cotreeProd mask α) := by
    funext α; unfold kirchhoffPoly; exact sumZ_ite_eq_filter _ _ _
  rw [hrew]
  apply isMultilinear_sumZ
  intro mask hm
  have hmem := (List.mem_filter.mp hm).1
  exact isMultilinear_cotreeProd H.edges.length mask (allMasks_length H.edges.length mask hmem)

/-- Helper: `IsMultilinear 9` for any function given as a 9-variable expression that is affine in each variable. -/
theorem isMultilinear_9 (F : Int → Int → Int → Int → Int → Int → Int → Int → Int → Int)
    (h1 : ∀ a2 a3 a4 a5 a6 a7 a8 a9, IsAffine (fun x => F x a2 a3 a4 a5 a6 a7 a8 a9))
    (h2 : ∀ a1 a3 a4 a5 a6 a7 a8 a9, IsAffine (fun x => F a1 x a3 a4 a5 a6 a7 a8 a9))
    (h3 : ∀ a1 a2 a4 a5 a6 a7 a8 a9, IsAffine (fun x => F a1 a2 x a4 a5 a6 a7 a8 a9))
    (h4 : ∀ a1 a2 a3 a5 a6 a7 a8 a9, IsAffine (fun x => F a1 a2 a3 x a5 a6 a7 a8 a9))
    (h5 : ∀ a1 a2 a3 a4 a6 a7 a8 a9, IsAffine (fun x => F a1 a2 a3 a4 x a6 a7 a8 a9))
    (h6 : ∀ a1 a2 a3 a4 a5 a7 a8 a9, IsAffine (fun x => F a1 a2 a3 a4 a5 x a7 a8 a9))
    (h7 : ∀ a1 a2 a3 a4 a5 a6 a8 a9, IsAffine (fun x => F a1 a2 a3 a4 a5 a6 x a8 a9))
    (h8 : ∀ a1 a2 a3 a4 a5 a6 a7 a9, IsAffine (fun x => F a1 a2 a3 a4 a5 a6 a7 x a9))
    (h9 : ∀ a1 a2 a3 a4 a5 a6 a7 a8, IsAffine (fun x => F a1 a2 a3 a4 a5 a6 a7 a8 x)) :
    IsMultilinear 9 (fun α => match α with
      | [a1, a2, a3, a4, a5, a6, a7, a8, a9] => F a1 a2 a3 a4 a5 a6 a7 a8 a9
      | _ => 0) := by
  refine ⟨fun r hr => ?_, fun a1 => ⟨fun r hr => ?_, fun a2 => ⟨fun r hr => ?_, fun a3 =>
    ⟨fun r hr => ?_, fun a4 => ⟨fun r hr => ?_, fun a5 => ⟨fun r hr => ?_, fun a6 =>
    ⟨fun r hr => ?_, fun a7 => ⟨fun r hr => ?_, fun a8 => ⟨fun r hr => ?_, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · match r, hr with | [a2,a3,a4,a5,a6,a7,a8,a9], _ => exact h1 a2 a3 a4 a5 a6 a7 a8 a9
  · match r, hr with | [a3,a4,a5,a6,a7,a8,a9], _ => exact h2 a1 a3 a4 a5 a6 a7 a8 a9
  · match r, hr with | [a4,a5,a6,a7,a8,a9], _ => exact h3 a1 a2 a4 a5 a6 a7 a8 a9
  · match r, hr with | [a5,a6,a7,a8,a9], _ => exact h4 a1 a2 a3 a5 a6 a7 a8 a9
  · match r, hr with | [a6,a7,a8,a9], _ => exact h5 a1 a2 a3 a4 a6 a7 a8 a9
  · match r, hr with | [a7,a8,a9], _ => exact h6 a1 a2 a3 a4 a5 a7 a8 a9
  · match r, hr with | [a8,a9], _ => exact h7 a1 a2 a3 a4 a5 a6 a8 a9
  · match r, hr with | [a9], _ => exact h8 a1 a2 a3 a4 a5 a6 a7 a9
  · match r, hr with | [], _ => exact h9 a1 a2 a3 a4 a5 a6 a7 a8

/-- Fast depth-`m` Boolean check over all `2^m` masks (avoids `List.all` depth `2^m`). -/
def allMasksCheck : (m : Nat) → (List Bool → Bool) → Bool
  | 0, P => P []
  | m + 1, P => allMasksCheck m (fun bs => P (false :: bs)) && allMasksCheck m (fun bs => P (true :: bs))

theorem allMasksCheck_spec : ∀ (m : Nat) (P : List Bool → Bool),
    allMasksCheck m P = true → ∀ bs ∈ allMasks m, P bs = true := by
  intro m
  induction m with
  | zero =>
    intro P hP bs hbs
    simp only [allMasks, List.mem_cons, List.not_mem_nil, or_false] at hbs
    subst hbs; exact hP
  | succ m ih =>
    intro P hP bs hbs
    simp only [allMasksCheck, Bool.and_eq_true] at hP
    simp only [allMasks, List.mem_append, List.mem_map] at hbs
    rcases hbs with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact ih (fun r => P (false :: r)) hP.1 r hr
    · exact ih (fun r => P (true :: r)) hP.2 r hr

/-- Fast depth-`m` filter over `allMasks m` (avoids `List.filter` depth `2^m`). -/
def filterMasks : (m : Nat) → (List Bool → Bool) → List (List Bool)
  | 0, P => if P [] then [[]] else []
  | m + 1, P =>
    (filterMasks m (fun bs => P (false :: bs))).map (false :: ·) ++
    (filterMasks m (fun bs => P (true :: bs))).map (true :: ·)

theorem filterMasks_eq : ∀ (m : Nat) (P : List Bool → Bool),
    filterMasks m P = (allMasks m).filter P := by
  intro m
  induction m with
  | zero =>
    intro P; simp only [filterMasks, allMasks, List.filter]
    cases P [] <;> rfl
  | succ m ih =>
    intro P
    simp only [filterMasks, allMasks, List.filter_append, List.filter_map, ih]
    rfl

/-- Fast `0/1` evaluation of `cotreeProd` on Boolean vectors. -/
def cotreeProd01 : List Bool → List Bool → Nat
  | [], _ => 1
  | _, [] => 1
  | m :: ms, b :: bs => if m || b then cotreeProd01 ms bs else 0

theorem cotreeProd_of_bools : ∀ (mask bs : List Bool),
    cotreeProd mask (bs.map (fun b => if b then (1 : Int) else 0)) = (cotreeProd01 mask bs : Int) := by
  intro mask
  induction mask with
  | nil => intro bs; cases bs <;> rfl
  | cons m ms ih =>
    intro bs
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons, cotreeProd, cotreeProd01]
      cases m <;> cases b <;> simp [ih]

def sumNat {α : Type u} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: as, f => f a + sumNat as f

theorem sumZ_of_nat {α : Type u} (l : List α) (f : α → Nat) :
    sumZ l (fun a => (f a : Int)) = (sumNat l f : Int) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [sumZ, sumNat, ih, Int.natCast_add]

/-- Precomputed 45 spanning trees of `G₅^(K₄) \ {0}` and 51 spanning trees of `G₅^(M₈) \ {0}`. -/
def treesG5K4 : List (List Bool) :=
  filterMasks 9 (fun mask => isSpanningTreeB (deleteVertexEGraph G5_K4 0) mask)

def treesG5M8 : List (List Bool) :=
  filterMasks 9 (fun mask => isSpanningTreeB (deleteVertexEGraph G5_M8 0) mask)

/-- Exact Kirchhoff polynomial of `G₅^(K₄) \ {0}` for ALL `a1..z : Int`! -/
theorem kirchhoff_G5_K4_del0 (a1 a2 b1 b2 c1 c2 x y z : Int) :
    kirchhoffPoly (deleteVertexEGraph G5_K4 0) [a1, a2, b1, b2, c1, c2, x, y, z] =
    psiY (x + y + z) ((x + y) * z) ((x + z) * y) ((y + z) * x) (x * y * z) a1 a2 b1 b2 c1 c2 := by
  let F : List Int → Int := fun α => match α with
    | [a1, a2, b1, b2, c1, c2, x, y, z] =>
      psiY (x + y + z) ((x + y) * z) ((x + z) * y) ((y + z) * x) (x * y * z) a1 a2 b1 b2 c1 c2
    | _ => 0
  have hml_G : IsMultilinear 9 (kirchhoffPoly (deleteVertexEGraph G5_K4 0)) := by
    have hlen : (deleteVertexEGraph G5_K4 0).edges.length = 9 := by decide
    rw [← hlen]; exact isMultilinear_kirchhoffPoly _
  have hml_F : IsMultilinear 9 F := by
    apply isMultilinear_9
    · intro a2 b1 b2 c1 c2 x y z; unfold psiY
      exact isAffine_add (isAffine_add (isAffine_add (isAffine_add
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _)))))
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ isAffine_id)))))
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _))))))
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _))))))
        (isAffine_mul_right _ (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ isAffine_id)))
          (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id)))))
    · intro a1 b1 b2 c1 c2 x y z; unfold psiY
      exact isAffine_add (isAffine_add (isAffine_add (isAffine_add
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id))))
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id)))))
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id)))))
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id)))))
        (isAffine_mul_right _ (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id)))
          (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id)))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id)))))
    · intro a1 a2 b2 c1 c2 x y z; unfold psiY
      exact isAffine_add (isAffine_add (isAffine_add (isAffine_add
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _)))))
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _))))))
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id)))))
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _))))))
        (isAffine_mul_right _ (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id)))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ isAffine_id))))
          (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _)))))
    · intro a1 a2 b1 c1 c2 x y z; unfold psiY
      exact isAffine_add (isAffine_add (isAffine_add (isAffine_add
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id))))
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id)))))
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id)))))
        (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id)))))
        (isAffine_mul_right _ (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id)))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id))))
          (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id))))
    · intro a1 a2 b1 b2 c2 x y z; unfold psiY
      exact isAffine_add (isAffine_add (isAffine_add (isAffine_add
        (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _))))
        (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _)))))
        (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _)))))
        (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id))))
        (isAffine_mul_right _ (isAffine_add (isAffine_add
          (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _)))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ isAffine_id)))))
    · intro a1 a2 b1 b2 c1 x y z; unfold psiY
      exact isAffine_add (isAffine_add (isAffine_add (isAffine_add
        (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id)))
        (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id))))
        (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id))))
        (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id))))
        (isAffine_mul_right _ (isAffine_add (isAffine_add
          (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id)))))
    · intro a1 a2 b1 b2 c1 c2 y z; unfold psiY
      exact isAffine_add (isAffine_add (isAffine_add (isAffine_add
        (isAffine_mul_left _ (isAffine_mul_right _ (isAffine_mul_right _ isAffine_id)))
        (isAffine_mul_left _ (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _)))))
        (isAffine_mul_left _ (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _)))))
        (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id)))
        (isAffine_mul_left _ (isAffine_add (isAffine_add isAffine_id (isAffine_const _)) (isAffine_const _)))
    · intro a1 a2 b1 b2 c1 c2 x z; unfold psiY
      exact isAffine_add (isAffine_add (isAffine_add (isAffine_add
        (isAffine_mul_left _ (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id)))
        (isAffine_mul_left _ (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id))))
        (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id)))
        (isAffine_mul_left _ (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _)))))
        (isAffine_mul_left _ (isAffine_add (isAffine_add (isAffine_const _) isAffine_id) (isAffine_const _)))
    · intro a1 a2 b1 b2 c1 c2 x y; unfold psiY
      exact isAffine_add (isAffine_add (isAffine_add (isAffine_add
        (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id))
        (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id)))
        (isAffine_mul_left _ (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id))))
        (isAffine_mul_left _ (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id))))
        (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id))
  -- Check equality on all 512 Boolean points `{0, 1}⁹` via depth-9 binary tree + `cotreeProd01`!
  have hcheck : allMasksCheck 9 (fun bs =>
      decide ((sumNat treesG5K4 (fun mask => cotreeProd01 mask bs) : Int) =
        F (bs.map (fun b => if b then (1 : Int) else 0)))) = true := by decide
  have h01 : ∀ bs ∈ allMasks 9,
      kirchhoffPoly (deleteVertexEGraph G5_K4 0) (bs.map (fun b => if b then 1 else 0)) =
      F (bs.map (fun b => if b then 1 else 0)) := by
    intro bs hbs
    unfold kirchhoffPoly
    rw [sumZ_ite_eq_filter]
    have hlen : (deleteVertexEGraph G5_K4 0).edges.length = 9 := by decide
    rw [hlen, ← filterMasks_eq]
    change sumZ treesG5K4 (fun mask => cotreeProd mask (bs.map (fun b => if b then 1 else 0))) = _
    have hc : sumZ treesG5K4 (fun mask => cotreeProd mask (bs.map (fun b => if b then 1 else 0))) =
        (sumNat treesG5K4 (fun mask => cotreeProd01 mask bs) : Int) := by
      rw [← sumZ_of_nat]
      exact sumZ_congr (fun mask _ => cotreeProd_of_bools mask bs)
    rw [hc]
    exact of_decide_eq_true (allMasksCheck_spec 9 _ hcheck bs hbs)
  exact isMultilinear_ext 9 _ F hml_G hml_F h01 [a1, a2, b1, b2, c1, c2, x, y, z] rfl

/-- Exact Kirchhoff polynomial of `G₅^(M₈) \ {0}` for ALL `a1..c2 : Int`! -/
theorem kirchhoff_G5_M8_del0 (a1 a2 x y b1 b2 z c1 c2 : Int) :
    kirchhoffPoly (deleteVertexEGraph G5_M8 0) [a1, a2, x, y, b1, b2, z, c1, c2] =
    psiM8_A (a1 + a2) (a1 * a2) (b1 + b2) (b1 * b2) (c1 + c2) (c1 * c2) x y * z +
    psiM8_B (a1 + a2) (a1 * a2) (b1 + b2) (b1 * b2) (c1 + c2) (c1 * c2) x y := by
  let F : List Int → Int := fun α => match α with
    | [a1, a2, x, y, b1, b2, z, c1, c2] =>
      psiM8_A (a1 + a2) (a1 * a2) (b1 + b2) (b1 * b2) (c1 + c2) (c1 * c2) x y * z +
      psiM8_B (a1 + a2) (a1 * a2) (b1 + b2) (b1 * b2) (c1 + c2) (c1 * c2) x y
    | _ => 0
  have hml_G : IsMultilinear 9 (kirchhoffPoly (deleteVertexEGraph G5_M8 0)) := by
    have hlen : (deleteVertexEGraph G5_M8 0).edges.length = 9 := by decide
    rw [← hlen]; exact isMultilinear_kirchhoffPoly _
  have hml_F : IsMultilinear 9 F := by
    apply isMultilinear_9
    · intro a2 x y b1 b2 z c1 c2; unfold psiM8_A psiM8_B
      exact isAffine_add (isAffine_mul_right _
        (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _))))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _))))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _))))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _))))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ isAffine_id)))))
        (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _))) (isAffine_mul_right _ isAffine_id))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _))) (isAffine_mul_right _ isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ isAffine_id))))
    · intro a1 x y b1 b2 z c1 c2; unfold psiM8_A psiM8_B
      exact isAffine_add (isAffine_mul_right _
        (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id)))))
        (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id)) (isAffine_mul_left _ isAffine_id))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id)) (isAffine_mul_left _ isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id))))
    · intro a1 a2 y b1 b2 z c1 c2; unfold psiM8_A psiM8_B
      exact isAffine_add (isAffine_mul_right _
        (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id))
          (isAffine_mul_left _ isAffine_id))
          (isAffine_const _))
          (isAffine_mul_left _ isAffine_id))
          (isAffine_const _))
          (isAffine_const _))
          (isAffine_mul_left _ isAffine_id))
          (isAffine_const _)))
        (isAffine_add (isAffine_add (isAffine_mul_left _ isAffine_id) (isAffine_const _)) (isAffine_const _))
    · intro a1 a2 x b1 b2 z c1 c2; unfold psiM8_A psiM8_B
      exact isAffine_add (isAffine_mul_right _
        (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add
          (isAffine_mul_left _ isAffine_id)
          (isAffine_const _))
          (isAffine_mul_left _ isAffine_id))
          (isAffine_const _))
          (isAffine_const _))
          (isAffine_mul_left _ isAffine_id))
          (isAffine_const _))
          (isAffine_const _)))
        (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_mul_left _ isAffine_id) (isAffine_const _))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_add (isAffine_mul_left _ isAffine_id) (isAffine_const _)))))
          (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id)))
    · intro a1 a2 x y b2 z c1 c2; unfold psiM8_A psiM8_B
      exact isAffine_add (isAffine_mul_right _
        (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _))))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _))))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _))))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _))))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _))))))
        (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _))) (isAffine_mul_right _ (isAffine_mul_right _ isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id))))
          (isAffine_mul_left _ (isAffine_add (isAffine_mul_right _ (isAffine_add isAffine_id (isAffine_const _))) (isAffine_mul_right _ (isAffine_mul_right _ isAffine_id)))))
    · intro a1 a2 x y b1 z c1 c2; unfold psiM8_A psiM8_B
      exact isAffine_add (isAffine_mul_right _
        (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id)))))
        (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id)) (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id)))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id))))
          (isAffine_mul_left _ (isAffine_add (isAffine_mul_right _ (isAffine_add (isAffine_const _) isAffine_id)) (isAffine_mul_right _ (isAffine_mul_left _ isAffine_id)))))
    · intro a1 a2 x y b1 b2 c1 c2
      exact isAffine_add (isAffine_mul_left _ isAffine_id) (isAffine_const _)
    · intro a1 a2 x y b1 b2 z c2; unfold psiM8_A psiM8_B
      exact isAffine_add (isAffine_mul_right _
        (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _)))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _)))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _)))))
          (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id)))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _)))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _)))))
          (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id))))
        (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id)) (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _))))))
          (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id)))
          (isAffine_mul_left _ (isAffine_add (isAffine_mul_left _ (isAffine_mul_right _ isAffine_id)) (isAffine_mul_left _ (isAffine_add isAffine_id (isAffine_const _))))))
    · intro a1 a2 x y b1 b2 z c1; unfold psiM8_A psiM8_B
      exact isAffine_add (isAffine_mul_right _
        (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id))))
          (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id)))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id))))
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id))))
          (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id))))
        (isAffine_add (isAffine_add
          (isAffine_mul_right _ (isAffine_mul_left _ (isAffine_add (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id)) (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id)))))
          (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id)))
          (isAffine_mul_left _ (isAffine_add (isAffine_mul_left _ (isAffine_mul_left _ isAffine_id)) (isAffine_mul_left _ (isAffine_add (isAffine_const _) isAffine_id)))))
  have hcheck : allMasksCheck 9 (fun bs =>
      decide ((sumNat treesG5M8 (fun mask => cotreeProd01 mask bs) : Int) =
        F (bs.map (fun b => if b then (1 : Int) else 0)))) = true := by decide
  have h01 : ∀ bs ∈ allMasks 9,
      kirchhoffPoly (deleteVertexEGraph G5_M8 0) (bs.map (fun b => if b then 1 else 0)) =
      F (bs.map (fun b => if b then 1 else 0)) := by
    intro bs hbs
    unfold kirchhoffPoly
    rw [sumZ_ite_eq_filter]
    have hlen : (deleteVertexEGraph G5_M8 0).edges.length = 9 := by decide
    rw [hlen, ← filterMasks_eq]
    change sumZ treesG5M8 (fun mask => cotreeProd mask (bs.map (fun b => if b then 1 else 0))) = _
    have hc : sumZ treesG5M8 (fun mask => cotreeProd mask (bs.map (fun b => if b then 1 else 0))) =
        (sumNat treesG5M8 (fun mask => cotreeProd01 mask bs) : Int) := by
      rw [← sumZ_of_nat]
      exact sumZ_congr (fun mask _ => cotreeProd_of_bools mask bs)
    rw [hc]
    exact of_decide_eq_true (allMasksCheck_spec 9 _ hcheck bs hbs)
  exact isMultilinear_ext 9 _ F hml_G hml_F h01 [a1, a2, x, y, b1, b2, z, c1, c2] rfl

/-- **Exact `p = 3` Evaluation of `G₅^(K₄)` (`legendre_sum_G5_K4_p3`):**
    `S₃(G₅^(K₄), 0) = 84` and `Λ₃(G₅^(K₄), 0) = 1`. -/
theorem legendre_sum_G5_K4_p3 :
    legendreSumGraph 3 G5_K4 0 = 84 ∧ lambdaInv 3 G5_K4 0 = 1 := by
  have hS : legendreSumGraph 3 G5_K4 0 = 84 := by
    rw [← evalG5K4_p3_eq]
    unfold legendreSumGraph legendreSum
    have hlen : (deleteVertexEGraph G5_K4 0).edges.length = 9 := by decide
    rw [hlen]; simp only [sumTuple]
    have hpoly_id : ∀ Qa Pa Qb Pb Qc Pc x y z : Int,
        Qa * Qb * Qc * (x * y * z) + Pa * Qb * Qc * ((x + y) * z) +
        Qa * Pb * Qc * ((x + z) * y) + Qa * Qb * Pc * ((y + z) * x) +
        (Pa * Pb * Qc + Pb * Pc * Qa + Pc * Pa * Qb) * (x + y + z) =
        psiK4_A Qa Pa Qb Pb Qc Pc x y * z + psiK4_B Qa Pa Qb Pb Qc Pc x y := by
      intro Qa Pa Qb Pb Qc Pc x y z
      unfold psiK4_A psiK4_B
      have t1 : Qa * Qb * Qc * (x * y * z) = Qa * Qb * Qc * x * y * z := by ac_rfl
      have t2 : Pa * Qb * Qc * ((x + y) * z) = Pa * Qb * Qc * (x + y) * z := by ac_rfl
      have t3 : Qa * Pb * Qc * ((x + z) * y) = Qa * Pb * Qc * y * z + Qa * Pb * Qc * x * y := by
        rw [Int.add_mul, Int.mul_add]
        have a : Qa * Pb * Qc * (x * y) = Qa * Pb * Qc * x * y := by ac_rfl
        have b : Qa * Pb * Qc * (z * y) = Qa * Pb * Qc * y * z := by ac_rfl
        rw [a, b]; omega
      have t4 : Qa * Qb * Pc * ((y + z) * x) = Qa * Qb * Pc * x * z + Qa * Qb * Pc * x * y := by
        rw [Int.add_mul, Int.mul_add]
        have a : Qa * Qb * Pc * (y * x) = Qa * Qb * Pc * x * y := by ac_rfl
        have b : Qa * Qb * Pc * (z * x) = Qa * Qb * Pc * x * z := by ac_rfl
        rw [a, b]; omega
      have t5 : (Pa * Pb * Qc + Pb * Pc * Qa + Pc * Pa * Qb) * (x + y + z) =
          (Pa * Pb * Qc + Pb * Pc * Qa + Pc * Pa * Qb) * z +
          (Pa * Pb * Qc + Pb * Pc * Qa + Pc * Pa * Qb) * (x + y) := by
        rw [Int.mul_add]; omega
      rw [t1, t2, t3, t4, t5]
      repeat rw [Int.add_mul]
      omega
    have hcongr : sumRange 3 (fun a1 => sumRange 3 (fun a2 => sumRange 3 (fun b1 =>
        sumRange 3 (fun b2 => sumRange 3 (fun c1 => sumRange 3 (fun c2 =>
          sumRange 3 (fun x => sumRange 3 (fun y => sumRange 3 (fun z =>
            chi 3 (kirchhoffPoly (deleteVertexEGraph G5_K4 0)
              [(a1 : Int), (a2 : Int), (b1 : Int), (b2 : Int), (c1 : Int), (c2 : Int), (x : Int), (y : Int), (z : Int)])))))))))) =
        sumRange 3 (fun a1 => sumRange 3 (fun a2 => sumRange 3 (fun b1 =>
        sumRange 3 (fun b2 => sumRange 3 (fun c1 => sumRange 3 (fun c2 =>
          sumRange 3 (fun x => sumRange 3 (fun y =>
            let Qa := (a1 : Int) + (a2 : Int); let Pa := (a1 : Int) * (a2 : Int)
            let Qb := (b1 : Int) + (b2 : Int); let Pb := (b1 : Int) * (b2 : Int)
            let Qc := (c1 : Int) + (c2 : Int); let Pc := (c1 : Int) * (c2 : Int)
            let A := psiK4_A Qa Pa Qb Pb Qc Pc (x : Int) (y : Int)
            let B := psiK4_B Qa Pa Qb Pb Qc Pc (x : Int) (y : Int)
            if A % 3 = 0 then 3 * chi 3 B else 0)))))))) := by
      apply sumZ_congr; intro a1 _; apply sumZ_congr; intro a2 _
      apply sumZ_congr; intro b1 _; apply sumZ_congr; intro b2 _
      apply sumZ_congr; intro c1 _; apply sumZ_congr; intro c2 _
      apply sumZ_congr; intro x _; apply sumZ_congr; intro y _
      rw [← sum_linear_p3]
      apply sumZ_congr; intro z _
      rw [kirchhoff_G5_K4_del0]
      congr 1
      exact hpoly_id _ _ _ _ _ _ _ _ _
    rw [hcongr]
    -- Collapse the 3 double edges `(c1,c2)`, `(b1,b2)`, `(a1,a2)` via `sum_pair_p3_list`!
    have hAB_mod : ∀ Qa1 Qa2 Pa1 Pa2 Qb1 Qb2 Pb1 Pb2 Qc1 Qc2 Pc1 Pc2 x y : Int,
        Qa1 % 3 = Qa2 % 3 → Pa1 % 3 = Pa2 % 3 →
        Qb1 % 3 = Qb2 % 3 → Pb1 % 3 = Pb2 % 3 →
        Qc1 % 3 = Qc2 % 3 → Pc1 % 3 = Pc2 % 3 →
        (if psiK4_A Qa1 Pa1 Qb1 Pb1 Qc1 Pc1 x y % 3 = 0 then 3 * chi 3 (psiK4_B Qa1 Pa1 Qb1 Pb1 Qc1 Pc1 x y) else 0) =
        (if psiK4_A Qa2 Pa2 Qb2 Pb2 Qc2 Pc2 x y % 3 = 0 then 3 * chi 3 (psiK4_B Qa2 Pa2 Qb2 Pb2 Qc2 Pc2 x y) else 0) := by
      intro Qa1 Qa2 Pa1 Pa2 Qb1 Qb2 Pb1 Pb2 Qc1 Qc2 Pc1 Pc2 x y hQa hPa hQb hPb hQc hPc
      have hm : ∀ u1 u2 v1 v2 : Int, u1 % 3 = u2 % 3 → v1 % 3 = v2 % 3 → (u1 * v1) % 3 = (u2 * v2) % 3 :=
        fun _ _ _ _ hu hv => by rw [Int.mul_emod, hu, hv, ← Int.mul_emod]
      have ha : ∀ u1 u2 v1 v2 : Int, u1 % 3 = u2 % 3 → v1 % 3 = v2 % 3 → (u1 + v1) % 3 = (u2 + v2) % 3 :=
        fun _ _ _ _ hu hv => by rw [Int.add_emod, hu, hv, ← Int.add_emod]
      have hA : psiK4_A Qa1 Pa1 Qb1 Pb1 Qc1 Pc1 x y % 3 = psiK4_A Qa2 Pa2 Qb2 Pb2 Qc2 Pc2 x y % 3 := by
        unfold psiK4_A
        exact ha _ _ _ _ (ha _ _ _ _ (ha _ _ _ _ (ha _ _ _ _
          (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hQa hQb) hQc) rfl) rfl)
          (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hPa hQb) hQc) rfl))
          (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hQa hPb) hQc) rfl))
          (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hQa hQb) hPc) rfl))
          (ha _ _ _ _ (ha _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hPa hPb) hQc) (hm _ _ _ _ (hm _ _ _ _ hPb hPc) hQa))
            (hm _ _ _ _ (hm _ _ _ _ hPc hPa) hQb))
      have hB : psiK4_B Qa1 Pa1 Qb1 Pb1 Qc1 Pc1 x y % 3 = psiK4_B Qa2 Pa2 Qb2 Pb2 Qc2 Pc2 x y % 3 := by
        unfold psiK4_B
        exact ha _ _ _ _ (ha _ _ _ _
          (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hQa hPb) hQc) rfl) rfl)
          (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hQa hQb) hPc) rfl) rfl))
          (hm _ _ _ _ (ha _ _ _ _ (ha _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hPa hPb) hQc) (hm _ _ _ _ (hm _ _ _ _ hPb hPc) hQa))
            (hm _ _ _ _ (hm _ _ _ _ hPc hPa) hQb)) rfl)
      rw [hA, chi_congr hB]
    have hc : ∀ Qa Pa Qb Pb : Int,
        sumRange 3 (fun c1 => sumRange 3 (fun c2 => sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiK4_A Qa Pa Qb Pb ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiK4_B Qa Pa Qb Pb ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int))
          else 0)))) =
        sumZ statesP3 (fun sc => sc.2.2 * sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiK4_A Qa Pa Qb Pb sc.1 sc.2.1 (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiK4_B Qa Pa Qb Pb sc.1 sc.2.1 (x : Int) (y : Int))
          else 0))) :=
      fun Qa Pa Qb Pb => sum_pair_p3_list
        (fun Qc Pc => sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiK4_A Qa Pa Qb Pb Qc Pc (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiK4_B Qa Pa Qb Pb Qc Pc (x : Int) (y : Int))
          else 0)))
        (fun _ _ _ _ hQ hP =>
          sumZ_congr (fun x _ => sumZ_congr (fun y _ => hAB_mod _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl hQ hP)))
    have hb : ∀ Qa Pa : Int,
        sumRange 3 (fun b1 => sumRange 3 (fun b2 => sumZ statesP3 (fun sc => sc.2.2 * sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiK4_A Qa Pa ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int)) sc.1 sc.2.1 (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiK4_B Qa Pa ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int)) sc.1 sc.2.1 (x : Int) (y : Int))
          else 0))))) =
        sumZ statesP3 (fun sb => sb.2.2 * sumZ statesP3 (fun sc => sc.2.2 * sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiK4_A Qa Pa sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiK4_B Qa Pa sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int))
          else 0)))) :=
      fun Qa Pa => sum_pair_p3_list
        (fun Qb Pb => sumZ statesP3 (fun sc => sc.2.2 * sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiK4_A Qa Pa Qb Pb sc.1 sc.2.1 (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiK4_B Qa Pa Qb Pb sc.1 sc.2.1 (x : Int) (y : Int))
          else 0))))
        (fun _ _ _ _ hQ hP =>
          sumZ_congr (fun sc _ =>
            congrArg (sc.2.2 * ·) (sumZ_congr (fun x _ => sumZ_congr (fun y _ => hAB_mod _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl hQ hP rfl rfl)))))
    have ha := sum_pair_p3_list
      (fun Qa Pa => sumZ statesP3 (fun sb => sb.2.2 * sumZ statesP3 (fun sc => sc.2.2 * sumRange 3 (fun x => sumRange 3 (fun y =>
        if psiK4_A Qa Pa sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int) % 3 = 0 then
          3 * chi 3 (psiK4_B Qa Pa sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int))
        else 0)))))
      (fun _ _ _ _ hQ hP => sumZ_congr (fun sb _ =>
        congrArg (sb.2.2 * ·) (sumZ_congr (fun sc _ =>
          congrArg (sc.2.2 * ·) (sumZ_congr (fun x _ => sumZ_congr (fun y _ => hAB_mod _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hP rfl rfl rfl rfl)))))))
    have hstep1 : sumRange 3 (fun a1 => sumRange 3 (fun a2 => sumRange 3 (fun b1 => sumRange 3 (fun b2 =>
        sumRange 3 (fun c1 => sumRange 3 (fun c2 => sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiK4_A ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int))
             ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiK4_B ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int))
              ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int))
          else 0)))))))) =
        sumZ statesP3 (fun sa => sa.2.2 * sumZ statesP3 (fun sb => sb.2.2 * sumZ statesP3 (fun sc => sc.2.2 *
          sumRange 3 (fun x => sumRange 3 (fun y =>
            if psiK4_A sa.1 sa.2.1 sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int) % 3 = 0 then
              3 * chi 3 (psiK4_B sa.1 sa.2.1 sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int))
            else 0))))) := by
      have s1 := sumZ_congr (l := List.range 3) (fun a1 _ => sumZ_congr (l := List.range 3) (fun a2 _ =>
        sumZ_congr (l := List.range 3) (fun b1 _ => sumZ_congr (l := List.range 3) (fun b2 _ =>
          hc ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int))))))
      have s2 := sumZ_congr (l := List.range 3) (fun a1 _ => sumZ_congr (l := List.range 3) (fun a2 _ =>
        hb ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int))))
      exact s1.trans (s2.trans ha)
    rw [hstep1]
    unfold evalG5K4_p3
    apply sumZ_congr; intro sa _
    rw [← sumZ_mul_left]; apply sumZ_congr; intro sb _
    rw [← sumZ_mul_left, ← sumZ_mul_left]; apply sumZ_congr; intro sc _
    unfold sumRange
    rw [← sumZ_mul_left, ← sumZ_mul_left, ← sumZ_mul_left]; apply sumZ_congr; intro x _
    rw [← sumZ_mul_left, ← sumZ_mul_left, ← sumZ_mul_left]; apply sumZ_congr; intro y _
    ac_rfl
  refine ⟨hS, ?_⟩
  unfold lambdaInv
  have hv : G5_K4.verts.length = 5 := rfl
  rw [hv, hS]; rfl

/-- **Exact `p = 3` Evaluation of `G₅^(M₈)` (`legendre_sum_G5_M8_p3`):**
    `S₃(G₅^(M₈), 0) = -210` and `Λ₃(G₅^(M₈), 0) = 2`. -/
theorem legendre_sum_G5_M8_p3 :
    legendreSumGraph 3 G5_M8 0 = -210 ∧ lambdaInv 3 G5_M8 0 = 2 := by
  have hS : legendreSumGraph 3 G5_M8 0 = -210 := by
    rw [← evalG5M8_p3_eq]
    unfold legendreSumGraph legendreSum
    have hlen : (deleteVertexEGraph G5_M8 0).edges.length = 9 := by decide
    rw [hlen]; simp only [sumTuple]
    -- Rewrite `kirchhoffPoly` via `kirchhoff_G5_M8_del0`, swap `z` to innermost, apply `sum_linear_p3`,
    -- then swap `(x, y)` inside `(b1, b2, c1, c2)` and collapse all 3 double edges via `sum_pair_p3_list`!
    have hcongr : sumRange 3 (fun a1 => sumRange 3 (fun a2 => sumRange 3 (fun x =>
        sumRange 3 (fun y => sumRange 3 (fun b1 => sumRange 3 (fun b2 =>
          sumRange 3 (fun z => sumRange 3 (fun c1 => sumRange 3 (fun c2 =>
            chi 3 (kirchhoffPoly (deleteVertexEGraph G5_M8 0)
              [(a1 : Int), (a2 : Int), (x : Int), (y : Int), (b1 : Int), (b2 : Int), (z : Int), (c1 : Int), (c2 : Int)])))))))))) =
        sumRange 3 (fun a1 => sumRange 3 (fun a2 => sumRange 3 (fun b1 => sumRange 3 (fun b2 =>
          sumRange 3 (fun c1 => sumRange 3 (fun c2 => sumRange 3 (fun x => sumRange 3 (fun y =>
            let Qa := (a1 : Int) + (a2 : Int); let Pa := (a1 : Int) * (a2 : Int)
            let Qb := (b1 : Int) + (b2 : Int); let Pb := (b1 : Int) * (b2 : Int)
            let Qc := (c1 : Int) + (c2 : Int); let Pc := (c1 : Int) * (c2 : Int)
            if psiM8_A Qa Pa Qb Pb Qc Pc (x : Int) (y : Int) % 3 = 0 then
              3 * chi 3 (psiM8_B Qa Pa Qb Pb Qc Pc (x : Int) (y : Int))
            else 0)))))))) := by
      -- First rewrite integrand via `kirchhoff_G5_M8_del0` and pull `z` inside `(c1, c2)`
      have h1 : ∀ a1 a2 x y b1 b2 : Nat,
          sumRange 3 (fun z => sumRange 3 (fun c1 => sumRange 3 (fun c2 =>
            chi 3 (kirchhoffPoly (deleteVertexEGraph G5_M8 0)
              [(a1 : Int), (a2 : Int), (x : Int), (y : Int), (b1 : Int), (b2 : Int), (z : Int), (c1 : Int), (c2 : Int)])))) =
          sumRange 3 (fun c1 => sumRange 3 (fun c2 =>
            if psiM8_A ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int))
               ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int) % 3 = 0 then
              3 * chi 3 (psiM8_B ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int))
                ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int))
            else 0)) := by
        intro a1 a2 x y b1 b2
        unfold sumRange
        rw [sumZ_swap]
        apply sumZ_congr; intro c1 _
        rw [sumZ_swap]
        apply sumZ_congr; intro c2 _
        change sumRange 3 (fun z => chi 3 (kirchhoffPoly (deleteVertexEGraph G5_M8 0)
          [(a1 : Int), (a2 : Int), (x : Int), (y : Int), (b1 : Int), (b2 : Int), (z : Int), (c1 : Int), (c2 : Int)])) = _
        rw [← sum_linear_p3]
        apply sumZ_congr; intro z _
        rw [kirchhoff_G5_M8_del0]
      apply sumZ_congr; intro a1 _; apply sumZ_congr; intro a2 _
      have hs1 : sumRange 3 (fun x => sumRange 3 (fun y => sumRange 3 (fun b1 => sumRange 3 (fun b2 =>
          sumRange 3 (fun z => sumRange 3 (fun c1 => sumRange 3 (fun c2 =>
            chi 3 (kirchhoffPoly (deleteVertexEGraph G5_M8 0)
              [(a1 : Int), (a2 : Int), (x : Int), (y : Int), (b1 : Int), (b2 : Int), (z : Int), (c1 : Int), (c2 : Int)])))))))) =
          sumRange 3 (fun x => sumRange 3 (fun y => sumRange 3 (fun b1 => sumRange 3 (fun b2 =>
            sumRange 3 (fun c1 => sumRange 3 (fun c2 =>
              if psiM8_A ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int))
                 ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int) % 3 = 0 then
                3 * chi 3 (psiM8_B ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int))
                  ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int))
              else 0)))))) :=
        sumZ_congr (fun x _ => sumZ_congr (fun y _ => sumZ_congr (fun b1 _ => sumZ_congr (fun b2 _ => h1 a1 a2 x y b1 b2))))
      rw [hs1]
      -- Swap `(x, y)` past `(b1, b2, c1, c2)`!
      let G (x y b1 b2 c1 c2 : Nat) : Int :=
        if psiM8_A ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int))
           ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int) % 3 = 0 then
          3 * chi 3 (psiM8_B ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int))
            ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int))
        else 0
      change sumRange 3 (fun x => sumRange 3 (fun y => sumRange 3 (fun b1 => sumRange 3 (fun b2 =>
        sumRange 3 (fun c1 => sumRange 3 (fun c2 => G x y b1 b2 c1 c2)))))) =
        sumRange 3 (fun b1 => sumRange 3 (fun b2 => sumRange 3 (fun c1 => sumRange 3 (fun c2 =>
          sumRange 3 (fun x => sumRange 3 (fun y => G x y b1 b2 c1 c2))))))
      unfold sumRange
      -- Swap `y` past `(b1, b2, c1, c2)` first, then `x` past `(b1, b2, c1, c2)`!
      have hswap4 : ∀ (H : Nat → Nat → Nat → Nat → Nat → Int),
          sumZ (List.range 3) (fun u => sumZ (List.range 3) (fun b1 => sumZ (List.range 3) (fun b2 =>
            sumZ (List.range 3) (fun c1 => sumZ (List.range 3) (fun c2 => H u b1 b2 c1 c2))))) =
          sumZ (List.range 3) (fun b1 => sumZ (List.range 3) (fun b2 => sumZ (List.range 3) (fun c1 =>
            sumZ (List.range 3) (fun c2 => sumZ (List.range 3) (fun u => H u b1 b2 c1 c2))))) := by
        intro H
        rw [sumZ_swap]; apply sumZ_congr; intro b1 _
        rw [sumZ_swap]; apply sumZ_congr; intro b2 _
        rw [sumZ_swap]; apply sumZ_congr; intro c1 _
        exact sumZ_swap _ _ _
      have hy : sumZ (List.range 3) (fun x => sumZ (List.range 3) (fun y => sumZ (List.range 3) (fun b1 =>
          sumZ (List.range 3) (fun b2 => sumZ (List.range 3) (fun c1 => sumZ (List.range 3) (fun c2 => G x y b1 b2 c1 c2)))))) =
          sumZ (List.range 3) (fun x => sumZ (List.range 3) (fun b1 => sumZ (List.range 3) (fun b2 =>
            sumZ (List.range 3) (fun c1 => sumZ (List.range 3) (fun c2 => sumZ (List.range 3) (fun y => G x y b1 b2 c1 c2)))))) :=
        sumZ_congr (fun x _ => hswap4 (fun y b1 b2 c1 c2 => G x y b1 b2 c1 c2))
      rw [hy]
      exact hswap4 (fun x b1 b2 c1 c2 => sumZ (List.range 3) (fun y => G x y b1 b2 c1 c2))
    rw [hcongr]
    -- Collapse all 3 double edges via `sum_pair_p3_list`!
    have hAB_mod : ∀ Qa1 Qa2 Pa1 Pa2 Qb1 Qb2 Pb1 Pb2 Qc1 Qc2 Pc1 Pc2 x y : Int,
        Qa1 % 3 = Qa2 % 3 → Pa1 % 3 = Pa2 % 3 →
        Qb1 % 3 = Qb2 % 3 → Pb1 % 3 = Pb2 % 3 →
        Qc1 % 3 = Qc2 % 3 → Pc1 % 3 = Pc2 % 3 →
        (if psiM8_A Qa1 Pa1 Qb1 Pb1 Qc1 Pc1 x y % 3 = 0 then 3 * chi 3 (psiM8_B Qa1 Pa1 Qb1 Pb1 Qc1 Pc1 x y) else 0) =
        (if psiM8_A Qa2 Pa2 Qb2 Pb2 Qc2 Pc2 x y % 3 = 0 then 3 * chi 3 (psiM8_B Qa2 Pa2 Qb2 Pb2 Qc2 Pc2 x y) else 0) := by
      intro Qa1 Qa2 Pa1 Pa2 Qb1 Qb2 Pb1 Pb2 Qc1 Qc2 Pc1 Pc2 x y hQa hPa hQb hPb hQc hPc
      have hm : ∀ u1 u2 v1 v2 : Int, u1 % 3 = u2 % 3 → v1 % 3 = v2 % 3 → (u1 * v1) % 3 = (u2 * v2) % 3 :=
        fun _ _ _ _ hu hv => by rw [Int.mul_emod, hu, hv, ← Int.mul_emod]
      have ha : ∀ u1 u2 v1 v2 : Int, u1 % 3 = u2 % 3 → v1 % 3 = v2 % 3 → (u1 + v1) % 3 = (u2 + v2) % 3 :=
        fun _ _ _ _ hu hv => by rw [Int.add_emod, hu, hv, ← Int.add_emod]
      have hA : psiM8_A Qa1 Pa1 Qb1 Pb1 Qc1 Pc1 x y % 3 = psiM8_A Qa2 Pa2 Qb2 Pb2 Qc2 Pc2 x y % 3 := by
        unfold psiM8_A
        exact ha _ _ _ _ (ha _ _ _ _ (ha _ _ _ _ (ha _ _ _ _ (ha _ _ _ _ (ha _ _ _ _ (ha _ _ _ _
          (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hQa hQb) hQc) rfl) rfl)
          (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hQa hQb) hPc) rfl))
          (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hQa hPb) hQc) rfl))
          (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hQa hPb) hQc) rfl))
          (hm _ _ _ _ (hm _ _ _ _ hQa hPb) hPc))
          (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hPa hQb) hQc) rfl))
          (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hPa hQb) hQc) rfl))
          (hm _ _ _ _ (hm _ _ _ _ hPa hQb) hPc)
      have hB : psiM8_B Qa1 Pa1 Qb1 Pb1 Qc1 Pc1 x y % 3 = psiM8_B Qa2 Pa2 Qb2 Pb2 Qc2 Pc2 x y % 3 := by
        unfold psiM8_B
        have h1 : (Qa1 * y + Pa1) % 3 = (Qa2 * y + Pa2) % 3 :=
          ha _ _ _ _ (hm _ _ _ _ hQa rfl) hPa
        have h2 : (Qb1 * Pc1 + Pb1 * Qc1) % 3 = (Qb2 * Pc2 + Pb2 * Qc2) % 3 :=
          ha _ _ _ _ (hm _ _ _ _ hQb hPc) (hm _ _ _ _ hPb hQc)
        exact ha _ _ _ _ (ha _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ h1 h2) rfl) (hm _ _ _ _ (hm _ _ _ _ h1 hPb) hPc))
          (hm _ _ _ _ (hm _ _ _ _ hPa rfl) h2)
      rw [hA, chi_congr hB]
    have hc : ∀ Qa Pa Qb Pb : Int,
        sumRange 3 (fun c1 => sumRange 3 (fun c2 => sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiM8_A Qa Pa Qb Pb ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiM8_B Qa Pa Qb Pb ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int))
          else 0)))) =
        sumZ statesP3 (fun sc => sc.2.2 * sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiM8_A Qa Pa Qb Pb sc.1 sc.2.1 (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiM8_B Qa Pa Qb Pb sc.1 sc.2.1 (x : Int) (y : Int))
          else 0))) :=
      fun Qa Pa Qb Pb => sum_pair_p3_list
        (fun Qc Pc => sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiM8_A Qa Pa Qb Pb Qc Pc (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiM8_B Qa Pa Qb Pb Qc Pc (x : Int) (y : Int))
          else 0)))
        (fun _ _ _ _ hQ hP =>
          sumZ_congr (fun x _ => sumZ_congr (fun y _ => hAB_mod _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl hQ hP)))
    have hb : ∀ Qa Pa : Int,
        sumRange 3 (fun b1 => sumRange 3 (fun b2 => sumZ statesP3 (fun sc => sc.2.2 * sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiM8_A Qa Pa ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int)) sc.1 sc.2.1 (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiM8_B Qa Pa ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int)) sc.1 sc.2.1 (x : Int) (y : Int))
          else 0))))) =
        sumZ statesP3 (fun sb => sb.2.2 * sumZ statesP3 (fun sc => sc.2.2 * sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiM8_A Qa Pa sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiM8_B Qa Pa sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int))
          else 0)))) :=
      fun Qa Pa => sum_pair_p3_list
        (fun Qb Pb => sumZ statesP3 (fun sc => sc.2.2 * sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiM8_A Qa Pa Qb Pb sc.1 sc.2.1 (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiM8_B Qa Pa Qb Pb sc.1 sc.2.1 (x : Int) (y : Int))
          else 0))))
        (fun _ _ _ _ hQ hP =>
          sumZ_congr (fun sc _ =>
            congrArg (sc.2.2 * ·) (sumZ_congr (fun x _ => sumZ_congr (fun y _ => hAB_mod _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl hQ hP rfl rfl)))))
    have ha := sum_pair_p3_list
      (fun Qa Pa => sumZ statesP3 (fun sb => sb.2.2 * sumZ statesP3 (fun sc => sc.2.2 * sumRange 3 (fun x => sumRange 3 (fun y =>
        if psiM8_A Qa Pa sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int) % 3 = 0 then
          3 * chi 3 (psiM8_B Qa Pa sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int))
        else 0)))))
      (fun _ _ _ _ hQ hP => sumZ_congr (fun sb _ =>
        congrArg (sb.2.2 * ·) (sumZ_congr (fun sc _ =>
          congrArg (sc.2.2 * ·) (sumZ_congr (fun x _ => sumZ_congr (fun y _ => hAB_mod _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hP rfl rfl rfl rfl)))))))
    have hstep1 : sumRange 3 (fun a1 => sumRange 3 (fun a2 => sumRange 3 (fun b1 => sumRange 3 (fun b2 =>
        sumRange 3 (fun c1 => sumRange 3 (fun c2 => sumRange 3 (fun x => sumRange 3 (fun y =>
          if psiM8_A ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int))
             ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int) % 3 = 0 then
            3 * chi 3 (psiM8_B ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int))
              ((c1 : Int) + (c2 : Int)) ((c1 : Int) * (c2 : Int)) (x : Int) (y : Int))
          else 0)))))))) =
        sumZ statesP3 (fun sa => sa.2.2 * sumZ statesP3 (fun sb => sb.2.2 * sumZ statesP3 (fun sc => sc.2.2 *
          sumRange 3 (fun x => sumRange 3 (fun y =>
            if psiM8_A sa.1 sa.2.1 sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int) % 3 = 0 then
              3 * chi 3 (psiM8_B sa.1 sa.2.1 sb.1 sb.2.1 sc.1 sc.2.1 (x : Int) (y : Int))
            else 0))))) := by
      have s1 := sumZ_congr (l := List.range 3) (fun a1 _ => sumZ_congr (l := List.range 3) (fun a2 _ =>
        sumZ_congr (l := List.range 3) (fun b1 _ => sumZ_congr (l := List.range 3) (fun b2 _ =>
          hc ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int)) ((b1 : Int) + (b2 : Int)) ((b1 : Int) * (b2 : Int))))))
      have s2 := sumZ_congr (l := List.range 3) (fun a1 _ => sumZ_congr (l := List.range 3) (fun a2 _ =>
        hb ((a1 : Int) + (a2 : Int)) ((a1 : Int) * (a2 : Int))))
      exact s1.trans (s2.trans ha)
    rw [hstep1]
    unfold evalG5M8_p3
    apply sumZ_congr; intro sa _
    rw [← sumZ_mul_left]; apply sumZ_congr; intro sb _
    rw [← sumZ_mul_left, ← sumZ_mul_left]; apply sumZ_congr; intro sc _
    unfold sumRange
    rw [← sumZ_mul_left, ← sumZ_mul_left, ← sumZ_mul_left]; apply sumZ_congr; intro x _
    rw [← sumZ_mul_left, ← sumZ_mul_left, ← sumZ_mul_left]; apply sumZ_congr; intro y _
    ac_rfl
  refine ⟨hS, ?_⟩
  unfold lambdaInv
  have hv : G5_M8.verts.length = 5 := rfl
  rw [hv, hS]; rfl

/-- **Theorem 3 (Separation of `G₅^(K₄) ∈ [2K₄]` and `G₅^(M₈) ∈ [2M₈]` at `p = 3`):**
    `Λ₃(G₅^(K₄), 0) = 1 ≠ 2 = Λ₃(G₅^(M₈), 0)`. -/
theorem lambda3_separates_G5_K4_G5_M8 :
    lambdaInv 3 G5_K4 0 ≠ lambdaInv 3 G5_M8 0 := by
  rw [legendre_sum_G5_K4_p3.2, legendre_sum_G5_M8_p3.2]
  decide

end ReduceIt.FeynmanLegendre
