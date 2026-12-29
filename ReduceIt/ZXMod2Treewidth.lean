/-
  ReduceIt/ZXMod2Treewidth.lean
  Treewidth, Rank-Width, Local Complementation / Edge Pivoting, and
  Exact Asymptotic Ancilla Complexity for Degree-Bounded Pauli-Y (`mod2-YD`) Reduction.

  Zero external dependencies (pure Lean 4 core + `ReduceIt.ZXMod2` + `ReduceIt.ZXMod2Planar`).

  Main Theorems:
  1. Chordal Domination & Universal Treewidth–Ancilla Linear Bound (`elimWidth_ancillaUnlockable`):
     Every finite simple graph `G` on `n` vertices with chordal elimination width `≤ k` (`k ≥ 3`)
     satisfies `AncillaUnlockable G (((k - 2) / 2) * (n - 4))`.
  2. Treewidth-3 Universality (`elimWidth3_mod2Reducible`) & Non-Planar Witness (`k33_mod2Reducible`):
     Every graph with elimination width `≤ 3` is `mod2-YD`-reducible (`u(G) = 0`), including
     non-planar `K_{3,3}`.
  3. Sharp Phase Transition at `tw = 4` (`octaChain_elimWidth4`, `octaChain_ancilla_sandwich`):
     The planar octahedron chain `octaChain k` (`n = 6k`) has elimination width `≤ 4`, yielding
     the two-sided linear sandwich `k ≤ 3 * m` (lower bound) and `AncillaUnlockable (octaChain k) (6 * k - 4)`
     (upper bound).
  4. Quadratic Separation from Rank-Width / Local-Clifford Equivalence:
     - Single local complementation: `starGraph n` (`u = 0`, tree) maps via `localComp` at vertex `0`
       to `completeGraph n` (`K_n`), with `n * (n - 1) ≤ 12 * n + 6 * k` and
       `AncillaUnlockable (completeGraph n) ((n - 3) * (n - 3) / 4)`.
     - Single edge pivot (3 local complementations): `doubleStar m` (`u = 0`, tree) maps via
       `edgePivot` on `(0, m)` to `completeBipartite m` (`K_{m,m}`), with the exact asymptotic
       sandwich `m * m ≤ 8 * m + 2 * k` and `AncillaUnlockable (completeBipartite m) (m * ((m - 2) / 2))`,
       pinning `lim_{m → ∞} u(K_{m,m}) / m² = 1 / 2`.
  5. Exact F₂ Off-Diagonal Principal Schur Complement Identity (`reduceStep_eq_f2_schur`).
-/

import ReduceIt.ZXMod2
import ReduceIt.ZXMod2Planar

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ReduceIt.ZXMod2Treewidth

open ReduceIt.ZXMod2
open ReduceIt.ZXMod2Planar

/-! ## 1. Active-Graph Subgraph Domination & Chordal Elimination Width -/

/-- Number of active vertices in an `ActiveGraph n`. -/
def activeCount {n : Nat} (H : ActiveGraph n) : Nat :=
  countFin H.active

/-- `H₁` is a spanning active subgraph of `H₂` (same active vertex set, `E(H₁) ⊆ E(H₂)`). -/
def ActiveSubgraph {n : Nat} (H₁ H₂ : ActiveGraph n) : Prop :=
  (∀ u, H₁.active u = H₂.active u) ∧
  (∀ u w, H₁.adj u w = true → H₂.adj u w = true)

theorem activeSubgraph_refl {n : Nat} (H : ActiveGraph n) : ActiveSubgraph H H :=
  ⟨fun _ => rfl, fun _ _ h => h⟩

theorem activeSubgraph_trans {n : Nat} {H₁ H₂ H₃ : ActiveGraph n}
    (h12 : ActiveSubgraph H₁ H₂) (h23 : ActiveSubgraph H₂ H₃) : ActiveSubgraph H₁ H₃ :=
  ⟨fun u => (h12.1 u).trans (h23.1 u), fun u w h => h23.2 u w (h12.2 u w h)⟩

theorem deg_le_of_activeSubgraph {n : Nat} {H₁ H₂ : ActiveGraph n}
    (hsub : ActiveSubgraph H₁ H₂) (v : Fin n) :
    deg H₁ v ≤ deg H₂ v :=
  countFin_mono _ _ (fun u hu => hsub.2 v u hu)

theorem deg_le_activeCount_sub_one {n : Nat} (H : ActiveGraph n) (v : Fin n)
    (hv : H.active v = true) :
    deg H v + 1 ≤ activeCount H := by
  unfold deg activeCount
  have hsplit := countFin_split H.active (fun u => decide (u = v))
  have h1 : countFin (fun u => H.active u && decide (u = v)) = 1 := by
    rw [countFin_congr _ (fun u => decide (u = v)) (fun u => by
      by_cases huv : u = v
      · subst huv; simp [hv]
      · simp [huv])]
    exact countFin_single v
  have hle : countFin (fun u => H.adj v u) ≤ countFin (fun u => H.active u && !decide (u = v)) := by
    apply countFin_mono; intro u hu
    have hne : u ≠ v := fun h => by subst h; rw [H.loopless] at hu; cases hu
    have hact : H.active u = true := H.adj_active_right v u hu
    simp [hact, hne]
  omega

/-- Classical chordal elimination step at vertex `v`: delete `v` and fill `N(v)` into a clique. -/
def chordalStep {n : Nat} (H : ActiveGraph n) (v : Fin n) : ActiveGraph n where
  active u := if u == v then false else H.active u
  adj u w :=
    if u == v || w == v then false
    else if u == w then false
    else H.adj u w || (H.adj u v && H.adj w v)
  symm u w := by
    by_cases huv : u = v
    · simp [huv]
    · by_cases hwv : w = v
      · simp [hwv]
      · by_cases huw : u = w
        · simp [huw]
        · have hwu : w ≠ u := Ne.symm huw
          simp [huv, hwv, huw, hwu, H.symm u w, Bool.and_comm]
  loopless u := by
    by_cases huv : u = v <;> simp [huv]
  adj_active_left u w h := by
    by_cases huv : u = v
    · simp [huv] at h
    · by_cases hwv : w = v
      · simp [hwv] at h
      · by_cases huw : u = w
        · simp [huw] at h
        · simp [huv, hwv, huw] at h ⊢
          rcases h with h1 | ⟨h2, _⟩
          · exact H.adj_active_left u w h1
          · exact H.adj_active_left u v h2

theorem activeCount_chordalStep {n : Nat} (H : ActiveGraph n) (v : Fin n)
    (hv : H.active v = true) :
    activeCount (chordalStep H v) + 1 = activeCount H := by
  unfold activeCount
  have hupd := countFin_upd (chordalStep H v).active H.active v (fun u huv => by
    simp [chordalStep, huv])
  have h0 : (chordalStep H v).active v = false := by simp [chordalStep]
  rw [hv, h0] at hupd
  simp at hupd
  exact hupd

theorem activeCount_reduceStep {n : Nat} (H : ActiveGraph n) (v : Fin n)
    (hv : H.active v = true) :
    activeCount (reduceStep H v) + 1 = activeCount H := by
  unfold activeCount
  have hupd := countFin_upd (reduceStep H v).active H.active v (fun u huv => by
    simp [reduceStep, huv])
  have h0 : (reduceStep H v).active v = false := by simp [reduceStep]
  rw [hv, h0] at hupd
  simp at hupd
  exact hupd

/-- Chordal domination lemma: mod-2 Y–Δ at `v` is always a spanning subgraph of chordal fill-in at `v`. -/
theorem mod2_dominated_by_chordal {n : Nat} {H₁ H₂ : ActiveGraph n} (v : Fin n)
    (hsub : ActiveSubgraph H₁ H₂) :
    ActiveSubgraph (reduceStep H₁ v) (chordalStep H₂ v) := by
  constructor
  · intro u
    by_cases huv : u = v
    · simp [reduceStep, chordalStep, huv]
    · simp [reduceStep, chordalStep, huv, hsub.1 u]
  · intro u w h
    by_cases huv : u = v
    · simp [reduceStep, huv] at h
    · by_cases hwv : w = v
      · simp [reduceStep, hwv] at h
      · by_cases huw : u = w
        · simp [reduceStep, huw] at h
        · have huv_b : (u == v) = false := beq_false_of_ne huv
          have hwv_b : (w == v) = false := beq_false_of_ne hwv
          have huw_b : (u == w) = false := beq_false_of_ne huw
          simp only [reduceStep, chordalStep, huv_b, hwv_b, huw_b, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte] at h ⊢
          split at h
          · rename_i hnbr
            simp only [Bool.and_eq_true] at hnbr
            have h1 : H₂.adj u v = true := hsub.2 u v hnbr.1
            have h2 : H₂.adj w v = true := hsub.2 w v hnbr.2
            simp [h1, h2]
          · have h1 : H₂.adj u w = true := hsub.2 u w h
            simp [h1]

/-- Inductive characterization of chordal elimination width `≤ k` (equivalent to `tw(H) ≤ k`). -/
inductive ElimWidthAtMost {n : Nat} (k : Nat) : ActiveGraph n → Prop
  | empty (H : ActiveGraph n) : (∀ v, H.active v = false) → ElimWidthAtMost k H
  | step (H : ActiveGraph n) (v : Fin n) :
      H.active v = true →
      deg H v ≤ k →
      ElimWidthAtMost k (chordalStep H v) →
      ElimWidthAtMost k H

/-- Theorem 2a (Treewidth-3 Universality): every graph with elimination width `≤ 3` is `mod2-YD`-reducible. -/
theorem elimWidth3_mod2Reducible_sub {n : Nat} {F : ActiveGraph n}
    (helim : ElimWidthAtMost 3 F) :
    ∀ (H : ActiveGraph n), ActiveSubgraph H F → Mod2Reducible H := by
  induction helim with
  | empty F hemp =>
    intro H hsub
    exact Mod2Reducible.empty H (fun v => (hsub.1 v).trans (hemp v))
  | step F v hv hdeg _ ih =>
    intro H hsub
    have hvH : H.active v = true := (hsub.1 v).trans hv
    have hdegH : deg H v ≤ 3 := Nat.le_trans (deg_le_of_activeSubgraph hsub v) hdeg
    exact Mod2Reducible.step H v hvH hdegH
      (ih (reduceStep H v) (mod2_dominated_by_chordal v hsub))

theorem elimWidth3_mod2Reducible {n : Nat} (G : SimpleGraph n)
    (helim : ElimWidthAtMost 3 G.toActive) :
    Mod2Reducible G.toActive :=
  elimWidth3_mod2Reducible_sub helim G.toActive (activeSubgraph_refl G.toActive)

/-! ## 2. Active-Graph Ancilla Extensions & Composition Lemmas -/

/-- `H'` extends `H` with `m` fresh active ancilla vertices at indices `n, ..., n+m-1`. -/
def IsActiveExtension {n m : Nat} (H : ActiveGraph n) (H' : ActiveGraph (n + m)) : Prop :=
  (∀ u : Fin n, H'.active (Fin.castAdd m u) = H.active u) ∧
  (∀ u v : Fin n, H'.adj (Fin.castAdd m u) (Fin.castAdd m v) = H.adj u v) ∧
  (∀ a : Fin m, H'.active (Fin.natAdd n a) = true)

/-- `H` can be made `mod2-YD`-reducible by adding `m` active ancillas. -/
def ActiveAncillaUnlockable {n : Nat} (H : ActiveGraph n) (m : Nat) : Prop :=
  ∃ H' : ActiveGraph (n + m), IsActiveExtension H H' ∧ Mod2Reducible H'

theorem ancillaUnlockable_of_active {n m : Nat} {G : SimpleGraph n}
    (h : ActiveAncillaUnlockable G.toActive m) :
    AncillaUnlockable G m := by
  obtain ⟨H', ⟨hact, hadj, hanc⟩, hred⟩ := h
  let G' : SimpleGraph (n + m) := {
    adj := H'.adj
    symm := H'.symm
    loopless := H'.loopless
  }
  refine ⟨G', fun u v => hadj u v, ?_⟩
  have heq : G'.toActive = H' := by
    cases H' with
    | mk act adj symm loop aal =>
      simp only [G', SimpleGraph.toActive]
      congr 1
      funext v
      rcases fin_add_cases v with ⟨u, rfl⟩ | ⟨a, rfl⟩
      · exact (hact u).symm
      · exact (hanc a).symm
  rw [heq]
  exact hred

theorem activeAncillaUnlockable_of_mod2Reducible {n : Nat} {H : ActiveGraph n}
    (h : Mod2Reducible H) :
    ActiveAncillaUnlockable H 0 := by
  refine ⟨H, ⟨fun _ => rfl, fun _ _ => rfl, fun a => Fin.elim0 a⟩, h⟩

/-- Helper: adding one unused inactive ancilla (Wait: we want `m ≤ m'` monotonicity via isolated active ancillas!). -/
theorem activeAncillaUnlockable_add_one {n m : Nat} {H : ActiveGraph n}
    (h : ActiveAncillaUnlockable H m) :
    ActiveAncillaUnlockable H (m + 1) := by
  obtain ⟨H1', ⟨hact1, hadj1, hanc1⟩, hred1⟩ := h
  let H' : ActiveGraph (n + (m + 1)) := {
    active := fun u =>
      if hu : u.val < n + m then H1'.active ⟨u.val, hu⟩ else true
    adj := fun u v =>
      if hu : u.val < n + m then
        if hv : v.val < n + m then H1'.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
      else false
    symm := fun u v => by
      by_cases hu : u.val < n + m <;> by_cases hv : v.val < n + m
      · simp [hu, hv, H1'.symm]
      · simp [hu, hv]
      · simp [hu, hv]
      · simp [hu, hv]
    loopless := fun u => by
      by_cases hu : u.val < n + m
      · simp [hu, H1'.loopless]
      · simp [hu]
    adj_active_left := fun u v huv => by
      by_cases hu : u.val < n + m
      · by_cases hv : v.val < n + m
        · simp only [hu, hv, ↓reduceDIte] at huv ⊢
          exact H1'.adj_active_left ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv
        · simp [hu, hv] at huv
      · simp [hu] at huv
  }
  refine ⟨H', ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro u
      have hu : (Fin.castAdd (m + 1) u).val < n + m := by simp [Fin.castAdd]; omega
      simp only [H', hu, ↓reduceDIte]
      exact hact1 u
    · intro u v
      have hu : (Fin.castAdd (m + 1) u).val < n + m := by simp [Fin.castAdd]; omega
      have hv : (Fin.castAdd (m + 1) v).val < n + m := by simp [Fin.castAdd]; omega
      simp only [H', hu, hv, ↓reduceDIte]
      exact hadj1 u v
    · intro a
      by_cases ha : a.val < m
      · have hva : (Fin.natAdd n a).val < n + m := by simp [Fin.natAdd]; omega
        simp only [H', hva, ↓reduceDIte]
        exact hanc1 ⟨a.val, ha⟩
      · simp [H', ha]
  · let last : Fin (n + (m + 1)) := ⟨n + m, by omega⟩
    have hact_last : H'.active last = true := by simp [H', last]
    have hdeg_last : deg H' last ≤ 3 := by
      have hz : deg H' last = 0 := countFin_eq_zero _ (fun u => by
        have hlt : ¬ (last.val < n + m) := by simp [last]
        simp [H', hlt])
      omega
    apply Mod2Reducible.step H' last hact_last hdeg_last
    have hcast : n + (m + 1) = (n + m) + 1 := (Nat.add_assoc n m 1).symm
    have hlift : Mod2Reducible (liftInactive H1') := mod2Reducible_liftInactive H1' hred1
    have heq : ∀ (A : ActiveGraph (n + (m + 1))) (B : ActiveGraph ((n + m) + 1)),
        (∀ u : Fin (n + (m + 1)), A.active u = B.active ⟨u.val, by omega⟩) →
        (∀ u v : Fin (n + (m + 1)), A.adj u v = B.adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) →
        Mod2Reducible B → Mod2Reducible A := by
      intro A B ha had hr
      cases hcast
      have hAB : A = B := by
        cases A; cases B; simp only at ha had
        congr 1
        · funext u; exact ha u
        · funext u v; exact had u v
      rw [hAB]; exact hr
    apply heq (reduceStep H' last) (liftInactive H1') _ _ hlift
    · intro u
      by_cases hu : u.val < n + m
      · have hne : u ≠ last := fun h => by have := congrArg Fin.val h; simp [last] at this; omega
        simp [reduceStep, liftInactive, H', hu, hne]
      · have hEq : u = last := Fin.ext (by simp [last]; omega)
        subst hEq; simp [reduceStep, liftInactive, last]
    · intro u v
      by_cases hu : u.val < n + m
      · by_cases hv : v.val < n + m
        · have hune : u ≠ last := fun h => by have := congrArg Fin.val h; simp [last] at this; omega
          have hvne : v ≠ last := fun h => by have := congrArg Fin.val h; simp [last] at this; omega
          by_cases huv : u = v
          · subst huv; simp [reduceStep, liftInactive, hu, hune, H1'.loopless]
          · simp [reduceStep, liftInactive, H', hu, hv, hune, hvne, huv, last]
        · have hvEq : v = last := Fin.ext (by simp [last]; omega)
          subst hvEq; simp [reduceStep, liftInactive, hu, last]
      · have huEq : u = last := Fin.ext (by simp [last]; omega)
        subst huEq; simp [reduceStep, liftInactive, last]

theorem activeAncillaUnlockable_mono {n m₁ m₂ : Nat} {H : ActiveGraph n}
    (hle : m₁ ≤ m₂) (h : ActiveAncillaUnlockable H m₁) :
    ActiveAncillaUnlockable H m₂ := by
  induction hle with
  | refl => exact h
  | step _ ih => exact activeAncillaUnlockable_add_one ih

/-- Composition Lemma 1: eliminating an active vertex `v` of degree `≤ 3` requires `0` extra ancillas. -/
theorem activeAncillaUnlockable_of_step {n m : Nat} {H : ActiveGraph n} (v : Fin n)
    (hv : H.active v = true) (hdeg : deg H v ≤ 3)
    (hnext : ActiveAncillaUnlockable (reduceStep H v) m) :
    ActiveAncillaUnlockable H m := by
  obtain ⟨H1', ⟨hact1, hadj1, hanc1⟩, hred1⟩ := hnext
  let v' : Fin (n + m) := Fin.castAdd m v
  have h1_inact_v : H1'.active v' = false := by
    rw [hact1 v]; simp [reduceStep]
  have h1_no_v : ∀ u : Fin (n + m), H1'.adj v' u = false := by
    intro u
    cases h : H1'.adj v' u
    · rfl
    · have := H1'.adj_active_left v' u h
      rw [h1_inact_v] at this; cases this
  have h1_no_v_r : ∀ u : Fin (n + m), H1'.adj u v' = false := fun u => by
    rw [H1'.symm]; exact h1_no_v u
  let H' : ActiveGraph (n + m) := {
    active := fun u => if u == v' then true else H1'.active u
    adj := fun u w =>
      if hu : u.val < n then
        if hw : w.val < n then H.adj ⟨u.val, hu⟩ ⟨w.val, hw⟩
        else H1'.adj u w
      else H1'.adj u w
    symm := fun u w => by
      by_cases hu : u.val < n <;> by_cases hw : w.val < n
      · simp [hu, hw, H.symm]
      · simp [hu, hw, H1'.symm]
      · simp [hu, hw, H1'.symm]
      · simp [hu, hw, H1'.symm]
    loopless := fun u => by
      by_cases hu : u.val < n
      · simp [hu, H.loopless]
      · simp [hu, H1'.loopless]
    adj_active_left := fun u w h => by
      by_cases hu : u.val < n
      · by_cases hw : w.val < n
        · simp only [hu, hw, ↓reduceDIte] at h
          by_cases huv : u = v'
          · simp [huv]
          · simp only [beq_iff_eq, huv, ↓reduceIte]
            have hne : (⟨u.val, hu⟩ : Fin n) ≠ v := fun heq =>
              huv (Fin.ext (by simp [v', Fin.castAdd]; exact congrArg Fin.val heq))
            have hactH : H.active ⟨u.val, hu⟩ = true := H.adj_active_left _ _ h
            have heq_u : u = Fin.castAdd m ⟨u.val, hu⟩ := Fin.ext rfl
            rw [heq_u, hact1 ⟨u.val, hu⟩]
            simp [reduceStep, hne, hactH]
        · simp only [hu, hw, ↓reduceDIte] at h
          by_cases huv : u = v'
          · simp [huv]
          · simp only [beq_iff_eq, huv, ↓reduceIte]
            exact H1'.adj_active_left u w h
      · simp only [hu, ↓reduceDIte] at h
        have huv : u ≠ v' := fun heq => by
          have := congrArg Fin.val heq; simp [v', Fin.castAdd] at this; omega
        simp only [beq_iff_eq, huv, ↓reduceIte]
        exact H1'.adj_active_left u w h
  }
  refine ⟨H', ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro u
      by_cases huv : u = v
      · subst huv; simp [H', v', hv]
      · have huv' : Fin.castAdd m u ≠ v' := fun h => huv (castAdd_inj h)
        simp only [H', beq_iff_eq, huv', ↓reduceIte, hact1 u, reduceStep, huv]
    · intro u w
      simp [H']
    · intro a
      have hav : Fin.natAdd n a ≠ v' := fun h => by
        have := congrArg Fin.val h; simp [v', Fin.castAdd, Fin.natAdd] at this; omega
      simp [H', hav, hanc1 a]
  · have hact_v' : H'.active v' = true := by simp [H']
    have hdeg_v' : deg H' v' ≤ 3 := by
      unfold deg
      rw [countFin_split_add]
      have hr : countFin (fun a : Fin m => H'.adj v' (Fin.natAdd n a)) = 0 := by
        apply countFin_eq_zero; intro a
        have hvlt : v'.val < n := v.isLt
        have han : ¬ ((Fin.natAdd n a).val < n) := Nat.not_lt.mpr (Nat.le_add_right n a.val)
        simp only [H', hvlt, han, ↓reduceDIte]
        exact h1_no_v (Fin.natAdd n a)
      have hl : countFin (fun u : Fin n => H'.adj v' (Fin.castAdd m u)) = deg H v := by
        unfold deg
        apply countFin_congr; intro u
        have hvlt : v'.val < n := v.isLt
        have hult : (Fin.castAdd m u).val < n := u.isLt
        simp only [H', hvlt, hult, ↓reduceDIte]
        rfl
      omega
    apply Mod2Reducible.step H' v' hact_v' hdeg_v'
    have hstep_eq : reduceStep H' v' = H1' := by
      have hact_eq : (reduceStep H' v').active = H1'.active := by
        funext u
        by_cases huv : u = v'
        · subst huv; simp [reduceStep, h1_inact_v]
        · simp [reduceStep, H', huv]
      have hadj_eq : (reduceStep H' v').adj = H1'.adj := by
        funext u w
        by_cases huv : u = v'
        · subst huv; simp [reduceStep, h1_no_v]
        · by_cases hwv : w = v'
          · subst hwv; simp [reduceStep, h1_no_v_r]
          · by_cases huw : u = w
            · subst huw; simp [reduceStep, H1'.loopless]
            · have huv_b : (u == v') = false := beq_false_of_ne huv
              have hwv_b : (w == v') = false := beq_false_of_ne hwv
              have huw_b : (u == w) = false := beq_false_of_ne huw
              simp only [reduceStep, huv_b, hwv_b, huw_b, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
              by_cases hu : u.val < n
              · by_cases hw : w.val < n
                · have hvlt : v'.val < n := v.isLt
                  simp only [H', hu, hw, hvlt, ↓reduceDIte]
                  let u0 : Fin n := ⟨u.val, hu⟩
                  let w0 : Fin n := ⟨w.val, hw⟩
                  have hu_eq : u = Fin.castAdd m u0 := Fin.ext rfl
                  have hw_eq : w = Fin.castAdd m w0 := Fin.ext rfl
                  have hu0ne : u0 ≠ v := fun h => huv (by rw [hu_eq, h])
                  have hw0ne : w0 ≠ v := fun h => hwv (by rw [hw_eq, h])
                  have hu0w0 : u0 ≠ w0 := fun h => huw (by rw [hu_eq, hw_eq, h])
                  have hu0ne_b : (u0 == v) = false := beq_false_of_ne hu0ne
                  have hw0ne_b : (w0 == v) = false := beq_false_of_ne hw0ne
                  have hu0w0_b : (u0 == w0) = false := beq_false_of_ne hu0w0
                  have hhadj := hadj1 u0 w0
                  rw [← hu_eq, ← hw_eq] at hhadj
                  rw [hhadj]
                  simp only [reduceStep, hu0ne_b, hw0ne_b, hu0w0_b, Bool.or_false,
                    Bool.false_eq_true, ↓reduceIte]
                  rfl
                · have hvlt : v'.val < n := v.isLt
                  have h1wv : H1'.adj w v' = false := h1_no_v_r w
                  simp [H', hu, hw, hvlt, h1wv]
              · have h1uv : H1'.adj u v' = false := h1_no_v_r u
                simp [H', hu, h1uv]
      cases hR : reduceStep H' v'
      cases H1'
      simp only [hR] at hact_eq hadj_eq
      subst hact_eq; subst hadj_eq; rfl
    rw [hstep_eq]
    exact hred1

/-- Toggle the 3 edges of the triangle `{a, b, c}` among active vertices in `H`. -/
def triangleToggle {n : Nat} (H : ActiveGraph n) (a b c : Fin n)
    (ha : H.active a = true) (hb : H.active b = true) (hc : H.active c = true) : ActiveGraph n where
  active := H.active
  adj u w :=
    if u == w then false
    else if (u == a || u == b || u == c) && (w == a || w == b || w == c) then !(H.adj u w)
    else H.adj u w
  symm u w := by
    by_cases huw : u = w
    · subst huw; simp
    · have hwu : w ≠ u := Ne.symm huw
      simp only [beq_iff_eq, huw, hwu, ↓reduceIte, H.symm u w, Bool.and_comm]
  loopless u := by simp
  adj_active_left u w h := by
    by_cases huw : u = w
    · simp [huw] at h
    · simp only [beq_iff_eq, huw, ↓reduceIte] at h
      split at h
      · rename_i htri
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at htri
        rcases htri.1 with (rfl | rfl) | rfl
        · exact ha
        · exact hb
        · exact hc
      · exact H.adj_active_left u w h

/-- Composition Lemma 2: toggling a triangle `{a, b, c}` of active vertices costs `1` degree-3 ancilla. -/
theorem activeAncillaUnlockable_of_triangleToggle {n m : Nat} {H : ActiveGraph n}
    (a b c : Fin n) (ha : H.active a = true) (hb : H.active b = true) (hc : H.active c = true)
    (hnext : ActiveAncillaUnlockable (triangleToggle H a b c ha hb hc) m) :
    ActiveAncillaUnlockable H (m + 1) := by
  obtain ⟨H1', ⟨hact1, hadj1, hanc1⟩, hred1⟩ := hnext
  let a' : Fin (n + m) := Fin.castAdd m a
  let b' : Fin (n + m) := Fin.castAdd m b
  let c' : Fin (n + m) := Fin.castAdd m c
  let inTri : Fin (n + m) → Bool := fun x => x == a' || x == b' || x == c'
  have hinTri_act : ∀ x : Fin (n + m), inTri x = true → H1'.active x = true := by
    intro x hx
    simp only [inTri, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with (rfl | rfl) | rfl
    · rw [hact1 a]; exact ha
    · rw [hact1 b]; exact hb
    · rw [hact1 c]; exact hc
  let H' : ActiveGraph (n + (m + 1)) := {
    active := fun u =>
      if hu : u.val < n + m then H1'.active ⟨u.val, hu⟩ else true
    adj := fun u w =>
      if hu : u.val < n + m then
        if hw : w.val < n + m then
          let u0 : Fin (n + m) := ⟨u.val, hu⟩
          let w0 : Fin (n + m) := ⟨w.val, hw⟩
          if u0 == w0 then false
          else if inTri u0 && inTri w0 then !(H1'.adj u0 w0)
          else H1'.adj u0 w0
        else inTri ⟨u.val, hu⟩
      else
        if hw : w.val < n + m then inTri ⟨w.val, hw⟩
        else false
    symm := fun u w => by
      by_cases hu : u.val < n + m <;> by_cases hw : w.val < n + m
      · simp only [hu, hw, ↓reduceDIte]
        by_cases hEq : (⟨u.val, hu⟩ : Fin (n + m)) = ⟨w.val, hw⟩
        · simp [hEq]
        · have hEq' : (⟨w.val, hw⟩ : Fin (n + m)) ≠ ⟨u.val, hu⟩ := Ne.symm hEq
          simp only [beq_iff_eq, hEq, hEq', ↓reduceIte, Bool.and_comm, H1'.symm]
      · simp [hu, hw]
      · simp [hu, hw]
      · simp [hu, hw]
    loopless := fun u => by
      by_cases hu : u.val < n + m <;> simp [hu]
    adj_active_left := fun u w h => by
      by_cases hu : u.val < n + m
      · by_cases hw : w.val < n + m
        · simp only [hu, hw, ↓reduceDIte] at h ⊢
          by_cases hEq : (⟨u.val, hu⟩ : Fin (n + m)) = ⟨w.val, hw⟩
          · simp [hEq] at h
          · simp only [beq_iff_eq, hEq, ↓reduceIte] at h
            split at h
            · rename_i htr
              exact hinTri_act _ (Bool.and_eq_true _ _ |>.mp htr).1
            · exact H1'.adj_active_left _ _ h
        · simp only [hu, hw, ↓reduceDIte] at h ⊢
          exact hinTri_act _ h
      · simp [hu]
  }
  refine ⟨H', ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro u
      have hu : (Fin.castAdd (m + 1) u).val < n + m := by simp [Fin.castAdd]; omega
      simp only [H', hu, ↓reduceDIte]
      exact hact1 u
    · intro u w
      have hu : (Fin.castAdd (m + 1) u).val < n + m := by simp [Fin.castAdd]; omega
      have hw : (Fin.castAdd (m + 1) w).val < n + m := by simp [Fin.castAdd]; omega
      simp only [H', hu, hw, ↓reduceDIte]
      have hcu : (⟨(Fin.castAdd (m + 1) u).val, hu⟩ : Fin (n + m)) = Fin.castAdd m u := rfl
      have hcw : (⟨(Fin.castAdd (m + 1) w).val, hw⟩ : Fin (n + m)) = Fin.castAdd m w := rfl
      rw [hcu, hcw]
      by_cases huw : u = w
      · subst huw; simp [H.loopless]
      · have huw' : Fin.castAdd m u ≠ Fin.castAdd m w := fun h => huw (castAdd_inj h)
        simp only [beq_iff_eq, huw', ↓reduceIte]
        rw [hadj1 u w]
        have hin_u : inTri (Fin.castAdd m u) = (u == a || u == b || u == c) := by
          have h1 : (Fin.castAdd m u == a') = (u == a) := by
            by_cases h : u = a
            · subst h; simp [a']
            · have h' : Fin.castAdd m u ≠ a' := fun heq => h (castAdd_inj heq)
              rw [beq_false_of_ne h, beq_false_of_ne h']
          have h2 : (Fin.castAdd m u == b') = (u == b) := by
            by_cases h : u = b
            · subst h; simp [b']
            · have h' : Fin.castAdd m u ≠ b' := fun heq => h (castAdd_inj heq)
              rw [beq_false_of_ne h, beq_false_of_ne h']
          have h3 : (Fin.castAdd m u == c') = (u == c) := by
            by_cases h : u = c
            · subst h; simp [c']
            · have h' : Fin.castAdd m u ≠ c' := fun heq => h (castAdd_inj heq)
              rw [beq_false_of_ne h, beq_false_of_ne h']
          simp only [inTri, h1, h2, h3]
        have hin_w : inTri (Fin.castAdd m w) = (w == a || w == b || w == c) := by
          have h1 : (Fin.castAdd m w == a') = (w == a) := by
            by_cases h : w = a
            · subst h; simp [a']
            · have h' : Fin.castAdd m w ≠ a' := fun heq => h (castAdd_inj heq)
              rw [beq_false_of_ne h, beq_false_of_ne h']
          have h2 : (Fin.castAdd m w == b') = (w == b) := by
            by_cases h : w = b
            · subst h; simp [b']
            · have h' : Fin.castAdd m w ≠ b' := fun heq => h (castAdd_inj heq)
              rw [beq_false_of_ne h, beq_false_of_ne h']
          have h3 : (Fin.castAdd m w == c') = (w == c) := by
            by_cases h : w = c
            · subst h; simp [c']
            · have h' : Fin.castAdd m w ≠ c' := fun heq => h (castAdd_inj heq)
              rw [beq_false_of_ne h, beq_false_of_ne h']
          simp only [inTri, h1, h2, h3]
        rw [hin_u, hin_w]
        simp only [triangleToggle, beq_iff_eq, huw, ↓reduceIte]
        cases ((u == a || u == b || u == c) && (w == a || w == b || w == c)) <;> simp
    · intro x
      by_cases hx : x.val < m
      · have hlt : (Fin.natAdd n x).val < n + m := by simp [Fin.natAdd]; omega
        simp only [H', hlt, ↓reduceDIte]
        exact hanc1 ⟨x.val, hx⟩
      · simp [H', hx]
  · let last : Fin (n + (m + 1)) := ⟨n + m, by omega⟩
    have hact_last : H'.active last = true := by
      have hlt : ¬ (last.val < n + m) := by simp [last]
      simp [H', hlt]
    have hdeg_last : deg H' last ≤ 3 := by
      unfold deg
      have hcast : n + (m + 1) = (n + m) + 1 := (Nat.add_assoc n m 1).symm
      have hsplit : countFin (fun w : Fin (n + (m + 1)) => H'.adj last w) =
          countFin (fun w : Fin ((n + m) + 1) => H'.adj ⟨n + m, by omega⟩ ⟨w.val, by omega⟩) := by
        cases hcast; rfl
      rw [hsplit, countFin_split_add]
      have hr : countFin (fun x : Fin 1 =>
          H'.adj ⟨n + m, by omega⟩ ⟨(Fin.natAdd (n + m) x).val, by omega⟩) = 0 := by
        apply countFin_eq_zero; intro x; simp [H']
      have hl : countFin (fun w : Fin (n + m) =>
          H'.adj ⟨n + m, by omega⟩ ⟨(Fin.castAdd 1 w).val, by omega⟩) ≤ 3 := by
        calc countFin (fun w : Fin (n + m) =>
                H'.adj ⟨n + m, by omega⟩ ⟨(Fin.castAdd 1 w).val, by omega⟩)
            = countFin (fun w : Fin (n + m) => (decide (w = a') || decide (w = b')) || decide (w = c')) := by
              apply countFin_congr; intro w
              simp only [H', Nat.lt_irrefl, ↓reduceDIte, castAdd_val, w.isLt, inTri]
              by_cases h1 : w = a' <;> by_cases h2 : w = b' <;> by_cases h3 : w = c' <;>
                simp [h1, h2, h3]
          _ ≤ countFin (fun w : Fin (n + m) => decide (w = a') || decide (w = b')) +
              countFin (fun w : Fin (n + m) => decide (w = c')) := countFin_or_le _ _
          _ ≤ (countFin (fun w : Fin (n + m) => decide (w = a')) +
              countFin (fun w : Fin (n + m) => decide (w = b'))) +
              countFin (fun w : Fin (n + m) => decide (w = c')) := Nat.add_le_add_right (countFin_or_le _ _) _
          _ = (1 + 1) + 1 := by rw [countFin_single, countFin_single, countFin_single]
          _ = 3 := rfl
      omega
    apply Mod2Reducible.step H' last hact_last hdeg_last
    have hcast : n + (m + 1) = (n + m) + 1 := (Nat.add_assoc n m 1).symm
    have hlift : Mod2Reducible (liftInactive H1') := mod2Reducible_liftInactive H1' hred1
    have heq : ∀ (A : ActiveGraph (n + (m + 1))) (B : ActiveGraph ((n + m) + 1)),
        (∀ u : Fin (n + (m + 1)), A.active u = B.active ⟨u.val, by omega⟩) →
        (∀ u v : Fin (n + (m + 1)), A.adj u v = B.adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) →
        Mod2Reducible B → Mod2Reducible A := by
      intro A B ha had hr
      cases hcast
      have hAB : A = B := by
        cases A; cases B; simp only at ha had
        congr 1
        · funext u; exact ha u
        · funext u v; exact had u v
      rw [hAB]; exact hr
    apply heq (reduceStep H' last) (liftInactive H1') _ _ hlift
    · intro u
      by_cases hu : u.val < n + m
      · have hne : u ≠ last := fun h => by have := congrArg Fin.val h; simp [last] at this; omega
        simp [reduceStep, liftInactive, H', hu, hne]
      · have hEq : u = last := Fin.ext (by simp [last]; omega)
        subst hEq; simp [reduceStep, liftInactive, last]
    · intro u w
      by_cases hu : u.val < n + m
      · by_cases hw : w.val < n + m
        · have hune : u ≠ last := fun h => by have := congrArg Fin.val h; simp [last] at this; omega
          have hwne : w ≠ last := fun h => by have := congrArg Fin.val h; simp [last] at this; omega
          by_cases huw : u = w
          · subst huw; simp [reduceStep, liftInactive, hu, hune, H1'.loopless]
          · have huw0 : (⟨u.val, hu⟩ : Fin (n + m)) ≠ ⟨w.val, hw⟩ :=
              fun h => huw (Fin.ext (congrArg (Fin.val (n := n + m)) h))
            have hune_b : (u == last) = false := beq_false_of_ne hune
            have hwne_b : (w == last) = false := beq_false_of_ne hwne
            have huw_b : (u == w) = false := beq_false_of_ne huw
            have huw0_b : ((⟨u.val, hu⟩ : Fin (n + m)) == ⟨w.val, hw⟩) = false := beq_false_of_ne huw0
            have hlt_last : ¬ (last.val < n + m) := by simp [last]
            simp only [reduceStep, liftInactive, H', hu, hw, hlt_last, ↓reduceDIte,
              hune_b, hwne_b, huw_b, huw0_b, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
            cases (inTri ⟨u.val, hu⟩ && inTri ⟨w.val, hw⟩) <;> simp
        · have hwEq : w = last := Fin.ext (by simp [last]; omega)
          subst hwEq; simp [reduceStep, liftInactive, hu, last]
      · have huEq : u = last := Fin.ext (by simp [last]; omega)
        subst huEq; simp [reduceStep, liftInactive, last]

/-! ## 3. Degree-Stripping Gadget & Theorem 1 (Treewidth–Ancilla Linear Bound) -/

/-- When `w₁, w₂` are distinct neighbors of `v` in `H`, `triangleToggle H v w₁ w₂` reduces `deg v` by `2`. -/
theorem deg_triangleToggle_strip {n : Nat} (H : ActiveGraph n) (v w₁ w₂ : Fin n)
    (hv : H.active v = true) (hw1 : H.active w₁ = true) (hw2 : H.active w₂ = true)
    (h1 : H.adj v w₁ = true) (h2 : H.adj v w₂ = true) (hne : w₁ ≠ w₂) :
    deg (triangleToggle H v w₁ w₂ hv hw1 hw2) v + 2 = deg H v := by
  have hv1 : v ≠ w₁ := fun h => by subst h; rw [H.loopless] at h1; cases h1
  have hv2 : v ≠ w₂ := fun h => by subst h; rw [H.loopless] at h2; cases h2
  unfold deg
  -- Split `countFin` at `w₁` and `w₂`
  let p1 : Fin n → Bool := fun u => (triangleToggle H v w₁ w₂ hv hw1 hw2).adj v u
  let p2 : Fin n → Bool := fun u => H.adj v u
  have hother : ∀ u : Fin n, u ≠ w₁ → u ≠ w₂ → p1 u = p2 u := by
    intro u hu1 hu2
    simp only [p1, p2, triangleToggle]
    by_cases huv : v = u
    · subst huv; simp [H.loopless]
    · have huv' : u ≠ v := Ne.symm huv
      have huv_b : (v == u) = false := beq_false_of_ne huv
      have hu0_b : (u == v) = false := beq_false_of_ne huv'
      have hu1_b : (u == w₁) = false := beq_false_of_ne hu1
      have hu2_b : (u == w₂) = false := beq_false_of_ne hu2
      simp [huv_b, hu0_b, hu1_b, hu2_b]
  have hp1_w1 : p1 w₁ = false := by
    simp [p1, triangleToggle, hv1, h1]
  have hp1_w2 : p1 w₂ = false := by
    simp [p1, triangleToggle, hv2, h2]
  -- Intermediate predicate `q` matching `p2` except `q w₁ = false`
  let q : Fin n → Bool := fun u => if u == w₁ then false else p2 u
  have hstep1 := countFin_upd q p2 w₁ (fun u hu1 => by simp [q, hu1])
  have hq1 : q w₁ = false := by simp [q]
  have hp2_1 : p2 w₁ = true := h1
  rw [hq1, hp2_1] at hstep1
  simp at hstep1
  have hstep2 := countFin_upd p1 q w₂ (fun u hu2 => by
    by_cases hu1 : u = w₁
    · subst hu1; simp [q, hp1_w1]
    · simp [q, hu1, hother u hu1 hu2])
  have hq2 : q w₂ = true := by simp [q, Ne.symm hne, p2, h2]
  rw [hq2, hp1_w2] at hstep2
  simp at hstep2
  change countFin p1 + 2 = countFin p2
  omega

/-- Generalized subgraph relation relative to a vertex `v` about to be eliminated:
    `H` agrees with `F` on active set, edges incident to `v` are in `F`, and edges not
    incident to `v` are in `chordalStep F v`. -/
def SubChordalAt {n : Nat} (H F : ActiveGraph n) (v : Fin n) : Prop :=
  (∀ u, H.active u = F.active u) ∧
  (∀ w, H.adj v w = true → F.adj v w = true) ∧
  (∀ u w, u ≠ v → w ≠ v → H.adj u w = true → (chordalStep F v).adj u w = true)

theorem subChordalAt_of_activeSubgraph {n : Nat} {H F : ActiveGraph n} (v : Fin n)
    (hsub : ActiveSubgraph H F) : SubChordalAt H F v := by
  refine ⟨hsub.1, fun w hw => hsub.2 v w hw, fun u w huv hwv hadj => ?_⟩
  have hne : u ≠ w := fun h => by subst h; rw [H.loopless] at hadj; cases hadj
  simp [chordalStep, huv, hwv, hne, hsub.2 u w hadj]

theorem reduceStep_sub_chordalStep_of_subChordalAt {n : Nat} {H F : ActiveGraph n} {v : Fin n}
    (hsub : SubChordalAt H F v) :
    ActiveSubgraph (reduceStep H v) (chordalStep F v) := by
  constructor
  · intro u
    by_cases huv : u = v
    · simp [reduceStep, chordalStep, huv]
    · simp [reduceStep, chordalStep, huv, hsub.1 u]
  · intro u w hadj
    by_cases huv : u = v
    · simp [reduceStep, huv] at hadj
    · by_cases hwv : w = v
      · simp [reduceStep, hwv] at hadj
      · by_cases huw : u = w
        · simp [reduceStep, huw] at hadj
        · have huv_b : (u == v) = false := beq_false_of_ne huv
          have hwv_b : (w == v) = false := beq_false_of_ne hwv
          have huw_b : (u == w) = false := beq_false_of_ne huw
          simp only [reduceStep, huv_b, hwv_b, huw_b, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte] at hadj
          split at hadj
          · rename_i hnbr
            simp only [Bool.and_eq_true] at hnbr
            have h1 : F.adj u v = true := F.symm v u ▸ hsub.2.1 u (H.symm u v ▸ hnbr.1)
            have h2 : F.adj w v = true := F.symm v w ▸ hsub.2.1 w (H.symm w v ▸ hnbr.2)
            simp [chordalStep, huv, hwv, huw, h1, h2]
          · exact hsub.2.2 u w huv hwv hadj

/-- Core Degree-Stripping Lemma: given `SubChordalAt H F v` and `deg H v ≤ 3 + 2 * t`,
    eliminating `v` via `t` triangle-stripping ancillas lands in some `H' ⊆ chordalStep F v`,
    so if every `H' ⊆ chordalStep F v` is `m`-ancilla unlockable, then `H` is `(m + t)`-unlockable. -/
theorem strip_vertex_unlockable {n m : Nat} (F : ActiveGraph n) (v : Fin n)
    (hvF : F.active v = true)
    (hrec : ∀ H' : ActiveGraph n, ActiveSubgraph H' (chordalStep F v) → ActiveAncillaUnlockable H' m) :
    ∀ (t : Nat) (H : ActiveGraph n),
      SubChordalAt H F v →
      deg H v ≤ 3 + 2 * t →
      ActiveAncillaUnlockable H (m + t) := by
  intro t
  induction t with
  | zero =>
    intro H hsub hdeg
    have hvH : H.active v = true := (hsub.1 v).trans hvF
    have hdeg3 : deg H v ≤ 3 := by omega
    exact activeAncillaUnlockable_of_step v hvH hdeg3
      (hrec (reduceStep H v) (reduceStep_sub_chordalStep_of_subChordalAt hsub))
  | succ t' ih =>
    intro H hsub hdeg
    by_cases hle3 : deg H v ≤ 3
    · have hvH : H.active v = true := (hsub.1 v).trans hvF
      have h0 : ActiveAncillaUnlockable H m :=
        activeAncillaUnlockable_of_step v hvH hle3
          (hrec (reduceStep H v) (reduceStep_sub_chordalStep_of_subChordalAt hsub))
      exact activeAncillaUnlockable_mono (by omega) h0
    · have hge4 : 4 ≤ deg H v := by omega
      have hpos : 0 < countFin (fun u => H.adj v u) := by unfold deg at hge4; omega
      obtain ⟨w₁, hw1_adj⟩ := (countFin_pos_iff _).mp hpos
      have hge2 : 2 ≤ countFin (fun u => H.adj v u) := by unfold deg at hge4; omega
      obtain ⟨w₂, hw2_ne, hw2_adj⟩ := countFin_ge_two_exists_other (fun u => H.adj v u) w₁ hge2
      have hvH : H.active v = true := (hsub.1 v).trans hvF
      have hw1_act : H.active w₁ = true := H.adj_active_right v w₁ hw1_adj
      have hw2_act : H.active w₂ = true := H.adj_active_right v w₂ hw2_adj
      let H1 := triangleToggle H v w₁ w₂ hvH hw1_act hw2_act
      have hdeg1 : deg H1 v + 2 = deg H v :=
        deg_triangleToggle_strip H v w₁ w₂ hvH hw1_act hw2_act hw1_adj hw2_adj (Ne.symm hw2_ne)
      have hsub1 : SubChordalAt H1 F v := by
        refine ⟨hsub.1, ?_, ?_⟩
        · intro w hadj
          have hne : v ≠ w := fun h => by subst h; rw [H1.loopless] at hadj; cases hadj
          simp only [H1, triangleToggle, beq_iff_eq, hne, ↓reduceIte] at hadj
          split at hadj
          · rename_i htr
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at htr
            rcases htr.2 with (rfl | rfl) | rfl
            · exact absurd rfl hne
            · rw [hw1_adj] at hadj; cases hadj
            · rw [hw2_adj] at hadj; cases hadj
          · exact hsub.2.1 w hadj
        · intro u w huv hwv hadj
          have hne : u ≠ w := fun h => by subst h; rw [H1.loopless] at hadj; cases hadj
          simp only [H1, triangleToggle, beq_iff_eq, hne, ↓reduceIte] at hadj
          split at hadj
          · rename_i htr
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at htr
            have hF1 : F.adj w₁ v = true := F.symm v w₁ ▸ hsub.2.1 w₁ hw1_adj
            have hF2 : F.adj w₂ v = true := F.symm v w₂ ▸ hsub.2.1 w₂ hw2_adj
            rcases htr.1 with (rfl | rfl) | rfl
            · exact absurd rfl huv
            · rcases htr.2 with (rfl | rfl) | rfl
              · exact absurd rfl hwv
              · exact absurd rfl hne
              · simp [chordalStep, huv, hwv, hne, hF1, hF2]
            · rcases htr.2 with (rfl | rfl) | rfl
              · exact absurd rfl hwv
              · simp [chordalStep, huv, hwv, hne, hF1, hF2]
              · exact absurd rfl hne
          · exact hsub.2.2 u w huv hwv hadj
      have hih : ActiveAncillaUnlockable H1 (m + t') := ih H1 hsub1 (by omega)
      exact activeAncillaUnlockable_of_triangleToggle v w₁ w₂ hvH hw1_act hw2_act hih

/-- Theorem 1 (Active-Graph Treewidth–Ancilla Linear Upper Bound):
    If `ElimWidthAtMost F k` (`k ≥ 3`) and `H ⊆ F`, then `H` is unlockable with
    `((k - 2) / 2) * (activeCount F - 4)` ancillas. -/
theorem elimWidth_activeAncillaUnlockable {n k : Nat} {F : ActiveGraph n}
    (helim : ElimWidthAtMost k F) :
    ∀ (H : ActiveGraph n), ActiveSubgraph H F →
      ActiveAncillaUnlockable H (((k - 2) / 2) * (activeCount F - 4)) := by
  induction helim with
  | empty F hemp =>
    intro H hsub
    have hred : Mod2Reducible H := Mod2Reducible.empty H (fun v => (hsub.1 v).trans (hemp v))
    exact activeAncillaUnlockable_mono (Nat.zero_le _) (activeAncillaUnlockable_of_mod2Reducible hred)
  | step F v hv hdeg helim_next ih =>
    intro H hsub
    have hcnt : activeCount (chordalStep F v) + 1 = activeCount F := activeCount_chordalStep F v hv
    have hdeg_cnt : deg F v + 1 ≤ activeCount F := deg_le_activeCount_sub_one F v hv
    by_cases hle4 : activeCount F ≤ 4
    · -- Only ≤ 4 active vertices remain: `deg H v ≤ deg F v ≤ 3`, so 0 ancillas needed at this step!
      have hdeg3 : deg H v ≤ 3 := by
        have := deg_le_of_activeSubgraph hsub v
        omega
      have hvH : H.active v = true := (hsub.1 v).trans hv
      have hzero : activeCount F - 4 = 0 := by omega
      have hzero_next : activeCount (chordalStep F v) - 4 = 0 := by omega
      have hnext := ih (reduceStep H v) (mod2_dominated_by_chordal v hsub)
      rw [hzero_next] at hnext
      rw [hzero]
      exact activeAncillaUnlockable_of_step v hvH hdeg3 hnext
    · -- `activeCount F ≥ 5`, so `activeCount F - 4 = (activeCount (chordalStep F v) - 4) + 1`
      have hsub_eq : activeCount F - 4 = (activeCount (chordalStep F v) - 4) + 1 := by omega
      have hmul_eq : ((k - 2) / 2) * (activeCount F - 4) =
          ((k - 2) / 2) * (activeCount (chordalStep F v) - 4) + ((k - 2) / 2) := by
        rw [hsub_eq, Nat.mul_add, Nat.mul_one]
      rw [hmul_eq]
      have hdegH : deg H v ≤ 3 + 2 * ((k - 2) / 2) := by
        have h1 : deg H v ≤ k := Nat.le_trans (deg_le_of_activeSubgraph hsub v) hdeg
        omega
      exact strip_vertex_unlockable F v hv ih ((k - 2) / 2) H
        (subChordalAt_of_activeSubgraph v hsub) hdegH

/-- Theorem 1 (Simple-Graph Form): Every `n`-vertex simple graph `G` with chordal elimination width
    `≤ k` satisfies `AncillaUnlockable G (((k - 2) / 2) * (n - 4))`. -/
theorem elimWidth_ancillaUnlockable {n k : Nat} (G : SimpleGraph n)
    (helim : ElimWidthAtMost k G.toActive) :
    AncillaUnlockable G (((k - 2) / 2) * (n - 4)) := by
  have h := elimWidth_activeAncillaUnlockable helim G.toActive (activeSubgraph_refl G.toActive)
  have hcnt : activeCount G.toActive = n := countFin_all_true n
  rw [hcnt] at h
  exact ancillaUnlockable_of_active h

/-! ## 4. Universal Quadratic Bound `⌊(n - 3)² / 4⌋` & Complete Graphs -/

/-- The complete active graph on the same active vertex set as `H`. -/
def completeActive {n : Nat} (H : ActiveGraph n) : ActiveGraph n where
  active := H.active
  adj u w := H.active u && H.active w && !(u == w)
  symm u w := by
    by_cases huw : u = w
    · subst huw; simp
    · have hwu : w ≠ u := Ne.symm huw
      have h1 : (u == w) = false := beq_false_of_ne huw
      have h2 : (w == u) = false := beq_false_of_ne hwu
      simp [h1, h2, Bool.and_comm]
  loopless u := by simp
  adj_active_left u w h := by
    simp only [Bool.and_eq_true] at h
    exact h.1.1

theorem activeSubgraph_completeActive {n : Nat} (H : ActiveGraph n) :
    ActiveSubgraph H (completeActive H) := by
  refine ⟨fun _ => rfl, fun u w hadj => ?_⟩
  have hne : u ≠ w := fun h => by subst h; rw [H.loopless] at hadj; cases hadj
  have hne_b : (u == w) = false := beq_false_of_ne hne
  simp [completeActive, H.adj_active_left u w hadj, H.adj_active_right u w hadj, hne_b]

theorem chordalStep_completeActive {n : Nat} (H : ActiveGraph n) (v : Fin n) :
    ActiveSubgraph (chordalStep (completeActive H) v)
      (completeActive (chordalStep (completeActive H) v)) :=
  activeSubgraph_completeActive _

/-- Universal Quadratic Ancilla Upper Bound for every `ActiveGraph n`:
    `ActiveAncillaUnlockable H ((activeCount H - 3) * (activeCount H - 3) / 4)`. -/
theorem universal_quad_activeAncillaUnlockable {n : Nat} :
    ∀ (r : Nat) (H : ActiveGraph n), activeCount H = r →
      ActiveAncillaUnlockable H ((r - 3) * (r - 3) / 4) := by
  intro r
  induction r with
  | zero =>
    intro H hr
    have hemp : ∀ v, H.active v = false := (countFin_eq_zero_iff H.active).mp hr
    exact activeAncillaUnlockable_of_mod2Reducible (Mod2Reducible.empty H hemp)
  | succ r' ih =>
    intro H hr
    have hpos : 0 < countFin H.active := by unfold activeCount at hr; omega
    obtain ⟨v, hv⟩ := (countFin_pos_iff H.active).mp hpos
    have hdeg_le : deg H v ≤ r' := by
      have := deg_le_activeCount_sub_one H v hv
      omega
    by_cases hr4 : r' + 1 ≤ 4
    · have hdeg3 : deg H v ≤ 3 := by omega
      have hcnt : activeCount (reduceStep H v) = r' := by
        have := activeCount_reduceStep H v hv; omega
      have hnext := ih (reduceStep H v) hcnt
      have hz1 : (r' + 1 - 3) * (r' + 1 - 3) / 4 = 0 := by
        have h0 : r' + 1 - 3 ≤ 1 := by omega
        have h1 : (r' + 1 - 3) * (r' + 1 - 3) ≤ 1 := by
          cases h : (r' + 1 - 3) <;> simp_all
        omega
      have hz2 : (r' - 3) * (r' - 3) / 4 = 0 := by
        have h0 : r' - 3 = 0 := by omega
        simp [h0]
      rw [hz2] at hnext
      rw [hz1]
      exact activeAncillaUnlockable_of_step v hv hdeg3 hnext
    · -- `r' ≥ 4`: strip `v` with `(r' - 2) / 2` ancillas!
      have hquad_aux : ∀ a : Nat, (a + 1) * (a + 1) / 4 = a * a / 4 + (a + 1) / 2 := by
        intro a
        have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · obtain ⟨q, hq⟩ : ∃ q, a = 2 * q := ⟨a / 2, by omega⟩
          subst hq
          have h1 : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by grind
          have h2 : (2 * q) * (2 * q) = 4 * (q * q) := by grind
          omega
        · obtain ⟨q, hq⟩ : ∃ q, a = 2 * q + 1 := ⟨a / 2, by omega⟩
          subst hq
          have h1 : (2 * q + 1 + 1) * (2 * q + 1 + 1) = 4 * ((q + 1) * (q + 1)) := by grind
          have h2 : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by grind
          have h3 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by grind
          omega
      have hquad : (r' + 1 - 3) * (r' + 1 - 3) / 4 =
          (r' - 3) * (r' - 3) / 4 + (r' - 2) / 2 := by
        have h1 : r' + 1 - 3 = (r' - 3) + 1 := by omega
        have h2 : r' - 2 = (r' - 3) + 1 := by omega
        rw [h1, h2]
        exact hquad_aux (r' - 3)
      rw [hquad]
      let F := completeActive H
      have hvF : F.active v = true := hv
      have hrec : ∀ H' : ActiveGraph n, ActiveSubgraph H' (chordalStep F v) →
          ActiveAncillaUnlockable H' ((r' - 3) * (r' - 3) / 4) := by
        intro H' hsub'
        have hcnt' : activeCount H' = r' := by
          have h1 : activeCount H' = activeCount (chordalStep F v) :=
            countFin_congr H'.active (chordalStep F v).active hsub'.1
          have h2 : activeCount (chordalStep F v) + 1 = activeCount F :=
            activeCount_chordalStep F v hvF
          have h3 : activeCount F = activeCount H := rfl
          omega
        exact ih H' hcnt'
      exact strip_vertex_unlockable F v hvF hrec ((r' - 2) / 2) H
        (subChordalAt_of_activeSubgraph v (activeSubgraph_completeActive H)) (by omega)

/-- Universal Quadratic Upper Bound (Simple-Graph Form): every `n`-vertex simple graph `G`
    satisfies `AncillaUnlockable G ((n - 3) * (n - 3) / 4)`, halving the `|E(G)|` bound. -/
theorem universal_quad_ancilla_bound {n : Nat} (G : SimpleGraph n) :
    AncillaUnlockable G ((n - 3) * (n - 3) / 4) :=
  ancillaUnlockable_of_active
    (universal_quad_activeAncillaUnlockable n G.toActive (countFin_all_true n))

/-! ## 5. Local Complementation, Edge Pivoting, and Rank-Width 1 Quadratic Separation -/

/-- Local complementation `τ_v(G)`: toggle all edges between distinct neighbors of `v`. -/
def localComp {n : Nat} (G : SimpleGraph n) (v : Fin n) : SimpleGraph n where
  adj u w :=
    if u == w then false
    else if G.adj u v && G.adj w v then !(G.adj u w)
    else G.adj u w
  symm u w := by
    by_cases huw : u = w
    · subst huw; simp
    · have hwu : w ≠ u := Ne.symm huw
      have h1 : (u == w) = false := beq_false_of_ne huw
      have h2 : (w == u) = false := beq_false_of_ne hwu
      simp [h1, h2, Bool.and_comm, G.symm u w]
  loopless u := by simp

/-- Edge pivot `G ∧ (u, v) = τ_u(τ_v(τ_u(G)))` (3 local complementations; preserves rank-width & LC class). -/
def edgePivot {n : Nat} (G : SimpleGraph n) (u v : Fin n) : SimpleGraph n :=
  localComp (localComp (localComp G u) v) u

/-- Star graph `S_n = K_{1, n-1}` on `Fin n` with center `0`. -/
def starGraph (n : Nat) : SimpleGraph n where
  adj u v := (u.val == 0 && v.val != 0) || (v.val == 0 && u.val != 0)
  symm u v := Bool.or_comm _ _
  loopless v := by simp [bne]

/-- Complete graph `K_n` on `Fin n`. -/
def completeGraph (n : Nat) : SimpleGraph n where
  adj u v := u != v
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u == v) = false := beq_false_of_ne h
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      simp [bne, h1, h2]
  loopless v := by simp

/-- Single local complementation at the center of `S_n` produces `K_n` identically. -/
theorem star_localComp_complete (n : Nat) (hn : 0 < n) :
    localComp (starGraph n) ⟨0, hn⟩ = completeGraph n := by
  have hadj : (localComp (starGraph n) ⟨0, hn⟩).adj = (completeGraph n).adj := by
    funext u w
    by_cases huw : u = w
    · subst huw; simp [localComp, completeGraph]
    · have hne_b : (u == w) = false := beq_false_of_ne huw
      have hne_bne : (u != w) = true := by simp [bne, hne_b]
      simp only [localComp, completeGraph, hne_b, Bool.false_eq_true, ↓reduceIte, hne_bne]
      by_cases hu0 : u.val = 0
      · have hw0 : w.val ≠ 0 := fun h => huw (Fin.ext (hu0.trans h.symm))
        have hw0_b : (w.val == 0) = false := beq_false_of_ne hw0
        simp [starGraph, hu0, hw0_b, bne]
      · have hu0_b : (u.val == 0) = false := beq_false_of_ne hu0
        by_cases hw0 : w.val = 0
        · simp [starGraph, hu0_b, hw0, bne]
        · have hw0_b : (w.val == 0) = false := beq_false_of_ne hw0
          simp [starGraph, hu0_b, hw0_b, bne]
  cases hL : localComp (starGraph n) ⟨0, hn⟩
  cases hR : completeGraph n
  simp only [hL, hR] at hadj
  subst hadj; rfl

/-- `starGraph n` is `mod2-YD`-reducible (`u(S_n) = 0`), since every leaf has degree `≤ 1`. -/
theorem starGraph_mod2Reducible (n : Nat) : Mod2Reducible (starGraph n).toActive := by
  -- Eliminate all active vertices with `v.val ≠ 0` (each has degree `≤ 1`), then vertex `0` (degree `0`)
  have haux : ∀ (r : Nat) (H : ActiveGraph n),
      activeCount H = r →
      (∀ u w, H.adj u w = true → u.val = 0 ∨ w.val = 0) →
      Mod2Reducible H := by
    intro r
    induction r with
    | zero =>
      intro H hr _
      exact Mod2Reducible.empty H ((countFin_eq_zero_iff H.active).mp hr)
    | succ r' ih =>
      intro H hr hstar
      by_cases hex : ∃ v : Fin n, H.active v = true ∧ v.val ≠ 0
      · obtain ⟨v, hv, hv0⟩ := hex
        have hdeg1 : deg H v ≤ 1 := by
          unfold deg
          calc countFin (fun u => H.adj v u)
              ≤ countFin (fun u : Fin n => decide (u = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt⟩)) := by
                apply countFin_mono; intro u hu
                rcases hstar v u hu with hvz | huz
                · exact absurd hvz hv0
                · simp [Fin.ext_iff, huz]
            _ = 1 := countFin_single _
        apply Mod2Reducible.step H v hv (by omega)
        apply ih (reduceStep H v) (by have := activeCount_reduceStep H v hv; omega)
        intro u w hadj
        by_cases huv : u = v
        · simp [reduceStep, huv] at hadj
        · by_cases hwv : w = v
          · simp [reduceStep, hwv] at hadj
          · by_cases huw : u = w
            · simp [reduceStep, huw] at hadj
            · have huv_b : (u == v) = false := beq_false_of_ne huv
              have hwv_b : (w == v) = false := beq_false_of_ne hwv
              have huw_b : (u == w) = false := beq_false_of_ne huw
              simp only [reduceStep, huv_b, hwv_b, huw_b, Bool.or_false,
                Bool.false_eq_true, ↓reduceIte] at hadj
              split at hadj
              · rename_i hnbr
                simp only [Bool.and_eq_true] at hnbr
                rcases hstar u v hnbr.1 with hu0 | hvz
                · exact Or.inl hu0
                · exact absurd hvz hv0
              · exact hstar u w hadj
      · have hpos : 0 < countFin H.active := by unfold activeCount at hr; omega
        obtain ⟨v, hv⟩ := (countFin_pos_iff H.active).mp hpos
        have hdeg0 : deg H v = 0 := by
          apply countFin_eq_zero; intro u
          cases hu : H.adj v u
          · rfl
          · exfalso
            have huact : H.active u = true := H.adj_active_right v u hu
            have hv0 : v.val = 0 := by
              by_cases h : v.val = 0
              · exact h
              · exact absurd ⟨v, hv, h⟩ hex
            have hu0 : u.val = 0 := by
              by_cases h : u.val = 0
              · exact h
              · exact absurd ⟨u, huact, h⟩ hex
            have hvu : v = u := Fin.ext (hv0.trans hu0.symm)
            subst hvu; rw [H.loopless] at hu; cases hu
        apply Mod2Reducible.step H v hv (by omega)
        apply ih (reduceStep H v) (by have := activeCount_reduceStep H v hv; omega)
        intro u w hadj
        by_cases huv : u = v
        · simp [reduceStep, huv] at hadj
        · by_cases hwv : w = v
          · simp [reduceStep, hwv] at hadj
          · by_cases huw : u = w
            · simp [reduceStep, huw] at hadj
            · have huv_b : (u == v) = false := beq_false_of_ne huv
              have hwv_b : (w == v) = false := beq_false_of_ne hwv
              have huw_b : (u == w) = false := beq_false_of_ne huw
              simp only [reduceStep, huv_b, hwv_b, huw_b, Bool.or_false,
                Bool.false_eq_true, ↓reduceIte] at hadj
              split at hadj
              · rename_i hnbr
                simp only [Bool.and_eq_true] at hnbr
                have hcontra : 0 < deg H v := (countFin_pos_iff _).mpr ⟨u, H.symm u v ▸ hnbr.1⟩
                omega
              · exact hstar u w hadj
  apply haux n (starGraph n).toActive (countFin_all_true n)
  intro u w h
  simp only [SimpleGraph.toActive_adj, starGraph, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨hu0, _⟩ | ⟨hw0, _⟩
  · exact Or.inl hu0
  · exact Or.inr hw0

/-- Lower bound for `K_n`: `n * (n - 1) ≤ 12 * n + 6 * k` (from `edge_potential_lower_bound`). -/
theorem completeGraph_ancilla_lower (n k : Nat)
    (h : AncillaUnlockable (completeGraph n) k) :
    n * (n - 1) ≤ 12 * n + 6 * k := by
  have hedge := edge_potential_lower_bound (completeGraph n) h
  have h2m := two_mul_numEdges (completeGraph n)
  have hdir : dirEdges (completeGraph n) = n * (n - 1) := by
    unfold dirEdges
    have hrow : ∀ u : Fin n, countFin (fun w : Fin n => (completeGraph n).adj u w) = n - 1 := by
      intro u
      have hsp := countFin_split (fun _ : Fin n => true) (fun w => decide (w = u))
      rw [countFin_all_true] at hsp
      have h1 : countFin (fun w : Fin n => true && decide (w = u)) = 1 := by
        simpa using countFin_single u
      have h2 : countFin (fun w : Fin n => (completeGraph n).adj u w) =
          countFin (fun w : Fin n => true && !decide (w = u)) := by
        apply countFin_congr; intro w
        by_cases hwu : w = u
        · subst hwu; simp [completeGraph]
        · simp [completeGraph, Ne.symm hwu, hwu]
      omega
    have hsum : sumFin (fun u : Fin n => countFin (fun w : Fin n => (completeGraph n).adj u w)) =
        sumFin (fun _ : Fin n => n - 1) := sumFin_congr _ _ hrow
    rw [hsum]
    have hconst : ∀ (m c : Nat), sumFin (fun _ : Fin m => c) = m * c := by
      intro m c
      have h1 := sumFin_if_const (fun _ : Fin m => true) c
      rw [countFin_all_true] at h1
      simpa using h1
    exact hconst n (n - 1)
  omega

/-- Upper bound for `K_n`: `AncillaUnlockable (completeGraph n) ((n - 3) * (n - 3) / 4)`. -/
theorem completeGraph_ancilla_upper (n : Nat) :
    AncillaUnlockable (completeGraph n) ((n - 3) * (n - 3) / 4) :=
  universal_quad_ancilla_bound (completeGraph n)

/-! ## 6. Double Star, Edge Pivot to `K_{m,m}`, and Exact `1/2 m²` Asymptotic Constant -/

/-- Double star tree `T_{m,m}` on `2 * m` vertices: center `0` attached to `1..m-1` and `m`;
    center `m` attached to `m+1..2m-1` and `0`. -/
def doubleStar (m : Nat) : SimpleGraph (2 * m) where
  adj u v :=
    ((u.val == 0 && v.val == m) || (v.val == 0 && u.val == m)) ||
    ((u.val == 0 && 0 < v.val && v.val < m) || (v.val == 0 && 0 < u.val && u.val < m)) ||
    ((u.val == m && m < v.val) || (v.val == m && m < u.val))
  symm u v := by
    rw [Bool.or_comm (u.val == 0 && v.val == m),
        Bool.or_comm (u.val == 0 && 0 < v.val && v.val < m),
        Bool.or_comm (u.val == m && m < v.val)]
  loopless v := by
    by_cases h1 : v.val = 0
    · have hm : m ≠ 0 := by have := v.isLt; omega
      have h0m : (0 == m) = false := beq_false_of_ne (Ne.symm hm)
      simp [h1, h0m]
    · have h1b : (v.val == 0) = false := beq_false_of_ne h1
      by_cases h2 : v.val = m
      · simp [h1b, h2]; omega
      · have h2b : (v.val == m) = false := beq_false_of_ne h2
        simp [h1b, h2b]

/-- Complete bipartite graph `K_{m,m}` on `2 * m` vertices (`A = {0..m-1}`, `B = {m..2m-1}`). -/
def completeBipartite (m : Nat) : SimpleGraph (2 * m) where
  adj u v := (decide (u.val < m) && decide (m ≤ v.val)) || (decide (m ≤ u.val) && decide (v.val < m))
  symm u v := by
    by_cases hu : u.val < m <;> by_cases hv : v.val < m <;>
    by_cases hu' : m ≤ u.val <;> by_cases hv' : m ≤ v.val <;>
    simp [hu, hv, hu', hv'] <;> omega
  loopless v := by
    by_cases hv : v.val < m
    · have hv' : ¬ (m ≤ v.val) := by omega
      simp [hv, hv']
    · have hv' : m ≤ v.val := by omega
      simp [hv, hv']

/-- Single edge pivot on `(0, m)` turns the tree `doubleStar m` into `K_{m,m}` identically! -/
theorem doubleStar_pivot_completeBipartite (m : Nat) (hm : 0 < m) :
    edgePivot (doubleStar m) ⟨0, by omega⟩ ⟨m, by omega⟩ = completeBipartite m := by
  let v0 : Fin (2 * m) := ⟨0, by omega⟩
  let vm : Fin (2 * m) := ⟨m, by omega⟩
  -- Characterize each of the 3 local complementations explicitly (instant, 0 heartbeat blowup!):
  -- Step 1: `g1 = localComp (doubleStar m) v0`: `N(v0) = {1..m}` becomes a clique!
  let g1 := localComp (doubleStar m) v0
  have hg1 : ∀ u w : Fin (2 * m), g1.adj u w =
      (if u == w then false
       else ((u.val ≤ m && w.val ≤ m) || (u.val == m && m < w.val) || (w.val == m && m < u.val))) := by
    intro u w
    by_cases huw : u = w
    · subst huw; simp [g1, localComp]
    · have hne_b : (u == w) = false := beq_false_of_ne huw
      have h1 : u.val = 0 ∨ (0 < u.val ∧ u.val < m) ∨ u.val = m ∨ m < u.val := by omega
      have h2 : w.val = 0 ∨ (0 < w.val ∧ w.val < m) ∨ w.val = m ∨ m < w.val := by omega
      have h0m : (0 == m) = false := beq_false_of_ne (by omega)
      have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
      simp only [g1, localComp, hne_b, Bool.false_eq_true, ↓reduceIte]
      rcases h1 with hu0 | ⟨hu1, hu2⟩ | hum | hug <;>
      rcases h2 with hw0 | ⟨hw1, hw2⟩ | hwm | hwg
      · exact absurd (Fin.ext (hu0.trans hw0.symm)) huw
      · simp [doubleStar, v0, hu0, hw1, hw2, show (w.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (w.val == m) = false by simp [beq_eq_false_iff_ne]; omega, h0m, show w.val ≤ m by omega]
      · simp [doubleStar, v0, hu0, hwm, h0m, hm0]
      · simp [doubleStar, v0, hu0, hwg, show (w.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (w.val == m) = false by simp [beq_eq_false_iff_ne]; omega, h0m,
              show ¬ (w.val ≤ m) by omega, show ¬ (w.val < m) by omega]
      · simp [doubleStar, v0, hw0, hu1, hu2, show (u.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (u.val == m) = false by simp [beq_eq_false_iff_ne]; omega, h0m, show u.val ≤ m by omega]
      · simp [doubleStar, v0, hu1, hu2, hw1, hw2,
              show (u.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (w.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (u.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              show (w.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              show u.val ≤ m by omega, show w.val ≤ m by omega]
      · simp [doubleStar, v0, hu1, hu2, hwm,
              show (u.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (u.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              hm0, h0m, show u.val ≤ m by omega, show ¬ (m < u.val) by omega]
      · simp [doubleStar, v0, hu1, hu2, hwg,
              show (u.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (w.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (u.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              show (w.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              show ¬ (w.val ≤ m) by omega, show ¬ (w.val < m) by omega,
              show ¬ (m < u.val) by omega]; omega
      · simp [doubleStar, v0, hum, hw0, h0m, hm0]
      · simp [doubleStar, v0, hum, hw1, hw2,
              show (w.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (w.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              hm0, h0m, show w.val ≤ m by omega, show ¬ (m < w.val) by omega]
      · exact absurd (Fin.ext (hum.trans hwm.symm)) huw
      · simp [doubleStar, v0, hum, hwg, hm0, h0m,
              show (w.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (w.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              show ¬ (w.val ≤ m) by omega, show ¬ (w.val < m) by omega]
      · simp [doubleStar, v0, hug, hw0,
              show (u.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (u.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              h0m, show ¬ (u.val ≤ m) by omega, show ¬ (u.val < m) by omega]
      · simp [doubleStar, v0, hug, hw1, hw2,
              show (u.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (w.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (u.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              show (w.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              show ¬ (u.val ≤ m) by omega, show ¬ (u.val < m) by omega,
              show ¬ (m < w.val) by omega]; omega
      · simp [doubleStar, v0, hug, hwm, hm0, h0m,
              show (u.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (u.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              show ¬ (u.val ≤ m) by omega, show ¬ (u.val < m) by omega]
      · simp [doubleStar, v0, hug, hwg,
              show (u.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (w.val == 0) = false by simp [beq_eq_false_iff_ne]; omega,
              show (u.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              show (w.val == m) = false by simp [beq_eq_false_iff_ne]; omega,
              show ¬ (u.val ≤ m) by omega, show ¬ (w.val ≤ m) by omega,
              show ¬ (u.val < m) by omega, show ¬ (w.val < m) by omega]; omega
  -- Step 2: `g2 = localComp g1 vm`: `vm` is adjacent to ALL other vertices in `g1`, so `g2` complements all edges not incident to `vm`!
  let g2 := localComp g1 vm
  have hg2 : ∀ u w : Fin (2 * m), g2.adj u w =
      (if u == w then false
       else if u == vm || w == vm then true
       else !((u.val ≤ m && w.val ≤ m))) := by
    intro u w
    by_cases huw : u = w
    · subst huw; simp [g2, localComp]
    · have hne_b : (u == w) = false := beq_false_of_ne huw
      by_cases hum : u = vm
      · subst hum
        have hmw : vm ≠ w := huw
        have hmw_b : (vm == w) = false := beq_false_of_ne hmw
        simp only [g2, localComp, hmw_b, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or]
        rw [hg1 vm vm, hg1 vm w]
        have : w.val ≤ m ∨ m < w.val := by omega
        rcases this with hle | hgt
        · simp [vm, hmw_b, hle]
        · simp [vm, hmw_b, hgt]
      · by_cases hwm : w = vm
        · subst hwm
          have hum_b : (u == vm) = false := beq_false_of_ne hum
          simp only [g2, localComp, hum_b, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_true]
          rw [hg1 vm vm, hg1 u vm]
          have : u.val ≤ m ∨ m < u.val := by omega
          rcases this with hle | hgt
          · simp [vm, hum_b, hle]
          · simp [vm, hum_b, hgt]
        · have hum_b : (u == vm) = false := beq_false_of_ne hum
          have hwm_b : (w == vm) = false := beq_false_of_ne hwm
          have hum_val : (u.val == m) = false := beq_false_of_ne (fun h => hum (Fin.ext h))
          have hwm_val : (w.val == m) = false := beq_false_of_ne (fun h => hwm (Fin.ext h))
          simp only [g2, localComp, hne_b, hum_b, hwm_b, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [hg1 u vm, hg1 w vm, hg1 u w]
          have hu_le : u.val ≤ m ∨ m < u.val := by omega
          have hw_le : w.val ≤ m ∨ m < w.val := by omega
          rcases hu_le with h1 | h1 <;> rcases hw_le with h2 | h2 <;>
            simp [vm, hum_b, hwm_b, hne_b, hum_val, hwm_val, h1, h2]
  -- Step 3: `localComp g2 v0 = completeBipartite m`!
  have hadj : (edgePivot (doubleStar m) v0 vm).adj = (completeBipartite m).adj := by
    funext u w
    change (localComp g2 v0).adj u w = (completeBipartite m).adj u w
    by_cases huw : u = w
    · subst huw; simp [localComp, (completeBipartite m).loopless]
    · have hne_b : (u == w) = false := beq_false_of_ne huw
      simp only [localComp, hne_b, Bool.false_eq_true, ↓reduceIte]
      rw [hg2 u v0, hg2 w v0, hg2 u w]
      have h0m : (v0 == vm) = false := beq_false_of_ne (fun h => by have := congrArg Fin.val h; simp [v0, vm] at this; omega)
      have hm0 : (vm == v0) = false := beq_false_of_ne (fun h => by have := congrArg Fin.val h; simp [v0, vm] at this; omega)
      by_cases hu0 : u = v0
      · subst hu0
        have hw0_b : (w == v0) = false := beq_false_of_ne (Ne.symm huw)
        by_cases hwm : w = vm
        · subst hwm; simp [completeBipartite, v0, vm, hne_b, h0m, hm]
        · have hwm_b : (w == vm) = false := beq_false_of_ne hwm
          have : w.val < m ∨ m < w.val := by
            have : w.val ≠ m := fun h => hwm (Fin.ext h)
            omega
          rcases this with hlt | hgt
          · simp [completeBipartite, v0, vm, hne_b, h0m, hwm_b, hlt,
                  show w.val ≤ m by omega, show ¬ (m ≤ w.val) by omega, hm]; omega
          · simp [completeBipartite, v0, vm, hne_b, h0m, hwm_b, hgt,
                  show ¬ (w.val ≤ m) by omega, show m ≤ w.val by omega, show ¬ (w.val < m) by omega,
                  show ¬ (m ≤ 0) by omega, hm]
      · by_cases hw0 : w = v0
        · subst hw0
          have hu0_b : (u == v0) = false := beq_false_of_ne hu0
          by_cases hum : u = vm
          · subst hum; simp [completeBipartite, v0, vm, hne_b, hm0, hm]
          · have hum_b : (u == vm) = false := beq_false_of_ne hum
            have : u.val < m ∨ m < u.val := by
              have : u.val ≠ m := fun h => hum (Fin.ext h)
              omega
            rcases this with hlt | hgt
            · simp [completeBipartite, v0, vm, hne_b, hu0_b, hum_b, h0m, hlt,
                    show u.val ≤ m by omega, show ¬ (m ≤ u.val) by omega, hm]; omega
            · simp [completeBipartite, v0, vm, hne_b, hu0_b, hum_b, h0m, hgt,
                    show ¬ (u.val ≤ m) by omega, show m ≤ u.val by omega, show ¬ (u.val < m) by omega,
                    show ¬ (m ≤ 0) by omega, hm]
        · have hu0_b : (u == v0) = false := beq_false_of_ne hu0
          have hw0_b : (w == v0) = false := beq_false_of_ne hw0
          by_cases hum : u = vm
          · subst hum
            have hwm_b : (w == vm) = false := beq_false_of_ne (Ne.symm huw)
            have : w.val < m ∨ m < w.val := by
              have : w.val ≠ m := fun h => huw (Fin.ext h.symm)
              omega
            rcases this with hlt | hgt
            · simp [completeBipartite, v0, vm, hne_b, hu0_b, hw0_b, hwm_b, h0m, hm0, hlt,
                    show w.val ≤ m by omega, show ¬ (m ≤ w.val) by omega]
            · simp [completeBipartite, v0, vm, hne_b, hu0_b, hw0_b, hwm_b, h0m, hm0, hgt,
                    show ¬ (w.val ≤ m) by omega, show m ≤ w.val by omega, show ¬ (w.val < m) by omega]
          · by_cases hwm : w = vm
            · subst hwm
              have hum_b : (u == vm) = false := beq_false_of_ne hum
              have : u.val < m ∨ m < u.val := by
                have : u.val ≠ m := fun h => hum (Fin.ext h)
                omega
              rcases this with hlt | hgt
              · simp [completeBipartite, v0, vm, hne_b, hu0_b, hw0_b, hum_b, h0m, hm0, hlt,
                      show u.val ≤ m by omega, show ¬ (m ≤ u.val) by omega]
              · simp [completeBipartite, v0, vm, hne_b, hu0_b, hw0_b, hum_b, h0m, hm0, hgt,
                      show ¬ (u.val ≤ m) by omega, show m ≤ u.val by omega, show ¬ (u.val < m) by omega]
            · have hum_b : (u == vm) = false := beq_false_of_ne hum
              have hwm_b : (w == vm) = false := beq_false_of_ne hwm
              have hu_cases : u.val < m ∨ m < u.val := by
                have : u.val ≠ m := fun h => hum (Fin.ext h); omega
              have hw_cases : w.val < m ∨ m < w.val := by
                have : w.val ≠ m := fun h => hwm (Fin.ext h); omega
              rcases hu_cases with h1 | h1 <;> rcases hw_cases with h2 | h2
              · simp [completeBipartite, v0, vm, hne_b, hu0_b, hw0_b, hum_b, hwm_b, h0m,
                      h1, h2, show u.val ≤ m by omega, show w.val ≤ m by omega,
                      show ¬ (m ≤ u.val) by omega, show ¬ (m ≤ w.val) by omega]
              · simp [completeBipartite, v0, vm, hne_b, hu0_b, hw0_b, hum_b, hwm_b, h0m,
                      h1, h2, show u.val ≤ m by omega, show ¬ (w.val ≤ m) by omega,
                      show ¬ (m ≤ u.val) by omega, show m ≤ w.val by omega, show ¬ (w.val < m) by omega]
              · simp [completeBipartite, v0, vm, hne_b, hu0_b, hw0_b, hum_b, hwm_b, h0m,
                      h1, h2, show ¬ (u.val ≤ m) by omega, show w.val ≤ m by omega,
                      show m ≤ u.val by omega, show ¬ (m ≤ w.val) by omega, show ¬ (u.val < m) by omega]
              · simp [completeBipartite, v0, vm, hne_b, hu0_b, hw0_b, hum_b, hwm_b, h0m,
                      h1, h2, show ¬ (u.val ≤ m) by omega, show ¬ (w.val ≤ m) by omega,
                      show m ≤ u.val by omega, show m ≤ w.val by omega,
                      show ¬ (u.val < m) by omega, show ¬ (w.val < m) by omega]
  cases hL : edgePivot (doubleStar m) v0 vm
  cases hR : completeBipartite m
  simp only [hL, hR] at hadj
  subst hadj; rfl

/-- `doubleStar m` is `mod2-YD`-reducible (`u(T_{m,m}) = 0`). -/
theorem doubleStar_mod2Reducible (m : Nat) : Mod2Reducible (doubleStar m).toActive := by
  -- Every vertex `v ∉ {0, m}` has degree `≤ 1` (neighbor only `0` or `m`); after removing leaves, `{0, m}` has `≤ 2` vertices!
  have haux : ∀ (r : Nat) (H : ActiveGraph (2 * m)),
      activeCount H = r →
      (∀ u w, H.adj u w = true → u.val = 0 ∨ w.val = 0 ∨ u.val = m ∨ w.val = m) →
      (∀ u, u.val ≠ 0 → u.val ≠ m → deg H u ≤ 1) →
      Mod2Reducible H := by
    intro r
    induction r with
    | zero =>
      intro H hr _ _
      exact Mod2Reducible.empty H ((countFin_eq_zero_iff H.active).mp hr)
    | succ r' ih =>
      intro H hr hds hleaf
      by_cases hex : ∃ v : Fin (2 * m), H.active v = true ∧ v.val ≠ 0 ∧ v.val ≠ m
      · obtain ⟨v, hv, hv0, hvm⟩ := hex
        have hdeg1 : deg H v ≤ 1 := hleaf v hv0 hvm
        -- Since `deg H v ≤ 1`, eliminating `v` toggles NO edges!
        have hno_toggle : ∀ u w : Fin (2 * m), u ≠ w → (H.adj u v && H.adj w v) = false := by
          intro u w huw
          cases h : (H.adj u v && H.adj w v)
          · rfl
          · exfalso
            simp only [Bool.and_eq_true] at h
            have h1 : H.adj v u = true := H.symm u v ▸ h.1
            have h2 : H.adj v w = true := H.symm w v ▸ h.2
            have hsp := countFin_split (fun x => H.adj v x) (fun x => decide (x = u))
            have hc1 : countFin (fun x => H.adj v x && decide (x = u)) = 1 := by
              rw [countFin_congr _ (fun x => decide (x = u)) (fun x => by
                by_cases hx : x = u
                · subst hx; simp [h1]
                · simp [hx])]
              exact countFin_single u
            have hc2 : 0 < countFin (fun x => H.adj v x && !decide (x = u)) :=
              (countFin_pos_iff _).mpr ⟨w, by simp [h2, Ne.symm huw]⟩
            unfold deg at hdeg1; omega
        apply Mod2Reducible.step H v hv (by omega)
        apply ih (reduceStep H v) (by have := activeCount_reduceStep H v hv; omega)
        · intro u w hadj
          by_cases huv : u = v
          · simp [reduceStep, huv] at hadj
          · by_cases hwv : w = v
            · simp [reduceStep, hwv] at hadj
            · by_cases huw : u = w
              · simp [reduceStep, huw] at hadj
              · have huv_b : (u == v) = false := beq_false_of_ne huv
                have hwv_b : (w == v) = false := beq_false_of_ne hwv
                have huw_b : (u == w) = false := beq_false_of_ne huw
                simp only [reduceStep, huv_b, hwv_b, huw_b, Bool.or_false,
                  Bool.false_eq_true, ↓reduceIte, hno_toggle u w huw] at hadj
                exact hds u w hadj
        · intro u hu0 hum
          have hsub : deg (reduceStep H v) u ≤ deg H u := by
            apply countFin_mono; intro w hadj
            by_cases huv : u = v
            · simp [reduceStep, huv] at hadj
            · by_cases hwv : w = v
              · simp [reduceStep, hwv] at hadj
              · by_cases huw : u = w
                · simp [reduceStep, huw] at hadj
                · have huv_b : (u == v) = false := beq_false_of_ne huv
                  have hwv_b : (w == v) = false := beq_false_of_ne hwv
                  have huw_b : (u == w) = false := beq_false_of_ne huw
                  simp only [reduceStep, huv_b, hwv_b, huw_b, Bool.or_false,
                    Bool.false_eq_true, ↓reduceIte, hno_toggle u w huw] at hadj
                  exact hadj
          exact Nat.le_trans hsub (hleaf u hu0 hum)
      · -- No active leaves remain: at most 2 active vertices (`0` and `m`), so `deg H v ≤ 1`!
        have hpos : 0 < countFin H.active := by unfold activeCount at hr; omega
        obtain ⟨v, hv⟩ := (countFin_pos_iff H.active).mp hpos
        have hdeg2 : deg H v ≤ 2 := by
          unfold deg
          have hmpos : 0 < m := by have := v.isLt; omega
          calc countFin (fun u => H.adj v u)
              ≤ countFin (fun u : Fin (2 * m) =>
                  decide (u = ⟨0, by omega⟩) || decide (u = ⟨m, by omega⟩)) := by
                apply countFin_mono; intro u hu
                have huact : H.active u = true := H.adj_active_right v u hu
                by_cases hu0 : u.val = 0
                · simp [Fin.ext_iff, hu0]
                · by_cases hum : u.val = m
                  · simp [Fin.ext_iff, hum]
                  · exact absurd ⟨u, huact, hu0, hum⟩ hex
            _ ≤ countFin (fun u : Fin (2 * m) => decide (u = ⟨0, by omega⟩)) +
                countFin (fun u : Fin (2 * m) => decide (u = ⟨m, by omega⟩)) := countFin_or_le _ _
            _ = 1 + 1 := by rw [countFin_single, countFin_single]
            _ = 2 := rfl
        apply Mod2Reducible.step H v hv (by omega)
        apply ih (reduceStep H v) (by have := activeCount_reduceStep H v hv; omega)
        · intro u w hadj
          have huact : H.active u = true := by
            have := (reduceStep H v).adj_active_left u w hadj
            by_cases huv : u = v
            · simp [reduceStep, huv] at this
            · simp [reduceStep, huv] at this; exact this
          by_cases hu0 : u.val = 0
          · exact Or.inl hu0
          · by_cases hum : u.val = m
            · exact Or.inr (Or.inr (Or.inl hum))
            · exact absurd ⟨u, huact, hu0, hum⟩ hex
        · intro u hu0 hum
          have huinact : (reduceStep H v).active u = false := by
            by_cases huv : u = v
            · simp [reduceStep, huv]
            · cases ha : H.active u
              · simp [reduceStep, huv, ha]
              · exact absurd ⟨u, ha, hu0, hum⟩ hex
          have hz : deg (reduceStep H v) u = 0 := by
            apply countFin_eq_zero; intro w
            cases hw : (reduceStep H v).adj u w
            · rfl
            · have := (reduceStep H v).adj_active_left u w hw
              rw [huinact] at this; cases this
          omega
  apply haux (2 * m) (doubleStar m).toActive (countFin_all_true (2 * m))
  · intro u w h
    simp only [SimpleGraph.toActive_adj, doubleStar, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h
    rcases h with (((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, _⟩, _⟩)) | (⟨h1, _⟩ | ⟨h1, _⟩))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h1))
  · intro u hu0 hum
    unfold deg
    have hmpos : 0 < m := by have := u.isLt; omega
    by_cases hlt : u.val < m
    · calc countFin (fun w : Fin (2 * m) => (doubleStar m).adj u w)
          ≤ countFin (fun w : Fin (2 * m) => decide (w = ⟨0, by omega⟩)) := by
            apply countFin_mono; intro w hw
            simp only [doubleStar, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
              decide_eq_true_eq] at hw ⊢
            apply Fin.ext
            rcases hw with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, _⟩, _⟩)) | (⟨h1, _⟩ | ⟨h1, _⟩)) <;>
            omega
        _ = 1 := countFin_single _
    · calc countFin (fun w : Fin (2 * m) => (doubleStar m).adj u w)
          ≤ countFin (fun w : Fin (2 * m) => decide (w = ⟨m, by omega⟩)) := by
            apply countFin_mono; intro w hw
            simp only [doubleStar, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
              decide_eq_true_eq] at hw ⊢
            apply Fin.ext
            rcases hw with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, _⟩, _⟩)) | (⟨h1, _⟩ | ⟨h1, _⟩)) <;>
            omega
        _ = 1 := countFin_single _

/-- Helper: split `countFin` on `Fin (2 * m)` into lower half `0..m-1` and upper half `m..2m-1`. -/
private theorem countFin_two_mul {m : Nat} (p : Fin (2 * m) → Bool) :
    countFin p = countFin (fun x : Fin m => p ⟨x.val, by omega⟩) +
                 countFin (fun x : Fin m => p ⟨m + x.val, by omega⟩) := by
  have hgen : ∀ (N : Nat) (hN : N = m + m) (q : Fin N → Bool),
      countFin q = countFin (fun x : Fin m => q ⟨x.val, by omega⟩) +
                   countFin (fun x : Fin m => q ⟨m + x.val, by omega⟩) := by
    intro N hN q
    subst hN
    exact countFin_split_add q
  exact hgen (2 * m) (by omega) p

/-- Lower bound for `K_{m,m}`: `m * m ≤ 8 * m + 2 * k` (from `maxcut_potential_lower_bound`). -/
theorem completeBipartite_ancilla_lower (m k : Nat)
    (h : AncillaUnlockable (completeBipartite m) k) :
    m * m ≤ 8 * m + 2 * k := by
  let L : Fin (2 * m) → Bool := fun u => decide (u.val < m)
  have hcut := maxcut_potential_lower_bound (completeBipartite m) L h
  have h2c := two_mul_cutEdges (completeBipartite m) L
  have hdir : dirCutEdges (completeBipartite m) L = 2 * (m * m) := by
    unfold dirCutEdges
    have hrow : ∀ u : Fin (2 * m),
        countFin (fun w : Fin (2 * m) => (completeBipartite m).adj u w && (L u != L w)) = m := by
      intro u
      rw [countFin_two_mul]
      by_cases hu : u.val < m
      · have hl : countFin (fun x : Fin m =>
            (completeBipartite m).adj u ⟨x.val, by omega⟩ && (L u != L ⟨x.val, by omega⟩)) = 0 := by
          apply countFin_eq_zero; intro x
          simp [completeBipartite, L, hu, x.isLt, show ¬ (m ≤ x.val) by omega]
        have hr : countFin (fun x : Fin m =>
            (completeBipartite m).adj u ⟨m + x.val, by omega⟩ && (L u != L ⟨m + x.val, by omega⟩)) = m := by
          rw [countFin_congr _ (fun _ => true) (fun x => by
            simp [completeBipartite, L, hu, show ¬ (m + x.val < m) by omega])]
          exact countFin_all_true m
        omega
      · have hu' : m ≤ u.val := by omega
        have hl : countFin (fun x : Fin m =>
            (completeBipartite m).adj u ⟨x.val, by omega⟩ && (L u != L ⟨x.val, by omega⟩)) = m := by
          rw [countFin_congr _ (fun _ => true) (fun x => by
            simp [completeBipartite, L, hu, hu', x.isLt])]
          exact countFin_all_true m
        have hr : countFin (fun x : Fin m =>
            (completeBipartite m).adj u ⟨m + x.val, by omega⟩ && (L u != L ⟨m + x.val, by omega⟩)) = 0 := by
          apply countFin_eq_zero; intro x
          simp [completeBipartite, L, hu, hu', show ¬ (m + x.val < m) by omega]
        omega
    have hsum0 : sumFin (fun u : Fin (2 * m) =>
        countFin (fun w : Fin (2 * m) => (completeBipartite m).adj u w && (L u != L w))) =
        sumFin (fun _ : Fin (2 * m) => m) := sumFin_congr _ _ hrow
    rw [hsum0]
    have hconst := sumFin_if_const (fun _ : Fin (2 * m) => true) m
    rw [countFin_all_true] at hconst
    have hsum : sumFin (fun _ : Fin (2 * m) => m) = (2 * m) * m := by simpa using hconst
    rw [hsum]; grind
  omega

/-- Auxiliary pattern on `B = {m..2m-1}` toggled by eliminating one `A`-vertex using `t = (m - 2) / 2`
    disjoint pairs `{m + 2r, m + 2r + 1}` (`r < t`) plus the remaining `≤ 3` tail vertices `{m + 2t..2m-1}`. -/
def patB (m : Nat) (x y : Nat) : Bool :=
  let t := (m - 2) / 2
  if x == y then false
  else if x < 2 * t && y < 2 * t then (x / 2 == y / 2)
  else if 2 * t ≤ x && 2 * t ≤ y then true
  else false

theorem patB_symm (m x y : Nat) : patB m x y = patB m y x := by
  unfold patB
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    have h1 : (x == y) = false := beq_false_of_ne hxy
    have h2 : (y == x) = false := beq_false_of_ne hyx
    by_cases hx : x < 2 * ((m - 2) / 2) <;> by_cases hy : y < 2 * ((m - 2) / 2)
    · by_cases hxd : x / 2 = y / 2
      · simp [h1, h2, hx, hy, hxd]
      · simp [h1, h2, hx, hy, beq_false_of_ne hxd, beq_false_of_ne (Ne.symm hxd)]
    · simp [h1, h2, hx, hy, show ¬ (2 * ((m - 2) / 2) ≤ x) by omega]
    · simp [h1, h2, hx, hy, show ¬ (2 * ((m - 2) / 2) ≤ y) by omega]
    · simp [h1, h2, hx, hy, show 2 * ((m - 2) / 2) ≤ x by omega, show 2 * ((m - 2) / 2) ≤ y by omega]

/-- Intermediate active graph for `K_{m,m}` after eliminating `A`-vertices `0..i-1` (`i ≤ m`)
    and `s` pairs (`s ≤ t = (m - 2) / 2`) from `A`-vertex `i`. -/
def kmmStage (m i s : Nat) : ActiveGraph (2 * m) where
  active u := decide (i ≤ u.val)
  adj u v :=
    if u == v then false
    else if !decide (i ≤ u.val) || !decide (i ≤ v.val) then false
    else if u.val < m && m ≤ v.val then
      if u.val == i then decide (2 * s ≤ v.val - m) else true
    else if v.val < m && m ≤ u.val then
      if v.val == i then decide (2 * s ≤ u.val - m) else true
    else if m ≤ u.val && m ≤ v.val then
      let x := u.val - m
      let y := v.val - m
      let prev := (i % 2 == 1) && patB m x y
      let cur := (x < 2 * s && y < 2 * s && x / 2 == y / 2)
      prev != cur
    else false
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      have h1 : (u == v) = false := beq_false_of_ne huv
      have h2 : (v == u) = false := beq_false_of_ne hvu
      by_cases hiu : i ≤ u.val <;> by_cases hiv : i ≤ v.val
      · by_cases hum : u.val < m <;> by_cases hvm : v.val < m
        · have hmu : ¬ (m ≤ u.val) := by omega
          have hmv : ¬ (m ≤ v.val) := by omega
          simp [h1, h2, hiu, hiv, hum, hvm, hmu, hmv]
        · have hmu : ¬ (m ≤ u.val) := by omega
          have hmv : m ≤ v.val := by omega
          simp [h1, h2, hiu, hiv, hum, hvm, hmu, hmv]
        · have hmu : m ≤ u.val := by omega
          have hmv : ¬ (m ≤ v.val) := by omega
          simp [h1, h2, hiu, hiv, hum, hvm, hmu, hmv]
        · have hmu : m ≤ u.val := by omega
          have hmv : m ≤ v.val := by omega
          have hdiv : ((u.val - m) / 2 == (v.val - m) / 2) = ((v.val - m) / 2 == (u.val - m) / 2) := by
            by_cases h : (u.val - m) / 2 = (v.val - m) / 2
            · rw [h]
            · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
          simp only [h1, h2, hiu, hiv, hum, hvm, hmu, hmv, decide_true, decide_false,
            Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_and, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, patB_symm m (u.val - m) (v.val - m), hdiv]
          cases (decide (u.val - m < 2 * s)) <;> cases (decide (v.val - m < 2 * s)) <;> simp
      · simp [h1, h2, hiu, hiv]
      · simp [h1, h2, hiu, hiv]
      · simp [h1, h2, hiu, hiv]
  loopless u := by simp
  adj_active_left u v h := by
    by_cases huv : u = v
    · simp [huv] at h
    · by_cases hiu : i ≤ u.val
      · simp [hiu]
      · have h1 : (u == v) = false := beq_false_of_ne huv
        simp [h1, hiu] at h

/-- Helper 1 for `completeBipartite_ancilla_upper`: eliminating `a_i` at `s = (m - 2) / 2`
    lands identically on `kmmStage m (i + 1) 0` (exact mod-2 pair-toggle cancellation!). -/
private theorem kmmStage_reduce_eq (m i : Nat) (hm : 3 ≤ m) (hi_lt : i < m) :
    reduceStep (kmmStage m i ((m - 2) / 2)) ⟨i, by omega⟩ = kmmStage m (i + 1) 0 := by
  let t := (m - 2) / 2
  let vi : Fin (2 * m) := ⟨i, by omega⟩
  have hact : (reduceStep (kmmStage m i t) vi).active = (kmmStage m (i + 1) 0).active := by
    funext u
    by_cases hu : u = vi
    · subst hu; simp [reduceStep, kmmStage, vi]
    · have hne : u.val ≠ i := fun h => hu (Fin.ext h)
      have hu_b : (u == vi) = false := beq_false_of_ne hu
      simp only [reduceStep, kmmStage, hu_b, Bool.false_eq_true, ↓reduceIte]
      by_cases hiu : i ≤ u.val
      · have h1 : i + 1 ≤ u.val := by omega
        simp [hiu, h1]
      · have h1 : ¬ (i + 1 ≤ u.val) := by omega
        simp [hiu, h1]
  have hadj : (reduceStep (kmmStage m i t) vi).adj = (kmmStage m (i + 1) 0).adj := by
    funext u w
    by_cases huv : u = vi
    · subst huv
      have hlt : ¬ (i + 1 ≤ vi.val) := by simp [vi]
      by_cases hvw : vi = w
      · subst hvw; simp [reduceStep, kmmStage]
      · have hvw_b : (vi == w) = false := beq_false_of_ne hvw
        simp [reduceStep, kmmStage, hvw_b, hlt]
    · by_cases hwv : w = vi
      · subst hwv
        have hlt : ¬ (i + 1 ≤ vi.val) := by simp [vi]
        have huv_b : (u == vi) = false := beq_false_of_ne huv
        simp [reduceStep, kmmStage, huv_b, hlt]
      · by_cases huw : u = w
        · subst huw; simp [reduceStep, kmmStage]
        · have huv_b : (u == vi) = false := beq_false_of_ne huv
          have hwv_b : (w == vi) = false := beq_false_of_ne hwv
          have huw_b : (u == w) = false := beq_false_of_ne huw
          have hui : u.val ≠ i := fun h => huv (Fin.ext h)
          have hwi : w.val ≠ i := fun h => hwv (Fin.ext h)
          have hui_b : (u.val == i) = false := beq_false_of_ne hui
          have hwi_b : (w.val == i) = false := beq_false_of_ne hwi
          by_cases hiu : i + 1 ≤ u.val <;> by_cases hiw : i + 1 ≤ w.val
          · have hiu' : i ≤ u.val := by omega
            have hiw' : i ≤ w.val := by omega
            by_cases hum : u.val < m <;> by_cases hwm : w.val < m
            · have hunm : ¬ (m ≤ u.val) := by omega
              have hwnm : ¬ (m ≤ w.val) := by omega
              have hvinm : ¬ (m ≤ vi.val) := by simp [vi]; omega
              simp [reduceStep, kmmStage, vi, huv_b, hwv_b, huw_b, hiu, hiw, hiu', hiw',
                hum, hwm, hunm, hwnm, hvinm, hi_lt]
            · have hwm' : m ≤ w.val := by omega
              have hunm : ¬ (m ≤ u.val) := by omega
              have hvinm : ¬ (m ≤ vi.val) := by simp [vi]; omega
              have h_uvi : (kmmStage m i t).adj u vi = false := by
                simp only [kmmStage, vi, huv_b, hiu', Nat.le_refl, hum, hi_lt, hunm, hvinm,
                  decide_true, decide_false, Bool.not_true, Bool.or_self, Bool.and_false,
                  Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have h_uw1 : (kmmStage m i t).adj u w = true := by
                simp only [kmmStage, huw_b, hiu', hiw', hum, hwm', hui_b, decide_true,
                  Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
              have h_uw2 : (kmmStage m (i + 1) 0).adj u w = true := by
                by_cases hu1 : u.val = i + 1
                · simp only [kmmStage, huw_b, hu1, Nat.le_refl, hiw, show i + 1 < m by omega,
                    hwm', beq_self_eq_true, decide_true, Bool.not_true, Bool.or_self,
                    Bool.and_self, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
                  exact decide_eq_true (Nat.zero_le _)
                · have hu1_b : (u.val == i + 1) = false := beq_false_of_ne hu1
                  simp only [kmmStage, huw_b, hiu, hiw, hum, hwm', hu1_b, decide_true,
                    Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
              simp only [reduceStep, huv_b, hwv_b, huw_b, Bool.or_false, Bool.false_eq_true,
                ↓reduceIte, h_uvi, Bool.false_and, h_uw1, h_uw2]
            · have hum' : m ≤ u.val := by omega
              have hwnm : ¬ (m ≤ w.val) := by omega
              have hvinm : ¬ (m ≤ vi.val) := by simp [vi]; omega
              have hunlt : ¬ (u.val < m) := by omega
              have h_wvi : (kmmStage m i t).adj w vi = false := by
                simp only [kmmStage, vi, hwv_b, hiw', Nat.le_refl, hwm, hi_lt, hwnm, hvinm,
                  decide_true, decide_false, Bool.not_true, Bool.or_self, Bool.and_false,
                  Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have h_uw1 : (kmmStage m i t).adj u w = true := by
                simp only [kmmStage, huw_b, hiu', hiw', hwm, hum', hwi_b, hunlt, hwnm,
                  decide_true, decide_false, Bool.not_true, Bool.or_self, Bool.and_self,
                  Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have h_uw2 : (kmmStage m (i + 1) 0).adj u w = true := by
                by_cases hw1 : w.val = i + 1
                · simp only [kmmStage, huw_b, hiu, hw1, Nat.le_refl, show i + 1 < m by omega,
                    hum', hunlt, hwnm, beq_self_eq_true, decide_true, decide_false, Bool.not_true,
                    Bool.or_self, Bool.and_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                    Nat.mul_zero]
                  exact decide_eq_true (Nat.zero_le _)
                · have hw1_b : (w.val == i + 1) = false := beq_false_of_ne hw1
                  simp only [kmmStage, huw_b, hiu, hiw, hwm, hum', hw1_b, hunlt, hwnm,
                    decide_true, decide_false, Bool.not_true, Bool.or_self, Bool.and_self,
                    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              simp only [reduceStep, huv_b, hwv_b, huw_b, Bool.or_false, Bool.false_eq_true,
                ↓reduceIte, h_wvi, Bool.and_false, h_uw1, h_uw2]
            · have hum' : m ≤ u.val := by omega
              have hwm' : m ≤ w.val := by omega
              have hne_xy : (u.val - m == w.val - m) = false := by
                simp only [beq_eq_false_iff_ne]; intro heq; exact huw (Fin.ext (by omega))
              have hmod_flip : ((i + 1) % 2 == 1) = !(i % 2 == 1) := by
                have hpar : i % 2 = 0 ∨ i % 2 = 1 := by omega
                rcases hpar with hp0 | hp1
                · simp [hp0, Nat.add_mod]
                · simp [hp1, Nat.add_mod]
              simp only [reduceStep, kmmStage, vi, huv_b, hwv_b, huw_b, hiu, hiw, hiu', hiw',
                hum, hwm, hum', hwm', hi_lt, decide_true, decide_false, Bool.not_true,
                Bool.or_self, Bool.and_self, Bool.false_and, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.mul_zero,
                Nat.not_lt_zero, Bool.bne_false, Nat.le_refl, hmod_flip]
              unfold patB
              simp only [hne_xy, Bool.false_eq_true, ↓reduceIte]
              by_cases hux : u.val - m < 2 * t <;> by_cases hwx : w.val - m < 2 * t
              · have hu_ge : ¬ (2 * t ≤ u.val - m) := by omega
                have hw_ge : ¬ (2 * t ≤ w.val - m) := by omega
                simp only [t, hux, hwx, hu_ge, hw_ge, decide_true, decide_false,
                  Bool.and_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                cases (i % 2 == 1) <;> cases ((u.val - m) / 2 == (w.val - m) / 2) <;> rfl
              · have hu_ge : ¬ (2 * t ≤ u.val - m) := by omega
                have hw_ge : 2 * t ≤ w.val - m := by omega
                simp only [t, hux, hwx, hu_ge, hw_ge, decide_true, decide_false,
                  Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.bne_false]
              · have hu_ge : 2 * t ≤ u.val - m := by omega
                have hw_ge : ¬ (2 * t ≤ w.val - m) := by omega
                simp only [t, hux, hwx, hu_ge, hw_ge, decide_true, decide_false,
                  Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.bne_false]
              · have hu_ge : 2 * t ≤ u.val - m := by omega
                have hw_ge : 2 * t ≤ w.val - m := by omega
                simp only [t, hux, hwx, hu_ge, hw_ge, decide_true, decide_false,
                  Bool.and_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
                  Bool.bne_false]
          · have hiw' : ¬ (i ≤ w.val) := by omega
            have h1 : (kmmStage m i t).adj u w = false := by simp [kmmStage, huw_b, hiw']
            have h2 : (kmmStage m i t).adj w vi = false := by simp [kmmStage, hwv_b, hiw']
            have h3 : (kmmStage m (i + 1) 0).adj u w = false := by simp [kmmStage, huw_b, hiw]
            simp [reduceStep, huv_b, hwv_b, huw_b, h1, h2, h3]
          · have hiu' : ¬ (i ≤ u.val) := by omega
            have h1 : (kmmStage m i t).adj u w = false := by simp [kmmStage, huw_b, hiu']
            have h2 : (kmmStage m i t).adj u vi = false := by simp [kmmStage, huv_b, hiu']
            have h3 : (kmmStage m (i + 1) 0).adj u w = false := by simp [kmmStage, huw_b, hiu]
            simp [reduceStep, huv_b, hwv_b, huw_b, h1, h2, h3]
          · have hiu' : ¬ (i ≤ u.val) := by omega
            have h1 : (kmmStage m i t).adj u w = false := by simp [kmmStage, huw_b, hiu']
            have h2 : (kmmStage m i t).adj u vi = false := by simp [kmmStage, huv_b, hiu']
            have h3 : (kmmStage m (i + 1) 0).adj u w = false := by simp [kmmStage, huw_b, hiu]
            simp [reduceStep, huv_b, hwv_b, huw_b, h1, h2, h3]
  cases hR : reduceStep (kmmStage m i t) vi
  cases hK : kmmStage m (i + 1) 0
  simp only [hR, hK] at hact hadj
  subst hact; subst hadj; rfl

/-- Helper 2 for `completeBipartite_ancilla_upper`: one `triangleToggle` advances `s` to `s + 1`. -/
private theorem kmmStage_triangleToggle_eq (m i s : Nat) (hm : 3 ≤ m) (hi_lt : i < m)
    (hs_lt : s < (m - 2) / 2)
    (hvi_act : (kmmStage m i s).active ⟨i, by omega⟩ = true)
    (hb1_act : (kmmStage m i s).active ⟨m + 2 * s, by omega⟩ = true)
    (hb2_act : (kmmStage m i s).active ⟨m + 2 * s + 1, by omega⟩ = true) :
    triangleToggle (kmmStage m i s) ⟨i, by omega⟩ ⟨m + 2 * s, by omega⟩ ⟨m + 2 * s + 1, by omega⟩
      hvi_act hb1_act hb2_act = kmmStage m i (s + 1) := by
  let vi : Fin (2 * m) := ⟨i, by omega⟩
  let b1 : Fin (2 * m) := ⟨m + 2 * s, by omega⟩
  let b2 : Fin (2 * m) := ⟨m + 2 * s + 1, by omega⟩
  -- Helper proving `kmmStage` adjacency is unchanged for `(u, w)` when `u ∈ {vi, b1, b2}` and `w ∉ {vi, b1, b2}`
  have hmixed : ∀ (u w : Fin (2 * m)), u ≠ w → i ≤ u.val → i ≤ w.val →
      (u = vi ∨ u = b1 ∨ u = b2) → ¬ (w = vi ∨ w = b1 ∨ w = b2) →
      (kmmStage m i s).adj u w = (kmmStage m i (s + 1)).adj u w := by
    intro u w huw hiu hiw hu_tri hw_tri
    have huw_b : (u == w) = false := beq_false_of_ne huw
    have hwi : w.val ≠ i := fun h => hw_tri (Or.inl (Fin.ext h))
    have hwi_b : (w.val == i) = false := beq_false_of_ne hwi
    have hw1 : w.val ≠ m + 2 * s := fun h => hw_tri (Or.inr (Or.inl (Fin.ext h)))
    have hw2 : w.val ≠ m + 2 * s + 1 := fun h => hw_tri (Or.inr (Or.inr (Fin.ext h)))
    rcases hu_tri with rfl | rfl | rfl
    · by_cases hwm : m ≤ w.val
      · simp only [kmmStage, vi, huw_b, hiu, hiw, hi_lt, hwm, decide_true, Bool.not_true,
          Bool.or_self, Bool.and_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        by_cases hle : 2 * s ≤ w.val - m
        · have hle' : 2 * (s + 1) ≤ w.val - m := by omega
          simp [hle, hle']
        · have hle' : ¬ (2 * (s + 1) ≤ w.val - m) := by omega
          simp [hle, hle']
      · have hwlt : w.val < m := by omega
        have hvinm : ¬ (m ≤ vi.val) := by simp [vi]; omega
        simp [kmmStage, vi, huw_b, hiu, hiw, hi_lt, hwm, hwlt, hvinm]
    · by_cases hwm : m ≤ w.val
      · have hb1lt : ¬ (m + 2 * s < m) := by omega
        have hb1ge : m ≤ m + 2 * s := by omega
        have hwlt : ¬ (w.val < m) := by omega
        have hlt1 : ¬ (2 * s < 2 * s) := by omega
        have hdiv_ne : ((2 * s) / 2 == (w.val - m) / 2) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp only [kmmStage, b1, huw_b, hiu, hiw, hwm, hb1lt, hb1ge, hwlt, decide_true,
          decide_false, Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left, hlt1, hdiv_ne, Bool.and_false]
      · have hwlt : w.val < m := by omega
        have hb1lt : ¬ (m + 2 * s < m) := by omega
        have hb1ge : m ≤ m + 2 * s := by omega
        simp [kmmStage, b1, huw_b, hiu, hiw, hwm, hwlt, hb1lt, hb1ge, hwi]
    · by_cases hwm : m ≤ w.val
      · have hb2lt : ¬ (m + 2 * s + 1 < m) := by omega
        have hb2ge : m ≤ m + 2 * s + 1 := by omega
        have hwlt : ¬ (w.val < m) := by omega
        have hadd : m + 2 * s + 1 - m = 2 * s + 1 := by omega
        have hlt1 : ¬ (2 * s + 1 < 2 * s) := by omega
        have hdiv_ne : ((2 * s + 1) / 2 == (w.val - m) / 2) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp only [kmmStage, b2, huw_b, hiu, hiw, hwm, hb2lt, hb2ge, hwlt, decide_true,
          decide_false, Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, hadd, hlt1, hdiv_ne, Bool.and_false]
      · have hwlt : w.val < m := by omega
        have hb2lt : ¬ (m + 2 * s + 1 < m) := by omega
        have hb2ge : m ≤ m + 2 * s + 1 := by omega
        simp [kmmStage, b2, huw_b, hiu, hiw, hwm, hwlt, hb2lt, hb2ge, hwi]
  have hact : (triangleToggle (kmmStage m i s) vi b1 b2 hvi_act hb1_act hb2_act).active =
      (kmmStage m i (s + 1)).active := rfl
  have hadj : (triangleToggle (kmmStage m i s) vi b1 b2 hvi_act hb1_act hb2_act).adj =
      (kmmStage m i (s + 1)).adj := by
    funext u w
    by_cases huw : u = w
    · subst huw; simp [triangleToggle, kmmStage]
    · have huw_b : (u == w) = false := beq_false_of_ne huw
      by_cases hiu : i ≤ u.val <;> by_cases hiw : i ≤ w.val
      · by_cases hu_tri : u = vi ∨ u = b1 ∨ u = b2 <;>
        by_cases hw_tri : w = vi ∨ w = b1 ∨ w = b2
        · have h_in : ((u == vi || u == b1 || u == b2) && (w == vi || w == b1 || w == b2)) = true := by
            rcases hu_tri with rfl | rfl | rfl <;> rcases hw_tri with rfl | rfl | rfl <;> simp
          simp only [triangleToggle, huw_b, Bool.false_eq_true, ↓reduceIte, h_in]
          rcases hu_tri with rfl | rfl | rfl <;> rcases hw_tri with rfl | rfl | rfl
          · exact absurd rfl huw
          · have hle2 : ¬ (2 * (s + 1) ≤ 2 * s) := by omega
            simp [kmmStage, vi, b1, huw_b, hi_lt, show i ≤ m + 2 * s by omega,
              show ¬ (m + 2 * s < m) by omega, show m ≤ m + 2 * s by omega, hle2]; omega
          · have hadd : m + 2 * s + 1 - m = 2 * s + 1 := by omega
            have hle1 : 2 * s ≤ 2 * s + 1 := by omega
            have hle2 : ¬ (2 * (s + 1) ≤ 2 * s + 1) := by omega
            simp [kmmStage, vi, b2, huw_b, hi_lt, show i ≤ m + 2 * s + 1 by omega,
              show ¬ (m + 2 * s + 1 < m) by omega, show m ≤ m + 2 * s + 1 by omega, hadd, hle1, hle2]; omega
          · have hle2 : ¬ (2 * (s + 1) ≤ 2 * s) := by omega
            simp [kmmStage, vi, b1, huw_b, hi_lt, show i ≤ m + 2 * s by omega,
              show ¬ (m + 2 * s < m) by omega, show m ≤ m + 2 * s by omega, hle2]; omega
          · exact absurd rfl huw
          · have hdiv : (2 * s) / 2 = (2 * s + 1) / 2 := by omega
            have hlt1 : 2 * s < 2 * (s + 1) := by omega
            have hlt2 : 2 * s + 1 < 2 * (s + 1) := by omega
            have hnlt : ¬ (2 * s < 2 * s) := by omega
            have hadd : m + 2 * s + 1 - m = 2 * s + 1 := by omega
            simp only [kmmStage, b1, b2, huw_b, show i ≤ m + 2 * s by omega,
              show i ≤ m + 2 * s + 1 by omega, show ¬ (m + 2 * s < m) by omega,
              show ¬ (m + 2 * s + 1 < m) by omega, show m ≤ m + 2 * s by omega,
              show m ≤ m + 2 * s + 1 by omega, decide_true, decide_false, Bool.not_true,
              Bool.or_self, Bool.and_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Nat.add_sub_cancel_left, hadd, hlt1, hlt2, hnlt, hdiv, beq_self_eq_true,
              Bool.and_true, Bool.bne_false, Bool.bne_true]
          · have hadd : m + 2 * s + 1 - m = 2 * s + 1 := by omega
            have hle1 : 2 * s ≤ 2 * s + 1 := by omega
            have hle2 : ¬ (2 * (s + 1) ≤ 2 * s + 1) := by omega
            simp [kmmStage, vi, b2, huw_b, hi_lt, show i ≤ m + 2 * s + 1 by omega,
              show ¬ (m + 2 * s + 1 < m) by omega, show m ≤ m + 2 * s + 1 by omega, hadd, hle1, hle2]; omega
          · have hdiv : (2 * s + 1) / 2 = (2 * s) / 2 := by omega
            have hlt1 : 2 * s < 2 * (s + 1) := by omega
            have hlt2 : 2 * s + 1 < 2 * (s + 1) := by omega
            have hnlt : ¬ (2 * s + 1 < 2 * s) := by omega
            have hadd : m + 2 * s + 1 - m = 2 * s + 1 := by omega
            simp only [kmmStage, b1, b2, huw_b, show i ≤ m + 2 * s by omega,
              show i ≤ m + 2 * s + 1 by omega, show ¬ (m + 2 * s < m) by omega,
              show ¬ (m + 2 * s + 1 < m) by omega, show m ≤ m + 2 * s by omega,
              show m ≤ m + 2 * s + 1 by omega, decide_true, decide_false, Bool.not_true,
              Bool.or_self, Bool.and_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Nat.add_sub_cancel_left, hadd, hlt1, hlt2, hnlt, hdiv, beq_self_eq_true,
              Bool.and_true, Bool.bne_false, Bool.bne_true]
          · exact absurd rfl huw
        · have h_out : ((u == vi || u == b1 || u == b2) && (w == vi || w == b1 || w == b2)) = false := by
            have h1 : (w == vi) = false := beq_false_of_ne (fun h => hw_tri (Or.inl h))
            have h2 : (w == b1) = false := beq_false_of_ne (fun h => hw_tri (Or.inr (Or.inl h)))
            have h3 : (w == b2) = false := beq_false_of_ne (fun h => hw_tri (Or.inr (Or.inr h)))
            simp [h1, h2, h3]
          simp only [triangleToggle, huw_b, h_out, Bool.false_eq_true, ↓reduceIte]
          exact hmixed u w huw hiu hiw hu_tri hw_tri
        · have h_out : ((u == vi || u == b1 || u == b2) && (w == vi || w == b1 || w == b2)) = false := by
            have h1 : (u == vi) = false := beq_false_of_ne (fun h => hu_tri (Or.inl h))
            have h2 : (u == b1) = false := beq_false_of_ne (fun h => hu_tri (Or.inr (Or.inl h)))
            have h3 : (u == b2) = false := beq_false_of_ne (fun h => hu_tri (Or.inr (Or.inr h)))
            simp [h1, h2, h3]
          simp only [triangleToggle, huw_b, h_out, Bool.false_eq_true, ↓reduceIte]
          rw [(kmmStage m i s).symm u w, (kmmStage m i (s + 1)).symm u w]
          exact hmixed w u (Ne.symm huw) hiw hiu hw_tri hu_tri
        · have h_out : ((u == vi || u == b1 || u == b2) && (w == vi || w == b1 || w == b2)) = false := by
            have h1 : (u == vi) = false := beq_false_of_ne (fun h => hu_tri (Or.inl h))
            have h2 : (u == b1) = false := beq_false_of_ne (fun h => hu_tri (Or.inr (Or.inl h)))
            have h3 : (u == b2) = false := beq_false_of_ne (fun h => hu_tri (Or.inr (Or.inr h)))
            simp [h1, h2, h3]
          simp only [triangleToggle, huw_b, h_out, Bool.false_eq_true, ↓reduceIte]
          have hui : u.val ≠ i := fun h => hu_tri (Or.inl (Fin.ext h))
          have hwi : w.val ≠ i := fun h => hw_tri (Or.inl (Fin.ext h))
          have hu1 : u.val ≠ m + 2 * s := fun h => hu_tri (Or.inr (Or.inl (Fin.ext h)))
          have hu2 : u.val ≠ m + 2 * s + 1 := fun h => hu_tri (Or.inr (Or.inr (Fin.ext h)))
          have hw1 : w.val ≠ m + 2 * s := fun h => hw_tri (Or.inr (Or.inl (Fin.ext h)))
          have hw2 : w.val ≠ m + 2 * s + 1 := fun h => hw_tri (Or.inr (Or.inr (Fin.ext h)))
          have hui_b : (u.val == i) = false := beq_false_of_ne hui
          have hwi_b : (w.val == i) = false := beq_false_of_ne hwi
          by_cases hum : u.val < m <;> by_cases hwm : w.val < m
          · have hunm : ¬ (m ≤ u.val) := by omega
            have hwnm : ¬ (m ≤ w.val) := by omega
            simp [kmmStage, huw_b, hiu, hiw, hum, hwm, hunm, hwnm]
          · have hwm' : m ≤ w.val := by omega
            have hunm : ¬ (m ≤ u.val) := by omega
            simp [kmmStage, huw_b, hiu, hiw, hum, hwm, hui, hwm', hunm]
          · have hum' : m ≤ u.val := by omega
            have hwnm : ¬ (m ≤ w.val) := by omega
            simp [kmmStage, huw_b, hiu, hiw, hum, hwm, hwi, hum', hwnm]
          · have hum' : m ≤ u.val := by omega
            have hwm' : m ≤ w.val := by omega
            simp only [kmmStage, huw_b, hiu, hiw, hum, hwm, hum', hwm', decide_true,
              decide_false, Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            by_cases hu_s : u.val - m < 2 * s <;> by_cases hw_s : w.val - m < 2 * s
            · simp [hu_s, hw_s, show u.val - m < 2 * (s + 1) by omega,
                show w.val - m < 2 * (s + 1) by omega]
            · simp [hu_s, hw_s, show u.val - m < 2 * (s + 1) by omega,
                show ¬ (w.val - m < 2 * (s + 1)) by omega]
            · simp [hu_s, hw_s, show ¬ (u.val - m < 2 * (s + 1)) by omega,
                show w.val - m < 2 * (s + 1) by omega]
            · simp [hu_s, hw_s, show ¬ (u.val - m < 2 * (s + 1)) by omega]
      · have h_out : ((u == vi || u == b1 || u == b2) && (w == vi || w == b1 || w == b2)) = false := by
          have h1 : (w == vi) = false := beq_false_of_ne (fun h => hiw (by rw [h]; exact Nat.le_refl i))
          have h2 : (w == b1) = false := beq_false_of_ne (fun h => hiw (by rw [h]; simp [b1]; omega))
          have h3 : (w == b2) = false := beq_false_of_ne (fun h => hiw (by rw [h]; simp [b2]; omega))
          simp [h1, h2, h3]
        simp only [triangleToggle, huw_b, h_out, Bool.false_eq_true, ↓reduceIte]
        simp only [kmmStage, huw_b, hiw, decide_false, Bool.not_false, Bool.or_true,
          Bool.false_eq_true, ↓reduceIte]
      · have h_out : ((u == vi || u == b1 || u == b2) && (w == vi || w == b1 || w == b2)) = false := by
          have h1 : (u == vi) = false := beq_false_of_ne (fun h => hiu (by rw [h]; exact Nat.le_refl i))
          have h2 : (u == b1) = false := beq_false_of_ne (fun h => hiu (by rw [h]; simp [b1]; omega))
          have h3 : (u == b2) = false := beq_false_of_ne (fun h => hiu (by rw [h]; simp [b2]; omega))
          simp [h1, h2, h3]
        simp only [triangleToggle, huw_b, h_out, Bool.false_eq_true, ↓reduceIte]
        simp only [kmmStage, huw_b, hiu, decide_false, Bool.not_false, Bool.true_or,
          Bool.false_eq_true, ↓reduceIte]
      · have h_out : ((u == vi || u == b1 || u == b2) && (w == vi || w == b1 || w == b2)) = false := by
          have h1 : (u == vi) = false := beq_false_of_ne (fun h => hiu (by rw [h]; exact Nat.le_refl i))
          have h2 : (u == b1) = false := beq_false_of_ne (fun h => hiu (by rw [h]; simp [b1]; omega))
          have h3 : (u == b2) = false := beq_false_of_ne (fun h => hiu (by rw [h]; simp [b2]; omega))
          simp [h1, h2, h3]
        simp only [triangleToggle, huw_b, h_out, Bool.false_eq_true, ↓reduceIte]
        simp only [kmmStage, huw_b, hiu, decide_false, Bool.not_false, Bool.true_or,
          Bool.false_eq_true, ↓reduceIte]
  cases hT : triangleToggle (kmmStage m i s) vi b1 b2 hvi_act hb1_act hb2_act
  cases hK : kmmStage m i (s + 1)
  simp only [hT, hK] at hact hadj
  subst hact; subst hadj; rfl

/-- Exact Upper Bound for `K_{m,m}`: for all `m ≥ 3`, `AncillaUnlockable (completeBipartite m) (m * ((m - 2) / 2))`. -/
theorem completeBipartite_ancilla_upper (m : Nat) (hm : 3 ≤ m) :
    AncillaUnlockable (completeBipartite m) (m * ((m - 2) / 2)) := by
  let t := (m - 2) / 2
  have ht2 : 2 * t ≤ m := by omega
  have htail : m - 2 * t ≤ 3 := by omega
  have hbase : ActiveAncillaUnlockable (kmmStage m m 0) 0 := by
    apply activeAncillaUnlockable_of_mod2Reducible
    have hdeg2_red : ∀ (r : Nat) (H : ActiveGraph (2 * m)),
        activeCount H = r → (∀ v, deg H v ≤ 2) → Mod2Reducible H := by
      intro r
      induction r with
      | zero =>
        intro H hr _
        exact Mod2Reducible.empty H ((countFin_eq_zero_iff H.active).mp hr)
      | succ r' ih =>
        intro H hr hmax2
        have hpos : 0 < countFin H.active := by unfold activeCount at hr; omega
        obtain ⟨v, hv⟩ := (countFin_pos_iff H.active).mp hpos
        have hdv : deg H v ≤ 2 := hmax2 v
        apply Mod2Reducible.step H v hv (by omega)
        apply ih (reduceStep H v) (by have := activeCount_reduceStep H v hv; omega)
        intro u
        by_cases huv : u = v
        · subst huv
          have hz : deg (reduceStep H u) u = 0 := countFin_eq_zero _ (fun w => by simp [reduceStep])
          omega
        · cases hauv : H.adj u v
          · have hle : deg (reduceStep H v) u ≤ deg H u := by
              apply countFin_mono; intro w hw
              by_cases hwv : w = v
              · simp [reduceStep, hwv] at hw
              · by_cases huw : u = w
                · simp [reduceStep, huw] at hw
                · have huv_b : (u == v) = false := beq_false_of_ne huv
                  have hwv_b : (w == v) = false := beq_false_of_ne hwv
                  have huw_b : (u == w) = false := beq_false_of_ne huw
                  simp only [reduceStep, huv_b, hwv_b, huw_b, Bool.or_false,
                    Bool.false_eq_true, ↓reduceIte, hauv, Bool.false_and] at hw
                  exact hw
            exact Nat.le_trans hle (hmax2 u)
          · have hv_adj_u : H.adj v u = true := H.symm u v ▸ hauv
            have hv_other : countFin (fun w => H.adj v w && !decide (w = u)) ≤ 1 := by
              have hsp := countFin_split (fun w => H.adj v w) (fun w => decide (w = u))
              have h1 : countFin (fun w => H.adj v w && decide (w = u)) = 1 := by
                rw [countFin_congr _ (fun w => decide (w = u)) (fun w => by
                  by_cases hwu : w = u
                  · subst hwu; simp [hv_adj_u]
                  · simp [hwu])]
                exact countFin_single u
              unfold deg at hdv; omega
            have hloss : countFin (fun w => H.adj u w && !decide (w = v)) + 1 = deg H u := by
              have hsp := countFin_split (fun w => H.adj u w) (fun w => decide (w = v))
              have h1 : countFin (fun w => H.adj u w && decide (w = v)) = 1 := by
                rw [countFin_congr _ (fun w => decide (w = v)) (fun w => by
                  by_cases hwv : w = v
                  · subst hwv; simp [hauv]
                  · simp [hwv])]
                exact countFin_single v
              unfold deg; omega
            have hle : deg (reduceStep H v) u ≤
                countFin (fun w => H.adj u w && !decide (w = v)) +
                countFin (fun w => H.adj v w && !decide (w = u)) := by
              unfold deg
              calc countFin (fun w => (reduceStep H v).adj u w)
                  ≤ countFin (fun w => (H.adj u w && !decide (w = v)) || (H.adj v w && !decide (w = u))) := by
                    apply countFin_mono; intro w hw
                    by_cases hwv : w = v
                    · simp [reduceStep, hwv] at hw
                    · by_cases huw : u = w
                      · simp [reduceStep, huw] at hw
                      · have huv_b : (u == v) = false := beq_false_of_ne huv
                        have hwv_b : (w == v) = false := beq_false_of_ne hwv
                        have huw_b : (u == w) = false := beq_false_of_ne huw
                        simp only [reduceStep, huv_b, hwv_b, huw_b, Bool.or_false,
                          Bool.false_eq_true, ↓reduceIte, hauv, Bool.true_and] at hw
                        cases hwv_adj : H.adj w v
                        · rw [hwv_adj] at hw; simp at hw
                          simp [hw, hwv]
                        · have hvw : H.adj v w = true := H.symm w v ▸ hwv_adj
                          simp [hvw, Ne.symm huw]
                _ ≤ countFin (fun w => H.adj u w && !decide (w = v)) +
                    countFin (fun w => H.adj v w && !decide (w = u)) := countFin_or_le _ _
            have hdu : deg H u ≤ 2 := hmax2 u
            omega
    apply hdeg2_red (activeCount (kmmStage m m 0)) (kmmStage m m 0) rfl
    intro v
    by_cases hvm : m ≤ v.val
    · let x := v.val - m
      by_cases hxt : x < 2 * t
      · let y0 := if x % 2 = 0 then x + 1 else x - 1
        have hy0_lt : m + y0 < 2 * m := by dsimp only [y0]; split <;> omega
        unfold deg
        calc countFin (fun w : Fin (2 * m) => (kmmStage m m 0).adj v w)
            ≤ countFin (fun w : Fin (2 * m) => decide (w = ⟨m + y0, hy0_lt⟩)) := by
              apply countFin_mono; intro w hw
              by_cases hvw : v = w
              · simp [kmmStage, hvw] at hw
              · by_cases hwm : m ≤ w.val
                · have hvw_b : (v == w) = false := beq_false_of_ne hvw
                  have hvlt : ¬ (v.val < m) := by omega
                  have hwlt : ¬ (w.val < m) := by omega
                  simp only [kmmStage, hvw_b, hvm, hwm, hvlt, hwlt, decide_true, decide_false,
                    Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_and,
                    Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.not_lt_zero,
                    Bool.and_false, Bool.bne_false] at hw
                  have hpat : patB m x (w.val - m) = true := (Bool.and_eq_true _ _ |>.mp hw).2
                  unfold patB at hpat
                  have hne_xy : (x == w.val - m) = false := by
                    simp only [beq_eq_false_iff_ne]; intro heq; exact hvw (Fin.ext (by omega))
                  simp only [hne_xy, Bool.false_eq_true, ↓reduceIte] at hpat
                  have hyt : w.val - m < 2 * t := by
                    by_cases hlt' : w.val - m < 2 * t
                    · exact hlt'
                    · exfalso
                      have hnx2 : ¬ (2 * t ≤ x) := by omega
                      simp only [t, hxt, hlt', hnx2, decide_true, decide_false,
                        Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpat
                  simp only [t, hxt, hyt, decide_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hpat
                  simp only [decide_eq_true_eq]
                  exact Fin.ext (by dsimp only [y0, x]; split <;> omega)
                · have hvw_b : (v == w) = false := beq_false_of_ne hvw
                  simp [kmmStage, hvw_b, hwm] at hw
          _ = 1 := countFin_single _
          _ ≤ 2 := by omega
      · unfold deg
        have hle_tail : countFin (fun w : Fin (2 * m) => (kmmStage m m 0).adj v w) ≤
            countFin (fun w : Fin (2 * m) =>
              decide (m + 2 * t ≤ w.val) && !decide (w = v)) := by
          apply countFin_mono; intro w hw
          by_cases hvw : v = w
          · simp [kmmStage, hvw] at hw
          · by_cases hwm : m ≤ w.val
            · have hvw_b : (v == w) = false := beq_false_of_ne hvw
              have hvlt : ¬ (v.val < m) := by omega
              have hwlt : ¬ (w.val < m) := by omega
              simp only [kmmStage, hvw_b, hvm, hwm, hvlt, hwlt, decide_true, decide_false,
                Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.not_lt_zero,
                Bool.and_false, Bool.bne_false] at hw
              have hpat : patB m x (w.val - m) = true := (Bool.and_eq_true _ _ |>.mp hw).2
              unfold patB at hpat
              have hne_xy : (x == w.val - m) = false := by
                simp only [beq_eq_false_iff_ne]; intro heq; exact hvw (Fin.ext (by omega))
              have hxge : 2 * t ≤ x := by omega
              have hnx : ¬ (x < 2 * t) := hxt
              simp only [t, hne_xy, Bool.false_eq_true, ↓reduceIte, hnx, decide_false, Bool.false_and,
                hxge, decide_true, Bool.true_and] at hpat
              have hyge : 2 * t ≤ w.val - m := by
                by_cases hge' : 2 * t ≤ w.val - m
                · exact hge'
                · exfalso
                  simp only [t, hge', decide_false, Bool.false_eq_true, ↓reduceIte] at hpat
              simp [Ne.symm hvw]; omega
            · have hvw_b : (v == w) = false := beq_false_of_ne hvw
              simp [kmmStage, hvw_b, hwm] at hw
        have htail_cnt : countFin (fun w : Fin (2 * m) => decide (m + 2 * t ≤ w.val)) ≤ 3 := by
          have hsub : countFin (fun w : Fin (2 * m) => decide (m + 2 * t ≤ w.val)) ≤
              countFin (fun w : Fin (2 * m) =>
                (decide (w.val = m + 2 * t) || decide (w.val = m + 2 * t + 1)) ||
                decide (w.val = m + 2 * t + 2)) := by
            apply countFin_mono; intro w hw
            simp only [decide_eq_true_eq, Bool.or_eq_true] at hw ⊢; omega
          have hc : ∀ c : Nat, countFin (fun w : Fin (2 * m) => decide (w.val = c)) ≤ 1 := by
            intro c
            by_cases hlt : c < 2 * m
            · rw [countFin_congr _ (fun w => decide (w = ⟨c, hlt⟩)) (fun w => by simp [Fin.ext_iff])]
              rw [countFin_single]; exact Nat.le_refl 1
            · rw [countFin_eq_zero _ (fun w => by simp only [decide_eq_false_iff_not]; omega)]
              exact Nat.zero_le 1
          calc countFin (fun w : Fin (2 * m) => decide (m + 2 * t ≤ w.val))
              ≤ _ := hsub
            _ ≤ countFin (fun w : Fin (2 * m) =>
                  decide (w.val = m + 2 * t) || decide (w.val = m + 2 * t + 1)) +
                countFin (fun w : Fin (2 * m) => decide (w.val = m + 2 * t + 2)) := countFin_or_le _ _
            _ ≤ (countFin (fun w : Fin (2 * m) => decide (w.val = m + 2 * t)) +
                countFin (fun w : Fin (2 * m) => decide (w.val = m + 2 * t + 1))) +
                countFin (fun w : Fin (2 * m) => decide (w.val = m + 2 * t + 2)) :=
                Nat.add_le_add_right (countFin_or_le _ _) _
            _ ≤ (1 + 1) + 1 := Nat.add_le_add (Nat.add_le_add (hc _) (hc _)) (hc _)
            _ = 3 := rfl
        have hv_in : decide (m + 2 * t ≤ v.val) = true := by simp; omega
        have hsp := countFin_split (fun w : Fin (2 * m) => decide (m + 2 * t ≤ w.val)) (fun w => decide (w = v))
        have hv1 : countFin (fun w : Fin (2 * m) => decide (m + 2 * t ≤ w.val) && decide (w = v)) = 1 := by
          rw [countFin_congr _ (fun w => decide (w = v)) (fun w => by
            by_cases hwv : w = v
            · subst hwv; simp [hv_in]
            · simp [hwv])]
          exact countFin_single v
        omega
    · have hz : deg (kmmStage m m 0) v = 0 := by
        apply countFin_eq_zero; intro w
        by_cases hvw : v = w
        · simp [kmmStage, hvw]
        · have hvw_b : (v == w) = false := beq_false_of_ne hvw
          simp [kmmStage, hvw_b, hvm]
      omega
  have houter : ∀ d : Nat, d ≤ m → ActiveAncillaUnlockable (kmmStage m (m - d) 0) (d * t) := by
    intro d
    induction d with
    | zero => intro _; simpa using hbase
    | succ d' ihd =>
      intro hd
      let i := m - (d' + 1)
      have hi_lt : i < m := by omega
      have hi_succ : i + 1 = m - d' := by omega
      have hnext_i : ActiveAncillaUnlockable (kmmStage m (i + 1) 0) (d' * t) := by
        rw [hi_succ]; exact ihd (by omega)
      have hstep_t : ActiveAncillaUnlockable (kmmStage m i t) (d' * t) := by
        let vi : Fin (2 * m) := ⟨i, by omega⟩
        have hvi_act : (kmmStage m i t).active vi = true := by simp [kmmStage, vi]
        have hvi_deg : deg (kmmStage m i t) vi ≤ 3 := by
          unfold deg
          have hsub : countFin (fun w : Fin (2 * m) => (kmmStage m i t).adj vi w) ≤
              countFin (fun w : Fin (2 * m) => decide (m + 2 * t ≤ w.val)) := by
            apply countFin_mono; intro w hw
            by_cases hvw : vi = w
            · simp [kmmStage, hvw] at hw
            · have hvw_b : (vi == w) = false := beq_false_of_ne hvw
              have hvi_le : i ≤ vi.val := Nat.le_refl i
              have hvi_lt : vi.val < m := hi_lt
              by_cases hwm : m ≤ w.val
              · have hwi : i ≤ w.val := by omega
                simp only [kmmStage, vi, hvw_b, hvi_le, hwi, hvi_lt, hwm, decide_true,
                  Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
                  beq_self_eq_true, decide_eq_true_eq] at hw ⊢
                omega
              · have hwlt : w.val < m := by omega
                have hvinm : ¬ (m ≤ vi.val) := by simp [vi]; omega
                simp [kmmStage, vi, hvw_b, hvi_le, hvi_lt, hwm, hwlt, hvinm] at hw
          have htail_cnt : countFin (fun w : Fin (2 * m) => decide (m + 2 * t ≤ w.val)) ≤ 3 := by
            have hc : ∀ c : Nat, countFin (fun w : Fin (2 * m) => decide (w.val = c)) ≤ 1 := by
              intro c
              by_cases hlt : c < 2 * m
              · rw [countFin_congr _ (fun w => decide (w = ⟨c, hlt⟩)) (fun w => by simp [Fin.ext_iff])]
                rw [countFin_single]; exact Nat.le_refl 1
              · rw [countFin_eq_zero _ (fun w => by simp only [decide_eq_false_iff_not]; omega)]
                exact Nat.zero_le 1
            have hle3 : countFin (fun w : Fin (2 * m) => decide (m + 2 * t ≤ w.val)) ≤
                countFin (fun w : Fin (2 * m) =>
                  (decide (w.val = m + 2 * t) || decide (w.val = m + 2 * t + 1)) ||
                  decide (w.val = m + 2 * t + 2)) := by
              apply countFin_mono; intro w hw
              simp only [decide_eq_true_eq, Bool.or_eq_true] at hw ⊢; omega
            calc countFin (fun w : Fin (2 * m) => decide (m + 2 * t ≤ w.val))
                ≤ _ := hle3
              _ ≤ countFin (fun w : Fin (2 * m) =>
                    decide (w.val = m + 2 * t) || decide (w.val = m + 2 * t + 1)) +
                  countFin (fun w : Fin (2 * m) => decide (w.val = m + 2 * t + 2)) := countFin_or_le _ _
              _ ≤ (countFin (fun w : Fin (2 * m) => decide (w.val = m + 2 * t)) +
                  countFin (fun w : Fin (2 * m) => decide (w.val = m + 2 * t + 1))) +
                  countFin (fun w : Fin (2 * m) => decide (w.val = m + 2 * t + 2)) :=
                  Nat.add_le_add_right (countFin_or_le _ _) _
              _ ≤ (1 + 1) + 1 := Nat.add_le_add (Nat.add_le_add (hc _) (hc _)) (hc _)
              _ = 3 := rfl
          omega
        apply activeAncillaUnlockable_of_step vi hvi_act hvi_deg
        rw [kmmStage_reduce_eq m i hm hi_lt]
        exact hnext_i
      have hinner : ∀ q : Nat, q ≤ t → ActiveAncillaUnlockable (kmmStage m i (t - q)) (d' * t + q) := by
        intro q
        induction q with
        | zero => intro _; simpa using hstep_t
        | succ q' ihq =>
          intro hq
          let s := t - (q' + 1)
          have hs_lt : s < t := by omega
          have hs_succ : s + 1 = t - q' := by omega
          have hnext_s : ActiveAncillaUnlockable (kmmStage m i (s + 1)) (d' * t + q') := by
            rw [hs_succ]; exact ihq (by omega)
          let vi : Fin (2 * m) := ⟨i, by omega⟩
          let b1 : Fin (2 * m) := ⟨m + 2 * s, by omega⟩
          let b2 : Fin (2 * m) := ⟨m + 2 * s + 1, by omega⟩
          have hvi_act : (kmmStage m i s).active vi = true := by simp [kmmStage, vi]
          have hb1_act : (kmmStage m i s).active b1 = true := by simp [kmmStage, b1]; omega
          have hb2_act : (kmmStage m i s).active b2 = true := by simp [kmmStage, b2]; omega
          have htri_next : ActiveAncillaUnlockable
              (triangleToggle (kmmStage m i s) vi b1 b2 hvi_act hb1_act hb2_act) (d' * t + q') := by
            rw [kmmStage_triangleToggle_eq m i s hm hi_lt hs_lt hvi_act hb1_act hb2_act]
            exact hnext_s
          exact activeAncillaUnlockable_of_triangleToggle vi b1 b2 hvi_act hb1_act hb2_act htri_next
      have h0 := hinner t (Nat.le_refl t)
      have hsub0 : t - t = 0 := Nat.sub_self t
      have hmul : d' * t + t = (d' + 1) * t := by rw [Nat.add_mul, Nat.one_mul]
      rw [hsub0, hmul] at h0
      exact h0
  have hall := houter m (Nat.le_refl m)
  have hsubm : m - m = 0 := Nat.sub_self m
  rw [hsubm] at hall
  have hinit : kmmStage m 0 0 = (completeBipartite m).toActive := by
    have hact : (kmmStage m 0 0).active = (completeBipartite m).toActive.active := by
      funext u; simp [kmmStage]
    have hadj : (kmmStage m 0 0).adj = (completeBipartite m).toActive.adj := by
      funext u w
      by_cases huw : u = w
      · subst huw; simp [kmmStage, (completeBipartite m).loopless]
      · have huw_b : (u == w) = false := beq_false_of_ne huw
        by_cases hum : u.val < m <;> by_cases hwm : w.val < m
        · simp [kmmStage, completeBipartite, huw_b, hum, hwm,
            show ¬ (m ≤ u.val) by omega, show ¬ (m ≤ w.val) by omega]
        · by_cases hu0 : u.val = 0 <;>
            simp [kmmStage, completeBipartite, huw, hum, hwm, hu0,
              show m ≤ w.val by omega, show ¬ (m ≤ u.val) by omega]
        · by_cases hw0 : w.val = 0 <;>
            simp [kmmStage, completeBipartite, huw, hum, hwm, hw0,
              show m ≤ u.val by omega, show ¬ (m ≤ w.val) by omega]
        · simp [kmmStage, completeBipartite, huw_b, hum, hwm,
            show m ≤ u.val by omega, show m ≤ w.val by omega]
    cases hK : kmmStage m 0 0
    cases hC : (completeBipartite m).toActive
    simp only [hK, hC] at hact hadj
    subst hact; subst hadj; rfl
  rw [hinit] at hall
  exact ancillaUnlockable_of_active hall

/-! ## 7. Non-Planar `tw = 3` Witness (`K_{3,3}`) & Planar `tw = 4` Phase Transition (`octaChain`) -/

/-- `K_{3,3}` (`completeBipartite 3`) has elimination width `≤ 3` (hence `tw(K_{3,3}) ≤ 3`). -/
theorem k33_elimWidth3 : ElimWidthAtMost 3 (completeBipartite 3).toActive := by
  -- Eliminate `0, 1, 2` (each has degree 3), then `3, 4, 5` (at most 2, 1, 0 remaining vertices)
  apply ElimWidthAtMost.step _ ⟨0, by decide⟩ rfl (by decide)
  apply ElimWidthAtMost.step _ ⟨1, by decide⟩ rfl (by decide)
  apply ElimWidthAtMost.step _ ⟨2, by decide⟩ rfl (by decide)
  apply ElimWidthAtMost.step _ ⟨3, by decide⟩ rfl (by decide)
  apply ElimWidthAtMost.step _ ⟨4, by decide⟩ rfl (by decide)
  apply ElimWidthAtMost.step _ ⟨5, by decide⟩ rfl (by decide)
  apply ElimWidthAtMost.empty
  intro v; revert v; decide

/-- Non-planar `K_{3,3}` is `mod2-YD`-reducible (`u(K_{3,3}) = 0`) as a corollary of Theorem 2a. -/
theorem k33_mod2Reducible : Mod2Reducible (completeBipartite 3).toActive :=
  elimWidth3_mod2Reducible (completeBipartite 3) k33_elimWidth3

/-- Every planar octahedron chain `octaChain k` (`n = 6k`) has chordal elimination width `≤ 4`! -/
theorem octaChain_elimWidth4 (k : Nat) : ElimWidthAtMost 4 (octaChain k).toActive := by
  -- Eliminate all interior vertices `u.val % 6 ≠ 0` first (always keeping block-isolation:
  -- no edge ever connects an interior vertex to another block, and inside block `b` the first
  -- interior vertex has `deg ≤ 4` while every subsequent interior vertex has `≤ 4` other active
  -- vertices in its block!). Once all interior vertices are gone, only bridge vertices `u.val % 6 = 0`
  -- remain, forming a path of max degree `≤ 2 ≤ 4`!
  have haux : ∀ (r : Nat) (H : ActiveGraph (6 * k)),
      activeCount H = r →
      (∀ u w, H.adj u w = true → u.val / 6 = w.val / 6 ∨
        (u.val % 6 = 0 ∧ w.val % 6 = 0 ∧ (u.val / 6 + 1 = w.val / 6 ∨ w.val / 6 + 1 = u.val / 6))) →
      (∀ u, u.val % 6 ≠ 0 → H.active u = true → deg H u ≤ 4) →
      ElimWidthAtMost 4 H := by
    intro r
    induction r with
    | zero =>
      intro H hr _ _
      exact ElimWidthAtMost.empty H ((countFin_eq_zero_iff H.active).mp hr)
    | succ r' ih =>
      intro H hr hiso hdeg4
      by_cases hex : ∃ v : Fin (6 * k), H.active v = true ∧ v.val % 6 ≠ 0
      · obtain ⟨v, hv, hv0⟩ := hex
        have hdv : deg H v ≤ 4 := hdeg4 v hv0 hv
        apply ElimWidthAtMost.step H v hv hdv
        apply ih (chordalStep H v) (by have := activeCount_chordalStep H v hv; omega)
        · -- Block isolation preserved: `v` only has neighbors in its own block `v.val / 6`!
          intro u w hadj
          by_cases huv : u = v
          · simp [chordalStep, huv] at hadj
          · by_cases hwv : w = v
            · simp [chordalStep, hwv] at hadj
            · by_cases huw : u = w
              · simp [chordalStep, huw] at hadj
              · have huv_b : (u == v) = false := beq_false_of_ne huv
                have hwv_b : (w == v) = false := beq_false_of_ne hwv
                have huw_b : (u == w) = false := beq_false_of_ne huw
                simp only [chordalStep, huv_b, hwv_b, huw_b, Bool.or_false,
                  Bool.false_eq_true, ↓reduceIte] at hadj
                rcases Bool.or_eq_true _ _ |>.mp hadj with h1 | h23
                · exact hiso u w h1
                · rcases Bool.and_eq_true _ _ |>.mp h23 with ⟨h2, h3⟩
                  have hbu : u.val / 6 = v.val / 6 := by
                    rcases hiso u v h2 with h | ⟨_, hvz, _⟩
                    · exact h
                    · exact absurd hvz hv0
                  have hbw : w.val / 6 = v.val / 6 := by
                    rcases hiso w v h3 with h | ⟨_, hvz, _⟩
                    · exact h
                    · exact absurd hvz hv0
                  exact Or.inl (hbu.trans hbw.symm)
        · -- Degree `≤ 4` preserved for every remaining active interior vertex `u`!
          intro u hu0 huact
          by_cases hbu : u.val / 6 = v.val / 6
          · -- Same block as `v`: `v` is now inactive, so at most 4 other active vertices remain in block `u.val / 6`!
            unfold deg
            let pBlk : Fin (6 * k) → Bool := fun w => decide (w.val / 6 = u.val / 6)
            have hle : countFin (fun w : Fin (6 * k) => (chordalStep H v).adj u w) ≤
                countFin (fun w : Fin (6 * k) => pBlk w && !decide (w = u) && !decide (w = v)) := by
              apply countFin_mono; intro w hw
              have hwu : w ≠ u := fun h => by subst h; rw [(chordalStep H v).loopless] at hw; cases hw
              have hwv : w ≠ v := fun h => by subst h; simp [chordalStep] at hw
              have hbw : w.val / 6 = u.val / 6 := by
                have huv : u ≠ v := fun h => by subst h; simp [chordalStep] at huact
                have huv_b : (u == v) = false := beq_false_of_ne huv
                have hwv_b : (w == v) = false := beq_false_of_ne hwv
                have huw_b : (u == w) = false := beq_false_of_ne (Ne.symm hwu)
                simp only [chordalStep, huv_b, hwv_b, huw_b, Bool.or_false,
                  Bool.false_eq_true, ↓reduceIte] at hw
                rcases Bool.or_eq_true _ _ |>.mp hw with h1 | h23
                · rcases hiso u w h1 with h | ⟨huz, _, _⟩
                  · exact h.symm
                  · exact absurd huz hu0
                · rcases Bool.and_eq_true _ _ |>.mp h23 with ⟨_, h3⟩
                  rcases hiso w v h3 with h | ⟨_, hvz, _⟩
                  · exact h.trans hbu.symm
                  · exact absurd hvz hv0
              simp [pBlk, hbw, hwu, hwv]
            -- Count of vertices in block `b = u.val / 6` is 6; removing `u` and `v` (distinct, both in block `b`) leaves `4`!
            have huv : u ≠ v := fun h => by subst h; simp [chordalStep] at huact
            have hblk6 : countFin pBlk ≤ 6 := by
              let b := u.val / 6
              have hsub : countFin pBlk ≤
                  countFin (fun w : Fin (6 * k) =>
                    ((decide (w.val = 6 * b) || decide (w.val = 6 * b + 1)) ||
                     (decide (w.val = 6 * b + 2) || decide (w.val = 6 * b + 3))) ||
                    (decide (w.val = 6 * b + 4) || decide (w.val = 6 * b + 5))) := by
                apply countFin_mono; intro w hw
                simp only [pBlk, decide_eq_true_eq, Bool.or_eq_true] at hw ⊢
                omega
              have hc : ∀ c : Nat, countFin (fun w : Fin (6 * k) => decide (w.val = c)) ≤ 1 := by
                intro c
                by_cases hlt : c < 6 * k
                · rw [countFin_congr _ (fun w => decide (w = ⟨c, hlt⟩)) (fun w => by simp [Fin.ext_iff])]
                  rw [countFin_single]; exact Nat.le_refl 1
                · rw [countFin_eq_zero _ (fun w => by simp only [decide_eq_false_iff_not]; omega)]
                  exact Nat.zero_le 1
              have h01 : countFin (fun w : Fin (6 * k) => decide (w.val = 6 * b) || decide (w.val = 6 * b + 1)) ≤ 2 :=
                Nat.le_trans (countFin_or_le _ _) (Nat.add_le_add (hc _) (hc _))
              have h23 : countFin (fun w : Fin (6 * k) => decide (w.val = 6 * b + 2) || decide (w.val = 6 * b + 3)) ≤ 2 :=
                Nat.le_trans (countFin_or_le _ _) (Nat.add_le_add (hc _) (hc _))
              have h45 : countFin (fun w : Fin (6 * k) => decide (w.val = 6 * b + 4) || decide (w.val = 6 * b + 5)) ≤ 2 :=
                Nat.le_trans (countFin_or_le _ _) (Nat.add_le_add (hc _) (hc _))
              have h03 : countFin (fun w : Fin (6 * k) =>
                  (decide (w.val = 6 * b) || decide (w.val = 6 * b + 1)) ||
                  (decide (w.val = 6 * b + 2) || decide (w.val = 6 * b + 3))) ≤ 4 :=
                Nat.le_trans (countFin_or_le _ _) (Nat.add_le_add h01 h23)
              exact Nat.le_trans hsub (Nat.le_trans (countFin_or_le _ _) (Nat.add_le_add h03 h45))
            have hsp1 := countFin_split pBlk (fun w => decide (w = u))
            have h1 : countFin (fun w => pBlk w && decide (w = u)) = 1 := by
              rw [countFin_congr _ (fun w => decide (w = u)) (fun w => by
                by_cases hw : w = u
                · subst hw; simp [pBlk]
                · simp [hw])]
              exact countFin_single u
            have hsp2 := countFin_split (fun w => pBlk w && !decide (w = u)) (fun w => decide (w = v))
            have h2 : countFin (fun w => (pBlk w && !decide (w = u)) && decide (w = v)) = 1 := by
              rw [countFin_congr _ (fun w => decide (w = v)) (fun w => by
                by_cases hw : w = v
                · subst hw; simp [pBlk, hbu, Ne.symm huv]
                · simp [hw])]
              exact countFin_single v
            omega
          · -- Different block from `v`: `u` is NOT adjacent to `v`, so its neighborhood is unchanged!
            have huv : u ≠ v := fun h => hbu (by rw [h])
            have hno_uv : H.adj u v = false := by
              cases h : H.adj u v
              · rfl
              · rcases hiso u v h with h1 | ⟨huz, _, _⟩
                · exact absurd h1 hbu
                · exact absurd huz hu0
            have hle : deg (chordalStep H v) u ≤ deg H u := by
              apply countFin_mono; intro w hw
              by_cases hwv : w = v
              · simp [chordalStep, hwv] at hw
              · by_cases huw : u = w
                · simp [chordalStep, huw] at hw
                · have huv_b : (u == v) = false := beq_false_of_ne huv
                  have hwv_b : (w == v) = false := beq_false_of_ne hwv
                  have huw_b : (u == w) = false := beq_false_of_ne huw
                  simp only [chordalStep, huv_b, hwv_b, huw_b, Bool.or_false,
                    Bool.false_eq_true, ↓reduceIte, hno_uv, Bool.false_and, Bool.or_false] at hw
                  exact hw
            have huactH : H.active u = true := by
              simp [chordalStep, huv] at huact; exact huact
            exact Nat.le_trans hle (hdeg4 u hu0 huactH)
      · -- No active interior vertices remain: pick the minimum-index active vertex `vmin` (deg ≤ 1)!
        have hpos : 0 < countFin H.active := by unfold activeCount at hr; omega
        obtain ⟨v, hv⟩ := (countFin_pos_iff H.active).mp hpos
        have hmin_ex : ∃ vmin : Fin (6 * k), H.active vmin = true ∧
            ∀ w : Fin (6 * k), H.active w = true → vmin.val ≤ w.val := by
          have hfind : ∀ (m : Nat), (∃ u : Fin (6 * k), u.val < m ∧ H.active u = true) →
              ∃ vmin : Fin (6 * k), H.active vmin = true ∧
                ∀ w : Fin (6 * k), H.active w = true → vmin.val ≤ w.val := by
            intro m
            induction m with
            | zero => rintro ⟨u, hu, _⟩; omega
            | succ m' ihm =>
              rintro ⟨u, hu, hua⟩
              by_cases hex' : ∃ u' : Fin (6 * k), u'.val < m' ∧ H.active u' = true
              · exact ihm hex'
              · refine ⟨u, hua, fun w hw => ?_⟩
                by_cases hlt : w.val < m'
                · exact absurd ⟨w, hlt, hw⟩ hex'
                · omega
          exact hfind (6 * k) ⟨v, v.isLt, hv⟩
        obtain ⟨vmin, hvmin, hmin⟩ := hmin_ex
        have hvmin0 : vmin.val % 6 = 0 := by
          by_cases h : vmin.val % 6 = 0
          · exact h
          · exact absurd ⟨vmin, hvmin, h⟩ hex
        have hdvmin : deg H vmin ≤ 1 := by
          unfold deg
          let bv := vmin.val / 6
          have hsub : countFin (fun w : Fin (6 * k) => H.adj vmin w) ≤
              countFin (fun w : Fin (6 * k) => decide (w.val = 6 * (bv + 1))) := by
            apply countFin_mono; intro w hw
            have hwact : H.active w = true := H.adj_active_right vmin w hw
            have hw0 : w.val % 6 = 0 := by
              by_cases h : w.val % 6 = 0
              · exact h
              · exact absurd ⟨w, hwact, h⟩ hex
            have hle_vw : vmin.val ≤ w.val := hmin w hwact
            have hvw : vmin ≠ w := fun h => by subst h; rw [H.loopless] at hw; cases hw
            rcases hiso vmin w hw with hsame | ⟨_, _, h1 | h2⟩
            · exact absurd (Fin.ext (by omega)) hvw
            · simp only [decide_eq_true_eq]; omega
            · omega
          by_cases hlt : 6 * (bv + 1) < 6 * k
          · calc countFin (fun w : Fin (6 * k) => H.adj vmin w)
                ≤ countFin (fun w : Fin (6 * k) => decide (w.val = 6 * (bv + 1))) := hsub
              _ = countFin (fun w : Fin (6 * k) => decide (w = ⟨6 * (bv + 1), hlt⟩)) :=
                  countFin_congr _ _ (fun w => by simp [Fin.ext_iff])
              _ = 1 := countFin_single _
          · calc countFin (fun w : Fin (6 * k) => H.adj vmin w)
                ≤ countFin (fun w : Fin (6 * k) => decide (w.val = 6 * (bv + 1))) := hsub
              _ = 0 := countFin_eq_zero _ (fun w => by simp only [decide_eq_false_iff_not]; omega)
              _ ≤ 1 := Nat.zero_le 1
        apply ElimWidthAtMost.step H vmin hvmin (by omega)
        apply ih (chordalStep H vmin) (by have := activeCount_chordalStep H vmin hvmin; omega)
        · -- Since `deg H vmin ≤ 1`, `chordalStep` adds NO new edges!
          intro u w hadj
          by_cases huv : u = vmin
          · simp [chordalStep, huv] at hadj
          · by_cases hwv : w = vmin
            · simp [chordalStep, hwv] at hadj
            · by_cases huw : u = w
              · simp [chordalStep, huw] at hadj
              · have huv_b : (u == vmin) = false := beq_false_of_ne huv
                have hwv_b : (w == vmin) = false := beq_false_of_ne hwv
                have huw_b : (u == w) = false := beq_false_of_ne huw
                simp only [chordalStep, huv_b, hwv_b, huw_b, Bool.or_false,
                  Bool.false_eq_true, ↓reduceIte] at hadj
                rcases Bool.or_eq_true _ _ |>.mp hadj with h1 | h23
                · exact hiso u w h1
                · rcases Bool.and_eq_true _ _ |>.mp h23 with ⟨h2, h3⟩
                  exfalso
                  have h1 : H.adj vmin u = true := H.symm u vmin ▸ h2
                  have h2' : H.adj vmin w = true := H.symm w vmin ▸ h3
                  have hsp := countFin_split (fun x => H.adj vmin x) (fun x => decide (x = u))
                  have hc1 : countFin (fun x => H.adj vmin x && decide (x = u)) = 1 := by
                    rw [countFin_congr _ (fun x => decide (x = u)) (fun x => by
                      by_cases hx : x = u
                      · subst hx; simp [h1]
                      · simp [hx])]
                    exact countFin_single u
                  have hc2 : 0 < countFin (fun x => H.adj vmin x && !decide (x = u)) :=
                    (countFin_pos_iff _).mpr ⟨w, by simp [h2', Ne.symm huw]⟩
                  unfold deg at hdvmin; omega
        · intro u hu0 huact
          have huactH : H.active u = true := by
            by_cases huv : u = vmin
            · simp [chordalStep, huv] at huact
            · simp [chordalStep, huv] at huact; exact huact
          exact absurd ⟨u, huactH, hu0⟩ hex
  apply haux (6 * k) (octaChain k).toActive (countFin_all_true (6 * k))
  · intro u w h
    simp only [SimpleGraph.toActive_adj, octaChain, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h
    rcases h with ⟨h1, _⟩ | ⟨⟨h1, h2⟩, h3 | h4⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2, Or.inl h3⟩
    · exact Or.inr ⟨h1, h2, Or.inr h4⟩
  · intro u hu0 _
    -- Each interior vertex of `octaChain k` has `deg = 4` (connected to 4 vertices of its 6-vertex octahedron)
    unfold deg
    let b := u.val / 6
    let ru : Fin 6 := ⟨u.val % 6, Nat.mod_lt _ (by decide)⟩
    -- Map `w ↦ (w.val % 6)` on block `b`: `octaAdj ru` has exactly 4 `true` entries!
    have h4all : ∀ r0 : Fin 6, countFin (fun r : Fin 6 => octaAdj r0 r) = 4 := by decide
    have h4 : countFin (fun r : Fin 6 => octaAdj ru r) = 4 := h4all ru
    have hsub : countFin (fun w : Fin (6 * k) => (octaChain k).adj u w) ≤
        countFin (fun w : Fin (6 * k) =>
          decide (w.val / 6 = b) && octaAdj ru ⟨w.val % 6, Nat.mod_lt _ (by decide)⟩) := by
      apply countFin_mono; intro w hw
      simp only [octaChain, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
      rcases hw with ⟨hb, ho⟩ | ⟨⟨huz, _⟩, _⟩
      · simp [b, ru, hb, ho]
      · exact absurd huz hu0
    have hbi : countFin (fun w : Fin (6 * k) =>
        decide (w.val / 6 = b) && octaAdj ru ⟨w.val % 6, Nat.mod_lt _ (by decide)⟩) ≤
        countFin (fun r : Fin 6 => octaAdj ru r) := by
      let f : Fin 6 → Fin (6 * k) := fun r => ⟨6 * b + r.val, by omega⟩
      have hle_sum : countFin (fun w : Fin (6 * k) =>
          decide (w.val / 6 = b) && octaAdj ru ⟨w.val % 6, Nat.mod_lt _ (by decide)⟩) ≤
          sumFin (fun r : Fin 6 => if octaAdj ru r then 1 else 0) := by
        rw [← sumFin_count_indicator]
        have h1 : sumFin (fun w : Fin (6 * k) =>
            if decide (w.val / 6 = b) && octaAdj ru ⟨w.val % 6, Nat.mod_lt _ (by decide)⟩ then 1 else 0) =
            sumFin (fun w : Fin (6 * k) =>
              sumFin (fun r : Fin 6 => if decide (w = f r) && octaAdj ru r then 1 else 0)) := by
          apply sumFin_congr; intro w
          rw [sumFin_count_indicator]
          by_cases hwb : w.val / 6 = b
          · let rw0 : Fin 6 := ⟨w.val % 6, Nat.mod_lt _ (by decide)⟩
            have hw_eq : w = f rw0 := Fin.ext (by simp [f, rw0, b]; omega)
            cases ho : octaAdj ru rw0
            · simp only [hwb, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              symm; apply countFin_eq_zero; intro r
              by_cases hrf : w = f r
              · have hreq : r = rw0 := Fin.ext (by
                  have := congrArg Fin.val (hw_eq.symm.trans hrf); simp [f] at this; omega)
                subst hreq; simp [ho]
              · simp [hrf]
            · simp only [hwb, decide_true, Bool.true_and, ↓reduceIte]
              symm
              rw [countFin_congr _ (fun r => decide (r = rw0)) (fun r => by
                by_cases hreq : r = rw0
                · subst hreq; simp [hw_eq, ho]
                · have hne : w ≠ f r := fun h => hreq (Fin.ext (by
                    have := congrArg Fin.val (hw_eq.symm.trans h); simp [f] at this; omega))
                  simp [hne, hreq])]
              exact countFin_single rw0
          · simp only [hwb, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            symm; apply countFin_eq_zero; intro r
            have hne : w ≠ f r := fun h => hwb (by
              have := congrArg Fin.val h; simp [f] at this; omega)
            simp [hne]
        rw [h1, sumFin_swap]
        apply sumFin_mono; intro r
        rw [sumFin_count_indicator]
        cases ho : octaAdj ru r
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [countFin_eq_zero _ (fun _ => rfl)]; exact Nat.le_refl 0
        · simp only [Bool.and_true, ↓reduceIte]
          rw [countFin_single (f r)]; exact Nat.le_refl 1
      rw [sumFin_count_indicator] at hle_sum
      exact hle_sum
    have hdeg_eq : countFin (fun w : Fin (6 * k) => (octaChain k).toActive.adj u w) =
        countFin (fun w : Fin (6 * k) => (octaChain k).adj u w) := rfl
    omega

/-- Planar `tw = 4` upper bound for `octaChain k` (`n = 6k`) via Theorem 1:
    `AncillaUnlockable (octaChain k) (6 * k - 4)` (paired with `octa_chain_linear_lower_bound`: `k ≤ 3 * m`). -/
theorem octaChain_ancilla_upper (k : Nat) :
    AncillaUnlockable (octaChain k) (6 * k - 4) := by
  have h := elimWidth_ancillaUnlockable (octaChain k) (octaChain_elimWidth4 k)
  simpa using h

/-! ## 8. Exact `F₂` Off-Diagonal Principal Schur Complement Equivalence -/

/-- Off-diagonal principal Schur complement over `F₂` (`Bool` with `xor` / `&&`) of `A(H)` at pivot `v`. -/
def f2SchurOffDiag {n : Nat} (H : ActiveGraph n) (v : Fin n) (u w : Fin n) : Bool :=
  if u == v || w == v || u == w then false
  else xor (H.adj u w) (H.adj u v && H.adj w v)

/-- Theorem 4: Every `mod2-YD` reduction step `reduceStep H v` is identically the off-diagonal
    `F₂` principal Schur complement update `A_{uw} ⊕ (A_{uv} ∧ A_{vw})`. -/
theorem reduceStep_eq_f2_schur {n : Nat} (H : ActiveGraph n) (v u w : Fin n) :
    (reduceStep H v).adj u w = f2SchurOffDiag H v u w := by
  unfold reduceStep f2SchurOffDiag
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hwv : w = v
    · subst hwv; simp
    · by_cases huw : u = w
      · subst huw; simp
      · have huv_b : (u == v) = false := beq_false_of_ne huv
        have hwv_b : (w == v) = false := beq_false_of_ne hwv
        have huw_b : (u == w) = false := beq_false_of_ne huw
        simp only [huv_b, hwv_b, huw_b, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        cases (H.adj u v && H.adj w v) <;> cases H.adj u w <;> rfl

/-! ## 9. Mandatory Non-Vacuity Witness Examples -/

/-- Non-vacuity witness for `elimWidth3_mod2Reducible` & `elimWidth_ancillaUnlockable`:
    `K_{3,3}` satisfies `ElimWidthAtMost 3 (completeBipartite 3).toActive`. -/
example : Mod2Reducible (completeBipartite 3).toActive :=
  elimWidth3_mod2Reducible (completeBipartite 3) k33_elimWidth3

/-- Non-vacuity witness for `elimWidth_ancillaUnlockable` at `tw = 4`:
    `octaChain 2` (`n = 12`) has `ElimWidthAtMost 4` and is `8`-ancilla unlockable. -/
example : AncillaUnlockable (octaChain 2) 8 :=
  octaChain_ancilla_upper 2

/-- Non-vacuity witness for `star_localComp_complete`, `completeGraph_ancilla_upper`, and
    `completeGraph_ancilla_lower`: `K_5` is `1`-ancilla unlockable (exact!) and arises from `S_5`. -/
example : localComp (starGraph 5) ⟨0, by decide⟩ = completeGraph 5 ∧
    AncillaUnlockable (completeGraph 5) 1 :=
  ⟨star_localComp_complete 5 (by decide), completeGraph_ancilla_upper 5⟩

/-- Non-vacuity witness for `doubleStar_pivot_completeBipartite` and `completeBipartite_ancilla_upper`:
    `K_{4,4}` arises via 1 edge pivot from the tree `doubleStar 4` (`u = 0`) and is `4`-ancilla unlockable. -/
example : edgePivot (doubleStar 4) ⟨0, by decide⟩ ⟨4, by decide⟩ = completeBipartite 4 ∧
    AncillaUnlockable (completeBipartite 4) 4 :=
  ⟨doubleStar_pivot_completeBipartite 4 (by decide), completeBipartite_ancilla_upper 4 (by decide)⟩

end ReduceIt.ZXMod2Treewidth


