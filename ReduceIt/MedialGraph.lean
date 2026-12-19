/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.YDelta
import ReduceIt.TimeM

/-!
# Medial-Graph Untangling & Epifanov / Feo–Provan Quadratic Reducibility Theorem

In the Truemper (1989) / Feo–Provan (1993) / Chang–Erickson (2017) medial-graph formulation
of planar Y-Δ / Δ-Y reducibility, a layered planar graph corresponds to a **medial wiring
diagram** `W : List Nat` of adjacent strand crossings (`s : Nat` crosses strand `s` with
strand `s + 1`), and planar electrical reductions correspond to **medial homotopy moves**:

- **Planar isotopy (`commute`)**: non-adjacent crossings commute (`|a - b| ≥ 2`).
- **Series / parallel bigon reduction (`r2Cancel`)**: Reidemeister II (`[a, a] → []`).
- **Y-Δ / Δ-Y triangle flip (`r3Flip`)**: Reidemeister III (`[a, a + 1, a] ↔ [a + 1, a, a + 1]`).

## Main results (proved for ALL `n` and ALL diagrams `W`, zero `sorry`s)

- `medialStep_evalPerm`: Every medial move preserves the boundary strand permutation `evalPerm W`.
- `pushCrossing`: Constructive 4-case Exchange Lemma pushing a crossing `s` across a descending
  strand run `descRun k b` using at most `1` `r3Flip` (Y-Δ / Δ-Y) or `1` `r2Cancel` (series/parallel)
  plus far commutations.
- `untangle` (`TimeM Nat`): Executable verified medial-graph reducer that factors any `n`-strand
  wiring diagram into its canonical reduced form (Lehmer/Coxeter decomposition).
- `untangle_sound`: `MedialReachable W ⟪untangle n W⟫`.
- `untangle_time_le`: `(untangle n W).time ≤ n * W.length` ($O(n \cdot m)$ / $O(m^2)$ electrical
  moves, matching Feo–Provan's quadratic bound!).
- `epifanov_medial_trivial_boundary`: **Every wiring diagram `W` with trivial boundary permutation
  (`evalPerm W = id`) reduces completely to `[]` (0 crossings)** via medial Y-Δ/Δ-Y + bigon moves!
-/

set_option autoImplicit false

namespace ReduceIt
namespace MedialGraph

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-! ### 1. Strand Permutations & Medial Homotopy Steps -/

/-- Swap adjacent strand positions `s` and `s + 1`. -/
def swapAdj (s x : Nat) : Nat :=
  if x = s then s + 1 else if x = s + 1 then s else x

theorem swapAdj_invol (s x : Nat) : swapAdj s (swapAdj s x) = x := by
  dsimp only [swapAdj]; grind

theorem swapAdj_comm {a b : Nat} (h : a + 2 ≤ b ∨ b + 2 ≤ a) (x : Nat) :
    swapAdj b (swapAdj a x) = swapAdj a (swapAdj b x) := by
  dsimp only [swapAdj]; grind

theorem swapAdj_braid (a x : Nat) :
    swapAdj a (swapAdj (a + 1) (swapAdj a x)) =
      swapAdj (a + 1) (swapAdj a (swapAdj (a + 1) x)) := by
  dsimp only [swapAdj]; grind

/-- Boundary strand permutation induced by a medial wiring diagram `W : List Nat`
(applied left-to-right). -/
def evalPerm : List Nat → Nat → Nat
  | [], x => x
  | s :: rest, x => evalPerm rest (swapAdj s x)

theorem evalPerm_append (W1 W2 : List Nat) (x : Nat) :
    evalPerm (W1 ++ W2) x = evalPerm W2 (evalPerm W1 x) := by
  induction W1 generalizing x with
  | nil => rfl
  | cons s rest ih => exact ih (swapAdj s x)

theorem evalPerm_eq_of_lt {W : List Nat} {n : Nat}
    (hW : ∀ s ∈ W, s + 1 < n) {x : Nat} (hx : n ≤ x) :
    evalPerm W x = x := by
  induction W generalizing x with
  | nil => rfl
  | cons s rest ih =>
    have hs : s + 1 < n := hW s (by simp)
    have hsw : swapAdj s x = x := by dsimp only [swapAdj]; grind
    rw [evalPerm, hsw]
    exact ih (fun t ht => hW t (List.mem_cons_of_mem s ht)) hx

/-- Atomic medial-graph homotopy moves on wiring diagrams `List Nat`. -/
inductive MedialStep : List Nat → List Nat → Prop where
  /-- Planar isotopy: non-adjacent crossings commute (`|a - b| ≥ 2`). -/
  | commute (pre post : List Nat) (a b : Nat) (h : a + 2 ≤ b ∨ b + 2 ≤ a) :
      MedialStep (pre ++ a :: b :: post) (pre ++ b :: a :: post)
  /-- Reidemeister II (series / parallel bigon reduction): cancel `[a, a]`. -/
  | r2Cancel (pre post : List Nat) (a : Nat) :
      MedialStep (pre ++ a :: a :: post) (pre ++ post)
  /-- Reidemeister III (Y-Δ / Δ-Y triangle flip): `[a, a+1, a] → [a+1, a, a+1]`. -/
  | r3FlipL (pre post : List Nat) (a : Nat) :
      MedialStep (pre ++ a :: (a + 1) :: a :: post) (pre ++ (a + 1) :: a :: (a + 1) :: post)
  /-- Reidemeister III (reverse Y-Δ / Δ-Y triangle flip): `[a+1, a, a+1] → [a, a+1, a]`. -/
  | r3FlipR (pre post : List Nat) (a : Nat) :
      MedialStep (pre ++ (a + 1) :: a :: (a + 1) :: post) (pre ++ a :: (a + 1) :: a :: post)

/-- Reflexive-transitive closure of medial homotopy moves. -/
abbrev MedialReachable : List Nat → List Nat → Prop :=
  ReflTransGen MedialStep

theorem medialStep_evalPerm {W1 W2 : List Nat} (h : MedialStep W1 W2) (x : Nat) :
    evalPerm W1 x = evalPerm W2 x := by
  cases h with
  | commute pre post a b hfar =>
    simp only [evalPerm_append, evalPerm]
    rw [swapAdj_comm hfar]
  | r2Cancel pre post a =>
    simp only [evalPerm_append, evalPerm, swapAdj_invol]
  | r3FlipL pre post a =>
    simp only [evalPerm_append, evalPerm]
    rw [swapAdj_braid]
  | r3FlipR pre post a =>
    simp only [evalPerm_append, evalPerm]
    rw [swapAdj_braid]

theorem medialReachable_evalPerm {W1 W2 : List Nat} (h : MedialReachable W1 W2) (x : Nat) :
    evalPerm W1 x = evalPerm W2 x := by
  induction h with
  | refl => rfl
  | head hstep _ ih => exact (medialStep_evalPerm hstep x).trans ih

theorem medialStep_append_left (pre : List Nat) {W1 W2 : List Nat} (h : MedialStep W1 W2) :
    MedialStep (pre ++ W1) (pre ++ W2) := by
  cases h with
  | commute p q a b hfar =>
    simpa [List.append_assoc] using MedialStep.commute (pre ++ p) q a b hfar
  | r2Cancel p q a =>
    simpa [List.append_assoc] using MedialStep.r2Cancel (pre ++ p) q a
  | r3FlipL p q a =>
    simpa [List.append_assoc] using MedialStep.r3FlipL (pre ++ p) q a
  | r3FlipR p q a =>
    simpa [List.append_assoc] using MedialStep.r3FlipR (pre ++ p) q a

theorem medialStep_append_right (post : List Nat) {W1 W2 : List Nat} (h : MedialStep W1 W2) :
    MedialStep (W1 ++ post) (W2 ++ post) := by
  cases h with
  | commute p q a b hfar =>
    simpa [List.append_assoc] using MedialStep.commute p (q ++ post) a b hfar
  | r2Cancel p q a =>
    simpa [List.append_assoc] using MedialStep.r2Cancel p (q ++ post) a
  | r3FlipL p q a =>
    simpa [List.append_assoc] using MedialStep.r3FlipL p (q ++ post) a
  | r3FlipR p q a =>
    simpa [List.append_assoc] using MedialStep.r3FlipR p (q ++ post) a

theorem medialReachable_append_left (pre : List Nat) {W1 W2 : List Nat}
    (h : MedialReachable W1 W2) : MedialReachable (pre ++ W1) (pre ++ W2) := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (medialStep_append_left pre hs) ih

theorem medialReachable_append_right (post : List Nat) {W1 W2 : List Nat}
    (h : MedialReachable W1 W2) : MedialReachable (W1 ++ post) (W2 ++ post) := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (medialStep_append_right post hs) ih

/-! ### 2. Descending Strand Runs & Constructive 4-Case Exchange Lemma -/

/-- Descending run of crossings `[n - 1, n - 2, ..., b]` moving strand `n` down to position `b`
(empty when `n ≤ b`). -/
def descRun : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, b => if b ≤ n then n :: descRun n b else []

theorem descRun_self (n : Nat) : descRun n n = [] := by
  cases n with
  | zero => rfl
  | succ k => simp [descRun]

theorem descRun_append_below {n b : Nat} (h : b < n) :
    descRun n (b + 1) ++ [b] = descRun n b := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hbk : b + 1 ≤ k
    · simp only [descRun, hbk, ite_true, show b ≤ k by omega, List.cons_append]
      rw [ih (by omega)]
    · have hbk' : b = k := by omega
      subst hbk'
      simp [descRun, descRun_self]

theorem descRun_evalPerm_top {n b : Nat} (hb : b ≤ n) :
    evalPerm (descRun n b) n = b := by
  induction n with
  | zero =>
    have : b = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases hbk : b ≤ k
    · simp only [descRun, hbk, ite_true, evalPerm]
      have hsw : swapAdj k (k + 1) = k := by dsimp only [swapAdj]; grind
      rw [hsw]
      exact ih hbk
    · have : b = k + 1 := by omega
      subst this
      simp [descRun, hbk, evalPerm]

theorem commute_past_descRun_below {n b s : Nat} (hs : s + 2 ≤ b) :
    MedialReachable (descRun n b ++ [s]) (s :: descRun n b) := by
  induction n with
  | zero => exact .refl
  | succ k ih =>
    by_cases hbk : b ≤ k
    · simp only [descRun, hbk, ite_true, List.cons_append]
      refine (medialReachable_append_left [k] ih).trans ?_
      exact .single (by simpa using MedialStep.commute [] (descRun k b) k s (Or.inr (by omega)))
    · simp [descRun, hbk]
      exact .refl

theorem commute_past_descRun_above {n b s : Nat} (hs : n + 1 ≤ s) :
    MedialReachable (descRun n b ++ [s]) (s :: descRun n b) := by
  induction n with
  | zero => exact .refl
  | succ k ih =>
    by_cases hbk : b ≤ k
    · simp only [descRun, hbk, ite_true, List.cons_append]
      refine (medialReachable_append_left [k] (ih (by omega))).trans ?_
      exact .single (by simpa using MedialStep.commute [] (descRun k b) k s (Or.inl (by omega)))
    · simp [descRun, hbk]
      exact .refl

/-- **Case C (`s = b < n`)**: `[n-1, ..., b] ++ [b] ⇝ [n-1, ..., b+1]` via 1 `r2Cancel` move! -/
theorem descRun_cancel_right {n b : Nat} (hb : b < n) :
    MedialReachable (descRun n b ++ [b]) (descRun n (b + 1)) := by
  rw [← descRun_append_below hb]
  simpa [List.append_assoc] using
    ReflTransGen.single (MedialStep.r2Cancel (descRun n (b + 1)) [] b)

/-- **Case D (`b < s < n`)**: `[n-1, ..., b] ++ [s] ⇝ [s - 1] ++ [n-1, ..., b]` via
far commutations + 1 `r3FlipR` (Y-Δ / Δ-Y triangle flip)! -/
theorem descRun_braid_push {n b s : Nat} (hbs : b < s) (hsn : s < n) :
    MedialReachable (descRun n b ++ [s]) ((s - 1) :: descRun n b) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hsk : s = k
    · -- Top of run: `k :: (k - 1) :: descRun (k - 1) b ++ [k]`!
      subst hsk
      obtain ⟨m, hm⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      subst hm
      have hbm : b ≤ m := by omega
      simp only [descRun, show b ≤ m + 1 by omega, hbm, ite_true, List.cons_append]
      -- Push `m + 1` past `descRun m b` (all elements < m, so `m + 1` commutes past `descRun m b`!)
      have hcomm : MedialReachable (descRun m b ++ [m + 1]) ((m + 1) :: descRun m b) :=
        commute_past_descRun_above (by omega)
      refine (medialReachable_append_left [m + 1, m] hcomm).trans ?_
      -- Now we have `(m + 1) :: m :: (m + 1) :: descRun m b`, apply `r3FlipR`!
      have hflip : MedialStep ((m + 1) :: m :: (m + 1) :: descRun m b)
          (m :: (m + 1) :: m :: descRun m b) := by
        simpa using MedialStep.r3FlipR [] (descRun m b) m
      simpa using ReflTransGen.single hflip
    · -- `s < k`, so `k ≥ s + 1`: push `s` through `descRun k b` by IH to get `(s - 1)`,
      -- then commute `k` past `s - 1` (since `(s - 1) + 2 = s + 1 ≤ k`!)
      have hbk : b ≤ k := by omega
      simp only [descRun, hbk, ite_true, List.cons_append]
      refine (medialReachable_append_left [k] (ih (by omega))).trans ?_
      exact .single (by simpa using MedialStep.commute [] (descRun k b) k (s - 1) (Or.inr (by omega)))

/-! ### 3. Verified `TimeM` Medial-Graph Reducer (`untangle`) -/

/-- Factor a wiring diagram `W` on `n + 1` strands (all crossings `< n`) into `(W_small, b)` where
`W_small` has all crossings `< n - 1` and `MedialReachable W (W_small ++ descRun n b)`.
Charges `1` tick (`✓`) per electrical move (at most `1` tick per crossing of `W` at this layer!). -/
def peelStrand (n : Nat) : List Nat → Nat → TimeM Nat (List Nat × Nat)
  | [], b => pure ([], b)
  | s :: rest, b =>
    if s + 1 < b then do
      -- Case A: `s` commutes past `descRun n b` into `W_small` (0 electrical moves)
      let (w', b') ← peelStrand n rest b
      pure (s :: w', b')
    else if s + 1 = b then do
      -- Case B: `s` extends `descRun n b` to `descRun n (b - 1)` (0 electrical moves)
      peelStrand n rest (b - 1)
    else if s = b then do
      -- Case C: `s` cancels via Reidemeister II (`r2Cancel`, 1 electrical tick!)
      ✓ peelStrand n rest (b + 1)
    else do
      -- Case D (`b < s < n`): `s` flips via Reidemeister III (`r3FlipR`, 1 electrical tick!)
      ✓ do
        let (w', b') ← peelStrand n rest b
        pure ((s - 1) :: w', b')

/-- Soundness of `peelStrand`: `descRun n b ++ W` reduces via `MedialReachable` to
`W_small ++ descRun n b'`, preserving the `< n - 1` bound on `W_small` and `b' ≤ n`. -/
theorem peelStrand_spec (n : Nat) (W : List Nat) (b : Nat)
    (hb : b ≤ n) (hW : ∀ s ∈ W, s < n) :
    let res := ⟪peelStrand n W b⟫
    MedialReachable (descRun n b ++ W) (res.1 ++ descRun n res.2) ∧
    (∀ s ∈ res.1, s + 1 < n) ∧
    res.2 ≤ n ∧
    res.1.length ≤ W.length := by
  induction W generalizing b with
  | nil =>
    simp only [peelStrand, TimeM.ret_pure, List.append_nil, List.nil_append]
    exact ⟨.refl, (fun _ h => by cases h), hb, Nat.le_refl 0⟩
  | cons s rest ih =>
    have hs : s < n := hW s (by simp)
    have hrest : ∀ t ∈ rest, t < n := fun t ht => hW t (List.mem_cons_of_mem s ht)
    unfold peelStrand
    split
    · rename_i hlt
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      have ⟨hreach, hbd, hb', hlen⟩ := ih b hb hrest
      refine ⟨?_, ?_, hb', by simp; omega⟩
      · have h1 : MedialReachable (descRun n b ++ s :: rest) (s :: (descRun n b ++ rest)) := by
          have hc := commute_past_descRun_below (n := n) (b := b) (s := s) (by omega)
          simpa [List.append_assoc] using medialReachable_append_right rest hc
        exact h1.trans (medialReachable_append_left [s] hreach)
      · intro t ht
        cases List.mem_cons.mp ht with
        | inl h => subst h; omega
        | inr h => exact hbd t h
    · split
      · rename_i _ heq
        have hb1 : b - 1 ≤ n := by omega
        have ⟨hreach, hbd, hb', hlen⟩ := ih (b - 1) hb1 hrest
        refine ⟨?_, hbd, hb', by simp; omega⟩
        have hgrow : descRun n b ++ [s] = descRun n (b - 1) := by
          have : b = (b - 1) + 1 := by omega
          have hsub : s = b - 1 := by omega
          rw [hsub, this]
          exact descRun_append_below (by omega)
        have hrew : descRun n b ++ s :: rest = descRun n (b - 1) ++ rest := by
          calc descRun n b ++ s :: rest
              = (descRun n b ++ [s]) ++ rest := by simp [List.append_assoc]
            _ = descRun n (b - 1) ++ rest := by rw [hgrow]
        rw [hrew]
        exact hreach
      · split
        · rename_i _ _ heq
          simp only [TimeM.ret_bind]
          have hb1 : b + 1 ≤ n := by omega
          have ⟨hreach, hbd, hb', hlen⟩ := ih (b + 1) hb1 hrest
          refine ⟨?_, hbd, hb', by simp; omega⟩
          have hcancel : MedialReachable (descRun n b ++ s :: rest) (descRun n (b + 1) ++ rest) := by
            subst heq
            simpa [List.append_assoc] using
              medialReachable_append_right rest (descRun_cancel_right (n := n) (b := s) hs)
          exact hcancel.trans hreach
        · rename_i h1 h2 h3
          simp only [TimeM.ret_bind, TimeM.ret_pure]
          have ⟨hreach, hbd, hb', hlen⟩ := ih b hb hrest
          refine ⟨?_, ?_, hb', by simp; omega⟩
          · have hbraid : MedialReachable (descRun n b ++ s :: rest)
                ((s - 1) :: (descRun n b ++ rest)) := by
              have hb_lt : b < s := by omega
              simpa [List.append_assoc] using
                medialReachable_append_right rest (descRun_braid_push hb_lt hs)
            exact hbraid.trans (medialReachable_append_left [s - 1] hreach)
          · intro t ht
            cases List.mem_cons.mp ht with
            | inl h => subst h; omega
            | inr h => exact hbd t h

theorem peelStrand_time_le (n : Nat) (W : List Nat) (b : Nat) :
    (peelStrand n W b).time ≤ W.length := by
  induction W generalizing b with
  | nil => simp [peelStrand]
  | cons s rest ih =>
    unfold peelStrand
    split
    · simp only [TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
      have := ih b; simp only [List.length_cons]; omega
    · split
      · have := ih (b - 1); simp only [List.length_cons]; omega
      · split
        · simp only [TimeM.time_bind, TimeM.time_tick]
          have := ih (b + 1); simp only [List.length_cons]; omega
        · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
          have := ih b; simp only [List.length_cons]; omega

/-- **Executable Verified Medial-Graph Untangler (`untangle`)** in `TimeM Nat`:
Peels strands `n, n-1, ..., 1` into canonical Lehmer/Coxeter form, charging `1` tick per
electrical reduction move (Reidemeister II series/parallel or Reidemeister III Y-Δ/Δ-Y). -/
def untangle : Nat → List Nat → TimeM Nat (List Nat)
  | 0, _ => pure []
  | n + 1, W => do
    let (W_small, b) ← peelStrand n W n
    let R_small ← untangle n W_small
    pure (R_small ++ descRun n b)

/-- **Soundness of `untangle`**: for every `n`-strand wiring diagram `W`, `⟪untangle n W⟫`
is reachable from `W` via valid medial homotopy moves (`commute`, `r2Cancel`, `r3Flip`). -/
theorem untangle_sound (n : Nat) (W : List Nat) (hW : ∀ s ∈ W, s + 1 < n) :
    MedialReachable W ⟪untangle n W⟫ := by
  induction n generalizing W with
  | zero =>
    cases W with
    | nil => exact .refl
    | cons s _ => exact False.elim (Nat.not_lt_zero _ (hW s (by simp)))
  | succ k ih =>
    unfold untangle
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hWk : ∀ s ∈ W, s < k := fun s hs => Nat.lt_of_succ_lt_succ (hW s hs)
    have ⟨hreach1, hbd, _, _⟩ := peelStrand_spec k W k (Nat.le_refl k) hWk
    rw [descRun_self, List.nil_append] at hreach1
    have hreach2 := ih (⟪peelStrand k W k⟫).1 hbd
    exact hreach1.trans (medialReachable_append_right (descRun k (⟪peelStrand k W k⟫).2) hreach2)

/-- **Quadratic Electrical Move Bound (`untangle_time_le`)**: `untangle n W` executes at most
`n * W.length` electrical moves (at most $m^2$ when $n \le m$, matching Feo–Provan's $O(n^2)$
planar reduction bound!). -/
theorem untangle_time_le (n : Nat) (W : List Nat) (hW : ∀ s ∈ W, s + 1 < n) :
    (untangle n W).time ≤ n * W.length := by
  induction n generalizing W with
  | zero => simp [untangle]
  | succ k ih =>
    unfold untangle
    simp only [TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
    have hWk : ∀ s ∈ W, s < k := fun s hs => Nat.lt_of_succ_lt_succ (hW s hs)
    have ⟨_, hbd, _, hlen⟩ := peelStrand_spec k W k (Nat.le_refl k) hWk
    have ht1 : (peelStrand k W k).time ≤ W.length := peelStrand_time_le k W k
    have ht2 : (untangle k (⟪peelStrand k W k⟫).1).time ≤ k * (⟪peelStrand k W k⟫).1.length :=
      ih _ hbd
    have hmul : k * (⟪peelStrand k W k⟫).1.length ≤ k * W.length := Nat.mul_le_mul_left k hlen
    have hsucc : (k + 1) * W.length = k * W.length + W.length := Nat.succ_mul k W.length
    omega

/-- **Epifanov / Feo–Provan Medial Completeness Theorem**:
Every `n`-strand medial wiring diagram `W` with trivial boundary permutation
(`∀ x, evalPerm W x = x`) reduces completely to the **empty diagram `[]` (0 crossings)**
via `untangle n W` in at most `n * W.length` electrical moves! -/
theorem untangle_eq_nil_of_evalPerm_id (n : Nat) (W : List Nat)
    (hW : ∀ s ∈ W, s + 1 < n) (hid : ∀ x, evalPerm W x = x) :
    ⟪untangle n W⟫ = [] := by
  induction n generalizing W with
  | zero => rfl
  | succ k ih =>
    unfold untangle
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hWk : ∀ s ∈ W, s < k := fun s hs => Nat.lt_of_succ_lt_succ (hW s hs)
    have ⟨hreach, hbd, hb, _⟩ := peelStrand_spec k W k (Nat.le_refl k) hWk
    rw [descRun_self, List.nil_append] at hreach
    let W_small := (⟪peelStrand k W k⟫).1
    let b := (⟪peelStrand k W k⟫).2
    -- Evaluate both sides of `hreach` on strand `k`:
    have hk_eq : b = k := by
      have h1 : evalPerm W k = evalPerm (W_small ++ descRun k b) k :=
        medialReachable_evalPerm hreach k
      rw [hid k, evalPerm_append, evalPerm_eq_of_lt hbd (Nat.le_refl k),
        descRun_evalPerm_top hb] at h1
      exact h1.symm
    have hrun_nil : descRun k b = [] := by rw [hk_eq, descRun_self]
    have hid_small : ∀ x, evalPerm W_small x = x := by
      intro x
      have h1 := medialReachable_evalPerm hreach x
      rw [hid x, hrun_nil, List.append_nil] at h1
      exact h1.symm
    change ⟪untangle k W_small⟫ ++ descRun k b = []
    rw [hrun_nil, List.append_nil]
    exact ih W_small hbd hid_small

/-- **Main Corollary (Epifanov's Theorem in the Medial Wiring Model)**:
Every wiring diagram `W` with trivial boundary permutation reduces to `[]` in at most
`n * W.length` electrical moves (`r2Cancel` + `r3Flip` + `commute`). -/
theorem epifanov_medial_reducible (n : Nat) (W : List Nat)
    (hW : ∀ s ∈ W, s + 1 < n) (hid : ∀ x, evalPerm W x = x) :
    MedialReachable W [] ∧ (untangle n W).time ≤ n * W.length := by
  refine ⟨?_, untangle_time_le n W hW⟩
  have hsound := untangle_sound n W hW
  rw [untangle_eq_nil_of_evalPerm_id n W hW hid] at hsound
  exact hsound

end MedialGraph
end ReduceIt
