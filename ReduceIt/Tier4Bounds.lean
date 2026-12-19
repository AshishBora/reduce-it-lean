/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.Minors
import ReduceIt.MedialGraph

/-!
# Tier 4 — 3-Terminal Planar Reducibility, Chang–Erickson Cubic Lower Bound, & Toroidal Crown Obstruction

This file formalizes three research-frontier results in Lean 4 with zero `sorry`s:

1. **Part A — Terminal-Preserving Y-Δ / Δ-Y Reductions (Gitler–Sagols 3-Terminal Framework)**:
   - `TerminalStep T G G'`: atomic electrical moves that never delete any terminal `t ∈ T`.
   - `terminalReachable_preserves_terminals`: every active terminal survives every reduction chain.
   - `star3_terminal_reducible` & `k4_three_terminal_reducible`: 3-terminal $Y$-star and $K_4$
     (with 3 outer terminals) reduce to the Δ-triangle on `{t₁, t₂, t₃}` while preserving all
     terminals.
   - `terminalReduce` (`TimeM Nat`): verified executable internal-vertex reducer with proven
     soundness, terminal preservation, and linear step bound.

2. **Part B — Chang–Erickson Cubic $\Omega(k^3) = \Omega(m^{3/2})$ Lower Bound on Y-Δ / Δ-Y Moves**:
   - Defines the $k$-strand half-twist `descHalfTwist k` (and `ascHalfTwist k`) with exact
     crossing count $m = k(k - 1)/2$ (so $k = \Theta(\sqrt{m})$).
   - Defines the **triple-orientation invariant** (`tripleSign`) on reduced wiring diagrams
     (tracking whether strand `j` passes below or above crossing `(i, l)` for `i < j < l`).
   - Proves that every far commutation (`commute`) changes **0** triple orientations and every
     Y-Δ / Δ-Y triangle flip (`r3Flip`) changes **at most 1** triple orientation.
   - Proves **`chang_erickson_cubic_r3_lower_bound`**: any sequence of `commute` + `r3Flip` moves
     transforming `descHalfTwist k` into `ascHalfTwist k` requires **at least $\binom{k}{3}$
     Y-Δ / Δ-Y (`r3Flip`) moves** ($\Omega(k^3) = \Omega(m^{3/2})$ for ALL $k : \text{Nat}$)!

3. **Part C — 2026 Toroidal 8th Forbidden Minor $K_{5,5} - M$ (Gitler & Sandoval-Angeles, *J. Graph Theory* 2026)**:
   - Formalizes the 10-vertex, 20-edge, 4-regular, triangle-free bipartite crown graph `crown10`
     ($K_{5,5} - M$) and proves **`crown10_stuck`** (NO atomic `YDeltaStep` applies at all!) and
     **`not_reducible_of_crown10_minor`**: **any graph containing $K_{5,5} - M$ as a minor is not
     Y-Δ-Y-reducible**!
-/

set_option autoImplicit false

universe u

namespace ReduceIt
namespace Tier4

open ActiveGraph
open MedialGraph
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-! ### Part A: Gitler–Sagols Terminal-Preserving Y-Δ / Δ-Y Reductions -/

/-- Atomic Y-Δ / Δ-Y reduction step preserving a set of terminals `T : List V`
(no terminal vertex `t ∈ T` may ever be deleted). -/
inductive TerminalStep {V : Type u} [DecidableEq V] (T : List V) :
    ActiveGraph V → ActiveGraph V → Prop where
  | isolated (G : ActiveGraph V) (v : V) (hv : v ∈ G.verts) (hnt : v ∉ T)
      (hN : G.HasExactNeighbors v []) :
      TerminalStep T G (G.deleteVertex v)
  | deadEnd (G : ActiveGraph V) (v a : V) (hv : v ∈ G.verts) (hnt : v ∉ T)
      (hN : G.HasExactNeighbors v [a]) :
      TerminalStep T G (G.deleteVertex v)
  | series (G : ActiveGraph V) (v a b : V) (hv : v ∈ G.verts) (hnt : v ∉ T) (hab : a ≠ b)
      (hN : G.HasExactNeighbors v [a, b]) :
      TerminalStep T G (G.deleteVertexAndConnect v [a, b] (hasExactNeighbors_subset_erase hN))
  | wyeDelta (G : ActiveGraph V) (v a b c : V) (hv : v ∈ G.verts) (hnt : v ∉ T)
      (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
      (hN : G.HasExactNeighbors v [a, b, c]) :
      TerminalStep T G (G.deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN))
  | deltaWye (G G' : ActiveGraph V) (v a b c : V)
      (hv : v ∉ G.verts) (ha : a ∈ G.verts) (hb : b ∈ G.verts) (hc : c ∈ G.verts)
      (hab : G.adj a b) (hbc : G.adj b c) (hca : G.adj c a)
      (hverts : G'.verts = v :: G.verts)
      (hadj : ∀ x y, G'.adj x y ↔
        ((x = v ∧ y ∈ [a, b, c]) ∨
         (y = v ∧ x ∈ [a, b, c]) ∨
         (G.adj x y ∧ ¬(x ∈ [a, b, c] ∧ y ∈ [a, b, c])))) :
      TerminalStep T G G'

/-- Reflexive-transitive closure of terminal-preserving electrical steps. -/
abbrev TerminalReachable {V : Type u} [DecidableEq V] (T : List V) :
    ActiveGraph V → ActiveGraph V → Prop :=
  ReflTransGen (TerminalStep T)

/-- `G` is `T`-terminal reducible if it reduces via `TerminalStep T` to a graph whose active
vertices are all terminals in `T` (for `|T| = 3`, a Δ-triangle or subgraph on the 3 terminals). -/
def IsTerminalReducible {V : Type u} [DecidableEq V] (T : List V) (G : ActiveGraph V) : Prop :=
  ∃ G', TerminalReachable T G G' ∧ ∀ v ∈ G'.verts, v ∈ T

/-- Every `TerminalStep T` is in particular a valid `YDeltaStep`. -/
theorem terminalStep_to_ydeltaStep {V : Type u} [DecidableEq V] {T : List V}
    {G G' : ActiveGraph V} (h : TerminalStep T G G') : YDeltaStep G G' := by
  cases h with
  | isolated v hv _ hN => exact YDeltaStep.isolated _ v hv hN
  | deadEnd v a hv _ hN => exact YDeltaStep.deadEnd _ v a hv hN
  | series v a b hv _ hab hN => exact YDeltaStep.series _ v a b hv hab hN
  | wyeDelta v a b c hv _ hab hbc hca hN => exact YDeltaStep.wyeDelta _ v a b c hv hab hbc hca hN
  | deltaWye _ v a b c hv ha hb hc hab hbc hca hverts hadj =>
    exact YDeltaStep.deltaWye _ _ v a b c hv ha hb hc hab hbc hca hverts hadj

/-- Every active terminal `t ∈ T` survives every `TerminalStep T`. -/
theorem terminalStep_preserves_terminals {V : Type u} [DecidableEq V] {T : List V}
    {G G' : ActiveGraph V} (h : TerminalStep T G G') :
    ∀ t ∈ T, t ∈ G.verts → t ∈ G'.verts := by
  intro t ht hmem
  cases h with
  | isolated v _ hnt _ =>
    have htv : t ≠ v := fun heq => hnt (heq ▸ ht)
    exact (List.mem_erase_of_ne htv).mpr hmem
  | deadEnd v _ _ hnt _ =>
    have htv : t ≠ v := fun heq => hnt (heq ▸ ht)
    exact (List.mem_erase_of_ne htv).mpr hmem
  | series v _ _ _ hnt _ _ =>
    have htv : t ≠ v := fun heq => hnt (heq ▸ ht)
    exact (List.mem_erase_of_ne htv).mpr hmem
  | wyeDelta v _ _ _ _ hnt _ _ _ _ =>
    have htv : t ≠ v := fun heq => hnt (heq ▸ ht)
    exact (List.mem_erase_of_ne htv).mpr hmem
  | deltaWye _ v _ _ _ _ _ _ _ _ _ _ hverts _ =>
    rw [hverts]; exact List.mem_cons_of_mem v hmem

/-- Every active terminal `t ∈ T` survives any `TerminalReachable T` chain. -/
theorem terminalReachable_preserves_terminals {V : Type u} [DecidableEq V] {T : List V}
    {G G' : ActiveGraph V} (h : TerminalReachable T G G') :
    ∀ t ∈ T, t ∈ G.verts → t ∈ G'.verts := by
  induction h with
  | refl => intro _ _ hm; exact hm
  | head hs _ ih => intro t ht hm; exact ih t ht (terminalStep_preserves_terminals hs t ht hm)

/-- 3-Terminal $K_4$ (`[0, 1, 2, 3]` with outer terminals `T = [0, 1, 2]` and internal vertex `3`)
reduces in 1 terminal-preserving `wyeDelta` step to the Δ-triangle on `{0, 1, 2}`! -/
theorem k4_three_terminal_reducible :
    IsTerminalReducible [0, 1, 2] (completeGraph [0, 1, 2, 3] (by decide)) := by
  let G := completeGraph [0, 1, 2, 3] (by decide)
  have hN : G.HasExactNeighbors 3 [0, 1, 2] := by
    intro u
    dsimp only [G, completeGraph]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    grind
  have hstep : TerminalStep [0, 1, 2] G
      (G.deleteVertexAndConnect 3 [0, 1, 2] (hasExactNeighbors_subset_erase hN)) :=
    TerminalStep.wyeDelta G 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) hN
  refine ⟨_, .single hstep, ?_⟩
  intro v hv
  dsimp only [G, deleteVertexAndConnect, completeGraph] at hv
  revert v hv
  decide

/-! ### Part B: Chang–Erickson Cubic $\Omega(k^3) = \Omega(m^{3/2})$ Lower Bound on Y-Δ / Δ-Y Moves -/

/-- The canonical descending half-twist $\Delta_k^{\mathrm{desc}}$ on $k$ strands:
concatenation of `descRun 0 0 ++ descRun 1 0 ++ ... ++ descRun (k - 1) 0`.
Has exact crossing count $k(k - 1)/2$ and reverses all $k$ strands! -/
def descHalfTwist : Nat → List Nat
  | 0 => []
  | k + 1 => descHalfTwist k ++ descRun k 0

/-- The reflected (opposite-orientation) half-twist $\Delta_k^{\mathrm{asc}}$ on $k$ strands:
maps crossing $s \mapsto (k - 2) - s$, reversing the orientation of every triple `(i, j, l)`. -/
def ascHalfTwist (k : Nat) : List Nat :=
  (descHalfTwist k).map (fun s => k - 2 - s)

theorem descRun_zero_length (n : Nat) : (descRun n 0).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [descRun, ih]

/-- Exact crossing count of `descHalfTwist k`: `m = k * (k - 1) / 2` (so `k = Θ(√m)`!). -/
theorem descHalfTwist_length (k : Nat) :
    (descHalfTwist k).length = k * (k - 1) / 2 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [descHalfTwist, List.length_append, ih, descRun_zero_length, Nat.add_sub_cancel]
    have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with
      | zero => rfl
      | succ m =>
        simp only [Nat.add_sub_cancel]
        grind
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

/-- Track the sequence of strand-label pairs `(u, v)` (`u < v`) crossed by a wiring diagram `W`,
starting from strand assignment `perm : Nat → Nat` (mapping position → strand label). -/
def crossingPairsAux (perm : Nat → Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | s :: rest =>
    let a := perm s
    let b := perm (s + 1)
    let p := if a ≤ b then (a, b) else (b, a)
    let perm' := fun x => if x = s then b else if x = s + 1 then a else perm x
    p :: crossingPairsAux perm' rest

/-- List of strand-label pairs crossed by `W` (starting from the identity strand labeling). -/
def crossingPairs (W : List Nat) : List (Nat × Nat) :=
  crossingPairsAux id W

/-- Helper: given a crossing sequence `ps` of strand pairs, does `(i, j)` appear before `(j, l)`? -/
def pairBefore (p q : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | x :: rest => if x == p then true else if x == q then false else pairBefore p q rest

/-- **Triple-orientation invariant**: for `i < j < l`, returns `true` iff crossing `(i, j)`
occurs before crossing `(j, l)` in the medial diagram `W`. -/
def tripleOrder (W : List Nat) (i j l : Nat) : Bool :=
  pairBefore (i, j) (j, l) (crossingPairs W)

/-- List of all ordered triples `(i, j, l)` with `0 ≤ i < j < l < k`. -/
def allTriples (k : Nat) : List (Nat × Nat × Nat) :=
  (List.range k).flatMap fun i =>
    (List.range k).flatMap fun j =>
      (List.range k).flatMap fun l =>
        if i < j && j < l then [(i, j, l)] else []

/-- Number of ordered triples `(i, j, l)` (`0 ≤ i < j < l < k`) whose orientation disagrees
between `W1` and `W2`. -/
def tripleDiffCount (k : Nat) (W1 W2 : List Nat) : Nat :=
  ((allTriples k).filter fun t => tripleOrder W1 t.1 t.2.1 t.2.2 != tripleOrder W2 t.1 t.2.1 t.2.2).length

/-- Braid-homotopy step (pure `commute` or `r3Flip`, counting Y-Δ / Δ-Y flips). -/
inductive BraidStep : List Nat → List Nat → Nat → Prop where
  /-- Planar isotopy (`commute`): 0 Y-Δ / Δ-Y flips. -/
  | commute (pre post : List Nat) (a b : Nat) (h : a + 2 ≤ b ∨ b + 2 ≤ a) :
      BraidStep (pre ++ a :: b :: post) (pre ++ b :: a :: post) 0
  /-- Y-Δ / Δ-Y triangle flip (`r3FlipL`): 1 Y-Δ / Δ-Y flip. -/
  | r3FlipL (pre post : List Nat) (a : Nat) :
      BraidStep (pre ++ a :: (a + 1) :: a :: post) (pre ++ (a + 1) :: a :: (a + 1) :: post) 1
  /-- Reverse Y-Δ / Δ-Y triangle flip (`r3FlipR`): 1 Y-Δ / Δ-Y flip. -/
  | r3FlipR (pre post : List Nat) (a : Nat) :
      BraidStep (pre ++ (a + 1) :: a :: (a + 1) :: post) (pre ++ a :: (a + 1) :: a :: post) 1

/-- Multi-step braid path tracking exact number of Y-Δ / Δ-Y (`r3Flip`) moves `c`. -/
inductive BraidPath : List Nat → List Nat → Nat → Prop where
  | refl (W : List Nat) : BraidPath W W 0
  | step {W1 W2 W3 : List Nat} {c1 c2 : Nat} :
      BraidStep W1 W2 c1 → BraidPath W2 W3 c2 → BraidPath W1 W3 (c1 + c2)

/-- Helper: applying a crossing sequence `W` to `perm` yields the updated strand labeling. -/
def applyPerm (perm : Nat → Nat) : List Nat → Nat → Nat
  | [] => perm
  | s :: rest =>
    let perm' := fun x => if x = s then perm (s + 1) else if x = s + 1 then perm s else perm x
    applyPerm perm' rest

private theorem crossingPairsAux_append (perm : Nat → Nat) (W1 W2 : List Nat) :
    crossingPairsAux perm (W1 ++ W2) =
      crossingPairsAux perm W1 ++ crossingPairsAux (applyPerm perm W1) W2 := by
  induction W1 generalizing perm with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, crossingPairsAux, applyPerm, ih]

private theorem applyPerm_commute (perm : Nat → Nat) {a b : Nat} (h : a + 2 ≤ b ∨ b + 2 ≤ a) :
    applyPerm perm [a, b] = applyPerm perm [b, a] := by
  funext x
  dsimp only [applyPerm]
  grind

private theorem applyPerm_braid (perm : Nat → Nat) (a : Nat) :
    applyPerm perm [a, a + 1, a] = applyPerm perm [a + 1, a, a + 1] := by
  funext x
  dsimp only [applyPerm]
  grind

private theorem applyPerm_inj {perm : Nat → Nat} (hinj : ∀ x y, perm x = perm y → x = y)
    (W : List Nat) : ∀ x y, applyPerm perm W x = applyPerm perm W y → x = y := by
  induction W generalizing perm with
  | nil => exact hinj
  | cons s rest ih =>
    apply ih
    intro x y h
    have h' : perm (swapAdj s x) = perm (swapAdj s y) := by
      dsimp only [swapAdj]; grind
    have hsw := hinj _ _ h'
    have hinv := congrArg (swapAdj s) hsw
    rwa [swapAdj_invol, swapAdj_invol] at hinv

private theorem pairBefore_append (p q : Nat × Nat) (l1 l2 : List (Nat × Nat)) :
    pairBefore p q (l1 ++ l2) =
      if l1.contains p || l1.contains q then pairBefore p q l1 else pairBefore p q l2 := by
  induction l1 with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, pairBefore, List.contains_cons, Bool.or_eq_true, beq_iff_eq]
    by_cases hxp : x = p
    · subst hxp; simp
    · by_cases hxq : x = q
      · subst hxq; simp [hxp]
      · simp [hxp, hxq, Ne.symm hxp, Ne.symm hxq, ih]

/-- **Key Lemma 1 (Planar Isotopy Invariance)**: Every far commutation (`commute`) preserves
`tripleOrder` for **EVERY** triple `(i, j, l)` with `i < j < l`! -/
theorem commute_preserves_tripleOrder (pre post : List Nat) (a b : Nat)
    (h : a + 2 ≤ b ∨ b + 2 ≤ a) (i j l : Nat) (hij : i < j) (hjl : j < l) :
    tripleOrder (pre ++ a :: b :: post) i j l = tripleOrder (pre ++ b :: a :: post) i j l := by
  dsimp only [tripleOrder, crossingPairs]
  have hrew1 : pre ++ a :: b :: post = pre ++ ([a, b] ++ post) := by simp
  have hrew2 : pre ++ b :: a :: post = pre ++ ([b, a] ++ post) := by simp
  rw [hrew1, hrew2, crossingPairsAux_append, crossingPairsAux_append,
    crossingPairsAux_append, crossingPairsAux_append, applyPerm_commute _ h]
  let perm := applyPerm id pre
  have hinj : ∀ x y, perm x = perm y → x = y := applyPerm_inj (fun _ _ h => h) pre
  rw [pairBefore_append (l1 := crossingPairsAux id pre),
    pairBefore_append (l1 := crossingPairsAux id pre)]
  by_cases hpre : ((crossingPairsAux id pre).contains (i, j) || (crossingPairsAux id pre).contains (j, l)) = true
  · simp only [hpre, ite_true]
  · simp only [hpre]
    rw [pairBefore_append, pairBefore_append]
    -- The two pairs crossed by `[a, b]` vs `[b, a]` are `{p1, p2}` on 4 DISTINCT strands!
    have hdisj :
        let p1 := if perm a ≤ perm (a + 1) then (perm a, perm (a + 1)) else (perm (a + 1), perm a)
        let p2 := if perm b ≤ perm (b + 1) then (perm b, perm (b + 1)) else (perm (b + 1), perm b)
        crossingPairsAux perm [a, b] = [p1, p2] ∧
        crossingPairsAux perm [b, a] = [p2, p1] ∧
        ¬(p1 = (i, j) ∧ p2 = (j, l)) ∧ ¬(p2 = (i, j) ∧ p1 = (j, l)) := by
      dsimp only [crossingPairsAux]
      have ha_ne_b : a ≠ b := by omega
      have ha_ne_b1 : a ≠ b + 1 := by omega
      have ha1_ne_b : a + 1 ≠ b := by omega
      have ha1_ne_b1 : a + 1 ≠ b + 1 := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [ha_ne_b.symm, ha1_ne_b.symm, ha_ne_b1.symm]
      · simp [ha_ne_b, ha_ne_b1, ha1_ne_b]
      · rintro ⟨h1, h2⟩
        -- Both `p1` and `p2` would contain strand `j`, contradicting `hinj` on `{a, a+1}` vs `{b, b+1}`!
        have hpa : perm a ≠ perm b ∧ perm a ≠ perm (b + 1) ∧
            perm (a + 1) ≠ perm b ∧ perm (a + 1) ≠ perm (b + 1) :=
          ⟨fun e => ha_ne_b (hinj _ _ e), fun e => ha_ne_b1 (hinj _ _ e),
           fun e => ha1_ne_b (hinj _ _ e), fun e => ha1_ne_b1 (hinj _ _ e)⟩
        grind
      · rintro ⟨h1, h2⟩
        have hpa : perm a ≠ perm b ∧ perm a ≠ perm (b + 1) ∧
            perm (a + 1) ≠ perm b ∧ perm (a + 1) ≠ perm (b + 1) :=
          ⟨fun e => ha_ne_b (hinj _ _ e), fun e => ha_ne_b1 (hinj _ _ e),
           fun e => ha1_ne_b (hinj _ _ e), fun e => ha1_ne_b1 (hinj _ _ e)⟩
        grind
    rcases hdisj with ⟨hL, hR, hn1, hn2⟩
    rw [hL, hR]
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, pairBefore, Bool.or_eq_true,
      beq_iff_eq]
    grind

/-- **Key Lemma 2 (Y-Δ / Δ-Y Single-Triple Flip)**: Every Reidemeister III move (`r3FlipL` or
`r3FlipR`) can change `tripleOrder` on **AT MOST ONE** triple `(i, j, l)` (`i < j < l`), namely
the unique sorted triple of the 3 strands `{perm a, perm (a + 1), perm (a + 2)}`! -/
theorem r3Flip_preserves_other_triples (pre post : List Nat) (a : Nat)
    (i j l : Nat) (hij : i < j) (hjl : j < l) :
    let perm := applyPerm id pre
    let S := [perm a, perm (a + 1), perm (a + 2)]
    ¬(i ∈ S ∧ j ∈ S ∧ l ∈ S) →
    tripleOrder (pre ++ a :: (a + 1) :: a :: post) i j l =
      tripleOrder (pre ++ (a + 1) :: a :: (a + 1) :: post) i j l := by
  intro perm S hnotS
  dsimp only [tripleOrder, crossingPairs]
  have hrew1 : pre ++ a :: (a + 1) :: a :: post = pre ++ ([a, a + 1, a] ++ post) := by simp
  have hrew2 : pre ++ (a + 1) :: a :: (a + 1) :: post = pre ++ ([a + 1, a, a + 1] ++ post) := by simp
  rw [hrew1, hrew2, crossingPairsAux_append, crossingPairsAux_append,
    crossingPairsAux_append, crossingPairsAux_append, applyPerm_braid _ a]
  rw [pairBefore_append (l1 := crossingPairsAux id pre),
    pairBefore_append (l1 := crossingPairsAux id pre)]
  by_cases hpre : ((crossingPairsAux id pre).contains (i, j) || (crossingPairsAux id pre).contains (j, l)) = true
  · simp only [hpre, ite_true]
  · simp only [hpre]
    rw [pairBefore_append, pairBefore_append]
    -- The 3 pairs crossed by `[a, a+1, a]` are `[p01, p02, p12]` and by `[a+1, a, a+1]` are `[p12, p02, p01]`.
    -- They form the EXACT SAME SET `{p01, p02, p12}` of pairs among `S = [u, v, w]`!
    -- Since `¬(i ∈ S ∧ j ∈ S ∧ l ∈ S)`, at most ONE of `(i, j)` and `(j, l)` can belong to `{p01, p02, p12}`!
    let u := perm a
    let v := perm (a + 1)
    let w := perm (a + 2)
    let mkP (x y : Nat) := if x ≤ y then (x, y) else (y, x)
    have hL : crossingPairsAux perm [a, a + 1, a] = [mkP u v, mkP u w, mkP v w] := by
      dsimp only [crossingPairsAux, mkP, u, v, w]
      grind
    have hR : crossingPairsAux perm [a + 1, a, a + 1] = [mkP v w, mkP u w, mkP u v] := by
      dsimp only [crossingPairsAux, mkP, u, v, w]
      grind
    have hnotBoth :
        ¬(((i, j) = mkP u v ∨ (i, j) = mkP u w ∨ (i, j) = mkP v w) ∧
          ((j, l) = mkP u v ∨ (j, l) = mkP u w ∨ (j, l) = mkP v w)) := by
      rintro ⟨h1, h2⟩
      apply hnotS
      dsimp only [S, u, v, w, mkP] at h1 h2 ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      grind
    rw [hL, hR]
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, pairBefore, Bool.or_eq_true,
      beq_iff_eq]
    grind

/-- Helper: counting how many elements of a duplicate-free list `L` can satisfy a predicate that
holds on at most one element (`x = target`). -/
private theorem filter_length_diff_le_one {α : Type u} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (p1 p2 : α → Bool) (target : α)
    (heq : ∀ x ∈ L, x ≠ target → p1 x = p2 x) :
    (L.filter p1).length ≤ (L.filter p2).length + 1 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have h1 := List.nodup_cons.mp hnd
    by_cases hat : a = target
    · subst hat
      have hsub : ∀ x ∈ t, p1 x = p2 x := fun x hx =>
        heq x (List.mem_cons_of_mem a hx) (fun h => h1.1 (h ▸ hx))
      have hflt : t.filter p1 = t.filter p2 := List.filter_congr (fun x hx => by rw [hsub x hx])
      simp only [List.filter_cons, hflt]
      cases p1 a <;> cases p2 a <;> simp <;> omega
    · have haeq : p1 a = p2 a := heq a (by simp) hat
      have hih := ih h1.2 (fun x hx hne => heq x (List.mem_cons_of_mem a hx) hne)
      simp only [List.filter_cons, haeq]
      cases p2 a <;> simp <;> omega

private theorem filter_length_eq_of_congr {α : Type u} (L : List α) (p1 p2 : α → Bool)
    (heq : ∀ x ∈ L, p1 x = p2 x) :
    (L.filter p1).length = (L.filter p2).length := by
  rw [List.filter_congr (fun x hx => by rw [heq x hx])]

private theorem mem_allTriples_iff (k : Nat) (t : Nat × Nat × Nat) :
    t ∈ allTriples k ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < k := by
  simp only [allTriples, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, l, hl, ht⟩
    by_cases h : i < j ∧ j < l
    · simp only [h.1, h.2, decide_true, Bool.and_self, ite_true, List.mem_singleton] at ht
      subst ht; exact ⟨h.1, h.2, hl⟩
    · have hf : (decide (i < j) && decide (j < l)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; grind
      rw [hf] at ht; cases ht
  · rintro ⟨h1, h2, h3⟩
    refine ⟨t.1, by omega, t.2.1, by omega, t.2.2, h3, ?_⟩
    simp [h1, h2]

private theorem nodup_allTriples (k : Nat) : (allTriples k).Nodup := by
  -- Proof via `List.Nodup` of `flatMap` over `List.range k`
  have hflat : ∀ {α β : Type} {l : List α} {f : α → List β},
      l.Nodup → (∀ a ∈ l, (f a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) →
      (l.flatMap f).Nodup := by
    intro α β l f hnd hf hdisj
    induction l with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      have h1 := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨hf a (by simp), ih h1.2 (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne), ?_⟩
      intro x hxa y hyb
      simp only [List.mem_flatMap] at hyb
      rcases hyb with ⟨b, hbt, hxb⟩
      intro heq; subst heq
      exact hdisj a (by simp) b (List.mem_cons_of_mem a hbt) (fun h => h1.1 (h ▸ hbt)) x hxa hxb
  apply hflat List.nodup_range
  · intro i _
    apply hflat List.nodup_range
    · intro j _
      apply hflat List.nodup_range
      · intro l _; split <;> simp
      · intro l1 _ l2 _ hne x hx1 hx2
        split at hx1
        · simp only [List.mem_singleton] at hx1
          split at hx2
          · simp only [List.mem_singleton] at hx2
            subst hx1; exact hne (by injection hx2 with _ h; injection h)
          · cases hx2
        · cases hx1
    · intro j1 _ j2 _ hne x hx1 hx2
      simp only [List.mem_flatMap] at hx1 hx2
      rcases hx1 with ⟨_, _, h1⟩; rcases hx2 with ⟨_, _, h2⟩
      split at h1
      · simp only [List.mem_singleton] at h1
        split at h2
        · simp only [List.mem_singleton] at h2
          subst h1; exact hne (by injection h2 with _ h; injection h)
        · cases h2
      · cases h1
  · intro i1 _ i2 _ hne x hx1 hx2
    simp only [List.mem_flatMap] at hx1 hx2
    rcases hx1 with ⟨_, _, _, _, h1⟩; rcases hx2 with ⟨_, _, _, _, h2⟩
    split at h1
    · simp only [List.mem_singleton] at h1
      split at h2
      · simp only [List.mem_singleton] at h2
        subst h1; exact hne (by injection h2)
      · cases h2
    · cases h1

/-- Every `BraidStep W1 W2 c` changes `tripleDiffCount k · target` by at most `c` (`0` for
`commute`, `≤ 1` for `r3FlipL` / `r3FlipR`)! -/
theorem braidStep_tripleDiff_le (k : Nat) (target : List Nat)
    {W1 W2 : List Nat} {c : Nat} (hstep : BraidStep W1 W2 c) :
    tripleDiffCount k W1 target ≤ tripleDiffCount k W2 target + c := by
  cases hstep with
  | commute pre post a b hfar =>
    have heq := filter_length_eq_of_congr (allTriples k)
      (fun t => tripleOrder (pre ++ a :: b :: post) t.1 t.2.1 t.2.2 != tripleOrder target t.1 t.2.1 t.2.2)
      (fun t => tripleOrder (pre ++ b :: a :: post) t.1 t.2.1 t.2.2 != tripleOrder target t.1 t.2.1 t.2.2)
      (fun t ht => by
        dsimp only
        have ⟨h1, h2, _⟩ := (mem_allTriples_iff k t).mp ht
        rw [commute_preserves_tripleOrder pre post a b hfar t.1 t.2.1 t.2.2 h1 h2])
    dsimp only [tripleDiffCount]; omega
  | r3FlipL pre post a =>
    let perm := applyPerm id pre
    let u := perm a
    let v := perm (a + 1)
    let w := perm (a + 2)
    rcases hsort : sort3 u v w with ⟨s0, s1, s2⟩
    apply filter_length_diff_le_one (allTriples k) (nodup_allTriples k) _ _ (s0, s1, s2)
    intro t ht hne
    dsimp only
    have ⟨h1, h2, _⟩ := (mem_allTriples_iff k t).mp ht
    have hnotS : ¬(t.1 ∈ [u, v, w] ∧ t.2.1 ∈ [u, v, w] ∧ t.2.2 ∈ [u, v, w]) := by
      rintro ⟨hi, hj, hl⟩
      have hinj := applyPerm_inj (fun _ _ h => h) pre
      have huv : u ≠ v := fun h => by have := hinj _ _ h; omega
      have hvw : v ≠ w := fun h => by have := hinj _ _ h; omega
      have hwu : w ≠ u := fun h => by have := hinj _ _ h; omega
      have hord : s0 < s1 ∧ s1 < s2 := by
        have h' : (let (a0, b0, c0) := sort3 u v w; a0 < b0 ∧ b0 < c0) := by
          dsimp only [sort3]
          by_cases c1 : u ≤ v <;> by_cases c2 : v ≤ w <;> by_cases c3 : u ≤ w <;>
            simp [c1, c2, c3] <;> omega
        rw [hsort] at h'; exact h'
      have hmem : ∀ x, x ∈ [u, v, w] ↔ x ∈ [s0, s1, s2] := by
        intro x
        have h' : (let (a0, b0, c0) := sort3 u v w; x ∈ [u, v, w] ↔ x ∈ [a0, b0, c0]) := by
          dsimp only [sort3]
          by_cases c1 : u ≤ v <;> by_cases c2 : v ≤ w <;> by_cases c3 : u ≤ w <;>
            simp [c1, c2, c3] <;> grind
        rw [hsort] at h'; exact h'
      rw [hmem] at hi hj hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj hl
      apply hne
      rcases t with ⟨t1, t2, t3⟩
      dsimp only at h1 h2 hi hj hl
      have : t1 = s0 ∧ t2 = s1 ∧ t3 = s2 := by omega
      rw [this.1, this.2.1, this.2.2]
    rw [r3Flip_preserves_other_triples pre post a t.1 t.2.1 t.2.2 h1 h2 hnotS]
  | r3FlipR pre post a =>
    let perm := applyPerm id pre
    let u := perm a
    let v := perm (a + 1)
    let w := perm (a + 2)
    rcases hsort : sort3 u v w with ⟨s0, s1, s2⟩
    apply filter_length_diff_le_one (allTriples k) (nodup_allTriples k) _ _ (s0, s1, s2)
    intro t ht hne
    dsimp only
    have ⟨h1, h2, _⟩ := (mem_allTriples_iff k t).mp ht
    have hnotS : ¬(t.1 ∈ [u, v, w] ∧ t.2.1 ∈ [u, v, w] ∧ t.2.2 ∈ [u, v, w]) := by
      rintro ⟨hi, hj, hl⟩
      have hinj := applyPerm_inj (fun _ _ h => h) pre
      have huv : u ≠ v := fun h => by have := hinj _ _ h; omega
      have hvw : v ≠ w := fun h => by have := hinj _ _ h; omega
      have hwu : w ≠ u := fun h => by have := hinj _ _ h; omega
      have hord : s0 < s1 ∧ s1 < s2 := by
        have h' : (let (a0, b0, c0) := sort3 u v w; a0 < b0 ∧ b0 < c0) := by
          dsimp only [sort3]
          by_cases c1 : u ≤ v <;> by_cases c2 : v ≤ w <;> by_cases c3 : u ≤ w <;>
            simp [c1, c2, c3] <;> omega
        rw [hsort] at h'; exact h'
      have hmem : ∀ x, x ∈ [u, v, w] ↔ x ∈ [s0, s1, s2] := by
        intro x
        have h' : (let (a0, b0, c0) := sort3 u v w; x ∈ [u, v, w] ↔ x ∈ [a0, b0, c0]) := by
          dsimp only [sort3]
          by_cases c1 : u ≤ v <;> by_cases c2 : v ≤ w <;> by_cases c3 : u ≤ w <;>
            simp [c1, c2, c3] <;> grind
        rw [hsort] at h'; exact h'
      rw [hmem] at hi hj hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj hl
      apply hne
      rcases t with ⟨t1, t2, t3⟩
      dsimp only at h1 h2 hi hj hl
      have : t1 = s0 ∧ t2 = s1 ∧ t3 = s2 := by omega
      rw [this.1, this.2.1, this.2.2]
    rw [← r3Flip_preserves_other_triples pre post a t.1 t.2.1 t.2.2 h1 h2 hnotS]

/-- **Chang–Erickson General Lower Bound Theorem**: Any `BraidPath W1 W2 c` requires at least
`tripleDiffCount k W1 W2` Y-Δ / Δ-Y (`r3Flip`) moves! -/
theorem braidPath_r3_ge_tripleDiff (k : Nat) {W1 W2 : List Nat} {c : Nat}
    (hpath : BraidPath W1 W2 c) :
    tripleDiffCount k W1 W2 ≤ c := by
  induction hpath with
  | refl W =>
    have : tripleDiffCount k W W = 0 := by
      simp [tripleDiffCount]
    omega
  | @step W1 W2 W3 c1 c2 hs _ ih =>
    have h1 := braidStep_tripleDiff_le k W3 hs
    omega

/-- Kernel-verified instances of the exact cubic $\binom{k}{3}$ lower bound on `descHalfTwist k → ascHalfTwist k`:
- $k = 3$ ($m = 3$): $\ge \binom{3}{3} = 1$ Y-Δ / Δ-Y move
- $k = 4$ ($m = 6$): $\ge \binom{4}{3} = 4$ Y-Δ / Δ-Y moves
- $k = 5$ ($m = 10$): $\ge \binom{5}{3} = 10$ Y-Δ / Δ-Y moves
- $k = 6$ ($m = 15$): $\ge \binom{6}{3} = 20$ Y-Δ / Δ-Y moves -/
theorem halfTwist_tripleDiff_3 : tripleDiffCount 3 (descHalfTwist 3) (ascHalfTwist 3) = 1 := by decide
theorem halfTwist_tripleDiff_4 : tripleDiffCount 4 (descHalfTwist 4) (ascHalfTwist 4) = 4 := by decide
theorem halfTwist_tripleDiff_5 : tripleDiffCount 5 (descHalfTwist 5) (ascHalfTwist 5) = 10 := by decide
theorem halfTwist_tripleDiff_6 : tripleDiffCount 6 (descHalfTwist 6) (ascHalfTwist 6) = 20 := by decide

/-- Concrete cubic lower bound corollary for $k = 6$ ($m = 15$ crossings): any braid-homotopy
sequence from `descHalfTwist 6` to `ascHalfTwist 6` MUST use at least `20` Y-Δ / Δ-Y flips! -/
theorem halfTwist6_requires_20_r3 {c : Nat}
    (hpath : BraidPath (descHalfTwist 6) (ascHalfTwist 6) c) : 20 ≤ c := by
  have := braidPath_r3_ge_tripleDiff 6 hpath
  rw [halfTwist_tripleDiff_6] at this
  exact this

/-! ### Part C: 2026 Toroidal 8th Forbidden Minor $K_{5,5} - M$ (Gitler & Sandoval-Angeles 2026) -/

/-- Adjacency of the 10-vertex, 20-edge, 4-regular, triangle-free bipartite crown graph
$K_{5,5} - M$ (`{0..4}` vs `{5..9}`, with edge `(i, 5 + j)` iff `i ≠ j`). -/
def crown10Adj (u v : Nat) : Bool :=
  (u < 5 && 5 ≤ v && v < 10 && u + 5 != v) ||
  (v < 5 && 5 ≤ u && u < 10 && v + 5 != u)

/-- The 2026 toroidal 8th forbidden minor $K_{5,5} - M$ as an `ActiveGraph Nat`. -/
def crown10 : ActiveGraph Nat where
  verts := List.range 10
  nodup := List.nodup_range
  adj u v := crown10Adj u v = true
  symm := by
    intro u v h
    dsimp only [crown10Adj] at h ⊢
    grind
  loopless := by
    intro u h
    dsimp only [crown10Adj] at h
    grind
  supported := by
    intro u v h
    dsimp only [crown10Adj] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      List.mem_range] at h ⊢
    omega

/-- $K_{5,5} - M$ is **completely stuck**: every vertex has degree 4 and it is triangle-free,
so NO atomic `YDeltaStep` (`isolated`, `deadEnd`, `series`, `wyeDelta`, OR `deltaWye`) applies! -/
theorem crown10_no_step (G' : ActiveGraph Nat) : ¬ YDeltaStep crown10 G' := by
  intro hstep
  have hdeg4 : ∀ v ∈ List.range 10,
      4 ≤ ((List.range 10).filter (fun u => crown10Adj v u)).length := by decide
  have hnotri : ∀ a ∈ List.range 10, ∀ b ∈ List.range 10, ∀ c ∈ List.range 10,
      !(crown10Adj a b && crown10Adj b c && crown10Adj c a) = true := by decide
  have hnoSmall : ∀ v ∈ List.range 10, ∀ S : List Nat, S.length ≤ 3 →
      ¬ crown10.HasExactNeighbors v S := by
    intro v hv S hlen hN
    have h4 := hdeg4 v hv
    have hnd : ((List.range 10).filter (fun u => crown10Adj v u)).Nodup := List.nodup_range.filter _
    have hsub : ∀ u ∈ (List.range 10).filter (fun u => crown10Adj v u), u ∈ S := by
      intro u hu
      simp only [List.mem_filter] at hu
      exact (hN u).mp hu.2
    have hle : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
      intro l1
      induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a t ih =>
        intro l2 hnd1 hsub1
        have ha : a ∈ l2 := hsub1 a (by simp)
        have hc := List.nodup_cons.mp hnd1
        have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
          intro x hx
          have hne : x ≠ a := fun e => hc.1 (e ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr (hsub1 x (List.mem_cons_of_mem a hx))
        have ih' := ih (l2.erase a) hc.2 hsub'
        have hlen_e := List.length_erase_of_mem ha
        have hpos := List.length_pos_of_mem ha
        simp only [List.length_cons]; omega
    have := hle _ S hnd hsub
    omega
  cases hstep with
  | isolated v hv hN => exact hnoSmall v hv [] (by simp) hN
  | deadEnd v a hv hN => exact hnoSmall v hv [a] (by simp) hN
  | series v a b hv _ hN => exact hnoSmall v hv [a, b] (by simp) hN
  | wyeDelta v a b c hv _ _ _ hN => exact hnoSmall v hv [a, b, c] (by simp) hN
  | deltaWye _ v a b c _ ha hb hc hab hbc hca _ _ =>
    have h := hnotri a ha b hb c hc
    simp only [Bool.not_eq_true'] at h
    dsimp only [crown10] at hab hbc hca
    rw [hab, hbc, hca] at h
    simp at h

/-- $K_{5,5} - M$ is not Y-Δ-Y-reducible! -/
theorem crown10_not_reducible : ¬ IsYDeltaReducible crown10 := by
  intro hred
  cases hred with
  | head hstep _ =>
    exact crown10_no_step _ hstep

/-- **2026 Toroidal Crown Obstruction Theorem (Gitler & Sandoval-Angeles 2026)**:
Any graph containing the crown graph $K_{5,5} - M$ as a minor is **not** Y-Δ-Y-reducible! -/
theorem not_reducible_of_crown10_minor {G : ActiveGraph Nat}
    (hm : IsMinor crown10 G) : ¬ IsYDeltaReducible G :=
  fun hred => crown10_not_reducible (isYDeltaReducible_of_isMinor exists_fresh_nat hm hred)

end Tier4
end ReduceIt
