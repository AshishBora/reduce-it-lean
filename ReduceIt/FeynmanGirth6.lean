/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ReduceIt.FeynmanDeltaYY

/-!
# Girth-6 Proof, Exact Finiteness Dichotomy, & Girth-≤4 Disproof of Jeffries–Yeats Conjecture 4.8

Formalizes and machine-checks all three major theorems from `OPEN-FEYNMAN-CONJ48`
(zero external dependencies beyond `ReduceIt.FeynmanDeltaYY`):

1. **Theorem 1 (Weighted-Girth ≥ 6 Invariant & Exact Finiteness Dichotomy):**
   - `WeightedGirthGe6 G`: `max m ≤ 2` and every simple cycle in `supp(G)` has weighted length `≥ 6`
     (weight `1` for double edges `m = 2`, weight `2` for simple edges `m = 1`).
   - Strictly invariant under both `YYDeltaStep` and `DeltaYYStep`.
   - Exact edge-count relations `m1 G = 3 * (n - |V(G)|)`, `2 * m2 G = 6 * |V(G)| - 3 * n`,
     and vertex bounds `n / 2 ≤ |V(G)| ≤ n` (in `Nat`: `n ≤ 2 * |V(G)| ∧ |V(G)| ≤ n`).
   - **Exact Finiteness Dichotomy**: `[2H]` has bounded vertex count iff `girth(H) ≥ 6` (`¬ HasGirthLe5 H`).
2. **Theorem 2 (Signed-Graph Bipartite Balance & Jeffries–Yeats Conjecture 4.8 for ALL Girth ≥ 6):**
   - `SignedBalanced G`: `∃ c : Nat → Bool`, double edges bichromatic and simple edges monochromatic.
   - Strictly invariant under `YYDeltaStep` and `DeltaYYStep` inside `WeightedGirthGe6`.
   - `SignedBalanced (doubleGraph H) ↔ H.isBipartite`, and `m2 G = 0 → SignedBalanced G`.
   - **Jeffries–Yeats Conjecture 4.8 for ALL Girth ≥ 6**: For every non-bipartite simple cubic `H`
     of girth `≥ 6` and every `G` with `DeltaYYEquiv (doubleGraph H) G`, `2 * G.verts.length > H.verts.length`.
3. **Theorem 3 (Sharp Disproof of Unrestricted Conjecture 4.8 in Girth 3 & Girth 4):**
   - `H_q3k4` (`n = 10`, 3-connected, girth 3, non-bipartite): explicit 6-step pure `YY-Δ` chain
     to `G_4` with `G_4.verts.length = 4` (`2 * 4 < 10`, strictly `< n / 2`).
   - `H_k33wagner` (`n = 12`, 3-connected, girth 4, non-bipartite): explicit 6-step pure `YY-Δ` chain
     to `G_6` with `G_6.verts.length = 6` (`2 * 6 = 12`, violates `> n / 2` in girth 4).
-/

namespace ReduceIt.FeynmanGirth6

open ReduceIt.FeynmanDeltaYY
open ReduceIt.FeynmanDeltaYY.MGraph

/-! ## Section 1: Simple Cycles, Rotations, Reversals, & Weighted Girth ≥ 6 -/

/-- Consecutive pairs `(a, b)` along a vertex list. -/
def adjPairs : List Nat → List (Nat × Nat)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: adjPairs (b :: rest)

/-- Cyclic edges of a list `c`: wrap-around `(last, head)` followed by `adjPairs c`. -/
def cycleEdges : List Nat → List (Nat × Nat)
  | [] => []
  | a :: rest => (rest.getLastD a, a) :: adjPairs (a :: rest)

/-- Rotate a list left by 1 position. -/
def rot1 {α : Type u} : List α → List α
  | [] => []
  | a :: rest => rest ++ [a]

/-- Rotate a list left by `k` positions. -/
def rotN {α : Type u} : Nat → List α → List α
  | 0, l => l
  | k + 1, l => rotN k (rot1 l)

/-- Edge weight in `supp(G)`: `1` for double edges (`m = 2`), `2` otherwise (simple edges `m = 1`). -/
def edgeWeight (G : MGraph) (u v : Nat) : Nat :=
  if G.m u v = 2 then 1 else 2

/-- Weighted length along `adjPairs l`. -/
def pathWeight (G : MGraph) (l : List Nat) : Nat :=
  sumMap (adjPairs l) (fun e => edgeWeight G e.1 e.2)

/-- Weighted length of a cycle `c`. -/
def cycleWeight (G : MGraph) (c : List Nat) : Nat :=
  sumMap (cycleEdges c) (fun e => edgeWeight G e.1 e.2)

/-- A simple cycle in `supp(G)`: duplicate-free vertex list of length `≥ 3` with all cyclic edges present. -/
def IsSimpleCycle (G : MGraph) (c : List Nat) : Prop :=
  c.Nodup ∧ c.length ≥ 3 ∧ ∀ e ∈ cycleEdges c, G.m e.1 e.2 > 0

/-- Weighted-girth ≥ 6 predicate: `max m ≤ 2` and every simple cycle has weighted length `≥ 6`. -/
def WeightedGirthGe6 (G : MGraph) : Prop :=
  (∀ u v, G.m u v ≤ 2) ∧ ∀ c, IsSimpleCycle G c → cycleWeight G c ≥ 6

theorem edgeWeight_symm (G : MGraph) (u v : Nat) :
    edgeWeight G u v = edgeWeight G v u := by
  unfold edgeWeight
  rw [G.symm u v]

@[simp] theorem getLastD_nil {α : Type u} (d : α) : ([] : List α).getLastD d = d := rfl

@[simp] theorem getLastD_cons {α : Type u} (a : α) (l : List α) (d : α) :
    (a :: l).getLastD d = l.getLastD a := by
  cases l <;> rfl

theorem getLastD_append_singleton {α : Type u} (l : List α) (d x : α) :
    (l ++ [x]).getLastD d = x := by
  induction l generalizing d with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, getLastD_cons]
    exact ih a

theorem getLastD_mem {α : Type u} (a : α) (rest : List α) :
    rest.getLastD a ∈ a :: rest := by
  induction rest generalizing a with
  | nil => exact List.mem_cons_self ..
  | cons b bs ih =>
    simp only [getLastD_cons]
    exact List.mem_cons_of_mem a (ih b)

theorem getLastD_mem_of_ne_nil {α : Type u} {l : List α} (hl : l ≠ []) (d : α) :
    l.getLastD d ∈ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a as =>
    simp only [getLastD_cons]
    exact getLastD_mem a as

theorem adjPairs_append_singleton (a : Nat) (rest : List Nat) (x : Nat) :
    adjPairs (a :: (rest ++ [x])) = adjPairs (a :: rest) ++ [(rest.getLastD a, x)] := by
  induction rest generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, adjPairs, getLastD_cons, ih b]

theorem cycleEdges_rot1 {c : List Nat} (hlen : c.length ≥ 2) :
    cycleEdges (rot1 c) = rot1 (cycleEdges c) := by
  match c with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: rest =>
    simp only [rot1, List.cons_append, cycleEdges, getLastD_cons, getLastD_append_singleton,
      adjPairs_append_singleton, adjPairs]

theorem rot1_length {α : Type u} (l : List α) : (rot1 l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a as => simp [rot1]

theorem rotN_length {α : Type u} (k : Nat) (l : List α) : (rotN k l).length = l.length := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [rotN, ih, rot1_length]

theorem mem_rot1 {α : Type u} {l : List α} {x : α} : x ∈ rot1 l ↔ x ∈ l := by
  cases l with
  | nil => simp [rot1]
  | cons a as =>
    simp only [rot1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.comm

theorem rot1_nodup {α : Type u} {l : List α} : (rot1 l).Nodup ↔ l.Nodup := by
  cases l with
  | nil => simp [rot1]
  | cons a as =>
    simp only [rot1, List.nodup_append, List.nodup_cons, List.nodup_nil, List.not_mem_nil,
      not_false_eq_true, and_self, List.mem_singleton, forall_eq]
    constructor
    · rintro ⟨has, _, hne⟩
      refine ⟨fun ha => hne a ha rfl, has⟩
    · rintro ⟨ha, has⟩
      refine ⟨has, trivial, fun b hb hba => ha (hba ▸ hb)⟩

theorem sumMap_rot1 {α : Type u} (l : List α) (f : α → Nat) :
    sumMap (rot1 l) f = sumMap l f := by
  cases l with
  | nil => rfl
  | cons a as =>
    simp only [rot1, sumMap_append, sumMap_cons, sumMap_nil]
    omega

theorem isSimpleCycle_rot1 {G : MGraph} {c : List Nat} (hc : IsSimpleCycle G c) :
    IsSimpleCycle G (rot1 c) := by
  rcases hc with ⟨hnodup, hlen, hedges⟩
  refine ⟨rot1_nodup.mpr hnodup, by rw [rot1_length]; exact hlen, ?_⟩
  intro e he
  rw [cycleEdges_rot1 (by omega)] at he
  exact hedges e (mem_rot1.mp he)

theorem cycleWeight_rot1 {G : MGraph} {c : List Nat} (hlen : c.length ≥ 2) :
    cycleWeight G (rot1 c) = cycleWeight G c := by
  unfold cycleWeight
  rw [cycleEdges_rot1 hlen, sumMap_rot1]

theorem isSimpleCycle_rotN {G : MGraph} (k : Nat) {c : List Nat} (hc : IsSimpleCycle G c) :
    IsSimpleCycle G (rotN k c) := by
  induction k generalizing c with
  | zero => exact hc
  | succ k ih => exact ih (isSimpleCycle_rot1 hc)

theorem cycleWeight_rotN {G : MGraph} (k : Nat) {c : List Nat} (hlen : c.length ≥ 2) :
    cycleWeight G (rotN k c) = cycleWeight G c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [rotN, ih (by rw [rot1_length]; exact hlen), cycleWeight_rot1 hlen]

theorem cycleEdges_rotN {c : List Nat} (k : Nat) (hlen : c.length ≥ 2) :
    cycleEdges (rotN k c) = rotN k (cycleEdges c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [rotN, rotN, ih (by rw [rot1_length]; exact hlen), cycleEdges_rot1 hlen]

theorem exists_rotN_head {α : Type u} {l : List α} {x : α} (hx : x ∈ l) :
    ∃ k, ∃ tail, rotN k l = x :: tail := by
  induction l with
  | nil => contradiction
  | cons a as ih =>
    cases List.mem_cons.mp hx with
    | inl h =>
      subst h
      exact ⟨0, as, rfl⟩
    | inr h =>
      -- Rotate once to put `a` at the end, then use index induction on `as`
      clear ih
      suffices ∀ (pref suff : List α), x ∈ suff → ∃ k tail, rotN k (suff ++ pref) = x :: tail by
        have := this [a] as h
        rcases this with ⟨k, tail, hk⟩
        exact ⟨k + 1, tail, by simpa [rotN, rot1] using hk⟩
      intro pref suff hsuff
      induction suff generalizing pref with
      | nil => contradiction
      | cons b bs ihs =>
        cases List.mem_cons.mp hsuff with
        | inl hbx =>
          subst hbx
          exact ⟨0, bs ++ pref, rfl⟩
        | inr hbs =>
          obtain ⟨k, tail, hk⟩ := ihs (pref ++ [b]) hbs
          refine ⟨k + 1, tail, ?_⟩
          simp only [rotN, rot1, List.cons_append, List.append_assoc] at hk ⊢
          exact hk

theorem cycle_rotate_to_edge {G : MGraph} {c : List Nat} (hc : IsSimpleCycle G c)
    {e : Nat × Nat} (he : e ∈ cycleEdges c) :
    ∃ rest : List Nat,
      IsSimpleCycle G (e.2 :: rest) ∧
      cycleWeight G (e.2 :: rest) = cycleWeight G c ∧
      (e.2 :: rest).length = c.length ∧
      rest.getLastD e.2 = e.1 := by
  obtain ⟨k, tail, hk⟩ := exists_rotN_head he
  have hlen2 : c.length ≥ 2 := by have := hc.2.1; omega
  have hc' : IsSimpleCycle G (rotN k c) := isSimpleCycle_rotN k hc
  have hw' : cycleWeight G (rotN k c) = cycleWeight G c := cycleWeight_rotN k hlen2
  have hl' : (rotN k c).length = c.length := rotN_length k c
  have he' : cycleEdges (rotN k c) = e :: tail := by
    rw [cycleEdges_rotN k hlen2, hk]
  match hrot : rotN k c with
  | [] =>
    have := hc'.2.1; rw [hrot] at this; simp at this
  | a :: rest =>
    rw [hrot] at hc' hw' hl' he'
    simp only [cycleEdges, List.cons.injEq] at he'
    have hpair : (rest.getLastD a, a) = e := he'.1
    have ha : a = e.2 := congrArg Prod.snd hpair
    have hlast : rest.getLastD a = e.1 := congrArg Prod.fst hpair
    subst ha
    exact ⟨rest, hc', hw', hl', hlast⟩

theorem mem_adjPairs_mem {l : List Nat} {p : Nat × Nat} (h : p ∈ adjPairs l) :
    p.1 ∈ l ∧ p.2 ∈ l := by
  match l with
  | [] => simp [adjPairs] at h
  | [_] => simp [adjPairs] at h
  | a :: b :: rest =>
    simp only [adjPairs, List.mem_cons] at h
    cases h with
    | inl heq =>
      subst heq
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem a (List.mem_cons_self ..)⟩
    | inr htail =>
      have ⟨h1, h2⟩ := mem_adjPairs_mem htail
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

theorem mem_cycleEdges_mem {c : List Nat} {p : Nat × Nat} (h : p ∈ cycleEdges c) :
    p.1 ∈ c ∧ p.2 ∈ c := by
  match c with
  | [] => simp [cycleEdges] at h
  | a :: rest =>
    simp only [cycleEdges, List.mem_cons] at h
    cases h with
    | inl heq =>
      subst heq
      exact ⟨getLastD_mem a rest, List.mem_cons_self ..⟩
    | inr htail => exact mem_adjPairs_mem htail

theorem nodup_reverse {α : Type u} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ⟨ha, has⟩ := List.nodup_cons.mp h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih has, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun x hx y hy hxy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy; subst hxy
    exact ha (List.mem_reverse.mp hx)

theorem adjPairs_reverse (l : List Nat) :
    adjPairs l.reverse = (adjPairs l).reverse.map Prod.swap := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      have hrev_ne : (b :: bs).reverse ≠ [] := by simp
      match hbr : (b :: bs).reverse with
      | [] => exact absurd hbr hrev_ne
      | x :: xs =>
        have hlast : xs.getLastD x = b := by
          rw [← getLastD_cons x xs b, ← hbr, List.reverse_cons, getLastD_append_singleton]
        rw [List.reverse_cons, hbr, List.cons_append, adjPairs_append_singleton x xs a, hlast]
        rw [← hbr, ih]
        simp [adjPairs]

theorem sumMap_reverse {α : Type u} (l : List α) (f : α → Nat) :
    sumMap l.reverse f = sumMap l f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.reverse_cons, sumMap_append, sumMap_cons, sumMap_nil, ih]
    omega

theorem isSimpleCycle_reverse {G : MGraph} {c : List Nat} (hc : IsSimpleCycle G c) :
    IsSimpleCycle G c.reverse := by
  rcases hc with ⟨hnodup, hlen, hedges⟩
  refine ⟨nodup_reverse hnodup, by simpa using hlen, ?_⟩
  match c with
  | [] => simp at hlen
  | a :: rest =>
    have hrest_ne : rest ≠ [] := by
      intro h; subst h; simp at hlen
    have hrev_ne : rest.reverse ≠ [] := by simp [hrest_ne]
    match hr : rest.reverse with
    | [] => exact absurd hr hrev_ne
    | b :: bs =>
      have hb_eq : b = rest.getLastD a := by
        have h1 : rest = (b :: bs).reverse := by rw [← hr, List.reverse_reverse]
        rw [h1, List.reverse_cons, getLastD_append_singleton]
      have hce_rev : cycleEdges ((a :: rest).reverse) =
          (a, b) :: adjPairs ((a :: rest).reverse) := by
        rw [List.reverse_cons, hr, List.cons_append]
        simp only [cycleEdges, getLastD_append_singleton]
      intro e he
      rw [hce_rev, List.mem_cons] at he
      cases he with
      | inl h =>
        subst h
        rw [hb_eq, G.symm]
        exact hedges (rest.getLastD a, a) (by simp [cycleEdges])
      | inr h =>
        rw [adjPairs_reverse, List.mem_map] at h
        obtain ⟨p, hp, rfl⟩ := h
        have hp' : p ∈ adjPairs (a :: rest) := List.mem_reverse.mp hp
        rw [G.symm]
        exact hedges p (by simp [cycleEdges, hp'])

theorem cycleWeight_reverse {G : MGraph} {c : List Nat} (hlen : c.length ≥ 2) :
    cycleWeight G c.reverse = cycleWeight G c := by
  match c with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: rest =>
    have hrev_ne : (b :: rest).reverse ≠ [] := by simp
    match hr : (b :: rest).reverse with
    | [] => exact absurd hr hrev_ne
    | z :: zs =>
      have hz_eq : z = (b :: rest).getLastD a := by
        have h1 : b :: rest = (z :: zs).reverse := by rw [← hr, List.reverse_reverse]
        rw [h1, List.reverse_cons, getLastD_append_singleton]
      unfold cycleWeight
      have hce_rev : cycleEdges ((a :: b :: rest).reverse) =
          (a, z) :: adjPairs ((a :: b :: rest).reverse) := by
        rw [List.reverse_cons, hr, List.cons_append]
        simp only [cycleEdges, getLastD_append_singleton]
      rw [hce_rev, adjPairs_reverse]
      simp only [cycleEdges, sumMap_cons, sumMap_map, sumMap_reverse]
      rw [hz_eq, edgeWeight_symm G a ((b :: rest).getLastD a)]
      congr 1
      apply sumMap_congr
      intro p _
      exact edgeWeight_symm G p.2 p.1

/-! ### Helper Lemmas for `isTriEdge` and No Heavy Triangles -/

theorem isTriEdge_iff (u v w a b : Nat) :
    isTriEdge u v w a b = true ↔
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) ∨
    (a = v ∧ b = w) ∨ (a = w ∧ b = v) ∨
    (a = w ∧ b = u) ∨ (a = u ∧ b = w) := by
  unfold isTriEdge
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

theorem isStarEdge_iff (x u v w a b : Nat) :
    isStarEdge x u v w a b = true ↔
    (a = x ∧ (b = u ∨ b = v ∨ b = w)) ∨ (b = x ∧ (a = u ∨ a = v ∨ a = w)) := by
  unfold isStarEdge
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

theorem isTriEdge_of_mem_ne {u v w a b : Nat}
    (ha : a = u ∨ a = v ∨ a = w) (hb : b = u ∨ b = v ∨ b = w) (hab : a ≠ b) :
    isTriEdge u v w a b = true := by
  rw [isTriEdge_iff]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | simp

theorem three_elem_other {u v w a b c z : Nat}
    (ha : a = u ∨ a = v ∨ a = w) (hb : b = u ∨ b = v ∨ b = w) (hc : c = u ∨ c = v ∨ c = w)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hz : z = u ∨ z = v ∨ z = w) (hza : z ≠ a) : z = c ∨ z = b := by
  omega

theorem tri_edge_hits_endpoint {u v w a b p1 p2 : Nat}
    (ha : a = u ∨ a = v ∨ a = w) (hb : b = u ∨ b = v ∨ b = w)
    (hp1 : p1 = u ∨ p1 = v ∨ p1 = w) (hp2 : p2 = u ∨ p2 = v ∨ p2 = w)
    (hab : a ≠ b) (hp : p1 ≠ p2) (hp2a : p2 ≠ a) (hp1b : p1 ≠ b) :
    p1 = a ∨ p2 = b := by
  omega

/-- Every triangle in a `WeightedGirthGe6` graph is a `(1, 1, 1)`-triangle (no heavy triangle). -/
theorem wg_ge_6_no_heavy_triangle {G : MGraph} (hwg : WeightedGirthGe6 G)
    {u v w : Nat} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (h1 : G.m u v ≥ 1) (h2 : G.m v w ≥ 1) (h3 : G.m w u ≥ 1) :
    G.m u v = 1 ∧ G.m v w = 1 ∧ G.m w u = 1 := by
  have hle := hwg.1
  have hcyc : IsSimpleCycle G [u, v, w] := by
    refine ⟨?_, by simp, ?_⟩
    · simp [huv, hvw, hwu.symm]
    · intro e he
      simp only [cycleEdges, adjPairs, getLastD_cons, getLastD_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> dsimp only <;> omega
  have hw := hwg.2 [u, v, w] hcyc
  simp only [cycleWeight, cycleEdges, adjPairs, getLastD_cons, getLastD_nil,
    sumMap_cons, sumMap_nil, edgeWeight] at hw
  have hle1 := hle u v
  have hle2 := hle v w
  have hle3 := hle w u
  split at hw <;> split at hw <;> split at hw <;> omega

/-- In a `WeightedGirthGe6` graph, the 3 double-edge neighbors of a YY-vertex form an independent set. -/
theorem wg_ge_6_yy_nbrs_indep {G : MGraph} (hwg : WeightedGirthGe6 G)
    {x u v : Nat} (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hmu : G.m x u = 2) (hmv : G.m x v = 2) :
    G.m u v = 0 := by
  apply Classical.byContradiction
  intro hne
  have hpos : G.m u v ≥ 1 := by omega
  have hcyc : IsSimpleCycle G [x, u, v] := by
    refine ⟨?_, by simp, ?_⟩
    · simp [hxu, hxv, huv]
    · intro e he
      simp only [cycleEdges, adjPairs, getLastD_cons, getLastD_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> dsimp only
      · rw [G.symm]; omega
      · omega
      · omega
  have hw := hwg.2 [x, u, v] hcyc
  simp only [cycleWeight, cycleEdges, adjPairs, getLastD_cons, getLastD_nil,
    sumMap_cons, sumMap_nil, edgeWeight] at hw
  have hvx : G.m v x = 2 := by rw [G.symm]; exact hmv
  rw [if_pos hvx, if_pos hmu] at hw
  split at hw <;> omega

/-- Helper: in a duplicate-free list `a :: rest` of length ≥ 3 with last element `b`,
no pair `(p, q) ∈ adjPairs (a :: rest)` has `{p, q} = {a, b}`. -/
theorem adjPairs_no_endpoints {a b : Nat} {rest : List Nat}
    (hnodup : (a :: rest).Nodup) (hlen : (a :: rest).length ≥ 3)
    (hlast : rest.getLastD a = b) {p : Nat × Nat} (hp : p ∈ adjPairs (a :: rest)) :
    ¬ ((p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a)) := by
  have ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnodup
  match rest with
  | [] => simp at hlen
  | [_] => simp at hlen
  | y :: z :: zs =>
    simp only [getLastD_cons] at hlast
    cases List.mem_cons.mp hp with
    | inl h =>
      subst h
      rintro (⟨_, hyb⟩ | ⟨hab, _⟩)
      · dsimp only at hyb
        have hb_in : b ∈ z :: zs := hlast ▸ getLastD_mem z zs
        have hy_not : y ∉ z :: zs := (List.nodup_cons.mp hrest_nd).1
        exact hy_not (hyb ▸ hb_in)
      · dsimp only at hab
        have hb_in : b ∈ y :: z :: zs := List.mem_cons_of_mem y (hlast ▸ getLastD_mem z zs)
        exact ha_not (hab ▸ hb_in)
    | inr htail =>
      have ⟨hp1, hp2⟩ := mem_adjPairs_mem htail
      rintro (⟨hp1a, _⟩ | ⟨_, hp2a⟩)
      · exact ha_not (hp1a ▸ hp1)
      · exact ha_not (hp2a ▸ hp2)

/-- Helper: in a duplicate-free list `a :: rest` ending at `b`, if `p ∈ adjPairs (a :: rest)`,
then `p.2 ≠ a` and `p.1 ≠ b`. -/
theorem adjPairs_not_head_snd_not_last_fst {a b : Nat} {rest : List Nat}
    (hnodup : (a :: rest).Nodup) (hlast : rest.getLastD a = b)
    {p : Nat × Nat} (hp : p ∈ adjPairs (a :: rest)) :
    p.2 ≠ a ∧ p.1 ≠ b := by
  have ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnodup
  constructor
  · intro hp2a
    match rest with
    | [] => simp [adjPairs] at hp
    | y :: ys =>
      simp only [adjPairs, List.mem_cons] at hp
      cases hp with
      | inl h =>
        subst h
        exact ha_not (hp2a ▸ List.mem_cons_self ..)
      | inr htail =>
        have ⟨_, hp2⟩ := mem_adjPairs_mem htail
        exact ha_not (hp2a ▸ hp2)
  · -- By reversing, `p.1 = b` would mean `p.1` is the head of `(a :: rest).reverse` appearing as `q.2`
    intro hp1b
    have hrev_nd : (a :: rest).reverse.Nodup := nodup_reverse hnodup
    have hrev_mem : (p.2, p.1) ∈ adjPairs (a :: rest).reverse := by
      rw [adjPairs_reverse, List.mem_map]
      exact ⟨p, List.mem_reverse.mpr hp, rfl⟩
    cases rest with
    | nil => simp [adjPairs] at hp
    | cons y ys =>
      have hne : (y :: ys).reverse ≠ [] := by simp
      match hr : (y :: ys).reverse with
      | [] => exact absurd hr hne
      | z :: zs =>
        have hz : z = b := by
          have h1 : y :: ys = (z :: zs).reverse := by rw [← hr, List.reverse_reverse]
          rw [← hlast, h1, List.reverse_cons, getLastD_append_singleton]
        rw [List.reverse_cons, hr, List.cons_append] at hrev_nd hrev_mem
        have ⟨hz_not, _⟩ := List.nodup_cons.mp hrev_nd
        -- `(p.2, p.1)` is in `adjPairs (z :: (zs ++ [a]))`, so `p.1 ∈ zs ++ [a]`
        have hp1_in : p.1 ∈ zs ++ [a] := by
          match hzs : zs ++ [a] with
          | [] => simp [hzs, adjPairs] at hrev_mem
          | w :: ws =>
            rw [hzs] at hrev_mem
            simp only [adjPairs, List.mem_cons] at hrev_mem
            cases hrev_mem with
            | inl h =>
              have : p.1 = w := congrArg Prod.snd h
              exact this ▸ List.mem_cons_self ..
            | inr htail =>
              exact (mem_adjPairs_mem htail).2
        exact hz_not (hz ▸ hp1b ▸ hp1_in)

/-- Helper: in a duplicate-free list `a :: y :: ys`, if `p ∈ adjPairs (a :: y :: ys)` and `p.1 = a`,
then `p.2 = y`. -/
theorem adjPairs_fst_head_eq {a y : Nat} {ys : List Nat}
    (hnodup : (a :: y :: ys).Nodup) {p : Nat × Nat} (hp : p ∈ adjPairs (a :: y :: ys))
    (hp1 : p.1 = a) : p.2 = y := by
  have ⟨ha_not, _⟩ := List.nodup_cons.mp hnodup
  simp only [adjPairs, List.mem_cons] at hp
  cases hp with
  | inl h => subst h; rfl
  | inr htail =>
    have ⟨h1, _⟩ := mem_adjPairs_mem htail
    exact absurd (hp1 ▸ h1) ha_not

/-! ### Theorem 1a: `WeightedGirthGe6` is Preserved Under `DeltaYYStep` -/

/-- **Theorem 1a:** `WeightedGirthGe6` is preserved under `DeltaYYStep`. -/
theorem wg_ge_6_preserved_deltaYY {G G' : MGraph}
    (hwg : WeightedGirthGe6 G) (hstep : DeltaYYStep G G') :
    WeightedGirthGe6 G' := by
  rcases hstep with ⟨u, v, w, x, huv, hvw, hwu, hu, hv, hw, hx, hmuv, hmvw, hmwu, hverts, hm⟩
  have ⟨huv1, hvw1, hwu1⟩ := wg_ge_6_no_heavy_triangle hwg huv hvw hwu hmuv hmvw hmwu
  have hxne : x ≠ u ∧ x ≠ v ∧ x ≠ w :=
    ⟨fun h => hx (h ▸ hu), fun h => hx (h ▸ hv), fun h => hx (h ▸ hw)⟩
  -- On triangle edges, G'.m is 0
  have htri_zero : ∀ a b, isTriEdge u v w a b = true → G'.m a b = 0 := by
    intro a b ht
    rw [isTriEdge_iff] at ht
    have hax : a ≠ x := by rcases ht with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [hxne.1.symm, hxne.2.1.symm, hxne.2.2.symm]
    have hbx : b ≠ x := by rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [hxne.1.symm, hxne.2.1.symm, hxne.2.2.symm]
    have hs : isStarEdge x u v w a b = false := by
      unfold isStarEdge; simp [hax, hbx]
    have ht' : isTriEdge u v w a b = true := (isTriEdge_iff u v w a b).mpr ht
    rw [hm a b, hs, if_neg (by decide), if_neg (fun h => h.elim hax hbx), if_pos ht']
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · rw [G.symm]; omega
    · omega
    · rw [G.symm]; omega
    · omega
    · rw [G.symm]; omega
  -- For any edge (a, b) with G'.m a b > 0 and a ≠ x, b ≠ x: G'.m a b = G.m a b
  have hnonx_eq : ∀ a b, a ≠ x → b ≠ x → G'.m a b > 0 → G'.m a b = G.m a b := by
    intro a b hax hbx hpos
    by_cases ht : isTriEdge u v w a b = true
    · have := htri_zero a b ht; omega
    · have hs : isStarEdge x u v w a b = false := by unfold isStarEdge; simp [hax, hbx]
      rw [hm a b, hs, if_neg (by decide), if_neg (fun h => h.elim hax hbx), if_neg ht]
  constructor
  · -- max m ≤ 2
    intro a b
    rw [hm a b]
    split
    · omega
    · split
      · omega
      · split
        · have := hwg.1 a b; omega
        · exact hwg.1 a b
  · -- every simple cycle in G' has weight ≥ 6
    intro c hc
    by_cases hxc : x ∈ c
    · -- Case 2: x ∈ c. Rotate c so x is at the head.
      obtain ⟨k, rest, hk⟩ := exists_rotN_head hxc
      have hlen2 : c.length ≥ 2 := by have := hc.2.1; omega
      have hc' : IsSimpleCycle G' (x :: rest) := hk ▸ isSimpleCycle_rotN k hc
      have hw' : cycleWeight G' (x :: rest) = cycleWeight G' c := by
        rw [← hk]; exact cycleWeight_rotN k hlen2
      rw [← hw']
      match rest with
      | [] => have := hc'.2.1; simp at this
      | [a] => have := hc'.2.1; simp at this
      | a :: y :: ys =>
        have hnd : (x :: a :: y :: ys).Nodup := hc'.1
        have ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
        let b := (y :: ys).getLastD a
        have hb_def : b = (y :: ys).getLastD a := rfl
        have hxa_pos : G'.m x a > 0 :=
          hc'.2.2 (x, a) (by simp [cycleEdges, adjPairs])
        have hbx_pos : G'.m b x > 0 := by
          have hmem : (b, x) ∈ cycleEdges (x :: a :: y :: ys) := by
            simp only [cycleEdges, getLastD_cons, hb_def, List.mem_cons]
            exact Or.inl trivial
          exact hc'.2.2 (b, x) hmem
        have ha_tri : a = u ∨ a = v ∨ a = w := by
          rw [hm x a] at hxa_pos
          by_cases hs : isStarEdge x u v w x a = true
          · rw [isStarEdge_iff] at hs
            rcases hs with ⟨_, h⟩ | ⟨hax, _⟩
            · exact h
            · exact absurd (hax ▸ List.mem_cons_self ..) hx_not
          · simp [hs] at hxa_pos
        have hb_tri : b = u ∨ b = v ∨ b = w := by
          rw [hm b x] at hbx_pos
          by_cases hs : isStarEdge x u v w b x = true
          · rw [isStarEdge_iff] at hs
            rcases hs with ⟨hbx, _⟩ | ⟨_, h⟩
            · have hb_mem : b ∈ a :: y :: ys := getLastD_mem a (y :: ys)
              exact absurd (hbx ▸ hb_mem) hx_not
            · exact h
          · simp [hs] at hbx_pos
        have hab_ne : a ≠ b := by
          intro heq
          have hb_in : b ∈ y :: ys := by
            rw [hb_def, getLastD_cons]; exact getLastD_mem y ys
          have ha_not : a ∉ y :: ys := (List.nodup_cons.mp hrest_nd).1
          exact ha_not (heq ▸ hb_in)
        have hba_tri : isTriEdge u v w b a = true :=
          isTriEdge_of_mem_ne hb_tri ha_tri hab_ne.symm
        -- Cannot have length 2 in `a :: y :: ys`, i.e., `ys = []` would mean `y = b` and `G'.m a b > 0`
        have hlen_sub : (a :: y :: ys).length ≥ 3 := by
          cases ys with
          | nil =>
            have hyb : y = b := by simp [hb_def]
            have hay_pos : G'.m a y > 0 :=
              hc'.2.2 (a, y) (by simp [cycleEdges, adjPairs])
            rw [hyb] at hay_pos
            have hzero := htri_zero a b (by rw [isTriEdge_symm]; exact hba_tri)
            omega
          | cons z zs => simp
        -- Build simple cycle `a :: y :: ys` in G!
        have hba_G : G.m b a = 1 := by
          rw [isTriEdge_iff] at hba_tri
          rcases hba_tri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv1
          · rw [G.symm]; exact huv1
          · exact hvw1
          · rw [G.symm]; exact hvw1
          · exact hwu1
          · rw [G.symm]; exact hwu1
        have hsub_cyc : IsSimpleCycle G (a :: y :: ys) := by
          refine ⟨hrest_nd, hlen_sub, ?_⟩
          intro e he
          simp only [cycleEdges, List.mem_cons] at he
          cases he with
          | inl h =>
            subst h
            simp only [getLastD_cons] at hb_def ⊢
            rw [← hb_def]; omega
          | inr hp =>
            have ⟨hp1, hp2⟩ := mem_adjPairs_mem hp
            have hp1_ne : e.1 ≠ x := fun h => hx_not (h ▸ hp1)
            have hp2_ne : e.2 ≠ x := fun h => hx_not (h ▸ hp2)
            have hpos' : G'.m e.1 e.2 > 0 :=
              hc'.2.2 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
            rw [← hnonx_eq e.1 e.2 hp1_ne hp2_ne hpos']
            exact hpos'
        have hsub_w := hwg.2 (a :: y :: ys) hsub_cyc
        -- Compare weights: cycleWeight G' (x :: a :: y :: ys) = cycleWeight G (a :: y :: ys)
        have hxa_2 : G'.m x a = 2 := by
          rw [hm x a]
          have hs : isStarEdge x u v w x a = true := (isStarEdge_iff ..).mpr (Or.inl ⟨rfl, ha_tri⟩)
          simp [hs]
        have hbx_2 : G'.m b x = 2 := by
          rw [hm b x]
          have hs : isStarEdge x u v w b x = true := (isStarEdge_iff ..).mpr (Or.inr ⟨rfl, hb_tri⟩)
          simp [hs]
        have hpw_eq : pathWeight G' (a :: y :: ys) = pathWeight G (a :: y :: ys) := by
          apply sumMap_congr
          intro e hp
          have ⟨hp1, hp2⟩ := mem_adjPairs_mem hp
          have hp1_ne : e.1 ≠ x := fun h => hx_not (h ▸ hp1)
          have hp2_ne : e.2 ≠ x := fun h => hx_not (h ▸ hp2)
          have hpos' : G'.m e.1 e.2 > 0 :=
            hc'.2.2 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
          unfold edgeWeight
          rw [hnonx_eq e.1 e.2 hp1_ne hp2_ne hpos']
        have hcw' : cycleWeight G' (x :: a :: y :: ys) =
            edgeWeight G' b x + edgeWeight G' x a + pathWeight G' (a :: y :: ys) := by
          simp only [cycleWeight, cycleEdges, adjPairs, getLastD_cons, hb_def,
            sumMap_cons, pathWeight, Nat.add_assoc]
        have hcw : cycleWeight G (a :: y :: ys) =
            edgeWeight G b a + pathWeight G (a :: y :: ys) := by
          simp only [cycleWeight, cycleEdges, getLastD_cons, hb_def, sumMap_cons, pathWeight]
        have hew_bx : edgeWeight G' b x = 1 := by simp [edgeWeight, hbx_2]
        have hew_xa : edgeWeight G' x a = 1 := by simp [edgeWeight, hxa_2]
        have hew_ba : edgeWeight G b a = 2 := by simp [edgeWeight, hba_G]
        omega
    · -- Case 1: x ∉ c. Then c is a simple cycle in G with the exact same weights.
      have hsub_cyc : IsSimpleCycle G c := by
        refine ⟨hc.1, hc.2.1, ?_⟩
        intro e he
        have ⟨he1, he2⟩ := mem_cycleEdges_mem he
        have h1 : e.1 ≠ x := fun h => hxc (h ▸ he1)
        have h2 : e.2 ≠ x := fun h => hxc (h ▸ he2)
        have hpos' := hc.2.2 e he
        rw [← hnonx_eq e.1 e.2 h1 h2 hpos']
        exact hpos'
      have hw_eq : cycleWeight G' c = cycleWeight G c := by
        apply sumMap_congr
        intro e he
        have ⟨he1, he2⟩ := mem_cycleEdges_mem he
        have h1 : e.1 ≠ x := fun h => hxc (h ▸ he1)
        have h2 : e.2 ≠ x := fun h => hxc (h ▸ he2)
        have hpos' := hc.2.2 e he
        unfold edgeWeight
        rw [hnonx_eq e.1 e.2 h1 h2 hpos']
      rw [hw_eq]
      exact hwg.2 c hsub_cyc

/-! ### Theorem 1b: `WeightedGirthGe6` is Preserved Under `YYDeltaStep` -/

/-- **Theorem 1b:** `WeightedGirthGe6` is preserved under `YYDeltaStep`. -/
theorem wg_ge_6_preserved_yyDelta {G G' : MGraph}
    (hwg : WeightedGirthGe6 G) (hstep : YYDeltaStep G G') :
    WeightedGirthGe6 G' := by
  obtain ⟨x, u, v, w, huv, hvw, hwu, hx, hu, hv, hw, hxu, hxv, hxw,
    hmu, hmv, hmw, hother, hverts, hm⟩ := (yyDeltaStep_iff G G').mp hstep
  -- No pair among {u, v, w} is already adjacent in G!
  have huv0 : G.m u v = 0 := wg_ge_6_yy_nbrs_indep hwg hxu hxv huv hmu hmv
  have hvw0 : G.m v w = 0 := wg_ge_6_yy_nbrs_indep hwg hxv hxw hvw hmv hmw
  have hwu0 : G.m w u = 0 := wg_ge_6_yy_nbrs_indep hwg hxw hxu hwu hmw hmu
  -- On triangle edges, G'.m = 1
  have htri_one : ∀ a b, isTriEdge u v w a b = true → G'.m a b = 1 := by
    intro a b ht
    rw [isTriEdge_iff] at ht
    have hax : a ≠ x := by rcases ht with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [hxu.symm, hxv.symm, hxw.symm]
    have hbx : b ≠ x := by rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [hxu.symm, hxv.symm, hxw.symm]
    have ht' : isTriEdge u v w a b = true := (isTriEdge_iff u v w a b).mpr ht
    rw [hm a b, if_neg (fun h => h.elim hax hbx), if_pos ht']
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · rw [G.symm]; omega
    · omega
    · rw [G.symm]; omega
    · omega
    · rw [G.symm]; omega
  -- Helper: for any edge (a, b) with G'.m a b > 0 and ¬ isTriEdge u v w a b, G'.m a b = G.m a b
  have hnontri_eq : ∀ a b, G'.m a b > 0 → isTriEdge u v w a b = false → G'.m a b = G.m a b := by
    intro a b hpos hnt
    rw [hm a b] at hpos ⊢
    by_cases hxab : a = x ∨ b = x
    · simp [hxab] at hpos
    · simp [hxab, hnt]
  -- Helper: x is not in any simple cycle of G'
  have hx_not_in : ∀ c, IsSimpleCycle G' c → x ∉ c := by
    intro c hc hmem
    -- Every vertex in a simple cycle is incident to an edge in G'
    match c with
    | [] => contradiction
    | a :: rest =>
      have hlen2 : (a :: rest).length ≥ 2 := by have := hc.2.1; omega
      obtain ⟨k, tail, hk⟩ := exists_rotN_head hmem
      have hc' := hk ▸ isSimpleCycle_rotN k hc
      match tail with
      | [] => have := hc'.2.1; simp at this
      | y :: ys =>
        have hpos : G'.m x y > 0 := hc'.2.2 (x, y) (by simp [cycleEdges, adjPairs])
        rw [hm x y] at hpos
        simp at hpos
  -- Helper: if `a :: rest` is a simple cycle in G' with `a, b ∈ {u, v, w}` (where `b = rest.getLastD a`)
  -- and NO edge in `adjPairs (a :: rest)` is a triangle edge, then `x :: a :: rest` is a simple cycle in G
  -- with the exact same weight ≥ 6!
  have hsplice_same : ∀ (a : Nat) (rest : List Nat),
      IsSimpleCycle G' (a :: rest) →
      (a = u ∨ a = v ∨ a = w) →
      (rest.getLastD a = u ∨ rest.getLastD a = v ∨ rest.getLastD a = w) →
      (∀ e ∈ adjPairs (a :: rest), isTriEdge u v w e.1 e.2 = false) →
      cycleWeight G' (a :: rest) ≥ 6 := by
    intro a rest hc' ha hb hno_tri
    have hx_not : x ∉ a :: rest := hx_not_in (a :: rest) hc'
    let b := rest.getLastD a
    have hb_def : b = rest.getLastD a := rfl
    have hxa : G.m x a = 2 := by rcases ha with rfl | rfl | rfl <;> assumption
    have hbx : G.m b x = 2 := by
      rw [G.symm]; rcases hb with h | h | h <;> rw [hb_def, h] <;> assumption
    have hba_ne : b ≠ a := by
      intro heq
      have hpos := hc'.2.2 (b, a) (by simp [cycleEdges, hb_def])
      rw [heq, G'.loopless] at hpos; omega
    have hba_tri : isTriEdge u v w b a = true :=
      isTriEdge_of_mem_ne (hb_def ▸ hb) ha hba_ne
    have hba_1 : G'.m b a = 1 := htri_one b a hba_tri
    have hcycG : IsSimpleCycle G (x :: a :: rest) := by
      refine ⟨List.nodup_cons.mpr ⟨hx_not, hc'.1⟩, by have := hc'.2.1; simp at this ⊢; omega, ?_⟩
      intro e he
      simp only [cycleEdges, adjPairs, getLastD_cons, ← hb_def, List.mem_cons] at he
      rcases he with rfl | rfl | hp
      · dsimp only; omega
      · dsimp only; omega
      · have hpos' : G'.m e.1 e.2 > 0 := hc'.2.2 e (by simp [cycleEdges, hp])
        rw [← hnontri_eq e.1 e.2 hpos' (hno_tri e hp)]
        exact hpos'
    have hwG := hwg.2 (x :: a :: rest) hcycG
    have hpw_eq : pathWeight G' (a :: rest) = pathWeight G (a :: rest) := by
      apply sumMap_congr
      intro e hp
      have hpos' : G'.m e.1 e.2 > 0 := hc'.2.2 e (by simp [cycleEdges, hp])
      unfold edgeWeight
      rw [hnontri_eq e.1 e.2 hpos' (hno_tri e hp)]
    have hcwG : cycleWeight G (x :: a :: rest) =
        edgeWeight G b x + edgeWeight G x a + pathWeight G (a :: rest) := by
      simp only [cycleWeight, cycleEdges, adjPairs, getLastD_cons, ← hb_def,
        sumMap_cons, pathWeight, Nat.add_assoc]
    have hcwG' : cycleWeight G' (a :: rest) =
        edgeWeight G' b a + pathWeight G' (a :: rest) := by
      simp only [cycleWeight, cycleEdges, ← hb_def, sumMap_cons, pathWeight]
    have hew_bx : edgeWeight G b x = 1 := by simp [edgeWeight, hbx]
    have hew_xa : edgeWeight G x a = 1 := by simp [edgeWeight, hxa]
    have hew_ba : edgeWeight G' b a = 2 := by simp [edgeWeight, hba_1]
    omega
  -- Helper: if `a :: c :: rest` is a simple cycle in G' of length ≥ 4 with `{a, c, b} = {u, v, w}`
  -- (where `b = (c :: rest).getLastD a`), then replacing `a` by `x` gives `x :: c :: rest` in G
  -- with weight 2 less, so `cycleWeight G' (a :: c :: rest) ≥ 8 ≥ 6`!
  have hsplice_drop : ∀ (a c : Nat) (rest : List Nat),
      IsSimpleCycle G' (a :: c :: rest) →
      (a :: c :: rest).length ≥ 4 →
      (a = u ∨ a = v ∨ a = w) →
      (c = u ∨ c = v ∨ c = w) →
      ((c :: rest).getLastD a = u ∨ (c :: rest).getLastD a = v ∨ (c :: rest).getLastD a = w) →
      cycleWeight G' (a :: c :: rest) ≥ 6 := by
    intro a c rest hc' hlen4 ha hc_tri hb
    have hx_not : x ∉ a :: c :: rest := hx_not_in (a :: c :: rest) hc'
    have ⟨ha_not, hcr_nd⟩ := List.nodup_cons.mp hc'.1
    let b := rest.getLastD c
    have hb_def : b = rest.getLastD c := rfl
    have hb_eq : (c :: rest).getLastD a = b := getLastD_cons c rest a
    rw [hb_eq] at hb
    -- Since a, c, b are distinct elements of {u, v, w}, a ∉ c :: rest, and b = rest.getLastD c,
    -- NO pair in adjPairs (c :: rest) is a triangle edge!
    have hno_tri_cr : ∀ e ∈ adjPairs (c :: rest), isTriEdge u v w e.1 e.2 = false := by
      intro e he
      apply Classical.byContradiction
      intro hne
      have ht : isTriEdge u v w e.1 e.2 = true := by
        cases h : isTriEdge u v w e.1 e.2 <;> simp_all
      have ⟨he1, he2⟩ := mem_adjPairs_mem he
      have hne_a1 : e.1 ≠ a := fun h => ha_not (h ▸ he1)
      have hne_a2 : e.2 ≠ a := fun h => ha_not (h ▸ he2)
      have hne_cb := adjPairs_no_endpoints hcr_nd (by simp at hlen4 ⊢; omega) hb_def he
      have hne_e : e.1 ≠ e.2 := by
        have hpos := hc'.2.2 e (by simp [cycleEdges, adjPairs, he])
        intro h; rw [h, G'.loopless] at hpos; omega
      -- Since e.1, e.2 ∈ {u, v, w}, e.1 ≠ e.2, e.1 ≠ a, e.2 ≠ a, we must have {e.1, e.2} = {c, b}!
      have ha_ne_c : a ≠ c := fun h => ha_not (h ▸ List.mem_cons_self ..)
      have ha_ne_b : a ≠ b := fun h => ha_not (h ▸ getLastD_mem c rest)
      have hc_ne_b : c ≠ b := by
        have ⟨hc_not, _⟩ := List.nodup_cons.mp hcr_nd
        cases rest with
        | nil => simp at hlen4
        | cons z zs =>
          intro h
          have hb_in : b ∈ z :: zs := by rw [hb_def, getLastD_cons]; exact getLastD_mem z zs
          exact hc_not (h ▸ hb_in)
      rw [isTriEdge_iff] at ht
      -- Every element of {u, v, w} \ {a} is either c or b!
      have hmem_cb : ∀ z, (z = u ∨ z = v ∨ z = w) → z ≠ a → z = c ∨ z = b :=
        fun z hz hza => three_elem_other ha hb hc_tri ha_ne_b ha_ne_c hc_ne_b.symm hz hza
      have he1_tri : e.1 = u ∨ e.1 = v ∨ e.1 = w := by
        rcases ht with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
      have he2_tri : e.2 = u ∨ e.2 = v ∨ e.2 = w := by
        rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
      rcases hmem_cb e.1 he1_tri hne_a1 with h1 | h1 <;>
        rcases hmem_cb e.2 he2_tri hne_a2 with h2 | h2
      · exact hne_e (h1.trans h2.symm)
      · exact hne_cb (Or.inl ⟨h1, h2⟩)
      · exact hne_cb (Or.inr ⟨h1, h2⟩)
      · exact hne_e (h1.trans h2.symm)
    -- Now `x :: c :: rest` is a simple cycle in G!
    have hxc_2 : G.m x c = 2 := by rcases hc_tri with rfl | rfl | rfl <;> assumption
    have hbx_2 : G.m b x = 2 := by
      rw [G.symm]; rcases hb with h | h | h <;> rw [h] <;> assumption
    have hcycG : IsSimpleCycle G (x :: c :: rest) := by
      refine ⟨List.nodup_cons.mpr ⟨fun h => hx_not (List.mem_cons_of_mem a h), hcr_nd⟩,
        by simp at hlen4 ⊢; omega, ?_⟩
      intro e he
      simp only [cycleEdges, adjPairs, getLastD_cons, ← hb_def, List.mem_cons] at he
      rcases he with rfl | rfl | hp
      · dsimp only; omega
      · dsimp only; omega
      · have hpos' : G'.m e.1 e.2 > 0 :=
          hc'.2.2 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
        rw [← hnontri_eq e.1 e.2 hpos' (hno_tri_cr e hp)]
        exact hpos'
    have hwG := hwg.2 (x :: c :: rest) hcycG
    have hpw_eq : pathWeight G' (c :: rest) = pathWeight G (c :: rest) := by
      apply sumMap_congr
      intro e hp
      have hpos' : G'.m e.1 e.2 > 0 :=
        hc'.2.2 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
      unfold edgeWeight
      rw [hnontri_eq e.1 e.2 hpos' (hno_tri_cr e hp)]
    have hac_ne : a ≠ c := fun h => ha_not (h ▸ List.mem_cons_self ..)
    have hba_ne : b ≠ a := fun h => ha_not (h ▸ getLastD_mem c rest)
    have hac_tri : isTriEdge u v w a c = true := isTriEdge_of_mem_ne ha hc_tri hac_ne
    have hba_tri : isTriEdge u v w b a = true := isTriEdge_of_mem_ne hb ha hba_ne
    have hac_1 : G'.m a c = 1 := htri_one a c hac_tri
    have hba_1 : G'.m b a = 1 := htri_one b a hba_tri
    have hcwG : cycleWeight G (x :: c :: rest) =
        edgeWeight G b x + edgeWeight G x c + pathWeight G (c :: rest) := by
      simp only [cycleWeight, cycleEdges, adjPairs, getLastD_cons, ← hb_def,
        sumMap_cons, pathWeight, Nat.add_assoc]
    have hcwG' : cycleWeight G' (a :: c :: rest) =
        edgeWeight G' b a + edgeWeight G' a c + pathWeight G' (c :: rest) := by
      simp only [cycleWeight, cycleEdges, adjPairs, getLastD_cons, ← hb_def,
        sumMap_cons, pathWeight, Nat.add_assoc]
    have hew_bx : edgeWeight G b x = 1 := by simp [edgeWeight, hbx_2]
    have hew_xc : edgeWeight G x c = 1 := by simp [edgeWeight, hxc_2]
    have hew_ba : edgeWeight G' b a = 2 := by simp [edgeWeight, hba_1]
    have hew_ac : edgeWeight G' a c = 2 := by simp [edgeWeight, hac_1]
    omega
  constructor
  · -- max m ≤ 2
    intro a b
    by_cases ht : isTriEdge u v w a b = true
    · have := htri_one a b ht; omega
    · rw [hm a b]
      split
      · omega
      · exact hwg.1 a b
  · -- every simple cycle in G' has weight ≥ 6
    intro c hc
    by_cases hhas_tri : ∃ e ∈ cycleEdges c, isTriEdge u v w e.1 e.2 = true
    · -- Rotate c so that a triangle edge `(b, a)` is the wrap-around edge!
      obtain ⟨e, he_mem, he_tri⟩ := hhas_tri
      obtain ⟨rest, hc', hw_eq, _, hlast⟩ := cycle_rotate_to_edge hc he_mem
      rw [← hw_eq]
      let a := e.2
      let b := e.1
      have ha_tri : a = u ∨ a = v ∨ a = w := by
        rw [isTriEdge_iff] at he_tri; omega
      have hb_tri : b = u ∨ b = v ∨ b = w := by
        rw [isTriEdge_iff] at he_tri; omega
      -- Check if `adjPairs (a :: rest)` has any triangle edge!
      by_cases hno_tri : ∀ p ∈ adjPairs (a :: rest), isTriEdge u v w p.1 p.2 = false
      · exact hsplice_same a rest hc' ha_tri (hlast ▸ hb_tri) hno_tri
      · -- There is at least one triangle edge `p ∈ adjPairs (a :: rest)`!
        have hex : ∃ p ∈ adjPairs (a :: rest), isTriEdge u v w p.1 p.2 = true := by
          apply Classical.byContradiction
          intro hall
          apply hno_tri
          intro p hp
          cases h : isTriEdge u v w p.1 p.2
          · rfl
          · exact absurd ⟨p, hp, h⟩ hall
        obtain ⟨p, hp_mem, hp_tri⟩ := hex
        -- Case split on `(a :: rest).length = 3` vs `≥ 4`
        match rest with
        | [] => have := hc'.2.1; simp at this
        | [_] => have := hc'.2.1; simp at this
        | [y, z] =>
          -- Length 3: cycle is `[a, y, b]` with `z = b`
          have hzb : z = b := by simpa [getLastD_cons] using hlast
          subst hzb
          -- Since `p ∈ adjPairs [a, y, b] = [(a, y), (y, b)]` is a triangle edge, `y ∈ {u, v, w}`!
          have hy_tri : y = u ∨ y = v ∨ y = w := by
            simp only [adjPairs, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
            rw [isTriEdge_iff] at hp_tri
            rcases hp_mem with rfl | rfl <;> dsimp only at hp_tri <;> omega
          -- All 3 edges of `[a, y, b]` are triangle edges, so weight = 2 + 2 + 2 = 6!
          have hnd := hc'.1
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
          have hay_ne : a ≠ y := fun h => hnd.1 (Or.inl h)
          have hab_ne : a ≠ b := fun h => hnd.1 (Or.inr h)
          have hyb_ne : y ≠ b := hnd.2.1
          have htri_ay : isTriEdge u v w a y = true :=
            isTriEdge_of_mem_ne ha_tri hy_tri hay_ne
          have htri_yb : isTriEdge u v w y b = true :=
            isTriEdge_of_mem_ne hy_tri hb_tri hyb_ne
          have h1 : G'.m e.1 e.2 = 1 := htri_one e.1 e.2 he_tri
          have h2 : G'.m e.2 y = 1 := htri_one e.2 y htri_ay
          have h3 : G'.m y e.1 = 1 := htri_one y e.1 htri_yb
          simp only [cycleWeight, cycleEdges, adjPairs, getLastD_cons, getLastD_nil,
            sumMap_cons, sumMap_nil, edgeWeight]
          rw [h1, h2, h3]
          decide
        | y :: z :: w₁ :: ws =>
          -- Length ≥ 4!
          have hlen4 : (a :: y :: z :: w₁ :: ws).length ≥ 4 := by simp
          -- Since `p ∈ adjPairs (a :: y :: z :: w₁ :: ws)` is a triangle edge, `p.1, p.2 ∈ {u, v, w}`
          -- and `p.1 ≠ p.2`, and by `adjPairs_no_endpoints` and `adjPairs_not_head_snd_not_last_fst`,
          -- either `p.1 = a` (so `y = p.2 ∈ {u, v, w}`) OR `p.2 = b` (so `p.1 ∈ {u, v, w}` is the
          -- second element of `(a :: y :: z :: w₁ :: ws).reverse`)!
          have ⟨hp2_ne_a, hp1_ne_b⟩ := adjPairs_not_head_snd_not_last_fst hc'.1 hlast hp_mem
          have hp_ne : p.1 ≠ p.2 := by
            have hpos := hc'.2.2 p (List.mem_cons_of_mem _ hp_mem)
            intro h; rw [h, G'.loopless] at hpos; omega
          have hp1_tri : p.1 = u ∨ p.1 = v ∨ p.1 = w := by
            rw [isTriEdge_iff] at hp_tri
            rcases hp_tri with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
          have hp2_tri : p.2 = u ∨ p.2 = v ∨ p.2 = w := by
            rw [isTriEdge_iff] at hp_tri
            rcases hp_tri with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
          -- Since {u, v, w} has only 3 elements, a ≠ b, p.1 ≠ p.2, p.2 ≠ a, p.1 ≠ b:
          -- either p.1 = a or p.2 = b!
          have hab_ne : a ≠ b := by
            have hpos := hc'.2.2 (b, a) (by simp only [cycleEdges, hlast, List.mem_cons]; exact Or.inl rfl)
            intro h; rw [h, G'.loopless] at hpos; omega
          have hcases : p.1 = a ∨ p.2 = b :=
            tri_edge_hits_endpoint ha_tri hb_tri hp1_tri hp2_tri hab_ne hp_ne hp2_ne_a hp1_ne_b
          cases hcases with
          | inl hp1a =>
            -- `p.1 = a`, so `p.2 = y`, hence `y ∈ {u, v, w}`!
            have hy_eq : p.2 = y := adjPairs_fst_head_eq hc'.1 hp_mem hp1a
            have hy_tri : y = u ∨ y = v ∨ y = w := hy_eq ▸ hp2_tri
            exact hsplice_drop a y (z :: w₁ :: ws) hc' hlen4 ha_tri hy_tri (hlast ▸ hb_tri)
          | inr hp2b =>
            -- `p.2 = b`! Reverse the cycle `(a :: y :: z :: w₁ :: ws)`!
            rw [← cycleWeight_reverse (c := a :: y :: z :: w₁ :: ws) (by omega)]
            have hrev_cyc : IsSimpleCycle G' (a :: y :: z :: w₁ :: ws).reverse := isSimpleCycle_reverse hc'
            have hrev_len : (a :: y :: z :: w₁ :: ws).reverse.length ≥ 4 := by simp
            -- `(a :: y :: z :: w₁ :: ws).reverse` starts with `b` and ends with `a`,
            -- and its second element is `p.1 ∈ {u, v, w}`!
            match hr : (a :: y :: z :: w₁ :: ws).reverse with
            | [] => rw [hr] at hrev_len; simp at hrev_len
            | [_] => rw [hr] at hrev_len; simp at hrev_len
            | r₀ :: r₁ :: rs =>
              rw [hr] at hrev_cyc hrev_len
              have hr0_eq : r₀ = b := by
                have hne : (y :: z :: w₁ :: ws).reverse ≠ [] := by simp
                match hrr : (y :: z :: w₁ :: ws).reverse with
                | [] => exact absurd hrr hne
                | q :: qs =>
                  have h1 : y :: z :: w₁ :: ws = (q :: qs).reverse := by
                    rw [← hrr, List.reverse_reverse]
                  have hqb : q = b := by
                    dsimp only [b]
                    rw [← hlast, h1, List.reverse_cons, getLastD_append_singleton]
                  rw [List.reverse_cons, hrr, List.cons_append] at hr
                  have hr0q : r₀ = q := (List.cons.inj hr).1.symm
                  exact hr0q.trans hqb
              have hrlast_eq : (r₁ :: rs).getLastD r₀ = a := by
                have h1 : (r₀ :: r₁ :: rs).getLastD a = a := by
                  rw [← hr, List.reverse_cons, getLastD_append_singleton]
                simpa [getLastD_cons] using h1
              have hp_rev : (p.2, p.1) ∈ adjPairs (r₀ :: r₁ :: rs) := by
                rw [← hr, adjPairs_reverse, List.mem_map]
                exact ⟨p, List.mem_reverse.mpr hp_mem, rfl⟩
              have hr1_eq : p.1 = r₁ :=
                adjPairs_fst_head_eq hrev_cyc.1 hp_rev (hp2b.trans hr0_eq.symm)
              have hr1_tri : r₁ = u ∨ r₁ = v ∨ r₁ = w := hr1_eq ▸ hp1_tri
              exact hsplice_drop r₀ r₁ rs hrev_cyc hrev_len (hr0_eq ▸ hb_tri) hr1_tri
                (hrlast_eq ▸ ha_tri)
    · -- No edge of `c` is a triangle edge! Then `c` is already a simple cycle in `G`.
      have hno_tri : ∀ e ∈ cycleEdges c, isTriEdge u v w e.1 e.2 = false := by
        intro e he
        cases h : isTriEdge u v w e.1 e.2
        · rfl
        · exact absurd ⟨e, he, h⟩ hhas_tri
      have hcycG : IsSimpleCycle G c := by
        refine ⟨hc.1, hc.2.1, ?_⟩
        intro e he
        have hpos' := hc.2.2 e he
        rw [← hnontri_eq e.1 e.2 hpos' (hno_tri e he)]
        exact hpos'
      have hw_eq : cycleWeight G' c = cycleWeight G c := by
        apply sumMap_congr
        intro e he
        have hpos' := hc.2.2 e he
        unfold edgeWeight
        rw [hnontri_eq e.1 e.2 hpos' (hno_tri e he)]
      rw [hw_eq]
      exact hwg.2 c hcycG

/-- `WeightedGirthGe6` is preserved across any `DeltaYYEquiv` chain. -/
theorem wg_ge_6_preserved_equiv {G₁ G₂ : MGraph}
    (hwg : WeightedGirthGe6 G₁) (heq : DeltaYYEquiv G₁ G₂) :
    WeightedGirthGe6 G₂ := by
  induction heq with
  | refl => exact hwg
  | step_deltaYY hs _ ih => exact ih (wg_ge_6_preserved_deltaYY hwg hs)
  | step_yyDelta hs _ ih => exact ih (wg_ge_6_preserved_yyDelta hwg hs)

/-- For any simple graph `H`, `WeightedGirthGe6 (doubleGraph H) ↔ ¬ HasGirthLe5 H`. -/
theorem wg_ge_6_doubleGraph_iff {H : MGraph} (hS : H.isSimple) :
    WeightedGirthGe6 (doubleGraph H) ↔ ¬ HasGirthLe5 H := by
  constructor
  · intro hwg hg
    rcases hg with ⟨a, b, c, h1, h2, h3⟩ |
      ⟨v₀, v₁, v₂, v₃, h02, h13, h01, h12, h23, h30⟩ |
      ⟨v₀, v₁, v₂, v₃, v₄, h02, h03, h13, h14, h24, h01, h12, h23, h34, h40⟩
    · -- 3-cycle
      have hab : a ≠ b := fun h => by subst h; rw [H.loopless] at h1; omega
      have hbc : b ≠ c := fun h => by subst h; rw [H.loopless] at h2; omega
      have hca : c ≠ a := fun h => by subst h; rw [H.loopless] at h3; omega
      have hcyc : IsSimpleCycle (doubleGraph H) [a, b, c] := by
        refine ⟨by simp [hab, hbc, hca.symm], by simp, ?_⟩
        intro e he
        simp only [cycleEdges, adjPairs, getLastD_cons, getLastD_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp [doubleGraph, h1, h2, h3]
      have hw := hwg.2 [a, b, c] hcyc
      simp [cycleWeight, cycleEdges, adjPairs, edgeWeight, doubleGraph, h1, h2, h3] at hw
    · -- 4-cycle
      have h01' : v₀ ≠ v₁ := fun h => by subst h; rw [H.loopless] at h01; omega
      have h12' : v₁ ≠ v₂ := fun h => by subst h; rw [H.loopless] at h12; omega
      have h23' : v₂ ≠ v₃ := fun h => by subst h; rw [H.loopless] at h23; omega
      have h30' : v₃ ≠ v₀ := fun h => by subst h; rw [H.loopless] at h30; omega
      have hcyc : IsSimpleCycle (doubleGraph H) [v₀, v₁, v₂, v₃] := by
        refine ⟨by simp [h01', h02, h30'.symm, h12', h13, h23'], by simp, ?_⟩
        intro e he
        simp only [cycleEdges, adjPairs, getLastD_cons, getLastD_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [doubleGraph, h01, h12, h23, h30]
      have hw := hwg.2 [v₀, v₁, v₂, v₃] hcyc
      simp [cycleWeight, cycleEdges, adjPairs, edgeWeight, doubleGraph, h01, h12, h23, h30] at hw
    · -- 5-cycle
      have h01' : v₀ ≠ v₁ := fun h => by subst h; rw [H.loopless] at h01; omega
      have h12' : v₁ ≠ v₂ := fun h => by subst h; rw [H.loopless] at h12; omega
      have h23' : v₂ ≠ v₃ := fun h => by subst h; rw [H.loopless] at h23; omega
      have h34' : v₃ ≠ v₄ := fun h => by subst h; rw [H.loopless] at h34; omega
      have h40' : v₄ ≠ v₀ := fun h => by subst h; rw [H.loopless] at h40; omega
      have hcyc : IsSimpleCycle (doubleGraph H) [v₀, v₁, v₂, v₃, v₄] := by
        refine ⟨by simp [h01', h02, h03, h40'.symm, h12', h13, h14, h23', h24, h34'], by simp, ?_⟩
        intro e he
        simp only [cycleEdges, adjPairs, getLastD_cons, getLastD_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [doubleGraph, h01, h12, h23, h34, h40]
      have hw := hwg.2 [v₀, v₁, v₂, v₃, v₄] hcyc
      simp [cycleWeight, cycleEdges, adjPairs, edgeWeight, doubleGraph, h01, h12, h23, h34, h40] at hw
  · intro hno5
    constructor
    · intro u v; have := hS u v; simp [doubleGraph]; omega
    · intro c hc
      -- Every edge in `c` has `doubleGraph H` multiplicity 2, hence weight 1,
      -- so `cycleWeight (doubleGraph H) c = (cycleEdges c).length = c.length`!
      have hlen_ce : ∀ l : List Nat, (adjPairs l).length + 1 = l.length ∨ l = [] := by
        intro l
        induction l with
        | nil => exact Or.inr rfl
        | cons a rest ih =>
          cases rest with
          | nil => exact Or.inl rfl
          | cons b bs =>
            rcases ih with h | h
            · left; simp [adjPairs] at h ⊢; omega
            · simp at h
      have hw_eq_len : cycleWeight (doubleGraph H) c = c.length := by
        have hones : ∀ e ∈ cycleEdges c, edgeWeight (doubleGraph H) e.1 e.2 = 1 := by
          intro e he
          have hpos := hc.2.2 e he
          have hle := hS e.1 e.2
          simp only [doubleGraph] at hpos
          have hm2 : (doubleGraph H).m e.1 e.2 = 2 := by simp [doubleGraph]; omega
          simp [edgeWeight, hm2]
        unfold cycleWeight
        rw [sumMap_congr hones, sumMap_const, Nat.one_mul]
        match c with
        | [] => have := hc.2.1; simp at this
        | a :: rest =>
          simp only [cycleEdges, List.length_cons]
          rcases hlen_ce (a :: rest) with h | h
          · simp at h ⊢; omega
          · simp at h
      rw [hw_eq_len]
      apply Classical.byContradiction
      intro hlt
      have hlen3 := hc.2.1
      have hcases : c.length = 3 ∨ c.length = 4 ∨ c.length = 5 := by omega
      rcases hcases with h3 | h4 | h5
      · rcases c with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨_, _⟩⟩⟩⟩ <;> (try simp at h3)
        have e0 : H.m v₀ v₁ = 1 := by
          have := hc.2.2 (v₀, v₁) (by simp [cycleEdges, adjPairs])
          have := hS v₀ v₁; simp [doubleGraph] at *; omega
        have e1 : H.m v₁ v₂ = 1 := by
          have := hc.2.2 (v₁, v₂) (by simp [cycleEdges, adjPairs])
          have := hS v₁ v₂; simp [doubleGraph] at *; omega
        have e2 : H.m v₂ v₀ = 1 := by
          have := hc.2.2 (v₂, v₀) (by simp [cycleEdges, adjPairs])
          have := hS v₂ v₀; simp [doubleGraph] at *; omega
        exact hno5 (Or.inl ⟨v₀, v₁, v₂, e0, e1, e2⟩)
      · rcases c with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> (try simp at h4)
        have hnd := hc.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
        have e0 : H.m v₀ v₁ = 1 := by
          have := hc.2.2 (v₀, v₁) (by simp [cycleEdges, adjPairs])
          have := hS v₀ v₁; simp [doubleGraph] at *; omega
        have e1 : H.m v₁ v₂ = 1 := by
          have := hc.2.2 (v₁, v₂) (by simp [cycleEdges, adjPairs])
          have := hS v₁ v₂; simp [doubleGraph] at *; omega
        have e2 : H.m v₂ v₃ = 1 := by
          have := hc.2.2 (v₂, v₃) (by simp [cycleEdges, adjPairs])
          have := hS v₂ v₃; simp [doubleGraph] at *; omega
        have e3 : H.m v₃ v₀ = 1 := by
          have := hc.2.2 (v₃, v₀) (by simp [cycleEdges, adjPairs])
          have := hS v₃ v₀; simp [doubleGraph] at *; omega
        exact hno5 (Or.inr (Or.inl ⟨v₀, v₁, v₂, v₃,
          fun h => hnd.1 (Or.inr (Or.inl h)),
          fun h => hnd.2.1 (Or.inr h), e0, e1, e2, e3⟩))
      · rcases c with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | ⟨v₄, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> (try simp at h5)
        have hnd := hc.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
        have e0 : H.m v₀ v₁ = 1 := by
          have := hc.2.2 (v₀, v₁) (by simp [cycleEdges, adjPairs])
          have := hS v₀ v₁; simp [doubleGraph] at *; omega
        have e1 : H.m v₁ v₂ = 1 := by
          have := hc.2.2 (v₁, v₂) (by simp [cycleEdges, adjPairs])
          have := hS v₁ v₂; simp [doubleGraph] at *; omega
        have e2 : H.m v₂ v₃ = 1 := by
          have := hc.2.2 (v₂, v₃) (by simp [cycleEdges, adjPairs])
          have := hS v₂ v₃; simp [doubleGraph] at *; omega
        have e3 : H.m v₃ v₄ = 1 := by
          have := hc.2.2 (v₃, v₄) (by simp [cycleEdges, adjPairs])
          have := hS v₃ v₄; simp [doubleGraph] at *; omega
        have e4 : H.m v₄ v₀ = 1 := by
          have := hc.2.2 (v₄, v₀) (by simp [cycleEdges, adjPairs])
          have := hS v₄ v₀; simp [doubleGraph] at *; omega
        exact hno5 (Or.inr (Or.inr ⟨v₀, v₁, v₂, v₃, v₄,
          fun h => hnd.1 (Or.inr (Or.inl h)),
          fun h => hnd.1 (Or.inr (Or.inr (Or.inl h))),
          fun h => hnd.2.1 (Or.inr (Or.inl h)),
          fun h => hnd.2.1 (Or.inr (Or.inr h)),
          fun h => hnd.2.2.1 (Or.inr h),
          e0, e1, e2, e3, e4⟩))


/-! ## Section 2: Exact Edge-Count Relations, Vertex Bounds, & Exact Finiteness Dichotomy -/

/-- Twice the number of simple edges (`m = 1`) in `G`. -/
def m1Twice (G : MGraph) : Nat :=
  sumMap G.verts (fun u => sumMap G.verts (fun v => if G.m u v = 1 then 1 else 0))

/-- Twice the number of double edges (`m = 2`) in `G`. -/
def m2Twice (G : MGraph) : Nat :=
  sumMap G.verts (fun u => sumMap G.verts (fun v => if G.m u v = 2 then 1 else 0))

/-- Number of simple edges (`m = 1`) in `G`. -/
def m1 (G : MGraph) : Nat := m1Twice G / 2

/-- Number of double edges (`m = 2`) in `G`. -/
def m2 (G : MGraph) : Nat := m2Twice G / 2

theorem two_mul_m1 (G : MGraph) : 2 * m1 G = m1Twice G := by
  have ⟨k, hk⟩ := sumAll_even G.verts (fun u v => if G.m u v = 1 then 1 else 0)
    (fun u v => by simp only [G.symm u v]) (fun u => by simp [G.loopless])
  unfold m1 m1Twice
  rw [hk]; omega

theorem two_mul_m2 (G : MGraph) : 2 * m2 G = m2Twice G := by
  have ⟨k, hk⟩ := sumAll_even G.verts (fun u v => if G.m u v = 2 then 1 else 0)
    (fun u v => by simp only [G.symm u v]) (fun u => by simp [G.loopless])
  unfold m2 m2Twice
  rw [hk]; omega

/-- Handshaking identity when `max m ≤ 2` and `G` is 6-regular: `m1 G + 2 * m2 G = 3 * |V(G)|`. -/
theorem m1_add_two_m2 {G : MGraph} (hle : ∀ u v, G.m u v ≤ 2) (h6 : G.isRegular 6) :
    m1 G + 2 * m2 G = 3 * G.verts.length := by
  have hdeg_sum : sumMap G.verts G.deg = 6 * G.verts.length := by
    rw [sumMap_congr (fun u hu => h6 u hu), sumMap_const]
  have hsplit : sumMap G.verts G.deg = m1Twice G + 2 * m2Twice G := by
    unfold deg m1Twice m2Twice
    rw [← sumMap_mul_left G.verts 2, ← sumMap_add]
    apply sumMap_congr
    intro u _
    rw [← sumMap_mul_left G.verts 2, ← sumMap_add]
    apply sumMap_congr
    intro v _
    have := hle u v
    split <;> split <;> omega
  have h1 := two_mul_m1 G
  have h2 := two_mul_m2 G
  omega

/-- Under a `DeltaYYStep` inside `WeightedGirthGe6`, `m1Twice` drops by exactly `6`. -/
theorem m1Twice_deltaYY {G G' : MGraph}
    (hwg : WeightedGirthGe6 G) (hstep : DeltaYYStep G G') :
    m1Twice G' + 6 = m1Twice G := by
  rcases hstep with ⟨u, v, w, x, huv, hvw, hwu, hu, hv, hw, hx, hmuv, hmvw, hmwu, hverts, hm⟩
  have ⟨huv1, hvw1, hwu1⟩ := wg_ge_6_no_heavy_triangle hwg huv hvw hwu hmuv hmvw hmwu
  have hnd_x : (x :: G.verts).Nodup := List.nodup_cons.mpr ⟨hx, G.nodup⟩
  have heq_v : ∀ y, y ∈ G'.verts ↔ y ∈ x :: G.verts := fun y => by rw [hverts, List.mem_cons]
  -- Rewrite m1Twice G' over `x :: G.verts`
  have hrew : m1Twice G' =
      sumMap (x :: G.verts) (fun a => sumMap (x :: G.verts) (fun b => if G'.m a b = 1 then 1 else 0)) := by
    unfold m1Twice
    rw [sumMap_eq_of_nodup_equiv G'.nodup hnd_x heq_v]
    apply sumMap_congr
    intro a _
    exact sumMap_eq_of_nodup_equiv G'.nodup hnd_x heq_v _
  -- No edge incident to x in G' has multiplicity 1 (they are either 2 or 0)
  have hx_no1 : ∀ a b, (a = x ∨ b = x) → G'.m a b ≠ 1 := by
    intro a b hab
    rw [hm a b]
    by_cases hs : isStarEdge x u v w a b = true
    · simp [hs]
    · simp [hs, hab]
  rw [hrew, sumMap_cons]
  have hx_row : sumMap (x :: G.verts) (fun b => if G'.m x b = 1 then 1 else 0) = 0 :=
    sumMap_eq_zero_iff.mpr (fun b _ => by simp [hx_no1 x b (Or.inl rfl)])
  rw [hx_row, Nat.zero_add]
  have hinner : sumMap G.verts (fun a => sumMap (x :: G.verts) (fun b => if G'.m a b = 1 then 1 else 0)) =
      sumMap G.verts (fun a => sumMap G.verts (fun b => if G'.m a b = 1 then 1 else 0)) := by
    apply sumMap_congr
    intro a _
    rw [sumMap_cons, if_neg (hx_no1 a x (Or.inr rfl)), Nat.zero_add]
  rw [hinner]
  -- Compare each ordered pair (a, b) ∈ G.verts × G.verts:
  -- G.m a b = 1 iff (G'.m a b = 1 ∨ isTriEdge u v w a b = true)!
  have hpair_eq : ∀ a ∈ G.verts, ∀ b ∈ G.verts,
      (if G'.m a b = 1 then 1 else 0) + (if isTriEdge u v w a b then 1 else 0) =
      (if G.m a b = 1 then 1 else 0) := by
    intro a ha b hb
    have hax : a ≠ x := fun h => hx (h ▸ ha)
    have hbx : b ≠ x := fun h => hx (h ▸ hb)
    have hnotx : ¬ (a = x ∨ b = x) := fun h => h.elim hax hbx
    have hs : isStarEdge x u v w a b = false := by unfold isStarEdge; simp [hax, hbx]
    have hm_ab : G'.m a b = if isTriEdge u v w a b then G.m a b - 1 else G.m a b := by
      rw [hm a b, hs, if_neg Bool.false_ne_true, if_neg hnotx]
    rw [hm_ab]
    by_cases ht : isTriEdge u v w a b = true
    · simp only [ht, ↓reduceIte]
      rw [isTriEdge_iff] at ht
      have hmab : G.m a b = 1 := by
        rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact huv1
        · rw [G.symm]; exact huv1
        · exact hvw1
        · rw [G.symm]; exact hvw1
        · exact hwu1
        · rw [G.symm]; exact hwu1
      simp [hmab]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  -- Sum the triangle indicator over G.verts × G.verts: equals 6!
  have htri_sum : sumMap G.verts (fun a => sumMap G.verts (fun b => if isTriEdge u v w a b then 1 else 0)) = 6 := by
    have houter : sumMap G.verts (fun a => sumMap G.verts (fun b => if isTriEdge u v w a b then 1 else 0)) =
        sumMap G.verts (fun b => if isTriEdge u v w u b then 1 else 0) +
        sumMap G.verts (fun b => if isTriEdge u v w v b then 1 else 0) +
        sumMap G.verts (fun b => if isTriEdge u v w w b then 1 else 0) := by
      apply sumMap_three_eq_of_rest_zero G.nodup hu hv hw huv hvw hwu
      intro a _ hau hav haw
      apply sumMap_eq_zero_iff.mpr
      intro b _
      have hf : isTriEdge u v w a b = false := by
        cases h : isTriEdge u v w a b
        · rfl
        · rw [isTriEdge_iff] at h; omega
      simp [hf]
    have hrow_u : sumMap G.verts (fun b => if isTriEdge u v w u b then 1 else 0) = 2 := by
      rw [sumMap_two_eq_of_rest_zero G.nodup hv hw hvw]
      · simp [isTriEdge]
      · intro b _ hbv hbw
        have hf : isTriEdge u v w u b = false := by
          cases h : isTriEdge u v w u b
          · rfl
          · rw [isTriEdge_iff] at h; omega
        simp [hf]
    have hrow_v : sumMap G.verts (fun b => if isTriEdge u v w v b then 1 else 0) = 2 := by
      rw [sumMap_two_eq_of_rest_zero G.nodup hu hw hwu.symm]
      · simp [isTriEdge]
      · intro b _ hbu hbw
        have hf : isTriEdge u v w v b = false := by
          cases h : isTriEdge u v w v b
          · rfl
          · rw [isTriEdge_iff] at h; omega
        simp [hf]
    have hrow_w : sumMap G.verts (fun b => if isTriEdge u v w w b then 1 else 0) = 2 := by
      rw [sumMap_two_eq_of_rest_zero G.nodup hu hv huv]
      · simp [isTriEdge]
      · intro b _ hbu hbv
        have hf : isTriEdge u v w w b = false := by
          cases h : isTriEdge u v w w b
          · rfl
          · rw [isTriEdge_iff] at h; omega
        simp [hf]
    rw [houter, hrow_u, hrow_v, hrow_w]
  rw [← htri_sum, ← sumMap_add]
  unfold m1Twice
  apply sumMap_congr
  intro a ha
  rw [← sumMap_add]
  apply sumMap_congr
  intro b hb
  exact hpair_eq a ha b hb

/-- Inside `WeightedGirthGe6`, `m1 G + 3 * |V(G)|` is strictly invariant under `DeltaYYEquiv`. -/
theorem m1_add_3V_invariant {G₁ G₂ : MGraph}
    (hwg : WeightedGirthGe6 G₁) (heq : DeltaYYEquiv G₁ G₂) :
    m1 G₂ + 3 * G₂.verts.length = m1 G₁ + 3 * G₁.verts.length := by
  induction heq with
  | refl => rfl
  | step_deltaYY hs _ ih =>
    rename_i G₁ G₂ G₃ _
    have hwg2 := wg_ge_6_preserved_deltaYY hwg hs
    have hlen := deltaYYStep_length hs
    have hm1 := m1Twice_deltaYY hwg hs
    have h1 := two_mul_m1 G₁
    have h2 := two_mul_m1 G₂
    have hih := ih hwg2
    omega
  | step_yyDelta hs _ ih =>
    rename_i G₁ G₂ G₃ _
    have hwg2 := wg_ge_6_preserved_yyDelta hwg hs
    have hlen := deltaYYStep_length hs
    have hm1 := m1Twice_deltaYY hwg2 hs
    have h1 := two_mul_m1 G₁
    have h2 := two_mul_m1 G₂
    have hih := ih hwg2
    omega

/-- In `doubleGraph H`, there are 0 simple edges (`m1 = 0`). -/
theorem m1_doubleGraph (H : MGraph) : m1 (doubleGraph H) = 0 := by
  have htw : m1Twice (doubleGraph H) = 0 := by
    unfold m1Twice doubleGraph
    apply sumMap_eq_zero_iff.mpr
    intro u _
    apply sumMap_eq_zero_iff.mpr
    intro v _
    have : 2 * H.m u v ≠ 1 := by omega
    simp [this]
  unfold m1; rw [htw]

/-- **Theorem 1c (Exact Edge-Count & Vertex Bounds for Girth ≥ 6):**
For every simple cubic graph `H` of girth `≥ 6` (`¬ HasGirthLe5 H`) and every `G` with
`DeltaYYEquiv (doubleGraph H) G`:
- `WeightedGirthGe6 G` (in particular `max m ≤ 2`)
- `m1 G = 3 * (H.verts.length - G.verts.length)`
- `2 * m2 G = 6 * G.verts.length - 3 * H.verts.length`
- `H.verts.length ≤ 2 * G.verts.length` and `G.verts.length ≤ H.verts.length`
  (hence `H.verts.length / 2 ≤ G.verts.length ≤ H.verts.length`). -/
theorem girth_ge_6_exact_counts {H G : MGraph}
    (hH : H.isSimpleCubic) (hg : ¬ HasGirthLe5 H)
    (heq : DeltaYYEquiv (doubleGraph H) G) :
    WeightedGirthGe6 G ∧
    m1 G = 3 * (H.verts.length - G.verts.length) ∧
    2 * m2 G = 6 * G.verts.length - 3 * H.verts.length ∧
    H.verts.length ≤ 2 * G.verts.length ∧
    G.verts.length ≤ H.verts.length ∧
    H.verts.length / 2 ≤ G.verts.length := by
  have hwg0 : WeightedGirthGe6 (doubleGraph H) := (wg_ge_6_doubleGraph_iff hH.1).mpr hg
  have hwgG : WeightedGirthGe6 G := wg_ge_6_preserved_equiv hwg0 heq
  have h6G : G.isRegular 6 := deltaYYEquiv_preserves_6reg heq (doubleGraph_is6Reg hH.2)
  have hinv := m1_add_3V_invariant hwg0 heq
  rw [m1_doubleGraph] at hinv
  have hhand := m1_add_two_m2 hwgG.1 h6G
  have hlen0 : (doubleGraph H).verts.length = H.verts.length := rfl
  rw [hlen0] at hinv
  refine ⟨hwgG, by omega, by omega, by omega, by omega, by omega⟩

/-- **Theorem 1d (Exact Finiteness Dichotomy):**
For every simple cubic graph `H`, `[2H]` has bounded vertex count (and bounded multiplicity `≤ 2`)
**if and only if** `girth(H) ≥ 6` (`¬ HasGirthLe5 H`). -/
theorem finiteness_dichotomy {H : MGraph} (hH : H.isSimpleCubic) :
    (∃ B : Nat, ∀ G, DeltaYYEquiv (doubleGraph H) G → G.verts.length ≤ B) ↔ ¬ HasGirthLe5 H := by
  constructor
  · rintro ⟨B, hB⟩ hg
    obtain ⟨G, heq, hlen⟩ := doubled_cubic_girth_le_5_infinite hH hg (B + 1)
    have hle := hB G heq
    omega
  · intro hno5
    refine ⟨H.verts.length, fun G heq => ?_⟩
    exact (girth_ge_6_exact_counts hH hno5 heq).2.2.2.2.1


/-! ## Section 3: Theorem 2 — Signed-Graph Bipartite Balance & Conjecture 4.8 for ALL Girth ≥ 6 -/

/-- `G` is signed-balanced with coloring `c : Nat → Bool`:
double edges are bichromatic (`c u ≠ c v`) and simple edges are monochromatic (`c u = c v`). -/
def SignedBalancedWith (G : MGraph) (c : Nat → Bool) : Prop :=
  (∀ u v, G.m u v = 2 → c u ≠ c v) ∧ (∀ u v, G.m u v = 1 → c u = c v)

/-- `G` is signed-balanced if it admits a valid signed-balance 2-coloring. -/
def SignedBalanced (G : MGraph) : Prop :=
  ∃ c : Nat → Bool, SignedBalancedWith G c

/-- **Theorem 2a:** Inside `WeightedGirthGe6`, `SignedBalanced` is preserved under `DeltaYYStep`. -/
theorem signedBalanced_preserved_deltaYY {G G' : MGraph}
    (hwg : WeightedGirthGe6 G) (hstep : DeltaYYStep G G') :
    SignedBalanced G ↔ SignedBalanced G' := by
  rcases hstep with ⟨u, v, w, x, huv, hvw, hwu, hu, hv, hw, hx, hmuv, hmvw, hmwu, _, hm⟩
  have ⟨huv1, hvw1, hwu1⟩ := wg_ge_6_no_heavy_triangle hwg huv hvw hwu hmuv hmvw hmwu
  have hxne : x ≠ u ∧ x ≠ v ∧ x ≠ w :=
    ⟨fun h => hx (h ▸ hu), fun h => hx (h ▸ hv), fun h => hx (h ▸ hw)⟩
  have htri_val : ∀ a b, isTriEdge u v w a b = true → G.m a b = 1 := by
    intro a b ht
    rw [isTriEdge_iff] at ht
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact huv1
    · rw [G.symm]; exact huv1
    · exact hvw1
    · rw [G.symm]; exact hvw1
    · exact hwu1
    · rw [G.symm]; exact hwu1
  constructor
  · rintro ⟨c, hc2, hc1⟩
    have hcuv : c u = c v := hc1 u v huv1
    have hcvw : c v = c w := hc1 v w hvw1
    refine ⟨fun y => if y = x then !(c u) else c y, ?_, ?_⟩
    · intro a b hm2
      rw [hm a b] at hm2
      by_cases hs : isStarEdge x u v w a b = true
      · rw [isStarEdge_iff] at hs
        rcases hs with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;>
          simp [hxne.1.symm, hxne.2.1.symm, hxne.2.2.symm, hcuv, hcvw]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hm2
        by_cases hxab : a = x ∨ b = x
        · simp [hxab] at hm2
        · have hax : a ≠ x := fun h => hxab (Or.inl h)
          have hbx : b ≠ x := fun h => hxab (Or.inr h)
          simp only [hxab, ↓reduceIte] at hm2
          by_cases ht : isTriEdge u v w a b = true
          · simp [ht, htri_val a b ht] at hm2
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm2
            simp only [hax, hbx, ↓reduceIte]
            exact hc2 a b hm2
    · intro a b hm1
      rw [hm a b] at hm1
      by_cases hs : isStarEdge x u v w a b = true
      · simp [hs] at hm1
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hm1
        by_cases hxab : a = x ∨ b = x
        · simp [hxab] at hm1
        · have hax : a ≠ x := fun h => hxab (Or.inl h)
          have hbx : b ≠ x := fun h => hxab (Or.inr h)
          simp only [hxab, ↓reduceIte] at hm1
          by_cases ht : isTriEdge u v w a b = true
          · simp [ht, htri_val a b ht] at hm1
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm1
            simp only [hax, hbx, ↓reduceIte]
            exact hc1 a b hm1
  · rintro ⟨c', hc2', hc1'⟩
    have hxu2 : G'.m x u = 2 := by rw [hm x u]; simp [isStarEdge]
    have hxv2 : G'.m x v = 2 := by rw [hm x v]; simp [isStarEdge]
    have hxw2 : G'.m x w = 2 := by rw [hm x w]; simp [isStarEdge]
    have hcuv : c' u = c' v := bool_ne_eq (hc2' x u hxu2) (hc2' x v hxv2)
    have hcvw : c' v = c' w := bool_ne_eq (hc2' x v hxv2) (hc2' x w hxw2)
    refine ⟨c', ?_, ?_⟩
    · intro a b hm2
      have ⟨ha, hb⟩ := G.supported a b (by omega)
      have hax : a ≠ x := fun h => hx (h ▸ ha)
      have hbx : b ≠ x := fun h => hx (h ▸ hb)
      have hs : isStarEdge x u v w a b = false := by unfold isStarEdge; simp [hax, hbx]
      have ht : isTriEdge u v w a b = false := by
        cases h : isTriEdge u v w a b
        · rfl
        · have := htri_val a b h; omega
      have hm2' : G'.m a b = 2 := by
        rw [hm a b, hs, if_neg (by decide), if_neg (fun h => h.elim hax hbx), ht, if_neg (by decide)]
        exact hm2
      exact hc2' a b hm2'
    · intro a b hm1
      have ⟨ha, hb⟩ := G.supported a b (by omega)
      have hax : a ≠ x := fun h => hx (h ▸ ha)
      have hbx : b ≠ x := fun h => hx (h ▸ hb)
      have hs : isStarEdge x u v w a b = false := by unfold isStarEdge; simp [hax, hbx]
      by_cases ht : isTriEdge u v w a b = true
      · rw [isTriEdge_iff] at ht
        rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          simp [hcuv, hcvw]
      · have hm1' : G'.m a b = 1 := by
          rw [hm a b, hs, if_neg (by decide), if_neg (fun h => h.elim hax hbx), if_neg ht]
          exact hm1
        exact hc1' a b hm1'

/-- **Theorem 2b:** Inside `WeightedGirthGe6`, `SignedBalanced` is preserved under `YYDeltaStep`. -/
theorem signedBalanced_preserved_yyDelta {G G' : MGraph}
    (hwg : WeightedGirthGe6 G) (hstep : YYDeltaStep G G') :
    SignedBalanced G ↔ SignedBalanced G' := by
  have hwg' := wg_ge_6_preserved_yyDelta hwg hstep
  exact (signedBalanced_preserved_deltaYY hwg' hstep).symm

/-- Inside `WeightedGirthGe6`, `SignedBalanced` is preserved across any `DeltaYYEquiv` chain. -/
theorem signedBalanced_preserved_equiv {G₁ G₂ : MGraph}
    (hwg : WeightedGirthGe6 G₁) (heq : DeltaYYEquiv G₁ G₂) :
    SignedBalanced G₁ ↔ SignedBalanced G₂ := by
  induction heq with
  | refl => exact Iff.rfl
  | step_deltaYY hs _ ih =>
    exact (signedBalanced_preserved_deltaYY hwg hs).trans (ih (wg_ge_6_preserved_deltaYY hwg hs))
  | step_yyDelta hs _ ih =>
    exact (signedBalanced_preserved_yyDelta hwg hs).trans (ih (wg_ge_6_preserved_yyDelta hwg hs))

/-- For any simple graph `H`, `SignedBalanced (doubleGraph H) ↔ H.isBipartite`. -/
theorem signedBalanced_doubleGraph_iff {H : MGraph} (hS : H.isSimple) :
    SignedBalanced (doubleGraph H) ↔ H.isBipartite := by
  constructor
  · rintro ⟨c, hc2, _⟩
    refine ⟨c, fun u v hpos => ?_⟩
    have hle := hS u v
    exact hc2 u v (by simp [doubleGraph]; omega)
  · rintro ⟨c, hbip⟩
    refine ⟨c, ?_, ?_⟩
    · intro u v hm2
      simp only [doubleGraph] at hm2
      exact hbip u v (by omega)
    · intro u v hm1
      simp only [doubleGraph] at hm1
      omega

/-- Any graph with `m2 G = 0` (no double edges) is trivially signed-balanced via the constant coloring. -/
theorem m2_zero_implies_signedBalanced {G : MGraph} (hm2 : m2 G = 0) :
    SignedBalanced G := by
  have htw : m2Twice G = 0 := by have := two_mul_m2 G; omega
  refine ⟨fun _ => false, ?_, fun _ _ _ => rfl⟩
  intro u v h2
  have ⟨hu, hv⟩ := G.supported u v (by omega)
  have hrow := sumMap_eq_zero_iff.mp htw u hu
  have hcell := sumMap_eq_zero_iff.mp hrow v hv
  simp [h2] at hcell

/-- **Theorem 2c (Jeffries–Yeats Conjecture 4.8 for ALL Girth ≥ 6):**
For EVERY non-bipartite simple cubic graph `H` of girth `≥ 6` (`¬ HasGirthLe5 H`) and EVERY `G`
with `DeltaYYEquiv (doubleGraph H) G`, **`2 * G.verts.length > H.verts.length`**. -/
theorem conjecture_4_8_girth_ge_6 {H G : MGraph}
    (hH : H.isSimpleCubic) (hg : ¬ HasGirthLe5 H) (hnb : ¬ H.isBipartite)
    (heq : DeltaYYEquiv (doubleGraph H) G) :
    2 * G.verts.length > H.verts.length := by
  have ⟨_, _, hm2_eq, hlb, _, _⟩ := girth_ge_6_exact_counts hH hg heq
  apply Classical.byContradiction
  intro hle
  have heq_len : 2 * G.verts.length = H.verts.length := by omega
  have hm2_zero : m2 G = 0 := by omega
  have hsbG : SignedBalanced G := m2_zero_implies_signedBalanced hm2_zero
  have hwg0 : WeightedGirthGe6 (doubleGraph H) := (wg_ge_6_doubleGraph_iff hH.1).mpr hg
  have hsb0 : SignedBalanced (doubleGraph H) := (signedBalanced_preserved_equiv hwg0 heq).mpr hsbG
  have hbip : H.isBipartite := (signedBalanced_doubleGraph_iff hH.1).mp hsb0
  exact hnb hbip


/-! ## Section 4: Theorem 3 — Sharp Disproof of Unrestricted Conjecture 4.8 in Girth 3 & Girth 4 -/

/-- Reachability in `G` avoiding two deleted vertices `a, b` (for 3-vertex-connectivity). -/
inductive PathAvoiding (G : MGraph) (a b : Nat) : Nat → Nat → Prop where
  | refl {u : Nat} : u ∈ G.verts → u ≠ a → u ≠ b → PathAvoiding G a b u u
  | step {u v w : Nat} :
      G.m u v > 0 → u ≠ a → u ≠ b → PathAvoiding G a b v w → PathAvoiding G a b u w

/-- `G` is 3-vertex-connected if `|V(G)| ≥ 4` and deleting any 2 vertices leaves it connected. -/
def is3Connected (G : MGraph) : Prop :=
  G.verts.length ≥ 4 ∧
  ∀ a b, ∀ u ∈ G.verts, ∀ v ∈ G.verts,
    u ≠ a → u ≠ b → v ≠ a → v ≠ b → PathAvoiding G a b u v

/-- One BFS expansion step (backwards) in `G` avoiding `{a, b}` on `0..n-1`. -/
def stepReachAvoid (G : MGraph) (n a b : Nat) (vis : List Nat) : List Nat :=
  (List.range n).filter (fun w =>
    vis.contains w ||
    ((w != a) && (w != b) && vis.any (fun x => G.m w x > 0)))

/-- Iterate `stepReachAvoid` `k` times starting from `vis`. -/
def reachAvoidIter (G : MGraph) (n a b : Nat) : Nat → List Nat → List Nat
  | 0, vis => vis
  | k + 1, vis => reachAvoidIter G n a b k (stepReachAvoid G n a b vis)

theorem stepReachAvoid_sound (G : MGraph) (n a b a' b' v : Nat)
    (ha' : a' = min a n) (hb' : b' = min b n)
    {vis : List Nat} (hvis : ∀ x ∈ vis, PathAvoiding G a b x v) :
    ∀ w ∈ stepReachAvoid G n a' b' vis, PathAvoiding G a b w v := by
  intro w hw
  unfold stepReachAvoid at hw
  rw [List.mem_filter] at hw
  obtain ⟨hw_lt, hcond⟩ := hw
  rw [List.mem_range] at hw_lt
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    bne_iff_ne, List.any_eq_true] at hcond
  rcases hcond with hmem | ⟨⟨hwa', hwb'⟩, ⟨x, hx_vis, hmpos⟩⟩
  · exact hvis w hmem
  · have hwa : w ≠ a := by omega
    have hwb : w ≠ b := by omega
    exact .step hmpos hwa hwb (hvis x hx_vis)

theorem reachAvoidIter_sound (G : MGraph) (n a b a' b' v : Nat)
    (ha' : a' = min a n) (hb' : b' = min b n) :
    ∀ k (vis : List Nat), (∀ x ∈ vis, PathAvoiding G a b x v) →
      ∀ w ∈ reachAvoidIter G n a' b' k vis, PathAvoiding G a b w v := by
  intro k
  induction k with
  | zero => intro vis hvis w hw; exact hvis w hw
  | succ k ih =>
    intro vis hvis w hw
    exact ih (stepReachAvoid G n a' b' vis)
      (stepReachAvoid_sound G n a b a' b' v ha' hb' hvis) w hw

theorem PathAvoiding.trans {G : MGraph} {a b u v w : Nat}
    (h1 : PathAvoiding G a b u v) (h2 : PathAvoiding G a b v w) :
    PathAvoiding G a b u w := by
  induction h1 with
  | refl => exact h2
  | step hm hua hub _ ih => exact .step hm hua hub (ih h2)

theorem PathAvoiding.symm {G : MGraph} {a b u v : Nat}
    (h : PathAvoiding G a b u v) : PathAvoiding G a b v u := by
  induction h with
  | refl hu hua hub => exact .refl hu hua hub
  | step hm hua hub hrest ih =>
    rename_i x y z
    have hy_mem : y ∈ G.verts := (G.supported x y hm).2
    have hya_hyb : y ≠ a ∧ y ≠ b := by
      cases hrest with
      | refl _ ha hb => exact ⟨ha, hb⟩
      | step _ ha hb _ => exact ⟨ha, hb⟩
    have hstep : PathAvoiding G a b y x :=
      .step (by rw [G.symm]; exact hm) hya_hyb.1 hya_hyb.2
        (.refl (G.supported x y hm).1 hua hub)
    exact ih.trans hstep

/-- Pick a base vertex in `{0, 1, 2}` distinct from `a` and `b`. -/
def baseVert (a b : Nat) : Nat :=
  if 0 != a && 0 != b then 0 else if 1 != a && 1 != b then 1 else 2

/-- Decidable check that removing `{a, b}` leaves `G` connected on `0..n-1` within `steps` BFS rounds. -/
def checkAvoidConn (G : MGraph) (n steps a b : Nat) : Bool :=
  let v0 := baseVert a b
  let vis := reachAvoidIter G n a b steps [v0]
  (List.range n).all (fun u => (u == a) || (u == b) || vis.contains u)

theorem PathAvoiding.swap_ab {G : MGraph} {a b u v : Nat}
    (h : PathAvoiding G a b u v) : PathAvoiding G b a u v := by
  induction h with
  | refl hu hua hub => exact .refl hu hub hua
  | step hm hua hub _ ih => exact .step hm hub hua ih

theorem is3Connected_of_check {G : MGraph} {n steps : Nat}
    (hverts : G.verts = List.range n) (hn : n ≥ 4)
    (hcheck : ∀ a < n + 1, ∀ b < n + 1, a ≤ b → checkAvoidConn G n steps a b = true) :
    is3Connected G := by
  have hle_case : ∀ a b, min a n ≤ min b n →
      ∀ u ∈ G.verts, ∀ v ∈ G.verts,
        u ≠ a → u ≠ b → v ≠ a → v ≠ b → PathAvoiding G a b u v := by
    intro a b hab u hu v hv hua hub hva hvb
    rw [hverts, List.mem_range] at hu hv
    let a' := min a n
    let b' := min b n
    have hck := hcheck a' (by omega) b' (by omega) hab
    unfold checkAvoidConn at hck
    dsimp only at hck
    rw [List.all_eq_true] at hck
    let v0 := baseVert a' b'
    have hv0_lt : v0 < n := by
      dsimp only [v0, baseVert]
      split <;> (try split) <;> omega
    have hv0_ne : v0 ≠ a ∧ v0 ≠ b := by
      dsimp only [v0, baseVert]
      split <;> rename_i h0
      · simp only [Bool.and_eq_true, bne_iff_ne] at h0; omega
      · split <;> rename_i h1
        · simp only [Bool.and_eq_true, bne_iff_ne] at h1; omega
        · have ha'0 : a' = 0 ∨ b' = 0 := by
            by_cases ha0 : a' = 0
            · exact Or.inl ha0
            · by_cases hb0 : b' = 0
              · exact Or.inr hb0
              · exfalso; apply h0; simp [Ne.symm ha0, Ne.symm hb0]
          have ha'1 : a' = 1 ∨ b' = 1 := by
            by_cases ha1 : a' = 1
            · exact Or.inl ha1
            · by_cases hb1 : b' = 1
              · exact Or.inr hb1
              · exfalso; apply h1; simp [Ne.symm ha1, Ne.symm hb1]
          omega
    have hreach_v0 : ∀ w < n, w ≠ a → w ≠ b → PathAvoiding G a b w v0 := by
      intro w hw hwa hwb
      have hmw := hck w (List.mem_range.mpr hw)
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hmw
      have hwa' : w ≠ a' := by omega
      have hwb' : w ≠ b' := by omega
      have hmem : w ∈ reachAvoidIter G n a' b' steps [v0] := by
        rcases hmw with (h | h) | h
        · exact absurd h hwa'
        · exact absurd h hwb'
        · exact h
      refine reachAvoidIter_sound G n a b a' b' v0 rfl rfl steps [v0] ?_ w hmem
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact .refl (by rw [hverts, List.mem_range]; exact hv0_lt) hv0_ne.1 hv0_ne.2
    exact (hreach_v0 u hu hua hub).trans (hreach_v0 v hv hva hvb).symm
  refine ⟨by rw [hverts, List.length_range]; exact hn, ?_⟩
  intro a b u hu v hv hua hub hva hvb
  by_cases hab : min a n ≤ min b n
  · exact hle_case a b hab u hu v hv hua hub hva hvb
  · exact (hle_case b a (by omega) u hu v hv hub hua hvb hva).swap_ab

/-- Helper to build a simple `MGraph` on `List.range n` from an edge list. -/
def mkSimpleGraph (n : Nat) (edges : List (Nat × Nat))
    (hloopless : ∀ e ∈ edges, e.1 ≠ e.2)
    (hbound : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) : MGraph where
  verts := List.range n
  nodup := List.nodup_range
  m := adjOfEdges edges
  loopless u := by
    unfold adjOfEdges
    split
    · rename_i hany
      rw [List.any_eq_true] at hany
      obtain ⟨e, he, h⟩ := hany
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      have hne := hloopless e he
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) hne
    · rfl
  symm := adjOfEdges_symm edges
  supported u v h := by
    unfold adjOfEdges at h
    split at h
    · rename_i hany
      rw [List.any_eq_true] at hany
      obtain ⟨e, he, h⟩ := hany
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := hbound e he
      rw [List.mem_range, List.mem_range]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
    · omega

/-- Helper: verify `∀ y, y ≠ u → y ≠ v → y ≠ w → G.m x y = 0` by bounded decidable check on `0..n-1`. -/
theorem yy_other_zero_of_lt {G : MGraph} {n x u v w : Nat}
    (hbound : ∀ z ∈ G.verts, z < n)
    (hcheck : ∀ y < n, y ≠ u → y ≠ v → y ≠ w → G.m x y = 0) :
    ∀ y, y ≠ u → y ≠ v → y ≠ w → G.m x y = 0 := by
  intro y hyu hyv hyw
  by_cases hlt : y < n
  · exact hcheck y hlt hyu hyv hyw
  · match hm : G.m x y with
    | 0 => rfl
    | k + 1 =>
      have hy := (G.supported x y (by omega)).2
      exact absurd (hbound y hy) hlt

theorem applyYYDelta_verts_bound {G : MGraph} {n x u v w : Nat}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hu : u ∈ G.verts) (hv : v ∈ G.verts) (hw : w ∈ G.verts)
    (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hbound : ∀ z ∈ G.verts, z < n) :
    ∀ z ∈ (applyYYDelta G x u v w huv hvw hwu hu hv hw hxu hxv hxw).verts, z < n := by
  intro z hz
  exact hbound z ((mem_erase_of_nodup G.nodup).mp hz).2

/-! ### Counterexample 1: `H_q3k4` (`n = 10`, 3-connected, girth 3, non-bipartite, reaches `|V| = 4 < 5`) -/

def q3k4Edges : List (Nat × Nat) :=
  [(1,3),(1,5),(2,3),(2,6),(3,7),(4,5),(4,6),(5,7),(6,7),
   (0,8),(8,9),(9,0),(1,0),(2,8),(4,9)]

def H_q3k4 : MGraph :=
  mkSimpleGraph 10 q3k4Edges (by decide) (by decide)

theorem H_q3k4_isSimpleCubic : H_q3k4.isSimpleCubic := by
  constructor
  · intro u v; unfold H_q3k4 mkSimpleGraph adjOfEdges; dsimp only; split <;> omega
  · intro u hu
    simp only [H_q3k4, mkSimpleGraph, List.mem_range] at hu
    have hcheck : ∀ k < 10, H_q3k4.deg k = 3 := by decide
    exact hcheck u hu

theorem H_q3k4_not_bipartite : ¬ H_q3k4.isBipartite := by
  rintro ⟨part, hbip⟩
  exact bool_no_odd3 (hbip 0 8 (by decide)) (hbip 8 9 (by decide)) (hbip 9 0 (by decide))

theorem H_q3k4_hasCycle3 : HasCycle3 H_q3k4 :=
  ⟨0, 8, 9, by decide, by decide, by decide⟩

-- 6-step pure YY-Δ chain from `doubleGraph H_q3k4` (|V|=10) to `G_4` (|V|=4 < 5):
-- Step 1: v=0, nbrs {1, 8, 9}
-- Step 2: v=3, nbrs {1, 2, 7}
-- Step 3: v=5, nbrs {1, 4, 7}
-- Step 4: v=6, nbrs {2, 4, 7}
-- Step 5: v=7, nbrs {1, 2, 4}
-- Step 6: v=2, nbrs {1, 4, 8}
def q3k4_G0 : MGraph := doubleGraph H_q3k4
def q3k4_G1 : MGraph := applyYYDelta q3k4_G0 0 1 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3k4_G2 : MGraph := applyYYDelta q3k4_G1 3 1 2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3k4_G3 : MGraph := applyYYDelta q3k4_G2 5 1 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3k4_G4 : MGraph := applyYYDelta q3k4_G3 6 2 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3k4_G5 : MGraph := applyYYDelta q3k4_G4 7 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3k4_G6 : MGraph := applyYYDelta q3k4_G5 2 1 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem H_q3k4_reaches_4 :
    DeltaYYEquiv (doubleGraph H_q3k4) q3k4_G6 ∧ q3k4_G6.verts.length = 4 := by
  have hb0 : ∀ z ∈ q3k4_G0.verts, z < 10 := fun z hz => List.mem_range.mp hz
  have hb1 : ∀ z ∈ q3k4_G1.verts, z < 10 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb0
  have hb2 : ∀ z ∈ q3k4_G2.verts, z < 10 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb1
  have hb3 : ∀ z ∈ q3k4_G3.verts, z < 10 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb2
  have hb4 : ∀ z ∈ q3k4_G4.verts, z < 10 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb3
  have hb5 : ∀ z ∈ q3k4_G5.verts, z < 10 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb4
  have s1 : YYDeltaStep q3k4_G0 q3k4_G1 :=
    applyYYDelta_step q3k4_G0 0 1 8 9 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb0 (by decide))
  have s2 : YYDeltaStep q3k4_G1 q3k4_G2 :=
    applyYYDelta_step q3k4_G1 3 1 2 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb1 (by decide))
  have s3 : YYDeltaStep q3k4_G2 q3k4_G3 :=
    applyYYDelta_step q3k4_G2 5 1 4 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb2 (by decide))
  have s4 : YYDeltaStep q3k4_G3 q3k4_G4 :=
    applyYYDelta_step q3k4_G3 6 2 4 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb3 (by decide))
  have s5 : YYDeltaStep q3k4_G4 q3k4_G5 :=
    applyYYDelta_step q3k4_G4 7 1 2 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb4 (by decide))
  have s6 : YYDeltaStep q3k4_G5 q3k4_G6 :=
    applyYYDelta_step q3k4_G5 2 1 4 8 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb5 (by decide))
  exact ⟨.step_yyDelta s1 (.step_yyDelta s2 (.step_yyDelta s3
    (.step_yyDelta s4 (.step_yyDelta s5 (.step_yyDelta s6 (.refl q3k4_G6)))))), by decide⟩

/-! ### Counterexample 2: `H_k33wagner` (`n = 12`, 3-connected, girth 4, non-bipartite, reaches `|V| = 6 = n/2`) -/

def k33wagnerEdges : List (Nat × Nat) :=
  [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),
   (5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(5,9),(6,10),(7,11),
   (2,5),(3,8),(4,11)]

def H_k33wagner : MGraph :=
  mkSimpleGraph 12 k33wagnerEdges (by decide) (by decide)

theorem H_k33wagner_isSimpleCubic : H_k33wagner.isSimpleCubic := by
  constructor
  · intro u v; unfold H_k33wagner mkSimpleGraph adjOfEdges; dsimp only; split <;> omega
  · intro u hu
    simp only [H_k33wagner, mkSimpleGraph, List.mem_range] at hu
    have hcheck : ∀ k < 12, H_k33wagner.deg k = 3 := by decide
    exact hcheck u hu

theorem H_k33wagner_not_bipartite : ¬ H_k33wagner.isBipartite := by
  rintro ⟨part, hbip⟩
  exact bool_no_odd5 (hbip 5 6 (by decide)) (hbip 6 7 (by decide))
    (hbip 7 8 (by decide)) (hbip 8 9 (by decide)) (hbip 9 5 (by decide))

theorem H_k33wagner_noCycle3 : ¬ HasCycle3 H_k33wagner := by
  rintro ⟨a, b, c, h1, h2, h3⟩
  have ha : a < 12 := List.mem_range.mp (H_k33wagner.supported a b (by omega)).1
  have hb : b < 12 := List.mem_range.mp (H_k33wagner.supported a b (by omega)).2
  have hc : c < 12 := List.mem_range.mp (H_k33wagner.supported b c (by omega)).2
  have hcheck : ∀ x < 12, ∀ y < 12, ∀ z < 12,
      ¬ (H_k33wagner.m x y = 1 ∧ H_k33wagner.m y z = 1 ∧ H_k33wagner.m z x = 1) := by decide
  exact hcheck a ha b hb c hc ⟨h1, h2, h3⟩

theorem H_k33wagner_hasCycle4 : HasCycle4 H_k33wagner :=
  ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- 6-step pure YY-Δ chain from `doubleGraph H_k33wagner` (|V|=12) to `G_6` (|V|=6 = n/2):
-- Step 1: v=0, nbrs {2, 3, 4}
-- Step 2: v=1, nbrs {2, 3, 4}
-- Step 3: v=2, nbrs {3, 4, 5}
-- Step 4: v=6, nbrs {5, 7, 10}
-- Step 5: v=8, nbrs {3, 7, 9}
-- Step 6: v=11, nbrs {4, 7, 10}
def k33w_G0 : MGraph := doubleGraph H_k33wagner
def k33w_G1 : MGraph := applyYYDelta k33w_G0 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def k33w_G2 : MGraph := applyYYDelta k33w_G1 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def k33w_G3 : MGraph := applyYYDelta k33w_G2 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def k33w_G4 : MGraph := applyYYDelta k33w_G3 6 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def k33w_G5 : MGraph := applyYYDelta k33w_G4 8 3 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def k33w_G6 : MGraph := applyYYDelta k33w_G5 11 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem H_k33wagner_reaches_6 :
    DeltaYYEquiv (doubleGraph H_k33wagner) k33w_G6 ∧ k33w_G6.verts.length = 6 := by
  have hb0 : ∀ z ∈ k33w_G0.verts, z < 12 := fun z hz => List.mem_range.mp hz
  have hb1 : ∀ z ∈ k33w_G1.verts, z < 12 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb0
  have hb2 : ∀ z ∈ k33w_G2.verts, z < 12 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb1
  have hb3 : ∀ z ∈ k33w_G3.verts, z < 12 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb2
  have hb4 : ∀ z ∈ k33w_G4.verts, z < 12 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb3
  have hb5 : ∀ z ∈ k33w_G5.verts, z < 12 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb4
  have s1 : YYDeltaStep k33w_G0 k33w_G1 :=
    applyYYDelta_step k33w_G0 0 2 3 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb0 (by decide))
  have s2 : YYDeltaStep k33w_G1 k33w_G2 :=
    applyYYDelta_step k33w_G1 1 2 3 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb1 (by decide))
  have s3 : YYDeltaStep k33w_G2 k33w_G3 :=
    applyYYDelta_step k33w_G2 2 3 4 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb2 (by decide))
  have s4 : YYDeltaStep k33w_G3 k33w_G4 :=
    applyYYDelta_step k33w_G3 6 5 7 10 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb3 (by decide))
  have s5 : YYDeltaStep k33w_G4 k33w_G5 :=
    applyYYDelta_step k33w_G4 8 3 7 9 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb4 (by decide))
  have s6 : YYDeltaStep k33w_G5 k33w_G6 :=
    applyYYDelta_step k33w_G5 11 4 7 10 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb5 (by decide))
  exact ⟨.step_yyDelta s1 (.step_yyDelta s2 (.step_yyDelta s3
    (.step_yyDelta s4 (.step_yyDelta s5 (.step_yyDelta s6 (.refl k33w_G6)))))), by decide⟩

theorem H_q3k4_is3Connected : is3Connected H_q3k4 :=
  is3Connected_of_check (steps := 6) rfl (by decide) (by decide)

theorem H_k33wagner_is3Connected : is3Connected H_k33wagner :=
  is3Connected_of_check (steps := 6) rfl (by decide) (by decide)

/-- **Theorem 3a (Sharp Strict Disproof of Unrestricted Conjecture 4.8 in Girth 3):**
There exists a 3-connected non-bipartite simple cubic graph `H` on 10 vertices (girth 3)
and a graph `G` with `DeltaYYEquiv (doubleGraph H) G` and `2 * |V(G)| < |V(H)|` (`|V(G)| = 4 < 5`). -/
theorem disproof_conj_4_8_girth_3 :
    ∃ H G : MGraph,
      H.isSimpleCubic ∧ is3Connected H ∧ ¬ H.isBipartite ∧ HasCycle3 H ∧
      H.verts.length = 10 ∧
      DeltaYYEquiv (doubleGraph H) G ∧ G.verts.length = 4 ∧
      2 * G.verts.length < H.verts.length :=
  ⟨H_q3k4, q3k4_G6, H_q3k4_isSimpleCubic, H_q3k4_is3Connected, H_q3k4_not_bipartite,
    H_q3k4_hasCycle3, by decide, H_q3k4_reaches_4.1, H_q3k4_reaches_4.2, by
      rw [H_q3k4_reaches_4.2]; decide⟩

/-- **Theorem 3b (Sharp Disproof of Unrestricted Conjecture 4.8 in Girth 4):**
There exists a 3-connected non-bipartite simple cubic graph `H` on 12 vertices of exact girth 4
(`¬ HasCycle3 H ∧ HasCycle4 H`) and a graph `G` with `DeltaYYEquiv (doubleGraph H) G` and
`2 * |V(G)| = |V(H)|` (`|V(G)| = 6`, violating `2 * |V(G)| > |V(H)|`). -/
theorem disproof_conj_4_8_girth_4 :
    ∃ H G : MGraph,
      H.isSimpleCubic ∧ is3Connected H ∧ ¬ H.isBipartite ∧
      ¬ HasCycle3 H ∧ HasCycle4 H ∧
      H.verts.length = 12 ∧
      DeltaYYEquiv (doubleGraph H) G ∧ G.verts.length = 6 ∧
      ¬ (2 * G.verts.length > H.verts.length) :=
  ⟨H_k33wagner, k33w_G6, H_k33wagner_isSimpleCubic, H_k33wagner_is3Connected,
    H_k33wagner_not_bipartite, H_k33wagner_noCycle3, H_k33wagner_hasCycle4,
    by decide, H_k33wagner_reaches_6.1, H_k33wagner_reaches_6.2, by
      rw [H_k33wagner_reaches_6.2]; decide⟩

end ReduceIt.FeynmanGirth6
