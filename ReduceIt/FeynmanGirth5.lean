/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ReduceIt.FeynmanGirth6

/-!
# Essential 8-Edge-Connectivity, Strict Girth-4 Disproof, & Sharp Girth-6 Bipartiteness Threshold

Formalizes and machine-checks Theorems A, B, and C from `OPEN-FEYNMAN-GIRTH5`
(zero external dependencies beyond `ReduceIt.FeynmanGirth6`):

1. **Theorem A — Essential 8-Edge-Connectivity Invariance (`ess8_invariant`):**
   - `cutSize G S`: edge-cut size between `S` and `V(G) \ S`.
   - `Ess8 G`: `∀ S, 2 ≤ |S| ≤ |V(G)| - 2 → 8 ≤ cutSize G S`.
   - Exact min-cut preservation under `YYDeltaStep`:
     `cutSize G' S = min (cutSize G (eraseBool x S)) (cutSize G (insertBool x S))`
     (and `cutSize G' S = min (cutSize G S) (cutSize G (insertBool x S))` when `S x = false`).
   - `ess8_preserved_yyDelta`, `ess8_preserved_deltaYY`, and `ess8_invariant` across `DeltaYYEquiv`.
   - Corollaries: `ess8_no_triple_edge` (`|V| ≥ 4 → ∀ u v, G.m u v ≤ 2`) and
     `ess8_no_double_triangle` (`|V| ≥ 5 →` no `(2, 2, 2)`-triangle).
2. **Theorem B — Strict (`|V| < n / 2`) 3-Connected Girth-4 Counterexamples:**
   - `H_q3wagner` (`n = 14`, 3-connected, exact girth 4, non-bipartite): explicit 8-step pure
     `YY-Δ` chain reaching `|V| = 6 < 7 = 14 / 2` (`strict_disproof_conj_4_8_girth_4`).
   - `H_q3prism5` (`n = 16`, 3-connected, planar, exact girth 4, non-bipartite): explicit 9-step
     pure `YY-Δ` chain reaching `|V| = 7 < 8 = 16 / 2` (`strict_disproof_conj_4_8_girth_4_prism5`).
3. **Theorem C — Sharp Girth-6 Threshold for Bipartiteness, Vertex-Count, & Girth Invariance:**
   - `petersen_equiv_bipartite_12`: explicit 10-step `DeltaYYEquiv` chain from `2 * Petersen`
     (`n = 10`, exact girth 5, non-bipartite) to `2 * H_bip12` (`n' = 12`, exact girth 4, bipartite).
   - `wagner_equiv_bipartite_10`: explicit 6-step `DeltaYYEquiv` chain from `2 * Wagner`
     (`n = 8`, exact girth 4, non-bipartite) to `2 * H_M10` (`n' = 10`, exact girth 4, bipartite).
-/

namespace ReduceIt.FeynmanGirth5

open ReduceIt.FeynmanDeltaYY
open ReduceIt.FeynmanDeltaYY.MGraph
open ReduceIt.FeynmanGirth6

/-! ## Section 1: Theorem A — Essential 8-Edge-Connectivity Invariance (`Ess8`) -/

/-- Number of active vertices of `G` in the subset `S : Nat → Bool`. -/
def subsetSize (G : MGraph) (S : Nat → Bool) : Nat :=
  (G.verts.filter S).length

/-- Edge-cut size between `S` and `V(G) \ S` in `G`. -/
def cutSize (G : MGraph) (S : Nat → Bool) : Nat :=
  sumMap G.verts (fun u => sumMap G.verts (fun v => if S u && !S v then G.m u v else 0))

/-- Essential 8-edge-connectivity: every cut `(S, V \ S)` with `2 ≤ |S| ≤ |V| - 2` has size `≥ 8`. -/
def Ess8 (G : MGraph) : Prop :=
  ∀ S : Nat → Bool, 2 ≤ subsetSize G S → subsetSize G S + 2 ≤ G.verts.length → 8 ≤ cutSize G S

/-- Insert vertex `x` into a Boolean vertex mask `S`. -/
def insertBool (x : Nat) (S : Nat → Bool) : Nat → Bool :=
  fun y => if y = x then true else S y

/-- Remove vertex `x` from a Boolean vertex mask `S`. -/
def eraseBool (x : Nat) (S : Nat → Bool) : Nat → Bool :=
  fun y => if y = x then false else S y

theorem subsetSize_compl (G : MGraph) (S : Nat → Bool) :
    subsetSize G (fun v => !S v) + subsetSize G S = G.verts.length := by
  unfold subsetSize
  have h := length_filter_add_length_filter_not G.verts S
  omega

/-- Helper: `subsetSize` equals `sumMap` of the indicator `if S u then 1 else 0`. -/
theorem subsetSize_eq_sumMap (G : MGraph) (S : Nat → Bool) :
    subsetSize G S = sumMap G.verts (fun u => if S u then 1 else 0) := by
  unfold subsetSize
  have h := sumMap_filter_eq_sumMap_ite G.verts S (fun _ => 1)
  simpa [sumMap_const] using h

theorem subsetSize_congr {G : MGraph} {S₁ S₂ : Nat → Bool}
    (h : ∀ u ∈ G.verts, S₁ u = S₂ u) :
    subsetSize G S₁ = subsetSize G S₂ := by
  rw [subsetSize_eq_sumMap, subsetSize_eq_sumMap]
  exact sumMap_congr (fun u hu => by rw [h u hu])

theorem cutSize_congr {G : MGraph} {S₁ S₂ : Nat → Bool}
    (h : ∀ u ∈ G.verts, S₁ u = S₂ u) :
    cutSize G S₁ = cutSize G S₂ := by
  unfold cutSize
  apply sumMap_congr
  intro u hu
  apply sumMap_congr
  intro v hv
  rw [h u hu, h v hv]

theorem cutSize_compl (G : MGraph) (S : Nat → Bool) :
    cutSize G (fun v => !S v) = cutSize G S := by
  unfold cutSize
  rw [sumMap_swap]
  apply sumMap_congr
  intro v _
  apply sumMap_congr
  intro u _
  rw [Bool.not_not, Bool.and_comm, G.symm]

theorem subsetSize_eraseBool_eq {G G' : MGraph} {x : Nat}
    (hx : x ∈ G.verts) (hverts : ∀ y, y ∈ G'.verts ↔ y ≠ x ∧ y ∈ G.verts) (S : Nat → Bool) :
    subsetSize G (eraseBool x S) = subsetSize G' S := by
  rw [subsetSize_eq_sumMap, subsetSize_eq_sumMap]
  rw [← sumMap_erase hx]
  simp only [eraseBool, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
  have heq : ∀ y, y ∈ G.verts.erase x ↔ y ∈ G'.verts := by
    intro y; rw [mem_erase_of_nodup G.nodup, hverts]
  rw [sumMap_eq_of_nodup_equiv (G.nodup.erase x) G'.nodup heq]
  apply sumMap_congr
  intro y hy
  have hyx : y ≠ x := ((hverts y).mp hy).1
  simp [hyx]

theorem subsetSize_insertBool_eq {G G' : MGraph} {x : Nat}
    (hx : x ∈ G.verts) (hverts : ∀ y, y ∈ G'.verts ↔ y ≠ x ∧ y ∈ G.verts) (S : Nat → Bool) :
    subsetSize G (insertBool x S) = subsetSize G' S + 1 := by
  rw [subsetSize_eq_sumMap, subsetSize_eq_sumMap]
  rw [← sumMap_erase hx]
  simp only [insertBool, ↓reduceIte]
  have heq : ∀ y, y ∈ G.verts.erase x ↔ y ∈ G'.verts := by
    intro y; rw [mem_erase_of_nodup G.nodup, hverts]
  rw [sumMap_eq_of_nodup_equiv (G.nodup.erase x) G'.nodup heq]
  have hcongr : sumMap G'.verts (fun y => if (if y = x then true else S y) = true then 1 else 0) =
      sumMap G'.verts (fun y => if S y = true then 1 else 0) := by
    apply sumMap_congr
    intro y hy
    have hyx : y ≠ x := ((hverts y).mp hy).1
    simp [hyx]
  rw [hcongr]
  omega

/-- **Lemma A1 (Exact Min-Cut Preservation under `YYDeltaStep`):**
If `G → G'` is a `YY-Δ` step deleting `x`, then for every vertex mask `S : Nat → Bool`,
`cutSize G' S = min (cutSize G (eraseBool x S)) (cutSize G (insertBool x S))`. -/
theorem cutSize_yyDelta_general {G G' : MGraph} {x u v w : Nat}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hx : x ∈ G.verts) (hu : u ∈ G.verts) (hv : v ∈ G.verts) (hw : w ∈ G.verts)
    (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hmu : G.m x u = 2) (hmv : G.m x v = 2) (hmw : G.m x w = 2)
    (hother : ∀ y, y ≠ u → y ≠ v → y ≠ w → G.m x y = 0)
    (hverts : ∀ y, y ∈ G'.verts ↔ y ≠ x ∧ y ∈ G.verts)
    (hm : ∀ a b, G'.m a b =
      if a = x ∨ b = x then 0
      else if isTriEdge u v w a b then G.m a b + 1
      else G.m a b)
    (S : Nat → Bool) :
    cutSize G' S = min (cutSize G (eraseBool x S)) (cutSize G (insertBool x S)) := by
  let L := G.verts.erase x
  have hL_nd : L.Nodup := G.nodup.erase x
  have hL_eq : ∀ y, y ∈ G'.verts ↔ y ∈ L := by
    intro y; rw [hverts, mem_erase_of_nodup G.nodup]
  have huL : u ∈ L := (mem_erase_of_nodup G.nodup).mpr ⟨hxu.symm, hu⟩
  have hvL : v ∈ L := (mem_erase_of_nodup G.nodup).mpr ⟨hxv.symm, hv⟩
  have hwL : w ∈ L := (mem_erase_of_nodup G.nodup).mpr ⟨hxw.symm, hw⟩
  let baseCut := sumMap L (fun a => sumMap L (fun b => if S a && !S b then G.m a b else 0))
  -- 1. Evaluate `cutSize G (eraseBool x S)`
  have h_erase : cutSize G (eraseBool x S) =
      baseCut + ((if S u then 2 else 0) + (if S v then 2 else 0) + (if S w then 2 else 0)) := by
    unfold cutSize
    rw [← sumMap_erase hx]
    have hx_zero : sumMap G.verts (fun b => if eraseBool x S x && !eraseBool x S b then G.m x b else 0) = 0 := by
      apply sumMap_eq_zero_iff.mpr
      intro b _
      simp [eraseBool]
    rw [hx_zero, Nat.zero_add]
    have hsplit : sumMap L (fun a => sumMap G.verts (fun b => if eraseBool x S a && !eraseBool x S b then G.m a b else 0)) =
        sumMap L (fun a => (if S a then G.m a x else 0) + sumMap L (fun b => if S a && !S b then G.m a b else 0)) := by
      apply sumMap_congr
      intro a ha
      have hax : a ≠ x := ((mem_erase_of_nodup G.nodup).mp ha).1
      rw [← sumMap_erase hx]
      simp only [eraseBool, hax, ↓reduceIte, Bool.not_false, Bool.and_true]
      congr 1
      apply sumMap_congr
      intro b hb
      have hbx : b ≠ x := ((mem_erase_of_nodup G.nodup).mp hb).1
      simp [hbx]
    rw [hsplit, sumMap_add]
    have hstar : sumMap L (fun a => if S a then G.m a x else 0) =
        (if S u then 2 else 0) + (if S v then 2 else 0) + (if S w then 2 else 0) := by
      rw [sumMap_three_eq_of_rest_zero hL_nd huL hvL hwL huv hvw hwu]
      · rw [G.symm u x, G.symm v x, G.symm w x, hmu, hmv, hmw]
      · intro y _ hyu hyv hyw
        rw [G.symm y x, hother y hyu hyv hyw]
        simp
    rw [hstar]
    omega
  -- 2. Evaluate `cutSize G (insertBool x S)`
  have h_insert : cutSize G (insertBool x S) =
      baseCut + ((if !S u then 2 else 0) + (if !S v then 2 else 0) + (if !S w then 2 else 0)) := by
    unfold cutSize
    rw [← sumMap_erase hx]
    have hx_part : sumMap G.verts (fun b => if insertBool x S x && !insertBool x S b then G.m x b else 0) =
        (if !S u then 2 else 0) + (if !S v then 2 else 0) + (if !S w then 2 else 0) := by
      rw [← sumMap_erase hx]
      simp only [insertBool, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true, Nat.zero_add]
      have hcongr : sumMap L (fun b => if (true && !(if b = x then true else S b)) = true then G.m x b else 0) =
          sumMap L (fun b => if !S b then G.m x b else 0) := by
        apply sumMap_congr
        intro b hb
        have hbx : b ≠ x := ((mem_erase_of_nodup G.nodup).mp hb).1
        simp [hbx]
      rw [hcongr]
      rw [sumMap_three_eq_of_rest_zero hL_nd huL hvL hwL huv hvw hwu]
      · rw [hmu, hmv, hmw]
      · intro y _ hyu hyv hyw
        rw [hother y hyu hyv hyw]
        simp
    have hL_part : sumMap L (fun a => sumMap G.verts (fun b => if insertBool x S a && !insertBool x S b then G.m a b else 0)) =
        baseCut := by
      apply sumMap_congr
      intro a ha
      have hax : a ≠ x := ((mem_erase_of_nodup G.nodup).mp ha).1
      rw [← sumMap_erase hx]
      simp only [insertBool, hax, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true, Nat.zero_add]
      apply sumMap_congr
      intro b hb
      have hbx : b ≠ x := ((mem_erase_of_nodup G.nodup).mp hb).1
      simp [hbx]
    rw [hx_part, hL_part]
    omega
  -- 3. Evaluate `cutSize G' S`
  have h_G' : cutSize G' S =
      baseCut +
      ((if S u && !S v then 1 else 0) + (if S u && !S w then 1 else 0) +
       (if S v && !S u then 1 else 0) + (if S v && !S w then 1 else 0) +
       (if S w && !S u then 1 else 0) + (if S w && !S v then 1 else 0)) := by
    unfold cutSize
    rw [sumMap_eq_of_nodup_equiv G'.nodup hL_nd hL_eq]
    have hinner : sumMap L (fun a => sumMap G'.verts (fun b => if S a && !S b then G'.m a b else 0)) =
        sumMap L (fun a =>
          sumMap L (fun b => if S a && !S b then G.m a b else 0) +
          sumMap L (fun b => if S a && !S b && isTriEdge u v w a b then 1 else 0)) := by
      apply sumMap_congr
      intro a ha
      have hax : a ≠ x := ((mem_erase_of_nodup G.nodup).mp ha).1
      rw [sumMap_eq_of_nodup_equiv G'.nodup hL_nd hL_eq, ← sumMap_add]
      apply sumMap_congr
      intro b hb
      have hbx : b ≠ x := ((mem_erase_of_nodup G.nodup).mp hb).1
      rw [hm a b]
      have hxab : ¬ (a = x ∨ b = x) := fun h => h.elim hax hbx
      simp only [hxab, ↓reduceIte]
      cases hS : (S a && !S b) <;> cases ht : isTriEdge u v w a b <;> simp
    rw [hinner, sumMap_add]
    congr 1
    rw [sumMap_three_eq_of_rest_zero hL_nd huL hvL hwL huv hvw hwu]
    · have hrow_u : sumMap L (fun b => if S u && !S b && isTriEdge u v w u b then 1 else 0) =
          (if S u && !S v then 1 else 0) + (if S u && !S w then 1 else 0) := by
        rw [sumMap_three_eq_of_rest_zero hL_nd huL hvL hwL huv hvw hwu]
        · have h1 : isTriEdge u v w u u = false := isTriEdge_self u v w u huv hvw hwu
          have h2 : isTriEdge u v w u v = true := (isTriEdge_iff ..).mpr (Or.inl ⟨rfl, rfl⟩)
          have h3 : isTriEdge u v w u w = true := (isTriEdge_iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
          simp [h1, h2, h3]
        · intro y _ hyu hyv hyw
          have ht : isTriEdge u v w u y = false := by
            cases h : isTriEdge u v w u y
            · rfl
            · rw [isTriEdge_iff] at h
              rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> contradiction
          simp [ht]
      have hrow_v : sumMap L (fun b => if S v && !S b && isTriEdge u v w v b then 1 else 0) =
          (if S v && !S u then 1 else 0) + (if S v && !S w then 1 else 0) := by
        rw [sumMap_three_eq_of_rest_zero hL_nd huL hvL hwL huv hvw hwu]
        · have h1 : isTriEdge u v w v u = true := (isTriEdge_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          have h2 : isTriEdge u v w v v = false := isTriEdge_self u v w v huv hvw hwu
          have h3 : isTriEdge u v w v w = true := (isTriEdge_iff ..).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          simp [h1, h2, h3]
        · intro y _ hyu hyv hyw
          have ht : isTriEdge u v w v y = false := by
            cases h : isTriEdge u v w v y
            · rfl
            · rw [isTriEdge_iff] at h
              rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> contradiction
          simp [ht]
      have hrow_w : sumMap L (fun b => if S w && !S b && isTriEdge u v w w b then 1 else 0) =
          (if S w && !S u then 1 else 0) + (if S w && !S v then 1 else 0) := by
        rw [sumMap_three_eq_of_rest_zero hL_nd huL hvL hwL huv hvw hwu]
        · have h1 : isTriEdge u v w w u = true := (isTriEdge_iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
          have h2 : isTriEdge u v w w v = true := (isTriEdge_iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          have h3 : isTriEdge u v w w w = false := isTriEdge_self u v w w huv hvw hwu
          simp [h1, h2, h3]
        · intro y _ hyu hyv hyw
          have ht : isTriEdge u v w w y = false := by
            cases h : isTriEdge u v w w y
            · rfl
            · rw [isTriEdge_iff] at h
              rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> contradiction
          simp [ht]
      rw [hrow_u, hrow_v, hrow_w]
      omega
    · intro y _ hyu hyv hyw
      apply sumMap_eq_zero_iff.mpr
      intro b _
      have ht : isTriEdge u v w y b = false := by
        cases h : isTriEdge u v w y b
        · rfl
        · rw [isTriEdge_iff] at h
          rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> contradiction
      simp [ht]
  -- 4. Close all 8 Boolean cases of `(S u, S v, S w)` in one line!
  rw [h_G', h_erase, h_insert]
  cases S u <;> cases S v <;> cases S w <;> simp <;> omega

/-- Exact 4-case min-cut preservation when `S x = false`:
`cutSize G' S = min (cutSize G S) (cutSize G (insertBool x S))`. -/
theorem cutSize_yyDelta {G G' : MGraph} {x u v w : Nat}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hx : x ∈ G.verts) (hu : u ∈ G.verts) (hv : v ∈ G.verts) (hw : w ∈ G.verts)
    (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hmu : G.m x u = 2) (hmv : G.m x v = 2) (hmw : G.m x w = 2)
    (hother : ∀ y, y ≠ u → y ≠ v → y ≠ w → G.m x y = 0)
    (hverts : ∀ y, y ∈ G'.verts ↔ y ≠ x ∧ y ∈ G.verts)
    (hm : ∀ a b, G'.m a b =
      if a = x ∨ b = x then 0
      else if isTriEdge u v w a b then G.m a b + 1
      else G.m a b)
    {S : Nat → Bool} (hSx : S x = false) :
    cutSize G' S = min (cutSize G S) (cutSize G (insertBool x S)) := by
  have her : cutSize G (eraseBool x S) = cutSize G S := by
    apply cutSize_congr
    intro y _
    unfold eraseBool
    by_cases hyx : y = x
    · subst hyx; simp [hSx]
    · simp [hyx]
  rw [← her]
  exact cutSize_yyDelta_general huv hvw hwu hx hu hv hw hxu hxv hxw hmu hmv hmw hother hverts hm S

/-- Exact cut-size identity for a 2-element set `{a, b}`:
`cutSize G {a, b} + 2 * G.m a b = G.deg a + G.deg b`. -/
theorem cutSize_pair {G : MGraph} {a b : Nat}
    (ha : a ∈ G.verts) (hb : b ∈ G.verts) (hab : a ≠ b) :
    cutSize G (fun z => z == a || z == b) + 2 * G.m a b = G.deg a + G.deg b := by
  let S : Nat → Bool := fun z => z == a || z == b
  have hS : cutSize G S =
      sumMap G.verts (fun v => if !S v then G.m a v else 0) +
      sumMap G.verts (fun v => if !S v then G.m b v else 0) := by
    unfold cutSize
    rw [sumMap_two_eq_of_rest_zero G.nodup ha hb hab]
    · have hSa : S a = true := by simp [S]
      have hSb : S b = true := by simp [S]
      simp [hSa, hSb]
    · intro x _ hxa hxb
      have hSx : S x = false := by simp [S, hxa, hxb]
      apply sumMap_eq_zero_iff.mpr
      intro v _
      simp [hSx]
  have hrow : ∀ c, c = a ∨ c = b →
      sumMap G.verts (fun v => if !S v then G.m c v else 0) + G.m c a + G.m c b = G.deg c := by
    intro c _
    have hsplit : sumMap G.verts (fun v => G.m c v) =
        sumMap G.verts (fun v => if !S v then G.m c v else 0) +
        sumMap G.verts (fun v => if S v then G.m c v else 0) := by
      rw [← sumMap_add]
      apply sumMap_congr
      intro v _
      cases S v <;> simp
    have hSpart : sumMap G.verts (fun v => if S v then G.m c v else 0) = G.m c a + G.m c b := by
      rw [sumMap_two_eq_of_rest_zero G.nodup ha hb hab]
      · simp [S]
      · intro x _ hxa hxb
        have hSx : S x = false := by simp [S, hxa, hxb]
        simp [hSx]
    unfold deg
    omega
  have ha_eq := hrow a (Or.inl rfl)
  have hb_eq := hrow b (Or.inr rfl)
  rw [G.loopless a] at ha_eq
  rw [G.loopless b, G.symm b a] at hb_eq
  change cutSize G S + 2 * G.m a b = G.deg a + G.deg b
  omega

/-- Exact cut-size identity for a 3-element set `{a, b, c}`:
`cutSize G {a, b, c} + 2 * (G.m a b + G.m b c + G.m c a) = G.deg a + G.deg b + G.deg c`. -/
theorem cutSize_triple {G : MGraph} {a b c : Nat}
    (ha : a ∈ G.verts) (hb : b ∈ G.verts) (hc : c ∈ G.verts)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    cutSize G (fun z => z == a || z == b || z == c) + 2 * (G.m a b + G.m b c + G.m c a) =
    G.deg a + G.deg b + G.deg c := by
  let S : Nat → Bool := fun z => z == a || z == b || z == c
  have hS : cutSize G S =
      sumMap G.verts (fun v => if !S v then G.m a v else 0) +
      sumMap G.verts (fun v => if !S v then G.m b v else 0) +
      sumMap G.verts (fun v => if !S v then G.m c v else 0) := by
    unfold cutSize
    rw [sumMap_three_eq_of_rest_zero G.nodup ha hb hc hab hbc hca]
    · have hSa : S a = true := by simp [S]
      have hSb : S b = true := by simp [S]
      have hSc : S c = true := by simp [S]
      simp [hSa, hSb, hSc]
    · intro x _ hxa hxb hxc
      have hSx : S x = false := by simp [S, hxa, hxb, hxc]
      apply sumMap_eq_zero_iff.mpr
      intro v _
      simp [hSx]
  have hrow : ∀ d,
      sumMap G.verts (fun v => if !S v then G.m d v else 0) + G.m d a + G.m d b + G.m d c = G.deg d := by
    intro d
    have hsplit : sumMap G.verts (fun v => G.m d v) =
        sumMap G.verts (fun v => if !S v then G.m d v else 0) +
        sumMap G.verts (fun v => if S v then G.m d v else 0) := by
      rw [← sumMap_add]
      apply sumMap_congr
      intro v _
      cases S v <;> simp
    have hSpart : sumMap G.verts (fun v => if S v then G.m d v else 0) =
        G.m d a + G.m d b + G.m d c := by
      rw [sumMap_three_eq_of_rest_zero G.nodup ha hb hc hab hbc hca]
      · simp [S]
      · intro x _ hxa hxb hxc
        have hSx : S x = false := by simp [S, hxa, hxb, hxc]
        simp [hSx]
    unfold deg
    omega
  have ha_eq := hrow a
  have hb_eq := hrow b
  have hc_eq := hrow c
  rw [G.loopless a, G.symm a c] at ha_eq
  rw [G.loopless b, G.symm b a] at hb_eq
  rw [G.loopless c, G.symm c b] at hc_eq
  change cutSize G S + 2 * (G.m a b + G.m b c + G.m c a) = G.deg a + G.deg b + G.deg c
  omega

/-! ### Theorem A2: `Ess8` Preservation & Invariance -/

/-- **Theorem A2a:** `Ess8` is preserved under `YYDeltaStep`. -/
theorem ess8_preserved_yyDelta {G G' : MGraph}
    (h8 : Ess8 G) (hstep : YYDeltaStep G G') : Ess8 G' := by
  obtain ⟨x, u, v, w, huv, hvw, hwu, hx, hu, hv, hw, hxu, hxv, hxw,
    hmu, hmv, hmw, hother, hverts, hm⟩ := (yyDeltaStep_iff G G').mp hstep
  have hlen : G.verts.length = G'.verts.length + 1 := deltaYYStep_length hstep
  intro S hlo hhi
  have her_sz : subsetSize G (eraseBool x S) = subsetSize G' S :=
    subsetSize_eraseBool_eq hx hverts S
  have hins_sz : subsetSize G (insertBool x S) = subsetSize G' S + 1 :=
    subsetSize_insertBool_eq hx hverts S
  have hcut_er : 8 ≤ cutSize G (eraseBool x S) := h8 (eraseBool x S) (by omega) (by omega)
  have hcut_ins : 8 ≤ cutSize G (insertBool x S) := h8 (insertBool x S) (by omega) (by omega)
  rw [cutSize_yyDelta_general huv hvw hwu hx hu hv hw hxu hxv hxw hmu hmv hmw hother hverts hm S]
  omega

/-- **Theorem A2b:** `Ess8` is preserved under `DeltaYYStep` on 6-regular multigraphs. -/
theorem ess8_preserved_deltaYY {G G' : MGraph}
    (h6 : G.isRegular 6) (h8 : Ess8 G) (hstep : DeltaYYStep G G') : Ess8 G' := by
  have h6' : G'.isRegular 6 := deltaYYEquiv_preserves_6reg (.of_deltaYY hstep) h6
  -- `hstep` is `YYDeltaStep G' G`!
  obtain ⟨x, u, v, w, huv, hvw, hwu, hx, hu, hv, hw, hxu, hxv, hxw,
    hmu, hmv, hmw, hother, hverts, hm⟩ := (yyDeltaStep_iff G' G).mp hstep
  have hlen : G'.verts.length = G.verts.length + 1 := deltaYYStep_length hstep
  -- Core case where `T x = false`
  have h_not_x : ∀ T : Nat → Bool, T x = false →
      2 ≤ subsetSize G' T → subsetSize G' T + 2 ≤ G'.verts.length → 8 ≤ cutSize G' T := by
    intro T hTx hlo hhi
    have hT_eq : subsetSize G' T = subsetSize G T := by
      have h1 : subsetSize G' (eraseBool x T) = subsetSize G T :=
        subsetSize_eraseBool_eq hx hverts T
      have h2 : subsetSize G' (eraseBool x T) = subsetSize G' T := by
        apply subsetSize_congr
        intro y _
        unfold eraseBool
        by_cases hyx : y = x
        · subst hyx; simp [hTx]
        · simp [hyx]
      omega
    by_cases hbig : subsetSize G T + 2 ≤ G.verts.length
    · -- Case 1: `|V(G) \ T| ≥ 2` → use `Ess8 G` and Lemma A1
      have hG8 : 8 ≤ cutSize G T := h8 T (by omega) hbig
      have hmin := cutSize_yyDelta huv hvw hwu hx hu hv hw hxu hxv hxw
        hmu hmv hmw hother hverts hm hTx
      omega
    · -- Case 2: `|V(G) \ T| = 1`, so `V(G') \ T = {x, y}` for a unique `y ∈ G.verts`
      have hcompl_len : (G.verts.filter (fun z => !T z)).length = 1 := by
        have hsum := length_filter_add_length_filter_not G.verts T
        have hT_G : subsetSize G T + 1 = G.verts.length := by omega
        unfold subsetSize at hT_G
        omega
      match hf : G.verts.filter (fun z => !T z) with
      | [] => rw [hf] at hcompl_len; simp at hcompl_len
      | [y] =>
        have hy_mem : y ∈ G.verts.filter (fun z => !T z) := by rw [hf]; exact List.mem_cons_self ..
        have ⟨hyG, hTy_not⟩ := List.mem_filter.mp hy_mem
        have ⟨hyx, hyG'⟩ := (hverts y).mp hyG
        have hTy : T y = false := by cases h : T y <;> simp_all
        -- For every `z ∈ G'.verts`, `!T z = true ↔ z = x ∨ z = y`
        have hcompl_eq : ∀ z ∈ G'.verts, (!T z) = (z == x || z == y) := by
          intro z hz
          by_cases hzx : z = x
          · subst hzx; simp [hTx]
          · by_cases hzy : z = y
            · subst hzy; simp [hTy]
            · have hzG : z ∈ G.verts := (hverts z).mpr ⟨hzx, hz⟩
              have hTz : T z = true := by
                cases h : T z
                · exfalso
                  have hzf : z ∈ G.verts.filter (fun w => !T w) :=
                    List.mem_filter.mpr ⟨hzG, by simp [h]⟩
                  rw [hf, List.mem_singleton] at hzf
                  exact hzy hzf
                · rfl
              simp [hTz, hzx, hzy]
        rw [← cutSize_compl G' T, cutSize_congr hcompl_eq]
        have hpair := cutSize_pair hx hyG' hyx.symm
        have hdegx : G'.deg x = 6 := h6' x hx
        have hdegy : G'.deg y = 6 := h6' y hyG'
        have hmxy_le : G'.m x y ≤ 2 := by
          by_cases hyu : y = u
          · subst hyu; omega
          · by_cases hyv : y = v
            · subst hyv; omega
            · by_cases hyw : y = w
              · subst hyw; omega
              · have := hother y hyu hyv hyw; omega
        omega
      | _ :: _ :: _ => rw [hf] at hcompl_len; simp at hcompl_len
  intro S hlo hhi
  cases hSx : S x with
  | false => exact h_not_x S hSx hlo hhi
  | true =>
    rw [← cutSize_compl G' S]
    have hcs := subsetSize_compl G' S
    exact h_not_x (fun z => !S z) (by simp [hSx]) (by omega) (by omega)

/-- Forward preservation of `Ess8` across `DeltaYYEquiv`. -/
theorem ess8_preserved_equiv {G₁ G₂ : MGraph}
    (h6 : G₁.isRegular 6) (h8 : Ess8 G₁) (heq : DeltaYYEquiv G₁ G₂) : Ess8 G₂ := by
  induction heq with
  | refl => exact h8
  | step_deltaYY hs _ ih =>
    exact ih (deltaYYEquiv_preserves_6reg (.of_deltaYY hs) h6) (ess8_preserved_deltaYY h6 h8 hs)
  | step_yyDelta hs _ ih =>
    exact ih (deltaYYEquiv_preserves_6reg (.of_yyDelta hs) h6) (ess8_preserved_yyDelta h8 hs)

/-- **Theorem A (`ess8_invariant`):**
Essential 8-edge-connectivity is strictly invariant under `DeltaYYEquiv` on 6-regular multigraphs. -/
theorem ess8_invariant {G₁ G₂ : MGraph}
    (h6 : G₁.isRegular 6) (heq : DeltaYYEquiv G₁ G₂) :
    Ess8 G₁ ↔ Ess8 G₂ :=
  ⟨fun h => ess8_preserved_equiv h6 h heq,
   fun h => ess8_preserved_equiv (deltaYYEquiv_preserves_6reg heq h6) h heq.symm⟩

/-! ### Corollaries A3: No Triple Edges & No `(2, 2, 2)`-Triangles -/

/-- **Corollary A3a (`ess8_no_triple_edge`):**
Every essentially 8-edge-connected 6-regular multigraph on `≥ 4` vertices has `max m ≤ 2`. -/
theorem ess8_no_triple_edge {G : MGraph}
    (h6 : G.isRegular 6) (h8 : Ess8 G) (hv : G.verts.length ≥ 4) :
    ∀ u v, G.m u v ≤ 2 := by
  intro u v
  apply Classical.byContradiction
  intro hgt
  have hge3 : G.m u v ≥ 3 := by omega
  have ⟨hu, hv_mem⟩ := G.supported u v (by omega)
  have huv : u ≠ v := by
    intro heq; subst heq; have := G.loopless u; omega
  let S : Nat → Bool := fun z => z == u || z == v
  have hsz : subsetSize G S = 2 := by
    rw [subsetSize_eq_sumMap]
    rw [sumMap_two_eq_of_rest_zero G.nodup hu hv_mem huv]
    · simp [S]
    · intro x _ hxu hxv
      simp [S, hxu, hxv]
  have hcut8 : 8 ≤ cutSize G (fun z => z == u || z == v) := h8 S (by omega) (by omega)
  have hpair := cutSize_pair hu hv_mem huv
  have hdu : G.deg u = 6 := h6 u hu
  have hdv : G.deg v = 6 := h6 v hv_mem
  omega

/-- **Corollary A3b (`ess8_no_double_triangle`):**
Every essentially 8-edge-connected 6-regular multigraph on `≥ 5` vertices has no `(2, 2, 2)`-triangle. -/
theorem ess8_no_double_triangle {G : MGraph}
    (h6 : G.isRegular 6) (h8 : Ess8 G) (hv : G.verts.length ≥ 5)
    {u v w : Nat} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    ¬ (G.m u v ≥ 2 ∧ G.m v w ≥ 2 ∧ G.m w u ≥ 2) := by
  rintro ⟨h1, h2, h3⟩
  have ⟨hu, hv_mem⟩ := G.supported u v (by omega)
  have ⟨_, hw_mem⟩ := G.supported v w (by omega)
  let S : Nat → Bool := fun z => z == u || z == v || z == w
  have hsz : subsetSize G S = 3 := by
    rw [subsetSize_eq_sumMap]
    rw [sumMap_three_eq_of_rest_zero G.nodup hu hv_mem hw_mem huv hvw hwu]
    · simp [S]
    · intro x _ hxu hxv hxw
      simp [S, hxu, hxv, hxw]
  have hcut8 : 8 ≤ cutSize G (fun z => z == u || z == v || z == w) := h8 S (by omega) (by omega)
  have htri := cutSize_triple hu hv_mem hw_mem huv hvw hwu
  have hdu : G.deg u = 6 := h6 u hu
  have hdv : G.deg v = 6 := h6 v hv_mem
  have hdw : G.deg w = 6 := h6 w hw_mem
  omega

/-- **Corollary A3c:** In any doubled simple cubic graph `2H` with `Ess8 (doubleGraph H)` and
`|V(H)| ≥ 5`, `H` is triangle-free (`¬ HasCycle3 H`). -/
theorem ess8_doubleGraph_no_cycle3 {H : MGraph}
    (hH : H.isSimpleCubic) (h8 : Ess8 (doubleGraph H)) (hv : H.verts.length ≥ 5) :
    ¬ HasCycle3 H := by
  rintro ⟨u, v, w, h1, h2, h3⟩
  have huv : u ≠ v := by intro h; subst h; have := H.loopless u; omega
  have hvw : v ≠ w := by intro h; subst h; have := H.loopless v; omega
  have hwu : w ≠ u := by intro h; subst h; have := H.loopless w; omega
  exact ess8_no_double_triangle (doubleGraph_is6Reg hH.2) h8 hv huv hvw hwu
    ⟨by simp [doubleGraph, h1], by simp [doubleGraph, h2], by simp [doubleGraph, h3]⟩


/-! ## Section 2: Helper Lemmas for Concrete Graph Chains -/

/-- Extensionality for `MGraph`: equal vertex lists and equal multiplicity functions imply equality. -/
theorem MGraph.ext {G₁ G₂ : MGraph} (hv : G₁.verts = G₂.verts)
    (hm : ∀ a b, G₁.m a b = G₂.m a b) : G₁ = G₂ := by
  cases G₁; cases G₂
  simp only at hv hm
  subst hv
  have hfun : _ = _ := funext (fun a => funext (fun b => hm a b))
  subst hfun
  rfl

/-- Build a simple `MGraph` on an arbitrary duplicate-free vertex list `vs` from an edge list. -/
def mkSimpleGraphOn (vs : List Nat) (hnodup : vs.Nodup) (edges : List (Nat × Nat))
    (hloopless : ∀ e ∈ edges, e.1 ≠ e.2)
    (hbound : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs) : MGraph where
  verts := vs
  nodup := hnodup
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
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
    · omega

/-- Bounded vertex-ID preservation under `applyDeltaYY`. -/
theorem applyDeltaYY_verts_bound {G : MGraph} {n u v w x : Nat}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hu : u ∈ G.verts) (hv : v ∈ G.verts) (hw : w ∈ G.verts) (hx : x ∉ G.verts)
    (hbound : ∀ z ∈ G.verts, z < n) (hxlt : x < n) :
    ∀ z ∈ (applyDeltaYY G u v w x huv hvw hwu hu hv hw hx).verts, z < n := by
  intro z hz
  cases List.mem_cons.mp hz with
  | inl h => subst h; exact hxlt
  | inr h => exact hbound z h

/-- Check `G₁.m = G₂.m` everywhere by a bounded decidable check on `0..n-1`. -/
theorem m_eq_of_lt_bound {G₁ G₂ : MGraph} {n : Nat}
    (hb1 : ∀ z ∈ G₁.verts, z < n) (hb2 : ∀ z ∈ G₂.verts, z < n)
    (hcheck : ∀ a < n, ∀ b < n, G₁.m a b = G₂.m a b) :
    ∀ a b, G₁.m a b = G₂.m a b := by
  intro a b
  by_cases ha : a < n
  · by_cases hb : b < n
    · exact hcheck a ha b hb
    · have h1 : G₁.m a b = 0 := by
        match h : G₁.m a b with
        | 0 => rfl
        | k + 1 => exact absurd (hb1 b (G₁.supported a b (by omega)).2) hb
      have h2 : G₂.m a b = 0 := by
        match h : G₂.m a b with
        | 0 => rfl
        | k + 1 => exact absurd (hb2 b (G₂.supported a b (by omega)).2) hb
      omega
  · have h1 : G₁.m a b = 0 := by
      match h : G₁.m a b with
      | 0 => rfl
      | k + 1 => exact absurd (hb1 a (G₁.supported a b (by omega)).1) ha
    have h2 : G₂.m a b = 0 := by
      match h : G₂.m a b with
      | 0 => rfl
      | k + 1 => exact absurd (hb2 a (G₂.supported a b (by omega)).1) ha
    omega


/-! ## Section 3: Theorem B — Strict (`|V| < n / 2`) 3-Connected Girth-4 Counterexamples -/

/-! ### Counterexample B1: `H_q3wagner` (`n = 14`, 3-connected, exact girth 4, non-bipartite, reaches `|V| = 6 < 7`) -/

def q3wagnerEdges : List (Nat × Nat) :=
  [(0,2),(0,4),(1,2),(1,5),(2,6),(3,4),(3,5),(4,6),(5,6),
   (7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(7,11),(8,12),(9,13),
   (0,7),(1,10),(3,13)]

def H_q3wagner : MGraph :=
  mkSimpleGraph 14 q3wagnerEdges (by decide) (by decide)

theorem H_q3wagner_isSimpleCubic : H_q3wagner.isSimpleCubic := by
  constructor
  · intro u v; unfold H_q3wagner mkSimpleGraph adjOfEdges; dsimp only; split <;> omega
  · intro u hu
    simp only [H_q3wagner, mkSimpleGraph, List.mem_range] at hu
    have hcheck : ∀ k < 14, H_q3wagner.deg k = 3 := by decide
    exact hcheck u hu

theorem H_q3wagner_is3Connected : is3Connected H_q3wagner :=
  is3Connected_of_check (steps := 7) rfl (by decide) (by decide)

theorem H_q3wagner_not_bipartite : ¬ H_q3wagner.isBipartite := by
  rintro ⟨part, hbip⟩
  exact bool_no_odd5 (hbip 7 8 (by decide)) (hbip 8 9 (by decide))
    (hbip 9 10 (by decide)) (hbip 10 11 (by decide)) (hbip 11 7 (by decide))

theorem H_q3wagner_noCycle3 : ¬ HasCycle3 H_q3wagner := by
  rintro ⟨a, b, c, h1, h2, h3⟩
  have ha : a < 14 := List.mem_range.mp (H_q3wagner.supported a b (by omega)).1
  have hb : b < 14 := List.mem_range.mp (H_q3wagner.supported a b (by omega)).2
  have hc : c < 14 := List.mem_range.mp (H_q3wagner.supported b c (by omega)).2
  have hcheck : ∀ x < 14, ∀ y < 14, ∀ z < 14,
      ¬ (H_q3wagner.m x y = 1 ∧ H_q3wagner.m y z = 1 ∧ H_q3wagner.m z x = 1) := by decide
  exact hcheck a ha b hb c hc ⟨h1, h2, h3⟩

theorem H_q3wagner_hasCycle4 : HasCycle4 H_q3wagner :=
  ⟨0, 2, 6, 4, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- 8-step pure YY-Δ chain from `doubleGraph H_q3wagner` (|V|=14) to `q3w_G8` (|V|=6 < 7 = 14/2):
-- Step 1: v=2,  nbrs {0, 1, 6}
-- Step 2: v=4,  nbrs {0, 3, 6}
-- Step 3: v=5,  nbrs {1, 3, 6}
-- Step 4: v=6,  nbrs {0, 1, 3}
-- Step 5: v=0,  nbrs {1, 3, 7}
-- Step 6: v=8,  nbrs {7, 9, 12}
-- Step 7: v=10, nbrs {1, 9, 11}
-- Step 8: v=13, nbrs {3, 9, 12}
def q3w_G0 : MGraph := doubleGraph H_q3wagner
def q3w_G1 : MGraph := applyYYDelta q3w_G0 2 0 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3w_G2 : MGraph := applyYYDelta q3w_G1 4 0 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3w_G3 : MGraph := applyYYDelta q3w_G2 5 1 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3w_G4 : MGraph := applyYYDelta q3w_G3 6 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3w_G5 : MGraph := applyYYDelta q3w_G4 0 1 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3w_G6 : MGraph := applyYYDelta q3w_G5 8 7 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3w_G7 : MGraph := applyYYDelta q3w_G6 10 1 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3w_G8 : MGraph := applyYYDelta q3w_G7 13 3 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem H_q3wagner_reaches_6 :
    DeltaYYEquiv (doubleGraph H_q3wagner) q3w_G8 ∧ q3w_G8.verts.length = 6 := by
  have hb0 : ∀ z ∈ q3w_G0.verts, z < 14 := fun z hz => List.mem_range.mp hz
  have hb1 : ∀ z ∈ q3w_G1.verts, z < 14 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb0
  have hb2 : ∀ z ∈ q3w_G2.verts, z < 14 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb1
  have hb3 : ∀ z ∈ q3w_G3.verts, z < 14 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb2
  have hb4 : ∀ z ∈ q3w_G4.verts, z < 14 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb3
  have hb5 : ∀ z ∈ q3w_G5.verts, z < 14 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb4
  have hb6 : ∀ z ∈ q3w_G6.verts, z < 14 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb5
  have hb7 : ∀ z ∈ q3w_G7.verts, z < 14 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb6
  have s1 : YYDeltaStep q3w_G0 q3w_G1 :=
    applyYYDelta_step q3w_G0 2 0 1 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb0 (by decide))
  have s2 : YYDeltaStep q3w_G1 q3w_G2 :=
    applyYYDelta_step q3w_G1 4 0 3 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb1 (by decide))
  have s3 : YYDeltaStep q3w_G2 q3w_G3 :=
    applyYYDelta_step q3w_G2 5 1 3 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb2 (by decide))
  have s4 : YYDeltaStep q3w_G3 q3w_G4 :=
    applyYYDelta_step q3w_G3 6 0 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb3 (by decide))
  have s5 : YYDeltaStep q3w_G4 q3w_G5 :=
    applyYYDelta_step q3w_G4 0 1 3 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb4 (by decide))
  have s6 : YYDeltaStep q3w_G5 q3w_G6 :=
    applyYYDelta_step q3w_G5 8 7 9 12 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb5 (by decide))
  have s7 : YYDeltaStep q3w_G6 q3w_G7 :=
    applyYYDelta_step q3w_G6 10 1 9 11 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb6 (by decide))
  have s8 : YYDeltaStep q3w_G7 q3w_G8 :=
    applyYYDelta_step q3w_G7 13 3 9 12 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb7 (by decide))
  exact ⟨.step_yyDelta s1 (.step_yyDelta s2 (.step_yyDelta s3 (.step_yyDelta s4
    (.step_yyDelta s5 (.step_yyDelta s6 (.step_yyDelta s7 (.step_yyDelta s8 (.refl q3w_G8)))))))),
    by decide⟩

/-- **Theorem B (`strict_disproof_conj_4_8_girth_4`):**
There exists a 3-connected non-bipartite simple cubic graph `H` on 14 vertices of exact girth 4
(`¬ HasCycle3 H ∧ HasCycle4 H`) and a graph `G` with `DeltaYYEquiv (doubleGraph H) G` and
strictly fewer than `n / 2` vertices: `|V(G)| = 6 < 7 = 14 / 2` (`2 * |V(G)| < |V(H)|`). -/
theorem strict_disproof_conj_4_8_girth_4 :
    ∃ H G : MGraph,
      H.isSimpleCubic ∧ is3Connected H ∧ ¬ H.isBipartite ∧
      ¬ HasCycle3 H ∧ HasCycle4 H ∧
      H.verts.length = 14 ∧
      DeltaYYEquiv (doubleGraph H) G ∧ G.verts.length = 6 ∧
      2 * G.verts.length < H.verts.length :=
  ⟨H_q3wagner, q3w_G8, H_q3wagner_isSimpleCubic, H_q3wagner_is3Connected,
    H_q3wagner_not_bipartite, H_q3wagner_noCycle3, H_q3wagner_hasCycle4,
    by decide, H_q3wagner_reaches_6.1, H_q3wagner_reaches_6.2, by
      rw [H_q3wagner_reaches_6.2]; decide⟩

/-! ### Counterexample B2: `H_q3prism5` (`n = 16`, 3-connected, planar, exact girth 4, non-bipartite, reaches `|V| = 7 < 8`) -/

def q3prism5Edges : List (Nat × Nat) :=
  [(0,2),(0,4),(1,2),(1,5),(2,6),(3,4),(3,5),(4,6),(5,6),
   (7,8),(8,9),(9,10),(11,12),(12,13),(13,14),(14,15),(15,11),
   (7,12),(8,13),(9,14),(10,15),(0,7),(1,10),(3,11)]

def H_q3prism5 : MGraph :=
  mkSimpleGraph 16 q3prism5Edges (by decide) (by decide)

theorem H_q3prism5_isSimpleCubic : H_q3prism5.isSimpleCubic := by
  constructor
  · intro u v; unfold H_q3prism5 mkSimpleGraph adjOfEdges; dsimp only; split <;> omega
  · intro u hu
    simp only [H_q3prism5, mkSimpleGraph, List.mem_range] at hu
    have hcheck : ∀ k < 16, H_q3prism5.deg k = 3 := by decide
    exact hcheck u hu

set_option maxHeartbeats 800000 in
theorem H_q3prism5_is3Connected : is3Connected H_q3prism5 :=
  is3Connected_of_check (steps := 7) rfl (by decide) (by decide)

theorem H_q3prism5_not_bipartite : ¬ H_q3prism5.isBipartite := by
  rintro ⟨part, hbip⟩
  exact bool_no_odd5 (hbip 11 12 (by decide)) (hbip 12 13 (by decide))
    (hbip 13 14 (by decide)) (hbip 14 15 (by decide)) (hbip 15 11 (by decide))

theorem H_q3prism5_noCycle3 : ¬ HasCycle3 H_q3prism5 := by
  rintro ⟨a, b, c, h1, h2, h3⟩
  have ha : a < 16 := List.mem_range.mp (H_q3prism5.supported a b (by omega)).1
  have hb : b < 16 := List.mem_range.mp (H_q3prism5.supported a b (by omega)).2
  have hc : c < 16 := List.mem_range.mp (H_q3prism5.supported b c (by omega)).2
  have hcheck : ∀ x < 16, ∀ y < 16, ∀ z < 16,
      ¬ (H_q3prism5.m x y = 1 ∧ H_q3prism5.m y z = 1 ∧ H_q3prism5.m z x = 1) := by decide
  exact hcheck a ha b hb c hc ⟨h1, h2, h3⟩

theorem H_q3prism5_hasCycle4 : HasCycle4 H_q3prism5 :=
  ⟨0, 2, 6, 4, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- 9-step pure YY-Δ chain from `doubleGraph H_q3prism5` (|V|=16) to `q3p_G9` (|V|=7 < 8 = 16/2):
def q3p_G0 : MGraph := doubleGraph H_q3prism5
def q3p_G1 : MGraph := applyYYDelta q3p_G0 2 0 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3p_G2 : MGraph := applyYYDelta q3p_G1 4 0 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3p_G3 : MGraph := applyYYDelta q3p_G2 5 1 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3p_G4 : MGraph := applyYYDelta q3p_G3 6 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3p_G5 : MGraph := applyYYDelta q3p_G4 0 1 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3p_G6 : MGraph := applyYYDelta q3p_G5 8 7 9 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3p_G7 : MGraph := applyYYDelta q3p_G6 10 1 9 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3p_G8 : MGraph := applyYYDelta q3p_G7 11 3 12 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def q3p_G9 : MGraph := applyYYDelta q3p_G8 14 9 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem H_q3prism5_reaches_7 :
    DeltaYYEquiv (doubleGraph H_q3prism5) q3p_G9 ∧ q3p_G9.verts.length = 7 := by
  have hb0 : ∀ z ∈ q3p_G0.verts, z < 16 := fun z hz => List.mem_range.mp hz
  have hb1 : ∀ z ∈ q3p_G1.verts, z < 16 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb0
  have hb2 : ∀ z ∈ q3p_G2.verts, z < 16 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb1
  have hb3 : ∀ z ∈ q3p_G3.verts, z < 16 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb2
  have hb4 : ∀ z ∈ q3p_G4.verts, z < 16 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb3
  have hb5 : ∀ z ∈ q3p_G5.verts, z < 16 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb4
  have hb6 : ∀ z ∈ q3p_G6.verts, z < 16 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb5
  have hb7 : ∀ z ∈ q3p_G7.verts, z < 16 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb6
  have hb8 : ∀ z ∈ q3p_G8.verts, z < 16 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb7
  have s1 : YYDeltaStep q3p_G0 q3p_G1 :=
    applyYYDelta_step q3p_G0 2 0 1 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb0 (by decide))
  have s2 : YYDeltaStep q3p_G1 q3p_G2 :=
    applyYYDelta_step q3p_G1 4 0 3 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb1 (by decide))
  have s3 : YYDeltaStep q3p_G2 q3p_G3 :=
    applyYYDelta_step q3p_G2 5 1 3 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb2 (by decide))
  have s4 : YYDeltaStep q3p_G3 q3p_G4 :=
    applyYYDelta_step q3p_G3 6 0 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb3 (by decide))
  have s5 : YYDeltaStep q3p_G4 q3p_G5 :=
    applyYYDelta_step q3p_G4 0 1 3 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb4 (by decide))
  have s6 : YYDeltaStep q3p_G5 q3p_G6 :=
    applyYYDelta_step q3p_G5 8 7 9 13 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb5 (by decide))
  have s7 : YYDeltaStep q3p_G6 q3p_G7 :=
    applyYYDelta_step q3p_G6 10 1 9 15 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb6 (by decide))
  have s8 : YYDeltaStep q3p_G7 q3p_G8 :=
    applyYYDelta_step q3p_G7 11 3 12 15 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb7 (by decide))
  have s9 : YYDeltaStep q3p_G8 q3p_G9 :=
    applyYYDelta_step q3p_G8 14 9 13 15 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb8 (by decide))
  exact ⟨.step_yyDelta s1 (.step_yyDelta s2 (.step_yyDelta s3 (.step_yyDelta s4
    (.step_yyDelta s5 (.step_yyDelta s6 (.step_yyDelta s7 (.step_yyDelta s8
      (.step_yyDelta s9 (.refl q3p_G9))))))))), by decide⟩

/-- **Theorem B (Planar Witness `Q3 #3# Prism5`):**
A 3-connected planar non-bipartite simple cubic graph `H` on 16 vertices of exact girth 4
reaching `|V(G)| = 7 < 8 = 16 / 2` in 9 pure `YY-Δ` steps. -/
theorem strict_disproof_conj_4_8_girth_4_prism5 :
    ∃ H G : MGraph,
      H.isSimpleCubic ∧ is3Connected H ∧ ¬ H.isBipartite ∧
      ¬ HasCycle3 H ∧ HasCycle4 H ∧
      H.verts.length = 16 ∧
      DeltaYYEquiv (doubleGraph H) G ∧ G.verts.length = 7 ∧
      2 * G.verts.length < H.verts.length :=
  ⟨H_q3prism5, q3p_G9, H_q3prism5_isSimpleCubic, H_q3prism5_is3Connected,
    H_q3prism5_not_bipartite, H_q3prism5_noCycle3, H_q3prism5_hasCycle4,
    by decide, H_q3prism5_reaches_7.1, H_q3prism5_reaches_7.2, by
      rw [H_q3prism5_reaches_7.2]; decide⟩


/-! ## Section 4: Theorem C — Sharp Girth-6 Threshold for Bipartiteness & Vertex-Count Invariance -/

/-! ### Theorem C1: `2 * Petersen` (girth 5, non-bipartite, `n = 10`) `~` `2 * H_bip12` (girth 4, bipartite, `n' = 12`) -/

theorem petersen_noCycle3 : ¬ HasCycle3 petersenGraph := by
  rintro ⟨a, b, c, h1, h2, h3⟩
  have ha : a < 10 := List.mem_range.mp (petersenGraph.supported a b (by omega)).1
  have hb : b < 10 := List.mem_range.mp (petersenGraph.supported a b (by omega)).2
  have hc : c < 10 := List.mem_range.mp (petersenGraph.supported b c (by omega)).2
  have hcheck : ∀ x < 10, ∀ y < 10, ∀ z < 10,
      ¬ (petersenGraph.m x y = 1 ∧ petersenGraph.m y z = 1 ∧ petersenGraph.m z x = 1) := by decide
  exact hcheck a ha b hb c hc ⟨h1, h2, h3⟩

theorem petersen_noCycle4 : ¬ HasCycle4 petersenGraph := by
  rintro ⟨a, b, c, d, hac, hbd, h1, h2, h3, h4⟩
  have ha : a ∈ List.range 10 := (petersenGraph.supported a b (by omega)).1
  have hb : b ∈ List.range 10 := (petersenGraph.supported a b (by omega)).2
  have hc : c ∈ List.range 10 := (petersenGraph.supported b c (by omega)).2
  have hd : d ∈ List.range 10 := (petersenGraph.supported c d (by omega)).2
  have hcheck : (List.range 10).all (fun x =>
      (List.range 10).all (fun y =>
        if petersenGraph.m x y == 1 then
          (List.range 10).all (fun z =>
            if petersenGraph.m y z == 1 && x != z then
              (List.range 10).all (fun w =>
                !(petersenGraph.m z w == 1 && petersenGraph.m w x == 1 && y != w))
            else true)
        else true)) = true := by decide
  rw [List.all_eq_true] at hcheck
  have h1' := hcheck a ha
  rw [List.all_eq_true] at h1'
  have h2' := h1' b hb
  simp only [h1, beq_self_eq_true, ↓reduceIte, List.all_eq_true] at h2'
  have h3' := h2' c hc
  simp only [h2, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq, hac, not_false_eq_true,
    ↓reduceIte, List.all_eq_true] at h3'
  have h4' := h3' d hd
  simp [h3, h4, hbd] at h4'

theorem petersen_hasCycle5 : HasCycle5 petersenGraph :=
  ⟨0, 1, 2, 3, 4, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

-- 10-step DeltaYYEquiv chain from `doubleGraph petersenGraph` (|V|=10) to `doubleGraph H_bip12` (|V|=12):
-- Steps 1-4: YY-Delta on v = 0, 2, 8, 9 -> |V| = 6
-- Steps 5-10: Delta-YY on {1,3,4}->10, {1,5,6}->11, {1,6,7}->12, {3,4,6}->13, {3,5,7}->14, {4,5,7}->15
def pet_G0 : MGraph := doubleGraph petersenGraph
def pet_G1 : MGraph := applyYYDelta pet_G0 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def pet_G2 : MGraph := applyYYDelta pet_G1 2 1 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def pet_G3 : MGraph := applyYYDelta pet_G2 8 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def pet_G4 : MGraph := applyYYDelta pet_G3 9 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def pet_G5 : MGraph := applyDeltaYY pet_G4 1 3 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def pet_G6 : MGraph := applyDeltaYY pet_G5 1 5 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def pet_G7 : MGraph := applyDeltaYY pet_G6 1 6 7 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def pet_G8 : MGraph := applyDeltaYY pet_G7 3 4 6 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def pet_G9 : MGraph := applyDeltaYY pet_G8 3 5 7 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def pet_G10 : MGraph := applyDeltaYY pet_G9 4 5 7 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def bip12Edges : List (Nat × Nat) :=
  [(1,10),(1,11),(1,12),(3,10),(3,13),(3,14),(4,10),(4,13),(4,15),
   (5,11),(5,14),(5,15),(6,11),(6,12),(6,13),(7,12),(7,14),(7,15)]

def H_bip12 : MGraph :=
  mkSimpleGraphOn pet_G10.verts pet_G10.nodup bip12Edges (by decide) (by decide)

theorem H_bip12_isSimpleCubic : H_bip12.isSimpleCubic := by
  constructor
  · intro u v; unfold H_bip12 mkSimpleGraphOn adjOfEdges; dsimp only; split <;> omega
  · intro u hu
    have hcheck : ∀ k ∈ pet_G10.verts, H_bip12.deg k = 3 := by decide
    exact hcheck u hu

theorem H_bip12_isBipartite : H_bip12.isBipartite := by
  refine ⟨fun v => decide (v ≥ 10), fun u v hpos => ?_⟩
  have ⟨hu, hv⟩ := H_bip12.supported u v hpos
  have hcheck : ∀ a ∈ pet_G10.verts, ∀ b ∈ pet_G10.verts,
      H_bip12.m a b > 0 → decide (a ≥ 10) ≠ decide (b ≥ 10) := by decide
  exact hcheck u hu v hv hpos

theorem H_bip12_noCycle3 : ¬ HasCycle3 H_bip12 := by
  rintro ⟨a, b, c, h1, h2, h3⟩
  have ⟨ha, hb⟩ := H_bip12.supported a b (by omega)
  have ⟨_, hc⟩ := H_bip12.supported b c (by omega)
  have hcheck : ∀ x ∈ pet_G10.verts, ∀ y ∈ pet_G10.verts, ∀ z ∈ pet_G10.verts,
      ¬ (H_bip12.m x y = 1 ∧ H_bip12.m y z = 1 ∧ H_bip12.m z x = 1) := by decide
  exact hcheck a ha b hb c hc ⟨h1, h2, h3⟩

theorem H_bip12_hasCycle4 : HasCycle4 H_bip12 :=
  ⟨1, 11, 6, 12, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem pet_G10_eq_double_H_bip12 : pet_G10 = doubleGraph H_bip12 := by
  have hb0 : ∀ z ∈ pet_G0.verts, z < 16 := fun z hz => by
    have := List.mem_range.mp hz; omega
  have hb1 : ∀ z ∈ pet_G1.verts, z < 16 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb0
  have hb2 : ∀ z ∈ pet_G2.verts, z < 16 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb1
  have hb3 : ∀ z ∈ pet_G3.verts, z < 16 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb2
  have hb4 : ∀ z ∈ pet_G4.verts, z < 16 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb3
  have hb5 : ∀ z ∈ pet_G5.verts, z < 16 := applyDeltaYY_verts_bound _ _ _ _ _ _ _ hb4 (by omega)
  have hb6 : ∀ z ∈ pet_G6.verts, z < 16 := applyDeltaYY_verts_bound _ _ _ _ _ _ _ hb5 (by omega)
  have hb7 : ∀ z ∈ pet_G7.verts, z < 16 := applyDeltaYY_verts_bound _ _ _ _ _ _ _ hb6 (by omega)
  have hb8 : ∀ z ∈ pet_G8.verts, z < 16 := applyDeltaYY_verts_bound _ _ _ _ _ _ _ hb7 (by omega)
  have hb9 : ∀ z ∈ pet_G9.verts, z < 16 := applyDeltaYY_verts_bound _ _ _ _ _ _ _ hb8 (by omega)
  have hb10 : ∀ z ∈ pet_G10.verts, z < 16 := applyDeltaYY_verts_bound _ _ _ _ _ _ _ hb9 (by omega)
  exact MGraph.ext rfl (m_eq_of_lt_bound hb10 hb10 (by decide))

theorem petersen_chain_equiv : DeltaYYEquiv (doubleGraph petersenGraph) (doubleGraph H_bip12) := by
  have hb0 : ∀ z ∈ pet_G0.verts, z < 10 := fun z hz => List.mem_range.mp hz
  have hb1 : ∀ z ∈ pet_G1.verts, z < 10 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb0
  have hb2 : ∀ z ∈ pet_G2.verts, z < 10 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb1
  have hb3 : ∀ z ∈ pet_G3.verts, z < 10 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb2
  have s1 : YYDeltaStep pet_G0 pet_G1 :=
    applyYYDelta_step pet_G0 0 1 4 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb0 (by decide))
  have s2 : YYDeltaStep pet_G1 pet_G2 :=
    applyYYDelta_step pet_G1 2 1 3 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb1 (by decide))
  have s3 : YYDeltaStep pet_G2 pet_G3 :=
    applyYYDelta_step pet_G2 8 3 5 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb2 (by decide))
  have s4 : YYDeltaStep pet_G3 pet_G4 :=
    applyYYDelta_step pet_G3 9 4 6 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb3 (by decide))
  have s5 : DeltaYYStep pet_G4 pet_G5 :=
    applyDeltaYY_step pet_G4 1 3 4 10 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s6 : DeltaYYStep pet_G5 pet_G6 :=
    applyDeltaYY_step pet_G5 1 5 6 11 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s7 : DeltaYYStep pet_G6 pet_G7 :=
    applyDeltaYY_step pet_G6 1 6 7 12 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s8 : DeltaYYStep pet_G7 pet_G8 :=
    applyDeltaYY_step pet_G7 3 4 6 13 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s9 : DeltaYYStep pet_G8 pet_G9 :=
    applyDeltaYY_step pet_G8 3 5 7 14 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s10 : DeltaYYStep pet_G9 pet_G10 :=
    applyDeltaYY_step pet_G9 4 5 7 15 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← pet_G10_eq_double_H_bip12]
  exact .step_yyDelta s1 (.step_yyDelta s2 (.step_yyDelta s3 (.step_yyDelta s4
    (.step_deltaYY s5 (.step_deltaYY s6 (.step_deltaYY s7 (.step_deltaYY s8
      (.step_deltaYY s9 (.step_deltaYY s10 (.refl pet_G10))))))))))

/-- **Theorem C1 (`petersen_equiv_bipartite_12`):**
Girth 6 is the exact sharp threshold for invariance of bipartiteness, vertex count, and girth
among doubled simple cubic graphs: the Petersen graph `P₁₀` (exact girth 5, non-bipartite, `n = 10`)
is `Δ-YY`/`YY-Δ` equivalent (in 10 steps) to a doubled simple cubic graph `2H'` on `12` vertices
that is **bipartite** and has **exact girth 4**. -/
theorem petersen_equiv_bipartite_12 :
    ∃ H' : MGraph,
      petersenGraph.isSimpleCubic ∧
      ¬ petersenGraph.isBipartite ∧
      ¬ HasCycle3 petersenGraph ∧ ¬ HasCycle4 petersenGraph ∧ HasCycle5 petersenGraph ∧
      petersenGraph.verts.length = 10 ∧
      H'.isSimpleCubic ∧
      H'.isBipartite ∧
      ¬ HasCycle3 H' ∧ HasCycle4 H' ∧
      H'.verts.length = 12 ∧
      DeltaYYEquiv (doubleGraph petersenGraph) (doubleGraph H') :=
  ⟨H_bip12, petersen_isSimpleCubic, petersen_not_bipartite,
    petersen_noCycle3, petersen_noCycle4, petersen_hasCycle5, by decide,
    H_bip12_isSimpleCubic, H_bip12_isBipartite,
    H_bip12_noCycle3, H_bip12_hasCycle4, by decide, petersen_chain_equiv⟩


/-! ### Theorem C2: `2 * Wagner` (girth 4, non-bipartite, `n = 8`) `~` `2 * H_M10` (girth 4, bipartite, `n' = 10`) -/

def wagnerEdges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),
   (0,4),(1,5),(2,6),(3,7)]

def H_wagner : MGraph :=
  mkSimpleGraph 8 wagnerEdges (by decide) (by decide)

theorem H_wagner_isSimpleCubic : H_wagner.isSimpleCubic := by
  constructor
  · intro u v; unfold H_wagner mkSimpleGraph adjOfEdges; dsimp only; split <;> omega
  · intro u hu
    simp only [H_wagner, mkSimpleGraph, List.mem_range] at hu
    have hcheck : ∀ k < 8, H_wagner.deg k = 3 := by decide
    exact hcheck u hu

theorem H_wagner_not_bipartite : ¬ H_wagner.isBipartite := by
  rintro ⟨part, hbip⟩
  exact bool_no_odd5 (hbip 0 1 (by decide)) (hbip 1 2 (by decide))
    (hbip 2 3 (by decide)) (hbip 3 4 (by decide)) (hbip 4 0 (by decide))

theorem H_wagner_noCycle3 : ¬ HasCycle3 H_wagner := by
  rintro ⟨a, b, c, h1, h2, h3⟩
  have ha : a < 8 := List.mem_range.mp (H_wagner.supported a b (by omega)).1
  have hb : b < 8 := List.mem_range.mp (H_wagner.supported a b (by omega)).2
  have hc : c < 8 := List.mem_range.mp (H_wagner.supported b c (by omega)).2
  have hcheck : ∀ x < 8, ∀ y < 8, ∀ z < 8,
      ¬ (H_wagner.m x y = 1 ∧ H_wagner.m y z = 1 ∧ H_wagner.m z x = 1) := by decide
  exact hcheck a ha b hb c hc ⟨h1, h2, h3⟩

theorem H_wagner_hasCycle4 : HasCycle4 H_wagner :=
  ⟨0, 1, 5, 4, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- 6-step DeltaYYEquiv chain from `doubleGraph H_wagner` (|V|=8) to `doubleGraph H_M10` (|V|=10):
-- Steps 1-2: YY-Delta on v = 0, 2 -> |V| = 6
-- Steps 3-6: Delta-YY on {1,3,4}->8, {1,6,7}->9, {3,4,7}->10, {3,6,7}->11
def wag_G0 : MGraph := doubleGraph H_wagner
def wag_G1 : MGraph := applyYYDelta wag_G0 0 1 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def wag_G2 : MGraph := applyYYDelta wag_G1 2 1 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def wag_G3 : MGraph := applyDeltaYY wag_G2 1 3 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def wag_G4 : MGraph := applyDeltaYY wag_G3 1 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def wag_G5 : MGraph := applyDeltaYY wag_G4 3 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def wag_G6 : MGraph := applyDeltaYY wag_G5 3 6 7 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def m10Edges : List (Nat × Nat) :=
  [(1,5),(1,8),(1,9),(3,8),(3,10),(3,11),(4,5),(4,8),(4,10),
   (5,6),(6,9),(6,11),(7,9),(7,10),(7,11)]

def H_M10 : MGraph :=
  mkSimpleGraphOn wag_G6.verts wag_G6.nodup m10Edges (by decide) (by decide)

theorem H_M10_isSimpleCubic : H_M10.isSimpleCubic := by
  constructor
  · intro u v; unfold H_M10 mkSimpleGraphOn adjOfEdges; dsimp only; split <;> omega
  · intro u hu
    have hcheck : ∀ k ∈ wag_G6.verts, H_M10.deg k = 3 := by decide
    exact hcheck u hu

theorem H_M10_isBipartite : H_M10.isBipartite := by
  refine ⟨fun v => decide (v = 5 ∨ v ≥ 8), fun u v hpos => ?_⟩
  have ⟨hu, hv⟩ := H_M10.supported u v hpos
  have hcheck : ∀ a ∈ wag_G6.verts, ∀ b ∈ wag_G6.verts,
      H_M10.m a b > 0 → decide (a = 5 ∨ a ≥ 8) ≠ decide (b = 5 ∨ b ≥ 8) := by decide
  exact hcheck u hu v hv hpos

theorem H_M10_noCycle3 : ¬ HasCycle3 H_M10 := by
  rintro ⟨a, b, c, h1, h2, h3⟩
  have ⟨ha, hb⟩ := H_M10.supported a b (by omega)
  have ⟨_, hc⟩ := H_M10.supported b c (by omega)
  have hcheck : ∀ x ∈ wag_G6.verts, ∀ y ∈ wag_G6.verts, ∀ z ∈ wag_G6.verts,
      ¬ (H_M10.m x y = 1 ∧ H_M10.m y z = 1 ∧ H_M10.m z x = 1) := by decide
  exact hcheck a ha b hb c hc ⟨h1, h2, h3⟩

theorem H_M10_hasCycle4 : HasCycle4 H_M10 :=
  ⟨1, 5, 4, 8, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem wag_G6_eq_double_H_M10 : wag_G6 = doubleGraph H_M10 := by
  have hb0 : ∀ z ∈ wag_G0.verts, z < 12 := fun z hz => by
    have := List.mem_range.mp hz; omega
  have hb1 : ∀ z ∈ wag_G1.verts, z < 12 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb0
  have hb2 : ∀ z ∈ wag_G2.verts, z < 12 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb1
  have hb3 : ∀ z ∈ wag_G3.verts, z < 12 := applyDeltaYY_verts_bound _ _ _ _ _ _ _ hb2 (by omega)
  have hb4 : ∀ z ∈ wag_G4.verts, z < 12 := applyDeltaYY_verts_bound _ _ _ _ _ _ _ hb3 (by omega)
  have hb5 : ∀ z ∈ wag_G5.verts, z < 12 := applyDeltaYY_verts_bound _ _ _ _ _ _ _ hb4 (by omega)
  have hb6 : ∀ z ∈ wag_G6.verts, z < 12 := applyDeltaYY_verts_bound _ _ _ _ _ _ _ hb5 (by omega)
  exact MGraph.ext rfl (m_eq_of_lt_bound hb6 hb6 (by decide))

theorem wagner_chain_equiv : DeltaYYEquiv (doubleGraph H_wagner) (doubleGraph H_M10) := by
  have hb0 : ∀ z ∈ wag_G0.verts, z < 8 := fun z hz => List.mem_range.mp hz
  have hb1 : ∀ z ∈ wag_G1.verts, z < 8 := applyYYDelta_verts_bound _ _ _ _ _ _ _ _ _ hb0
  have s1 : YYDeltaStep wag_G0 wag_G1 :=
    applyYYDelta_step wag_G0 0 1 4 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb0 (by decide))
  have s2 : YYDeltaStep wag_G1 wag_G2 :=
    applyYYDelta_step wag_G1 2 1 3 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (yy_other_zero_of_lt hb1 (by decide))
  have s3 : DeltaYYStep wag_G2 wag_G3 :=
    applyDeltaYY_step wag_G2 1 3 4 8 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s4 : DeltaYYStep wag_G3 wag_G4 :=
    applyDeltaYY_step wag_G3 1 6 7 9 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s5 : DeltaYYStep wag_G4 wag_G5 :=
    applyDeltaYY_step wag_G4 3 4 7 10 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s6 : DeltaYYStep wag_G5 wag_G6 :=
    applyDeltaYY_step wag_G5 3 6 7 11 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← wag_G6_eq_double_H_M10]
  exact .step_yyDelta s1 (.step_yyDelta s2
    (.step_deltaYY s3 (.step_deltaYY s4 (.step_deltaYY s5 (.step_deltaYY s6 (.refl wag_G6))))))

/-- **Theorem C2 (`wagner_equiv_bipartite_10`):**
The Wagner graph `M₈` (exact girth 4, non-bipartite, `n = 8`) is `Δ-YY`/`YY-Δ` equivalent
(in 6 steps) to the doubled Möbius ladder `2M₁₀` (exact girth 4, **bipartite**, `n' = 10`). -/
theorem wagner_equiv_bipartite_10 :
    ∃ H' : MGraph,
      H_wagner.isSimpleCubic ∧
      ¬ H_wagner.isBipartite ∧
      ¬ HasCycle3 H_wagner ∧ HasCycle4 H_wagner ∧
      H_wagner.verts.length = 8 ∧
      H'.isSimpleCubic ∧
      H'.isBipartite ∧
      ¬ HasCycle3 H' ∧ HasCycle4 H' ∧
      H'.verts.length = 10 ∧
      DeltaYYEquiv (doubleGraph H_wagner) (doubleGraph H') :=
  ⟨H_M10, H_wagner_isSimpleCubic, H_wagner_not_bipartite,
    H_wagner_noCycle3, H_wagner_hasCycle4, by decide,
    H_M10_isSimpleCubic, H_M10_isBipartite,
    H_M10_noCycle3, H_M10_hasCycle4, by decide, wagner_chain_equiv⟩

end ReduceIt.FeynmanGirth5
