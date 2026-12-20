/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.TorusRep3HighK

/-!
# Complete Toroidal Y-Δ / Δ-Y Classification Theorem & Verified Checker (`OPEN-TORUS-COMPLETE`)

Formalizes the complete representativity-3 toroidal Y-Δ / Δ-Y classification infrastructure
for all concentric-loop counts $k \in \{0, 1, 2\}$ and all cyclic shifts $s \in \mathrm{Fin}\ 3$:

1. **8-Obstruction Toroidal Forbidden Minor Set** (`ToroidalObs`, `HasToroidalForbiddenMinor`):
   Combines the 7-graph Petersen family (`HasP7Minor`) with $K_{5,5} - M$ (`k55mGraph`),
   proving non-reducibility, bidirectional Y-Δ-Y invariance, isomorphism/minor invariance,
   and soundness of the decidable branch-set minor checker `checkToroidalMinorCert` and
   pruned-state checker `checkToroidalPrunedCert`.
2. **Exact $k = 0$ Toroidal Gluing & Soundness** (`glueTorus6_k0`, `glueTorus6All`):
   Defines exact quotient gluing identifying `bot i ~ top (i + s)` for $k = 0$, proves
   minor-monotonicity under `applyOp6` (`glueTorus6_k0_minor_applyOp6`), refinement of
   gluing equivalence under future `Op6` operations, and exact Δ-Y soundness for triangles
   whose 3 vertices lie in 3 distinct gluing classes (`glueTorus6_k0_deltaY_sound`).
3. **$C_3$ / $D_3$ Symmetry & Shift Reduction** (`glueTorus6_shift_sym`):
   Proves exact reflection symmetry `GraphIso (glueTorus6All (refl6Term H) k s)
   (glueTorus6All H k (reflShift k s))`, yielding both $D_3$ invariance at
   `(k=2, s=0)`, `(k=1, s=2)`, `(k=0, s=0)` and exact shift equivalence
   `(2, 2) ↔ (2, 1)`, `(1, 1) ↔ (1, 0)`, `(0, 2) ↔ (0, 1)`.
4. **Formally Verified Minor-Pruned 6-Terminal Automaton Checker** (`checkToroidalAutomaton`,
   `checkToroidalAutomaton_sound`):
   Proves with 0 `sorry`s and standard axioms only that whenever
   `checkToroidalAutomaton k s cert = true`, EVERY 6-strand braid word `ops : List Op6` satisfies
   `IsYDeltaReducible (glueTorus6All (H_top6 ops) k s) ↔ ¬ HasToroidalForbiddenMinor (glueTorus6All (H_top6 ops) k s)`.
-/

set_option autoImplicit false

namespace ReduceIt
namespace TorusRep3Complete

open ActiveGraph
open TorusRep2Complete
open TorusRep3HighK

/-! ### Section 1: 8-Graph Toroidal Obstruction Set & Minor Checker Soundness -/

/-- The 8 toroidal forbidden minors $\mathcal{O}_{\mathbb{T}^2} = \mathcal{P}_7 \cup \{K_{5,5}-M\}$. -/
inductive ToroidalObs where
  | p7 (m : PetersenMember)
  | k55m
  deriving DecidableEq, Repr

/-- A graph `G` contains a toroidal forbidden minor if it contains a $\mathcal{P}_7$ minor
or a $K_{5,5} - M$ minor. -/
def HasToroidalForbiddenMinor (G : ActiveGraph Nat) : Prop :=
  HasP7Minor G ∨ IsMinor k55mGraph G

private theorem nat_fresh : ∀ l : List Nat, ∃ w, w ∉ l :=
  fun l => ⟨freshNat l, freshNat_not_mem l⟩

/-- $K_{5,5} - M$ is not a minor of the empty graph. -/
theorem k55m_not_minor_empty : ¬ IsMinor k55mGraph ActiveGraph.empty := by
  intro hm
  have h1 := isMinor_empty hm
  have h0 : (0 : Nat) ∈ k55mGraph.verts := by simp [k55mGraph]
  rw [h1] at h0
  cases h0

/-- No graph containing $K_{5,5} - M$ as a minor is Y-Δ-Y-reducible. -/
theorem not_reducible_of_k55m_minor {G : ActiveGraph Nat} (hm : IsMinor k55mGraph G) :
    ¬ IsYDeltaReducible G := by
  intro hred
  have h1 := (isMinor_ydeltaReachable_iff_of_bipartite_minDegGe4
    k55m_isBipartite k55m_minDegGe4 hred).mp hm
  exact k55m_not_minor_empty h1

/-- No graph containing a toroidal forbidden minor is Y-Δ-Y-reducible. -/
theorem not_reducible_of_hasToroidalForbiddenMinor {G : ActiveGraph Nat}
    (h : HasToroidalForbiddenMinor G) : ¬ IsYDeltaReducible G := by
  rcases h with hP | hK
  · exact not_reducible_of_hasP7Minor hP
  · exact not_reducible_of_k55m_minor hK

/-- Forward Y-Δ-Y invariance of `HasP7Minor`: if `YDeltaStep G G'` and `HasP7Minor G`,
then `HasP7Minor G'`. -/
theorem hasP7Minor_of_ydeltaStep_fwd {G G' : ActiveGraph Nat}
    (hs : YDeltaStep G G') (hP : HasP7Minor G) : HasP7Minor G' := by
  rcases hP with ⟨m, hm⟩
  rcases isMinor_ydeltaReachable_commute nat_fresh hm (ReflTransGen.single hs) with ⟨H', hr, hm'⟩
  have hclosed : ∀ {A B : ActiveGraph Nat}, YDeltaReachable A B → InPetersenFamily A → InPetersenFamily B := by
    intro A B hAB hA
    induction hAB with
    | refl => exact hA
    | head hst _ ih => exact ih (inPetersenFamily_closed hA hst)
  have hIn : InPetersenFamily H' := hclosed hr ⟨m, ⟨GraphIso.refl _⟩⟩
  rcases hIn with ⟨m', ⟨e⟩⟩
  exact ⟨m', hm'.trans (ReflTransGen.single (MinorStep.iso e))⟩

/-- Bidirectional Y-Δ-Y invariance of `HasP7Minor`. -/
theorem hasP7Minor_ydeltaStep_iff {G G' : ActiveGraph Nat} (hs : YDeltaStep G G') :
    HasP7Minor G ↔ HasP7Minor G' :=
  ⟨hasP7Minor_of_ydeltaStep_fwd hs, hasP7Minor_of_ydeltaStep hs⟩

/-- Bidirectional Y-Δ-Y invariance of `HasToroidalForbiddenMinor` ($\mathcal{P}_7 \cup \{K_{5,5}-M\}$). -/
theorem hasToroidalForbiddenMinor_ydeltaStep_iff {G G' : ActiveGraph Nat} (hs : YDeltaStep G G') :
    HasToroidalForbiddenMinor G ↔ HasToroidalForbiddenMinor G' := by
  unfold HasToroidalForbiddenMinor
  rw [hasP7Minor_ydeltaStep_iff hs, k55m_minor_ydeltaStep_iff hs]

/-- `HasToroidalForbiddenMinor` is invariant under graph isomorphism. -/
theorem hasToroidalForbiddenMinor_of_graphIso {G H : ActiveGraph Nat}
    (e : GraphIso G H) (h : HasToroidalForbiddenMinor H) : HasToroidalForbiddenMinor G := by
  rcases h with hP | hK
  · exact Or.inl (hasP7Minor_of_graphIso e hP)
  · exact Or.inr ((ReflTransGen.single (MinorStep.iso e)).trans hK)

/-- `HasToroidalForbiddenMinor` is upward-closed under the minor relation. -/
theorem hasToroidalForbiddenMinor_of_isMinor {G H : ActiveGraph Nat}
    (hm : IsMinor G H) (h : HasToroidalForbiddenMinor G) : HasToroidalForbiddenMinor H := by
  rcases h with ⟨m, hPm⟩ | hK
  · exact Or.inl ⟨m, hm.trans hPm⟩
  · exact Or.inr (hm.trans hK)

/-- `HasToroidalForbiddenMinor` pulls back across any `YDeltaReachable` chain. -/
theorem hasToroidalForbiddenMinor_of_ydeltaReachable {G G' : ActiveGraph Nat}
    (hr : YDeltaReachable G G') (h : HasToroidalForbiddenMinor G') : HasToroidalForbiddenMinor G := by
  induction hr with
  | refl => exact h
  | head hs _ ih => exact (hasToroidalForbiddenMinor_ydeltaStep_iff hs).mpr (ih h)

/-! #### Decidable Branch-Set Minor Verifier for $K_{5,5} - M$ & $\mathcal{O}_{\mathbb{T}^2}$ -/

/-- The 20 undirected edges of $K_{5,5} - M$ on vertices `0..9`. -/
def k55mEdges : List (Nat × Nat) :=
  [(0, 6), (0, 7), (0, 8), (0, 9),
   (1, 5), (1, 7), (1, 8), (1, 9),
   (2, 5), (2, 6), (2, 8), (2, 9),
   (3, 5), (3, 6), (3, 7), (3, 9),
   (4, 5), (4, 6), (4, 7), (4, 8)]

private theorem mem_erase_nodup_iff {l : List Nat} (hnd : l.Nodup) {x v : Nat} :
    x ∈ l.erase v ↔ x ≠ v ∧ x ∈ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 := List.nodup_cons.mp hnd
    by_cases hav : a = v
    · subst hav
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hx; exact ⟨fun h => h1.1 (h ▸ hx), Or.inr hx⟩
      · rintro ⟨hne, rfl | hx⟩
        · exact False.elim (hne rfl)
        · exact hx
    · have hbeq : ¬ (a == v) = true := by simp [hav]
      simp only [List.erase_cons_tail hbeq, List.mem_cons, ih h1.2]
      constructor
      · rintro (rfl | ⟨hne, hx⟩)
        · exact ⟨hav, Or.inl rfl⟩
        · exact ⟨hne, Or.inr hx⟩
      · rintro ⟨hne, rfl | hx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hx⟩

private theorem delVertex_minor_of_list (G : ActiveGraph Nat) (vs : List Nat) :
    ∃ G' : ActiveGraph Nat, IsMinor G' G ∧
      (∀ x, x ∈ G'.verts ↔ x ∈ G.verts ∧ x ∉ vs) ∧
      (∀ x y, G'.adj x y ↔ G.adj x y ∧ x ∉ vs ∧ y ∉ vs) := by
  induction vs generalizing G with
  | nil =>
    exact ⟨G, .refl, fun _ => by simp, fun _ _ => by simp⟩
  | cons v rest ih =>
    by_cases hv : v ∈ G.verts
    · let G1 := G.deleteVertex v
      have hm1 : IsMinor G1 G := ReflTransGen.single (MinorStep.delVertex G v hv)
      rcases ih G1 with ⟨G', hm', hverts', hadj'⟩
      refine ⟨G', hm1.trans hm', fun x => ?_, fun x y => ?_⟩
      · rw [hverts']
        have h1 : x ∈ G1.verts ↔ x ≠ v ∧ x ∈ G.verts := mem_erase_nodup_iff G.nodup
        rw [h1]; simp only [List.mem_cons, not_or]
        exact ⟨fun ⟨⟨hne, hx⟩, hnr⟩ => ⟨hx, hne, hnr⟩, fun ⟨hx, hne, hnr⟩ => ⟨⟨hne, hx⟩, hnr⟩⟩
      · rw [hadj']
        dsimp only [G1, deleteVertex]
        simp only [List.mem_cons, not_or]
        exact ⟨fun ⟨⟨hxv, hyv, hadj⟩, hxr, hyr⟩ => ⟨hadj, ⟨hxv, hxr⟩, ⟨hyv, hyr⟩⟩,
               fun ⟨hadj, ⟨hxv, hxr⟩, ⟨hyv, hyr⟩⟩ => ⟨⟨hxv, hyv, hadj⟩, hxr, hyr⟩⟩
    · rcases ih G with ⟨G', hm', hverts', hadj'⟩
      refine ⟨G', hm', fun x => ?_, fun x y => ?_⟩
      · rw [hverts']; simp only [List.mem_cons, not_or]
        constructor
        · rintro ⟨hx, hnr⟩; exact ⟨hx, fun hxv => hv (hxv ▸ hx), hnr⟩
        · rintro ⟨hx, _, hnr⟩; exact ⟨hx, hnr⟩
      · rw [hadj']; simp only [List.mem_cons, not_or]
        constructor
        · rintro ⟨hadj, hxr, hyr⟩
          exact ⟨hadj, ⟨fun hxv => hv (hxv ▸ (G.supported hadj).1), hxr⟩,
                       ⟨fun hyv => hv (hyv ▸ (G.supported hadj).2), hyr⟩⟩
        · rintro ⟨hadj, ⟨_, hxr⟩, ⟨_, hyr⟩⟩; exact ⟨hadj, hxr, hyr⟩

private theorem contract_branch_to_head {G : ActiveGraph Nat} (r : Nat) (tail : List Nat)
    (hnd : (r :: tail).Nodup)
    (hconn : IsConnectedOrder G (r :: tail)) :
    ∃ G' : ActiveGraph Nat, IsMinor G' G ∧
      (∀ x, x ∈ G'.verts ↔ x ∈ G.verts ∧ x ∉ tail) ∧
      (∀ x y, x ∈ G'.verts → y ∈ G'.verts → x ≠ y →
        (G'.adj x y ↔
          (G.adj x y ∨
           (x = r ∧ ∃ t ∈ tail, G.adj t y) ∨
           (y = r ∧ ∃ t ∈ tail, G.adj x t)))) := by
  induction tail generalizing G with
  | nil =>
    refine ⟨G, .refl, fun x => by simp, fun x y _ _ _ => by simp⟩
  | cons u rest ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    have hnd_rest := List.nodup_cons.mp hnd_cons.2
    have hru : r ≠ u := fun h => hnd_cons.1 (h ▸ List.mem_cons_self)
    have hrG : r ∈ G.verts := hconn.1 r (by simp)
    have huG : u ∈ G.verts := hconn.1 u (by simp)
    have hadj_ru : G.adj r u := by
      have h0 := hconn.2 0 (by simp)
      rcases h0 with ⟨j, hj, hadj⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hadj
    let G1 := G.contractEdge r u hrG hru
    have hm1 : IsMinor G1 G := ReflTransGen.single (MinorStep.contractEdge G r u hrG hru hadj_ru)
    have hverts1 : ∀ x, x ∈ G1.verts ↔ x ≠ u ∧ x ∈ G.verts := fun _ => mem_erase_nodup_iff G.nodup
    have hnd' : (r :: rest).Nodup := List.nodup_cons.mpr ⟨fun h => hnd_cons.1 (List.mem_cons_of_mem u h), hnd_rest.2⟩
    have hconn' : IsConnectedOrder G1 (r :: rest) := by
      refine ⟨fun v hv => ?_, fun i hi => ?_⟩
      · rw [hverts1]
        rcases List.mem_cons.mp hv with rfl | hvr
        · exact ⟨hru, hrG⟩
        · exact ⟨fun h => hnd_rest.1 (h ▸ hvr), hconn.1 v (by simp [hvr])⟩
      · have hi' : i + 1 < (u :: rest).length := by simp; exact hi
        rcases hconn.2 (i + 1) hi' with ⟨j, hj, hadj⟩
        have hget_i : (u :: rest)[i + 1]'hi' = rest[i]'hi := rfl
        rw [hget_i] at hadj
        have hvi_ne_u : rest[i]'hi ≠ u := fun h => hnd_rest.1 (h ▸ List.getElem_mem hi)
        by_cases hj1 : j = 1
        · subst hj1
          have hget1 : (r :: u :: rest)[1]'(by simp) = u := rfl
          rw [hget1] at hadj
          refine ⟨0, by omega, ?_⟩
          show G1.adj r (rest[i]'hi)
          exact ⟨hru, hvi_ne_u, fun h => hnd_cons.1 (List.mem_cons_of_mem u (h ▸ List.getElem_mem hi)),
            Or.inr (Or.inl ⟨rfl, hadj⟩)⟩
        · by_cases hj0 : j = 0
          · subst hj0
            refine ⟨0, by omega, ?_⟩
            show G1.adj r (rest[i]'hi)
            exact ⟨hru, hvi_ne_u, fun h => hnd_cons.1 (List.mem_cons_of_mem u (h ▸ List.getElem_mem hi)),
              Or.inl hadj⟩
          · have hj2 : 2 ≤ j := by omega
            refine ⟨j - 1, by omega, ?_⟩
            have hgetj : (r :: u :: rest)[j]'(by simp; omega) = (r :: rest)[j - 1]'(by simp; omega) := by
              cases j with
              | zero => omega
              | succ j' =>
                cases j' with
                | zero => omega
                | succ j'' => rfl
            rw [hgetj] at hadj
            have hne_ju : (r :: rest)[j - 1]'(by simp; omega) ≠ u := by
              have hjlt : j - 1 < (r :: rest).length := by simp; omega
              have hmem : (r :: rest)[j - 1]'hjlt ∈ r :: rest := List.getElem_mem hjlt
              rcases List.mem_cons.mp hmem with h | h
              · rw [h]; exact hru
              · exact fun he => hnd_rest.1 (he ▸ h)
            exact ⟨hne_ju, hvi_ne_u, fun he => G.loopless _ (he ▸ hadj), Or.inl hadj⟩
    rcases ih hnd' hconn' with ⟨G', hm', hverts', hadj'⟩
    refine ⟨G', hm1.trans hm', fun x => ?_, fun x y hx hy hxy => ?_⟩
    · rw [hverts', hverts1]; simp only [List.mem_cons, not_or]
      exact ⟨fun ⟨⟨hxu, hxG⟩, hxr⟩ => ⟨hxG, hxu, hxr⟩, fun ⟨hxG, hxu, hxr⟩ => ⟨⟨hxu, hxG⟩, hxr⟩⟩
    · rw [hadj' x y hx hy hxy]
      have hx1 : x ≠ u := by
        have := (hverts' x).mp hx; rw [hverts1] at this; exact this.1.1
      have hy1 : y ≠ u := by
        have := (hverts' y).mp hy; rw [hverts1] at this; exact this.1.1
      dsimp only [G1, contractEdge]
      constructor
      · rintro (⟨_, _, _, hG | ⟨rfl, huy⟩ | ⟨rfl, hux⟩⟩ | ⟨rfl, t, ht, _, _, _, hG | ⟨htr, huy⟩ | ⟨hy_r, htu⟩⟩ | ⟨rfl, t, ht, _, _, _, hG | ⟨hxr, hut⟩ | ⟨htr, hux⟩⟩)
        · exact Or.inl hG
        · exact Or.inr (Or.inl ⟨rfl, u, List.mem_cons_self, huy⟩)
        · exact Or.inr (Or.inr ⟨rfl, u, List.mem_cons_self, G.symm hux⟩)
        · exact Or.inr (Or.inl ⟨rfl, t, List.mem_cons_of_mem u ht, hG⟩)
        · exact Or.inr (Or.inl ⟨rfl, u, List.mem_cons_self, huy⟩)
        · exact False.elim (hxy hy_r.symm)
        · exact Or.inr (Or.inr ⟨rfl, t, List.mem_cons_of_mem u ht, hG⟩)
        · exact False.elim (hxy hxr)
        · exact Or.inr (Or.inr ⟨rfl, u, List.mem_cons_self, G.symm hux⟩)
      · rintro (hG | ⟨rfl, t, ht, hty⟩ | ⟨rfl, t, ht, hxt⟩)
        · exact Or.inl ⟨hx1, hy1, hxy, Or.inl hG⟩
        · rcases List.mem_cons.mp ht with rfl | htr
          · exact Or.inl ⟨hx1, hy1, hxy, Or.inr (Or.inl ⟨rfl, hty⟩)⟩
          · have htu : t ≠ u := fun h => hnd_rest.1 (h ▸ htr)
            have hty_ne : t ≠ y := fun h => G.loopless t (h ▸ hty)
            exact Or.inr (Or.inl ⟨rfl, t, htr, htu, hy1, hty_ne, Or.inl hty⟩)
        · rcases List.mem_cons.mp ht with rfl | htr
          · exact Or.inl ⟨hx1, hy1, hxy, Or.inr (Or.inr ⟨rfl, G.symm hxt⟩)⟩
          · have htu : t ≠ u := fun h => hnd_rest.1 (h ▸ htr)
            have hxt_ne : x ≠ t := fun h => G.loopless x (h ▸ hxt)
            exact Or.inr (Or.inr ⟨rfl, t, htr, hx1, htu, hxt_ne, Or.inl hxt⟩)

private theorem contract_all_branches_aux {G : ActiveGraph Nat} (bs : List (List Nat))
    (hne : ∀ B ∈ bs, B ≠ [])
    (hnd : bs.flatten.Nodup)
    (hconn : ∀ B ∈ bs, IsConnectedOrder G B) :
    ∃ G' : ActiveGraph Nat, IsMinor G' G ∧
      (∀ x, x ∈ G'.verts ↔ x ∈ G.verts ∧ ∀ B ∈ bs, x ∉ B.tail) ∧
      (∀ x y, x ∈ G'.verts → y ∈ G'.verts → x ≠ y →
        (∃ u v, (u = x ∨ ∃ B ∈ bs, B.head! = x ∧ u ∈ B) ∧
                (v = y ∨ ∃ B ∈ bs, B.head! = y ∧ v ∈ B) ∧
                G.adj u v) → G'.adj x y) := by
  induction bs generalizing G with
  | nil =>
    refine ⟨G, .refl, fun _ => by simp, fun x y _ _ _ h => ?_⟩
    rcases h with ⟨u, v, rfl | ⟨_, hB, _⟩, rfl | ⟨_, hB, _⟩, hadj⟩
    · exact hadj
    · cases hB
    · cases hB
    · cases hB
  | cons B rest ih =>
    cases B with
    | nil => exact False.elim (hne [] (by simp) rfl)
    | cons r tail =>
      have hflat : ((r :: tail) ++ rest.flatten).Nodup := by simpa [List.flatten] using hnd
      have hndB : (r :: tail).Nodup := (List.nodup_append.mp hflat).1
      have hndR : rest.flatten.Nodup := (List.nodup_append.mp hflat).2.1
      have hdisj : ∀ x ∈ (r :: tail), ∀ y ∈ rest.flatten, x ≠ y := (List.nodup_append.mp hflat).2.2
      rcases contract_branch_to_head r tail hndB (hconn (r :: tail) (by simp)) with
        ⟨G1, hm1, hverts1, hadj1⟩
      have hconnR : ∀ B' ∈ rest, IsConnectedOrder G1 B' := by
        intro B' hB'
        have hc := hconn B' (List.mem_cons_of_mem _ hB')
        cases B' with
        | nil => exact False.elim (hne [] (List.mem_cons_of_mem _ hB') rfl)
        | cons r' t' =>
          refine ⟨fun v hv => (hverts1 v).mpr ⟨hc.1 v hv, fun hvt =>
            hdisj v (List.mem_cons_of_mem r hvt) v (List.mem_flatten.mpr ⟨r' :: t', hB', hv⟩) rfl⟩,
            fun i hi => ?_⟩
          rcases hc.2 i hi with ⟨j, hj, hadj⟩
          have hmem1 : (r' :: t')[j]'(by simp; omega) ∈ r' :: t' := List.getElem_mem _
          have hmem2 : t'[i]'hi ∈ r' :: t' := List.mem_cons_of_mem r' (List.getElem_mem _)
          have hv1 : (r' :: t')[j]'(by simp; omega) ∈ G1.verts :=
            (hverts1 _).mpr ⟨hc.1 _ hmem1, fun h => hdisj _ (List.mem_cons_of_mem r h) _ (List.mem_flatten.mpr ⟨_, hB', hmem1⟩) rfl⟩
          have hv2 : t'[i]'hi ∈ G1.verts :=
            (hverts1 _).mpr ⟨hc.1 _ hmem2, fun h => hdisj _ (List.mem_cons_of_mem r h) _ (List.mem_flatten.mpr ⟨_, hB', hmem2⟩) rfl⟩
          refine ⟨j, hj, (hadj1 _ _ hv1 hv2 (fun he => G.loopless _ (he ▸ hadj))).mpr (Or.inl hadj)⟩
      rcases ih (fun B' hB' => hne B' (List.mem_cons_of_mem _ hB')) hndR hconnR with
        ⟨G', hm', hverts', hadj'⟩
      have hrG1 : r ∈ G1.verts :=
        (hverts1 r).mpr ⟨(hconn (r :: tail) (by simp)).1 r (by simp), (List.nodup_cons.mp hndB).1⟩
      refine ⟨G', hm1.trans hm', fun x => ?_, fun x y hx hy hxy h => ?_⟩
      · rw [hverts', hverts1]
        simp only [List.mem_cons, forall_eq_or_imp, List.tail_cons]
        exact ⟨fun ⟨⟨hxG, hxt⟩, hxr⟩ => ⟨hxG, hxt, hxr⟩, fun ⟨hxG, hxt, hxr⟩ => ⟨⟨hxG, hxt⟩, hxr⟩⟩
      · rcases h with ⟨u, v, hu, hv, hadjG⟩
        have hlift : ∀ z w, (w = z ∨ ∃ B' ∈ (r :: tail) :: rest, B'.head! = z ∧ w ∈ B') →
            z ∈ G1.verts → w ∈ G.verts →
            ∃ w1, (w1 = z ∨ ∃ B' ∈ rest, B'.head! = z ∧ w1 ∈ B') ∧ w1 ∈ G1.verts ∧
              (w1 = w ∨ (z = r ∧ w1 = r ∧ w ∈ tail)) := by
          intro z w hw hz1 hwG
          rcases hw with hwz | ⟨B', hB', hhead, hwB'⟩
          · exact ⟨w, Or.inl hwz, hwz ▸ hz1, Or.inl rfl⟩
          · rcases List.mem_cons.mp hB' with hBeq | hB'R
            · rw [hBeq] at hhead hwB'
              have hhead' : r = z := by simpa [List.head!] using hhead
              rcases List.mem_cons.mp hwB' with hwr | hwt
              · exact ⟨r, Or.inl hhead', hrG1, Or.inl hwr.symm⟩
              · exact ⟨r, Or.inl hhead', hrG1, Or.inr ⟨hhead'.symm, rfl, hwt⟩⟩
            · have hw1 : w ∈ G1.verts :=
                (hverts1 w).mpr ⟨hwG, fun hwt =>
                  hdisj w (List.mem_cons_of_mem r hwt) w (List.mem_flatten.mpr ⟨B', hB'R, hwB'⟩) rfl⟩
              exact ⟨w, Or.inr ⟨B', hB'R, hhead, hwB'⟩, hw1, Or.inl rfl⟩
        have hx1 : x ∈ G1.verts := ((hverts' x).mp hx).1
        have hy1 : y ∈ G1.verts := ((hverts' y).mp hy).1
        rcases hlift x u hu hx1 (G.supported hadjG).1 with ⟨u1, hu1, hu1G1, hu1_case⟩
        rcases hlift y v hv hy1 (G.supported hadjG).2 with ⟨v1, hv1, hv1G1, hv1_case⟩
        have hu1_ne_v1 : u1 ≠ v1 := by
          intro heq
          rcases hu1_case with hu1_eq | ⟨hxr, hu1r, _⟩ <;> rcases hv1_case with hv1_eq | ⟨hyr, hv1r, _⟩
          · rw [hu1_eq, hv1_eq] at heq; exact G.loopless u (heq ▸ hadjG)
          · have hu1r : u1 = r := heq.trans hv1r
            rcases hu1 with hux | ⟨B', hB', _, huB'⟩
            · exact hxy (hux.symm.trans (hu1r.trans hyr.symm))
            · exact hdisj r (by simp) r (List.mem_flatten.mpr ⟨B', hB', hu1r ▸ huB'⟩) rfl
          · have hv1r : v1 = r := heq.symm.trans hu1r
            rcases hv1 with hvy | ⟨B', hB', _, hvB'⟩
            · exact hxy (hxr.trans (hv1r.symm.trans hvy))
            · exact hdisj r (by simp) r (List.mem_flatten.mpr ⟨B', hB', hv1r ▸ hvB'⟩) rfl
          · exact hxy (hxr.trans hyr.symm)
        have hadjG1 : G1.adj u1 v1 := by
          rw [hadj1 u1 v1 hu1G1 hv1G1 hu1_ne_v1]
          rcases hu1_case with hu1_eq | ⟨_, hu1r, hut⟩ <;> rcases hv1_case with hv1_eq | ⟨_, hv1r, hvt⟩
          · rw [hu1_eq, hv1_eq]; exact Or.inl hadjG
          · rw [hu1_eq, hv1r]; exact Or.inr (Or.inr ⟨rfl, v, hvt, hadjG⟩)
          · rw [hu1r, hv1_eq]; exact Or.inr (Or.inl ⟨rfl, u, hut, hadjG⟩)
          · exact False.elim (hu1_ne_v1 (hu1r.trans hv1r.symm))
        exact hadj' x y hx hy hxy ⟨u1, v1, hu1, hv1, hadjG1⟩

private theorem delExtraEdges_minor (G : ActiveGraph Nat) (H : ActiveGraph Nat)
    (hverts : G.verts = H.verts)
    (hsub : ∀ x y, H.adj x y → G.adj x y)
    (hdecH : ∀ x y, Decidable (H.adj x y)) :
    IsMinor H G := by
  -- Delete all unordered pairs (x, y) in G.verts × G.verts where G.adj x y ∧ ¬ H.adj x y
  let pairs : List (Nat × Nat) :=
    G.verts.flatMap (fun x => G.verts.map (fun y => (x, y)))
  have haux : ∀ (ps : List (Nat × Nat)) (K : ActiveGraph Nat),
      K.verts = H.verts →
      (∀ x y, H.adj x y → K.adj x y) →
      (∀ x y, K.adj x y → ¬ H.adj x y → (x, y) ∈ ps ∨ (y, x) ∈ ps) →
      IsMinor H K := by
    intro ps
    induction ps with
    | nil =>
      intro K hvK hsubK hrem
      have hiso : GraphIso H K :=
        GraphIso.ofSameVerts (fun x => by rw [hvK]) (fun {x y} _ _ =>
          ⟨fun h => hsubK x y h, fun h => by
            by_cases hH : H.adj x y
            · exact hH
            · cases hrem x y h hH with
              | inl h1 => cases h1
              | inr h2 => cases h2⟩)
      exact ReflTransGen.single (MinorStep.iso hiso.symm)
    | cons p rest ih =>
      intro K hvK hsubK hrem
      haveI := hdecH p.1 p.2
      by_cases hdel : K.adj p.1 p.2 ∧ ¬ H.adj p.1 p.2
      · let K1 := K.deleteEdge p.1 p.2
        have hm1 : IsMinor K1 K := ReflTransGen.single (MinorStep.delEdge K p.1 p.2)
        have hsub1 : ∀ x y, H.adj x y → K1.adj x y := by
          intro x y hH
          refine ⟨hsubK x y hH, fun h => ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hdel.2 (h1 ▸ h2 ▸ hH)
          · exact hdel.2 (h1 ▸ h2 ▸ H.symm hH)
        have hrem1 : ∀ x y, K1.adj x y → ¬ H.adj x y → (x, y) ∈ rest ∨ (y, x) ∈ rest := by
          intro x y hK1 hH
          rcases hrem x y hK1.1 hH with h1 | h2
          · rcases List.mem_cons.mp h1 with heq | hr
            · exact False.elim (hK1.2 (Or.inl ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩))
            · exact Or.inl hr
          · rcases List.mem_cons.mp h2 with heq | hr
            · exact False.elim (hK1.2 (Or.inr ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩))
            · exact Or.inr hr
        exact hm1.trans (ih K1 hvK hsub1 hrem1)
      · refine ih K hvK hsubK (fun x y hK hH => ?_)
        rcases hrem x y hK hH with h1 | h2
        · rcases List.mem_cons.mp h1 with heq | hr
          · have h1' : x = p.1 := congrArg Prod.fst heq
            have h2' : y = p.2 := congrArg Prod.snd heq
            subst h1'; subst h2'
            exact False.elim (hdel ⟨hK, hH⟩)
          · exact Or.inl hr
        · rcases List.mem_cons.mp h2 with heq | hr
          · have h1' : y = p.1 := congrArg Prod.fst heq
            have h2' : x = p.2 := congrArg Prod.snd heq
            subst h1'; subst h2'
            exact False.elim (hdel ⟨K.symm hK, fun h => hH (H.symm h)⟩)
          · exact Or.inr hr
  refine haux pairs G hverts hsub (fun x y hG _ => Or.inl ?_)
  dsimp only [pairs]
  rw [List.mem_flatMap]
  exact ⟨x, (G.supported hG).1, List.mem_map.mpr ⟨y, (G.supported hG).2, rfl⟩⟩

private theorem k55mAdj_iff_edges {u v : Nat} :
    k55mAdj u v = true ↔ (u, v) ∈ k55mEdges ∨ (v, u) ∈ k55mEdges := by
  by_cases hu : u < 10 <;> by_cases hv : v < 10
  · have hfin : ∀ (a b : Fin 10), k55mAdj a.val b.val = true ↔
        (a.val, b.val) ∈ k55mEdges ∨ (b.val, a.val) ∈ k55mEdges := by decide
    exact hfin ⟨u, hu⟩ ⟨v, hv⟩
  · simp [k55mAdj, k55mEdges]
    constructor
    · intro h; omega
    · rintro (h | h) <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · simp [k55mAdj, k55mEdges]
    constructor
    · intro h; omega
    · rintro (h | h) <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · simp [k55mAdj, k55mEdges]
    constructor
    · intro h; omega
    · rintro (h | h) <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem fIsConnectedOrder_sound6 {g : FGraph} (hnd : g.verts.Nodup) {B : List Nat}
    (h : fIsConnectedOrder g B = true) : IsConnectedOrder (fToActive6 g hnd) B := by
  cases B with
  | nil => simp [fIsConnectedOrder] at h
  | cons r rest =>
    simp only [fIsConnectedOrder, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
      decide_eq_true_eq, List.mem_range, List.any_eq_true] at h
    refine ⟨fun v hv => h.1 v hv, ?_⟩
    intro i hi
    rcases h.2 i hi with ⟨j, hj, hadj⟩
    refine ⟨j, by omega, ?_⟩
    dsimp only [fToActive6]
    have hjlt : j < (r :: rest).length := by simp; omega
    have h1 : (r :: rest).getD j 0 = (r :: rest)[j]'hjlt := by
      rw [List.getD, List.getElem?_eq_getElem hjlt]; rfl
    have h2 : rest.getD i 0 = rest[i]'hi := by simp [List.getD, hi]
    rw [h1, h2] at hadj
    exact hadj

/-- Decidable verifier for a $K_{5,5} - M$ minor branch-set certificate. -/
def checkK55mMinorCert (g : FGraph) (bs : List (List Nat)) : Bool :=
  bs.length == 10 &&
  bs.all (fun B => !B.isEmpty) &&
  isNodupBool bs.flatten &&
  bs.all (fIsConnectedOrder g) &&
  k55mEdges.all (fun p =>
    (bs.getD p.1 []).any (fun u => (bs.getD p.2 []).any (fun v => fAdj g u v)))

/-- Soundness of `checkK55mMinorCert`: any passing certificate witnesses
`IsMinor k55mGraph (fToActive6 g hnd)`. -/
theorem checkK55mMinorCert_sound (g : FGraph) (hnd : g.verts.Nodup) (bs : List (List Nat))
    (hc : checkK55mMinorCert g bs = true) :
    IsMinor k55mGraph (fToActive6 g hnd) := by
  simp only [checkK55mMinorCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
  have hlen : bs.length = 10 := hc.1.1.1.1
  have hne : ∀ B ∈ bs, B ≠ [] := hc.1.1.1.2
  have hflat : bs.flatten.Nodup := isNodupBool_sound hc.1.1.2
  have hconn : ∀ B ∈ bs, IsConnectedOrder (fToActive6 g hnd) B :=
    fun B hB => fIsConnectedOrder_sound6 hnd (hc.1.2 B hB)
  rcases contract_all_branches_aux bs hne hflat hconn with ⟨G1, hm1, hverts1, hadj1⟩
  let heads := bs.map List.head!
  have hheads_len : heads.length = 10 := by simp [heads, hlen]
  have hhead_mem : ∀ B ∈ bs, B.head! ∈ B := by
    intro B hB
    cases B with
    | nil => exact False.elim (hne [] hB rfl)
    | cons _ _ => simp [List.head!]
  have hhead_in_G1 : ∀ (i : Nat) (hi : i < bs.length), (bs[i]'hi).head! ∈ G1.verts := by
    intro i hi
    rw [hverts1]
    refine ⟨?_, ?_⟩
    · have hc := hconn (bs[i]'hi) (List.getElem_mem hi)
      cases hbsi : bs[i]'hi with
      | nil => exact False.elim (hne [] (hbsi ▸ List.getElem_mem hi) rfl)
      | cons r t =>
        rw [hbsi] at hc
        exact hc.1 r (by simp)
    · intro B' hB' hmem_tail
      have hnot_tail : ∀ (l : List (List Nat)), l.flatten.Nodup →
          ∀ B1 ∈ l, ∀ B2 ∈ l, B1 ≠ [] → B1.head! ∉ B2.tail := by
        intro l
        induction l with
        | nil => intro _ _ h; cases h
        | cons A rest ihl =>
          intro hndl B1 hB1 B2 hB2 hne1
          have hfl : (A ++ rest.flatten).Nodup := by simpa [List.flatten] using hndl
          rcases List.mem_cons.mp hB1 with h1eq | hB1' <;> rcases List.mem_cons.mp hB2 with h2eq | hB2'
          · rw [h1eq, h2eq]; rw [h1eq] at hne1
            cases A with
            | nil => exact False.elim (hne1 rfl)
            | cons a t => exact (List.nodup_cons.mp (List.nodup_append.mp hfl).1).1
          · rw [h1eq]; rw [h1eq] at hne1; intro ht
            have h1 : A.head! ∈ A := by
              cases A with | nil => exact False.elim (hne1 rfl) | cons a t => simp [List.head!]
            have h2 : A.head! ∈ B2 := by cases B2 with | nil => cases ht | cons _ _ => exact List.mem_cons_of_mem _ ht
            exact (List.nodup_append.mp hfl).2.2 _ h1 _ (List.mem_flatten.mpr ⟨B2, hB2', h2⟩) rfl
          · rw [h2eq]; intro ht
            have h1 : B1.head! ∈ B1 := by
              cases B1 with | nil => exact False.elim (hne1 rfl) | cons a t => simp [List.head!]
            have h2 : B1.head! ∈ A := by cases A with | nil => cases ht | cons _ _ => exact List.mem_cons_of_mem _ ht
            exact (List.nodup_append.mp hfl).2.2 _ h2 _ (List.mem_flatten.mpr ⟨B1, hB1', h1⟩) rfl
          · exact ihl (List.nodup_append.mp hfl).2.1 B1 hB1' B2 hB2' hne1
      exact hnot_tail bs hflat _ (List.getElem_mem hi) B' hB' (hne _ (List.getElem_mem hi)) hmem_tail
  let delVs := G1.verts.filter (fun x => !heads.contains x)
  rcases delVertex_minor_of_list G1 delVs with ⟨G2, hm2, hverts2, hadj2⟩
  have hverts2_iff : ∀ x, x ∈ G2.verts ↔ x ∈ heads := by
    intro x
    rw [hverts2]
    simp only [delVs, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    constructor
    · rintro ⟨hx1, hnot⟩
      by_cases hxh : x ∈ heads
      · exact hxh
      · exact False.elim (hnot ⟨hx1, hxh⟩)
    · intro hxh
      rcases List.mem_map.mp hxh with ⟨B, hB, rfl⟩
      rcases List.mem_iff_getElem.mp hB with ⟨i, hi, rfl⟩
      exact ⟨hhead_in_G1 i hi, fun h => h.2 hxh⟩
  have hidxOf_getElem : ∀ (l : List Nat), l.Nodup → ∀ (i : Nat) (hi : i < l.length),
      l.idxOf (l[i]'hi) = i := by
    intro l
    induction l with
    | nil => intro _ _ hi; cases hi
    | cons a t ih =>
      intro hndl i hi
      have h1 := List.nodup_cons.mp hndl
      cases i with
      | zero => simp [List.idxOf_cons_self]
      | succ i' =>
        have hi' : i' < t.length := by simpa using hi
        have hne : a ≠ t[i']'hi' := fun h => h1.1 (h ▸ List.getElem_mem hi')
        have hbeq : (a == t[i']'hi') = false := by simp [hne]
        simp only [List.getElem_cons_succ, List.idxOf_cons, hbeq, cond_false]
        exact congrArg Nat.succ (ih h1.2 i' hi')
  have hgetElem_idxOf : ∀ (l : List Nat) (x : Nat) (hx : x ∈ l),
      l[l.idxOf x]'(List.idxOf_lt_length_of_mem hx) = x := by
    intro l
    induction l with
    | nil => intro _ hx; cases hx
    | cons a t ih =>
      intro x hx
      by_cases hxa : a = x
      · subst hxa
        simp only [List.idxOf_cons_self, List.getElem_cons_zero]
      · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (fun h => hxa h.symm)
        have hbeq : (a == x) = false := by simp [hxa]
        simp only [List.idxOf_cons, hbeq, cond_false, List.getElem_cons_succ]
        exact ih x hxt
  have hheads_nd : heads.Nodup := by
    have haux : ∀ (l : List (List Nat)), l.flatten.Nodup → (∀ B ∈ l, B ≠ []) → (l.map List.head!).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons A rest ihl =>
        intro hndl hnel
        have hfl : (A ++ rest.flatten).Nodup := by simpa [List.flatten] using hndl
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ihl (List.nodup_append.mp hfl).2.1 (fun B hB => hnel B (List.mem_cons_of_mem _ hB))⟩
        rcases List.mem_map.mp hm with ⟨B, hB, hAB⟩
        have h1 : A.head! ∈ A := by
          cases A with | nil => exact False.elim (hnel [] (by simp) rfl) | cons _ _ => simp [List.head!]
        have h2 : B.head! ∈ B := by
          cases B with | nil => exact False.elim (hnel [] (List.mem_cons_of_mem _ hB) rfl) | cons _ _ => simp [List.head!]
        exact (List.nodup_append.mp hfl).2.2 _ h1 _ (List.mem_flatten.mpr ⟨B, hB, h2⟩) hAB.symm
    exact haux bs hflat hne
  -- Build H2 isomorphic to k55mGraph on G2.verts via `i ↦ heads[i]`
  let toH (i : Nat) : Nat := heads.getD i 0
  let invH (x : Nat) : Nat := heads.idxOf x
  let H2 : ActiveGraph Nat := {
    verts := G2.verts
    nodup := G2.nodup
    adj x y := x ∈ heads ∧ y ∈ heads ∧ k55mAdj (invH x) (invH y) = true
    symm := fun ⟨hx, hy, h⟩ => ⟨hy, hx, k55mGraph.symm h⟩
    loopless := fun x ⟨_, _, h⟩ => k55mGraph.loopless (invH x) h
    supported := fun {x y} ⟨hx, hy, _⟩ => ⟨(hverts2_iff x).mpr hx, (hverts2_iff y).mpr hy⟩
  }
  have hiso : GraphIso k55mGraph H2 := {
    toFun := toH
    invFun := invH
    left_inv := fun {i} hi => by
      have hilt : i < heads.length := by simp [k55mGraph] at hi; omega
      have hget : toH i = heads[i]'hilt := by simp [toH, List.getD, hilt]
      rw [hget]
      exact hidxOf_getElem heads hheads_nd i hilt
    right_inv := fun {x} hx => by
      have hxh : x ∈ heads := (hverts2_iff x).mp hx
      have hilt : invH x < heads.length := List.idxOf_lt_length_of_mem hxh
      have hget : toH (invH x) = heads[invH x]'hilt := by simp [toH, List.getD, hilt]
      rw [hget]
      exact hgetElem_idxOf heads x hxh
    map_mem := fun {i} hi => by
      have hilt : i < heads.length := by simp [k55mGraph] at hi; omega
      rw [hverts2_iff]
      have hget : toH i = heads[i]'hilt := by simp [toH, List.getD, hilt]
      rw [hget]; exact List.getElem_mem hilt
    inv_mem := fun {x} hx => by
      have hxh : x ∈ heads := (hverts2_iff x).mp hx
      have hilt : invH x < heads.length := List.idxOf_lt_length_of_mem hxh
      simp [k55mGraph]; omega
    map_adj := fun {i j} hi hj => by
      have hilt : i < heads.length := by simp [k55mGraph] at hi; omega
      have hjlt : j < heads.length := by simp [k55mGraph] at hj; omega
      have hgi : toH i = heads[i]'hilt := by simp [toH, List.getD, hilt]
      have hgj : toH j = heads[j]'hjlt := by simp [toH, List.getD, hjlt]
      have hli : invH (toH i) = i := by rw [hgi]; exact hidxOf_getElem heads hheads_nd i hilt
      have hlj : invH (toH j) = j := by rw [hgj]; exact hidxOf_getElem heads hheads_nd j hjlt
      dsimp only [k55mGraph, H2]
      rw [hli, hlj]
      constructor
      · intro h; exact ⟨hgi ▸ List.getElem_mem hilt, hgj ▸ List.getElem_mem hjlt, h⟩
      · intro h; exact h.2.2
  }
  have hsub : ∀ x y, H2.adj x y → G2.adj x y := by
    intro x y ⟨hx, hy, hadjK⟩
    rw [hadj2]
    have hxlt : invH x < bs.length := by have := List.idxOf_lt_length_of_mem hx; simpa [heads] using this
    have hylt : invH y < bs.length := by have := List.idxOf_lt_length_of_mem hy; simpa [heads] using this
    have hxeq : x = (bs[invH x]'hxlt).head! := by
      have := hgetElem_idxOf heads x hx
      simpa [heads, invH] using this.symm
    have hyeq : y = (bs[invH y]'hylt).head! := by
      have := hgetElem_idxOf heads y hy
      simpa [heads, invH] using this.symm
    have hxy : x ≠ y := fun h => k55mGraph.loopless (invH x) (h ▸ hadjK)
    have hedge_G1 : G1.adj x y := by
      apply hadj1 x y (hxeq ▸ hhead_in_G1 _ hxlt) (hyeq ▸ hhead_in_G1 _ hylt) hxy
      rcases k55mAdj_iff_edges.mp hadjK with hmem | hmem
      · have h2 := hc.2 (invH x, invH y) hmem
        simp only [List.any_eq_true] at h2
        rw [show bs.getD (invH x) [] = bs[invH x]'hxlt by simp [List.getD, hxlt],
            show bs.getD (invH y) [] = bs[invH y]'hylt by simp [List.getD, hylt]] at h2
        rcases h2 with ⟨u, hu, v, hv, hfadj⟩
        exact ⟨u, v, Or.inr ⟨bs[invH x]'hxlt, List.getElem_mem hxlt, hxeq.symm, hu⟩,
                     Or.inr ⟨bs[invH y]'hylt, List.getElem_mem hylt, hyeq.symm, hv⟩, hfadj⟩
      · have h2 := hc.2 (invH y, invH x) hmem
        simp only [List.any_eq_true] at h2
        rw [show bs.getD (invH y) [] = bs[invH y]'hylt by simp [List.getD, hylt],
            show bs.getD (invH x) [] = bs[invH x]'hxlt by simp [List.getD, hxlt]] at h2
        rcases h2 with ⟨v, hv, u, hu, hfadj⟩
        exact ⟨u, v, Or.inr ⟨bs[invH x]'hxlt, List.getElem_mem hxlt, hxeq.symm, hu⟩,
                     Or.inr ⟨bs[invH y]'hylt, List.getElem_mem hylt, hyeq.symm, hv⟩,
                     (fToActive6 g hnd).symm hfadj⟩
    refine ⟨hedge_G1, ?_, ?_⟩
    · simp [delVs, hx]
    · simp [delVs, hy]
  have hmH2 : IsMinor H2 G2 := by
    haveI : ∀ x y, Decidable (H2.adj x y) := fun x y => by dsimp only [H2]; infer_instance
    exact delExtraEdges_minor G2 H2 rfl hsub (fun _ _ => inferInstance)
  exact (hm1.trans hm2).trans (hmH2.trans (ReflTransGen.single (MinorStep.iso hiso.symm)))

/-- Decidable verifier for any of the 8 toroidal forbidden minors $\mathcal{O}_{\mathbb{T}^2}$. -/
def checkToroidalMinorCert (g : FGraph) (obs : ToroidalObs) (bs : List (List Nat)) : Bool :=
  match obs with
  | .p7 m => checkMinorCert g m bs
  | .k55m => checkK55mMinorCert g bs

/-- Soundness of `checkToroidalMinorCert`. -/
theorem checkToroidalMinorCert_sound (g : FGraph) (hnd : g.verts.Nodup) (obs : ToroidalObs)
    (bs : List (List Nat)) (hc : checkToroidalMinorCert g obs bs = true) :
    HasToroidalForbiddenMinor (fToActive6 g hnd) := by
  cases obs with
  | p7 m => exact Or.inl ⟨m, checkMinorCert6_sound g hnd m bs hc⟩
  | k55m => exact Or.inr (checkK55mMinorCert_sound g hnd bs hc)

/-- Decidable verifier for a pruned-state certificate: SP/Y-Δ-Y moves followed by an
$\mathcal{O}_{\mathbb{T}^2}$ minor branch-set certificate. -/
def checkToroidalPrunedCert (g : FGraph) (moves : List AtomicMove) (obs : ToroidalObs)
    (bs : List (List Nat)) : Bool :=
  match moves with
  | [] => checkToroidalMinorCert g obs bs
  | mv :: rest =>
    match stepFGraph6 g mv with
    | some g' => checkToroidalPrunedCert g' rest obs bs
    | none => false

private def iso_fDelVertex' (g : FGraph) (v : Nat) (hnd : g.verts.Nodup) :
    GraphIso ((fToActive6 g hnd).deleteVertex v) (fToActive6 (fDelVertex g v) (hnd.erase v)) := by
  refine GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => ?_)
  have hx' := (mem_erase_nodup_iff hnd).mp hx
  have hy' := (mem_erase_nodup_iff hnd).mp hy
  dsimp only [deleteVertex, fToActive6, fDelVertex, fAdj]
  simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true, List.mem_filter, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hxv, hyv, ⟨⟨⟨hxy, _⟩, _⟩, p, hp, hm⟩⟩
    refine ⟨⟨⟨hxy, hx⟩, hy⟩, p, ⟨hp, ?_, ?_⟩, hm⟩
    · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · rintro ⟨⟨⟨hxy, _⟩, _⟩, p, ⟨hp, _, _⟩, hm⟩
    exact ⟨hx'.1, hy'.1, ⟨⟨⟨hxy, hx'.2⟩, hy'.2⟩, p, hp, hm⟩⟩

private def iso_fDelConnect' (g : FGraph) (v : Nat) (S : List Nat) (hnd : g.verts.Nodup)
    (hsub : ∀ u ∈ S, u ∈ g.verts.erase v) :
    GraphIso ((fToActive6 g hnd).deleteVertexAndConnect v S hsub)
      (fToActive6 (fDelConnect g v S) (hnd.erase v)) := by
  refine GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => ?_)
  have hx' := (mem_erase_nodup_iff hnd).mp hx
  have hy' := (mem_erase_nodup_iff hnd).mp hy
  dsimp only [deleteVertexAndConnect, fToActive6, fDelConnect, fAdj, fDelVertex]
  simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (⟨hxv, hyv, ⟨⟨⟨hxy, _⟩, _⟩, p, hp, hm⟩⟩ | ⟨hxy, hxS, hyS⟩)
    · refine ⟨⟨⟨hxy, hx⟩, hy⟩, p, Or.inl ⟨hp, ?_, ?_⟩, hm⟩
      · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · exact ⟨⟨⟨hxy, hx⟩, hy⟩, (x, y), Or.inr ⟨x, hxS, y, hyS, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨⟨hxy, _⟩, _⟩, p, ⟨hp, _, _⟩ | ⟨a, haS, b, hbS, rfl⟩, hm⟩
    · exact Or.inl ⟨hx'.1, hy'.1, ⟨⟨⟨hxy, hx'.2⟩, hy'.2⟩, p, hp, hm⟩⟩
    · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hxy, haS, hbS⟩
      · exact Or.inr ⟨hxy, hbS, haS⟩

private def iso_fDeltaWye6' (g : FGraph) (w a b c : Nat) (hnd : g.verts.Nodup)
    (hw : w ∉ g.verts) (ha : a ∈ g.verts) (hb : b ∈ g.verts) (hc : c ∈ g.verts) :
    GraphIso (GraphIso.deltaWyeGraph (fToActive6 g hnd) w a b c hw ha hb hc)
      (fToActive6 (fDeltaWye6 g w a b c) (List.nodup_cons.mpr ⟨hw, hnd⟩)) := by
  refine GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => ?_)
  have hx' : x = w ∨ x ∈ g.verts := List.mem_cons.mp hx
  have hy' : y = w ∨ y ∈ g.verts := List.mem_cons.mp hy
  dsimp only [GraphIso.deltaWyeGraph, fToActive6, fDeltaWye6, fAdj]
  simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true, List.mem_cons, List.mem_filter, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.not_mem_nil, or_false]
  constructor
  · rintro (⟨hxw, hyS⟩ | ⟨hyw, hxS⟩ | ⟨⟨⟨⟨hxy, hxG⟩, hyG⟩, p, hp, hm⟩, hnt⟩)
    · have hne : x ≠ y := by
        rw [hxw]; rcases hyS with rfl | rfl | rfl <;> exact fun h => hw (h ▸ ‹_›)
      refine ⟨⟨⟨hne, hx'⟩, hy'⟩, (w, y), ?_, Or.inl ⟨hxw.symm, rfl⟩⟩
      rcases hyS with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hne : x ≠ y := by
        rw [hyw]; rcases hxS with rfl | rfl | rfl <;> exact fun h => hw (h.symm ▸ ‹_›)
      refine ⟨⟨⟨hne, hx'⟩, hy'⟩, (w, x), ?_, Or.inr ⟨hyw.symm, rfl⟩⟩
      rcases hxS with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hxw : x ≠ w := fun h => hw (h ▸ hxG)
      have hyw : y ≠ w := fun h => hw (h ▸ hyG)
      refine ⟨⟨⟨hxy, hx'⟩, hy'⟩, p, Or.inr (Or.inr (Or.inr ⟨hp, ⟨?_, ?_⟩, ?_⟩)), hm⟩
      · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        have hnt' : ¬ ((x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c)) := hnt
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases h1 : p.1 = a ∨ p.1 = b ∨ p.1 = c
          · exact Or.inr (fun h2 => hnt' ⟨h1, by simpa using h2⟩)
          · exact Or.inl (by simpa using h1)
        · by_cases h1 : p.1 = a ∨ p.1 = b ∨ p.1 = c
          · exact Or.inr (fun h2 => hnt' ⟨by simpa using h2, h1⟩)
          · exact Or.inl (by simpa using h1)
  · rintro ⟨⟨⟨hxy, _⟩, _⟩, p, hp, hm⟩
    rcases hp with rfl | rfl | rfl | ⟨hp, ⟨hp1w, hp2w⟩, hnf⟩
    · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
    · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
    · right; right
      have hxw : x ≠ w := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hyw : y ≠ w := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hxG : x ∈ g.verts := hx'.resolve_left hxw
      have hyG : y ∈ g.verts := hy'.resolve_left hyw
      refine ⟨⟨⟨⟨hxy, hxG⟩, hyG⟩, p, hp, hm⟩, ?_⟩
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnf
      rintro ⟨h1, h2⟩
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnf.elim (fun h => h (by simpa using h1)) (fun h => h (by simpa using h2))
      · exact hnf.elim (fun h => h (by simpa using h2)) (fun h => h (by simpa using h1))

private theorem stepFGraph6_sound' {g g' : FGraph} {mv : AtomicMove}
    (hnd : g.verts.Nodup) (hst : stepFGraph6 g mv = some g') :
    ∃ (hnd' : g'.verts.Nodup) (Gmid : ActiveGraph Nat),
      YDeltaStep (fToActive6 g hnd) Gmid ∧ Nonempty (GraphIso Gmid (fToActive6 g' hnd')) := by
  cases mv with
  | sp0 v =>
    dsimp only [stepFGraph6] at hst
    split at hst
    · rename_i h; cases hst
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
      exact ⟨hnd.erase v, _, YDeltaStep.isolated (fToActive6 g hnd) v h.1 (fHasExactNbrs6_sound hnd h.2),
        ⟨iso_fDelVertex' g v hnd⟩⟩
    · cases hst
  | sp1 v x =>
    dsimp only [stepFGraph6] at hst
    split at hst
    · rename_i h; cases hst
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
      exact ⟨hnd.erase v, _, YDeltaStep.deadEnd (fToActive6 g hnd) v x h.1 (fHasExactNbrs6_sound hnd h.2),
        ⟨iso_fDelVertex' g v hnd⟩⟩
    · cases hst
  | sp2 v x y =>
    dsimp only [stepFGraph6] at hst
    split at hst
    · rename_i h; cases hst
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h
      exact ⟨hnd.erase v, _, YDeltaStep.series (fToActive6 g hnd) v x y h.1.1 h.1.2 (fHasExactNbrs6_sound hnd h.2),
        ⟨iso_fDelConnect' g v [x, y] hnd _⟩⟩
    · cases hst
  | y2d v x y z =>
    dsimp only [stepFGraph6] at hst
    split at hst
    · rename_i h; cases hst
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h
      exact ⟨hnd.erase v, _, YDeltaStep.wyeDelta (fToActive6 g hnd) v x y z h.1.1.1.1
        h.1.1.1.2 h.1.1.2 h.1.2 (fHasExactNbrs6_sound hnd h.2),
        ⟨iso_fDelConnect' g v [x, y, z] hnd _⟩⟩
    · cases hst
  | d2y w x y z =>
    dsimp only [stepFGraph6] at hst
    split at hst
    · rename_i h; cases hst
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, decide_eq_true_eq] at h
      have hw : w ∉ g.verts := h.1.1.1.1.1.1
      have hx : x ∈ g.verts := h.1.1.1.1.1.2
      have hy : y ∈ g.verts := h.1.1.1.1.2
      have hz : z ∈ g.verts := h.1.1.1.2
      exact ⟨List.nodup_cons.mpr ⟨hw, hnd⟩, _,
        YDeltaStep.deltaWye (fToActive6 g hnd)
          (GraphIso.deltaWyeGraph (fToActive6 g hnd) w x y z hw hx hy hz)
          w x y z hw hx hy hz h.1.1.2 h.1.2 h.2 rfl (fun _ _ => Iff.rfl),
        ⟨iso_fDeltaWye6' g w x y z hnd hw hx hy hz⟩⟩
    · cases hst

/-- Soundness of `checkToroidalPrunedCert`. -/
theorem checkToroidalPrunedCert_sound (g : FGraph) (moves : List AtomicMove) (obs : ToroidalObs)
    (bs : List (List Nat)) (hnd : g.verts.Nodup)
    (hc : checkToroidalPrunedCert g moves obs bs = true) :
    HasToroidalForbiddenMinor (fToActive6 g hnd) := by
  induction moves generalizing g with
  | nil => exact checkToroidalMinorCert_sound g hnd obs bs hc
  | cons mv rest ih =>
    dsimp only [checkToroidalPrunedCert] at hc
    cases hst : stepFGraph6 g mv with
    | none => rw [hst] at hc; cases hc
    | some g' =>
      rw [hst] at hc
      rcases stepFGraph6_sound' hnd hst with ⟨hnd', Gmid, hstep, ⟨e⟩⟩
      have hM' := ih g' hnd' hc
      exact (hasToroidalForbiddenMinor_ydeltaStep_iff hstep).mpr
        (hasToroidalForbiddenMinor_of_graphIso e hM')

/-! ### Section 2: Exact $k = 0$ Toroidal Gluing, Unified `glueTorus6All`, & Soundness -/

/-- Parallel-edge Y-Δ-Y transfer lemma: if `G1` steps to `G1'`, `G1'` is a minor of `G2`,
and `G2` steps back to `G1` (up to isomorphism), then both `IsYDeltaReducible` and
`HasToroidalForbiddenMinor` pull back from `G2` to `G1`. This handles Δ → Y in both
$k = 0$ (quotient parallel edges) and $k = 1$ ($H_{\text{bot}}(1, s)$ parallel edges). -/
theorem ydelta_parallel_transfer {G1 G1' G2 G2' : ActiveGraph Nat}
    (h1 : YDeltaStep G1 G1') (hm : IsMinor G1' G2)
    (h2 : YDeltaStep G2 G2') (e2 : GraphIso G2' G1) :
    (IsYDeltaReducible G2 → IsYDeltaReducible G1) ∧
    (HasToroidalForbiddenMinor G2 → HasToroidalForbiddenMinor G1) := by
  refine ⟨fun hred2 => ReflTransGen.head h1 (isYDeltaReducible_of_isMinor nat_fresh hm hred2),
          fun hM2 => hasToroidalForbiddenMinor_of_graphIso e2.symm
            ((hasToroidalForbiddenMinor_ydeltaStep_iff h2).mp hM2)⟩

/-- Helper: spanning subgraph `H` of `G` (same vertices, `H.adj → G.adj`) is a minor of `G`. -/
private theorem isMinor_of_spanning_subgraph {G H : ActiveGraph Nat}
    (hverts : G.verts = H.verts) (hsub : ∀ x y, H.adj x y → G.adj x y) :
    IsMinor H G :=
  delExtraEdges_minor G H hverts hsub (fun _ _ => Classical.propDecidable _)

/-- One elementary identification step for $k = 0$ gluing: `bot i ~ top (i + s)`. -/
def k0Step (H : SixTermGraph) (s : Fin 3) (x y : Nat) : Prop :=
  ∃ i : Fin 3,
    (x = H.bot i ∧ y = H.top (fin3Add i s)) ∨
    (y = H.bot i ∧ x = H.top (fin3Add i s))

/-- The $k = 0$ gluing equivalence relation on `Nat`: reflexive-transitive closure of `k0Step`. -/
abbrev k0Eqv (H : SixTermGraph) (s : Fin 3) : Nat → Nat → Prop :=
  ReflTransGen (k0Step H s)

theorem k0Step_symm {H : SixTermGraph} {s : Fin 3} {x y : Nat}
    (h : k0Step H s x y) : k0Step H s y x := by
  rcases h with ⟨i, h1 | h2⟩
  · exact ⟨i, Or.inr h1⟩
  · exact ⟨i, Or.inl h2⟩

theorem k0Eqv_symm {H : SixTermGraph} {s : Fin 3} {x y : Nat}
    (h : k0Eqv H s x y) : k0Eqv H s y x := by
  induction h with
  | refl => exact .refl
  | head hst _ ih => exact ih.trans (ReflTransGen.single (k0Step_symm hst))

theorem k0Eqv_of_nonTerm6 {H : SixTermGraph} {s : Fin 3} {v x : Nat}
    (hnt : IsNonTerm6 H v) (h : k0Eqv H s v x) : x = v := by
  cases h with
  | refl => rfl
  | head hst _ =>
    rcases hst with ⟨i, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    · exact False.elim (hnt.2 i rfl)
    · exact False.elim (hnt.1 (fin3Add i s) rfl)

/-- Simple deduplication on `List Nat`. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | a :: t => if t.contains a then dedupNat t else a :: dedupNat t

theorem mem_dedupNat {l : List Nat} {x : Nat} : x ∈ dedupNat l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupNat]
  | cons a t ih =>
    dsimp only [dedupNat]
    split
    · rename_i h
      simp only [List.contains_eq_mem, decide_eq_true_eq] at h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h1 => h1.elim (fun heq => heq ▸ h) id⟩
    · simp only [List.mem_cons, ih]

theorem dedupNat_nodup (l : List Nat) : (dedupNat l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    dsimp only [dedupNat]
    split
    · exact ih
    · rename_i h
      simp only [List.contains_eq_mem, decide_eq_true_eq] at h
      exact List.nodup_cons.mpr ⟨fun hm => h (mem_dedupNat.mp hm), ih⟩

/-- Immediate `k0Step` neighbors of `x` given the 3 pairs `(b0, t0), (b1, t1), (b2, t2)`. -/
def k0Nbrs (b0 b1 b2 t0 t1 t2 x : Nat) : List Nat :=
  (if x == b0 then [t0] else []) ++ (if x == t0 then [b0] else []) ++
  (if x == b1 then [t1] else []) ++ (if x == t1 then [b1] else []) ++
  (if x == b2 then [t2] else []) ++ (if x == t2 then [b2] else [])

/-- Vertices reachable in at most `n` `k0Step`s from `x`. -/
def k0Reach (b0 b1 b2 t0 t1 t2 : Nat) : Nat → Nat → List Nat
  | 0, x => [x]
  | n + 1, x =>
    let S := k0Reach b0 b1 b2 t0 t1 t2 n x
    dedupNat (S ++ S.flatMap (k0Nbrs b0 b1 b2 t0 t1 t2))

/-- Computable decidable test for `k0Eqv H s x y` (exact at depth 7 since ≤ 7 vertices in closure). -/
def k0EqvBool (H : SixTermGraph) (s : Fin 3) (x y : Nat) : Bool :=
  (k0Reach
    (H.bot ⟨0, by decide⟩) (H.bot ⟨1, by decide⟩) (H.bot ⟨2, by decide⟩)
    (H.top (fin3Add ⟨0, by decide⟩ s)) (H.top (fin3Add ⟨1, by decide⟩ s)) (H.top (fin3Add ⟨2, by decide⟩ s))
    7 x).contains y

private theorem mem_k0Nbrs_iff (H : SixTermGraph) (s : Fin 3) (x y : Nat) :
    y ∈ k0Nbrs
      (H.bot ⟨0, by decide⟩) (H.bot ⟨1, by decide⟩) (H.bot ⟨2, by decide⟩)
      (H.top (fin3Add ⟨0, by decide⟩ s)) (H.top (fin3Add ⟨1, by decide⟩ s)) (H.top (fin3Add ⟨2, by decide⟩ s))
      x ↔ k0Step H s x y := by
  unfold k0Nbrs k0Step
  simp only [List.mem_append]
  have hite : ∀ (a b : Nat), y ∈ (if x == a then [b] else []) ↔ x = a ∧ y = b := by
    intro a b
    by_cases h : x = a
    · subst h; simp
    · have hf : (x == a) = false := by simp [h]
      simp [hf, h]
  simp only [hite]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact ⟨⟨0, by decide⟩, Or.inl h⟩
    · exact ⟨⟨0, by decide⟩, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨⟨1, by decide⟩, Or.inl h⟩
    · exact ⟨⟨1, by decide⟩, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨⟨2, by decide⟩, Or.inl h⟩
    · exact ⟨⟨2, by decide⟩, Or.inr ⟨h.2, h.1⟩⟩
  · rintro ⟨⟨iv, hiv⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩)))
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr ⟨rfl, rfl⟩

private theorem mem_k0Reach_sound (H : SixTermGraph) (s : Fin 3) (n x y : Nat)
    (h : y ∈ k0Reach
      (H.bot ⟨0, by decide⟩) (H.bot ⟨1, by decide⟩) (H.bot ⟨2, by decide⟩)
      (H.top (fin3Add ⟨0, by decide⟩ s)) (H.top (fin3Add ⟨1, by decide⟩ s)) (H.top (fin3Add ⟨2, by decide⟩ s))
      n x) : k0Eqv H s x y := by
  induction n generalizing y with
  | zero =>
    simp only [k0Reach, List.mem_cons, List.not_mem_nil, or_false] at h
    rw [h]; exact .refl
  | succ n ih =>
    dsimp only [k0Reach] at h
    rw [mem_dedupNat, List.mem_append, List.mem_flatMap] at h
    rcases h with h1 | ⟨u, hu, huy⟩
    · exact ih y h1
    · exact (ih u hu).trans (ReflTransGen.single ((mem_k0Nbrs_iff H s u y).mp huy))

private theorem k0Reach_step (H : SixTermGraph) (s : Fin 3) (n x u y : Nat)
    (hu : u ∈ k0Reach
      (H.bot ⟨0, by decide⟩) (H.bot ⟨1, by decide⟩) (H.bot ⟨2, by decide⟩)
      (H.top (fin3Add ⟨0, by decide⟩ s)) (H.top (fin3Add ⟨1, by decide⟩ s)) (H.top (fin3Add ⟨2, by decide⟩ s))
      n x) (hst : k0Step H s u y) :
    y ∈ k0Reach
      (H.bot ⟨0, by decide⟩) (H.bot ⟨1, by decide⟩) (H.bot ⟨2, by decide⟩)
      (H.top (fin3Add ⟨0, by decide⟩ s)) (H.top (fin3Add ⟨1, by decide⟩ s)) (H.top (fin3Add ⟨2, by decide⟩ s))
      (n + 1) x := by
  dsimp only [k0Reach]
  rw [mem_dedupNat, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨u, hu, (mem_k0Nbrs_iff H s u y).mpr hst⟩

private theorem k0Reach_mono (H : SixTermGraph) (s : Fin 3) (n x y : Nat)
    (h : y ∈ k0Reach
      (H.bot ⟨0, by decide⟩) (H.bot ⟨1, by decide⟩) (H.bot ⟨2, by decide⟩)
      (H.top (fin3Add ⟨0, by decide⟩ s)) (H.top (fin3Add ⟨1, by decide⟩ s)) (H.top (fin3Add ⟨2, by decide⟩ s))
      n x) :
    y ∈ k0Reach
      (H.bot ⟨0, by decide⟩) (H.bot ⟨1, by decide⟩) (H.bot ⟨2, by decide⟩)
      (H.top (fin3Add ⟨0, by decide⟩ s)) (H.top (fin3Add ⟨1, by decide⟩ s)) (H.top (fin3Add ⟨2, by decide⟩ s))
      (n + 1) x := by
  dsimp only [k0Reach]
  rw [mem_dedupNat, List.mem_append]
  exact Or.inl h

private theorem nodup_length_le_of_subset {l1 l2 : List Nat} (hnd : l1.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    have h1 := List.nodup_cons.mp hnd
    have ha : a ∈ l2 := hsub a (by simp)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => h1.1 (h ▸ hx)
      have hxl2 : x ∈ l2 := hsub x (List.mem_cons_of_mem a hx)
      have haux : ∀ (l : List Nat), x ∈ l → x ≠ a → x ∈ l.erase a := by
        intro l
        induction l with
        | nil => intro h; cases h
        | cons b rest ihr =>
          intro hx' hne'
          by_cases hba : b = a
          · subst hba
            simp only [List.erase_cons_head]
            exact (List.mem_cons.mp hx').resolve_left hne'
          · have hbeq : ¬ (b == a) = true := by simp [hba]
            simp only [List.erase_cons_tail hbeq, List.mem_cons]
            rcases List.mem_cons.mp hx' with rfl | hr
            · exact Or.inl rfl
            · exact Or.inr (ihr hr hne')
      exact haux l2 hxl2 hne
    have hle := ih h1.2 hsub'
    have herase_len : (l2.erase a).length + 1 = l2.length := by
      have haux : ∀ (l : List Nat), a ∈ l → (l.erase a).length + 1 = l.length := by
        intro l
        induction l with
        | nil => intro h; cases h
        | cons b rest ihr =>
          intro hm
          by_cases hba : b = a
          · subst hba; simp
          · have hbeq : ¬ (b == a) = true := by simp [hba]
            have har : a ∈ rest := (List.mem_cons.mp hm).resolve_left (fun h => hba h.symm)
            rw [List.erase_cons_tail hbeq, List.length_cons, List.length_cons]
            have := ihr har; omega
      exact haux l2 ha
    simp only [List.length_cons]
    omega

private theorem k0Reach_le_seven (H : SixTermGraph) (s : Fin 3) (n x : Nat) :
    (k0Reach
      (H.bot ⟨0, by decide⟩) (H.bot ⟨1, by decide⟩) (H.bot ⟨2, by decide⟩)
      (H.top (fin3Add ⟨0, by decide⟩ s)) (H.top (fin3Add ⟨1, by decide⟩ s)) (H.top (fin3Add ⟨2, by decide⟩ s))
      n x).length ≤ 7 := by
  let univ : List Nat :=
    [x, H.bot ⟨0, by decide⟩, H.bot ⟨1, by decide⟩, H.bot ⟨2, by decide⟩,
     H.top (fin3Add ⟨0, by decide⟩ s), H.top (fin3Add ⟨1, by decide⟩ s), H.top (fin3Add ⟨2, by decide⟩ s)]
  have hnd : (k0Reach
      (H.bot ⟨0, by decide⟩) (H.bot ⟨1, by decide⟩) (H.bot ⟨2, by decide⟩)
      (H.top (fin3Add ⟨0, by decide⟩ s)) (H.top (fin3Add ⟨1, by decide⟩ s)) (H.top (fin3Add ⟨2, by decide⟩ s))
      n x).Nodup := by
    cases n with
    | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    | succ _ => exact dedupNat_nodup _
  have hsub : ∀ y ∈ k0Reach
      (H.bot ⟨0, by decide⟩) (H.bot ⟨1, by decide⟩) (H.bot ⟨2, by decide⟩)
      (H.top (fin3Add ⟨0, by decide⟩ s)) (H.top (fin3Add ⟨1, by decide⟩ s)) (H.top (fin3Add ⟨2, by decide⟩ s))
      n x, y ∈ univ := by
    intro y hy
    have heqv := mem_k0Reach_sound H s n x y hy
    cases heqv with
    | refl => exact List.mem_cons_self
    | head hst rest =>
      have hlast : ∀ a b, k0Eqv H s a b → (a ∈ univ) → b ∈ univ := by
        intro a b hab
        induction hab with
        | refl => exact id
        | head hst' _ ih =>
          intro _
          apply ih
          rcases hst' with ⟨⟨iv, hiv⟩, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
          · have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
            rcases this with rfl | rfl | rfl <;> simp [univ]
          · have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
            rcases this with rfl | rfl | rfl <;> simp [univ]
      apply hlast _ y rest
      rcases hst with ⟨⟨iv, hiv⟩, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
      · have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [univ]
      · have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [univ]
  have hle := nodup_length_le_of_subset hnd hsub
  have huniv : univ.length = 7 := rfl
  omega

theorem k0EqvBool_iff (H : SixTermGraph) (s : Fin 3) (x y : Nat) :
    k0EqvBool H s x y = true ↔ k0Eqv H s x y := by
  let R (n : Nat) := k0Reach
    (H.bot ⟨0, by decide⟩) (H.bot ⟨1, by decide⟩) (H.bot ⟨2, by decide⟩)
    (H.top (fin3Add ⟨0, by decide⟩ s)) (H.top (fin3Add ⟨1, by decide⟩ s)) (H.top (fin3Add ⟨2, by decide⟩ s))
    n x
  constructor
  · intro h
    simp only [k0EqvBool, List.contains_eq_mem, decide_eq_true_eq] at h
    exact mem_k0Reach_sound H s 7 x y h
  · intro heqv
    simp only [k0EqvBool, List.contains_eq_mem, decide_eq_true_eq]
    have hnd : ∀ n, (R n).Nodup := by
      intro n; cases n with
      | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
      | succ _ => exact dedupNat_nodup _
    have hle : ∀ n, (R n).length ≤ (R (n + 1)).length :=
      fun n => nodup_length_le_of_subset (hnd n) (fun _ h => k0Reach_mono H s n x _ h)
    have hsame_closed : ∀ n, (R (n + 1)).length = (R n).length →
        ∀ u v, u ∈ R n → k0Step H s u v → v ∈ R n := by
      intro n hlen u v hu hst
      have hv1 : v ∈ R (n + 1) := k0Reach_step H s n x u v hu hst
      exact Classical.byContradiction fun hvn => by
        have hnd_v : (v :: R n).Nodup := List.nodup_cons.mpr ⟨hvn, hnd n⟩
        have hsub_v : ∀ z ∈ v :: R n, z ∈ R (n + 1) := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzR
          · exact hv1
          · exact k0Reach_mono H s n x z hzR
        have hle_v := nodup_length_le_of_subset hnd_v hsub_v
        simp only [List.length_cons] at hle_v
        omega
    have hclosed_prop : ∀ n, (∀ u v, u ∈ R n → k0Step H s u v → v ∈ R n) →
        ∀ u, u ∈ R (n + 1) ↔ u ∈ R n := by
      intro n hcl u
      constructor
      · intro hu
        dsimp only [R, k0Reach] at hu
        rw [mem_dedupNat, List.mem_append, List.mem_flatMap] at hu
        rcases hu with h1 | ⟨w, hw, hwu⟩
        · exact h1
        · exact hcl w u hw ((mem_k0Nbrs_iff H s w u).mp hwu)
      · exact k0Reach_mono H s n x u
    have hclosed_lift : ∀ n, (∀ u v, u ∈ R n → k0Step H s u v → v ∈ R n) →
        (∀ u v, u ∈ R (n + 1) → k0Step H s u v → v ∈ R (n + 1)) := by
      intro n hcl u v hu hst
      exact (hclosed_prop n hcl v).mpr (hcl u v ((hclosed_prop n hcl u).mp hu) hst)
    have h0 : (R 0).length = 1 := rfl
    have h7 : (R 7).length ≤ 7 := k0Reach_le_seven H s 7 x
    have hle01 := hle 0; have hle12 := hle 1; have hle23 := hle 2
    have hle34 := hle 3; have hle45 := hle 4; have hle56 := hle 5; have hle67 := hle 6
    have hR7_closed : ∀ u v, u ∈ R 7 → k0Step H s u v → v ∈ R 7 := by
      have hex : (R 1).length = (R 0).length ∨ (R 2).length = (R 1).length ∨
          (R 3).length = (R 2).length ∨ (R 4).length = (R 3).length ∨
          (R 5).length = (R 4).length ∨ (R 6).length = (R 5).length ∨
          (R 7).length = (R 6).length := by
        have hlt : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Nat,
            a0 = 1 → a0 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 → a5 ≤ a6 → a6 ≤ a7 → a7 ≤ 7 →
            a1 = a0 ∨ a2 = a1 ∨ a3 = a2 ∨ a4 = a3 ∨ a5 = a4 ∨ a6 = a5 ∨ a7 = a6 := by omega
        exact hlt _ _ _ _ _ _ _ _ h0 hle01 hle12 hle23 hle34 hle45 hle56 hle67 h7
      rcases hex with h | h | h | h | h | h | h
      · exact hclosed_lift 6 (hclosed_lift 5 (hclosed_lift 4 (hclosed_lift 3 (hclosed_lift 2 (hclosed_lift 1 (hclosed_lift 0 (hsame_closed 0 h)))))))
      · exact hclosed_lift 6 (hclosed_lift 5 (hclosed_lift 4 (hclosed_lift 3 (hclosed_lift 2 (hclosed_lift 1 (hsame_closed 1 h))))))
      · exact hclosed_lift 6 (hclosed_lift 5 (hclosed_lift 4 (hclosed_lift 3 (hclosed_lift 2 (hsame_closed 2 h)))))
      · exact hclosed_lift 6 (hclosed_lift 5 (hclosed_lift 4 (hclosed_lift 3 (hsame_closed 3 h))))
      · exact hclosed_lift 6 (hclosed_lift 5 (hclosed_lift 4 (hsame_closed 4 h)))
      · exact hclosed_lift 6 (hclosed_lift 5 (hsame_closed 5 h))
      · exact hclosed_lift 6 (hsame_closed 6 h)
    have hx0 : x ∈ R 0 := by simp [R, k0Reach]
    have hx7 : x ∈ R 7 :=
      k0Reach_mono H s 6 x x (k0Reach_mono H s 5 x x (k0Reach_mono H s 4 x x (k0Reach_mono H s 3 x x
        (k0Reach_mono H s 2 x x (k0Reach_mono H s 1 x x (k0Reach_mono H s 0 x x hx0))))))
    have hcl_eqv : ∀ a b, k0Eqv H s a b → a ∈ R 7 → b ∈ R 7 := by
      intro a b hab
      induction hab with
      | refl => exact id
      | head hst _ ih => intro ha; exact ih (hR7_closed _ _ ha hst)
    exact hcl_eqv x y heqv hx7

attribute [irreducible] k0EqvBool

/-- Canonical representative of vertex `v` in `H.G.verts` under `k0Eqv H s`:
the first vertex in `H.G.verts` equivalent to `v` (or `v` itself if not found). -/
def k0Canon (H : SixTermGraph) (s : Fin 3) (v : Nat) : Nat :=
  (H.G.verts.find? (fun u => k0EqvBool H s u v)).getD v

theorem k0Canon_mem {H : SixTermGraph} {s : Fin 3} {v : Nat} (hv : v ∈ H.G.verts) :
    k0Canon H s v ∈ H.G.verts := by
  dsimp only [k0Canon]
  cases hf : H.G.verts.find? (fun u => k0EqvBool H s u v) with
  | none => exact hv
  | some r => exact List.mem_of_find?_eq_some hf

theorem k0Canon_eqv {H : SixTermGraph} {s : Fin 3} {v : Nat} :
    k0Eqv H s (k0Canon H s v) v := by
  dsimp only [k0Canon]
  cases hf : H.G.verts.find? (fun u => k0EqvBool H s u v) with
  | none => exact .refl
  | some r =>
    have hs : k0EqvBool H s r v = true := List.find?_some (p := fun u => k0EqvBool H s u v) hf
    exact (k0EqvBool_iff H s r v).mp hs

theorem k0Canon_eq_iff {H : SixTermGraph} {s : Fin 3} {u v : Nat}
    (hu : u ∈ H.G.verts) (_hv : v ∈ H.G.verts) :
    k0Canon H s u = k0Canon H s v ↔ k0Eqv H s u v := by
  constructor
  · intro heq
    have h1 : k0Eqv H s (k0Canon H s u) u := k0Canon_eqv
    have h2 : k0Eqv H s (k0Canon H s v) v := k0Canon_eqv
    rw [heq] at h1
    exact (k0Eqv_symm h1).trans h2
  · intro heqv
    have hfun : (fun w => k0EqvBool H s w u) = (fun w => k0EqvBool H s w v) := by
      funext w
      apply Bool.eq_iff_iff.mpr
      rw [k0EqvBool_iff, k0EqvBool_iff]
      exact ⟨fun h1 => h1.trans heqv, fun h2 => h2.trans (k0Eqv_symm heqv)⟩
    dsimp only [k0Canon]
    rw [hfun]
    cases hf : H.G.verts.find? (fun w => k0EqvBool H s w v) with
    | some r => rfl
    | none =>
      exact False.elim (List.find?_eq_none.mp hf u hu ((k0EqvBool_iff H s u v).mpr heqv))

theorem k0Canon_idemp {H : SixTermGraph} {s : Fin 3} {v : Nat} (hv : v ∈ H.G.verts) :
    k0Canon H s (k0Canon H s v) = k0Canon H s v :=
  (k0Canon_eq_iff (k0Canon_mem hv) hv).mpr k0Canon_eqv

theorem k0Canon_of_nonTerm6 {H : SixTermGraph} {s : Fin 3} {v : Nat}
    (hnt : IsNonTerm6 H v) : k0Canon H s v = v :=
  k0Eqv_of_nonTerm6 hnt (k0Eqv_symm k0Canon_eqv)

/-- Exact $k = 0$ toroidal gluing: quotient of `H.G` by `k0Eqv H s` (`bot i ~ top (i + s)`),
with self-loops removed and parallel edges collapsed. -/
def glueTorus6_k0 (H : SixTermGraph) (s : Fin 3) : ActiveGraph Nat where
  verts := dedupNat (H.G.verts.map (k0Canon H s))
  nodup := dedupNat_nodup _
  adj x y :=
    x ≠ y ∧
    ∃ u v, u ∈ H.G.verts ∧ v ∈ H.G.verts ∧
      k0Canon H s u = x ∧ k0Canon H s v = y ∧ H.G.adj u v
  symm h := by
    rcases h with ⟨hne, u, v, hu, hv, rfl, rfl, hadj⟩
    exact ⟨hne.symm, v, u, hv, hu, rfl, rfl, H.G.symm hadj⟩
  loopless _ h := h.1 rfl
  supported h := by
    rcases h with ⟨_, u, v, hu, hv, rfl, rfl, _⟩
    exact ⟨mem_dedupNat.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩),
           mem_dedupNat.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)⟩

/-- Unified toroidal gluing for ALL $k \ge 0$ (`k = 0` uses `glueTorus6_k0`; `k ≥ 1` uses
`TorusRep3HighK.glueTorus6`). -/
def glueTorus6All (H : SixTermGraph) (k : Nat) (s : Fin 3) : ActiveGraph Nat :=
  if k = 0 then glueTorus6_k0 H s else glueTorus6 H k s

theorem glueTorus6All_zero (H : SixTermGraph) (s : Fin 3) :
    glueTorus6All H 0 s = glueTorus6_k0 H s := rfl

theorem glueTorus6All_pos (H : SixTermGraph) (k : Nat) (hk : 1 ≤ k) (s : Fin 3) :
    glueTorus6All H k s = glueTorus6 H k s := by
  unfold glueTorus6All
  have hne : k ≠ 0 := by omega
  rw [if_neg hne]

/-- **Refinement of $k = 0$ Gluing Equivalence under `applyOp6`:**
Every future `Op6` operation only refines `k0Eqv` on existing vertices `H.G.verts`. -/
theorem k0Eqv_applyOp6_refine (H : SixTermGraph) (op : Op6) (s : Fin 3)
    {u v : Nat} (hu : u ∈ H.G.verts) (hv : v ∈ H.G.verts)
    (h : k0Eqv (applyOp6 H op) s u v) : k0Eqv H s u v := by
  have haddEdge : ∀ (i j : Fin 3) (hij : i ≠ j),
      k0Eqv (addEdgeBot6 H i j hij) s u v → k0Eqv H s u v := fun _ _ _ h1 => h1
  have haddPend : ∀ (idx : Fin 3),
      k0Eqv (addPendantBot6 H idx) s u v → k0Eqv H s u v := by
    intro idx hp
    let H' := addPendantBot6 H idx
    let w := freshNat H.G.verts
    have hw : w ∉ H.G.verts := freshNat_not_mem H.G.verts
    -- Map w ↦ H.top (fin3Add idx s) and keep everything else fixed; this collapses the single new pair (w, top (idx+s))!
    let proj (x : Nat) : Nat := if x = w then H.top (fin3Add idx s) else x
    have hstep_proj : ∀ a b, k0Step H' s a b → k0Eqv H s (proj a) (proj b) := by
      intro a b hst
      rcases hst with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · by_cases hi : i = idx
        · subst hi
          have htop_ne_w : H.top (fin3Add i s) ≠ w := fun h => hw (h ▸ H.htop _)
          dsimp only [proj, H', addPendantBot6]
          simp [w, htop_ne_w]; exact .refl
        · have hbot_ne_w : H.bot i ≠ w := fun h => hw (h ▸ H.hbot i)
          have htop_ne_w : H.top (fin3Add i s) ≠ w := fun h => hw (h ▸ H.htop _)
          dsimp only [proj, H', addPendantBot6]
          simp [hi, hbot_ne_w, htop_ne_w]
          exact ReflTransGen.single ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hi : i = idx
        · subst hi
          have htop_ne_w : H.top (fin3Add i s) ≠ w := fun h => hw (h ▸ H.htop _)
          dsimp only [proj, H', addPendantBot6]
          simp [w, htop_ne_w]; exact .refl
        · have hbot_ne_w : H.bot i ≠ w := fun h => hw (h ▸ H.hbot i)
          have htop_ne_w : H.top (fin3Add i s) ≠ w := fun h => hw (h ▸ H.htop _)
          dsimp only [proj, H', addPendantBot6]
          simp [hi, hbot_ne_w, htop_ne_w]
          exact ReflTransGen.single ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    have hproj_eqv : ∀ a b, k0Eqv H' s a b → k0Eqv H s (proj a) (proj b) := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | head hst _ ih => exact (hstep_proj _ _ hst).trans ih
    have h1 := hproj_eqv u v hp
    have huw : u ≠ w := fun h => hw (h ▸ hu)
    have hvw : v ≠ w := fun h => hw (h ▸ hv)
    simpa [proj, huw, hvw] using h1
  cases op with
  | whiteAB => exact haddEdge _ _ (by decide) h
  | whiteBC => exact haddEdge _ _ (by decide) h
  | whiteCA => exact haddEdge _ _ (by decide) h
  | blackA  => exact haddPend _ h
  | blackB  => exact haddPend _ h
  | blackC  => exact haddPend _ h

/-- **Exact $k = 0$ Minor-Monotonicity under `applyOp6`:**
For every 6-terminal graph `H`, every slice operation `op : Op6`, and every shift `s : Fin 3`,
`glueTorus6_k0 H s` is a minor of `glueTorus6_k0 (applyOp6 H op) s`. -/
theorem glueTorus6_k0_minor_applyOp6 (H : SixTermGraph) (op : Op6) (s : Fin 3) :
    IsMinor (glueTorus6_k0 H s) (glueTorus6_k0 (applyOp6 H op) s) := by
  have haddEdge : ∀ (i j : Fin 3) (hij : i ≠ j),
      IsMinor (glueTorus6_k0 H s) (glueTorus6_k0 (addEdgeBot6 H i j hij) s) := by
    intro i j hij
    have hbool_eq : ∀ x y, k0EqvBool (addEdgeBot6 H i j hij) s x y = k0EqvBool H s x y := by
      intro x y; apply Bool.eq_iff_iff.mpr; rw [k0EqvBool_iff, k0EqvBool_iff]; rfl
    have hcanon_eq : ∀ v, k0Canon (addEdgeBot6 H i j hij) s v = k0Canon H s v := by
      intro v; unfold k0Canon
      have hfun : (fun u => k0EqvBool (addEdgeBot6 H i j hij) s u v) = (fun u => k0EqvBool H s u v) :=
        funext (fun u => hbool_eq u v)
      rw [hfun]; rfl
    have hverts_eq : (glueTorus6_k0 (addEdgeBot6 H i j hij) s).verts = (glueTorus6_k0 H s).verts := by
      unfold glueTorus6_k0
      have hfn : k0Canon (addEdgeBot6 H i j hij) s = k0Canon H s := funext hcanon_eq
      dsimp only
      rw [hfn]; rfl
    apply isMinor_of_spanning_subgraph hverts_eq
    intro x y ⟨hne, u, v, hu, hv, hcu, hcv, hadj⟩
    exact ⟨hne, u, v, hu, hv, (hcanon_eq u).trans hcu, (hcanon_eq v).trans hcv, Or.inl hadj⟩
  have haddPend : ∀ (idx : Fin 3),
      IsMinor (glueTorus6_k0 H s) (glueTorus6_k0 (addPendantBot6 H idx) s) := by
    intro idx
    let H' := addPendantBot6 H idx
    let w := freshNat H.G.verts
    have hw : w ∉ H.G.verts := freshNat_not_mem H.G.verts
    let old := H.bot idx
    have hold : old ∈ H.G.verts := H.hbot idx
    have hold' : old ∈ H'.G.verts := List.mem_cons_of_mem w hold
    have hw' : w ∈ H'.G.verts := List.mem_cons_self
    have hadj_ow : H'.G.adj old w := Or.inr (Or.inl ⟨rfl, rfl⟩)
    -- Every step of k0Step H s holds in `k0Eqv H' s` augmented with `old ~ w`!
    let cOld := k0Canon H' s old
    let cW := k0Canon H' s w
    have hcOld_mem : cOld ∈ (glueTorus6_k0 H' s).verts :=
      mem_dedupNat.mpr (List.mem_map.mpr ⟨old, hold', rfl⟩)
    have hcW_mem : cW ∈ (glueTorus6_k0 H' s).verts :=
      mem_dedupNat.mpr (List.mem_map.mpr ⟨w, hw', rfl⟩)
    -- Key equivalence: for u, v ∈ H.G.verts, k0Eqv H s u v ↔
    --   k0Eqv H' s u v ∨ (k0Eqv H' s u old ∧ k0Eqv H' s w v) ∨ (k0Eqv H' s u w ∧ k0Eqv H' s old v)
    have heqv_char : ∀ {u v}, u ∈ H.G.verts → v ∈ H.G.verts →
        (k0Eqv H s u v ↔
          k0Eqv H' s u v ∨
          (k0Eqv H' s u old ∧ k0Eqv H' s w v) ∨
          (k0Eqv H' s u w ∧ k0Eqv H' s old v)) := by
      intro u v hu hv
      constructor
      · intro h
        have hstep_lift : ∀ a b, k0Step H s a b →
            k0Eqv H' s a b ∨
            (k0Eqv H' s a old ∧ k0Eqv H' s w b) ∨
            (k0Eqv H' s a w ∧ k0Eqv H' s old b) := by
          intro a b hst
          rcases hst with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · by_cases hi : i = idx
            · subst hi
              right; left
              exact ⟨.refl, ReflTransGen.single ⟨i, Or.inl ⟨by simp [w, H', addPendantBot6], rfl⟩⟩⟩
            · left
              exact ReflTransGen.single ⟨i, Or.inl ⟨by simp [H', addPendantBot6, hi], rfl⟩⟩
          · by_cases hi : i = idx
            · subst hi
              right; right
              exact ⟨ReflTransGen.single ⟨i, Or.inr ⟨by simp [w, H', addPendantBot6], rfl⟩⟩, .refl⟩
            · left
              exact ReflTransGen.single ⟨i, Or.inr ⟨by simp [H', addPendantBot6, hi], rfl⟩⟩
        clear hu hv
        induction h with
        | refl => exact Or.inl .refl
        | head hst _ ih =>
          rcases hstep_lift _ _ hst with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases ih with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Or.inl (h1.trans h3)
          · exact Or.inr (Or.inl ⟨h1.trans h3, h4⟩)
          · exact Or.inr (Or.inr ⟨h1.trans h3, h4⟩)
          · exact Or.inr (Or.inl ⟨h1, h2.trans h3⟩)
          · exact Or.inr (Or.inl ⟨h1, h4⟩)
          · exact Or.inl (h1.trans h4)
          · exact Or.inr (Or.inr ⟨h1, h2.trans h3⟩)
          · exact Or.inl (h1.trans h4)
          · exact Or.inr (Or.inr ⟨h1, h4⟩)
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact k0Eqv_applyOp6_refine H (match idx with | ⟨0, _⟩ => .blackA | ⟨1, _⟩ => .blackB | ⟨2, _⟩ => .blackC) s hu hv (by
            rcases idx with ⟨iv, hiv⟩
            have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
            rcases this with rfl | rfl | rfl <;> exact h)
        · have h_ref : ∀ {a b}, a ∈ H.G.verts → b ∈ H.G.verts → k0Eqv H' s a b → k0Eqv H s a b := by
            intro a b ha hb hab
            exact k0Eqv_applyOp6_refine H (match idx with | ⟨0, _⟩ => .blackA | ⟨1, _⟩ => .blackB | ⟨2, _⟩ => .blackC) s ha hb (by
              rcases idx with ⟨iv, hiv⟩
              have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
              rcases this with rfl | rfl | rfl <;> exact hab)
          have hwt : k0Eqv H' s (H.top (fin3Add idx s)) w :=
            ReflTransGen.single ⟨idx, Or.inr ⟨by simp [w, H', addPendantBot6], rfl⟩⟩
          have htv : k0Eqv H s (H.top (fin3Add idx s)) v := h_ref (H.htop _) hv (hwt.trans h2)
          have huo : k0Eqv H s u old := h_ref hu hold h1
          have hot : k0Eqv H s old (H.top (fin3Add idx s)) :=
            ReflTransGen.single ⟨idx, Or.inl ⟨rfl, rfl⟩⟩
          exact (huo.trans hot).trans htv
        · have h_ref : ∀ {a b}, a ∈ H.G.verts → b ∈ H.G.verts → k0Eqv H' s a b → k0Eqv H s a b := by
            intro a b ha hb hab
            exact k0Eqv_applyOp6_refine H (match idx with | ⟨0, _⟩ => .blackA | ⟨1, _⟩ => .blackB | ⟨2, _⟩ => .blackC) s ha hb (by
              rcases idx with ⟨iv, hiv⟩
              have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
              rcases this with rfl | rfl | rfl <;> exact hab)
          have hwt : k0Eqv H' s w (H.top (fin3Add idx s)) :=
            ReflTransGen.single ⟨idx, Or.inl ⟨by simp [w, H', addPendantBot6], rfl⟩⟩
          have hut : k0Eqv H s u (H.top (fin3Add idx s)) := h_ref hu (H.htop _) (h1.trans hwt)
          have hov : k0Eqv H s old v := h_ref hold hv h2
          have hto : k0Eqv H s (H.top (fin3Add idx s)) old :=
            ReflTransGen.single ⟨idx, Or.inr ⟨rfl, rfl⟩⟩
          exact (hut.trans hto).trans hov
    -- Now split on whether cOld = cW in glueTorus6_k0 H' s!
    by_cases hcw : cOld = cW
    · -- Case 1: old ~' w already, so glueTorus6_k0 H s ≅ glueTorus6_k0 H' s!
      have heqv_same : ∀ {u v}, u ∈ H.G.verts → v ∈ H.G.verts → (k0Eqv H s u v ↔ k0Eqv H' s u v) := by
        intro u v hu hv
        rw [heqv_char hu hv]
        have how' : k0Eqv H' s old w := (k0Canon_eq_iff hold' hw').mp hcw
        constructor
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h
          · exact (h1.trans how').trans h2
          · exact (h1.trans (k0Eqv_symm how')).trans h2
        · exact Or.inl
      have hw_top : k0Eqv H' s w (H.top (fin3Add idx s)) :=
        ReflTransGen.single ⟨idx, Or.inl ⟨by simp [w, H', addPendantBot6], rfl⟩⟩
      let toF (x : Nat) : Nat := k0Canon H' s x
      let invF (y : Nat) : Nat := k0Canon H s (if y = w then H.top (fin3Add idx s) else y)
      have hiso : GraphIso (glueTorus6_k0 H s) (glueTorus6_k0 H' s) := {
        toFun := toF
        invFun := invF
        left_inv := fun {x} hx => by
          rcases List.mem_map.mp (mem_dedupNat.mp hx) with ⟨u, hu, rfl⟩
          have hcu : k0Canon H s u ∈ H.G.verts := k0Canon_mem hu
          have hto_mem : toF (k0Canon H s u) ∈ H'.G.verts := k0Canon_mem (List.mem_cons_of_mem w hcu)
          have hproj_mem : (if toF (k0Canon H s u) = w then H.top (fin3Add idx s) else toF (k0Canon H s u)) ∈ H.G.verts := by
            split
            · exact H.htop _
            · rename_i hne; exact (List.mem_cons.mp hto_mem).resolve_left hne
          have heqv' : k0Eqv H' s (if toF (k0Canon H s u) = w then H.top (fin3Add idx s) else toF (k0Canon H s u)) (k0Canon H s u) := by
            split
            · rename_i htw
              have h1 : k0Eqv H' s (toF (k0Canon H s u)) (k0Canon H s u) := k0Canon_eqv
              rw [htw] at h1
              exact (k0Eqv_symm hw_top).trans h1
            · exact k0Canon_eqv
          exact ((k0Canon_eq_iff hproj_mem hcu).mpr ((heqv_same hproj_mem hcu).mpr heqv')).trans (k0Canon_idemp hu)
        right_inv := fun {y} hy => by
          rcases List.mem_map.mp (mem_dedupNat.mp hy) with ⟨v, hv, rfl⟩
          have hcy_mem : k0Canon H' s v ∈ H'.G.verts := k0Canon_mem hv
          have hproj_mem : (if k0Canon H' s v = w then H.top (fin3Add idx s) else k0Canon H' s v) ∈ H.G.verts := by
            split
            · exact H.htop _
            · rename_i hne; exact (List.mem_cons.mp hcy_mem).resolve_left hne
          have hinv_mem : invF (k0Canon H' s v) ∈ H.G.verts := k0Canon_mem hproj_mem
          have h1 : k0Eqv H' s (invF (k0Canon H' s v)) (if k0Canon H' s v = w then H.top (fin3Add idx s) else k0Canon H' s v) :=
            (heqv_same hinv_mem hproj_mem).mp k0Canon_eqv
          have h2 : k0Eqv H' s (if k0Canon H' s v = w then H.top (fin3Add idx s) else k0Canon H' s v) (k0Canon H' s v) := by
            split
            · rename_i hcwv; rw [hcwv]; exact k0Eqv_symm hw_top
            · exact .refl
          exact ((k0Canon_eq_iff (List.mem_cons_of_mem w hinv_mem) hcy_mem).mpr (h1.trans h2)).trans (k0Canon_idemp hv)
        map_mem := fun {x} hx => by
          rcases List.mem_map.mp (mem_dedupNat.mp hx) with ⟨u, hu, rfl⟩
          exact mem_dedupNat.mpr (List.mem_map.mpr ⟨k0Canon H s u, List.mem_cons_of_mem w (k0Canon_mem hu), rfl⟩)
        inv_mem := fun {y} hy => by
          rcases List.mem_map.mp (mem_dedupNat.mp hy) with ⟨v, hv, rfl⟩
          have hcy_mem : k0Canon H' s v ∈ H'.G.verts := k0Canon_mem hv
          have hproj_mem : (if k0Canon H' s v = w then H.top (fin3Add idx s) else k0Canon H' s v) ∈ H.G.verts := by
            split
            · exact H.htop _
            · rename_i hne; exact (List.mem_cons.mp hcy_mem).resolve_left hne
          exact mem_dedupNat.mpr (List.mem_map.mpr ⟨_, hproj_mem, rfl⟩)
        map_adj := fun {x y} hx hy => by
          rcases List.mem_map.mp (mem_dedupNat.mp hx) with ⟨ux, hux, rfl⟩
          rcases List.mem_map.mp (mem_dedupNat.mp hy) with ⟨uy, huy, rfl⟩
          have hcx : k0Canon H s ux ∈ H.G.verts := k0Canon_mem hux
          have hcy : k0Canon H s uy ∈ H.G.verts := k0Canon_mem huy
          dsimp only [glueTorus6_k0, toF]
          constructor
          · rintro ⟨hne, u, v, hu, hv, hcu, hcv, hadj⟩
            have hne' : k0Canon H' s (k0Canon H s ux) ≠ k0Canon H' s (k0Canon H s uy) := by
              intro heq
              have := (heqv_same hcx hcy).mpr ((k0Canon_eq_iff (List.mem_cons_of_mem w hcx) (List.mem_cons_of_mem w hcy)).mp heq)
              exact hne ((k0Canon_eq_iff hcx hcy).mpr this |>.trans (k0Canon_idemp huy) |>.symm.trans (k0Canon_idemp hux) |>.symm)
            have hcu' : k0Canon H' s u = k0Canon H' s (k0Canon H s ux) :=
              (k0Canon_eq_iff (List.mem_cons_of_mem w hu) (List.mem_cons_of_mem w hcx)).mpr
                ((heqv_same hu hcx).mp ((k0Canon_eq_iff hu hcx).mp (hcu.trans (k0Canon_idemp hux).symm)))
            have hcv' : k0Canon H' s v = k0Canon H' s (k0Canon H s uy) :=
              (k0Canon_eq_iff (List.mem_cons_of_mem w hv) (List.mem_cons_of_mem w hcy)).mpr
                ((heqv_same hv hcy).mp ((k0Canon_eq_iff hv hcy).mp (hcv.trans (k0Canon_idemp huy).symm)))
            exact ⟨hne', u, v, List.mem_cons_of_mem w hu, List.mem_cons_of_mem w hv, hcu', hcv', Or.inl hadj⟩
          · rintro ⟨hne', u, v, hu', hv', hcu', hcv', hadj'⟩
            have hne : k0Canon H s ux ≠ k0Canon H s uy := fun h => hne' (h ▸ rfl)
            rcases hadj' with hadj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hu : u ∈ H.G.verts := (H.G.supported hadj).1
              have hv : v ∈ H.G.verts := (H.G.supported hadj).2
              have hcu : k0Canon H s u = k0Canon H s ux := by
                have := (heqv_same hu hcx).mpr ((k0Canon_eq_iff hu' (List.mem_cons_of_mem w hcx)).mp hcu')
                exact ((k0Canon_eq_iff hu hcx).mpr this).trans (k0Canon_idemp hux)
              have hcv : k0Canon H s v = k0Canon H s uy := by
                have := (heqv_same hv hcy).mpr ((k0Canon_eq_iff hv' (List.mem_cons_of_mem w hcy)).mp hcv')
                exact ((k0Canon_eq_iff hv hcy).mpr this).trans (k0Canon_idemp huy)
              exact ⟨hne, u, v, hu, hv, hcu, hcv, hadj⟩
            · exact False.elim (hne' (hcu'.symm.trans (hcw.trans hcv')))
            · exact False.elim (hne' (hcu'.symm.trans (hcw.symm.trans hcv')))
      }
      exact ReflTransGen.single (MinorStep.iso hiso.symm)
    · -- Case 2: cOld ≠ cW, so contract edge (cOld, cW) in glueTorus6_k0 H' s!
      have hadj_c : (glueTorus6_k0 H' s).adj cOld cW :=
        ⟨hcw, old, w, hold', hw', rfl, rfl, hadj_ow⟩
      let Gc := (glueTorus6_k0 H' s).contractEdge cOld cW hcOld_mem hcw
      have hmc : IsMinor Gc (glueTorus6_k0 H' s) :=
        ReflTransGen.single (MinorStep.contractEdge _ cOld cW hcOld_mem hcw hadj_c)
      have hverts_c : ∀ z, z ∈ Gc.verts ↔ z ≠ cW ∧ z ∈ (glueTorus6_k0 H' s).verts :=
        fun _ => mem_erase_nodup_iff (glueTorus6_k0 H' s).nodup
      have hw_top : k0Eqv H' s w (H.top (fin3Add idx s)) :=
        ReflTransGen.single ⟨idx, Or.inl ⟨by simp [w, H', addPendantBot6], rfl⟩⟩
      -- Map x ∈ (glueTorus6_k0 H s).verts ↦ if k0Canon H' s x = cW then cOld else k0Canon H' s x
      let toC (x : Nat) : Nat := if k0Canon H' s x = cW then cOld else k0Canon H' s x
      let invC (y : Nat) : Nat := k0Canon H s (if y = w then H.top (fin3Add idx s) else y)
      have htoC_eq_iff : ∀ {u v}, u ∈ H.G.verts → v ∈ H.G.verts →
          (toC u = toC v ↔ k0Eqv H s u v) := by
        intro u v hu hv
        have hu' : u ∈ H'.G.verts := List.mem_cons_of_mem w hu
        have hv' : v ∈ H'.G.verts := List.mem_cons_of_mem w hv
        rw [heqv_char hu hv]
        dsimp only [toC]
        by_cases huw : k0Canon H' s u = cW <;> by_cases hvw : k0Canon H' s v = cW
        · simp only [huw, hvw, ite_true, true_iff]
          exact Or.inl ((k0Canon_eq_iff hu' hv').mp (huw.trans hvw.symm))
        · simp only [huw, hvw, ite_true, ite_false]
          constructor
          · intro h
            right; right
            exact ⟨(k0Canon_eq_iff hu' hw').mp huw, (k0Canon_eq_iff hold' hv').mp h⟩
          · rintro (h | ⟨h1, h2⟩ | ⟨_, h2⟩)
            · exact False.elim (hvw ((k0Canon_eq_iff hu' hv').mpr h |>.symm.trans huw))
            · exact False.elim (hcw ((k0Canon_eq_iff hold' hu').mpr (k0Eqv_symm h1) |>.trans huw))
            · exact (k0Canon_eq_iff hold' hv').mpr h2
        · simp only [huw, hvw, ite_true, ite_false]
          constructor
          · intro h
            right; left
            exact ⟨(k0Canon_eq_iff hu' hold').mp h, (k0Canon_eq_iff hw' hv').mp hvw.symm⟩
          · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
            · exact False.elim (huw ((k0Canon_eq_iff hu' hv').mpr h |>.trans hvw))
            · exact (k0Canon_eq_iff hu' hold').mpr h1
            · exact False.elim (huw ((k0Canon_eq_iff hu' hw').mpr h1))
        · simp only [huw, hvw, ite_false]
          constructor
          · intro h; exact Or.inl ((k0Canon_eq_iff hu' hv').mp h)
          · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact (k0Canon_eq_iff hu' hv').mpr h
            · exact False.elim (hvw ((k0Canon_eq_iff hv' hw').mpr (k0Eqv_symm h2)))
            · exact False.elim (huw ((k0Canon_eq_iff hu' hw').mpr h1))
      have hiso : GraphIso (glueTorus6_k0 H s) Gc := {
        toFun := toC
        invFun := invC
        left_inv := fun {x} hx => by
          rcases List.mem_map.mp (mem_dedupNat.mp hx) with ⟨u, hu, rfl⟩
          have hcu : k0Canon H s u ∈ H.G.verts := k0Canon_mem hu
          have hcu' : k0Canon H s u ∈ H'.G.verts := List.mem_cons_of_mem w hcu
          have hto_mem' : toC (k0Canon H s u) ∈ H'.G.verts := by
            dsimp only [toC]; split
            · exact k0Canon_mem hold'
            · exact k0Canon_mem hcu'
          have hproj_mem : (if toC (k0Canon H s u) = w then H.top (fin3Add idx s) else toC (k0Canon H s u)) ∈ H.G.verts := by
            split
            · exact H.htop _
            · rename_i hne; exact (List.mem_cons.mp hto_mem').resolve_left hne
          have hto_same : toC (if toC (k0Canon H s u) = w then H.top (fin3Add idx s) else toC (k0Canon H s u)) = toC (k0Canon H s u) := by
            split
            · rename_i htw
              dsimp only [toC] at htw ⊢
              have ht_cw : k0Canon H' s (H.top (fin3Add idx s)) = cW :=
                (k0Canon_eq_iff (List.mem_cons_of_mem w (H.htop _)) hw').mpr (k0Eqv_symm hw_top)
              rw [ht_cw, if_pos rfl]
              split at htw
              · have : cOld = cW := (k0Canon_eq_iff hold' hw').mpr (by
                  have h1 : k0Eqv H' s cOld old := k0Canon_eqv
                  rw [htw] at h1; exact k0Eqv_symm h1)
                exact False.elim (hcw this)
              · have h1 : k0Eqv H' s w (k0Canon H s u) := htw ▸ k0Canon_eqv
                have h2 : k0Canon H' s (k0Canon H s u) = cW := (k0Canon_eq_iff hcu' hw').mpr (k0Eqv_symm h1)
                exact False.elim (‹k0Canon H' s (k0Canon H s u) ≠ cW› h2)
            · dsimp only [toC]
              by_cases h1 : k0Canon H' s (k0Canon H s u) = cW
              · rw [if_pos h1, if_neg (by rw [k0Canon_idemp hold']; exact hcw), k0Canon_idemp hold']
              · rw [if_neg h1, if_neg (by rw [k0Canon_idemp hcu']; exact h1), k0Canon_idemp hcu']
          exact ((k0Canon_eq_iff hproj_mem hcu).mpr ((htoC_eq_iff hproj_mem hcu).mp hto_same)).trans (k0Canon_idemp hu)
        right_inv := fun {y} hy => by
          have ⟨hy_ne, hy'⟩ := (hverts_c y).mp hy
          rcases List.mem_map.mp (mem_dedupNat.mp hy') with ⟨v, hv, rfl⟩
          have hcv_mem : k0Canon H' s v ∈ H'.G.verts := k0Canon_mem hv
          have hproj_mem : (if k0Canon H' s v = w then H.top (fin3Add idx s) else k0Canon H' s v) ∈ H.G.verts := by
            split
            · exact H.htop _
            · rename_i hne; exact (List.mem_cons.mp hcv_mem).resolve_left hne
          have hinv_mem : invC (k0Canon H' s v) ∈ H.G.verts := k0Canon_mem hproj_mem
          have h1 : toC (invC (k0Canon H' s v)) = toC (if k0Canon H' s v = w then H.top (fin3Add idx s) else k0Canon H' s v) :=
            (htoC_eq_iff hinv_mem hproj_mem).mpr k0Canon_eqv
          rw [h1]
          split
          · rename_i hvw
            have : k0Canon H' s v = cW := by
              have h2 : k0Eqv H' s w v := hvw ▸ k0Canon_eqv
              exact ((k0Canon_eq_iff hv hw').mpr (k0Eqv_symm h2))
            exact False.elim (hy_ne this)
          · dsimp only [toC]
            rw [k0Canon_idemp hv, if_neg hy_ne]
        map_mem := fun {x} hx => by
          rcases List.mem_map.mp (mem_dedupNat.mp hx) with ⟨u, hu, rfl⟩
          rw [hverts_c]
          dsimp only [toC]
          split
          · exact ⟨hcw, hcOld_mem⟩
          · rename_i hne
            exact ⟨hne, mem_dedupNat.mpr (List.mem_map.mpr ⟨k0Canon H s u, List.mem_cons_of_mem w (k0Canon_mem hu), rfl⟩)⟩
        inv_mem := fun {y} hy => by
          have ⟨_, hy'⟩ := (hverts_c y).mp hy
          rcases List.mem_map.mp (mem_dedupNat.mp hy') with ⟨v, hv, rfl⟩
          have hcv_mem : k0Canon H' s v ∈ H'.G.verts := k0Canon_mem hv
          have hproj_mem : (if k0Canon H' s v = w then H.top (fin3Add idx s) else k0Canon H' s v) ∈ H.G.verts := by
            split
            · exact H.htop _
            · rename_i hne; exact (List.mem_cons.mp hcv_mem).resolve_left hne
          exact mem_dedupNat.mpr (List.mem_map.mpr ⟨_, hproj_mem, rfl⟩)
        map_adj := fun {x y} hx hy => by
          rcases List.mem_map.mp (mem_dedupNat.mp hx) with ⟨ux, hux, rfl⟩
          rcases List.mem_map.mp (mem_dedupNat.mp hy) with ⟨uy, huy, rfl⟩
          have hcx : k0Canon H s ux ∈ H.G.verts := k0Canon_mem hux
          have hcy : k0Canon H s uy ∈ H.G.verts := k0Canon_mem huy
          have htoX_ne : toC (k0Canon H s ux) ≠ cW := by dsimp only [toC]; split <;> assumption
          have htoY_ne : toC (k0Canon H s uy) ≠ cW := by dsimp only [toC]; split <;> assumption
          dsimp only [glueTorus6_k0, Gc, contractEdge]
          constructor
          · rintro ⟨hne, u, v, hu, hv, hcu, hcv, hadj⟩
            have hto_ne : toC (k0Canon H s ux) ≠ toC (k0Canon H s uy) := fun h =>
              hne (((k0Canon_eq_iff hcx hcy).mpr ((htoC_eq_iff hcx hcy).mp h)).trans (k0Canon_idemp huy) |>.symm.trans (k0Canon_idemp hux) |>.symm)
            have htu : toC u = toC (k0Canon H s ux) :=
              (htoC_eq_iff hu hcx).mpr ((k0Canon_eq_iff hu hcx).mp (hcu.trans (k0Canon_idemp hux).symm))
            have htv : toC v = toC (k0Canon H s uy) :=
              (htoC_eq_iff hv hcy).mpr ((k0Canon_eq_iff hv hcy).mp (hcv.trans (k0Canon_idemp huy).symm))
            refine ⟨htoX_ne, htoY_ne, hto_ne, ?_⟩
            by_cases huw : k0Canon H' s u = cW <;> by_cases hvw : k0Canon H' s v = cW
            · exfalso
              have : toC u = toC v := by dsimp only [toC]; simp [huw, hvw]
              exact hto_ne (htu.symm.trans (this.trans htv))
            · right; left
              have h1 : toC (k0Canon H s ux) = cOld := by rw [← htu]; dsimp only [toC]; simp [huw]
              have h2 : toC (k0Canon H s uy) = k0Canon H' s v := by rw [← htv]; dsimp only [toC]; simp [hvw]
              exact ⟨h1, h2 ▸ ⟨fun h => hvw h.symm, u, v, List.mem_cons_of_mem w hu, List.mem_cons_of_mem w hv, huw, rfl, Or.inl hadj⟩⟩
            · right; right
              have h1 : toC (k0Canon H s uy) = cOld := by rw [← htv]; dsimp only [toC]; simp [hvw]
              have h2 : toC (k0Canon H s ux) = k0Canon H' s u := by rw [← htu]; dsimp only [toC]; simp [huw]
              exact ⟨h1, h2 ▸ ⟨fun h => huw h.symm, v, u, List.mem_cons_of_mem w hv, List.mem_cons_of_mem w hu, hvw, rfl, Or.inl (H.G.symm hadj)⟩⟩
            · left
              have h1 : toC (k0Canon H s ux) = k0Canon H' s u := by rw [← htu]; dsimp only [toC]; simp [huw]
              have h2 : toC (k0Canon H s uy) = k0Canon H' s v := by rw [← htv]; dsimp only [toC]; simp [hvw]
              exact ⟨hto_ne, u, v, List.mem_cons_of_mem w hu, List.mem_cons_of_mem w hv, h1.symm, h2.symm, Or.inl hadj⟩
          · rintro ⟨_, _, hto_ne, hcase⟩
            have hne : k0Canon H s ux ≠ k0Canon H s uy := fun h => hto_ne (h ▸ rfl)
            have hfrom_edge : ∀ a b, a ∈ H'.G.verts → b ∈ H'.G.verts →
                (toC (k0Canon H s ux) = k0Canon H' s a ∨ (toC (k0Canon H s ux) = cOld ∧ k0Canon H' s a = cW)) →
                (toC (k0Canon H s uy) = k0Canon H' s b ∨ (toC (k0Canon H s uy) = cOld ∧ k0Canon H' s b = cW)) →
                H'.G.adj a b →
                ∃ u v, u ∈ H.G.verts ∧ v ∈ H.G.verts ∧ k0Canon H s u = k0Canon H s ux ∧ k0Canon H s v = k0Canon H s uy ∧ H.G.adj u v := by
              intro a b ha' hb' ha_eq hb_eq hadj'
              rcases hadj' with hadj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have ha : a ∈ H.G.verts := (H.G.supported hadj).1
                have hb : b ∈ H.G.verts := (H.G.supported hadj).2
                have hta : toC a = toC (k0Canon H s ux) := by
                  rcases ha_eq with h1 | ⟨h1, h2⟩
                  · dsimp only [toC]; rw [if_neg (h1 ▸ htoX_ne)]; exact h1.symm
                  · dsimp only [toC]; rw [if_pos h2]; exact h1.symm
                have htb : toC b = toC (k0Canon H s uy) := by
                  rcases hb_eq with h1 | ⟨h1, h2⟩
                  · dsimp only [toC]; rw [if_neg (h1 ▸ htoY_ne)]; exact h1.symm
                  · dsimp only [toC]; rw [if_pos h2]; exact h1.symm
                exact ⟨a, b, ha, hb,
                  ((k0Canon_eq_iff ha hcx).mpr ((htoC_eq_iff ha hcx).mp hta)).trans (k0Canon_idemp hux),
                  ((k0Canon_eq_iff hb hcy).mpr ((htoC_eq_iff hb hcy).mp htb)).trans (k0Canon_idemp huy),
                  hadj⟩
              · exfalso
                have h1 : toC (k0Canon H s ux) = cOld := by
                  rcases ha_eq with h | ⟨h, _⟩
                  · exact h
                  · exact h
                have h2 : toC (k0Canon H s uy) = cOld := by
                  rcases hb_eq with h | ⟨h, _⟩
                  · exact False.elim (htoY_ne h)
                  · exact h
                exact hto_ne (h1.trans h2.symm)
              · exfalso
                have h1 : toC (k0Canon H s ux) = cOld := by
                  rcases ha_eq with h | ⟨h, _⟩
                  · exact False.elim (htoX_ne h)
                  · exact h
                have h2 : toC (k0Canon H s uy) = cOld := by
                  rcases hb_eq with h | ⟨h, _⟩
                  · exact h
                  · exact h
                exact hto_ne (h1.trans h2.symm)
            refine ⟨hne, ?_⟩
            rcases hcase with ⟨_, a, b, ha', hb', hca, hcb, hadj'⟩ |
                              ⟨hxc, _, a, b, ha', hb', hca, hcb, hadj'⟩ |
                              ⟨hyc, _, a, b, ha', hb', hca, hcb, hadj'⟩
            · exact hfrom_edge a b ha' hb' (Or.inl hca.symm) (Or.inl hcb.symm) hadj'
            · exact hfrom_edge a b ha' hb' (Or.inr ⟨hxc, hca⟩) (Or.inl hcb.symm) hadj'
            · exact hfrom_edge b a hb' ha' (Or.inl hcb.symm) (Or.inr ⟨hyc, hca⟩) (H'.G.symm hadj')
      }
      exact hmc.trans (ReflTransGen.single (MinorStep.iso hiso.symm))
  cases op with
  | whiteAB => exact haddEdge _ _ (by decide)
  | whiteBC => exact haddEdge _ _ (by decide)
  | whiteCA => exact haddEdge _ _ (by decide)
  | blackA  => exact haddPend _
  | blackB  => exact haddPend _
  | blackC  => exact haddPend _

/-- Unified minor-monotonicity of `glueTorus6All` under arbitrary `ops : List Op6` for ALL $k \ge 0$. -/
theorem glueTorus6All_minor_foldl_applyOp6 (ops : List Op6) (H : SixTermGraph)
    (k : Nat) (s : Fin 3) :
    IsMinor (glueTorus6All H k s) (glueTorus6All (ops.foldl applyOp6 H) k s) := by
  by_cases hk : k = 0
  · subst hk
    induction ops generalizing H with
    | nil => exact .refl
    | cons op rest ih =>
      simp only [List.foldl_cons]
      exact (ih (applyOp6 H op)).trans (glueTorus6_k0_minor_applyOp6 H op s)
  · have hk1 : 1 ≤ k := by omega
    rw [glueTorus6All_pos H k hk1 s, glueTorus6All_pos _ k hk1 s]
    exact glueTorus6_minor_foldl_applyOp6 ops H k hk1 s

/-! #### Unified 6-Terminal Equivalence `Equiv6TermAll` (Exact $k = 0$ Guard + All $k \ge 1$) -/

/-- One atomic 6-terminal equivalence step for parameter `(k, s)`:
supports `iso`, non-terminal `isolated`, `deadEnd`, `series`, `wyeDelta`, and
`wyeDelta_rev` (whose $k = 0$ guard requires the 3 neighbors `a, b, c` to lie in
3 distinct `k0Eqv`-classes; `deltaWye` is a 2-step derived lemma `equiv6TermAll_deltaWye`). -/
inductive Equiv6TermAllStep (k : Nat) (s : Fin 3) : SixTermGraph → SixTermGraph → Prop where
  | iso {H₁ H₂ : SixTermGraph} (e : GraphIso H₁.G H₂.G)
      (htop : ∀ i : Fin 3, e.toFun (H₁.top i) = H₂.top i)
      (hbot : ∀ i : Fin 3, e.toFun (H₁.bot i) = H₂.bot i) :
      Equiv6TermAllStep k s H₁ H₂
  | isolated (H : SixTermGraph) (v : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
      (hN : H.G.HasExactNeighbors v []) :
      Equiv6TermAllStep k s H
        { G := H.G.deleteVertex v
          top := H.top, bot := H.bot
          htop := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
          htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
  | deadEnd (H : SixTermGraph) (v a : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
      (hN : H.G.HasExactNeighbors v [a]) :
      Equiv6TermAllStep k s H
        { G := H.G.deleteVertex v
          top := H.top, bot := H.bot
          htop := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
          htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
  | series (H : SixTermGraph) (v a b : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
      (hab : a ≠ b) (hN : H.G.HasExactNeighbors v [a, b]) :
      Equiv6TermAllStep k s H
        { G := H.G.deleteVertexAndConnect v [a, b] (hasExactNeighbors_subset_erase hN)
          top := H.top, bot := H.bot
          htop := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
          htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
  | wyeDelta (H : SixTermGraph) (v a b c : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
      (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hN : H.G.HasExactNeighbors v [a, b, c]) :
      Equiv6TermAllStep k s H
        { G := H.G.deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN)
          top := H.top, bot := H.bot
          htop := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
          htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
  | wyeDelta_rev (H : SixTermGraph) (v a b c : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
      (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hN : H.G.HasExactNeighbors v [a, b, c])
      (hguard : k = 0 → ¬ k0Eqv H s a b ∧ ¬ k0Eqv H s b c ∧ ¬ k0Eqv H s c a) :
      Equiv6TermAllStep k s
        { G := H.G.deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN)
          top := H.top, bot := H.bot
          htop := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
          htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
        H

/-- Reflexive-transitive closure of `Equiv6TermAllStep k s`. -/
abbrev Equiv6TermAll (k : Nat) (s : Fin 3) : SixTermGraph → SixTermGraph → Prop :=
  ReflTransGen (Equiv6TermAllStep k s)

/-- Derived Δ → Y rule in `Equiv6TermAll k s` (with exact $k = 0$ distinct-gluing-class guard). -/
theorem equiv6TermAll_deltaWye (H : SixTermGraph) (k : Nat) (s : Fin 3) (w a b c : Nat)
    (hw : w ∉ H.G.verts) (ha : a ∈ H.G.verts) (hb : b ∈ H.G.verts) (hc : c ∈ H.G.verts)
    (hab : H.G.adj a b) (hbc : H.G.adj b c) (hca : H.G.adj c a)
    (hguard : k = 0 → ¬ k0Eqv H s a b ∧ ¬ k0Eqv H s b c ∧ ¬ k0Eqv H s c a) :
    Equiv6TermAll k s H
      { G := GraphIso.deltaWyeGraph H.G w a b c hw ha hb hc
        top := H.top, bot := H.bot
        htop := fun i => List.mem_cons_of_mem w (H.htop i)
        hbot := fun i => List.mem_cons_of_mem w (H.hbot i)
        htop_inj := H.htop_inj, hbot_inj := H.hbot_inj } := by
  let H2 : SixTermGraph :=
    { G := GraphIso.deltaWyeGraph H.G w a b c hw ha hb hc
      top := H.top, bot := H.bot
      htop := fun i => List.mem_cons_of_mem w (H.htop i)
      hbot := fun i => List.mem_cons_of_mem w (H.hbot i)
      htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
  have hw2 : w ∈ H2.G.verts := List.mem_cons_self
  have hnt : IsNonTerm6 H2 w :=
    ⟨fun i h => hw (h ▸ H.htop i), fun i h => hw (h ▸ H.hbot i)⟩
  have hab_ne : a ≠ b := fun h => H.G.loopless a (h ▸ hab)
  have hbc_ne : b ≠ c := fun h => H.G.loopless b (h ▸ hbc)
  have hca_ne : c ≠ a := fun h => H.G.loopless c (h ▸ hca)
  have hNw : H2.G.HasExactNeighbors w [a, b, c] := by
    intro u
    dsimp only [H2, GraphIso.deltaWyeGraph]
    constructor
    · rintro (⟨_, hu⟩ | ⟨huw, hws⟩ | ⟨hG, _⟩)
      · exact hu
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws
        rcases hws with rfl | rfl | rfl <;> exact False.elim (hw ‹_›)
      · exact False.elim (hw (H.G.supported hG).1)
    · intro hu; exact Or.inl ⟨rfl, hu⟩
  have hguard2 : k = 0 → ¬ k0Eqv H2 s a b ∧ ¬ k0Eqv H2 s b c ∧ ¬ k0Eqv H2 s c a := by
    intro hk0; exact hguard hk0
  let hiso : GraphIso H.G (H2.G.deleteVertexAndConnect w [a, b, c] (hasExactNeighbors_subset_erase hNw)) :=
    GraphIso.ofSameVerts
      (fun x => by dsimp only [H2, GraphIso.deltaWyeGraph, deleteVertexAndConnect]; rw [List.erase_cons_head])
      (fun {x y} hx hy => by
        have hxw : x ≠ w := fun h => hw (h ▸ hx)
        have hyw : y ≠ w := fun h => hw (h ▸ hy)
        dsimp only [H2, GraphIso.deltaWyeGraph, deleteVertexAndConnect]
        constructor
        · intro hG
          by_cases htri : x ∈ [a, b, c] ∧ y ∈ [a, b, c]
          · exact Or.inr ⟨fun h => H.G.loopless x (h ▸ hG), htri.1, htri.2⟩
          · exact Or.inl ⟨hxw, hyw, Or.inr (Or.inr ⟨hG, htri⟩)⟩
        · rintro (⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, _⟩⟩ | ⟨hxy, hxs, hys⟩)
          · exact False.elim (hxw h)
          · exact False.elim (hyw h)
          · exact hG
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs hys
            rcases hxs with rfl | rfl | rfl <;> rcases hys with rfl | rfl | rfl
            · exact False.elim (hxy rfl)
            · exact hab
            · exact H.G.symm hca
            · exact H.G.symm hab
            · exact False.elim (hxy rfl)
            · exact hbc
            · exact hca
            · exact H.G.symm hbc
            · exact False.elim (hxy rfl))
  let H2del : SixTermGraph :=
    { G := H2.G.deleteVertexAndConnect w [a, b, c] (hasExactNeighbors_subset_erase hNw)
      top := H2.top, bot := H2.bot
      htop := fun i => (mem_erase_nodup_iff H2.G.nodup).mpr ⟨(hnt.1 i).symm, H2.htop i⟩
      hbot := fun i => (mem_erase_nodup_iff H2.G.nodup).mpr ⟨(hnt.2 i).symm, H2.hbot i⟩
      htop_inj := H2.htop_inj, hbot_inj := H2.hbot_inj }
  exact ReflTransGen.head (.iso (H₂ := H2del) hiso (fun _ => rfl) (fun _ => rfl))
    (ReflTransGen.single (.wyeDelta_rev H2 w a b c hw2 hnt hab_ne hbc_ne hca_ne hNw hguard2))

/-- Helper: `Equiv6TermAllStep` is preserved by `applyOp6` (unified for ALL $k \ge 0$). -/
private theorem iso_applyOp6_of_iso {H₁ H₂ : SixTermGraph} (e : GraphIso H₁.G H₂.G)
    (ht : ∀ i : Fin 3, e.toFun (H₁.top i) = H₂.top i)
    (hb : ∀ i : Fin 3, e.toFun (H₁.bot i) = H₂.bot i) (op : Op6) :
    ∃ e' : GraphIso (applyOp6 H₁ op).G (applyOp6 H₂ op).G,
      (∀ i : Fin 3, e'.toFun ((applyOp6 H₁ op).top i) = (applyOp6 H₂ op).top i) ∧
      (∀ i : Fin 3, e'.toFun ((applyOp6 H₁ op).bot i) = (applyOp6 H₂ op).bot i) := by
  have haddEdge : ∀ (i j : Fin 3) (hij : i ≠ j),
      ∃ e' : GraphIso (addEdgeBot6 H₁ i j hij).G (addEdgeBot6 H₂ i j hij).G,
        (∀ l, e'.toFun ((addEdgeBot6 H₁ i j hij).top l) = (addEdgeBot6 H₂ i j hij).top l) ∧
        (∀ l, e'.toFun ((addEdgeBot6 H₁ i j hij).bot l) = (addEdgeBot6 H₂ i j hij).bot l) := by
    intro i j hij
    refine ⟨{
      toFun := e.toFun, invFun := e.invFun, left_inv := e.left_inv, right_inv := e.right_inv,
      map_mem := e.map_mem, inv_mem := e.inv_mem,
      map_adj := fun {x y} hx hy => by
        dsimp only [addEdgeBot6, addEdgeGraph]
        rw [e.map_adj hx hy]
        have h1 : x = H₁.bot i ↔ e.toFun x = H₂.bot i :=
          ⟨fun h => h ▸ hb i, fun h => e.toFun_inj hx (H₁.hbot i) (h.trans (hb i).symm)⟩
        have h2 : y = H₁.bot j ↔ e.toFun y = H₂.bot j :=
          ⟨fun h => h ▸ hb j, fun h => e.toFun_inj hy (H₁.hbot j) (h.trans (hb j).symm)⟩
        have h3 : x = H₁.bot j ↔ e.toFun x = H₂.bot j :=
          ⟨fun h => h ▸ hb j, fun h => e.toFun_inj hx (H₁.hbot j) (h.trans (hb j).symm)⟩
        have h4 : y = H₁.bot i ↔ e.toFun y = H₂.bot i :=
          ⟨fun h => h ▸ hb i, fun h => e.toFun_inj hy (H₁.hbot i) (h.trans (hb i).symm)⟩
        simp only [h1, h2, h3, h4]
    }, ht, hb⟩
  have haddPend : ∀ (idx : Fin 3),
      ∃ e' : GraphIso (addPendantBot6 H₁ idx).G (addPendantBot6 H₂ idx).G,
        (∀ l, e'.toFun ((addPendantBot6 H₁ idx).top l) = (addPendantBot6 H₂ idx).top l) ∧
        (∀ l, e'.toFun ((addPendantBot6 H₁ idx).bot l) = (addPendantBot6 H₂ idx).bot l) := by
    intro idx
    let w1 := freshNat H₁.G.verts
    let w2 := freshNat H₂.G.verts
    have hw1 : w1 ∉ H₁.G.verts := freshNat_not_mem H₁.G.verts
    have hw2 : w2 ∉ H₂.G.verts := freshNat_not_mem H₂.G.verts
    have hw1_ne_bot : freshNat H₁.G.verts ≠ H₁.bot idx := fun h => hw1 (by dsimp only [w1]; rw [h]; exact H₁.hbot idx)
    have hw2_ne_bot : freshNat H₂.G.verts ≠ H₂.bot idx := fun h => hw2 (by dsimp only [w2]; rw [h]; exact H₂.hbot idx)
    refine ⟨{
      toFun := fun x => if x = w1 then w2 else e.toFun x
      invFun := fun y => if y = w2 then w1 else e.invFun y
      left_inv := fun {x} hx => by
        dsimp only [addPendantBot6, addPendantGraph] at hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · simp [w1, w2]
        · have hxw : x ≠ w1 := fun h => hw1 (h ▸ hx1)
          have hexw : e.toFun x ≠ w2 := fun h => hw2 (h ▸ e.map_mem hx1)
          simp [hxw, hexw, e.left_inv hx1]
      right_inv := fun {y} hy => by
        dsimp only [addPendantBot6, addPendantGraph] at hy
        rcases List.mem_cons.mp hy with rfl | hy2
        · simp [w1, w2]
        · have hyw : y ≠ w2 := fun h => hw2 (h ▸ hy2)
          have heyw : e.invFun y ≠ w1 := fun h => hw1 (h ▸ e.inv_mem hy2)
          simp [hyw, heyw, e.right_inv hy2]
      map_mem := fun {x} hx => by
        dsimp only [addPendantBot6, addPendantGraph] at hx ⊢
        rcases List.mem_cons.mp hx with rfl | hx1
        · simp only [w1, w2, ite_true]; exact List.mem_cons_self
        · have hxw : x ≠ w1 := fun h => hw1 (h ▸ hx1)
          simp only [hxw, ite_false]; exact List.mem_cons_of_mem w2 (e.map_mem hx1)
      inv_mem := fun {y} hy => by
        dsimp only [addPendantBot6, addPendantGraph] at hy ⊢
        rcases List.mem_cons.mp hy with rfl | hy2
        · simp only [w1, w2, ite_true]; exact List.mem_cons_self
        · have hyw : y ≠ w2 := fun h => hw2 (h ▸ hy2)
          simp only [hyw, ite_false]; exact List.mem_cons_of_mem w1 (e.inv_mem hy2)
      map_adj := fun {x y} hx hy => by
        dsimp only [addPendantBot6, addPendantGraph] at hx hy ⊢
        rcases List.mem_cons.mp hx with rfl | hx1 <;> rcases List.mem_cons.mp hy with rfl | hy1
        · simp only [w1, w2, ite_true]
          constructor
          · rintro (hG | ⟨h, _⟩ | ⟨_, h⟩)
            · exact False.elim (hw1 (H₁.G.supported hG).1)
            · exact False.elim (hw1_ne_bot h)
            · exact False.elim (hw1_ne_bot h)
          · rintro (hG | ⟨h, _⟩ | ⟨_, h⟩)
            · exact False.elim (hw2 (H₂.G.supported hG).1)
            · exact False.elim (hw2_ne_bot h)
            · exact False.elim (hw2_ne_bot h)
        · have hyw : y ≠ w1 := fun h => hw1 (h ▸ hy1)
          have heyw : e.toFun y ≠ w2 := fun h => hw2 (h ▸ e.map_mem hy1)
          simp only [w1, w2, ite_true, hyw, ite_false]
          constructor
          · rintro (hG | ⟨h, _⟩ | ⟨_, h⟩)
            · exact False.elim (hw1 (H₁.G.supported hG).1)
            · exact False.elim (hw1_ne_bot h)
            · exact Or.inr (Or.inr ⟨trivial, h ▸ hb idx⟩)
          · rintro (hG | ⟨h, _⟩ | ⟨_, h⟩)
            · exact False.elim (hw2 (H₂.G.supported hG).1)
            · exact False.elim (hw2_ne_bot h)
            · exact Or.inr (Or.inr ⟨trivial, e.toFun_inj hy1 (H₁.hbot idx) (h.trans (hb idx).symm)⟩)
        · have hxw : x ≠ w1 := fun h => hw1 (h ▸ hx1)
          have hexw : e.toFun x ≠ w2 := fun h => hw2 (h ▸ e.map_mem hx1)
          simp only [w1, w2, hxw, ite_true, ite_false]
          constructor
          · rintro (hG | ⟨h, _⟩ | ⟨_, h⟩)
            · exact False.elim (hw1 (H₁.G.supported hG).2)
            · exact Or.inr (Or.inl ⟨h ▸ hb idx, trivial⟩)
            · exact False.elim (hw1_ne_bot h)
          · rintro (hG | ⟨h, _⟩ | ⟨_, h⟩)
            · exact False.elim (hw2 (H₂.G.supported hG).2)
            · exact Or.inr (Or.inl ⟨e.toFun_inj hx1 (H₁.hbot idx) (h.trans (hb idx).symm), trivial⟩)
            · exact False.elim (hw2_ne_bot h)
        · have hxw : x ≠ w1 := fun h => hw1 (h ▸ hx1)
          have hyw : y ≠ w1 := fun h => hw1 (h ▸ hy1)
          have hexw : e.toFun x ≠ w2 := fun h => hw2 (h ▸ e.map_mem hx1)
          have heyw : e.toFun y ≠ w2 := fun h => hw2 (h ▸ e.map_mem hy1)
          simp only [hxw, hyw, ite_false]
          rw [e.map_adj hx1 hy1]
          constructor
          · rintro (hG | ⟨_, h⟩ | ⟨h, _⟩)
            · exact Or.inl hG
            · exact False.elim (hyw h)
            · exact False.elim (hxw h)
          · rintro (hG | ⟨_, h⟩ | ⟨h, _⟩)
            · exact Or.inl hG
            · exact False.elim (heyw h)
            · exact False.elim (hexw h)
    }, fun l => by
      have hne : H₁.top l ≠ w1 := fun h => hw1 (h ▸ H₁.htop l)
      dsimp only [addPendantBot6]; simp [hne, ht l],
    fun l => by
      dsimp only [addPendantBot6]
      by_cases hl : l = idx
      · simp [hl, w1, w2]
      · have hne : H₁.bot l ≠ w1 := fun h => hw1 (h ▸ H₁.hbot l)
        simp [hl, hne, hb l]⟩
  cases op with
  | whiteAB => exact haddEdge _ _ (by decide)
  | whiteBC => exact haddEdge _ _ (by decide)
  | whiteCA => exact haddEdge _ _ (by decide)
  | blackA  => exact haddPend _
  | blackB  => exact haddPend _
  | blackC  => exact haddPend _

/-- Unified commutation of deleting a non-terminal `v` (connecting neighbor list `S`) with `applyOp6`. -/
private theorem delConnect_comm_applyOp6 (H : SixTermGraph) (v : Nat) (S : List Nat)
    (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v) (hN : H.G.HasExactNeighbors v S) (op : Op6) :
    let Hdel : SixTermGraph :=
      { G := H.G.deleteVertexAndConnect v S (hasExactNeighbors_subset_erase hN)
        top := H.top, bot := H.bot
        htop := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
        hbot := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
        htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
    ∃ (_ : v ∈ (applyOp6 H op).G.verts) (_ : IsNonTerm6 (applyOp6 H op) v)
      (hN' : (applyOp6 H op).G.HasExactNeighbors v S)
      (e : GraphIso ((applyOp6 H op).G.deleteVertexAndConnect v S (hasExactNeighbors_subset_erase hN'))
                    (applyOp6 Hdel op).G),
      (∀ i, e.toFun ((applyOp6 H op).top i) = (applyOp6 Hdel op).top i) ∧
      (∀ i, e.toFun ((applyOp6 H op).bot i) = (applyOp6 Hdel op).bot i) := by
  intro Hdel
  have haddEdge : ∀ (i j : Fin 3) (hij : i ≠ j),
      ∃ (_ : v ∈ (addEdgeBot6 H i j hij).G.verts) (_ : IsNonTerm6 (addEdgeBot6 H i j hij) v)
        (hN' : (addEdgeBot6 H i j hij).G.HasExactNeighbors v S)
        (e : GraphIso ((addEdgeBot6 H i j hij).G.deleteVertexAndConnect v S (hasExactNeighbors_subset_erase hN'))
                      (addEdgeBot6 Hdel i j hij).G),
        (∀ l, e.toFun ((addEdgeBot6 H i j hij).top l) = (addEdgeBot6 Hdel i j hij).top l) ∧
        (∀ l, e.toFun ((addEdgeBot6 H i j hij).bot l) = (addEdgeBot6 Hdel i j hij).bot l) := by
    intro i j hij
    have hN' : (addEdgeBot6 H i j hij).G.HasExactNeighbors v S := by
      intro u; dsimp only [addEdgeBot6, addEdgeGraph]
      constructor
      · rintro (hG | ⟨h, _⟩ | ⟨h, _⟩)
        · exact (hN u).mp hG
        · exact False.elim (hnt.2 i h)
        · exact False.elim (hnt.2 j h)
      · intro hu; exact Or.inl ((hN u).mpr hu)
    refine ⟨hv, hnt, hN', GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => ?_),
      fun _ => rfl, fun _ => rfl⟩
    have hx' := (mem_erase_nodup_iff H.G.nodup).mp hx
    have hy' := (mem_erase_nodup_iff H.G.nodup).mp hy
    dsimp only [addEdgeBot6, addEdgeGraph, deleteVertexAndConnect, Hdel]
    constructor
    · rintro (⟨hxv, hyv, hG | h1 | h2⟩ | hc)
      · exact Or.inl (Or.inl ⟨hxv, hyv, hG⟩)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
      · exact Or.inl (Or.inr hc)
    · rintro ((⟨hxv, hyv, hG⟩ | hc) | h1 | h2)
      · exact Or.inl ⟨hxv, hyv, Or.inl hG⟩
      · exact Or.inr hc
      · exact Or.inl ⟨hx'.1, hy'.1, Or.inr (Or.inl h1)⟩
      · exact Or.inl ⟨hx'.1, hy'.1, Or.inr (Or.inr h2)⟩
  have haddPend : ∀ (idx : Fin 3),
      ∃ (hv' : v ∈ (addPendantBot6 H idx).G.verts) (hnt' : IsNonTerm6 (addPendantBot6 H idx) v)
        (hN' : (addPendantBot6 H idx).G.HasExactNeighbors v S)
        (e : GraphIso ((addPendantBot6 H idx).G.deleteVertexAndConnect v S (hasExactNeighbors_subset_erase hN'))
                      (addPendantBot6 Hdel idx).G),
        (∀ l, e.toFun ((addPendantBot6 H idx).top l) = (addPendantBot6 Hdel idx).top l) ∧
        (∀ l, e.toFun ((addPendantBot6 H idx).bot l) = (addPendantBot6 Hdel idx).bot l) := by
    intro idx
    let w1 := freshNat H.G.verts
    let w2 := freshNat Hdel.G.verts
    have hw1 : w1 ∉ H.G.verts := freshNat_not_mem H.G.verts
    have hw2 : w2 ∉ Hdel.G.verts := freshNat_not_mem Hdel.G.verts
    have hw1_ne_bot : freshNat H.G.verts ≠ H.bot idx := fun h => hw1 (by dsimp only [w1]; rw [h]; exact H.hbot idx)
    have hw2_ne_bot : freshNat Hdel.G.verts ≠ H.bot idx := fun h => hw2 (by dsimp only [w2]; rw [h]; exact Hdel.hbot idx)
    have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
    have hN' : (addPendantBot6 H idx).G.HasExactNeighbors v S := by
      intro u; dsimp only [addPendantBot6, addPendantGraph]
      constructor
      · rintro (hG | ⟨h, _⟩ | ⟨h, _⟩)
        · exact (hN u).mp hG
        · exact False.elim (hnt.2 idx h)
        · exact False.elim (hvw1 h)
      · intro hu; exact Or.inl ((hN u).mpr hu)
    have hnt' : IsNonTerm6 (addPendantBot6 H idx) v :=
      ⟨hnt.1, fun l => by dsimp only [addPendantBot6]; split; exact hvw1; exact hnt.2 l⟩
    have hnd1 : (addPendantBot6 H idx).G.verts.Nodup := List.nodup_cons.mpr ⟨hw1, H.G.nodup⟩
    have hS_ne_w1 : ∀ u ∈ S, u ≠ w1 := fun u hu h => hw1 (h ▸ (H.G.supported ((hN u).mpr hu)).2)
    have hS_ne_w2 : ∀ u ∈ S, u ≠ w2 := fun u hu h => hw2 (h ▸ hasExactNeighbors_subset_erase hN u hu)
    refine ⟨List.mem_cons_of_mem w1 hv, hnt', hN', {
      toFun := fun x => if x = w1 then w2 else x
      invFun := fun y => if y = w2 then w1 else y
      left_inv := fun {x} hx => by
        have ⟨hxv, hx1⟩ := (mem_erase_nodup_iff hnd1).mp hx
        dsimp only [addPendantBot6, addPendantGraph] at hx1
        rcases List.mem_cons.mp hx1 with rfl | hxH
        · simp [w1, w2]
        · have hxw1 : x ≠ w1 := fun h => hw1 (h ▸ hxH)
          have hxw2 : x ≠ w2 := fun h => hw2 (h ▸ (mem_erase_nodup_iff H.G.nodup).mpr ⟨hxv, hxH⟩)
          simp [hxw1, hxw2]
      right_inv := fun {y} hy => by
        dsimp only [addPendantBot6, addPendantGraph] at hy
        rcases List.mem_cons.mp hy with rfl | hyD
        · simp [w1, w2]
        · have hyw2 : y ≠ w2 := fun h => hw2 (h ▸ hyD)
          have hyw1 : y ≠ w1 := fun h => hw1 (h ▸ ((mem_erase_nodup_iff H.G.nodup).mp hyD).2)
          simp [hyw2, hyw1]
      map_mem := fun {x} hx => by
        have ⟨hxv, hx1⟩ := (mem_erase_nodup_iff hnd1).mp hx
        dsimp only [addPendantBot6, addPendantGraph] at hx1 ⊢
        rcases List.mem_cons.mp hx1 with rfl | hxH
        · simp only [w1, w2, ite_true]; exact List.mem_cons_self
        · have hxw1 : x ≠ w1 := fun h => hw1 (h ▸ hxH)
          simp only [hxw1, ite_false]
          exact List.mem_cons_of_mem w2 ((mem_erase_nodup_iff H.G.nodup).mpr ⟨hxv, hxH⟩)
      inv_mem := fun {y} hy => by
        dsimp only [addPendantBot6, addPendantGraph] at hy
        rcases List.mem_cons.mp hy with rfl | hyD
        · simp only [w1, w2, ite_true]
          exact (mem_erase_nodup_iff hnd1).mpr ⟨hvw1.symm, List.mem_cons_self⟩
        · have hyw2 : y ≠ w2 := fun h => hw2 (h ▸ hyD)
          have ⟨hyv, hyH⟩ := (mem_erase_nodup_iff H.G.nodup).mp hyD
          simp only [hyw2, ite_false]
          exact (mem_erase_nodup_iff hnd1).mpr ⟨hyv, List.mem_cons_of_mem w1 hyH⟩
      map_adj := fun {x y} hx hy => by
        have ⟨hxv, hx1⟩ := (mem_erase_nodup_iff hnd1).mp hx
        have ⟨hyv, hy1⟩ := (mem_erase_nodup_iff hnd1).mp hy
        dsimp only [addPendantBot6, addPendantGraph] at hx1 hy1
        dsimp only [addPendantBot6, addPendantGraph, deleteVertexAndConnect, Hdel]
        rcases List.mem_cons.mp hx1 with rfl | hxH <;> rcases List.mem_cons.mp hy1 with rfl | hyH
        · simp only [w1, w2, ite_true]
          constructor
          · rintro (⟨_, _, hG | ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨h, _⟩)
            · exact False.elim (hw1 (H.G.supported hG).1)
            · exact False.elim (hw1_ne_bot h)
            · exact False.elim (hw1_ne_bot h)
            · exact False.elim (h rfl)
          · rintro ((⟨hw2v, _, hG⟩ | ⟨h, _⟩) | ⟨h, _⟩ | ⟨_, h⟩)
            · exact False.elim (hw2 ((mem_erase_nodup_iff H.G.nodup).mpr ⟨hw2v, (H.G.supported hG).1⟩))
            · exact False.elim (h rfl)
            · exact False.elim (hw2_ne_bot h)
            · exact False.elim (hw2_ne_bot h)
        · have hyw1 : y ≠ w1 := fun h => hw1 (h ▸ hyH)
          have hyw2 : y ≠ w2 := fun h => hw2 (h ▸ (mem_erase_nodup_iff H.G.nodup).mpr ⟨hyv, hyH⟩)
          simp only [w1, w2, ite_true, hyw1, ite_false]
          constructor
          · rintro (⟨_, _, hG | ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, hw1S, _⟩)
            · exact False.elim (hw1 (H.G.supported hG).1)
            · exact False.elim (hw1_ne_bot h)
            · exact Or.inr (Or.inr ⟨rfl, h⟩)
            · exact False.elim (hS_ne_w1 w1 hw1S rfl)
          · rintro ((⟨hw2v, _, hG⟩ | ⟨_, hw2S, _⟩) | ⟨h, _⟩ | ⟨_, h⟩)
            · exact False.elim (hw2 ((mem_erase_nodup_iff H.G.nodup).mpr ⟨hw2v, (H.G.supported hG).1⟩))
            · exact False.elim (hS_ne_w2 w2 hw2S rfl)
            · exact False.elim (hw2_ne_bot h)
            · exact Or.inl ⟨hxv, hyv, Or.inr (Or.inr ⟨trivial, h⟩)⟩
        · have hxw1 : x ≠ w1 := fun h => hw1 (h ▸ hxH)
          have hxw2 : x ≠ w2 := fun h => hw2 (h ▸ (mem_erase_nodup_iff H.G.nodup).mpr ⟨hxv, hxH⟩)
          simp only [w1, w2, hxw1, ite_true, ite_false]
          constructor
          · rintro (⟨_, _, hG | ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, _, hw1S⟩)
            · exact False.elim (hw1 (H.G.supported hG).2)
            · exact Or.inr (Or.inl ⟨h, rfl⟩)
            · exact False.elim (hw1_ne_bot h)
            · exact False.elim (hS_ne_w1 w1 hw1S rfl)
          · rintro ((⟨_, hw2v, hG⟩ | ⟨_, _, hw2S⟩) | ⟨h, _⟩ | ⟨_, h⟩)
            · exact False.elim (hw2 ((mem_erase_nodup_iff H.G.nodup).mpr ⟨hw2v, (H.G.supported hG).2⟩))
            · exact False.elim (hS_ne_w2 w2 hw2S rfl)
            · exact Or.inl ⟨hxv, hyv, Or.inr (Or.inl ⟨h, trivial⟩)⟩
            · exact False.elim (hw2_ne_bot h)
        · have hxw1 : x ≠ w1 := fun h => hw1 (h ▸ hxH)
          have hyw1 : y ≠ w1 := fun h => hw1 (h ▸ hyH)
          have hxw2 : x ≠ w2 := fun h => hw2 (h ▸ (mem_erase_nodup_iff H.G.nodup).mpr ⟨hxv, hxH⟩)
          have hyw2 : y ≠ w2 := fun h => hw2 (h ▸ (mem_erase_nodup_iff H.G.nodup).mpr ⟨hyv, hyH⟩)
          simp only [hxw1, hyw1, ite_false]
          constructor
          · rintro (⟨_, _, hG | ⟨_, h⟩ | ⟨h, _⟩⟩ | hc)
            · exact Or.inl (Or.inl ⟨hxv, hyv, hG⟩)
            · exact False.elim (hyw1 h)
            · exact False.elim (hxw1 h)
            · exact Or.inl (Or.inr hc)
          · rintro ((⟨_, _, hG⟩ | hc) | ⟨_, h⟩ | ⟨h, _⟩)
            · exact Or.inl ⟨hxv, hyv, Or.inl hG⟩
            · exact Or.inr hc
            · exact False.elim (hyw2 h)
            · exact False.elim (hxw2 h)
    }, fun l => by
      have hne : H.top l ≠ w1 := fun h => hw1 (h ▸ H.htop l)
      dsimp only [addPendantBot6]; exact if_neg hne,
    fun l => by
      dsimp only [addPendantBot6]
      by_cases hl : l = idx
      · rw [if_pos hl, if_pos hl, if_pos rfl]
      · have hne : H.bot l ≠ w1 := fun h => hw1 (h ▸ H.hbot l)
        rw [if_neg hl, if_neg hl, if_neg hne]⟩
  cases op with
  | whiteAB => exact haddEdge _ _ (by decide)
  | whiteBC => exact haddEdge _ _ (by decide)
  | whiteCA => exact haddEdge _ _ (by decide)
  | blackA  => exact haddPend _
  | blackB  => exact haddPend _
  | blackC  => exact haddPend _

private def iso_delVertex_delConnect_nil (G : ActiveGraph Nat) (v : Nat)
    (hsub : ∀ u ∈ ([] : List Nat), u ∈ G.verts.erase v) :
    GraphIso (G.deleteVertex v) (G.deleteVertexAndConnect v [] hsub) :=
  GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => by simp [deleteVertex, deleteVertexAndConnect])

private def iso_delVertex_delConnect_single (G : ActiveGraph Nat) (v a : Nat)
    (hsub : ∀ u ∈ ([a] : List Nat), u ∈ G.verts.erase v) :
    GraphIso (G.deleteVertex v) (G.deleteVertexAndConnect v [a] hsub) :=
  GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => by
    dsimp only [deleteVertex, deleteVertexAndConnect]
    constructor
    · exact Or.inl
    · rintro (h | ⟨hne, h1, h2⟩)
      · exact h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        exact False.elim (hne (h1.trans h2.symm)))

/-- **Congruence of `Equiv6TermAll` under `applyOp6` (for ALL $k \ge 0$, including $k = 0$!).** -/
theorem equiv6TermAllStep_applyOp6 {H₁ H₂ : SixTermGraph} {k : Nat} {s : Fin 3}
    (hs : Equiv6TermAllStep k s H₁ H₂) (op : Op6) :
    Equiv6TermAll k s (applyOp6 H₁ op) (applyOp6 H₂ op) := by
  cases hs with
  | iso e ht hb =>
    rcases iso_applyOp6_of_iso e ht hb op with ⟨e', ht', hb'⟩
    exact ReflTransGen.single (.iso e' ht' hb')
  | isolated _ v hv hnt hN =>
    rcases delConnect_comm_applyOp6 H₁ v [] hv hnt hN op with ⟨hv', hnt', hN', e1, ht1, hb1⟩
    let HdelC : SixTermGraph :=
      { G := H₁.G.deleteVertexAndConnect v [] (hasExactNeighbors_subset_erase hN),
        top := H₁.top, bot := H₁.bot,
        htop := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩,
        hbot := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let Hdel : SixTermGraph :=
      { G := H₁.G.deleteVertex v,
        top := H₁.top, bot := H₁.bot,
        htop := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩,
        hbot := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let e0 := iso_delVertex_delConnect_nil (applyOp6 H₁ op).G v (hasExactNeighbors_subset_erase hN')
    rcases iso_applyOp6_of_iso (H₁ := HdelC) (H₂ := Hdel)
      (iso_delVertex_delConnect_nil H₁.G v (hasExactNeighbors_subset_erase hN)).symm
      (fun _ => rfl) (fun _ => rfl) op with ⟨e2, ht2, hb2⟩
    refine ReflTransGen.head (.isolated (applyOp6 H₁ op) v hv' hnt' hN') (ReflTransGen.single ?_)
    exact .iso ((e0.trans e1).trans e2)
      (fun i => by
        dsimp only [GraphIso.trans, e0, iso_delVertex_delConnect_nil, GraphIso.ofSameVerts, id]
        rw [ht1 i, ht2 i])
      (fun i => by
        dsimp only [GraphIso.trans, e0, iso_delVertex_delConnect_nil, GraphIso.ofSameVerts, id]
        rw [hb1 i, hb2 i])
  | deadEnd _ v a hv hnt hN =>
    rcases delConnect_comm_applyOp6 H₁ v [a] hv hnt hN op with ⟨hv', hnt', hN', e1, ht1, hb1⟩
    let HdelC : SixTermGraph :=
      { G := H₁.G.deleteVertexAndConnect v [a] (hasExactNeighbors_subset_erase hN),
        top := H₁.top, bot := H₁.bot,
        htop := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩,
        hbot := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let Hdel : SixTermGraph :=
      { G := H₁.G.deleteVertex v,
        top := H₁.top, bot := H₁.bot,
        htop := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩,
        hbot := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let e0 := iso_delVertex_delConnect_single (applyOp6 H₁ op).G v a (hasExactNeighbors_subset_erase hN')
    rcases iso_applyOp6_of_iso (H₁ := HdelC) (H₂ := Hdel)
      (iso_delVertex_delConnect_single H₁.G v a (hasExactNeighbors_subset_erase hN)).symm
      (fun _ => rfl) (fun _ => rfl) op with ⟨e2, ht2, hb2⟩
    refine ReflTransGen.head (.deadEnd (applyOp6 H₁ op) v a hv' hnt' hN') (ReflTransGen.single ?_)
    exact .iso ((e0.trans e1).trans e2)
      (fun i => by
        dsimp only [GraphIso.trans, e0, iso_delVertex_delConnect_single, GraphIso.ofSameVerts, id]
        rw [ht1 i, ht2 i])
      (fun i => by
        dsimp only [GraphIso.trans, e0, iso_delVertex_delConnect_single, GraphIso.ofSameVerts, id]
        rw [hb1 i, hb2 i])
  | series _ v a b hv hnt hab hN =>
    rcases delConnect_comm_applyOp6 H₁ v [a, b] hv hnt hN op with ⟨hv', hnt', hN', e1, ht1, hb1⟩
    exact ReflTransGen.head (.series (applyOp6 H₁ op) v a b hv' hnt' hab hN')
      (ReflTransGen.single (.iso e1 ht1 hb1))
  | wyeDelta _ v a b c hv hnt hab hbc hca hN =>
    rcases delConnect_comm_applyOp6 H₁ v [a, b, c] hv hnt hN op with ⟨hv', hnt', hN', e1, ht1, hb1⟩
    exact ReflTransGen.head (.wyeDelta (applyOp6 H₁ op) v a b c hv' hnt' hab hbc hca hN')
      (ReflTransGen.single (.iso e1 ht1 hb1))
  | wyeDelta_rev _ v a b c hv hnt hab hbc hca hN hguard =>
    rcases delConnect_comm_applyOp6 H₂ v [a, b, c] hv hnt hN op with ⟨hv', hnt', hN', e1, ht1, hb1⟩
    have ha : a ∈ H₂.G.verts := (H₂.G.supported ((hN a).mpr (by simp))).2
    have hb : b ∈ H₂.G.verts := (H₂.G.supported ((hN b).mpr (by simp))).2
    have hc : c ∈ H₂.G.verts := (H₂.G.supported ((hN c).mpr (by simp))).2
    have hguard' : k = 0 → ¬ k0Eqv (applyOp6 H₂ op) s a b ∧ ¬ k0Eqv (applyOp6 H₂ op) s b c ∧ ¬ k0Eqv (applyOp6 H₂ op) s c a := by
      intro hk0
      have ⟨h1, h2, h3⟩ := hguard hk0
      exact ⟨fun h => h1 (k0Eqv_applyOp6_refine H₂ op s ha hb h),
             fun h => h2 (k0Eqv_applyOp6_refine H₂ op s hb hc h),
             fun h => h3 (k0Eqv_applyOp6_refine H₂ op s hc ha h)⟩
    have ht1' : ∀ i, e1.symm.toFun ((applyOp6 _ op).top i) = (applyOp6 H₂ op).top i := fun i => by
      dsimp only [GraphIso.symm]; rw [← ht1 i, e1.left_inv ((mem_erase_nodup_iff (applyOp6 H₂ op).G.nodup).mpr ⟨(hnt'.1 i).symm, (applyOp6 H₂ op).htop i⟩)]
    have hb1' : ∀ i, e1.symm.toFun ((applyOp6 _ op).bot i) = (applyOp6 H₂ op).bot i := fun i => by
      dsimp only [GraphIso.symm]; rw [← hb1 i, e1.left_inv ((mem_erase_nodup_iff (applyOp6 H₂ op).G.nodup).mpr ⟨(hnt'.2 i).symm, (applyOp6 H₂ op).hbot i⟩)]
    exact ReflTransGen.head (.iso e1.symm ht1' hb1')
      (ReflTransGen.single (.wyeDelta_rev (applyOp6 H₂ op) v a b c hv' hnt' hab hbc hca hN' hguard'))

/-- Multi-step congruence of `Equiv6TermAll k s` under `applyOp6`. -/
theorem equiv6TermAll_applyOp6 {H₁ H₂ : SixTermGraph} {k : Nat} {s : Fin 3}
    (heq : Equiv6TermAll k s H₁ H₂) (op : Op6) :
    Equiv6TermAll k s (applyOp6 H₁ op) (applyOp6 H₂ op) := by
  induction heq with
  | refl => exact .refl
  | head hs _ ih => exact (equiv6TermAllStep_applyOp6 hs op).trans ih

/-- Reverse Y-Δ soundness: if `v` has 3 distinct neighbors `a, b, c` in `G`, then
    `IsYDeltaReducible G` implies `IsYDeltaReducible (G.deleteVertexAndConnect v [a, b, c] _)`,
    even if some triangle edges among `{a, b, c}` already existed in `G` (parallel-edge Δ-Y). -/
theorem isYDeltaReducible_of_wyeDelta_rev (G : ActiveGraph Nat) (v a b c : Nat)
    (hv : v ∈ G.verts) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hN : G.HasExactNeighbors v [a, b, c])
    (hr : IsYDeltaReducible G) :
    IsYDeltaReducible (G.deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN)) := by
  let G1 := G.deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN)
  have hsub := hasExactNeighbors_subset_erase hN
  have ha1 : a ∈ G1.verts := hsub a (by simp)
  have hb1 : b ∈ G1.verts := hsub b (by simp)
  have hc1 : c ∈ G1.verts := hsub c (by simp)
  have hadj_ab : G1.adj a b := Or.inr ⟨hab, by simp, by simp⟩
  have hadj_bc : G1.adj b c := Or.inr ⟨hbc, by simp, by simp⟩
  have hadj_ca : G1.adj c a := Or.inr ⟨hca, by simp, by simp⟩
  let w := freshNat G.verts
  have hwG : w ∉ G.verts := freshNat_not_mem G.verts
  have hw1 : w ∉ G1.verts := fun h => hwG ((mem_erase_nodup_iff G.nodup).mp h).2
  let G1' := GraphIso.deltaWyeGraph G1 w a b c hw1 ha1 hb1 hc1
  have hstep : YDeltaStep G1 G1' :=
    YDeltaStep.deltaWye G1 G1' w a b c hw1 ha1 hb1 hc1 hadj_ab hadj_bc hadj_ca rfl (fun _ _ => Iff.rfl)
  let Gsub : ActiveGraph Nat :=
    { verts := G.verts
      nodup := G.nodup
      adj := fun x y => x ∈ G.verts ∧ y ∈ G.verts ∧
        G1'.adj (if x = v then w else x) (if y = v then w else y)
      symm := fun {x y} ⟨hx, hy, h⟩ => ⟨hy, hx, G1'.symm h⟩
      loopless := fun x ⟨_, _, h⟩ => G1'.loopless _ h
      supported := fun {x y} ⟨hx, hy, _⟩ => ⟨hx, hy⟩ }
  have hsub_le : ∀ x y, Gsub.adj x y → G.adj x y := by
    intro x y ⟨hx, hy, hadj⟩
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · subst hxv; subst hyv; exact False.elim (G1'.loopless _ hadj)
    · subst hxv; rw [if_pos rfl, if_neg hyv] at hadj
      have hyw : y ≠ w := fun h => hwG (h ▸ hy)
      rcases hadj with ⟨_, hyS⟩ | ⟨hwy, _⟩ | ⟨hG1, _⟩
      · exact (hN y).mpr hyS
      · exact False.elim (hyw hwy)
      · exact False.elim (hw1 (G1.supported hG1).1)
    · subst hyv; rw [if_neg hxv, if_pos rfl] at hadj
      have hxw : x ≠ w := fun h => hwG (h ▸ hx)
      rcases hadj with ⟨hxw', _⟩ | ⟨_, hxS⟩ | ⟨hG1, _⟩
      · exact False.elim (hxw hxw')
      · exact G.symm ((hN x).mpr hxS)
      · exact False.elim (hw1 (G1.supported hG1).2)
    · rw [if_neg hxv, if_neg hyv] at hadj
      have hxw : x ≠ w := fun h => hwG (h ▸ hx)
      have hyw : y ≠ w := fun h => hwG (h ▸ hy)
      rcases hadj with ⟨hxw', _⟩ | ⟨hyw', _⟩ | ⟨hG1, hnot⟩
      · exact False.elim (hxw hxw')
      · exact False.elim (hyw hyw')
      · rcases hG1 with ⟨_, _, hG⟩ | ⟨_, hxS, hyS⟩
        · exact hG
        · exact False.elim (hnot ⟨hxS, hyS⟩)
  have hmin : IsMinor Gsub G := isMinor_of_spanning_subgraph rfl hsub_le
  have hr_sub : IsYDeltaReducible Gsub :=
    isYDeltaReducible_of_isMinor (fun l => ⟨freshNat l, freshNat_not_mem l⟩) hmin hr
  have hiso : GraphIso Gsub G1' :=
    { toFun := fun x => if x = v then w else x
      invFun := fun y => if y = w then v else y
      left_inv := fun {x} hx => by
        by_cases hxv : x = v
        · simp [hxv]
        · have hxw : x ≠ w := fun h => hwG (h ▸ hx)
          simp [hxv, hxw]
      right_inv := fun {y} hy => by
        rcases List.mem_cons.mp hy with rfl | hy1
        · simp
        · have hyw : y ≠ w := fun h => hw1 (h ▸ hy1)
          have hyv : y ≠ v := ((mem_erase_nodup_iff G.nodup).mp hy1).1
          simp [hyw, hyv]
      map_mem := fun {x} hx => by
        by_cases hxv : x = v
        · rw [if_pos hxv]; exact List.mem_cons_self
        · rw [if_neg hxv]
          exact List.mem_cons_of_mem w ((mem_erase_nodup_iff G.nodup).mpr ⟨hxv, hx⟩)
      inv_mem := fun {y} hy => by
        rcases List.mem_cons.mp hy with rfl | hy1
        · rw [if_pos rfl]; exact hv
        · have hyw : y ≠ w := fun h => hw1 (h ▸ hy1)
          rw [if_neg hyw]; exact ((mem_erase_nodup_iff G.nodup).mp hy1).2
      map_adj := fun {x y} hx hy => by
        dsimp only [Gsub]; exact ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩ }
  exact ReflTransGen.head hstep (isYDeltaReducible_of_graphIso hiso.symm hr_sub)

/-! #### Gluing Soundness for $k \ge 1$ (`glueTorus6`) -/

private theorem hasExactNeighbors_glueTorus6_nonTerm (H : SixTermGraph) (v : Nat) (S : List Nat)
    (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v) (hN : H.G.HasExactNeighbors v S)
    (k : Nat) (s : Fin 3) :
    (glueTorus6 H k s).HasExactNeighbors v S := by
  intro u
  have hltv : v < freshNat H.G.verts := lt_freshNat_of_mem hv
  have hneq_lv : ∀ (r : Nat) (i : Fin 3), v ≠ layerVert6 H k s r i := by
    intro r i; dsimp only [layerVert6]
    split
    · exact hnt.2 i
    · split
      · exact hnt.1 _
      · omega
  dsimp only [glueTorus6, hbotAdj6]
  constructor
  · rintro (hG | ⟨_, r, _, i, b, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
    · exact (hN u).mp hG
    · exact False.elim (hneq_lv r i h1)
    · exact False.elim (hneq_lv (r + 1) _ h2)
  · intro hu; exact Or.inl ((hN u).mpr hu)

private def glueTorus6_iso_of_iso {H₁ H₂ : SixTermGraph} (e : GraphIso H₁.G H₂.G)
    (ht : ∀ i : Fin 3, e.toFun (H₁.top i) = H₂.top i)
    (hb : ∀ i : Fin 3, e.toFun (H₁.bot i) = H₂.bot i)
    (k : Nat) (s : Fin 3) :
    GraphIso (glueTorus6 H₁ k s) (glueTorus6 H₂ k s) :=
  let b1 := freshNat H₁.G.verts
  let b2 := freshNat H₂.G.verts
  let toF : Nat → Nat := fun u => if u < b1 then e.toFun u else b2 + (u - b1)
  let invF : Nat → Nat := fun u => if u < b2 then e.invFun u else b1 + (u - b2)
  have hmem1 : ∀ u, u ∈ (glueTorus6 H₁ k s).verts ↔ u ∈ H₁.G.verts ∨ ∃ t < 3 * (k - 1), u = b1 + t := by
    intro u; dsimp only [glueTorus6]; rw [List.mem_append, List.mem_map]; simp only [List.mem_range]
    constructor
    · rintro (hu | ⟨t, ht', rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht', by omega⟩
    · rintro (hu | ⟨t, ht', rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht', by omega⟩
  have hmem2 : ∀ u, u ∈ (glueTorus6 H₂ k s).verts ↔ u ∈ H₂.G.verts ∨ ∃ t < 3 * (k - 1), u = b2 + t := by
    intro u; dsimp only [glueTorus6]; rw [List.mem_append, List.mem_map]; simp only [List.mem_range]
    constructor
    · rintro (hu | ⟨t, ht', rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht', by omega⟩
    · rintro (hu | ⟨t, ht', rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht', by omega⟩
  have hto_lv : ∀ (r : Nat) (i : Fin 3), toF (layerVert6 H₁ k s r i) = layerVert6 H₂ k s r i := by
    intro r i; dsimp only [layerVert6, toF]
    split
    · rw [if_pos (lt_freshNat_of_mem (H₁.hbot i))]; exact hb i
    · split
      · rw [if_pos (lt_freshNat_of_mem (H₁.htop _))]; exact ht _
      · have hge : ¬ (b1 + 3 * (r - 1) + i.val < b1) := by omega
        rw [if_neg hge]; omega
  have hleft : ∀ {x}, x ∈ (glueTorus6 H₁ k s).verts → invF (toF x) = x := fun {x} hx => by
    rcases (hmem1 x).mp hx with hxH | ⟨t, _, rfl⟩
    · dsimp only [toF, invF]
      rw [if_pos (lt_freshNat_of_mem hxH), if_pos (lt_freshNat_of_mem (e.map_mem hxH)), e.left_inv hxH]
    · dsimp only [toF, invF]
      have h1 : ¬ (b1 + t < b1) := by omega
      rw [if_neg h1]
      have h2 : ¬ (b2 + (b1 + t - b1) < b2) := by omega
      rw [if_neg h2]; omega
  have hright : ∀ {y}, y ∈ (glueTorus6 H₂ k s).verts → toF (invF y) = y := fun {y} hy => by
    rcases (hmem2 y).mp hy with hyH | ⟨t, _, rfl⟩
    · dsimp only [toF, invF]
      rw [if_pos (lt_freshNat_of_mem hyH), if_pos (lt_freshNat_of_mem (e.inv_mem hyH)), e.right_inv hyH]
    · dsimp only [toF, invF]
      have h1 : ¬ (b2 + t < b2) := by omega
      rw [if_neg h1]
      have h2 : ¬ (b1 + (b2 + t - b2) < b1) := by omega
      rw [if_neg h2]; omega
  have hto_inj : ∀ {x y}, x ∈ (glueTorus6 H₁ k s).verts → y ∈ (glueTorus6 H₁ k s).verts →
      toF x = toF y → x = y := fun hx hy h => by
    have := congrArg invF h; rwa [hleft hx, hleft hy] at this
  { toFun := toF
    invFun := invF
    left_inv := hleft
    right_inv := hright
    map_mem := fun {x} hx => by
      rcases (hmem1 x).mp hx with hxH | ⟨t, ht', rfl⟩
      · exact (hmem2 _).mpr (Or.inl (by dsimp only [toF]; rw [if_pos (lt_freshNat_of_mem hxH)]; exact e.map_mem hxH))
      · exact (hmem2 _).mpr (Or.inr ⟨t, ht', by dsimp only [toF]; rw [if_neg (by omega)]; omega⟩)
    inv_mem := fun {y} hy => by
      rcases (hmem2 y).mp hy with hyH | ⟨t, ht', rfl⟩
      · exact (hmem1 _).mpr (Or.inl (by dsimp only [invF]; rw [if_pos (lt_freshNat_of_mem hyH)]; exact e.inv_mem hyH))
      · exact (hmem1 _).mpr (Or.inr ⟨t, ht', by dsimp only [invF]; rw [if_neg (by omega)]; omega⟩)
    map_adj := fun {x y} hx hy => by
      have hlv_eq : ∀ (z : Nat) (hz : z ∈ (glueTorus6 H₁ k s).verts) (r : Nat) (hr : r ≤ k) (i : Fin 3),
          z = layerVert6 H₁ k s r i ↔ toF z = layerVert6 H₂ k s r i := by
        intro z hz r hr i
        constructor
        · intro h; rw [h, hto_lv]
        · intro h
          have hmem_lv : layerVert6 H₁ k s r i ∈ (glueTorus6 H₁ k s).verts := by
            dsimp only [layerVert6]
            split; · exact (hmem1 _).mpr (Or.inl (H₁.hbot i))
            · split; · exact (hmem1 _).mpr (Or.inl (H₁.htop _))
              · exact (hmem1 _).mpr (Or.inr ⟨3 * (r - 1) + i.val, by omega, by omega⟩)
          exact hto_inj hz hmem_lv (h.trans (hto_lv r i).symm)
      dsimp only [glueTorus6, hbotAdj6]
      constructor
      · rintro (hG | ⟨hne, r, hr, i, b, h⟩)
        · have hxH := (H₁.G.supported hG).1
          have hyH := (H₁.G.supported hG).2
          left; dsimp only [toF]
          rw [if_pos (lt_freshNat_of_mem hxH), if_pos (lt_freshNat_of_mem hyH)]
          exact (e.map_adj hxH hyH).mp hG
        · right; refine ⟨fun heq => hne (hto_inj hx hy heq), r, hr, i, b, ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hto_lv _ _, hto_lv _ _⟩
          · exact Or.inr ⟨hto_lv _ _, hto_lv _ _⟩
      · rintro (hG | ⟨hne, r, hr, i, b, h⟩)
        · rcases (hmem1 x).mp hx with hxH | ⟨tx, _, rfl⟩
          · rcases (hmem1 y).mp hy with hyH | ⟨ty, _, rfl⟩
            · left; dsimp only [toF] at hG
              rw [if_pos (lt_freshNat_of_mem hxH), if_pos (lt_freshNat_of_mem hyH)] at hG
              exact (e.map_adj hxH hyH).mpr hG
            · exfalso
              have hy2 := lt_freshNat_of_mem (H₂.G.supported hG).2
              dsimp only [toF] at hy2; rw [if_neg (by omega)] at hy2; omega
          · exfalso
            have hx2 := lt_freshNat_of_mem (H₂.G.supported hG).1
            dsimp only [toF] at hx2; rw [if_neg (by omega)] at hx2; omega
        · right; refine ⟨fun heq => hne (heq ▸ rfl), r, hr, i, b, ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(hlv_eq x hx r (by omega) i).mpr h1, (hlv_eq y hy (r + 1) (by omega) _).mpr h2⟩
          · exact Or.inr ⟨(hlv_eq y hy r (by omega) i).mpr h1, (hlv_eq x hx (r + 1) (by omega) _).mpr h2⟩ }

private def glueTorus6_delConnect_iso (H : SixTermGraph) (v : Nat) (S : List Nat)
    (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v) (hN : H.G.HasExactNeighbors v S)
    (k : Nat) (s : Fin 3) :
    let Hdel : SixTermGraph :=
      { G := H.G.deleteVertexAndConnect v S (hasExactNeighbors_subset_erase hN)
        top := H.top, bot := H.bot
        htop := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
        hbot := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
        htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
    GraphIso
      ((glueTorus6 H k s).deleteVertexAndConnect v S
        (hasExactNeighbors_subset_erase (hasExactNeighbors_glueTorus6_nonTerm H v S hv hnt hN k s)))
      (glueTorus6 Hdel k s) := by
  intro Hdel
  let G1 := (glueTorus6 H k s).deleteVertexAndConnect v S
    (hasExactNeighbors_subset_erase (hasExactNeighbors_glueTorus6_nonTerm H v S hv hnt hN k s))
  let b1 := freshNat H.G.verts
  let b2 := freshNat Hdel.G.verts
  let toF : Nat → Nat := fun u => if u < b1 then u else b2 + (u - b1)
  let invF : Nat → Nat := fun u => if u < b2 then u else b1 + (u - b2)
  have hmem1 : ∀ u, u ∈ G1.verts ↔ (u ≠ v ∧ u ∈ H.G.verts) ∨ ∃ t < 3 * (k - 1), u = b1 + t := by
    intro u
    have h1 : u ∈ G1.verts ↔ u ∈ (glueTorus6 H k s).verts.erase v := Iff.rfl
    rw [h1, mem_erase_nodup_iff (glueTorus6 H k s).nodup]
    dsimp only [glueTorus6]; rw [List.mem_append, List.mem_map]; simp only [List.mem_range]
    have hltv : v < b1 := lt_freshNat_of_mem hv
    constructor
    · rintro ⟨huv, huH | ⟨t, ht', rfl⟩⟩; exact Or.inl ⟨huv, huH⟩; exact Or.inr ⟨t, ht', by omega⟩
    · rintro (⟨huv, huH⟩ | ⟨t, ht', rfl⟩); exact ⟨huv, Or.inl huH⟩; exact ⟨by omega, Or.inr ⟨t, ht', by omega⟩⟩
  have hmem2 : ∀ u, u ∈ (glueTorus6 Hdel k s).verts ↔ (u ≠ v ∧ u ∈ H.G.verts) ∨ ∃ t < 3 * (k - 1), u = b2 + t := by
    intro u
    dsimp only [glueTorus6]; rw [List.mem_append, List.mem_map]; simp only [List.mem_range]
    have hd : u ∈ Hdel.G.verts ↔ u ≠ v ∧ u ∈ H.G.verts := mem_erase_nodup_iff H.G.nodup
    rw [hd]
    constructor
    · rintro (hu | ⟨t, ht', rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht', by omega⟩
    · rintro (hu | ⟨t, ht', rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht', by omega⟩
  have hto_lv : ∀ (r : Nat) (i : Fin 3), toF (layerVert6 H k s r i) = layerVert6 Hdel k s r i := by
    intro r i; dsimp only [layerVert6, toF]
    split
    · rw [if_pos (lt_freshNat_of_mem (H.hbot i))]
    · split
      · rw [if_pos (lt_freshNat_of_mem (H.htop _))]
      · have hge : ¬ (b1 + 3 * (r - 1) + i.val < b1) := by omega
        rw [if_neg hge]; omega
  have hleft : ∀ {x}, x ∈ G1.verts → invF (toF x) = x := fun {x} hx => by
    rcases (hmem1 x).mp hx with ⟨hxv, hxH⟩ | ⟨t, _, rfl⟩
    · have hxD : x ∈ Hdel.G.verts := (mem_erase_nodup_iff H.G.nodup).mpr ⟨hxv, hxH⟩
      dsimp only [toF, invF]
      rw [if_pos (lt_freshNat_of_mem hxH), if_pos (lt_freshNat_of_mem hxD)]
    · dsimp only [toF, invF]
      have h1 : ¬ (b1 + t < b1) := by omega
      rw [if_neg h1]
      have h2 : ¬ (b2 + (b1 + t - b1) < b2) := by omega
      rw [if_neg h2]; omega
  have hright : ∀ {y}, y ∈ (glueTorus6 Hdel k s).verts → toF (invF y) = y := fun {y} hy => by
    rcases (hmem2 y).mp hy with ⟨hyv, hyH⟩ | ⟨t, _, rfl⟩
    · have hyD : y ∈ Hdel.G.verts := (mem_erase_nodup_iff H.G.nodup).mpr ⟨hyv, hyH⟩
      dsimp only [toF, invF]
      rw [if_pos (lt_freshNat_of_mem hyD), if_pos (lt_freshNat_of_mem hyH)]
    · dsimp only [toF, invF]
      have h1 : ¬ (b2 + t < b2) := by omega
      rw [if_neg h1]
      have h2 : ¬ (b1 + (b2 + t - b2) < b1) := by omega
      rw [if_neg h2]; omega
  have hto_inj : ∀ {x y}, x ∈ G1.verts → y ∈ G1.verts → toF x = toF y → x = y := fun hx hy h => by
    have := congrArg invF h; rwa [hleft hx, hleft hy] at this
  have hS_lt1 : ∀ u ∈ S, u < b1 := fun u hu => lt_freshNat_of_mem (H.G.supported ((hN u).mpr hu)).2
  have hS_lt2 : ∀ u ∈ S, u < b2 := fun u hu => lt_freshNat_of_mem (hasExactNeighbors_subset_erase hN u hu)
  exact
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_mem := fun {x} hx => by
        rcases (hmem1 x).mp hx with ⟨hxv, hxH⟩ | ⟨t, ht', rfl⟩
        · exact (hmem2 _).mpr (Or.inl (by dsimp only [toF]; rw [if_pos (lt_freshNat_of_mem hxH)]; exact ⟨hxv, hxH⟩))
        · exact (hmem2 _).mpr (Or.inr ⟨t, ht', by dsimp only [toF]; rw [if_neg (by omega)]; omega⟩)
      inv_mem := fun {y} hy => by
        rcases (hmem2 y).mp hy with ⟨hyv, hyH⟩ | ⟨t, ht', rfl⟩
        · have hyD : y ∈ Hdel.G.verts := (mem_erase_nodup_iff H.G.nodup).mpr ⟨hyv, hyH⟩
          exact (hmem1 _).mpr (Or.inl (by dsimp only [invF]; rw [if_pos (lt_freshNat_of_mem hyD)]; exact ⟨hyv, hyH⟩))
        · exact (hmem1 _).mpr (Or.inr ⟨t, ht', by dsimp only [invF]; rw [if_neg (by omega)]; omega⟩)
      map_adj := fun {x y} hx hy => by
        have hlv_eq : ∀ (z : Nat) (hz : z ∈ G1.verts) (r : Nat) (hr : r ≤ k) (i : Fin 3),
            z = layerVert6 H k s r i ↔ toF z = layerVert6 Hdel k s r i := by
          intro z hz r hr i
          constructor
          · intro h; rw [h, hto_lv]
          · intro h
            have hmem_lv : layerVert6 H k s r i ∈ G1.verts := by
              dsimp only [layerVert6]
              split; · exact (hmem1 _).mpr (Or.inl ⟨(hnt.2 i).symm, H.hbot i⟩)
              · split; · exact (hmem1 _).mpr (Or.inl ⟨(hnt.1 _).symm, H.htop _⟩)
                · exact (hmem1 _).mpr (Or.inr ⟨3 * (r - 1) + i.val, by omega, by omega⟩)
            exact hto_inj hz hmem_lv (h.trans (hto_lv r i).symm)
        dsimp only [G1, deleteVertexAndConnect, glueTorus6, hbotAdj6, Hdel]
        constructor
        · rintro (⟨hxv, hyv, hG | ⟨hne, r, hr, i, b, h⟩⟩ | ⟨hxy, hxS, hyS⟩)
          · have hxH := (H.G.supported hG).1
            have hyH := (H.G.supported hG).2
            left; left; dsimp only [toF]
            rw [if_pos (lt_freshNat_of_mem hxH), if_pos (lt_freshNat_of_mem hyH)]
            exact ⟨hxv, hyv, hG⟩
          · right; refine ⟨fun heq => hne (hto_inj hx hy heq), r, hr, i, b, ?_⟩
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hto_lv _ _, hto_lv _ _⟩
            · exact Or.inr ⟨hto_lv _ _, hto_lv _ _⟩
          · left; right; dsimp only [toF]
            rw [if_pos (hS_lt1 x hxS), if_pos (hS_lt1 y hyS)]
            exact ⟨hxy, hxS, hyS⟩
        · rintro ((⟨hxv, hyv, hG⟩ | ⟨hxy, hxS, hyS⟩) | ⟨hne, r, hr, i, b, h⟩)
          · rcases (hmem1 x).mp hx with ⟨hxv', hxH⟩ | ⟨tx, _, rfl⟩
            · rcases (hmem1 y).mp hy with ⟨hyv', hyH⟩ | ⟨ty, _, rfl⟩
              · dsimp only [toF] at hG
                rw [if_pos (lt_freshNat_of_mem hxH), if_pos (lt_freshNat_of_mem hyH)] at hG
                exact Or.inl ⟨hxv', hyv', Or.inl hG⟩
              · exfalso
                have hyD : toF (b1 + ty) ∈ Hdel.G.verts :=
                  (mem_erase_nodup_iff H.G.nodup).mpr ⟨hyv, (H.G.supported hG).2⟩
                have hlt := lt_freshNat_of_mem hyD
                dsimp only [toF] at hlt; rw [if_neg (by omega)] at hlt; omega
            · exfalso
              have hxD : toF (b1 + tx) ∈ Hdel.G.verts :=
                (mem_erase_nodup_iff H.G.nodup).mpr ⟨hxv, (H.G.supported hG).1⟩
              have hlt := lt_freshNat_of_mem hxD
              dsimp only [toF] at hlt; rw [if_neg (by omega)] at hlt; omega
          · rcases (hmem1 x).mp hx with ⟨_, hxH⟩ | ⟨tx, _, rfl⟩
            · rcases (hmem1 y).mp hy with ⟨_, hyH⟩ | ⟨ty, _, rfl⟩
              · dsimp only [toF] at hxy hxS hyS
                rw [if_pos (lt_freshNat_of_mem hxH)] at hxy hxS
                rw [if_pos (lt_freshNat_of_mem hyH)] at hxy hyS
                exact Or.inr ⟨hxy, hxS, hyS⟩
              · exfalso; have hlt := hS_lt2 _ hyS
                dsimp only [toF] at hlt; rw [if_neg (by omega)] at hlt; omega
            · exfalso; have hlt := hS_lt2 _ hxS
              dsimp only [toF] at hlt; rw [if_neg (by omega)] at hlt; omega
          · have hxv : x ≠ v := ((mem_erase_nodup_iff (glueTorus6 H k s).nodup).mp hx).1
            have hyv : y ≠ v := ((mem_erase_nodup_iff (glueTorus6 H k s).nodup).mp hy).1
            left; refine ⟨hxv, hyv, Or.inr ⟨fun heq => hne (heq ▸ rfl), r, hr, i, b, ?_⟩⟩
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨(hlv_eq x hx r (by omega) i).mpr h1, (hlv_eq y hy (r + 1) (by omega) _).mpr h2⟩
            · exact Or.inr ⟨(hlv_eq y hy r (by omega) i).mpr h1, (hlv_eq x hx (r + 1) (by omega) _).mpr h2⟩ }

/-! #### Exact $k = 0$ Gluing Soundness (`glueTorus6_k0`) -/

private theorem k0Canon_eq_nonTerm_iff (H : SixTermGraph) (s : Fin 3) {v u : Nat}
    (hv : v ∈ H.G.verts) (hu : u ∈ H.G.verts) (hnt : IsNonTerm6 H v) :
    k0Canon H s u = v ↔ u = v := by
  constructor
  · intro h
    have heqv : k0Eqv H s v u := by
      rw [← k0Canon_eq_iff hv hu, k0Canon_of_nonTerm6 hnt]; exact h.symm
    exact k0Eqv_of_nonTerm6 hnt heqv
  · rintro rfl; exact k0Canon_of_nonTerm6 hnt

private theorem k0Eqv_of_same_terms {H₁ H₂ : SixTermGraph} (s : Fin 3)
    (ht : H₁.top = H₂.top) (hb : H₁.bot = H₂.bot) (u v : Nat) :
    k0Eqv H₁ s u v ↔ k0Eqv H₂ s u v := by
  have hstep : ∀ a b, k0Step H₁ s a b ↔ k0Step H₂ s a b := by
    intro a b; dsimp only [k0Step]; rw [ht, hb]
  constructor
  · intro h; induction h with
    | refl => exact .refl
    | head hs _ ih => exact ReflTransGen.head ((hstep _ _).mp hs) ih
  · intro h; induction h with
    | refl => exact .refl
    | head hs _ ih => exact ReflTransGen.head ((hstep _ _).mpr hs) ih

private theorem k0Eqv_map_iso {H₁ H₂ : SixTermGraph} (e : GraphIso H₁.G H₂.G)
    (ht : ∀ i : Fin 3, e.toFun (H₁.top i) = H₂.top i)
    (hb : ∀ i : Fin 3, e.toFun (H₁.bot i) = H₂.bot i)
    (s : Fin 3) {u v : Nat} (hu : u ∈ H₁.G.verts) (hv : v ∈ H₁.G.verts) :
    k0Eqv H₁ s u v ↔ k0Eqv H₂ s (e.toFun u) (e.toFun v) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @head a b c hstep _ ih =>
      rcases hstep with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ReflTransGen.head ⟨i, Or.inl ⟨hb i, ht _⟩⟩ (ih (H₁.htop _) hv)
      · exact ReflTransGen.head ⟨i, Or.inr ⟨hb i, ht _⟩⟩ (ih (H₁.hbot i) hv)
  · intro h
    have hinv : ∀ {a b}, a ∈ H₂.G.verts → b ∈ H₂.G.verts → k0Eqv H₂ s a b →
        k0Eqv H₁ s (e.invFun a) (e.invFun b) := by
      intro a b ha hb' hab
      induction hab with
      | refl => exact .refl
      | @head x y z hstep _ ih =>
        rcases hstep with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ReflTransGen.head
            ⟨i, Or.inl ⟨by rw [← hb i, e.left_inv (H₁.hbot i)], by rw [← ht _, e.left_inv (H₁.htop _)]⟩⟩
            (ih (H₂.htop _) hb')
        · exact ReflTransGen.head
            ⟨i, Or.inr ⟨by rw [← hb i, e.left_inv (H₁.hbot i)], by rw [← ht _, e.left_inv (H₁.htop _)]⟩⟩
            (ih (H₂.hbot i) hb')
    have h1 := hinv (e.map_mem hu) (e.map_mem hv) h
    rwa [e.left_inv hu, e.left_inv hv] at h1

private def glueTorus6_k0_iso_of_iso {H₁ H₂ : SixTermGraph} (e : GraphIso H₁.G H₂.G)
    (ht : ∀ i : Fin 3, e.toFun (H₁.top i) = H₂.top i)
    (hb : ∀ i : Fin 3, e.toFun (H₁.bot i) = H₂.bot i) (s : Fin 3) :
    GraphIso (glueTorus6_k0 H₁ s) (glueTorus6_k0 H₂ s) :=
  let toF : Nat → Nat := fun x => k0Canon H₂ s (e.toFun x)
  let invF : Nat → Nat := fun y => k0Canon H₁ s (e.invFun y)
  have hmem1 : ∀ {x}, x ∈ (glueTorus6_k0 H₁ s).verts → x ∈ H₁.G.verts ∧ k0Canon H₁ s x = x := by
    intro x hx
    dsimp only [glueTorus6_k0] at hx
    rw [mem_dedupNat, List.mem_map] at hx
    rcases hx with ⟨u, hu, rfl⟩
    exact ⟨k0Canon_mem hu, k0Canon_idemp hu⟩
  have hmem2 : ∀ {y}, y ∈ (glueTorus6_k0 H₂ s).verts → y ∈ H₂.G.verts ∧ k0Canon H₂ s y = y := by
    intro y hy
    dsimp only [glueTorus6_k0] at hy
    rw [mem_dedupNat, List.mem_map] at hy
    rcases hy with ⟨u, hu, rfl⟩
    exact ⟨k0Canon_mem hu, k0Canon_idemp hu⟩
  have hto_canon : ∀ {u}, u ∈ H₁.G.verts → toF (k0Canon H₁ s u) = k0Canon H₂ s (e.toFun u) := by
    intro u hu
    have hc := k0Canon_mem (H := H₁) (s := s) hu
    dsimp only [toF]
    rw [k0Canon_eq_iff (e.map_mem hc) (e.map_mem hu)]
    exact (k0Eqv_map_iso e ht hb s hc hu).mp k0Canon_eqv
  have hinv_canon : ∀ {v}, v ∈ H₂.G.verts → invF (k0Canon H₂ s v) = k0Canon H₁ s (e.invFun v) := by
    intro v hv
    have hc := k0Canon_mem (H := H₂) (s := s) hv
    dsimp only [invF]
    rw [k0Canon_eq_iff (e.inv_mem hc) (e.inv_mem hv)]
    have heqv : k0Eqv H₂ s (k0Canon H₂ s v) v := k0Canon_eqv
    exact (k0Eqv_map_iso e ht hb s (e.inv_mem hc) (e.inv_mem hv)).mpr
      (by rwa [e.right_inv hc, e.right_inv hv])
  { toFun := toF
    invFun := invF
    left_inv := fun {x} hx => by
      have ⟨hxH, hxc⟩ := hmem1 hx
      dsimp only [toF]
      rw [hinv_canon (e.map_mem hxH), e.left_inv hxH, hxc]
    right_inv := fun {y} hy => by
      have ⟨hyH, hyc⟩ := hmem2 hy
      dsimp only [invF]
      rw [hto_canon (e.inv_mem hyH), e.right_inv hyH, hyc]
    map_mem := fun {x} hx => by
      have ⟨hxH, _⟩ := hmem1 hx
      dsimp only [glueTorus6_k0, toF]
      rw [mem_dedupNat, List.mem_map]
      exact ⟨e.toFun x, e.map_mem hxH, rfl⟩
    inv_mem := fun {y} hy => by
      have ⟨hyH, _⟩ := hmem2 hy
      dsimp only [glueTorus6_k0, invF]
      rw [mem_dedupNat, List.mem_map]
      exact ⟨e.invFun y, e.inv_mem hyH, rfl⟩
    map_adj := fun {x y} hx hy => by
      have ⟨hxH, hxc⟩ := hmem1 hx
      have ⟨hyH, hyc⟩ := hmem1 hy
      dsimp only [glueTorus6_k0]
      constructor
      · rintro ⟨hne, u, w, hu, hw, rfl, rfl, hadj⟩
        refine ⟨fun heq => hne ?_, e.toFun u, e.toFun w, e.map_mem hu, e.map_mem hw,
          (hto_canon hu).symm, (hto_canon hw).symm, (e.map_adj hu hw).mp hadj⟩
        rw [hto_canon hu, hto_canon hw, k0Canon_eq_iff (e.map_mem hu) (e.map_mem hw)] at heq
        exact (k0Canon_eq_iff hu hw).mpr ((k0Eqv_map_iso e ht hb s hu hw).mpr heq)
      · rintro ⟨hne, u, w, hu, hw, hu_eq, hw_eq, hadj⟩
        refine ⟨fun heq => hne (heq ▸ rfl), e.invFun u, e.invFun w,
          e.inv_mem hu, e.inv_mem hw, ?_, ?_,
          (e.map_adj (e.inv_mem hu) (e.inv_mem hw)).mpr (by rwa [e.right_inv hu, e.right_inv hw])⟩
        · have := congrArg invF hu_eq
          rw [hinv_canon hu] at this
          dsimp only [toF] at this
          rw [hinv_canon (e.map_mem hxH), e.left_inv hxH, hxc] at this
          exact this
        · have := congrArg invF hw_eq
          rw [hinv_canon hw] at this
          dsimp only [toF] at this
          rw [hinv_canon (e.map_mem hyH), e.left_inv hyH, hyc] at this
          exact this }

private theorem hasExactNeighbors_glueTorus6_k0_nonTerm (H : SixTermGraph) (v : Nat) (S : List Nat)
    (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v) (hN : H.G.HasExactNeighbors v S) (s : Fin 3) :
    (glueTorus6_k0 H s).HasExactNeighbors v (dedupNat (S.map (k0Canon H s))) := by
  intro u
  dsimp only [glueTorus6_k0]
  rw [mem_dedupNat, List.mem_map]
  constructor
  · rintro ⟨_, a, b, haH, _, ha_eq, hb_eq, hadj⟩
    have hav : a = v := (k0Canon_eq_nonTerm_iff H s hv haH hnt).mp ha_eq
    subst hav
    exact ⟨b, (hN b).mp hadj, hb_eq⟩
  · rintro ⟨b, hbS, rfl⟩
    have hadj := (hN b).mpr hbS
    have hbH := (H.G.supported hadj).2
    have hbv : b ≠ v := fun h => H.G.loopless v (h ▸ hadj)
    have hne : v ≠ k0Canon H s b := fun h => hbv ((k0Canon_eq_nonTerm_iff H s hv hbH hnt).mp h.symm)
    exact ⟨hne, v, b, hv, hbH, k0Canon_of_nonTerm6 hnt, rfl, hadj⟩

private def glueTorus6_k0_delConnect_iso (H : SixTermGraph) (v : Nat) (S : List Nat)
    (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v) (hN : H.G.HasExactNeighbors v S)
    (s : Fin 3) :
    let Hdel : SixTermGraph :=
      { G := H.G.deleteVertexAndConnect v S (hasExactNeighbors_subset_erase hN)
        top := H.top, bot := H.bot
        htop := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
        hbot := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
        htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
    GraphIso
      ((glueTorus6_k0 H s).deleteVertexAndConnect v (dedupNat (S.map (k0Canon H s)))
        (hasExactNeighbors_subset_erase (hasExactNeighbors_glueTorus6_k0_nonTerm H v S hv hnt hN s)))
      (glueTorus6_k0 Hdel s) := by
  intro Hdel
  let S' := dedupNat (S.map (k0Canon H s))
  let G1 := (glueTorus6_k0 H s).deleteVertexAndConnect v S'
    (hasExactNeighbors_subset_erase (hasExactNeighbors_glueTorus6_k0_nonTerm H v S hv hnt hN s))
  let toF : Nat → Nat := fun x => k0Canon Hdel s x
  let invF : Nat → Nat := fun y => k0Canon H s y
  have heqv_iff : ∀ a b, k0Eqv H s a b ↔ k0Eqv Hdel s a b := k0Eqv_of_same_terms s rfl rfl
  have hmem1 : ∀ {x}, x ∈ G1.verts → x ≠ v ∧ x ∈ H.G.verts ∧ k0Canon H s x = x := by
    intro x hx
    have ⟨hxv, hxG⟩ := (mem_erase_nodup_iff (glueTorus6_k0 H s).nodup).mp hx
    dsimp only [glueTorus6_k0] at hxG
    rw [mem_dedupNat, List.mem_map] at hxG
    rcases hxG with ⟨u, hu, rfl⟩
    exact ⟨hxv, k0Canon_mem hu, k0Canon_idemp hu⟩
  have hmem2 : ∀ {y}, y ∈ (glueTorus6_k0 Hdel s).verts → y ≠ v ∧ y ∈ H.G.verts ∧ k0Canon Hdel s y = y := by
    intro y hy
    dsimp only [glueTorus6_k0] at hy
    rw [mem_dedupNat, List.mem_map] at hy
    rcases hy with ⟨u, hu, rfl⟩
    have hyD := k0Canon_mem (H := Hdel) (s := s) hu
    have ⟨hyv, hyH⟩ := (mem_erase_nodup_iff H.G.nodup).mp hyD
    exact ⟨hyv, hyH, k0Canon_idemp hu⟩
  have hto_canon : ∀ {u}, u ≠ v → u ∈ H.G.verts → toF (k0Canon H s u) = k0Canon Hdel s u := by
    intro u huv huH
    have huD : u ∈ Hdel.G.verts := (mem_erase_nodup_iff H.G.nodup).mpr ⟨huv, huH⟩
    have hcH := k0Canon_mem (H := H) (s := s) huH
    have hcv : k0Canon H s u ≠ v := fun h => huv ((k0Canon_eq_nonTerm_iff H s hv huH hnt).mp h)
    have hcD : k0Canon H s u ∈ Hdel.G.verts := (mem_erase_nodup_iff H.G.nodup).mpr ⟨hcv, hcH⟩
    dsimp only [toF]
    rw [k0Canon_eq_iff (H := Hdel) (s := s) hcD huD]
    exact (heqv_iff _ _).mp k0Canon_eqv
  have hinv_canon : ∀ {u}, u ≠ v → u ∈ H.G.verts → invF (k0Canon Hdel s u) = k0Canon H s u := by
    intro u huv huH
    have huD : u ∈ Hdel.G.verts := (mem_erase_nodup_iff H.G.nodup).mpr ⟨huv, huH⟩
    have hcD := k0Canon_mem (H := Hdel) (s := s) huD
    have ⟨_, hcH⟩ := (mem_erase_nodup_iff H.G.nodup).mp hcD
    dsimp only [invF]
    rw [k0Canon_eq_iff (H := H) (s := s) hcH huH]
    exact (heqv_iff _ _).mpr k0Canon_eqv
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun {x} hx => by
        have ⟨hxv, hxH, hxc⟩ := hmem1 hx
        dsimp only [toF]; rw [hinv_canon hxv hxH, hxc]
      right_inv := fun {y} hy => by
        have ⟨hyv, hyH, hyc⟩ := hmem2 hy
        dsimp only [invF]; rw [hto_canon hyv hyH, hyc]
      map_mem := fun {x} hx => by
        have ⟨hxv, hxH, _⟩ := hmem1 hx
        dsimp only [glueTorus6_k0, toF]
        rw [mem_dedupNat, List.mem_map]
        exact ⟨x, (mem_erase_nodup_iff H.G.nodup).mpr ⟨hxv, hxH⟩, rfl⟩
      inv_mem := fun {y} hy => by
        have ⟨hyv, hyH, _⟩ := hmem2 hy
        have hcv : k0Canon H s y ≠ v := fun h => hyv ((k0Canon_eq_nonTerm_iff H s hv hyH hnt).mp h)
        refine (mem_erase_nodup_iff (glueTorus6_k0 H s).nodup).mpr ⟨hcv, ?_⟩
        dsimp only [glueTorus6_k0, invF]
        rw [mem_dedupNat, List.mem_map]
        exact ⟨y, hyH, rfl⟩
      map_adj := fun {x y} hx hy => by
        have ⟨hxv, hxH, hxc⟩ := hmem1 hx
        have ⟨hyv, hyH, hyc⟩ := hmem1 hy
        have hne_to : x ≠ y → toF x ≠ toF y := fun hne heq => hne (by
          have := congrArg invF heq
          dsimp only [toF] at this
          rwa [hinv_canon hxv hxH, hxc, hinv_canon hyv hyH, hyc] at this)
        dsimp only [G1, deleteVertexAndConnect, glueTorus6_k0, S']
        constructor
        · rintro (⟨_, _, hne, a, b, haH, hbH, ha_eq, hb_eq, hadj⟩ | ⟨hxy, hxS, hyS⟩)
          · have hav : a ≠ v := fun h => hxv (by rw [← ha_eq, h, k0Canon_of_nonTerm6 hnt])
            have hbv : b ≠ v := fun h => hyv (by rw [← hb_eq, h, k0Canon_of_nonTerm6 hnt])
            refine ⟨hne_to hne, a, b,
              (mem_erase_nodup_iff H.G.nodup).mpr ⟨hav, haH⟩,
              (mem_erase_nodup_iff H.G.nodup).mpr ⟨hbv, hbH⟩,
              ?_, ?_, Or.inl ⟨hav, hbv, hadj⟩⟩
            · exact (hto_canon hav haH).symm.trans (congrArg toF ha_eq)
            · exact (hto_canon hbv hbH).symm.trans (congrArg toF hb_eq)
          · rw [mem_dedupNat, List.mem_map] at hxS hyS
            rcases hxS with ⟨a, haS, ha_eq⟩
            rcases hyS with ⟨b, hbS, hb_eq⟩
            have haD := hasExactNeighbors_subset_erase hN a haS
            have hbD := hasExactNeighbors_subset_erase hN b hbS
            have ⟨hav, haH⟩ := (mem_erase_nodup_iff H.G.nodup).mp haD
            have ⟨hbv, hbH⟩ := (mem_erase_nodup_iff H.G.nodup).mp hbD
            have hab : a ≠ b := fun h => hxy (by rw [← ha_eq, ← hb_eq, h])
            refine ⟨hne_to hxy, a, b, haD, hbD, ?_, ?_, Or.inr ⟨hab, haS, hbS⟩⟩
            · exact (hto_canon hav haH).symm.trans (congrArg toF ha_eq)
            · exact (hto_canon hbv hbH).symm.trans (congrArg toF hb_eq)
        · rintro ⟨hne, a, b, haD, hbD, ha_eq, hb_eq, (⟨hav, hbv, hadj⟩ | ⟨hab, haS, hbS⟩)⟩
          · have ⟨_, haH⟩ := (mem_erase_nodup_iff H.G.nodup).mp haD
            have ⟨_, hbH⟩ := (mem_erase_nodup_iff H.G.nodup).mp hbD
            left; refine ⟨hxv, hyv, fun h => hne (h ▸ rfl), a, b, haH, hbH, ?_, ?_, hadj⟩
            · have := congrArg invF ha_eq
              dsimp only [toF] at this
              have h1 := hinv_canon hav haH; have h2 := hinv_canon hxv hxH
              dsimp only [invF] at this h1 h2; rw [h1, h2, hxc] at this; exact this
            · have := congrArg invF hb_eq
              dsimp only [toF] at this
              have h1 := hinv_canon hbv hbH; have h2 := hinv_canon hyv hyH
              dsimp only [invF] at this h1 h2; rw [h1, h2, hyc] at this; exact this
          · have ⟨hav, haH⟩ := (mem_erase_nodup_iff H.G.nodup).mp haD
            have ⟨hbv, hbH⟩ := (mem_erase_nodup_iff H.G.nodup).mp hbD
            right; refine ⟨fun h => hne (h ▸ rfl), ?_, ?_⟩
            · rw [mem_dedupNat, List.mem_map]
              refine ⟨a, haS, ?_⟩
              have := congrArg invF ha_eq
              dsimp only [toF] at this
              have h1 := hinv_canon hav haH; have h2 := hinv_canon hxv hxH
              dsimp only [invF] at this h1 h2; rw [h1, h2, hxc] at this; exact this
            · rw [mem_dedupNat, List.mem_map]
              refine ⟨b, hbS, ?_⟩
              have := congrArg invF hb_eq
              dsimp only [toF] at this
              have h1 := hinv_canon hbv hbH; have h2 := hinv_canon hyv hyH
              dsimp only [invF] at this h1 h2; rw [h1, h2, hyc] at this; exact this }

/-- **Exact $k = 0$ Δ-Y / Y-Δ Gluing Soundness Theorem (`glueTorus6_k0_deltaY_sound`):**
    If a non-terminal degree-3 vertex `v` in `H` has neighbors `a, b, c` in three pairwise
    distinct `k0Eqv` equivalence classes, then contracting `v` into triangle `{a, b, c}`
    preserves BOTH `IsYDeltaReducible` and `HasToroidalForbiddenMinor` across `glueTorus6_k0`
    in BOTH directions! -/
theorem glueTorus6_k0_deltaY_sound (H : SixTermGraph) (v a b c : Nat) (s : Fin 3)
    (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
    (hN : H.G.HasExactNeighbors v [a, b, c])
    (hguard : ¬ k0Eqv H s a b ∧ ¬ k0Eqv H s b c ∧ ¬ k0Eqv H s c a) :
    let Hdel : SixTermGraph :=
      { G := H.G.deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN)
        top := H.top, bot := H.bot
        htop := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
        hbot := fun i => (mem_erase_nodup_iff H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
        htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
    (IsYDeltaReducible (glueTorus6_k0 H s) ↔ IsYDeltaReducible (glueTorus6_k0 Hdel s)) ∧
    (HasToroidalForbiddenMinor (glueTorus6_k0 H s) ↔ HasToroidalForbiddenMinor (glueTorus6_k0 Hdel s)) := by
  intro Hdel
  have haH : a ∈ H.G.verts := (H.G.supported ((hN a).mpr (by simp))).2
  have hbH : b ∈ H.G.verts := (H.G.supported ((hN b).mpr (by simp))).2
  have hcH : c ∈ H.G.verts := (H.G.supported ((hN c).mpr (by simp))).2
  let ca := k0Canon H s a
  let cb := k0Canon H s b
  let cc := k0Canon H s c
  have hcab : ca ≠ cb := fun h => hguard.1 ((k0Canon_eq_iff haH hbH).mp h)
  have hcbc : cb ≠ cc := fun h => hguard.2.1 ((k0Canon_eq_iff hbH hcH).mp h)
  have hcca : cc ≠ ca := fun h => hguard.2.2 ((k0Canon_eq_iff hcH haH).mp h)
  have hS'_eq : dedupNat ([a, b, c].map (k0Canon H s)) = [ca, cb, cc] := by
    simp only [List.map_cons, List.map_nil, dedupNat, List.elem_eq_mem, List.mem_cons,
      List.not_mem_nil, hcab, hcbc, hcca.symm, or_self, decide_false, Bool.false_eq_true, ↓reduceIte, ca, cb, cc]
  have hvG : v ∈ (glueTorus6_k0 H s).verts := by
    dsimp only [glueTorus6_k0]; rw [mem_dedupNat, List.mem_map]
    exact ⟨v, hv, k0Canon_of_nonTerm6 hnt⟩
  have hN_k0 : (glueTorus6_k0 H s).HasExactNeighbors v [ca, cb, cc] := by
    intro u
    dsimp only [glueTorus6_k0]
    constructor
    · rintro ⟨_, x, y, hxH, _, hx_eq, hy_eq, hadj⟩
      have hxv : x = v := (k0Canon_eq_nonTerm_iff H s hv hxH hnt).mp hx_eq
      subst hxv
      have hyS := (hN y).mp hadj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hyS ⊢
      rcases hyS with rfl | rfl | rfl
      · exact Or.inl hy_eq.symm
      · exact Or.inr (Or.inl hy_eq.symm)
      · exact Or.inr (Or.inr hy_eq.symm)
    · intro hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      have hmk : ∀ t, t ∈ [a, b, c] → u = k0Canon H s t →
          v ≠ u ∧ ∃ x y, x ∈ H.G.verts ∧ y ∈ H.G.verts ∧ k0Canon H s x = v ∧ k0Canon H s y = u ∧ H.G.adj x y := by
        intro t ht hu_eq; subst hu_eq
        have hadj := (hN t).mpr ht
        have htH := (H.G.supported hadj).2
        have htv : t ≠ v := fun h => H.G.loopless v (h ▸ hadj)
        have hne : v ≠ k0Canon H s t := fun h => htv ((k0Canon_eq_nonTerm_iff H s hv htH hnt).mp h.symm)
        exact ⟨hne, v, t, hv, htH, k0Canon_of_nonTerm6 hnt, rfl, hadj⟩
      rcases hu with rfl | rfl | rfl
      · exact hmk a (by simp) rfl
      · exact hmk b (by simp) rfl
      · exact hmk c (by simp) rfl
  have hstep : YDeltaStep (glueTorus6_k0 H s)
      ((glueTorus6_k0 H s).deleteVertexAndConnect v [ca, cb, cc] (hasExactNeighbors_subset_erase hN_k0)) :=
    YDeltaStep.wyeDelta (glueTorus6_k0 H s) v ca cb cc hvG hcab hcbc hcca hN_k0
  have hiso0 := glueTorus6_k0_delConnect_iso H v [a, b, c] hv hnt hN s
  have hsub0 := hasExactNeighbors_subset_erase (hasExactNeighbors_glueTorus6_k0_nonTerm H v [a, b, c] hv hnt hN s)
  have hiso1 : GraphIso
      ((glueTorus6_k0 H s).deleteVertexAndConnect v [ca, cb, cc] (hasExactNeighbors_subset_erase hN_k0))
      ((glueTorus6_k0 H s).deleteVertexAndConnect v (dedupNat ([a, b, c].map (k0Canon H s))) hsub0) :=
    GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => by dsimp only [deleteVertexAndConnect]; simp only [hS'_eq])
  have hiso_eq : GraphIso
      ((glueTorus6_k0 H s).deleteVertexAndConnect v [ca, cb, cc] (hasExactNeighbors_subset_erase hN_k0))
      (glueTorus6_k0 Hdel s) :=
    hiso1.trans hiso0
  constructor
  · constructor
    · intro hr
      exact isYDeltaReducible_of_graphIso hiso_eq.symm
        (isYDeltaReducible_of_wyeDelta_rev (glueTorus6_k0 H s) v ca cb cc hvG hcab hcbc hcca hN_k0 hr)
    · intro hr
      exact ReflTransGen.head hstep (isYDeltaReducible_of_graphIso hiso_eq hr)
  · rw [hasToroidalForbiddenMinor_ydeltaStep_iff hstep]
    exact ⟨hasToroidalForbiddenMinor_of_graphIso hiso_eq.symm,
           hasToroidalForbiddenMinor_of_graphIso hiso_eq⟩

/-- **Unified Gluing Soundness of `Equiv6TermAllStep` for ALL $k \ge 0$ (including $k = 0, 1, 2$!).** -/
theorem equiv6TermAllStep_glue_sound {H₁ H₂ : SixTermGraph} {k : Nat} {s : Fin 3}
    (hs : Equiv6TermAllStep k s H₁ H₂) :
    (IsYDeltaReducible (glueTorus6All H₂ k s) → IsYDeltaReducible (glueTorus6All H₁ k s)) ∧
    (HasToroidalForbiddenMinor (glueTorus6All H₂ k s) → HasToroidalForbiddenMinor (glueTorus6All H₁ k s)) := by
  have hof_step : ∀ {G1 G2 Gmid : ActiveGraph Nat},
      YDeltaStep G1 Gmid → GraphIso Gmid G2 →
      (IsYDeltaReducible G2 → IsYDeltaReducible G1) ∧
      (HasToroidalForbiddenMinor G2 → HasToroidalForbiddenMinor G1) := fun hst e =>
    ⟨fun hr => ReflTransGen.head hst (isYDeltaReducible_of_graphIso e hr),
     fun hm => (hasToroidalForbiddenMinor_ydeltaStep_iff hst).mpr (hasToroidalForbiddenMinor_of_graphIso e hm)⟩
  cases k with
  | zero =>
    dsimp only [glueTorus6All]
    cases hs with
    | iso e ht hb =>
      have eG := glueTorus6_k0_iso_of_iso e ht hb s
      exact ⟨isYDeltaReducible_of_graphIso eG, hasToroidalForbiddenMinor_of_graphIso eG⟩
    | isolated _ v hv hnt hN =>
      have hvG : v ∈ (glueTorus6_k0 H₁ s).verts := by
        dsimp only [glueTorus6_k0]; rw [mem_dedupNat, List.mem_map]
        exact ⟨v, hv, k0Canon_of_nonTerm6 hnt⟩
      have hN' : (glueTorus6_k0 H₁ s).HasExactNeighbors v [] := by
        intro u; simp only [List.not_mem_nil, iff_false]
        rintro ⟨_, a, b, haH, _, ha_eq, _, hadj⟩
        have hav := (k0Canon_eq_nonTerm_iff H₁ s hv haH hnt).mp ha_eq
        subst hav; exact List.not_mem_nil ((hN b).mp hadj)
      have hiso0 := glueTorus6_k0_delConnect_iso H₁ v [] hv hnt hN s
      have hiso1 := iso_delVertex_delConnect_nil (glueTorus6_k0 H₁ s) v
        (hasExactNeighbors_subset_erase (hasExactNeighbors_glueTorus6_k0_nonTerm H₁ v [] hv hnt hN s))
      let HdelC : SixTermGraph :=
        { G := H₁.G.deleteVertexAndConnect v [] (hasExactNeighbors_subset_erase hN)
          top := H₁.top, bot := H₁.bot
          htop := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩
          htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
      let Hdel : SixTermGraph :=
        { G := H₁.G.deleteVertex v
          top := H₁.top, bot := H₁.bot
          htop := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩
          htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
      have hiso2 := glueTorus6_k0_iso_of_iso (H₁ := HdelC) (H₂ := Hdel)
        (iso_delVertex_delConnect_nil H₁.G v (hasExactNeighbors_subset_erase hN)).symm
        (fun _ => rfl) (fun _ => rfl) s
      exact hof_step (YDeltaStep.isolated _ v hvG hN') ((hiso1.trans hiso0).trans hiso2)
    | deadEnd _ v a hv hnt hN =>
      have hvG : v ∈ (glueTorus6_k0 H₁ s).verts := by
        dsimp only [glueTorus6_k0]; rw [mem_dedupNat, List.mem_map]
        exact ⟨v, hv, k0Canon_of_nonTerm6 hnt⟩
      have hN' : (glueTorus6_k0 H₁ s).HasExactNeighbors v [k0Canon H₁ s a] := by
        intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨_, x, y, hxH, _, hx_eq, hy_eq, hadj⟩
          have hxv := (k0Canon_eq_nonTerm_iff H₁ s hv hxH hnt).mp hx_eq
          subst hxv
          have hya : y = a := by simpa using (hN y).mp hadj
          subst hya; exact hy_eq.symm
        · rintro rfl
          have hadj := (hN a).mpr (by simp)
          have haH := (H₁.G.supported hadj).2
          have hav : a ≠ v := fun h => H₁.G.loopless v (h ▸ hadj)
          exact ⟨fun h => hav ((k0Canon_eq_nonTerm_iff H₁ s hv haH hnt).mp h.symm),
            v, a, hv, haH, k0Canon_of_nonTerm6 hnt, rfl, hadj⟩
      have hiso0 := glueTorus6_k0_delConnect_iso H₁ v [a] hv hnt hN s
      have hiso1 := iso_delVertex_delConnect_single (glueTorus6_k0 H₁ s) v (k0Canon H₁ s a)
        (hasExactNeighbors_subset_erase hN')
      let HdelC : SixTermGraph :=
        { G := H₁.G.deleteVertexAndConnect v [a] (hasExactNeighbors_subset_erase hN)
          top := H₁.top, bot := H₁.bot
          htop := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩
          htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
      let Hdel : SixTermGraph :=
        { G := H₁.G.deleteVertex v
          top := H₁.top, bot := H₁.bot
          htop := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩
          htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
      have hiso2 := glueTorus6_k0_iso_of_iso (H₁ := HdelC) (H₂ := Hdel)
        (iso_delVertex_delConnect_single H₁.G v a (hasExactNeighbors_subset_erase hN)).symm
        (fun _ => rfl) (fun _ => rfl) s
      exact hof_step (YDeltaStep.deadEnd _ v (k0Canon H₁ s a) hvG hN') ((hiso1.trans hiso0).trans hiso2)
    | series _ v a b hv hnt _ hN =>
      have hvG : v ∈ (glueTorus6_k0 H₁ s).verts := by
        dsimp only [glueTorus6_k0]; rw [mem_dedupNat, List.mem_map]
        exact ⟨v, hv, k0Canon_of_nonTerm6 hnt⟩
      let ca := k0Canon H₁ s a
      let cb := k0Canon H₁ s b
      have hiso0 := glueTorus6_k0_delConnect_iso H₁ v [a, b] hv hnt hN s
      by_cases hcab : ca = cb
      · have hS' : dedupNat ([a, b].map (k0Canon H₁ s)) = [cb] := by
          simp only [List.map_cons, List.map_nil, dedupNat, List.elem_eq_mem, List.mem_cons,
            List.not_mem_nil, or_false, ca, cb] at hcab ⊢; rw [hcab]; simp
        have hN' : (glueTorus6_k0 H₁ s).HasExactNeighbors v [cb] := by
          intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨_, x, y, hxH, _, hx_eq, hy_eq, hadj⟩
            have hxv := (k0Canon_eq_nonTerm_iff H₁ s hv hxH hnt).mp hx_eq
            subst hxv
            rcases (by simpa using (hN y).mp hadj : y = a ∨ y = b) with rfl | rfl
            · exact hy_eq.symm.trans hcab
            · exact hy_eq.symm
          · rintro rfl
            have hadj := (hN b).mpr (by simp)
            have hbH := (H₁.G.supported hadj).2
            have hbv : b ≠ v := fun h => H₁.G.loopless v (h ▸ hadj)
            exact ⟨fun h => hbv ((k0Canon_eq_nonTerm_iff H₁ s hv hbH hnt).mp h.symm),
              v, b, hv, hbH, k0Canon_of_nonTerm6 hnt, rfl, hadj⟩
        have hsub0 := hasExactNeighbors_subset_erase (hasExactNeighbors_glueTorus6_k0_nonTerm H₁ v [a, b] hv hnt hN s)
        have hiso1 : GraphIso ((glueTorus6_k0 H₁ s).deleteVertex v)
            ((glueTorus6_k0 H₁ s).deleteVertexAndConnect v (dedupNat ([a, b].map (k0Canon H₁ s))) hsub0) :=
          (iso_delVertex_delConnect_single (glueTorus6_k0 H₁ s) v cb (hasExactNeighbors_subset_erase hN')).trans
            (GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => by dsimp only [deleteVertexAndConnect]; simp only [hS']))
        exact hof_step (YDeltaStep.deadEnd _ v cb hvG hN') (hiso1.trans hiso0)
      · have hS' : dedupNat ([a, b].map (k0Canon H₁ s)) = [ca, cb] := by
          simp only [List.map_cons, List.map_nil, dedupNat, List.elem_eq_mem, List.mem_cons,
            List.not_mem_nil, or_false, hcab, decide_false, Bool.false_eq_true, ↓reduceIte, ca, cb]
        have hN' : (glueTorus6_k0 H₁ s).HasExactNeighbors v [ca, cb] := by
          intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨_, x, y, hxH, _, hx_eq, hy_eq, hadj⟩
            have hxv := (k0Canon_eq_nonTerm_iff H₁ s hv hxH hnt).mp hx_eq
            subst hxv
            rcases (by simpa using (hN y).mp hadj : y = a ∨ y = b) with rfl | rfl
            · exact Or.inl hy_eq.symm
            · exact Or.inr hy_eq.symm
          · rintro (rfl | rfl)
            · have hadj := (hN a).mpr (by simp)
              have haH := (H₁.G.supported hadj).2
              have hav : a ≠ v := fun h => H₁.G.loopless v (h ▸ hadj)
              exact ⟨fun h => hav ((k0Canon_eq_nonTerm_iff H₁ s hv haH hnt).mp h.symm),
                v, a, hv, haH, k0Canon_of_nonTerm6 hnt, rfl, hadj⟩
            · have hadj := (hN b).mpr (by simp)
              have hbH := (H₁.G.supported hadj).2
              have hbv : b ≠ v := fun h => H₁.G.loopless v (h ▸ hadj)
              exact ⟨fun h => hbv ((k0Canon_eq_nonTerm_iff H₁ s hv hbH hnt).mp h.symm),
                v, b, hv, hbH, k0Canon_of_nonTerm6 hnt, rfl, hadj⟩
        have hsub0 := hasExactNeighbors_subset_erase (hasExactNeighbors_glueTorus6_k0_nonTerm H₁ v [a, b] hv hnt hN s)
        have hiso1 : GraphIso ((glueTorus6_k0 H₁ s).deleteVertexAndConnect v [ca, cb] (hasExactNeighbors_subset_erase hN'))
            ((glueTorus6_k0 H₁ s).deleteVertexAndConnect v (dedupNat ([a, b].map (k0Canon H₁ s))) hsub0) :=
          GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => by dsimp only [deleteVertexAndConnect]; simp only [hS'])
        exact hof_step (YDeltaStep.series _ v ca cb hvG hcab hN') (hiso1.trans hiso0)
    | wyeDelta _ v a b c hv hnt _ _ _ hN =>
      have hvG : v ∈ (glueTorus6_k0 H₁ s).verts := by
        dsimp only [glueTorus6_k0]; rw [mem_dedupNat, List.mem_map]
        exact ⟨v, hv, k0Canon_of_nonTerm6 hnt⟩
      let ca := k0Canon H₁ s a
      let cb := k0Canon H₁ s b
      let cc := k0Canon H₁ s c
      have hiso0 := glueTorus6_k0_delConnect_iso H₁ v [a, b, c] hv hnt hN s
      have hN_dedup := hasExactNeighbors_glueTorus6_k0_nonTerm H₁ v [a, b, c] hv hnt hN s
      have hsub0 := hasExactNeighbors_subset_erase hN_dedup
      by_cases h1 : ca = cb
      · by_cases h2 : cb = cc
        · have hS' : dedupNat ([a, b, c].map (k0Canon H₁ s)) = [cc] := by
            simp only [List.map_cons, List.map_nil, dedupNat, List.elem_eq_mem, List.mem_cons,
              List.not_mem_nil, or_false, ca, cb, cc] at h1 h2 ⊢; rw [h1, h2]; simp
          have hN' : (glueTorus6_k0 H₁ s).HasExactNeighbors v [cc] := by rwa [hS'] at hN_dedup
          have hiso1 : GraphIso ((glueTorus6_k0 H₁ s).deleteVertex v)
              ((glueTorus6_k0 H₁ s).deleteVertexAndConnect v (dedupNat ([a, b, c].map (k0Canon H₁ s))) hsub0) :=
            (iso_delVertex_delConnect_single (glueTorus6_k0 H₁ s) v cc (hasExactNeighbors_subset_erase hN')).trans
              (GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => by dsimp only [deleteVertexAndConnect]; simp only [hS']))
          exact hof_step (YDeltaStep.deadEnd _ v cc hvG hN') (hiso1.trans hiso0)
        · have hS' : dedupNat ([a, b, c].map (k0Canon H₁ s)) = [cb, cc] := by
            simp only [List.map_cons, List.map_nil, dedupNat, List.elem_eq_mem, List.mem_cons,
              List.not_mem_nil, or_false, ca, cb, cc] at h1 h2 ⊢; rw [h1]; simp [h2]
          have hN' : (glueTorus6_k0 H₁ s).HasExactNeighbors v [cb, cc] := by rwa [hS'] at hN_dedup
          have hiso1 : GraphIso ((glueTorus6_k0 H₁ s).deleteVertexAndConnect v [cb, cc] (hasExactNeighbors_subset_erase hN'))
              ((glueTorus6_k0 H₁ s).deleteVertexAndConnect v (dedupNat ([a, b, c].map (k0Canon H₁ s))) hsub0) :=
            GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => by dsimp only [deleteVertexAndConnect]; simp only [hS'])
          exact hof_step (YDeltaStep.series _ v cb cc hvG h2 hN') (hiso1.trans hiso0)
      · by_cases h2 : cb = cc
        · have hS' : dedupNat ([a, b, c].map (k0Canon H₁ s)) = [ca, cc] := by
            simp only [List.map_cons, List.map_nil, dedupNat, List.elem_eq_mem, List.mem_cons,
              List.not_mem_nil, or_false, ca, cb, cc] at h1 h2 ⊢; rw [h2] at h1 ⊢; simp [h1]
          have hN' : (glueTorus6_k0 H₁ s).HasExactNeighbors v [ca, cc] := by rwa [hS'] at hN_dedup
          have hiso1 : GraphIso ((glueTorus6_k0 H₁ s).deleteVertexAndConnect v [ca, cc] (hasExactNeighbors_subset_erase hN'))
              ((glueTorus6_k0 H₁ s).deleteVertexAndConnect v (dedupNat ([a, b, c].map (k0Canon H₁ s))) hsub0) :=
            GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => by dsimp only [deleteVertexAndConnect]; simp only [hS'])
          exact hof_step (YDeltaStep.series _ v ca cc hvG (h2 ▸ h1) hN') (hiso1.trans hiso0)
        · by_cases h3 : ca = cc
          · have hS' : dedupNat ([a, b, c].map (k0Canon H₁ s)) = [cb, cc] := by
              simp only [List.map_cons, List.map_nil, dedupNat, List.elem_eq_mem, List.mem_cons,
                List.not_mem_nil, or_false, ca, cb, cc] at h1 h2 h3 ⊢; rw [h3]; simp [h2]
            have hN' : (glueTorus6_k0 H₁ s).HasExactNeighbors v [cb, cc] := by rwa [hS'] at hN_dedup
            have hiso1 : GraphIso ((glueTorus6_k0 H₁ s).deleteVertexAndConnect v [cb, cc] (hasExactNeighbors_subset_erase hN'))
                ((glueTorus6_k0 H₁ s).deleteVertexAndConnect v (dedupNat ([a, b, c].map (k0Canon H₁ s))) hsub0) :=
              GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => by dsimp only [deleteVertexAndConnect]; simp only [hS'])
            exact hof_step (YDeltaStep.series _ v cb cc hvG h2 hN') (hiso1.trans hiso0)
          · have hS' : dedupNat ([a, b, c].map (k0Canon H₁ s)) = [ca, cb, cc] := by
              simp only [List.map_cons, List.map_nil, dedupNat, List.elem_eq_mem, List.mem_cons,
                List.not_mem_nil, h1, h2, h3, or_self, decide_false, Bool.false_eq_true, ↓reduceIte, ca, cb, cc]
            have hN' : (glueTorus6_k0 H₁ s).HasExactNeighbors v [ca, cb, cc] := by rwa [hS'] at hN_dedup
            have hiso1 : GraphIso ((glueTorus6_k0 H₁ s).deleteVertexAndConnect v [ca, cb, cc] (hasExactNeighbors_subset_erase hN'))
                ((glueTorus6_k0 H₁ s).deleteVertexAndConnect v (dedupNat ([a, b, c].map (k0Canon H₁ s))) hsub0) :=
              GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => by dsimp only [deleteVertexAndConnect]; simp only [hS'])
            exact hof_step (YDeltaStep.wyeDelta _ v ca cb cc hvG h1 h2 (Ne.symm h3) hN') (hiso1.trans hiso0)
    | wyeDelta_rev _ v a b c hv hnt _ _ _ hN hguard =>
      have ⟨hred, hmin⟩ := glueTorus6_k0_deltaY_sound H₂ v a b c s hv hnt hN (hguard rfl)
      exact ⟨hred.mp, hmin.mp⟩
  | succ k' =>
    dsimp only [glueTorus6All]
    cases hs with
    | iso e ht hb =>
      have eG := glueTorus6_iso_of_iso e ht hb (k' + 1) s
      exact ⟨isYDeltaReducible_of_graphIso eG, hasToroidalForbiddenMinor_of_graphIso eG⟩
    | isolated _ v hv hnt hN =>
      have hNG := hasExactNeighbors_glueTorus6_nonTerm H₁ v [] hv hnt hN (k' + 1) s
      have hiso0 := glueTorus6_delConnect_iso H₁ v [] hv hnt hN (k' + 1) s
      have hiso1 := iso_delVertex_delConnect_nil (glueTorus6 H₁ (k' + 1) s) v (hasExactNeighbors_subset_erase hNG)
      let HdelC : SixTermGraph :=
        { G := H₁.G.deleteVertexAndConnect v [] (hasExactNeighbors_subset_erase hN)
          top := H₁.top, bot := H₁.bot
          htop := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩
          htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
      let Hdel : SixTermGraph :=
        { G := H₁.G.deleteVertex v
          top := H₁.top, bot := H₁.bot
          htop := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩
          htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
      have hiso2 := glueTorus6_iso_of_iso (H₁ := HdelC) (H₂ := Hdel)
        (iso_delVertex_delConnect_nil H₁.G v (hasExactNeighbors_subset_erase hN)).symm
        (fun _ => rfl) (fun _ => rfl) (k' + 1) s
      exact hof_step (YDeltaStep.isolated _ v (List.mem_append_left _ hv) hNG) ((hiso1.trans hiso0).trans hiso2)
    | deadEnd _ v a hv hnt hN =>
      have hNG := hasExactNeighbors_glueTorus6_nonTerm H₁ v [a] hv hnt hN (k' + 1) s
      have hiso0 := glueTorus6_delConnect_iso H₁ v [a] hv hnt hN (k' + 1) s
      have hiso1 := iso_delVertex_delConnect_single (glueTorus6 H₁ (k' + 1) s) v a (hasExactNeighbors_subset_erase hNG)
      let HdelC : SixTermGraph :=
        { G := H₁.G.deleteVertexAndConnect v [a] (hasExactNeighbors_subset_erase hN)
          top := H₁.top, bot := H₁.bot
          htop := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩
          htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
      let Hdel : SixTermGraph :=
        { G := H₁.G.deleteVertex v
          top := H₁.top, bot := H₁.bot
          htop := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩
          hbot := fun i => (mem_erase_nodup_iff H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩
          htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
      have hiso2 := glueTorus6_iso_of_iso (H₁ := HdelC) (H₂ := Hdel)
        (iso_delVertex_delConnect_single H₁.G v a (hasExactNeighbors_subset_erase hN)).symm
        (fun _ => rfl) (fun _ => rfl) (k' + 1) s
      exact hof_step (YDeltaStep.deadEnd _ v a (List.mem_append_left _ hv) hNG) ((hiso1.trans hiso0).trans hiso2)
    | series _ v a b hv hnt hab hN =>
      have hNG := hasExactNeighbors_glueTorus6_nonTerm H₁ v [a, b] hv hnt hN (k' + 1) s
      have hiso0 := glueTorus6_delConnect_iso H₁ v [a, b] hv hnt hN (k' + 1) s
      exact hof_step (YDeltaStep.series _ v a b (List.mem_append_left _ hv) hab hNG) hiso0
    | wyeDelta _ v a b c hv hnt hab hbc hca hN =>
      have hNG := hasExactNeighbors_glueTorus6_nonTerm H₁ v [a, b, c] hv hnt hN (k' + 1) s
      have hiso0 := glueTorus6_delConnect_iso H₁ v [a, b, c] hv hnt hN (k' + 1) s
      exact hof_step (YDeltaStep.wyeDelta _ v a b c (List.mem_append_left _ hv) hab hbc hca hNG) hiso0
    | wyeDelta_rev _ v a b c hv hnt hab hbc hca hN _ =>
      have hNG := hasExactNeighbors_glueTorus6_nonTerm H₂ v [a, b, c] hv hnt hN (k' + 1) s
      have hiso0 := glueTorus6_delConnect_iso H₂ v [a, b, c] hv hnt hN (k' + 1) s
      have hstep : YDeltaStep (glueTorus6 H₂ (k' + 1) s)
          ((glueTorus6 H₂ (k' + 1) s).deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hNG)) :=
        YDeltaStep.wyeDelta _ v a b c (List.mem_append_left _ hv) hab hbc hca hNG
      exact ⟨fun hr => isYDeltaReducible_of_graphIso hiso0.symm
          (isYDeltaReducible_of_wyeDelta_rev _ v a b c (List.mem_append_left _ hv) hab hbc hca hNG hr),
        fun hm => hasToroidalForbiddenMinor_of_graphIso hiso0.symm
          ((hasToroidalForbiddenMinor_ydeltaStep_iff hstep).mp hm)⟩

/-- Multi-step gluing soundness of `Equiv6TermAll` for ALL $k \ge 0$ and ALL $s \in \mathrm{Fin}\,3$. -/
theorem equiv6TermAll_glue_sound {H₁ H₂ : SixTermGraph} {k : Nat} {s : Fin 3}
    (heq : Equiv6TermAll k s H₁ H₂) :
    (IsYDeltaReducible (glueTorus6All H₂ k s) → IsYDeltaReducible (glueTorus6All H₁ k s)) ∧
    (HasToroidalForbiddenMinor (glueTorus6All H₂ k s) → HasToroidalForbiddenMinor (glueTorus6All H₁ k s)) := by
  induction heq with
  | refl => exact ⟨id, id⟩
  | head hs _ ih =>
    have ⟨hr, hm⟩ := equiv6TermAllStep_glue_sound hs
    exact ⟨fun h => hr (ih.1 h), fun h => hm (ih.2 h)⟩

/-! ### Section 3: $C_3$ / $D_3$ Symmetry and Exact Shift-Equivalence Theorem -/

/-- Reflection on `Fin 3`: `0 ↦ 0, 1 ↦ 2, 2 ↦ 1` (`i ↦ -i mod 3`). -/
def fin3Neg (i : Fin 3) : Fin 3 :=
  ⟨(3 - i.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem fin3Neg_fin3Neg (i : Fin 3) : fin3Neg (fin3Neg i) = i := by
  revert i; decide

theorem fin3Neg_inj {i j : Fin 3} (h : fin3Neg i = fin3Neg j) : i = j := by
  have := congrArg fin3Neg h; rwa [fin3Neg_fin3Neg, fin3Neg_fin3Neg] at this

/-- Reflected shift `reflShift k s`:
    - for even `k` (`k = 0, 2`): `s ↦ -s mod 3` (`0 ↔ 0, 1 ↔ 2`),
    - for odd  `k` (`k = 1`):    `s ↦ (1 - s) mod 3` (`2 ↔ 2, 0 ↔ 1`). -/
def reflShift (k : Nat) (s : Fin 3) : Fin 3 :=
  ⟨((if k % 2 = 0 then 3 else 4) - s.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem reflShift_invol (k : Nat) (s : Fin 3) : reflShift k (reflShift k s) = s := by
  rcases s with ⟨v, hv⟩; dsimp only [reflShift]; apply Fin.ext
  by_cases h : k % 2 = 0 <;> simp [h] <;> omega

/-- Whether regime `(k, s)` has full $D_3$ reflection symmetry (`reflShift k s = s`). -/
def isD3Regime (k : Nat) (s : Fin 3) : Bool :=
  reflShift k s == s

/-- Reflection of a 6-terminal graph (`top i ↦ top (-i)`, `bot i ↦ bot (-i)`). -/
def refl6Term (H : SixTermGraph) : SixTermGraph where
  G := H.G
  top := fun i => H.top (fin3Neg i)
  bot := fun i => H.bot (fin3Neg i)
  htop := fun i => H.htop (fin3Neg i)
  hbot := fun i => H.hbot (fin3Neg i)
  htop_inj := fun _ _ h => fin3Neg_inj (H.htop_inj _ _ h)
  hbot_inj := fun _ _ h => fin3Neg_inj (H.hbot_inj _ _ h)

/-- Reflection of an elementary operation `Op6`. -/
def reflOp6 : Op6 → Op6
  | .whiteAB => .whiteCA
  | .whiteBC => .whiteBC
  | .whiteCA => .whiteAB
  | .blackA  => .blackA
  | .blackB  => .blackC
  | .blackC  => .blackB

/-- $D_3$ action on `Fin 3` matching `SYM_PERMS[6][3]`:
    `0..2` are cyclic rotations `i ↦ i + r`; `3..5` are reflections `i ↦ -(i + (sym - 3))`. -/
def symFin3 (sym : Fin 6) (i : Fin 3) : Fin 3 :=
  if sym.val < 3 then
    fin3Add i ⟨sym.val % 3, Nat.mod_lt _ (by decide)⟩
  else
    fin3Neg (fin3Add i ⟨(sym.val - 3) % 3, Nat.mod_lt _ (by decide)⟩)

/-- Inverse of `symFin3 sym` on `Fin 3`. -/
def symFin3Inv (sym : Fin 6) (i : Fin 3) : Fin 3 :=
  if sym.val < 3 then
    fin3Add i ⟨(3 - sym.val % 3) % 3, Nat.mod_lt _ (by decide)⟩
  else
    fin3Add (fin3Neg i) ⟨(3 - (sym.val - 3) % 3) % 3, Nat.mod_lt _ (by decide)⟩

theorem symFin3_left_inv (sym : Fin 6) (i : Fin 3) :
    symFin3Inv sym (symFin3 sym i) = i := by
  revert sym i; decide

theorem symFin3_right_inv (sym : Fin 6) (i : Fin 3) :
    symFin3 sym (symFin3Inv sym i) = i := by
  revert sym i; decide

theorem symFin3_inj (sym : Fin 6) {i j : Fin 3} (h : symFin3 sym i = symFin3 sym j) : i = j := by
  have := congrArg (symFin3Inv sym) h; rwa [symFin3_left_inv, symFin3_left_inv] at this

/-- $D_3$ action on 6-terminal graphs (`sym : Fin 6`). -/
def sym6Term (H : SixTermGraph) (sym : Fin 6) : SixTermGraph where
  G := H.G
  top := fun i => H.top (symFin3 sym i)
  bot := fun i => H.bot (symFin3 sym i)
  htop := fun i => H.htop (symFin3 sym i)
  hbot := fun i => H.hbot (symFin3 sym i)
  htop_inj := fun _ _ h => symFin3_inj sym (H.htop_inj _ _ h)
  hbot_inj := fun _ _ h => symFin3_inj sym (H.hbot_inj _ _ h)

/-- $D_3$ action on `Op6`. -/
def symOp6 (sym : Fin 6) (op : Op6) : Op6 :=
  let rotOp : Fin 3 → Op6 → Op6
    | ⟨0, _⟩, o => o
    | ⟨1, _⟩, .whiteAB => .whiteBC
    | ⟨1, _⟩, .whiteBC => .whiteCA
    | ⟨1, _⟩, .whiteCA => .whiteAB
    | ⟨1, _⟩, .blackA  => .blackB
    | ⟨1, _⟩, .blackB  => .blackC
    | ⟨1, _⟩, .blackC  => .blackA
    | ⟨2, _⟩, .whiteAB => .whiteCA
    | ⟨2, _⟩, .whiteBC => .whiteAB
    | ⟨2, _⟩, .whiteCA => .whiteBC
    | ⟨2, _⟩, .blackA  => .blackC
    | ⟨2, _⟩, .blackB  => .blackA
    | ⟨2, _⟩, .blackC  => .blackB
  if sym.val < 3 then rotOp ⟨sym.val % 3, Nat.mod_lt _ (by decide)⟩ op
  else reflOp6 (rotOp ⟨(sym.val - 3) % 3, Nat.mod_lt _ (by decide)⟩ op)

/-- Group multiplication on `Fin 6` such that `symFin3 s1 (symFin3 s2 i) = symFin3 (sym6Mul s1 s2) i`. -/
def sym6Mul (s1 s2 : Fin 6) : Fin 6 :=
  if s1.val < 3 then
    if s2.val < 3 then ⟨(s1.val + s2.val) % 3, by omega⟩
    else ⟨3 + ((s2.val - 3) + (3 - s1.val % 3)) % 3, by omega⟩
  else
    if s2.val < 3 then ⟨3 + ((s1.val - 3) + s2.val) % 3, by omega⟩
    else ⟨((s2.val - 3) + (3 - (s1.val - 3) % 3)) % 3, by omega⟩

theorem symFin3_mul (s1 s2 : Fin 6) (i : Fin 3) :
    symFin3 s1 (symFin3 s2 i) = symFin3 (sym6Mul s1 s2) i := by
  revert s1 s2 i; decide

theorem sym6Mul_lt3 (s1 s2 : Fin 6) (h1 : s1.val < 3) (h2 : s2.val < 3) :
    (sym6Mul s1 s2).val < 3 := by
  revert s1 s2 h1 h2; decide

theorem sym6Term_sym6Term (H : SixTermGraph) (s1 s2 : Fin 6) :
    sym6Term (sym6Term H s1) s2 = sym6Term H (sym6Mul s1 s2) := by
  dsimp only [sym6Term]
  have ht : (fun i => H.top (symFin3 s1 (symFin3 s2 i))) = (fun i => H.top (symFin3 (sym6Mul s1 s2) i)) :=
    funext fun i => by rw [symFin3_mul]
  have hb : (fun i => H.bot (symFin3 s1 (symFin3 s2 i))) = (fun i => H.bot (symFin3 (sym6Mul s1 s2) i)) :=
    funext fun i => by rw [symFin3_mul]
  cases H; simp only [SixTermGraph.mk.injEq]; exact ⟨trivial, ht, hb⟩

/-- **Exact $C_3$ / $D_3$ Shift-Equivalence Theorem (`glueTorus6_shift_sym`):**
    For EVERY 6-terminal graph `H`, EVERY `k : Nat` (including `k = 0, 1, 2`), and EVERY `s : Fin 3`,
    gluing the reflected top collar `refl6Term H` at shift `s` is graph-isomorphic to gluing `H`
    at `reflShift k s`! -/
def glueTorus6_shift_sym (H : SixTermGraph) (k : Nat) (s : Fin 3) :
    GraphIso (glueTorus6All (refl6Term H) k s) (glueTorus6All H k (reflShift k s)) := by
  cases k with
  | zero =>
    rw [glueTorus6All_zero, glueTorus6All_zero]
    have hstep : ∀ x y, k0Step (refl6Term H) s x y ↔ k0Step H (reflShift 0 s) x y := by
      intro x y; dsimp only [k0Step, refl6Term]
      have hfin : ∀ i : Fin 3, fin3Neg (fin3Add i s) = fin3Add (fin3Neg i) (reflShift 0 s) := by
        revert s; decide
      constructor
      · rintro ⟨i, h⟩; refine ⟨fin3Neg i, ?_⟩; rwa [← hfin i]
      · rintro ⟨j, h⟩; refine ⟨fin3Neg j, ?_⟩
        rw [fin3Neg_fin3Neg, hfin (fin3Neg j), fin3Neg_fin3Neg]; exact h
    have heqv : ∀ x y, k0Eqv (refl6Term H) s x y ↔ k0Eqv H (reflShift 0 s) x y := by
      intro x y; constructor
      · intro h; induction h with
        | refl => exact .refl
        | head hs _ ih => exact ReflTransGen.head ((hstep _ _).mp hs) ih
      · intro h; induction h with
        | refl => exact .refl
        | head hs _ ih => exact ReflTransGen.head ((hstep _ _).mpr hs) ih
    have hcanon : ∀ u ∈ H.G.verts, k0Canon (refl6Term H) s u = k0Canon H (reflShift 0 s) u := by
      intro u _
      dsimp only [k0Canon]
      have hvg : (refl6Term H).G.verts = H.G.verts := rfl
      rw [hvg]; congr 2; funext w
      cases h1 : k0EqvBool (refl6Term H) s w u <;> cases h2 : k0EqvBool H (reflShift 0 s) w u
      · rfl
      · exact False.elim (by
          have := (k0EqvBool_iff (H := H) (s := reflShift 0 s) w u).mp h2
          have := (k0EqvBool_iff (H := refl6Term H) (s := s) w u).mpr ((heqv w u).mpr this)
          rw [h1] at this; exact Bool.noConfusion this)
      · exact False.elim (by
          have := (k0EqvBool_iff (H := refl6Term H) (s := s) w u).mp h1
          have := (k0EqvBool_iff (H := H) (s := reflShift 0 s) w u).mpr ((heqv w u).mp this)
          rw [h2] at this; exact Bool.noConfusion this)
      · rfl
    exact GraphIso.ofSameVerts
      (fun x => by
        dsimp only [glueTorus6_k0]
        rw [mem_dedupNat, mem_dedupNat, List.mem_map, List.mem_map]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (hcanon u hu).symm⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, hcanon u hu⟩)
      (fun {x y} _ _ => by
        dsimp only [glueTorus6_k0]
        constructor
        · rintro ⟨hne, u, v, hu, hv, h1, h2, hadj⟩
          exact ⟨hne, u, v, hu, hv, by rwa [← hcanon u hu], by rwa [← hcanon v hv], hadj⟩
        · rintro ⟨hne, u, v, hu, hv, h1, h2, hadj⟩
          exact ⟨hne, u, v, hu, hv, by rwa [hcanon u hu], by rwa [hcanon v hv], hadj⟩)
  | succ k' =>
    dsimp only [glueTorus6All]
    let k := k' + 1
    let b := freshNat H.G.verts
    let mapIdx : Nat → Fin 3 → Fin 3 := fun r i =>
      if r % 2 = 0 then fin3Neg i else ⟨(2 - i.val) % 3, Nat.mod_lt _ (by decide)⟩
    have hmapIdx_invol : ∀ r i, mapIdx r (mapIdx r i) = i := by
      intro r i; dsimp only [mapIdx]
      rcases i with ⟨v, hv⟩
      by_cases hr : r % 2 = 0 <;> simp only [hr, ↓reduceIte, fin3Neg] <;> apply Fin.ext <;> dsimp only <;> omega
    let permStrip : Nat → Nat := fun t =>
      let q := t / 3
      let rem : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
      3 * q + (mapIdx (q + 1) rem).val
    have hperm_lt : ∀ t, t < 3 * (k - 1) → permStrip t < 3 * (k - 1) := by
      intro t ht; dsimp only [permStrip]; have := (mapIdx (t / 3 + 1) ⟨t % 3, Nat.mod_lt _ (by decide)⟩).isLt; omega
    have hperm_invol : ∀ t, permStrip (permStrip t) = t := by
      intro t; dsimp only [permStrip]
      let rem : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
      let m := mapIdx (t / 3 + 1) rem
      have hm : m.val < 3 := m.isLt
      have hdiv : (3 * (t / 3) + m.val) / 3 = t / 3 := by omega
      have hmod : (3 * (t / 3) + m.val) % 3 = m.val := by omega
      have hfin : (⟨(3 * (t / 3) + m.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = m := Fin.ext hmod
      rw [hdiv, hfin, hmapIdx_invol]; dsimp only [rem]; omega
    let toF : Nat → Nat := fun u => if u < b then u else b + permStrip (u - b)
    have hmem : ∀ (H' : SixTermGraph) (s' : Fin 3), H'.G = H.G →
        ∀ u, u ∈ (glueTorus6 H' k s').verts ↔ u ∈ H.G.verts ∨ ∃ t < 3 * (k - 1), u = b + t := by
      intro H' s' hG u; dsimp only [glueTorus6]; rw [hG, List.mem_append, List.mem_map]; simp only [List.mem_range]
      constructor
      · rintro (hu | ⟨t, ht, rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht, by omega⟩
      · rintro (hu | ⟨t, ht, rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht, by omega⟩
    have hto_invol : ∀ {x}, x ∈ (glueTorus6 (refl6Term H) k s).verts → toF (toF x) = x := fun {x} hx => by
      rcases (hmem (refl6Term H) s rfl x).mp hx with hxH | ⟨t, _, rfl⟩
      · dsimp only [toF]; rw [if_pos (lt_freshNat_of_mem hxH), if_pos (lt_freshNat_of_mem hxH)]
      · dsimp only [toF]
        have h1 : ¬ (b + t < b) := by omega
        rw [if_neg h1]
        have h2 : ¬ (b + permStrip (b + t - b) < b) := by omega
        rw [if_neg h2, show b + t - b = t by omega, show b + permStrip t - b = permStrip t by omega, hperm_invol]
    have hto_mem : ∀ {x}, x ∈ (glueTorus6 (refl6Term H) k s).verts →
        toF x ∈ (glueTorus6 H k (reflShift k s)).verts := fun {x} hx => by
      rcases (hmem (refl6Term H) s rfl x).mp hx with hxH | ⟨t, ht, rfl⟩
      · exact (hmem H (reflShift k s) rfl _).mpr (Or.inl (by dsimp only [toF]; rw [if_pos (lt_freshNat_of_mem hxH)]; exact hxH))
      · exact (hmem H (reflShift k s) rfl _).mpr (Or.inr ⟨permStrip t, hperm_lt t ht, by
          dsimp only [toF]; rw [if_neg (by omega)]; rw [show b + t - b = t by omega]⟩)
    have hto_lv : ∀ (r : Nat) (hr : r ≤ k) (i : Fin 3),
        toF (layerVert6 (refl6Term H) k s r i) = layerVert6 H k (reflShift k s) r (mapIdx r i) := by
      intro r hr i
      dsimp only [layerVert6, refl6Term]
      by_cases hr0 : r = 0
      · subst hr0; simp only [↓reduceIte, toF, mapIdx, Nat.zero_mod]
        rw [if_pos (lt_freshNat_of_mem (H.hbot _))]
      · rw [if_neg hr0, if_neg hr0]
        by_cases hrk : r = k
        · subst hrk; simp only [↓reduceIte, toF]
          rw [if_pos (lt_freshNat_of_mem (H.htop _))]
          congr 1; apply Fin.ext
          dsimp only [mapIdx, reflShift, fin3Neg]
          have hi := i.isLt; have hs := s.isLt
          by_cases hke : k % 2 = 0 <;> simp [hke] <;> omega
        · rw [if_neg hrk, if_neg hrk]
          dsimp only [toF, permStrip]
          have hge : ¬ (b + 3 * (r - 1) + i.val < b) := by omega
          rw [if_neg hge]
          have hsub : b + 3 * (r - 1) + i.val - b = 3 * (r - 1) + i.val := by omega
          have hi := i.isLt
          have hdiv : (3 * (r - 1) + i.val) / 3 = r - 1 := by omega
          have hmod : (3 * (r - 1) + i.val) % 3 = i.val := by omega
          have hr1 : r - 1 + 1 = r := by omega
          have hfin : (⟨(3 * (r - 1) + i.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i := Fin.ext hmod
          rw [hsub, hdiv, hfin, hr1]; omega
    have hto_inj : ∀ {x y}, x ∈ (glueTorus6 (refl6Term H) k s).verts →
        y ∈ (glueTorus6 (refl6Term H) k s).verts → toF x = toF y → x = y := fun hx hy h => by
      have := congrArg toF h; rwa [hto_invol hx, hto_invol hy] at this
    have hpair : ∀ (r : Nat) (i : Fin 3) (b0 : Bool),
        let j : Fin 3 := if b0 then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
        let i' := mapIdx r i
        let j' := mapIdx (r + 1) j
        j' = (if !b0 then i' else ⟨(i'.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩) := by
      intro r i b0
      dsimp only [mapIdx, fin3Neg]
      rcases i with ⟨v, hv⟩
      by_cases hr : r % 2 = 0
      · have hr1 : ¬ ((r + 1) % 2 = 0) := by omega
        cases b0 <;> simp only [hr, hr1, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true] <;>
          apply Fin.ext <;> dsimp only <;> omega
      · have hr1 : (r + 1) % 2 = 0 := by omega
        cases b0 <;> simp only [hr, hr1, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true] <;>
          apply Fin.ext <;> dsimp only <;> omega
    have hverts_eq : ∀ u, u ∈ (glueTorus6 (refl6Term H) k s).verts ↔ u ∈ (glueTorus6 H k (reflShift k s)).verts :=
      fun u => (hmem (refl6Term H) s rfl u).trans (hmem H (reflShift k s) rfl u).symm
    exact
      { toFun := toF
        invFun := toF
        left_inv := hto_invol
        right_inv := fun {y} hy => hto_invol ((hverts_eq y).mpr hy)
        map_mem := hto_mem
        inv_mem := fun {y} hy => (hverts_eq _).mpr (hto_mem ((hverts_eq y).mpr hy))
        map_adj := fun {x y} hx hy => by
          dsimp only [glueTorus6, hbotAdj6]
          constructor
          · rintro (hG | ⟨hne, r, hr, i, b0, h⟩)
            · left; dsimp only [toF]
              rw [if_pos (lt_freshNat_of_mem (H.G.supported hG).1),
                  if_pos (lt_freshNat_of_mem (H.G.supported hG).2)]
              exact hG
            · right
              refine ⟨fun heq => hne (hto_inj hx hy heq), r, hr, mapIdx r i, !b0, ?_⟩
              have hj := hpair r i b0
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨hto_lv r (by omega) i, by rw [hto_lv (r + 1) (by omega), hj]⟩
              · exact Or.inr ⟨hto_lv r (by omega) i, by rw [hto_lv (r + 1) (by omega), hj]⟩
          · rintro (hG | ⟨hne, r, hr, i', b0, h⟩)
            · left
              rcases (hmem (refl6Term H) s rfl x).mp hx with hxH | ⟨tx, _, rfl⟩
              · rcases (hmem (refl6Term H) s rfl y).mp hy with hyH | ⟨ty, _, rfl⟩
                · dsimp only [toF] at hG
                  rw [if_pos (lt_freshNat_of_mem hxH), if_pos (lt_freshNat_of_mem hyH)] at hG
                  exact hG
                · exfalso; have hlt := lt_freshNat_of_mem (H.G.supported hG).2
                  dsimp only [toF] at hlt; rw [if_neg (by omega)] at hlt; omega
              · exfalso; have hlt := lt_freshNat_of_mem (H.G.supported hG).1
                dsimp only [toF] at hlt; rw [if_neg (by omega)] at hlt; omega
            · right
              let i := mapIdx r i'
              refine ⟨fun heq => hne (heq ▸ rfl), r, hr, i, !b0, ?_⟩
              have hi' : mapIdx r i = i' := hmapIdx_invol r i'
              have hj := hpair r i (!b0)
              simp only [Bool.not_not, hi'] at hj
              have hlv_inv : ∀ (z : Nat) (hz : z ∈ (glueTorus6 (refl6Term H) k s).verts)
                  (m : Nat) (hm : m ≤ k) (idx : Fin 3),
                  toF z = layerVert6 H k (reflShift k s) m (mapIdx m idx) →
                  z = layerVert6 (refl6Term H) k s m idx := by
                intro z hz m hm idx heq
                have hlv_mem : layerVert6 (refl6Term H) k s m idx ∈ (glueTorus6 (refl6Term H) k s).verts := by
                  dsimp only [layerVert6, refl6Term]
                  split; · exact (hmem (refl6Term H) s rfl _).mpr (Or.inl (H.hbot _))
                  · split; · exact (hmem (refl6Term H) s rfl _).mpr (Or.inl (H.htop _))
                    · exact (hmem (refl6Term H) s rfl _).mpr (Or.inr ⟨3 * (m - 1) + idx.val, by omega, by omega⟩)
                exact hto_inj hz hlv_mem (heq.trans (hto_lv m hm idx).symm)
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨hlv_inv x hx r (by omega) i (by rwa [hi']),
                              hlv_inv y hy (r + 1) (by omega) _ (by rwa [hj])⟩
              · exact Or.inr ⟨hlv_inv y hy r (by omega) i (by rwa [hi']),
                              hlv_inv x hx (r + 1) (by omega) _ (by rwa [hj])⟩ }

/-- `refl6Term` commutes with `applyOp6` via `reflOp6`. -/
private theorem iso_applyOp6_refl6Term (H : SixTermGraph) (op : Op6) :
    ∃ e : GraphIso (applyOp6 (refl6Term H) op).G (refl6Term (applyOp6 H (reflOp6 op))).G,
      (∀ i, e.toFun ((applyOp6 (refl6Term H) op).top i) = (refl6Term (applyOp6 H (reflOp6 op))).top i) ∧
      (∀ i, e.toFun ((applyOp6 (refl6Term H) op).bot i) = (refl6Term (applyOp6 H (reflOp6 op))).bot i) := by
  have hEdge : ∀ (i j : Fin 3) (hij : i ≠ j) (i' j' : Fin 3) (hij' : i' ≠ j'),
      (fin3Neg i = i' ∧ fin3Neg j = j') ∨ (fin3Neg i = j' ∧ fin3Neg j = i') →
      ∃ e : GraphIso (addEdgeBot6 (refl6Term H) i j hij).G (refl6Term (addEdgeBot6 H i' j' hij')).G,
        (∀ l, e.toFun ((addEdgeBot6 (refl6Term H) i j hij).top l) = (refl6Term (addEdgeBot6 H i' j' hij')).top l) ∧
        (∀ l, e.toFun ((addEdgeBot6 (refl6Term H) i j hij).bot l) = (refl6Term (addEdgeBot6 H i' j' hij')).bot l) := by
    intro i j hij i' j' hij' hpair
    refine ⟨GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => ?_), fun _ => rfl, fun _ => rfl⟩
    dsimp only [addEdgeBot6, addEdgeGraph, refl6Term]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · constructor
      · rintro (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
      · rintro (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
  have hPend : ∀ (idx idx' : Fin 3), fin3Neg idx = idx' →
      ∃ e : GraphIso (addPendantBot6 (refl6Term H) idx).G (refl6Term (addPendantBot6 H idx')).G,
        (∀ l, e.toFun ((addPendantBot6 (refl6Term H) idx).top l) = (refl6Term (addPendantBot6 H idx')).top l) ∧
        (∀ l, e.toFun ((addPendantBot6 (refl6Term H) idx).bot l) = (refl6Term (addPendantBot6 H idx')).bot l) := by
    intro idx idx' hidx; subst hidx
    refine ⟨GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => Iff.rfl), fun _ => rfl, fun l => ?_⟩
    dsimp only [addPendantBot6, refl6Term, GraphIso.ofSameVerts, id]
    have hiff : l = idx ↔ fin3Neg l = fin3Neg idx := ⟨fun h => h ▸ rfl, fin3Neg_inj⟩
    by_cases hl : l = idx
    · rw [if_pos hl, if_pos (hiff.mp hl)]
    · rw [if_neg hl, if_neg (mt hiff.mpr hl)]
  cases op with
  | whiteAB => exact hEdge _ _ (by decide) _ _ (by decide) (Or.inr ⟨rfl, rfl⟩)
  | whiteBC => exact hEdge _ _ (by decide) _ _ (by decide) (Or.inr ⟨rfl, rfl⟩)
  | whiteCA => exact hEdge _ _ (by decide) _ _ (by decide) (Or.inr ⟨rfl, rfl⟩)
  | blackA  => exact hPend _ _ rfl
  | blackB  => exact hPend _ _ rfl
  | blackC  => exact hPend _ _ rfl

/-- `H_top6 (ops.map reflOp6)` is terminal-isomorphic to `refl6Term (H_top6 ops)`. -/
theorem iso_H_top6_refl (ops : List Op6) :
    ∃ e : GraphIso (refl6Term (H_top6 ops)).G (H_top6 (ops.map reflOp6)).G,
      (∀ i, e.toFun ((refl6Term (H_top6 ops)).top i) = (H_top6 (ops.map reflOp6)).top i) ∧
      (∀ i, e.toFun ((refl6Term (H_top6 ops)).bot i) = (H_top6 (ops.map reflOp6)).bot i) := by
  have hbase : ∃ e : GraphIso (refl6Term baseSixTerm).G baseSixTerm.G,
      (∀ i, e.toFun ((refl6Term baseSixTerm).top i) = baseSixTerm.top i) ∧
      (∀ i, e.toFun ((refl6Term baseSixTerm).bot i) = baseSixTerm.bot i) := by
    let f : Nat → Nat := fun x => if x = 1 then 2 else if x = 2 then 1 else x
    refine ⟨{
      toFun := f, invFun := f
      left_inv := fun {x} hx => by dsimp only [refl6Term, baseSixTerm] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> rfl
      right_inv := fun {x} hx => by dsimp only [baseSixTerm] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> rfl
      map_mem := fun {x} hx => by dsimp only [refl6Term, baseSixTerm] at hx ⊢; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> decide
      inv_mem := fun {x} hx => by dsimp only [refl6Term, baseSixTerm] at hx ⊢; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> decide
      map_adj := fun _ _ => Iff.rfl
    }, fun i => by revert i; decide, fun i => by revert i; decide⟩
  have hfold : ∀ (l : List Op6) (H₁ H₂ : SixTermGraph),
      (∃ e : GraphIso (refl6Term H₁).G H₂.G,
        (∀ i, e.toFun ((refl6Term H₁).top i) = H₂.top i) ∧
        (∀ i, e.toFun ((refl6Term H₁).bot i) = H₂.bot i)) →
      ∃ e : GraphIso (refl6Term (l.foldl applyOp6 H₁)).G ((l.map reflOp6).foldl applyOp6 H₂).G,
        (∀ i, e.toFun ((refl6Term (l.foldl applyOp6 H₁)).top i) = ((l.map reflOp6).foldl applyOp6 H₂).top i) ∧
        (∀ i, e.toFun ((refl6Term (l.foldl applyOp6 H₁)).bot i) = ((l.map reflOp6).foldl applyOp6 H₂).bot i) := by
    intro l
    induction l with
    | nil => intro H₁ H₂ h; exact h
    | cons op rest ih =>
      intro H₁ H₂ ⟨e, ht, hb⟩
      apply ih
      rcases iso_applyOp6_of_iso e ht hb (reflOp6 op) with ⟨e1, ht1, hb1⟩
      have hcomm : ∀ op', reflOp6 op' = op →
          ∃ e0 : GraphIso (refl6Term (applyOp6 H₁ op)).G (applyOp6 (refl6Term H₁) op').G,
            (∀ i, e0.toFun ((refl6Term (applyOp6 H₁ op)).top i) = (applyOp6 (refl6Term H₁) op').top i) ∧
            (∀ i, e0.toFun ((refl6Term (applyOp6 H₁ op)).bot i) = (applyOp6 (refl6Term H₁) op').bot i) := by
        intro op' hrop; subst hrop
        rcases iso_applyOp6_refl6Term H₁ op' with ⟨e0, ht0, hb0⟩
        exact ⟨e0.symm,
          fun i => by dsimp only [GraphIso.symm]; rw [← ht0 i, e0.left_inv ((applyOp6 (refl6Term H₁) op').htop i)],
          fun i => by dsimp only [GraphIso.symm]; rw [← hb0 i, e0.left_inv ((applyOp6 (refl6Term H₁) op').hbot i)]⟩
      rcases hcomm (reflOp6 op) (by cases op <;> rfl) with ⟨e0, ht0, hb0⟩
      refine ⟨e0.trans e1,
        fun i => by dsimp only [GraphIso.trans]; rw [ht0 i, ht1 i],
        fun i => by dsimp only [GraphIso.trans]; rw [hb0 i, hb1 i]⟩
  exact hfold ops baseSixTerm baseSixTerm hbase

/-- **Shift-Symmetry Classification Transfer Theorem:**
    If the toroidal classification theorem holds at `(k, reflShift k s)`, then it holds at `(k, s)`.
    In particular, this formally reduces:
    - `(k = 2, s = 2) ↔ (k = 2, s = 1)`,
    - `(k = 1, s = 1) ↔ (k = 1, s = 0)`,
    - `(k = 0, s = 2) ↔ (k = 0, s = 1)`. -/
theorem classification_of_reflShift (k : Nat) (s : Fin 3)
    (h : ∀ ops : List Op6,
      IsYDeltaReducible (glueTorus6All (H_top6 ops) k (reflShift k s)) ↔
      ¬ HasToroidalForbiddenMinor (glueTorus6All (H_top6 ops) k (reflShift k s))) :
    ∀ ops : List Op6,
      IsYDeltaReducible (glueTorus6All (H_top6 ops) k s) ↔
      ¬ HasToroidalForbiddenMinor (glueTorus6All (H_top6 ops) k s) := by
  intro ops
  rcases iso_H_top6_refl ops with ⟨e, ht, hb⟩
  have eGlue : GraphIso (glueTorus6All (refl6Term (H_top6 ops)) k (reflShift k s))
      (glueTorus6All (H_top6 (ops.map reflOp6)) k (reflShift k s)) := by
    cases k with
    | zero => exact glueTorus6_k0_iso_of_iso e ht hb (reflShift 0 s)
    | succ k' => exact glueTorus6_iso_of_iso e ht hb (k' + 1) (reflShift (k' + 1) s)
  have eShift : GraphIso (glueTorus6All (refl6Term (H_top6 ops)) k (reflShift k s))
      (glueTorus6All (H_top6 ops) k s) := by
    have h1 := glueTorus6_shift_sym (H_top6 ops) k (reflShift k s)
    rwa [reflShift_invol] at h1
  have eTot : GraphIso (glueTorus6All (H_top6 ops) k s)
      (glueTorus6All (H_top6 (ops.map reflOp6)) k (reflShift k s)) := eShift.symm.trans eGlue
  have hred : IsYDeltaReducible (glueTorus6All (H_top6 ops) k s) ↔
      IsYDeltaReducible (glueTorus6All (H_top6 (ops.map reflOp6)) k (reflShift k s)) :=
    ⟨isYDeltaReducible_of_graphIso eTot.symm, isYDeltaReducible_of_graphIso eTot⟩
  have hmin : HasToroidalForbiddenMinor (glueTorus6All (H_top6 ops) k s) ↔
      HasToroidalForbiddenMinor (glueTorus6All (H_top6 (ops.map reflOp6)) k (reflShift k s)) :=
    ⟨hasToroidalForbiddenMinor_of_graphIso eTot.symm, hasToroidalForbiddenMinor_of_graphIso eTot⟩
  rw [hred, hmin]
  exact h (ops.map reflOp6)

/-- Gluing invariance under $C_3$ rotations (`rot6Term`) for ALL `k : Nat` (including `k = 0`). -/
def iso_glueTorus6All_rot6Term (H : SixTermGraph) (k : Nat) (s r : Fin 3) :
    GraphIso (glueTorus6All (rot6Term H r) k s) (glueTorus6All H k s) := by
  cases k with
  | zero =>
    rw [glueTorus6All_zero, glueTorus6All_zero]
    have hstep : ∀ x y, k0Step (rot6Term H r) s x y ↔ k0Step H s x y := by
      intro x y; dsimp only [k0Step, rot6Term]
      have hadd : ∀ i : Fin 3, fin3Add (fin3Add i s) r = fin3Add (fin3Add i r) s := by
        revert s r; decide
      constructor
      · rintro ⟨i, h⟩; refine ⟨fin3Add i r, ?_⟩; rwa [← hadd i]
      · rintro ⟨j, h⟩
        let i : Fin 3 := fin3Add j ⟨(3 - r.val) % 3, Nat.mod_lt _ (by decide)⟩
        have hij : fin3Add i r = j := by
          dsimp only [i, fin3Add]; rcases j with ⟨vj, hvj⟩; rcases r with ⟨vr, hvr⟩
          apply Fin.ext; dsimp only; omega
        refine ⟨i, ?_⟩; rw [hadd i, hij]; exact h
    have heqv : ∀ x y, k0Eqv (rot6Term H r) s x y ↔ k0Eqv H s x y := by
      intro x y; constructor
      · intro h; induction h with
        | refl => exact .refl
        | head hs _ ih => exact ReflTransGen.head ((hstep _ _).mp hs) ih
      · intro h; induction h with
        | refl => exact .refl
        | head hs _ ih => exact ReflTransGen.head ((hstep _ _).mpr hs) ih
    have hcanon : ∀ u ∈ H.G.verts, k0Canon (rot6Term H r) s u = k0Canon H s u := by
      intro u _; dsimp only [k0Canon]
      have hvg : (rot6Term H r).G.verts = H.G.verts := rfl
      rw [hvg]; congr 2; funext w
      cases h1 : k0EqvBool (rot6Term H r) s w u <;> cases h2 : k0EqvBool H s w u
      · rfl
      · exact False.elim (by
          have := (k0EqvBool_iff (H := H) (s := s) w u).mp h2
          have := (k0EqvBool_iff (H := rot6Term H r) (s := s) w u).mpr ((heqv w u).mpr this)
          rw [h1] at this; exact Bool.noConfusion this)
      · exact False.elim (by
          have := (k0EqvBool_iff (H := rot6Term H r) (s := s) w u).mp h1
          have := (k0EqvBool_iff (H := H) (s := s) w u).mpr ((heqv w u).mp this)
          rw [h2] at this; exact Bool.noConfusion this)
      · rfl
    exact GraphIso.ofSameVerts
      (fun x => by
        dsimp only [glueTorus6_k0]
        rw [mem_dedupNat, mem_dedupNat, List.mem_map, List.mem_map]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (hcanon u hu).symm⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, hcanon u hu⟩)
      (fun {x y} _ _ => by
        dsimp only [glueTorus6_k0]
        constructor
        · rintro ⟨hne, u, v, hu, hv, h1, h2, hadj⟩
          exact ⟨hne, u, v, hu, hv, by rwa [← hcanon u hu], by rwa [← hcanon v hv], hadj⟩
        · rintro ⟨hne, u, v, hu, hv, h1, h2, hadj⟩
          exact ⟨hne, u, v, hu, hv, by rwa [hcanon u hu], by rwa [hcanon v hv], hadj⟩)
  | succ k' =>
    dsimp only [glueTorus6All]
    let k := k' + 1
    let b := freshNat H.G.verts
    let rotStrip : Nat → Nat := fun t => 3 * (t / 3) + (t % 3 + r.val) % 3
    let invStrip : Nat → Nat := fun t => 3 * (t / 3) + (t % 3 + (3 - r.val)) % 3
    let toF : Nat → Nat := fun u => if u < b then u else b + rotStrip (u - b)
    let invF : Nat → Nat := fun u => if u < b then u else b + invStrip (u - b)
    have hmem : ∀ (H' : SixTermGraph), H'.G = H.G →
        ∀ u, u ∈ (glueTorus6 H' k s).verts ↔ u ∈ H.G.verts ∨ ∃ t < 3 * (k - 1), u = b + t := by
      intro H' hG u; dsimp only [glueTorus6]; rw [hG, List.mem_append, List.mem_map]; simp only [List.mem_range]
      constructor
      · rintro (hu | ⟨t, ht, rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht, by omega⟩
      · rintro (hu | ⟨t, ht, rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht, by omega⟩
    have hleft : ∀ {x}, x ∈ (glueTorus6 (rot6Term H r) k s).verts → invF (toF x) = x := fun {x} hx => by
      rcases (hmem (rot6Term H r) rfl x).mp hx with hxH | ⟨t, _, rfl⟩
      · dsimp only [toF, invF]; rw [if_pos (lt_freshNat_of_mem hxH), if_pos (lt_freshNat_of_mem hxH)]
      · dsimp only [toF, invF, rotStrip, invStrip]
        have h1 : ¬ (b + t < b) := by omega
        rw [if_neg h1]
        have h2 : ¬ (b + (3 * ((b + t - b) / 3) + ((b + t - b) % 3 + r.val) % 3) < b) := by omega
        rw [if_neg h2]; have hr := r.isLt; omega
    have hright : ∀ {y}, y ∈ (glueTorus6 H k s).verts → toF (invF y) = y := fun {y} hy => by
      rcases (hmem H rfl y).mp hy with hyH | ⟨t, _, rfl⟩
      · dsimp only [toF, invF]; rw [if_pos (lt_freshNat_of_mem hyH), if_pos (lt_freshNat_of_mem hyH)]
      · dsimp only [toF, invF, rotStrip, invStrip]
        have h1 : ¬ (b + t < b) := by omega
        rw [if_neg h1]
        have h2 : ¬ (b + (3 * ((b + t - b) / 3) + ((b + t - b) % 3 + (3 - r.val)) % 3) < b) := by omega
        rw [if_neg h2]; have hr := r.isLt; omega
    have hto_inj : ∀ {x y}, x ∈ (glueTorus6 (rot6Term H r) k s).verts →
        y ∈ (glueTorus6 (rot6Term H r) k s).verts → toF x = toF y → x = y := fun hx hy h => by
      have := congrArg invF h; rwa [hleft hx, hleft hy] at this
    have hto_lv : ∀ (m : Nat) (i : Fin 3),
        toF (layerVert6 (rot6Term H r) k s m i) = layerVert6 H k s m (fin3Add i r) := by
      intro m i; dsimp only [layerVert6, rot6Term]
      by_cases hm0 : m = 0
      · subst hm0; simp only [↓reduceIte, toF]; rw [if_pos (lt_freshNat_of_mem (H.hbot _))]
      · rw [if_neg hm0, if_neg hm0]
        by_cases hmk : m = k
        · subst hmk; simp only [↓reduceIte, toF]; rw [if_pos (lt_freshNat_of_mem (H.htop _))]
          congr 1; apply Fin.ext; dsimp only [fin3Add]; have hi := i.isLt; have hs := s.isLt; have hr := r.isLt; omega
        · rw [if_neg hmk, if_neg hmk]; dsimp only [toF, rotStrip, fin3Add]
          have hge : ¬ (b + 3 * (m - 1) + i.val < b) := by omega
          rw [if_neg hge]; have hi := i.isLt; have hr := r.isLt; omega
    exact
      { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright
        map_mem := fun {x} hx => by
          rcases (hmem (rot6Term H r) rfl x).mp hx with hxH | ⟨t, ht, rfl⟩
          · exact (hmem H rfl _).mpr (Or.inl (by dsimp only [toF]; rw [if_pos (lt_freshNat_of_mem hxH)]; exact hxH))
          · exact (hmem H rfl _).mpr (Or.inr ⟨rotStrip t, by dsimp only [rotStrip]; omega, by
              dsimp only [toF]; rw [if_neg (by omega)]; rw [show b + t - b = t by omega]⟩)
        inv_mem := fun {y} hy => by
          rcases (hmem H rfl y).mp hy with hyH | ⟨t, ht, rfl⟩
          · exact (hmem (rot6Term H r) rfl _).mpr (Or.inl (by dsimp only [invF]; rw [if_pos (lt_freshNat_of_mem hyH)]; exact hyH))
          · exact (hmem (rot6Term H r) rfl _).mpr (Or.inr ⟨invStrip t, by dsimp only [invStrip]; omega, by
              dsimp only [invF]; rw [if_neg (by omega)]; rw [show b + t - b = t by omega]⟩)
        map_adj := fun {x y} hx hy => by
          have hlv_inv : ∀ (z : Nat) (hz : z ∈ (glueTorus6 (rot6Term H r) k s).verts)
              (m : Nat) (hm : m ≤ k) (idx : Fin 3),
              toF z = layerVert6 H k s m (fin3Add idx r) → z = layerVert6 (rot6Term H r) k s m idx := by
            intro z hz m hm idx heq
            have hlv_mem : layerVert6 (rot6Term H r) k s m idx ∈ (glueTorus6 (rot6Term H r) k s).verts := by
              dsimp only [layerVert6, rot6Term]
              split; · exact (hmem (rot6Term H r) rfl _).mpr (Or.inl (H.hbot _))
              · split; · exact (hmem (rot6Term H r) rfl _).mpr (Or.inl (H.htop _))
                · exact (hmem (rot6Term H r) rfl _).mpr (Or.inr ⟨3 * (m - 1) + idx.val, by omega, by omega⟩)
            exact hto_inj hz hlv_mem (heq.trans (hto_lv m idx).symm)
          dsimp only [glueTorus6, hbotAdj6]
          constructor
          · rintro (hG | ⟨hne, m, hm, i, b0, h⟩)
            · left; dsimp only [toF]
              rw [if_pos (lt_freshNat_of_mem (H.G.supported hG).1),
                  if_pos (lt_freshNat_of_mem (H.G.supported hG).2)]
              exact hG
            · right; refine ⟨fun heq => hne (hto_inj hx hy heq), m, hm, fin3Add i r, b0, ?_⟩
              have hj : fin3Add (if b0 then i else ⟨(i.val + (if m % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩) r =
                  (if b0 then fin3Add i r else ⟨((fin3Add i r).val + (if m % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩) := by
                cases b0
                · apply Fin.ext; dsimp only [fin3Add]; have hi := i.isLt; have hr := r.isLt
                  by_cases hme : m % 2 = 0 <;> simp [hme] <;> omega
                · rfl
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨hto_lv m i, by rw [hto_lv (m + 1), hj]⟩
              · exact Or.inr ⟨hto_lv m i, by rw [hto_lv (m + 1), hj]⟩
          · rintro (hG | ⟨hne, m, hm, i', b0, h⟩)
            · left
              rcases (hmem (rot6Term H r) rfl x).mp hx with hxH | ⟨tx, _, rfl⟩
              · rcases (hmem (rot6Term H r) rfl y).mp hy with hyH | ⟨ty, _, rfl⟩
                · dsimp only [toF] at hG
                  rw [if_pos (lt_freshNat_of_mem hxH), if_pos (lt_freshNat_of_mem hyH)] at hG
                  exact hG
                · exfalso; have hlt := lt_freshNat_of_mem (H.G.supported hG).2
                  dsimp only [toF] at hlt; rw [if_neg (by omega)] at hlt; omega
              · exfalso; have hlt := lt_freshNat_of_mem (H.G.supported hG).1
                dsimp only [toF] at hlt; rw [if_neg (by omega)] at hlt; omega
            · right
              let i : Fin 3 := fin3Add i' ⟨(3 - r.val) % 3, Nat.mod_lt _ (by decide)⟩
              have hi' : fin3Add i r = i' := by
                dsimp only [i, fin3Add]; rcases i' with ⟨vi, hvi⟩; rcases r with ⟨vr, hvr⟩
                apply Fin.ext; dsimp only; omega
              have hj : fin3Add (if b0 then i else ⟨(i.val + (if m % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩) r =
                  (if b0 then i' else ⟨(i'.val + (if m % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩) := by
                cases b0
                · rw [← hi']; apply Fin.ext; dsimp only [fin3Add]; have hi := i.isLt; have hr := r.isLt
                  by_cases hme : m % 2 = 0 <;> simp [hme] <;> omega
                · exact hi'
              refine ⟨fun heq => hne (heq ▸ rfl), m, hm, i, b0, ?_⟩
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨hlv_inv x hx m (by omega) i (by rwa [hi']),
                              hlv_inv y hy (m + 1) (by omega) _ (by rwa [hj])⟩
              · exact Or.inr ⟨hlv_inv y hy m (by omega) i (by rwa [hi']),
                              hlv_inv x hx (m + 1) (by omega) _ (by rwa [hj])⟩ }

/-- Unified gluing invariance under any allowed symmetry `sym : Fin 6`
    (`sym < 3` always; `sym ≥ 3` when `isD3Regime k s = true`). -/
def iso_glueTorus6All_sym6Term (H : SixTermGraph) (k : Nat) (s : Fin 3) (sym : Fin 6)
    (hallow : sym.val < 3 ∨ isD3Regime k s = true) :
    GraphIso (glueTorus6All (sym6Term H sym) k s) (glueTorus6All H k s) := by
  by_cases hlt : sym.val < 3
  · have heq : sym6Term H sym = rot6Term H ⟨sym.val % 3, Nat.mod_lt _ (by decide)⟩ := by
      dsimp only [sym6Term, rot6Term, symFin3]; simp only [hlt, ↓reduceIte]
    rw [heq]; exact iso_glueTorus6All_rot6Term H k s _
  · have hd3 : reflShift k s = s := by
      rcases hallow with h | h
      · exact False.elim (hlt h)
      · exact beq_iff_eq.mp h
    have heq : sym6Term H sym = rot6Term (refl6Term H) ⟨(sym.val - 3) % 3, Nat.mod_lt _ (by decide)⟩ := by
      dsimp only [sym6Term, rot6Term, refl6Term, symFin3]; simp only [hlt, ↓reduceIte]
    rw [heq]
    have e1 := iso_glueTorus6All_rot6Term (refl6Term H) k s ⟨(sym.val - 3) % 3, Nat.mod_lt _ (by decide)⟩
    have e2 := glueTorus6_shift_sym H k s
    rw [hd3] at e2
    exact e1.trans e2

/-- `Equiv6TermAll` is invariant under any allowed symmetry `sym : Fin 6`. -/
theorem equiv6TermAllStep_sym6Term {H₁ H₂ : SixTermGraph} {k : Nat} {s : Fin 3}
    (hs : Equiv6TermAllStep k s H₁ H₂) (sym : Fin 6)
    (hallow : sym.val < 3 ∨ isD3Regime k s = true) :
    Equiv6TermAllStep k s (sym6Term H₁ sym) (sym6Term H₂ sym) := by
  have hnt_sym : ∀ {H : SixTermGraph} {v : Nat}, IsNonTerm6 H v → IsNonTerm6 (sym6Term H sym) v :=
    fun hnt => ⟨fun i => hnt.1 (symFin3 sym i), fun i => hnt.2 (symFin3 sym i)⟩
  cases hs with
  | iso e ht hb =>
    exact .iso e (fun i => ht (symFin3 sym i)) (fun i => hb (symFin3 sym i))
  | isolated _ v hv hnt hN => exact .isolated (sym6Term H₁ sym) v hv (hnt_sym hnt) hN
  | deadEnd _ v a hv hnt hN => exact .deadEnd (sym6Term H₁ sym) v a hv (hnt_sym hnt) hN
  | series _ v a b hv hnt hab hN => exact .series (sym6Term H₁ sym) v a b hv (hnt_sym hnt) hab hN
  | wyeDelta _ v a b c hv hnt hab hbc hca hN =>
    exact .wyeDelta (sym6Term H₁ sym) v a b c hv (hnt_sym hnt) hab hbc hca hN
  | wyeDelta_rev _ v a b c hv hnt hab hbc hca hN hguard =>
    refine .wyeDelta_rev (sym6Term H₂ sym) v a b c hv (hnt_sym hnt) hab hbc hca hN (fun hk0 => ?_)
    have hstep_iff : ∀ x y, k0Step (sym6Term H₂ sym) s x y ↔ k0Step H₂ s x y := by
      intro x y; dsimp only [k0Step, sym6Term]
      by_cases hlt : sym.val < 3
      · have hfin_all : ∀ (sym0 : Fin 6) (s0 : Fin 3), sym0.val < 3 →
            ∀ i : Fin 3, symFin3 sym0 (fin3Add i s0) = fin3Add (symFin3 sym0 i) s0 := by decide
        have hfin := hfin_all sym s hlt
        constructor
        · rintro ⟨i, h⟩; exact ⟨symFin3 sym i, by rwa [← hfin i]⟩
        · rintro ⟨j, h⟩; refine ⟨symFin3Inv sym j, ?_⟩
          rw [symFin3_right_inv, hfin, symFin3_right_inv]; exact h
      · have hs0 : s = ⟨0, by decide⟩ := by
          rcases hallow with h | h
          · exact False.elim (hlt h)
          · have hd3 : reflShift k s = s := beq_iff_eq.mp h
            rw [hk0] at hd3; rcases s with ⟨sv, hsv⟩
            have hv := congrArg Fin.val hd3
            dsimp only [reflShift] at hv; simp only [Nat.zero_mod, ↓reduceIte] at hv
            apply Fin.ext; dsimp only; omega
        subst hs0
        have hfin : ∀ i : Fin 3, fin3Add i ⟨0, by decide⟩ = i := by decide
        constructor
        · rintro ⟨i, h⟩; refine ⟨symFin3 sym i, ?_⟩; simpa only [hfin] using h
        · rintro ⟨j, h⟩; refine ⟨symFin3Inv sym j, ?_⟩
          simpa only [hfin, symFin3_right_inv] using h
    have heqv_sym : ∀ x y, k0Eqv (sym6Term H₂ sym) s x y → k0Eqv H₂ s x y := by
      intro x y h; induction h with
      | refl => exact .refl
      | head hst _ ih => exact ReflTransGen.head ((hstep_iff _ _).mp hst) ih
    have ⟨h1, h2, h3⟩ := hguard hk0
    exact ⟨fun h => h1 (heqv_sym _ _ h), fun h => h2 (heqv_sym _ _ h), fun h => h3 (heqv_sym _ _ h)⟩

theorem equiv6TermAll_sym6Term {H₁ H₂ : SixTermGraph} {k : Nat} {s : Fin 3}
    (heq : Equiv6TermAll k s H₁ H₂) (sym : Fin 6)
    (hallow : sym.val < 3 ∨ isD3Regime k s = true) :
    Equiv6TermAll k s (sym6Term H₁ sym) (sym6Term H₂ sym) := by
  induction heq with
  | refl => exact .refl
  | head hs _ ih => exact ReflTransGen.head (equiv6TermAllStep_sym6Term hs sym hallow) ih

/-- `applyOp6` commutes with `sym6Term` via `symOp6` (up to terminal-preserving isomorphism). -/
theorem iso_applyOp6_sym6Term (H : SixTermGraph) (sym : Fin 6) (op : Op6) :
    ∃ e : GraphIso (applyOp6 (sym6Term H sym) op).G (sym6Term (applyOp6 H (symOp6 sym op)) sym).G,
      (∀ i, e.toFun ((applyOp6 (sym6Term H sym) op).top i) = (sym6Term (applyOp6 H (symOp6 sym op)) sym).top i) ∧
      (∀ i, e.toFun ((applyOp6 (sym6Term H sym) op).bot i) = (sym6Term (applyOp6 H (symOp6 sym op)) sym).bot i) := by
  have hEdge : ∀ (i j : Fin 3) (hij : i ≠ j) (i' j' : Fin 3) (hij' : i' ≠ j'),
      (symFin3 sym i = i' ∧ symFin3 sym j = j') ∨ (symFin3 sym i = j' ∧ symFin3 sym j = i') →
      ∃ e : GraphIso (addEdgeBot6 (sym6Term H sym) i j hij).G (sym6Term (addEdgeBot6 H i' j' hij') sym).G,
        (∀ l, e.toFun ((addEdgeBot6 (sym6Term H sym) i j hij).top l) = (sym6Term (addEdgeBot6 H i' j' hij') sym).top l) ∧
        (∀ l, e.toFun ((addEdgeBot6 (sym6Term H sym) i j hij).bot l) = (sym6Term (addEdgeBot6 H i' j' hij') sym).bot l) := by
    intro i j hij i' j' hij' hpair
    refine ⟨GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => ?_), fun _ => rfl, fun _ => rfl⟩
    dsimp only [addEdgeBot6, addEdgeGraph, sym6Term]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · constructor
      · rintro (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
      · rintro (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
  have hPend : ∀ (idx idx' : Fin 3), symFin3 sym idx = idx' →
      ∃ e : GraphIso (addPendantBot6 (sym6Term H sym) idx).G (sym6Term (addPendantBot6 H idx') sym).G,
        (∀ l, e.toFun ((addPendantBot6 (sym6Term H sym) idx).top l) = (sym6Term (addPendantBot6 H idx') sym).top l) ∧
        (∀ l, e.toFun ((addPendantBot6 (sym6Term H sym) idx).bot l) = (sym6Term (addPendantBot6 H idx') sym).bot l) := by
    intro idx idx' hidx; subst hidx
    refine ⟨GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun _ _ => Iff.rfl), fun _ => rfl, fun l => ?_⟩
    dsimp only [addPendantBot6, sym6Term, GraphIso.ofSameVerts, id]
    have hiff : l = idx ↔ symFin3 sym l = symFin3 sym idx := ⟨fun h => h ▸ rfl, symFin3_inj sym⟩
    by_cases hl : l = idx
    · rw [if_pos hl, if_pos (hiff.mp hl)]
    · rw [if_neg hl, if_neg (mt hiff.mpr hl)]
  have hsym_cases : sym = ⟨0, by decide⟩ ∨ sym = ⟨1, by decide⟩ ∨ sym = ⟨2, by decide⟩ ∨
      sym = ⟨3, by decide⟩ ∨ sym = ⟨4, by decide⟩ ∨ sym = ⟨5, by decide⟩ := by
    rcases sym with ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases hsym_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases op <;> first
      | exact hEdge _ _ (by decide) _ _ (by decide) (by decide)
      | exact hPend _ _ (by decide)

/-! ### Section 4: Verified Toroidal Automaton Checker & Soundness Theorem -/

/-- Inverse of `sym : Fin 6` in $D_3$ (`symFin3 (sym6Inv sym) i = symFin3Inv sym i`). -/
def sym6Inv (sym : Fin 6) : Fin 6 :=
  match sym.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨4, by decide⟩
  | _ => ⟨5, by decide⟩

theorem symFin3_inv (sym : Fin 6) (i : Fin 3) :
    symFin3 (sym6Inv sym) i = symFin3Inv sym i := by
  revert sym i; decide

theorem sym6Inv_lt3_iff (sym : Fin 6) : (sym6Inv sym).val < 3 ↔ sym.val < 3 := by
  revert sym; decide

/-- $D_3$ symmetry action on `F6Term`. -/
def fSym6Term (H : F6Term) (sym : Fin 6) : F6Term :=
  match sym.val with
  | 0 => H
  | 1 => { g := H.g, u1 := H.v1, v1 := H.w1, w1 := H.u1, a := H.b, b := H.c, c := H.a }
  | 2 => { g := H.g, u1 := H.w1, v1 := H.u1, w1 := H.v1, a := H.c, b := H.a, c := H.b }
  | 3 => { g := H.g, u1 := H.u1, v1 := H.w1, w1 := H.v1, a := H.a, b := H.c, c := H.b }
  | 4 => { g := H.g, u1 := H.w1, v1 := H.v1, w1 := H.u1, a := H.c, b := H.b, c := H.a }
  | _ => { g := H.g, u1 := H.v1, v1 := H.u1, w1 := H.w1, a := H.b, b := H.a, c := H.c }

private theorem f6Valid_nodup_local {H : F6Term} (h : f6Valid H = true) : H.g.verts.Nodup := by
  dsimp only [f6Valid] at h; simp only [Bool.and_eq_true] at h
  exact isNodupBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1

private theorem f6Valid_edges_local {H : F6Term} (h : f6Valid H = true) {p : Nat × Nat} (hp : p ∈ H.g.edges) :
    p.1 ∈ H.g.verts ∧ p.2 ∈ H.g.verts := by
  dsimp only [f6Valid] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.2 p hp

private theorem f6Valid_sym6Term {H : F6Term} (h : f6Valid H = true) (sym : Fin 6) :
    f6Valid (fSym6Term H sym) = true := by
  dsimp only [f6Valid] at h ⊢
  simp only [Bool.and_eq_true, bne_iff_ne] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, he⟩, hu⟩, hv⟩, hw⟩, ha⟩, hb⟩, hc⟩, huv⟩, hvw⟩, hwu⟩, hab⟩, hbc⟩, hca⟩
  rcases sym with ⟨sv, hsv⟩
  match sv, hsv with
  | 0, _ => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, he⟩, hu⟩, hv⟩, hw⟩, ha⟩, hb⟩, hc⟩, huv⟩, hvw⟩, hwu⟩, hab⟩, hbc⟩, hca⟩
  | 1, _ => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, he⟩, hv⟩, hw⟩, hu⟩, hb⟩, hc⟩, ha⟩, hvw⟩, hwu⟩, huv⟩, hbc⟩, hca⟩, hab⟩
  | 2, _ => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, he⟩, hw⟩, hu⟩, hv⟩, hc⟩, ha⟩, hb⟩, hwu⟩, huv⟩, hvw⟩, hca⟩, hab⟩, hbc⟩
  | 3, _ => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, he⟩, hu⟩, hw⟩, hv⟩, ha⟩, hc⟩, hb⟩, hwu.symm⟩, hvw.symm⟩, huv.symm⟩, hca.symm⟩, hbc.symm⟩, hab.symm⟩
  | 4, _ => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, he⟩, hw⟩, hv⟩, hu⟩, hc⟩, hb⟩, ha⟩, hvw.symm⟩, huv.symm⟩, hwu.symm⟩, hbc.symm⟩, hab.symm⟩, hca.symm⟩
  | 5, _ => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, he⟩, hv⟩, hu⟩, hw⟩, hb⟩, ha⟩, hc⟩, huv.symm⟩, hwu.symm⟩, hvw.symm⟩, hab.symm⟩, hca.symm⟩, hbc.symm⟩

private theorem f6ToSixTerm_sym6Term {H : F6Term} (h : f6Valid H = true) (sym : Fin 6) :
    f6ToSixTerm (fSym6Term H sym) (f6Valid_sym6Term h sym) = sym6Term (f6ToSixTerm H h) sym := by
  have hsym_cases : sym = ⟨0, by decide⟩ ∨ sym = ⟨1, by decide⟩ ∨ sym = ⟨2, by decide⟩ ∨
      sym = ⟨3, by decide⟩ ∨ sym = ⟨4, by decide⟩ ∨ sym = ⟨5, by decide⟩ := by
    rcases sym with ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl)) | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases hsym_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [f6ToSixTerm, sym6Term, fSym6Term]; simp only [SixTermGraph.mk.injEq]; refine ⟨trivial, ?_, ?_⟩ <;>
      (funext i
       have hi : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
         rcases i with ⟨iv, hiv⟩; match iv, hiv with | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl) | 2, _ => exact Or.inr (Or.inr rfl)
       rcases hi with rfl | rfl | rfl <;> rfl))

/-! #### Computable $k = 0$ Gluing (`fGlueK0`) & Unified Gluing (`fGlueAll`) -/

def fTop6 (H : F6Term) (i : Fin 3) : Nat :=
  match i.val with | 0 => H.u1 | 1 => H.v1 | _ => H.w1

def fBot6 (H : F6Term) (i : Fin 3) : Nat :=
  match i.val with | 0 => H.a | 1 => H.b | _ => H.c

private theorem fIsNonTerm6_sound_local {H : F6Term} (h : f6Valid H = true) {v : Nat}
    (hnt : fIsNonTerm6 H v = true) : IsNonTerm6 (f6ToSixTerm H h) v := by
  dsimp only [fIsNonTerm6] at hnt
  simp only [Bool.and_eq_true, bne_iff_ne] at hnt
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rcases i with ⟨iv, hiv⟩; match iv, hiv with
    | 0, _ => exact hnt.1.1.1.1.1 | 1, _ => exact hnt.1.1.1.1.2 | 2, _ => exact hnt.1.1.1.2
  · rcases i with ⟨iv, hiv⟩; match iv, hiv with
    | 0, _ => exact hnt.1.1.2 | 1, _ => exact hnt.1.2 | 2, _ => exact hnt.2

def fK0EqvBool (H : F6Term) (s : Fin 3) (x y : Nat) : Bool :=
  if x == y then true
  else if fIsNonTerm6 H x || fIsNonTerm6 H y then false
  else
    (k0Reach
      H.a H.b H.c
      (fTop6 H (fin3Add ⟨0, by decide⟩ s))
      (fTop6 H (fin3Add ⟨1, by decide⟩ s))
      (fTop6 H (fin3Add ⟨2, by decide⟩ s))
      7 x).contains y

private theorem fK0EqvBool_eq {H : F6Term} (h : f6Valid H = true) (s : Fin 3) (x y : Nat) :
    fK0EqvBool H s x y = k0EqvBool (f6ToSixTerm H h) s x y := by
  unfold fK0EqvBool
  by_cases hxy : x = y
  · subst hxy
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ((k0EqvBool_iff (f6ToSixTerm H h) s x x).mpr .refl).symm
  · rw [if_neg (by simp [hxy])]
    by_cases hnt : fIsNonTerm6 H x = true ∨ fIsNonTerm6 H y = true
    · have hcond : (fIsNonTerm6 H x || fIsNonTerm6 H y) = true := by
        rcases hnt with hx | hy
        · simp [hx]
        · simp [hy]
      rw [if_pos hcond]
      symm; apply Bool.eq_false_iff.mpr
      intro hk
      have heqv := (k0EqvBool_iff (f6ToSixTerm H h) s x y).mp hk
      rcases hnt with hx | hy
      · exact hxy (k0Eqv_of_nonTerm6 (fIsNonTerm6_sound_local h hx) heqv).symm
      · exact hxy (k0Eqv_of_nonTerm6 (fIsNonTerm6_sound_local h hy) (k0Eqv_symm heqv))
    · have hcond : (fIsNonTerm6 H x || fIsNonTerm6 H y) = false := by
        cases hx : fIsNonTerm6 H x <;> cases hy : fIsNonTerm6 H y
        · rfl
        · exact False.elim (hnt (Or.inr hy))
        · exact False.elim (hnt (Or.inl hx))
        · exact False.elim (hnt (Or.inl hx))
      rw [if_neg (by simp [hcond])]
      unfold k0EqvBool; congr 1

attribute [irreducible] fK0EqvBool

def fK0Canon (H : F6Term) (s : Fin 3) (v : Nat) : Nat :=
  (H.g.verts.find? (fun u => fK0EqvBool H s u v)).getD v

private theorem fK0Canon_eq {H : F6Term} (h : f6Valid H = true) (s : Fin 3) (v : Nat) :
    fK0Canon H s v = k0Canon (f6ToSixTerm H h) s v := by
  dsimp only [fK0Canon, k0Canon, f6ToSixTerm]
  congr 2; funext u; exact fK0EqvBool_eq h s u v

/-- Computable $k = 0$ quotient graph matching `glue_state(..., k=0, ...)` first-occurrence vertex indexing `0..rn-1`. -/
def fGlueK0 (H : F6Term) (s : Fin 3) : FGraph :=
  let classes := (dedupNat (H.g.verts.map (fK0Canon H s)).reverse).reverse
  let idxOfVert (u : Nat) : Nat := classes.idxOf (fK0Canon H s u)
  { verts := List.range classes.length
    edges := H.g.edges.map (fun p => (idxOfVert p.1, idxOfVert p.2)) }

theorem fGlueK0_nodup (H : F6Term) (s : Fin 3) : (fGlueK0 H s).verts.Nodup :=
  List.nodup_range

private theorem idxOf_lt_length {l : List Nat} {x : Nat} (hx : x ∈ l) : l.idxOf x < l.length := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    dsimp only [List.idxOf, List.findIdx, List.findIdx.go]
    by_cases hax : a == x
    · simp [hax]
    · have hf : (a == x) = false := Bool.eq_false_iff.mpr hax
      rw [hf]
      have hne : a ≠ x := fun h => hax (by simp [h])
      have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left hne.symm
      have := ih hxt
      have hshift : ∀ (f : Nat → Bool) (m : List Nat) (k : Nat),
          List.findIdx.go f m (k + 1) = List.findIdx.go f m k + 1 := by
        intro f m; induction m with
        | nil => intro k; rfl
        | cons b bs ihb =>
          intro k; dsimp only [List.findIdx.go]
          cases f b
          · exact ihb (k + 1)
          · rfl
      dsimp only [cond, List.length_cons]
      rw [hshift]
      dsimp only [List.idxOf, List.findIdx] at this
      omega

private theorem getElem_idxOf {l : List Nat} {x : Nat} (hx : x ∈ l) :
    l[l.idxOf x]'(idxOf_lt_length hx) = x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax
      have h0 : (a :: t).idxOf a = 0 := by simp [List.idxOf, List.findIdx, List.findIdx.go]
      simp [h0]
    · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      have hstep : (a :: t).idxOf x = t.idxOf x + 1 := by
        dsimp only [List.idxOf, List.findIdx, List.findIdx.go]
        have hf : (a == x) = false := beq_false_of_ne hax
        rw [hf]
        have hshift : ∀ (f : Nat → Bool) (m : List Nat) (k : Nat),
            List.findIdx.go f m (k + 1) = List.findIdx.go f m k + 1 := by
          intro f m; induction m with
          | nil => intro k; rfl
          | cons b bs ihb =>
            intro k; dsimp only [List.findIdx.go]; cases f b; exact ihb (k + 1); rfl
        exact hshift _ t 0
      simp only [hstep, List.getElem_cons_succ]
      exact ih hxt

private theorem idxOf_getElem_of_nodup {l : List Nat} (hnd : l.Nodup) {i : Nat} (hi : i < l.length) :
    l.idxOf (l[i]'hi) = i := by
  induction l generalizing i with
  | nil => cases hi
  | cons a t ih =>
    have ⟨hat, hndt⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero => simp [List.idxOf, List.findIdx, List.findIdx.go]
    | succ i' =>
      have hi' : i' < t.length := Nat.lt_of_succ_lt_succ hi
      have hne : a ≠ t[i']'hi' := fun h => hat (h ▸ List.getElem_mem hi')
      have hstep : (a :: t).idxOf (t[i']'hi') = t.idxOf (t[i']'hi') + 1 := by
        dsimp only [List.idxOf, List.findIdx, List.findIdx.go]
        rw [beq_false_of_ne hne]
        have hshift : ∀ (f : Nat → Bool) (m : List Nat) (k : Nat),
            List.findIdx.go f m (k + 1) = List.findIdx.go f m k + 1 := by
          intro f m; induction m with
          | nil => intro k; rfl
          | cons b bs ihb =>
            intro k; dsimp only [List.findIdx.go]; cases f b; exact ihb (k + 1); rfl
        exact hshift _ t 0
      simp only [List.getElem_cons_succ, hstep, ih hndt hi']

/-- Exact graph isomorphism between semantic `glueTorus6_k0` and computable `fGlueK0`. -/
def iso_fGlueK0 {H : F6Term} (h : f6Valid H = true) (s : Fin 3) :
    GraphIso (glueTorus6_k0 (f6ToSixTerm H h) s) (fToActive6 (fGlueK0 H s) (fGlueK0_nodup H s)) := by
  let classes := (dedupNat (H.g.verts.map (fK0Canon H s)).reverse).reverse
  have hcls_mem : ∀ z, z ∈ classes ↔ z ∈ (glueTorus6_k0 (f6ToSixTerm H h) s).verts := by
    intro z
    dsimp only [classes, glueTorus6_k0, f6ToSixTerm]
    rw [List.mem_reverse, mem_dedupNat, List.mem_reverse, mem_dedupNat, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (fK0Canon_eq h s u).symm⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, fK0Canon_eq h s u⟩
  have hcls_nd : classes.Nodup :=
    List.pairwise_reverse.mpr ((dedupNat_nodup _).imp (fun h => h.symm))
  have hedges : ∀ p ∈ H.g.edges, p.1 ∈ H.g.verts ∧ p.2 ∈ H.g.verts :=
    fun _ hp => f6Valid_edges_local h hp
  let toF : Nat → Nat := fun x => classes.idxOf x
  let invF : Nat → Nat := fun i => classes.getD i 0
  have hinv_eq : ∀ {i}, (hi : i < classes.length) → invF i = classes[i]'hi := fun {i} hi => by
    dsimp only [invF, List.getD]; simp [List.getElem?_eq_getElem hi]
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun {x} hx => by
        have hx' : x ∈ classes := (hcls_mem x).mpr hx
        rw [hinv_eq (idxOf_lt_length hx'), getElem_idxOf hx']
      right_inv := fun {i} hi => by
        have hi' : i < classes.length := List.mem_range.mp hi
        dsimp only [toF]
        rw [hinv_eq hi', idxOf_getElem_of_nodup hcls_nd hi']
      map_mem := fun {x} hx => List.mem_range.mpr (idxOf_lt_length ((hcls_mem x).mpr hx))
      inv_mem := fun {i} hi => by
        have hi' : i < classes.length := List.mem_range.mp hi
        rw [← hcls_mem, hinv_eq hi']; exact List.getElem_mem hi'
      map_adj := fun {x y} hx hy => by
        have hx' : x ∈ classes := (hcls_mem x).mpr hx
        have hy' : y ∈ classes := (hcls_mem y).mpr hy
        have hto_inj : toF x = toF y ↔ x = y :=
          ⟨fun heq => by have := congrArg invF heq; rwa [hinv_eq (idxOf_lt_length hx'), getElem_idxOf hx', hinv_eq (idxOf_lt_length hy'), getElem_idxOf hy'] at this,
           fun heq => heq ▸ rfl⟩
        have hidx_eq : ∀ u ∈ H.g.verts, classes.idxOf (fK0Canon H s u) = toF x ↔ k0Canon (f6ToSixTerm H h) s u = x := by
          intro u hu
          have hcu : fK0Canon H s u ∈ classes :=
            List.mem_reverse.mpr (mem_dedupNat.mpr (List.mem_reverse.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)))
          rw [← fK0Canon_eq h s u]
          exact ⟨fun heq => by have := congrArg invF heq; rwa [hinv_eq (idxOf_lt_length hcu), getElem_idxOf hcu, hinv_eq (idxOf_lt_length hx'), getElem_idxOf hx'] at this,
                 fun heq => heq ▸ rfl⟩
        have hidx_eq_y : ∀ u ∈ H.g.verts, classes.idxOf (fK0Canon H s u) = toF y ↔ k0Canon (f6ToSixTerm H h) s u = y := by
          intro u hu
          have hcu : fK0Canon H s u ∈ classes :=
            List.mem_reverse.mpr (mem_dedupNat.mpr (List.mem_reverse.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)))
          rw [← fK0Canon_eq h s u]
          exact ⟨fun heq => by have := congrArg invF heq; rwa [hinv_eq (idxOf_lt_length hcu), getElem_idxOf hcu, hinv_eq (idxOf_lt_length hy'), getElem_idxOf hy'] at this,
                 fun heq => heq ▸ rfl⟩
        dsimp only [glueTorus6_k0, fToActive6, fAdj, fGlueK0]
        have hvg : (f6ToSixTerm H h).G.verts = H.g.verts := rfl
        have hadjg : ∀ a b, (f6ToSixTerm H h).G.adj a b ↔
            ((a ≠ b ∧ a ∈ H.g.verts) ∧ b ∈ H.g.verts) ∧
              ∃ p ∈ H.g.edges, (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a) := fun a b => by
          dsimp only [f6ToSixTerm, fToActive6, fAdj]
          simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
            List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
        simp only [hvg, hadjg, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
          List.any_eq_true, List.mem_map, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨hne, u, v, hu, hv, hu_eq, hv_eq, ⟨⟨⟨_, _⟩, _⟩, p, hp, hm⟩⟩
          refine ⟨⟨⟨mt hto_inj.mp hne, List.mem_range.mpr (idxOf_lt_length hx')⟩,
                   List.mem_range.mpr (idxOf_lt_length hy')⟩,
            (classes.idxOf (fK0Canon H s p.1), classes.idxOf (fK0Canon H s p.2)),
            ⟨p, hp, rfl⟩, ?_⟩
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(hidx_eq p.1 (h1 ▸ hu)).mpr (h1 ▸ hu_eq), (hidx_eq_y p.2 (h2 ▸ hv)).mpr (h2 ▸ hv_eq)⟩
          · exact Or.inr ⟨(hidx_eq_y p.1 (h1 ▸ hv)).mpr (h1 ▸ hv_eq), (hidx_eq p.2 (h2 ▸ hu)).mpr (h2 ▸ hu_eq)⟩
        · rintro ⟨⟨⟨hne, _⟩, _⟩, _, ⟨p, hp, rfl⟩, hm⟩
          have ⟨hp1, hp2⟩ := hedges p hp
          have hp_ne : p.1 ≠ p.2 := fun heq => by
            rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hne (h1.symm.trans (by rw [heq]; exact h2))
            · exact hne (h2.symm.trans (by rw [← heq]; exact h1))
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨mt hto_inj.mpr hne, p.1, p.2, hp1, hp2,
              (hidx_eq p.1 hp1).mp h1, (hidx_eq_y p.2 hp2).mp h2,
              ⟨⟨⟨hp_ne, hp1⟩, hp2⟩, p, hp, Or.inl ⟨rfl, rfl⟩⟩⟩
          · exact ⟨mt hto_inj.mpr hne, p.2, p.1, hp2, hp1,
              (hidx_eq p.2 hp2).mp h2, (hidx_eq_y p.1 hp1).mp h1,
              ⟨⟨⟨hp_ne.symm, hp2⟩, hp1⟩, p, hp, Or.inr ⟨rfl, rfl⟩⟩⟩ }

/-- Unified computable toroidal gluing for ALL `k : Nat` (`k = 0` uses `fGlueK0`; `k ≥ 1` uses `fGluePos6`). -/
def fGlueAll (H : F6Term) (k : Nat) (s : Fin 3) : FGraph :=
  if k = 0 then fGlueK0 H s else fGluePos6 H k s

theorem fGlueAll_nodup {H : F6Term} (h : f6Valid H = true) (k : Nat) (s : Fin 3) :
    (fGlueAll H k s).verts.Nodup := by
  cases k with
  | zero => exact fGlueK0_nodup H s
  | succ k' => exact fGluePos6_nodup h (k' + 1) s

def iso_fGlueAll {H : F6Term} (h : f6Valid H = true) (k : Nat) (s : Fin 3) :
    GraphIso (glueTorus6All (f6ToSixTerm H h) k s) (fToActive6 (fGlueAll H k s) (fGlueAll_nodup h k s)) := by
  cases k with
  | zero => exact iso_fGlueK0 h s
  | succ k' => exact iso_fGluePos6 h (k' + 1) s

/-! #### Verified 6-Terminal Transition Checker (`stepF6TermAll`, `checkTermCertAll`) -/

/-- One atomic 6-terminal move for regime `(k, s)` (with exact $k = 0$ distinct-class guard on `d2y`). -/
def stepF6TermAll (k : Nat) (s : Fin 3) (H : F6Term) (mv : AtomicMove) : Option F6Term :=
  match mv with
  | .d2y w a b c =>
    if k == 0 && (fK0EqvBool H s a b || fK0EqvBool H s b c || fK0EqvBool H s c a) then none
    else (stepFGraph6 H.g (.d2y w a b c)).map (fun g' => { H with g := g' })
  | _ => stepF6Term H mv

private theorem isNodupBool_of_nodup_local {l : List Nat} (h : l.Nodup) : isNodupBool l = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp h
    simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    exact ⟨ha, ih ht⟩

private theorem stepF6TermAll_sound {k : Nat} {s : Fin 3} {H H' : F6Term} {mv : AtomicMove}
    (h : f6Valid H = true) (hst : stepF6TermAll k s H mv = some H') :
    ∃ (h' : f6Valid H' = true), Equiv6TermAll k s (f6ToSixTerm H h) (f6ToSixTerm H' h') := by
  have hnd := f6Valid_nodup_local h
  have hedges : ∀ p ∈ H.g.edges, p.1 ∈ H.g.verts ∧ p.2 ∈ H.g.verts :=
    fun _ hp => f6Valid_edges_local h hp
  have hv_all := h
  dsimp only [f6Valid] at hv_all
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at hv_all
  have mk_valid : ∀ (g' : FGraph) (hnd' : g'.verts.Nodup)
      (hed' : ∀ p ∈ g'.edges, p.1 ∈ g'.verts ∧ p.2 ∈ g'.verts)
      (ht : H.u1 ∈ g'.verts ∧ H.v1 ∈ g'.verts ∧ H.w1 ∈ g'.verts ∧
            H.a ∈ g'.verts ∧ H.b ∈ g'.verts ∧ H.c ∈ g'.verts),
      f6Valid { H with g := g' } = true := by
    intro g' hnd' hed' ht
    dsimp only [f6Valid]
    simp only [isNodupBool_of_nodup_local hnd', Bool.and_eq_true, List.all_eq_true,
      List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne, true_and]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hed', ht.1⟩, ht.2.1⟩, ht.2.2.1⟩, ht.2.2.2.1⟩, ht.2.2.2.2.1⟩, ht.2.2.2.2.2⟩,
      hv_all.1.1.1.1.1.2⟩, hv_all.1.1.1.1.2⟩, hv_all.1.1.1.2⟩, hv_all.1.1.2⟩, hv_all.1.2⟩, hv_all.2⟩
  have hdel_valid : ∀ (v : Nat) (S : List Nat) (hnt : fIsNonTerm6 H v = true)
      (hN : fHasExactNbrs H.g v S = true),
      f6Valid { H with g := fDelConnect H.g v S } = true := by
    intro v S hnt hN
    have hnd' : (H.g.verts.erase v).Nodup := hnd.erase v
    have hnt_s := fIsNonTerm6_sound_local h hnt
    have hnt_raw := hnt
    dsimp only [fIsNonTerm6] at hnt_raw
    simp only [Bool.and_eq_true, bne_iff_ne] at hnt_raw
    have hN_s := fHasExactNbrs6_sound hnd hN
    have hS_sub : ∀ u ∈ S, u ∈ H.g.verts.erase v := by
      intro u hu
      have hadj := (hN_s u).mpr hu
      exact (mem_erase_nodup_iff hnd).mpr ⟨fun heq => (fToActive6 H.g hnd).loopless v (heq ▸ hadj),
        ((fToActive6 H.g hnd).supported hadj).2⟩
    refine mk_valid _ hnd' (fun p hp => ?_)
      ⟨(mem_erase_nodup_iff hnd).mpr ⟨hnt_raw.1.1.1.1.1.symm, hv_all.1.1.1.1.1.1.1.1.1.1.1.2⟩,
       (mem_erase_nodup_iff hnd).mpr ⟨hnt_raw.1.1.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.1.1.2⟩,
       (mem_erase_nodup_iff hnd).mpr ⟨hnt_raw.1.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.1.2⟩,
       (mem_erase_nodup_iff hnd).mpr ⟨hnt_raw.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.2⟩,
       (mem_erase_nodup_iff hnd).mpr ⟨hnt_raw.1.2.symm, hv_all.1.1.1.1.1.1.1.2⟩,
       (mem_erase_nodup_iff hnd).mpr ⟨hnt_raw.2.symm, hv_all.1.1.1.1.1.1.2⟩⟩
    dsimp only [fDelConnect] at hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · rw [List.mem_filter] at hp
      simp only [Bool.and_eq_true, bne_iff_ne] at hp
      have ⟨h1, h2⟩ := hedges p hp.1
      exact ⟨(mem_erase_nodup_iff hnd).mpr ⟨hp.2.1, h1⟩, (mem_erase_nodup_iff hnd).mpr ⟨hp.2.2, h2⟩⟩
    · rw [List.mem_flatMap] at hp
      rcases hp with ⟨a, haS, hp⟩
      rw [List.mem_map] at hp
      rcases hp with ⟨b, hbS, rfl⟩
      exact ⟨hS_sub a haS, hS_sub b hbS⟩
  have hdelV_valid : ∀ (v : Nat) (hnt : fIsNonTerm6 H v = true),
      f6Valid { H with g := fDelVertex H.g v } = true := by
    intro v hnt
    have hnd' : (H.g.verts.erase v).Nodup := hnd.erase v
    have hnt_raw := hnt
    dsimp only [fIsNonTerm6] at hnt_raw
    simp only [Bool.and_eq_true, bne_iff_ne] at hnt_raw
    refine mk_valid _ hnd' (fun p hp => ?_)
      ⟨(mem_erase_nodup_iff hnd).mpr ⟨hnt_raw.1.1.1.1.1.symm, hv_all.1.1.1.1.1.1.1.1.1.1.1.2⟩,
       (mem_erase_nodup_iff hnd).mpr ⟨hnt_raw.1.1.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.1.1.2⟩,
       (mem_erase_nodup_iff hnd).mpr ⟨hnt_raw.1.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.1.2⟩,
       (mem_erase_nodup_iff hnd).mpr ⟨hnt_raw.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.2⟩,
       (mem_erase_nodup_iff hnd).mpr ⟨hnt_raw.1.2.symm, hv_all.1.1.1.1.1.1.1.2⟩,
       (mem_erase_nodup_iff hnd).mpr ⟨hnt_raw.2.symm, hv_all.1.1.1.1.1.1.2⟩⟩
    dsimp only [fDelVertex] at hp; rw [List.mem_filter] at hp
    simp only [Bool.and_eq_true, bne_iff_ne] at hp
    have ⟨h1, h2⟩ := hedges p hp.1
    exact ⟨(mem_erase_nodup_iff hnd).mpr ⟨hp.2.1, h1⟩, (mem_erase_nodup_iff hnd).mpr ⟨hp.2.2, h2⟩⟩
  cases mv with
  | sp0 v =>
    dsimp only [stepF6TermAll, stepF6Term, stepFGraph6] at hst
    split at hst
    · rename_i hnt; split at hst
      · rename_i hcond; simp only [Option.map_some, Option.some.injEq] at hst; subst hst
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcond
        have h' := hdelV_valid v hnt
        refine ⟨h', ReflTransGen.head (.isolated (f6ToSixTerm H h) v hcond.1 (fIsNonTerm6_sound_local h hnt)
          (fHasExactNbrs6_sound hnd hcond.2)) (ReflTransGen.single (.iso (iso_fDelVertex' H.g v hnd) (fun _ => rfl) (fun _ => rfl)))⟩
      · simp at hst
    · cases hst
  | sp1 v a =>
    dsimp only [stepF6TermAll, stepF6Term, stepFGraph6] at hst
    split at hst
    · rename_i hnt; split at hst
      · rename_i hcond; simp only [Option.map_some, Option.some.injEq] at hst; subst hst
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcond
        have h' := hdelV_valid v hnt
        refine ⟨h', ReflTransGen.head (.deadEnd (f6ToSixTerm H h) v a hcond.1 (fIsNonTerm6_sound_local h hnt)
          (fHasExactNbrs6_sound hnd hcond.2)) (ReflTransGen.single (.iso (iso_fDelVertex' H.g v hnd) (fun _ => rfl) (fun _ => rfl)))⟩
      · simp at hst
    · cases hst
  | sp2 v a b =>
    dsimp only [stepF6TermAll, stepF6Term, stepFGraph6] at hst
    split at hst
    · rename_i hnt; split at hst
      · rename_i hcond; simp only [Option.map_some, Option.some.injEq] at hst; subst hst
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at hcond
        have h' := hdel_valid v [a, b] hnt hcond.2
        have hN := fHasExactNbrs6_sound hnd hcond.2
        refine ⟨h', ReflTransGen.head (.series (f6ToSixTerm H h) v a b hcond.1.1 (fIsNonTerm6_sound_local h hnt)
          hcond.1.2 hN) (ReflTransGen.single (.iso (iso_fDelConnect' H.g v [a, b] hnd (hasExactNeighbors_subset_erase hN)) (fun _ => rfl) (fun _ => rfl)))⟩
      · simp at hst
    · cases hst
  | y2d v a b c =>
    dsimp only [stepF6TermAll, stepF6Term, stepFGraph6] at hst
    split at hst
    · rename_i hnt; split at hst
      · rename_i hcond; simp only [Option.map_some, Option.some.injEq] at hst; subst hst
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at hcond
        have h' := hdel_valid v [a, b, c] hnt hcond.2
        have hN := fHasExactNbrs6_sound hnd hcond.2
        refine ⟨h', ReflTransGen.head (.wyeDelta (f6ToSixTerm H h) v a b c hcond.1.1.1.1 (fIsNonTerm6_sound_local h hnt)
          hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 hN) (ReflTransGen.single (.iso (iso_fDelConnect' H.g v [a, b, c] hnd (hasExactNeighbors_subset_erase hN)) (fun _ => rfl) (fun _ => rfl)))⟩
      · simp at hst
    · cases hst
  | d2y w a b c =>
    dsimp only [stepF6TermAll, stepFGraph6] at hst
    split at hst
    · cases hst
    · rename_i hguard_b
      split at hst
      · rename_i hcond; simp only [Option.map_some, Option.some.injEq] at hst; subst hst
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
          decide_eq_false_iff_not] at hcond
        have hw : w ∉ H.g.verts := hcond.1.1.1.1.1.1
        have ha : a ∈ H.g.verts := hcond.1.1.1.1.1.2
        have hb : b ∈ H.g.verts := hcond.1.1.1.1.2
        have hc : c ∈ H.g.verts := hcond.1.1.1.2
        have hab : (fToActive6 H.g hnd).adj a b := hcond.1.1.2
        have hbc : (fToActive6 H.g hnd).adj b c := hcond.1.2
        have hca : (fToActive6 H.g hnd).adj c a := hcond.2
        have hnd' : (fDeltaWye6 H.g w a b c).verts.Nodup := List.nodup_cons.mpr ⟨hw, hnd⟩
        have h' : f6Valid { H with g := fDeltaWye6 H.g w a b c } = true := by
          refine mk_valid _ hnd' (fun p hp => ?_)
            ⟨List.mem_cons_of_mem w hv_all.1.1.1.1.1.1.1.1.1.1.1.2,
             List.mem_cons_of_mem w hv_all.1.1.1.1.1.1.1.1.1.1.2,
             List.mem_cons_of_mem w hv_all.1.1.1.1.1.1.1.1.1.2,
             List.mem_cons_of_mem w hv_all.1.1.1.1.1.1.1.1.2,
             List.mem_cons_of_mem w hv_all.1.1.1.1.1.1.1.2,
             List.mem_cons_of_mem w hv_all.1.1.1.1.1.1.2⟩
          dsimp only [fDeltaWye6] at hp
          simp only [List.mem_cons, List.mem_filter] at hp
          rcases hp with rfl | rfl | rfl | ⟨hpE, _⟩
          · exact ⟨List.mem_cons_self, List.mem_cons_of_mem w ha⟩
          · exact ⟨List.mem_cons_self, List.mem_cons_of_mem w hb⟩
          · exact ⟨List.mem_cons_self, List.mem_cons_of_mem w hc⟩
          · have ⟨h1, h2⟩ := hedges p hpE
            exact ⟨List.mem_cons_of_mem w h1, List.mem_cons_of_mem w h2⟩
        have hguard : k = 0 → ¬ k0Eqv (f6ToSixTerm H h) s a b ∧ ¬ k0Eqv (f6ToSixTerm H h) s b c ∧ ¬ k0Eqv (f6ToSixTerm H h) s c a := by
          intro hk0; subst hk0
          simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, not_or] at hguard_b
          refine ⟨fun h1 => hguard_b.1.1 ?_, fun h2 => hguard_b.1.2 ?_, fun h3 => hguard_b.2 ?_⟩
          · rw [fK0EqvBool_eq h s a b]; exact (k0EqvBool_iff (f6ToSixTerm H h) s a b).mpr h1
          · rw [fK0EqvBool_eq h s b c]; exact (k0EqvBool_iff (f6ToSixTerm H h) s b c).mpr h2
          · rw [fK0EqvBool_eq h s c a]; exact (k0EqvBool_iff (f6ToSixTerm H h) s c a).mpr h3
        have hdw := equiv6TermAll_deltaWye (f6ToSixTerm H h) k s w a b c hw ha hb hc hab hbc hca hguard
        exact ⟨h', hdw.trans (ReflTransGen.single (.iso (iso_fDeltaWye6' H.g w a b c hnd hw ha hb hc) (fun _ => rfl) (fun _ => rfl)))⟩
      · simp at hst

/-- Check a 6-terminal transition certificate: apply `moves` to `H`, then verify terminal-preserving
    isomorphism from `fSym6Term H' sym` to `target` via `perm`. -/
def checkTermCertAll (k : Nat) (s : Fin 3) (H target : F6Term) (sym : Fin 6)
    (moves : List AtomicMove) (perm : List (Nat × Nat)) : Bool :=
  match moves with
  | [] => checkF6Iso (fSym6Term H sym) target perm
  | mv :: rest =>
    match stepF6TermAll k s H mv with
    | none => false
    | some H' => checkTermCertAll k s H' target sym rest perm

private theorem checkF6Iso_sound_local {H₁ H₂ : F6Term} {perm : List (Nat × Nat)}
    (h1 : f6Valid H₁ = true) (h2 : f6Valid H₂ = true) (hc : checkF6Iso H₁ H₂ perm = true) :
    ∃ e : GraphIso (f6ToSixTerm H₁ h1).G (f6ToSixTerm H₂ h2).G,
      (∀ i, e.toFun ((f6ToSixTerm H₁ h1).top i) = (f6ToSixTerm H₂ h2).top i) ∧
      (∀ i, e.toFun ((f6ToSixTerm H₁ h1).bot i) = (f6ToSixTerm H₂ h2).bot i) := by
  dsimp only [checkF6Iso] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨hfwd, hinv⟩, hu⟩, hv⟩, hw⟩, ha⟩, hb⟩, hc'⟩, hadj⟩
  refine ⟨{
    toFun := lookupFwd perm
    invFun := lookupInv perm
    left_inv := fun {x} hx => (hfwd x hx).2
    right_inv := fun {y} hy => (hinv y hy).2
    map_mem := fun {x} hx => (hfwd x hx).1
    inv_mem := fun {y} hy => (hinv y hy).1
    map_adj := fun {x y} hx hy => by
      dsimp only [f6ToSixTerm, fToActive6]
      rw [hadj x hx y hy]
  }, fun i => ?_, fun i => ?_⟩
  · rcases i with ⟨iv, hiv⟩; match iv, hiv with | 0, _ => exact hu | 1, _ => exact hv | 2, _ => exact hw
  · rcases i with ⟨iv, hiv⟩; match iv, hiv with | 0, _ => exact ha | 1, _ => exact hb | 2, _ => exact hc'

theorem checkTermCertAll_sound {k : Nat} {s : Fin 3} (H target : F6Term) (sym : Fin 6)
    (moves : List AtomicMove) (perm : List (Nat × Nat))
    (hH : f6Valid H = true) (hT : f6Valid target = true)
    (hcert : checkTermCertAll k s H target sym moves perm = true) :
    Equiv6TermAll k s (f6ToSixTerm H hH) (sym6Term (f6ToSixTerm target hT) (sym6Inv sym)) := by
  induction moves generalizing H with
  | nil =>
    dsimp only [checkTermCertAll] at hcert
    rcases checkF6Iso_sound_local (f6Valid_sym6Term hH sym) hT hcert with ⟨e, ht, hb⟩
    have hEq := f6ToSixTerm_sym6Term hH sym
    generalize f6ToSixTerm (fSym6Term H sym) (f6Valid_sym6Term hH sym) = S at e ht hb hEq
    subst hEq
    refine ReflTransGen.single (.iso e (fun i => ?_) (fun i => ?_))
    · have := ht (symFin3Inv sym i)
      dsimp only [sym6Term] at this ⊢
      rw [symFin3_right_inv] at this
      rw [symFin3_inv]; exact this
    · have := hb (symFin3Inv sym i)
      dsimp only [sym6Term] at this ⊢
      rw [symFin3_right_inv] at this
      rw [symFin3_inv]; exact this
  | cons mv rest ih =>
    dsimp only [checkTermCertAll] at hcert
    cases hst : stepF6TermAll k s H mv with
    | none => rw [hst] at hcert; cases hcert
    | some H' =>
      rw [hst] at hcert
      rcases stepF6TermAll_sound hH hst with ⟨hH', heq1⟩
      exact heq1.trans (ih H' hH' hcert)

/-! #### Complete Toroidal Automaton Certificate Checker & Main Soundness Theorem -/

/-- Index `0..5` of an elementary operation `Op6`. -/
def op6Idx : Op6 → Nat
  | .whiteAB => 0
  | .whiteBC => 1
  | .whiteCA => 2
  | .blackA  => 3
  | .blackB  => 4
  | .blackC  => 5

theorem op6Idx_lt6 (op : Op6) : op6Idx op < 6 := by cases op <;> decide

/-- One transition witness out of a live state under a single `Op6`. -/
structure ToroidalTrans where
  isPruned : Bool
  target   : Nat
  sym      : Fin 6
  moves    : List AtomicMove
  perm     : List (Nat × Nat)
  deriving Repr

/-- One live state in a toroidal automaton certificate. -/
structure ToroidalLiveState where
  state    : F6Term
  ydyMoves : List AtomicMove
  trans    : Array ToroidalTrans
  deriving Repr

/-- One pruned state in a toroidal automaton certificate. -/
structure ToroidalPrunedState where
  state   : F6Term
  obs     : ToroidalObs
  spMoves : List AtomicMove
  bsets   : List (List Nat)
  deriving Repr

/-- Complete finite minor-pruned toroidal automaton certificate for regime `(k, s)`. -/
structure ToroidalCert where
  live   : Array ToroidalLiveState
  pruned : Array ToroidalPrunedState
  deriving Repr

/-- Tail-recursive bounded universal check `∀ i < n, p i = true`. -/
def allIdxLoop (p : Nat → Bool) (n : Nat) (i : Nat) : Bool :=
  if _ : i < n then
    if p i then allIdxLoop p n (i + 1) else false
  else true
termination_by n - i

private theorem allIdxLoop_sound (p : Nat → Bool) (n i : Nat) (h : allIdxLoop p n i = true) :
    ∀ j, i ≤ j → j < n → p j = true := by
  intro j hij hjn
  have haux : ∀ d i, n - i = d → allIdxLoop p n i = true → i ≤ j → j < n → p j = true := by
    intro d
    induction d with
    | zero => intro i hd _ hij' hjn'; omega
    | succ d' ih =>
      intro i hd hall hij' hjn'
      have hiltn : i < n := by omega
      unfold allIdxLoop at hall
      rw [dif_pos hiltn] at hall
      cases hpi : p i with
      | false => rw [hpi] at hall; cases hall
      | true =>
        rw [hpi] at hall
        by_cases hji : j = i
        · exact hji ▸ hpi
        · exact ih (i + 1) (by omega) hall (by omega) hjn'
  exact haux (n - i) i rfl h hij hjn

/-- Check whether `sym : Fin 6` is allowed in regime `(k, s)` ($C_3$ always; $D_3$ if `isD3Regime k s`). -/
def symAllowed (k : Nat) (s : Fin 3) (sym : Fin 6) : Bool :=
  (sym.val < 3) || isD3Regime k s

/-- Check a single transition out of live state `st` under `op`. -/
def checkToroidalTrans (k : Nat) (s : Fin 3) (cert : ToroidalCert) (st : F6Term) (op : Op6)
    (tr : ToroidalTrans) : Bool :=
  symAllowed k s tr.sym &&
  if tr.isPruned then
    if h : tr.target < cert.pruned.size then
      checkTermCertAll k s (fApplyOp6 st op) (cert.pruned[tr.target]'h).state tr.sym tr.moves tr.perm
    else false
  else
    if h : tr.target < cert.live.size then
      checkTermCertAll k s (fApplyOp6 st op) (cert.live[tr.target]'h).state tr.sym tr.moves tr.perm
    else false

/-- All 6 elementary operations `Op6` in index order `0..5`. -/
def allOp6List : List Op6 := [.whiteAB, .whiteBC, .whiteCA, .blackA, .blackB, .blackC]

private theorem mem_allOp6List (op : Op6) : op ∈ allOp6List := by cases op <;> decide

/-- Check a single live state entry `cert.live[i]`. -/
def checkToroidalLive (k : Nat) (s : Fin 3) (cert : ToroidalCert) (ls : ToroidalLiveState) : Bool :=
  f6Valid ls.state &&
  checkRedMoves6 (fGlueAll ls.state k s) ls.ydyMoves &&
  if h : ls.trans.size = 6 then
    allOp6List.all (fun op =>
      checkToroidalTrans k s cert ls.state op (ls.trans[op6Idx op]'(h ▸ op6Idx_lt6 op)))
  else false

/-- Check a single pruned state entry `cert.pruned[i]`. -/
def checkToroidalPruned (k : Nat) (s : Fin 3) (ps : ToroidalPrunedState) : Bool :=
  f6Valid ps.state &&
  checkToroidalPrunedCert (fGlueAll ps.state k s) ps.spMoves ps.obs ps.bsets

/-- **Executable Formally Verified Toroidal Automaton Certificate Checker (`checkToroidalAutomaton`):**
    Verifies for ANY `(k, s)`:
    1. Non-empty live state table with initial state `live[0] = baseSixTerm` (`[0, 1, 2]`, no edges),
    2. Every pruned state is valid and its glued graph has a certified forbidden minor in
       $\mathcal{P}_7 \cup \{K_{5,5}-M\}$,
    3. Every live state is valid, its glued graph is Y-Δ-Y reducible, and all 6 transitions
       `Op 0..5` have valid symmetry-modulo 6-terminal Y-Δ-Y equivalence certificates into either
       a live state or a pruned state. -/
def checkToroidalAutomaton (k : Nat) (s : Fin 3) (cert : ToroidalCert) : Bool :=
  if h0 : 0 < cert.live.size then
    ((cert.live[0]'h0).state == ⟨⟨[0, 1, 2], []⟩, 0, 1, 2, 0, 1, 2⟩) &&
    allIdxLoop (fun i => if h : i < cert.pruned.size then checkToroidalPruned k s (cert.pruned[i]'h) else false)
      cert.pruned.size 0 &&
    allIdxLoop (fun i => if h : i < cert.live.size then checkToroidalLive k s cert (cert.live[i]'h) else false)
      cert.live.size 0
  else false

/-- Helper: `fApplyOp6` matches `applyOp6` via `Equiv6TermAllStep.iso`. -/
private theorem equiv6TermAllStep_applyOp6_f6 {k : Nat} {s : Fin 3} {H : F6Term}
    (h : f6Valid H = true) (op : Op6) :
    Equiv6TermAllStep k s (applyOp6 (f6ToSixTerm H h) op)
      (f6ToSixTerm (fApplyOp6 H op) (f6Valid_applyOp6 h op)) := by
  have hnd := f6Valid_nodup_local h
  have hedges : ∀ p ∈ H.g.edges, p.1 ∈ H.g.verts ∧ p.2 ∈ H.g.verts :=
    fun _ hp => f6Valid_edges_local h hp
  have hv_all := h; dsimp only [f6Valid] at hv_all
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at hv_all
  have hAddEdge : ∀ (i j : Fin 3) (hij : i ≠ j) (u v : Nat)
      (hu : (f6ToSixTerm H h).bot i = u) (hv : (f6ToSixTerm H h).bot j = v),
      Equiv6TermAllStep k s (addEdgeBot6 (f6ToSixTerm H h) i j hij)
        (f6ToSixTerm { H with g := { H.g with edges := (u, v) :: H.g.edges } }
          (by
            dsimp only [f6Valid]
            simp only [isNodupBool_of_nodup_local hnd, Bool.and_eq_true, List.all_eq_true,
              List.mem_cons, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne, true_and]
            refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun p hp => ?_, hv_all.1.1.1.1.1.1.1.1.1.1.1.2⟩,
              hv_all.1.1.1.1.1.1.1.1.1.1.2⟩, hv_all.1.1.1.1.1.1.1.1.1.2⟩,
              hv_all.1.1.1.1.1.1.1.1.2⟩, hv_all.1.1.1.1.1.1.1.2⟩, hv_all.1.1.1.1.1.1.2⟩,
              hv_all.1.1.1.1.1.2⟩, hv_all.1.1.1.1.2⟩, hv_all.1.1.1.2⟩, hv_all.1.1.2⟩, hv_all.1.2⟩, hv_all.2⟩
            rcases hp with rfl | hp'
            · exact ⟨hu ▸ (f6ToSixTerm H h).hbot i, hv ▸ (f6ToSixTerm H h).hbot j⟩
            · exact hedges p hp')) := by
    intro i j hij u v hu hv
    subst hu; subst hv
    have huv_ne : (f6ToSixTerm H h).bot i ≠ (f6ToSixTerm H h).bot j :=
      fun heq => hij ((f6ToSixTerm H h).hbot_inj i j heq)
    have hu_mem : (f6ToSixTerm H h).bot i ∈ H.g.verts := (f6ToSixTerm H h).hbot i
    have hv_mem : (f6ToSixTerm H h).bot j ∈ H.g.verts := (f6ToSixTerm H h).hbot j
    refine .iso (GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => ?_)) (fun _ => rfl) (fun _ => rfl)
    dsimp only [addEdgeBot6, addEdgeGraph, f6ToSixTerm, fToActive6, fAdj]
    simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
      List.any_eq_true, List.mem_cons, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨⟨⟨hne, hxH⟩, hyH⟩, p, hp, hm⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨hne, hxH⟩, hyH⟩, p, Or.inr hp, hm⟩
      · exact ⟨⟨⟨huv_ne, hu_mem⟩, hv_mem⟩, ((f6ToSixTerm H h).bot i, (f6ToSixTerm H h).bot j), Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨⟨huv_ne.symm, hv_mem⟩, hu_mem⟩, ((f6ToSixTerm H h).bot i, (f6ToSixTerm H h).bot j), Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨⟨hne, hxH⟩, hyH⟩, p, rfl | hp, hm⟩
      · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl ⟨⟨⟨hne, hxH⟩, hyH⟩, p, hp, hm⟩
  have hAddPend : ∀ (idx : Fin 3) (H' : F6Term) (hH' : f6Valid H' = true),
      H'.g = { verts := freshNat H.g.verts :: H.g.verts,
               edges := ((f6ToSixTerm H h).bot idx, freshNat H.g.verts) :: H.g.edges } →
      (∀ l : Fin 3, (f6ToSixTerm H' hH').top l = (f6ToSixTerm H h).top l) →
      (∀ l : Fin 3, (f6ToSixTerm H' hH').bot l = if l = idx then freshNat H.g.verts else (f6ToSixTerm H h).bot l) →
      Equiv6TermAllStep k s (addPendantBot6 (f6ToSixTerm H h) idx) (f6ToSixTerm H' hH') := by
    intro idx H' hH' hg' ht' hb'
    let w := freshNat H.g.verts
    have hw : w ∉ H.g.verts := freshNat_not_mem H.g.verts
    have hu_mem : (f6ToSixTerm H h).bot idx ∈ H.g.verts := (f6ToSixTerm H h).hbot idx
    have huw : (f6ToSixTerm H h).bot idx ≠ w := fun heq => hw (heq ▸ hu_mem)
    refine .iso (GraphIso.ofSameVerts (fun x => by dsimp only [addPendantBot6, addPendantGraph, f6ToSixTerm, fToActive6]; rw [hg'])
      (fun {x y} hx hy => ?_)) (fun l => (ht' l).symm) (fun l => (hb' l).symm)
    dsimp only [addPendantBot6, addPendantGraph, f6ToSixTerm, fToActive6, fAdj]
    rw [hg']
    simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
      List.any_eq_true, List.mem_cons, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨⟨⟨hne, hxH⟩, hyH⟩, p, hp, hm⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨hne, Or.inr hxH⟩, Or.inr hyH⟩, p, Or.inr hp, hm⟩
      · exact ⟨⟨⟨huw, Or.inr hu_mem⟩, Or.inl rfl⟩, ((f6ToSixTerm H h).bot idx, w), Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨⟨huw.symm, Or.inl rfl⟩, Or.inr hu_mem⟩, ((f6ToSixTerm H h).bot idx, w), Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨⟨hne, _⟩, _⟩, p, rfl | hp, hm⟩
      · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · have ⟨hp1, hp2⟩ := hedges p hp
        have hxH : x ∈ H.g.verts := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hyH : y ∈ H.g.verts := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        exact Or.inl ⟨⟨⟨hne, hxH⟩, hyH⟩, p, hp, hm⟩
  cases op with
  | whiteAB => exact hAddEdge _ _ (by decide) H.a H.b rfl rfl
  | whiteBC => exact hAddEdge _ _ (by decide) H.b H.c rfl rfl
  | whiteCA => exact hAddEdge _ _ (by decide) H.c H.a rfl rfl
  | blackA  =>
    exact hAddPend ⟨0, by decide⟩ (fApplyOp6 H .blackA) (f6Valid_applyOp6 h .blackA) rfl
      (fun _ => rfl) (fun l => by rcases l with ⟨lv, hlv⟩; match lv, hlv with | 0, _ | 1, _ | 2, _ => rfl)
  | blackB  =>
    exact hAddPend ⟨1, by decide⟩ (fApplyOp6 H .blackB) (f6Valid_applyOp6 h .blackB) rfl
      (fun _ => rfl) (fun l => by rcases l with ⟨lv, hlv⟩; match lv, hlv with | 0, _ | 1, _ | 2, _ => rfl)
  | blackC  =>
    exact hAddPend ⟨2, by decide⟩ (fApplyOp6 H .blackC) (f6Valid_applyOp6 h .blackC) rfl
      (fun _ => rfl) (fun l => by rcases l with ⟨lv, hlv⟩; match lv, hlv with | 0, _ | 1, _ | 2, _ => rfl)

/-- **Main Soundness Theorem of the Toroidal Automaton Checker (`checkToroidalAutomaton_sound`):**
    For ALL $k \in \mathbb{N}$ (including $k = 0, 1, 2$) and ALL cyclic shifts $s \in \mathrm{Fin}\,3$,
    if `checkToroidalAutomaton k s cert = true`, then for EVERY 6-strand braid word `ops : List Op6`:
    `IsYDeltaReducible (glueTorus6All (H_top6 ops) k s) ↔ ¬ HasToroidalForbiddenMinor (glueTorus6All (H_top6 ops) k s)`. -/
theorem checkToroidalAutomaton_sound (k : Nat) (s : Fin 3) (cert : ToroidalCert)
    (hcert : checkToroidalAutomaton k s cert = true) :
    ∀ ops : List Op6,
      IsYDeltaReducible (glueTorus6All (H_top6 ops) k s) ↔
      ¬ HasToroidalForbiddenMinor (glueTorus6All (H_top6 ops) k s) := by
  dsimp only [checkToroidalAutomaton] at hcert
  split at hcert
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq] at hcert
    rcases hcert with ⟨⟨hbase, hpruned_loop⟩, hlive_loop⟩
    have hpruned_ok : ∀ i (hi : i < cert.pruned.size), checkToroidalPruned k s (cert.pruned[i]'hi) = true := by
      intro i hi
      have h1 := allIdxLoop_sound _ cert.pruned.size 0 hpruned_loop i (Nat.zero_le i) hi
      simpa [hi] using h1
    have hlive_ok : ∀ i (hi : i < cert.live.size), checkToroidalLive k s cert (cert.live[i]'hi) = true := by
      intro i hi
      have h1 := allIdxLoop_sound _ cert.live.size 0 hlive_loop i (Nat.zero_le i) hi
      simpa [hi] using h1
    have hpruned_valid : ∀ i (hi : i < cert.pruned.size), f6Valid (cert.pruned[i]'hi).state = true := fun i hi => by
      have h1 := hpruned_ok i hi; dsimp only [checkToroidalPruned] at h1
      exact (Bool.and_eq_true _ _).mp h1 |>.1
    have hpruned_minor : ∀ i (hi : i < cert.pruned.size),
        HasToroidalForbiddenMinor (glueTorus6All (f6ToSixTerm (cert.pruned[i]'hi).state (hpruned_valid i hi)) k s) := by
      intro i hi
      have h1 := hpruned_ok i hi; dsimp only [checkToroidalPruned] at h1
      have h2 := (Bool.and_eq_true _ _).mp h1 |>.2
      have hmin_f := checkToroidalPrunedCert_sound _ _ _ _ (fGlueAll_nodup (hpruned_valid i hi) k s) h2
      exact hasToroidalForbiddenMinor_of_graphIso (iso_fGlueAll (hpruned_valid i hi) k s) hmin_f
    have hlive_valid : ∀ i (hi : i < cert.live.size), f6Valid (cert.live[i]'hi).state = true := fun i hi => by
      have h1 := hlive_ok i hi; dsimp only [checkToroidalLive] at h1
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).1).1
    have hlive_red : ∀ i (hi : i < cert.live.size),
        IsYDeltaReducible (glueTorus6All (f6ToSixTerm (cert.live[i]'hi).state (hlive_valid i hi)) k s) := by
      intro i hi
      have h1 := hlive_ok i hi; dsimp only [checkToroidalLive] at h1
      have h2 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).1).2
      have hred_f := checkRedMoves6_sound _ _ (fGlueAll_nodup (hlive_valid i hi) k s) h2
      exact isYDeltaReducible_of_graphIso (iso_fGlueAll (hlive_valid i hi) k s) hred_f
    have hlive_trans : ∀ i (hi : i < cert.live.size),
        ∃ (hsz : (cert.live[i]'hi).trans.size = 6),
          ∀ op : Op6, checkToroidalTrans k s cert (cert.live[i]'hi).state op
            ((cert.live[i]'hi).trans[op6Idx op]'(hsz ▸ op6Idx_lt6 op)) = true := by
      intro i hi
      have h1 := hlive_ok i hi; dsimp only [checkToroidalLive] at h1
      have h2 := (Bool.and_eq_true _ _).mp h1 |>.2
      split at h2
      · rename_i hsz
        rw [List.all_eq_true] at h2
        exact ⟨hsz, fun op => h2 op (mem_allOp6List op)⟩
      · cases h2
    have hall_or : ∀ (l : List Op6) (H : SixTermGraph) (sid : Nat) (hsid : sid < cert.live.size)
        (g : Fin 6) (hg : g.val < 3 ∨ isD3Regime k s = true),
        Equiv6TermAll k s H (sym6Term (f6ToSixTerm (cert.live[sid]'hsid).state (hlive_valid sid hsid)) g) →
        IsYDeltaReducible (glueTorus6All (l.foldl applyOp6 H) k s) ∨
        HasToroidalForbiddenMinor (glueTorus6All (l.foldl applyOp6 H) k s) := by
      intro l
      induction l with
      | nil =>
        intro H sid hsid g hg heq
        left
        have hr1 := (equiv6TermAll_glue_sound heq).1
        have hr2 := isYDeltaReducible_of_graphIso
          (iso_glueTorus6All_sym6Term _ k s g hg) (hlive_red sid hsid)
        exact hr1 hr2
      | cons op rest ih =>
        intro H sid hsid g hg heq
        simp only [List.foldl_cons]
        let op' := symOp6 g op
        rcases iso_applyOp6_sym6Term (f6ToSixTerm (cert.live[sid]'hsid).state (hlive_valid sid hsid)) g op with
          ⟨eop, htop_op, hbot_op⟩
        have heq_op : Equiv6TermAll k s (applyOp6 H op)
            (sym6Term (applyOp6 (f6ToSixTerm (cert.live[sid]'hsid).state (hlive_valid sid hsid)) op') g) :=
          (equiv6TermAll_applyOp6 heq op).trans (ReflTransGen.single (.iso eop htop_op hbot_op))
        rcases hlive_trans sid hsid with ⟨hsz, htr_all⟩
        let tr := (cert.live[sid]'hsid).trans[op6Idx op']'(hsz ▸ op6Idx_lt6 op')
        have htr : checkToroidalTrans k s cert (cert.live[sid]'hsid).state op' tr = true := htr_all op'
        dsimp only [checkToroidalTrans] at htr
        have ⟨hsym_ok, htr_body⟩ := (Bool.and_eq_true _ _).mp htr
        have hsym_allow : tr.sym.val < 3 ∨ isD3Regime k s = true := by
          dsimp only [symAllowed] at hsym_ok
          rcases (Bool.or_eq_true _ _).mp hsym_ok with h1 | h2
          · exact Or.inl (decide_eq_true_eq.mp h1)
          · exact Or.inr h2
        have hsym_inv_allow : (sym6Inv tr.sym).val < 3 ∨ isD3Regime k s = true := by
          rcases hsym_allow with h1 | h2
          · exact Or.inl ((sym6Inv_lt3_iff tr.sym).mpr h1)
          · exact Or.inr h2
        have hstep_f6 := equiv6TermAllStep_applyOp6_f6 (k := k) (s := s) (hlive_valid sid hsid) op'
        cases hpr : tr.isPruned with
        | false =>
          rw [hpr] at htr_body
          simp only [Bool.false_eq_true, ↓reduceIte] at htr_body
          split at htr_body
          · rename_i htgt
            have hcert_tr := checkTermCertAll_sound _ _ tr.sym tr.moves tr.perm
              (f6Valid_applyOp6 (hlive_valid sid hsid) op') (hlive_valid tr.target htgt) htr_body
            have htrans : Equiv6TermAll k s
                (applyOp6 (f6ToSixTerm (cert.live[sid]'hsid).state (hlive_valid sid hsid)) op')
                (sym6Term (f6ToSixTerm (cert.live[tr.target]'htgt).state (hlive_valid tr.target htgt)) (sym6Inv tr.sym)) :=
              ReflTransGen.head hstep_f6 hcert_tr
            have htrans_g := equiv6TermAll_sym6Term htrans g hg
            rw [sym6Term_sym6Term] at htrans_g
            have hg' : (sym6Mul (sym6Inv tr.sym) g).val < 3 ∨ isD3Regime k s = true := by
              rcases hsym_inv_allow with h1 | h2
              · rcases hg with h3 | h4
                · exact Or.inl (sym6Mul_lt3 _ _ h1 h3)
                · exact Or.inr h4
              · exact Or.inr h2
            exact ih (applyOp6 H op) tr.target htgt (sym6Mul (sym6Inv tr.sym) g) hg' (heq_op.trans htrans_g)
          · cases htr_body
        | true =>
          rw [hpr] at htr_body
          simp only [↓reduceIte] at htr_body
          split at htr_body
          · rename_i htgt
            right
            have hcert_tr := checkTermCertAll_sound _ _ tr.sym tr.moves tr.perm
              (f6Valid_applyOp6 (hlive_valid sid hsid) op') (hpruned_valid tr.target htgt) htr_body
            have htrans : Equiv6TermAll k s
                (applyOp6 (f6ToSixTerm (cert.live[sid]'hsid).state (hlive_valid sid hsid)) op')
                (sym6Term (f6ToSixTerm (cert.pruned[tr.target]'htgt).state (hpruned_valid tr.target htgt)) (sym6Inv tr.sym)) :=
              ReflTransGen.head hstep_f6 hcert_tr
            have hmin_sym : HasToroidalForbiddenMinor
                (glueTorus6All (sym6Term (f6ToSixTerm (cert.pruned[tr.target]'htgt).state (hpruned_valid tr.target htgt)) (sym6Inv tr.sym)) k s) :=
              hasToroidalForbiddenMinor_of_graphIso
                (iso_glueTorus6All_sym6Term _ k s (sym6Inv tr.sym) hsym_inv_allow) (hpruned_minor tr.target htgt)
            have hmin_app : HasToroidalForbiddenMinor
                (glueTorus6All (applyOp6 (f6ToSixTerm (cert.live[sid]'hsid).state (hlive_valid sid hsid)) op') k s) :=
              (equiv6TermAll_glue_sound htrans).2 hmin_sym
            have hmin_g : HasToroidalForbiddenMinor
                (glueTorus6All (sym6Term (applyOp6 (f6ToSixTerm (cert.live[sid]'hsid).state (hlive_valid sid hsid)) op') g) k s) :=
              hasToroidalForbiddenMinor_of_graphIso (iso_glueTorus6All_sym6Term _ k s g hg) hmin_app
            have hmin_H : HasToroidalForbiddenMinor (glueTorus6All (applyOp6 H op) k s) :=
              (equiv6TermAll_glue_sound heq_op).2 hmin_g
            exact hasToroidalForbiddenMinor_of_isMinor
              (glueTorus6All_minor_foldl_applyOp6 rest (applyOp6 H op) k s) hmin_H
          · cases htr_body
    have hbase_equiv : Equiv6TermAll k s baseSixTerm
        (sym6Term (f6ToSixTerm (cert.live[0]'h0).state (hlive_valid 0 h0)) ⟨0, by decide⟩) := by
      let e : GraphIso baseSixTerm.G
          (sym6Term (f6ToSixTerm (cert.live[0]'h0).state (hlive_valid 0 h0)) ⟨0, by decide⟩).G :=
        GraphIso.ofSameVerts
          (fun x => by dsimp only [baseSixTerm, sym6Term, f6ToSixTerm, fToActive6]; rw [hbase])
          (fun {x y} _ _ => by dsimp only [baseSixTerm, sym6Term, f6ToSixTerm, fToActive6]; rw [hbase]; simp [fAdj])
      refine ReflTransGen.single (.iso e (fun i => ?_) (fun i => ?_))
      · dsimp only [e, GraphIso.ofSameVerts, id, baseSixTerm, sym6Term, f6ToSixTerm, symFin3, fin3Add]
        rw [hbase]; rcases i with ⟨iv, hiv⟩; match iv, hiv with | 0, _ | 1, _ | 2, _ => rfl
      · dsimp only [e, GraphIso.ofSameVerts, id, baseSixTerm, sym6Term, f6ToSixTerm, symFin3, fin3Add]
        rw [hbase]; rcases i with ⟨iv, hiv⟩; match iv, hiv with | 0, _ | 1, _ | 2, _ => rfl
    intro ops
    constructor
    · intro hred hmin
      exact not_reducible_of_hasToroidalForbiddenMinor hmin hred
    · intro hnotmin
      rcases hall_or ops baseSixTerm 0 h0 ⟨0, by decide⟩ (Or.inl (by decide)) hbase_equiv with hred | hmin
      · exact hred
      · exact False.elim (hnotmin hmin)
  · cases hcert

end TorusRep3Complete
end ReduceIt
