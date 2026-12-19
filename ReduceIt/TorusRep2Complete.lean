/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.Minors

/-!
# Complete Representativity-2 Toroidal Y-Δ-Y Completeness Theorem (`OPEN-TORUS-REP23-COMPLETE`)

Machine-checks the complete representativity-2 toroidal Y-Δ-Y completeness theorem for all
4-strand affine braids $w \in \widetilde{S}_4$ (`ops : List Op`), all concentric-loop counts
`k : Nat`, and both bottom-collar gluing orientations `swap : Bool`:

> **Master Theorem (`rep2_t4_complete`):**
> For ALL `ops : List Op`, ALL `k : Nat`, and ALL `swap : Bool`,
> ```
> IsYDeltaReducible (glueTorus (H_top ops) k swap) ↔ ¬ HasP7Minor (glueTorus (H_top ops) k swap)
> ```
-/

set_option autoImplicit false

namespace ReduceIt
namespace TorusRep2Complete

open ActiveGraph

/-! ### Section 1: $\mathcal{P}_7$-Minor Predicate & Y-Δ-Y Invariance -/

/-- A graph `G` contains a Petersen-family ($\mathcal{P}_7$) minor if some member of the
7-graph Petersen family is a minor of `G`. -/
def HasP7Minor (G : ActiveGraph Nat) : Prop :=
  ∃ m : PetersenMember, IsMinor (petersenGraph m) G

/-- Necessity: no graph with a $\mathcal{P}_7$ minor is Y-Δ-Y-reducible. -/
theorem not_reducible_of_hasP7Minor {G : ActiveGraph Nat} (hP : HasP7Minor G) :
    ¬ IsYDeltaReducible G := by
  rcases hP with ⟨m, hm⟩
  exact not_reducible_of_petersenFamily_minor hm ⟨m, ⟨GraphIso.refl _⟩⟩

/-- Y-Δ-Y reducibility is invariant under graph isomorphism. -/
theorem isYDeltaReducible_of_graphIso {G H : ActiveGraph Nat}
    (e : GraphIso G H) (hred : IsYDeltaReducible H) : IsYDeltaReducible G :=
  isYDeltaReducible_of_isMinor exists_fresh_nat (ReflTransGen.single (MinorStep.iso e.symm)) hred

/-- `HasP7Minor` is invariant under graph isomorphism. -/
theorem hasP7Minor_of_graphIso {G H : ActiveGraph Nat}
    (e : GraphIso G H) (hP : HasP7Minor H) : HasP7Minor G := by
  rcases hP with ⟨m, hm⟩
  exact ⟨m, (ReflTransGen.single (MinorStep.iso e)).trans hm⟩

/-- Transport a `YDeltaReachable` chain across a graph isomorphism. -/
theorem transportYDeltaReachable {G G' H : ActiveGraph Nat}
    (e : GraphIso G H) (hr : YDeltaReachable G G') :
    ∃ H', YDeltaReachable H H' ∧ Nonempty (GraphIso G' H') := by
  induction hr generalizing H with
  | refl => exact ⟨H, .refl, ⟨e⟩⟩
  | head hstep _ ih =>
    rcases e.transportYDeltaStep exists_fresh_nat hstep with ⟨H1, hs1, ⟨e1⟩⟩
    rcases ih e1 with ⟨H2, hr2, ⟨e2⟩⟩
    exact ⟨H2, .head hs1 hr2, ⟨e2⟩⟩

private theorem mem_erase_of_nodup_iff {l : List Nat} (hnd : l.Nodup) {x v : Nat} :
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

private theorem isMinor_deleteVertexAndConnect_pair {G : ActiveGraph Nat}
    {v a b : Nat} (_hv : v ∈ G.verts) (_hab : a ≠ b) (hN : G.HasExactNeighbors v [a, b]) :
    IsMinor (G.deleteVertexAndConnect v [a, b] (hasExactNeighbors_subset_erase hN)) G := by
  have hva : G.adj v a := (hN a).mpr (by simp)
  have hvb : G.adj v b := (hN b).mpr (by simp)
  have ha : a ∈ G.verts := (G.supported hva).2
  have hav : a ≠ v := fun h => G.loopless v (h ▸ hva)
  have hc : MinorStep G (G.contractEdge a v ha hav) :=
    MinorStep.contractEdge G a v ha hav (G.symm hva)
  have hiso : GraphIso (G.contractEdge a v ha hav)
      (G.deleteVertexAndConnect v [a, b] (hasExactNeighbors_subset_erase hN)) :=
    GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => by
      have hx' := (mem_erase_of_nodup_iff G.nodup).mp hx
      have hy' := (mem_erase_of_nodup_iff G.nodup).mp hy
      dsimp only [contractEdge, deleteVertexAndConnect]
      constructor
      · rintro ⟨hxv, hyv, hxy, hG | ⟨hxa, hvy⟩ | ⟨hya, hvx⟩⟩
        · exact Or.inl ⟨hxv, hyv, hG⟩
        · have hyab : y ∈ [a, b] := (hN y).mp hvy
          exact Or.inr ⟨hxy, by simp [hxa], hyab⟩
        · have hxab : x ∈ [a, b] := (hN x).mp hvx
          exact Or.inr ⟨hxy, hxab, by simp [hya]⟩
      · rintro (⟨hxv, hyv, hG⟩ | ⟨hxy, hxab, hyab⟩)
        · exact ⟨hxv, hyv, fun h => G.loopless x (h ▸ hG), Or.inl hG⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxab hyab
          rcases hxab with rfl | rfl <;> rcases hyab with rfl | rfl
          · exact False.elim (hxy rfl)
          · exact ⟨hx'.1, hy'.1, hxy, Or.inr (Or.inl ⟨rfl, hvb⟩)⟩
          · exact ⟨hx'.1, hy'.1, hxy, Or.inr (Or.inr ⟨rfl, hvb⟩)⟩
          · exact False.elim (hxy rfl))
  exact (ReflTransGen.single hc).trans (ReflTransGen.single (MinorStep.iso hiso))

/-- **Y-Δ-Y Invariance of $\mathcal{P}_7$-Minor Existence (Single Step):**
If `YDeltaStep G G'` and `G'` has a $\mathcal{P}_7$ minor, then `G` also has a $\mathcal{P}_7$ minor. -/
theorem hasP7Minor_of_ydeltaStep {G G' : ActiveGraph Nat}
    (hs : YDeltaStep G G') (hP : HasP7Minor G') : HasP7Minor G := by
  rcases hP with ⟨m, hm⟩
  cases hs with
  | isolated v hv _ =>
    exact ⟨m, (ReflTransGen.single (MinorStep.delVertex G v hv)).trans hm⟩
  | deadEnd v _ hv _ =>
    exact ⟨m, (ReflTransGen.single (MinorStep.delVertex G v hv)).trans hm⟩
  | series v a b hv hab hN =>
    exact ⟨m, (isMinor_deleteVertexAndConnect_pair hv hab hN).trans hm⟩
  | deltaWye _ w a b c hw ha hb hc hab hbc hca hverts hadj =>
    have hwa : w ≠ a := fun h => hw (h ▸ ha)
    have hwb : w ≠ b := fun h => hw (h ▸ hb)
    have hwc : w ≠ c := fun h => hw (h ▸ hc)
    have hab_ne : a ≠ b := fun h => G.loopless a (h ▸ hab)
    have hbc_ne : b ≠ c := fun h => G.loopless b (h ▸ hbc)
    have hca_ne : c ≠ a := fun h => G.loopless c (h ▸ hca)
    have hwG' : w ∈ G'.verts := by rw [hverts]; simp
    have hNw : G'.HasExactNeighbors w [a, b, c] := by
      intro u
      rw [hadj]
      constructor
      · rintro (⟨_, hu⟩ | ⟨huw, hws⟩ | ⟨hGu, _⟩)
        · exact hu
        · exact False.elim (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hws
            rcases hws with rfl | rfl | rfl <;> contradiction)
        · exact False.elim (hw (G.supported hGu).1)
      · intro hu; exact Or.inl ⟨rfl, hu⟩
    let G_back := G'.deleteVertexAndConnect w [a, b, c] (hasExactNeighbors_subset_erase hNw)
    have hstep_back : YDeltaStep G' G_back :=
      YDeltaStep.wyeDelta G' w a b c hwG' hab_ne hbc_ne hca_ne hNw
    have hiso : GraphIso G G_back :=
      GraphIso.ofSameVerts
        (fun x => by
          dsimp only [G_back, deleteVertexAndConnect]
          rw [hverts, List.erase_cons_head])
        (fun {x y} hx hy => by
          dsimp only [G_back, deleteVertexAndConnect]
          have hxw : x ≠ w := fun h => hw (h ▸ hx)
          have hyw : y ≠ w := fun h => hw (h ▸ hy)
          rw [hadj]
          constructor
          · intro hG
            by_cases htri : x ∈ [a, b, c] ∧ y ∈ [a, b, c]
            · exact Or.inr ⟨fun h => G.loopless x (h ▸ hG), htri.1, htri.2⟩
            · exact Or.inl ⟨hxw, hyw, Or.inr (Or.inr ⟨hG, htri⟩)⟩
          · rintro (⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hG, _⟩⟩ | ⟨hxy, hxs, hys⟩)
            · exact False.elim (hxw h1)
            · exact False.elim (hyw h1)
            · exact hG
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs hys
              rcases hxs with rfl | rfl | rfl <;> rcases hys with rfl | rfl | rfl
              · exact False.elim (hxy rfl)
              · exact hab
              · exact G.symm hca
              · exact G.symm hab
              · exact False.elim (hxy rfl)
              · exact hbc
              · exact hca
              · exact G.symm hbc
              · exact False.elim (hxy rfl))
    rcases isMinor_ydeltaReachable_commute exists_fresh_nat hm (ReflTransGen.single hstep_back) with
      ⟨P', hrP, hmP⟩
    have hP' : InPetersenFamily P' :=
      inPetersenFamily_reachable ⟨m, ⟨GraphIso.refl _⟩⟩ hrP
    rcases hP' with ⟨m', ⟨eP⟩⟩
    exact ⟨m', (ReflTransGen.single (MinorStep.iso hiso)).trans
      (hmP.trans (ReflTransGen.single (MinorStep.iso eP)))⟩
  | wyeDelta v a b c hv hab hbc hca hN =>
    let G' := G.deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN)
    have hvG' : v ∉ G'.verts := by
      dsimp only [G', deleteVertexAndConnect]
      intro hmem
      exact ((mem_erase_of_nodup_iff G.nodup).mp hmem).1 rfl
    have haG' : a ∈ G'.verts := hasExactNeighbors_subset_erase hN a (by simp)
    have hbG' : b ∈ G'.verts := hasExactNeighbors_subset_erase hN b (by simp)
    have hcG' : c ∈ G'.verts := hasExactNeighbors_subset_erase hN c (by simp)
    let G_dw := GraphIso.deltaWyeGraph G' v a b c hvG' haG' hbG' hcG'
    have hstep_back : YDeltaStep G' G_dw :=
      YDeltaStep.deltaWye G' G_dw v a b c hvG' haG' hbG' hcG'
        (Or.inr ⟨hab, by simp, by simp⟩)
        (Or.inr ⟨hbc, by simp, by simp⟩)
        (Or.inr ⟨hca, by simp, by simp⟩)
        rfl (fun _ _ => Iff.rfl)
    let G_sub := ((G.deleteEdge a b).deleteEdge b c).deleteEdge c a
    have hsub_minor : IsMinor G_sub G :=
      ((ReflTransGen.single (MinorStep.delEdge G a b)).trans
       (ReflTransGen.single (MinorStep.delEdge (G.deleteEdge a b) b c))).trans
       (ReflTransGen.single (MinorStep.delEdge ((G.deleteEdge a b).deleteEdge b c) c a))
    have hiso : GraphIso G_sub G_dw :=
      GraphIso.ofSameVerts
        (fun x => by
          dsimp only [G_dw, GraphIso.deltaWyeGraph, G', deleteVertexAndConnect, G_sub, deleteEdge]
          rw [List.mem_cons, mem_erase_of_nodup_iff G.nodup]
          constructor
          · intro hx
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxv, hx⟩
          · rintro (rfl | ⟨_, hx⟩)
            · exact hv
            · exact hx)
        (fun {x y} _ _ => by
          dsimp only [G_dw, GraphIso.deltaWyeGraph, G', deleteVertexAndConnect, G_sub, deleteEdge]
          have hnot_tri : ∀ {p q : Nat}, p ≠ q →
              (¬(p ∈ [a, b, c] ∧ q ∈ [a, b, c]) ↔
                (¬((p = a ∧ q = b) ∨ (p = b ∧ q = a)) ∧
                 ¬((p = b ∧ q = c) ∨ (p = c ∧ q = b))) ∧
                ¬((p = c ∧ q = a) ∨ (p = a ∧ q = c))) := by
            intro p q hpq
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · intro h
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h ⟨by simp, by simp⟩
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h ⟨by simp, by simp⟩
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h ⟨by simp, by simp⟩
            · rintro ⟨⟨h1, h2⟩, h3⟩ ⟨hp, hq⟩
              rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
              · exact hpq rfl
              · exact h1 (Or.inl ⟨rfl, rfl⟩)
              · exact h3 (Or.inr ⟨rfl, rfl⟩)
              · exact h1 (Or.inr ⟨rfl, rfl⟩)
              · exact hpq rfl
              · exact h2 (Or.inl ⟨rfl, rfl⟩)
              · exact h3 (Or.inl ⟨rfl, rfl⟩)
              · exact h2 (Or.inr ⟨rfl, rfl⟩)
              · exact hpq rfl
          have hv_not_s : v ∉ [a, b, c] := fun hmem => G.loopless v ((hN v).mpr hmem)
          constructor
          · rintro ⟨⟨⟨hG, h1⟩, h2⟩, h3⟩
            by_cases hxv : x = v
            · subst hxv
              exact Or.inl ⟨rfl, (hN y).mp hG⟩
            · by_cases hyv : y = v
              · subst hyv
                exact Or.inr (Or.inl ⟨rfl, (hN x).mp (G.symm hG)⟩)
              · have hne : x ≠ y := fun h => G.loopless x (h ▸ hG)
                have hnt := (hnot_tri hne).mpr ⟨⟨h1, h2⟩, h3⟩
                exact Or.inr (Or.inr ⟨Or.inl ⟨hxv, hyv, hG⟩, hnt⟩)
          · rintro (⟨hxv, hys⟩ | ⟨hyv, hxs⟩ | ⟨hG', hnt⟩)
            · subst hxv
              have hvy : G.adj x y := (hN y).mpr hys
              have hne : x ≠ y := fun h => G.loopless x (h ▸ hvy)
              have h3 := (hnot_tri hne).mp (fun h => hv_not_s h.1)
              exact ⟨⟨⟨hvy, h3.1.1⟩, h3.1.2⟩, h3.2⟩
            · subst hyv
              have hxv : G.adj x y := G.symm ((hN x).mpr hxs)
              have hne : x ≠ y := fun h => G.loopless x (h ▸ hxv)
              have h3 := (hnot_tri hne).mp (fun h => hv_not_s h.2)
              exact ⟨⟨⟨hxv, h3.1.1⟩, h3.1.2⟩, h3.2⟩
            · rcases hG' with ⟨_, _, hG⟩ | ⟨_, hxs, hys⟩
              · have hne : x ≠ y := fun h => G.loopless x (h ▸ hG)
                have h3 := (hnot_tri hne).mp hnt
                exact ⟨⟨⟨hG, h3.1.1⟩, h3.1.2⟩, h3.2⟩
              · exact False.elim (hnt ⟨hxs, hys⟩))
    rcases isMinor_ydeltaReachable_commute exists_fresh_nat hm (ReflTransGen.single hstep_back) with
      ⟨P', hrP, hmP⟩
    have hP' : InPetersenFamily P' :=
      inPetersenFamily_reachable ⟨m, ⟨GraphIso.refl _⟩⟩ hrP
    rcases hP' with ⟨m', ⟨eP⟩⟩
    exact ⟨m', hsub_minor.trans ((ReflTransGen.single (MinorStep.iso hiso)).trans
      (hmP.trans (ReflTransGen.single (MinorStep.iso eP))))⟩

/-- **Y-Δ-Y Invariance of $\mathcal{P}_7$-Minor Existence (Multi-Step):**
If `YDeltaReachable G G'` and `G'` has a $\mathcal{P}_7$ minor, then `G` also has a $\mathcal{P}_7$ minor. -/
theorem hasP7Minor_of_ydeltaReachable {G G' : ActiveGraph Nat}
    (hr : YDeltaReachable G G') (hP : HasP7Minor G') : HasP7Minor G := by
  induction hr with
  | refl => exact hP
  | head hs _ ih => exact hasP7Minor_of_ydeltaStep hs (ih hP)

/-! ### Section 2: General Branch-Set Minor Lemma -/

/-- A list of vertices `B` is in **connected contraction order** in `G` if `B` is nonempty,
all its vertices are in `G.verts`, and every vertex after the first is adjacent in `G` to
some earlier vertex in `B`. -/
def IsConnectedOrder (G : ActiveGraph Nat) : List Nat → Prop
  | [] => False
  | r :: rest =>
    (∀ v ∈ r :: rest, v ∈ G.verts) ∧
    ∀ i (hi : i < rest.length),
      ∃ (j : Nat) (_ : j ≤ i), G.adj ((r :: rest)[j]'(by simp; omega)) (rest[i]'hi)

private theorem foldl_delVertices_minor (G : ActiveGraph Nat) (vs : List Nat) :
    IsMinor (vs.foldl (fun H v => H.deleteVertex v) G) G ∧
    (∀ x, x ∈ (vs.foldl (fun H v => H.deleteVertex v) G).verts ↔ x ∈ G.verts ∧ x ∉ vs) ∧
    (∀ x y, (vs.foldl (fun H v => H.deleteVertex v) G).adj x y ↔
      x ∉ vs ∧ y ∉ vs ∧ G.adj x y) := by
  induction vs generalizing G with
  | nil =>
    exact ⟨.refl, fun _ => by simp, fun _ _ => by simp⟩
  | cons v rest ih =>
    simp only [List.foldl_cons]
    rcases ih (G.deleteVertex v) with ⟨hm, hv, ha⟩
    have hm_step : IsMinor (G.deleteVertex v) G := by
      by_cases hmem : v ∈ G.verts
      · exact ReflTransGen.single (MinorStep.delVertex G v hmem)
      · have heq : G.deleteVertex v = G := by
          cases G with
          | mk verts nodup adj symm loopless supported =>
            dsimp only [deleteVertex] at hmem ⊢
            have herase : verts.erase v = verts := List.erase_of_not_mem hmem
            have hadj : (fun x y => x ≠ v ∧ y ≠ v ∧ adj x y) = adj := by
              funext x y; apply propext
              constructor
              · exact fun h => h.2.2
              · intro h
                exact ⟨fun hx => hmem (hx ▸ (supported h).1),
                       fun hy => hmem (hy ▸ (supported h).2), h⟩
            congr 1
        rw [heq]; exact .refl
    refine ⟨hm_step.trans hm, ?_, ?_⟩
    · intro x
      rw [hv]
      dsimp only [deleteVertex]
      rw [mem_erase_of_nodup_iff G.nodup, List.mem_cons]
      constructor
      · rintro ⟨⟨hxv, hxG⟩, hxrest⟩
        exact ⟨hxG, fun h => h.elim hxv hxrest⟩
      · rintro ⟨hxG, hnot⟩
        exact ⟨⟨fun h => hnot (Or.inl h), hxG⟩, fun h => hnot (Or.inr h)⟩
    · intro x y
      rw [ha]
      dsimp only [deleteVertex]
      simp only [List.mem_cons, not_or]
      constructor
      · rintro ⟨hxr, hyr, hxv, hyv, hG⟩
        exact ⟨⟨hxv, hxr⟩, ⟨hyv, hyr⟩, hG⟩
      · rintro ⟨⟨hxv, hxr⟩, ⟨hyv, hyr⟩, hG⟩
        exact ⟨hxr, hyr, hxv, hyv, hG⟩

private theorem isMinor_deleteEdges_local (G : ActiveGraph Nat) (es : List (Nat × Nat)) :
    IsMinor (G.deleteEdges es) G := by
  induction es generalizing G with
  | nil => exact .refl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    exact ReflTransGen.head (MinorStep.delEdge G a b) (ih (G.deleteEdge a b))

/-- Helper: contracting a single connected-order branch `r :: rest` onto `r`. -/
private theorem contract_branch_step {G : ActiveGraph Nat} {r : Nat} {rest : List Nat}
    (hnd : (r :: rest).Nodup) (hconn : IsConnectedOrder G (r :: rest)) :
    ∃ G' : ActiveGraph Nat,
      IsMinor G' G ∧
      (∀ x, x ∈ G'.verts ↔ x ∈ G.verts ∧ x ∉ rest) ∧
      (∀ x y, x ∈ G'.verts → y ∈ G'.verts → x ≠ y →
        (G.adj x y → G'.adj x y) ∧
        (x = r → (∃ u ∈ r :: rest, G.adj u y) → G'.adj r y) ∧
        (y = r → (∃ u ∈ r :: rest, G.adj x u) → G'.adj x r)) := by
  induction rest generalizing G with
  | nil =>
    refine ⟨G, .refl, fun x => by simp, fun x y _ _ _ => ⟨id, ?_, ?_⟩⟩
    · rintro rfl ⟨u, hu, hadj⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu; exact hadj
    · rintro rfl ⟨u, hu, hadj⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu; exact hadj
  | cons w tail ih =>
    have hmem : ∀ v ∈ r :: w :: tail, v ∈ G.verts := hconn.1
    have h0 := hconn.2 0 (by simp)
    rcases h0 with ⟨j, hj, hadj_rw⟩
    have hj0 : j = 0 := by omega
    subst hj0
    dsimp only [List.getElem_cons_zero] at hadj_rw
    have hrG : r ∈ G.verts := hmem r (by simp)
    have hrw : r ≠ w := fun h => G.loopless r (h ▸ hadj_rw)
    let G1 := G.contractEdge r w hrG hrw
    have hm1 : IsMinor G1 G := ReflTransGen.single (MinorStep.contractEdge G r w hrG hrw hadj_rw)
    have hnd_tail : (r :: tail).Nodup := by
      have h1 := List.nodup_cons.mp hnd
      have h2 := List.nodup_cons.mp h1.2
      exact List.nodup_cons.mpr ⟨fun hr => h1.1 (List.mem_cons_of_mem w hr), h2.2⟩
    have hw_not_tail : w ∉ tail := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hconn1 : IsConnectedOrder G1 (r :: tail) := by
      refine ⟨?_, ?_⟩
      · intro v hv
        dsimp only [G1, contractEdge]
        rw [mem_erase_of_nodup_iff G.nodup]
        have hv_ne_w : v ≠ w := by
          rcases List.mem_cons.mp hv with rfl | hvt
          · exact hrw
          · exact fun h => hw_not_tail (h ▸ hvt)
        refine ⟨hv_ne_w, hmem v ?_⟩
        rcases List.mem_cons.mp hv with rfl | hvt
        · simp
        · exact List.mem_cons_of_mem r (List.mem_cons_of_mem w hvt)
      · intro i hi
        have hi' : i + 1 < (w :: tail).length := by simp; omega
        rcases hconn.2 (i + 1) hi' with ⟨j, hj, hadj_j⟩
        have hti_ne_w : tail[i]'hi ≠ w := fun h => hw_not_tail (h ▸ List.getElem_mem hi)
        by_cases hj1 : j = 1
        · subst hj1
          dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hadj_j
          refine ⟨0, Nat.zero_le i, ?_⟩
          dsimp only [G1, contractEdge, List.getElem_cons_zero]
          have hr_ne_ti : r ≠ tail[i]'hi := by
            intro h
            exact (List.nodup_cons.mp hnd_tail).1 (h ▸ List.getElem_mem hi)
          exact ⟨hrw, hti_ne_w, hr_ne_ti, Or.inr (Or.inl ⟨rfl, hadj_j⟩)⟩
        · by_cases hj0 : j = 0
          · subst hj0
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hadj_j
            refine ⟨0, Nat.zero_le i, ?_⟩
            dsimp only [G1, contractEdge, List.getElem_cons_zero]
            have hr_ne_ti : r ≠ tail[i]'hi := fun h => G.loopless r (h ▸ hadj_j)
            exact ⟨hrw, hti_ne_w, hr_ne_ti, Or.inl hadj_j⟩
          · refine ⟨j - 1, by omega, ?_⟩
            have heq_elem : (r :: tail)[j - 1]'(by simp; omega) =
                (r :: w :: tail)[j]'(by simp; omega) := by
              cases j with
              | zero => omega
              | succ j' =>
                cases j' with
                | zero => omega
                | succ j'' => rfl
            rw [heq_elem]
            have hne_w : (r :: w :: tail)[j]'(by simp; omega) ≠ w := by
              have hmem_rt : (r :: tail)[j - 1]'(by simp; omega) ∈ r :: tail := List.getElem_mem _
              rw [heq_elem] at hmem_rt
              rcases List.mem_cons.mp hmem_rt with h | h
              · rw [h]; exact hrw
              · exact fun hw' => hw_not_tail (hw' ▸ h)
            have hne_ti : (r :: w :: tail)[j]'(by simp; omega) ≠ tail[i]'hi :=
              fun h => G.loopless _ (h ▸ hadj_j)
            exact ⟨hne_w, hti_ne_w, hne_ti, Or.inl hadj_j⟩
    rcases ih hnd_tail hconn1 with ⟨G', hm', hverts', hadj'⟩
    refine ⟨G', hm1.trans hm', ?_, ?_⟩
    · intro x
      rw [hverts']
      dsimp only [G1, contractEdge]
      rw [mem_erase_of_nodup_iff G.nodup, List.mem_cons]
      constructor
      · rintro ⟨⟨hxw, hxG⟩, hxt⟩
        exact ⟨hxG, fun h => h.elim hxw hxt⟩
      · rintro ⟨hxG, hnot⟩
        exact ⟨⟨fun h => hnot (Or.inl h), hxG⟩, fun h => hnot (Or.inr h)⟩
    · intro x y hx hy hxy
      have hx1 : x ∈ G1.verts := ((hverts' x).mp hx).1
      have hy1 : y ∈ G1.verts := ((hverts' y).mp hy).1
      have hxw : x ≠ w := ((mem_erase_of_nodup_iff G.nodup).mp hx1).1
      have hyw : y ≠ w := ((mem_erase_of_nodup_iff G.nodup).mp hy1).1
      have hstep := hadj' x y hx hy hxy
      refine ⟨?_, ?_, ?_⟩
      · intro hG
        exact hstep.1 ⟨hxw, hyw, hxy, Or.inl hG⟩
      · rintro hxr ⟨u, hu, hGu⟩
        subst hxr
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hstep.1 ⟨hxw, hyw, hxy, Or.inl hGu⟩
        · rcases List.mem_cons.mp hu' with rfl | hut
          · exact hstep.1 ⟨hrw, hyw, hxy, Or.inr (Or.inl ⟨rfl, hGu⟩)⟩
          · have huw : u ≠ w := fun h => hw_not_tail (h ▸ hut)
            have huy : u ≠ y := fun h => G.loopless u (h ▸ hGu)
            exact hstep.2.1 rfl ⟨u, List.mem_cons_of_mem x hut, ⟨huw, hyw, huy, Or.inl hGu⟩⟩
      · rintro hyr ⟨u, hu, hGu⟩
        subst hyr
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hstep.1 ⟨hxw, hyw, hxy, Or.inl hGu⟩
        · rcases List.mem_cons.mp hu' with rfl | hut
          · exact hstep.1 ⟨hxw, hrw, hxy, Or.inr (Or.inr ⟨rfl, G.symm hGu⟩)⟩
          · have huw : u ≠ w := fun h => hw_not_tail (h ▸ hut)
            have hxu : x ≠ u := fun h => G.loopless x (h ▸ hGu)
            exact hstep.2.2 rfl ⟨u, List.mem_cons_of_mem y hut, ⟨hxw, huw, hxu, Or.inl hGu⟩⟩

/-- Helper: contracting all pairwise-disjoint connected-order branch sets in `bs`. -/
private theorem contract_all_branches {G : ActiveGraph Nat} (bs : List (List Nat))
    (hne : ∀ B ∈ bs, B ≠ [])
    (hnd : bs.flatten.Nodup)
    (hconn : ∀ B ∈ bs, IsConnectedOrder G B) :
    ∃ G' : ActiveGraph Nat,
      IsMinor G' G ∧
      (∀ x, x ∈ G'.verts ↔ x ∈ G.verts ∧ ∀ B ∈ bs, x ∉ B.tail) ∧
      (∀ x y, x ∈ G'.verts → y ∈ G'.verts → x ≠ y → G.adj x y → G'.adj x y) ∧
      (∀ x j (hj : j < bs.length), x ∈ G'.verts → x ∉ bs[j]'hj →
        (∃ v ∈ bs[j]'hj, G.adj x v) → G'.adj x (bs[j]'hj).head!) ∧
      (∀ i j (hi : i < bs.length) (hj : j < bs.length), i ≠ j →
        (∃ u ∈ bs[i]'hi, ∃ v ∈ bs[j]'hj, G.adj u v) →
        G'.adj (bs[i]'hi).head! (bs[j]'hj).head!) := by
  induction bs generalizing G with
  | nil =>
    refine ⟨G, .refl, fun _ => by simp, fun _ _ _ _ _ h => h, ?_, ?_⟩
    · intro _ _ hj; exact False.elim (Nat.not_lt_zero _ hj)
    · intro _ _ hi; exact False.elim (Nat.not_lt_zero _ hi)
  | cons B rest ih =>
    cases B with
    | nil => exact False.elim (hne [] (by simp) rfl)
    | cons r tail =>
      have hnd_flat : ((r :: tail) ++ rest.flatten).Nodup := by
        simpa [List.flatten] using hnd
      have hnd_B : (r :: tail).Nodup := (List.nodup_append.mp hnd_flat).1
      have hnd_rest : rest.flatten.Nodup := (List.nodup_append.mp hnd_flat).2.1
      have hdisj : ∀ x ∈ r :: tail, x ∉ rest.flatten := fun x hx hmem =>
        (List.nodup_append.mp hnd_flat).2.2 x hx x hmem rfl
      rcases contract_branch_step hnd_B (hconn (r :: tail) (by simp)) with
        ⟨G1, hm1, hverts1, hadj1⟩
      have hconn_rest : ∀ B' ∈ rest, IsConnectedOrder G1 B' := by
        intro B' hB'
        have hc := hconn B' (List.mem_cons_of_mem _ hB')
        cases B' with
        | nil => exact False.elim (hne [] (List.mem_cons_of_mem _ hB') rfl)
        | cons r' t' =>
          refine ⟨?_, ?_⟩
          · intro v hv
            rw [hverts1]
            exact ⟨hc.1 v hv, fun hvt => hdisj v (List.mem_cons_of_mem r hvt)
              (List.mem_flatten.mpr ⟨r' :: t', hB', hv⟩)⟩
          · intro i hi
            rcases hc.2 i hi with ⟨j, hj, hadj_G⟩
            refine ⟨j, hj, ?_⟩
            have hx_mem : (r' :: t')[j]'(by simp; omega) ∈ r' :: t' := List.getElem_mem _
            have hy_mem : t'[i]'hi ∈ r' :: t' := List.mem_cons_of_mem r' (List.getElem_mem hi)
            have hx1 : (r' :: t')[j]'(by simp; omega) ∈ G1.verts := by
              rw [hverts1]
              exact ⟨hc.1 _ hx_mem, fun hvt => hdisj _ (List.mem_cons_of_mem r hvt)
                (List.mem_flatten.mpr ⟨r' :: t', hB', hx_mem⟩)⟩
            have hy1 : t'[i]'hi ∈ G1.verts := by
              rw [hverts1]
              exact ⟨hc.1 _ hy_mem, fun hvt => hdisj _ (List.mem_cons_of_mem r hvt)
                (List.mem_flatten.mpr ⟨r' :: t', hB', hy_mem⟩)⟩
            have hne_xy : (r' :: t')[j]'(by simp; omega) ≠ t'[i]'hi :=
              fun h => G.loopless _ (h ▸ hadj_G)
            exact (hadj1 _ _ hx1 hy1 hne_xy).1 hadj_G
      rcases ih (fun B' hB' => hne B' (List.mem_cons_of_mem _ hB')) hnd_rest hconn_rest with
        ⟨G', hm', hverts', hadj_pres', hadj_ext', hadj_pair'⟩
      have hrG' : r ∈ G'.verts := by
        rw [hverts', hverts1]
        refine ⟨⟨(hconn (r :: tail) (by simp)).1 r (by simp), (List.nodup_cons.mp hnd_B).1⟩, ?_⟩
        intro B' hB' hrt
        have hmem_B' : r ∈ B' := by
          cases B' with
          | nil => cases hrt
          | cons _ _ => exact List.mem_cons_of_mem _ hrt
        exact hdisj r (by simp) (List.mem_flatten.mpr ⟨B', hB', hmem_B'⟩)
      refine ⟨G', hm1.trans hm', ?_, ?_, ?_, ?_⟩
      · intro x
        rw [hverts', hverts1]
        simp only [List.mem_cons, forall_eq_or_imp, List.tail_cons]
        constructor
        · rintro ⟨⟨hxG, hxt⟩, hrest⟩; exact ⟨hxG, hxt, hrest⟩
        · rintro ⟨hxG, hxt, hrest⟩; exact ⟨⟨hxG, hxt⟩, hrest⟩
      · intro x y hx hy hxy hG
        have hx1 : x ∈ G1.verts := ((hverts' x).mp hx).1
        have hy1 : y ∈ G1.verts := ((hverts' y).mp hy).1
        exact hadj_pres' x y hx hy hxy ((hadj1 x y hx1 hy1 hxy).1 hG)
      · intro x j hj hx hnot ⟨v, hv, hGxv⟩
        cases j with
        | zero =>
          dsimp only [List.getElem_cons_zero, List.head!] at hnot hv ⊢
          have hxr : x ≠ r := fun h => hnot (h ▸ by simp)
          have hx1 : x ∈ G1.verts := ((hverts' x).mp hx).1
          have hr1 : r ∈ G1.verts := ((hverts' r).mp hrG').1
          have hG1xr : G1.adj x r := (hadj1 x r hx1 hr1 hxr).2.2 rfl ⟨v, hv, hGxv⟩
          exact hadj_pres' x r hx hrG' hxr hG1xr
        | succ j' =>
          have hj' : j' < rest.length := by simp at hj; omega
          dsimp only [List.getElem_cons_succ] at hnot hv ⊢
          have hv1 : v ∈ G1.verts := by
            rw [hverts1]
            have hB' : rest[j']'hj' ∈ rest := List.getElem_mem hj'
            have hvG : v ∈ G.verts := by
              have hc := hconn (rest[j']'hj') (List.mem_cons_of_mem _ hB')
              cases hBeq : rest[j']'hj' with
              | nil => exact False.elim (hne [] (hBeq ▸ List.mem_cons_of_mem _ hB') rfl)
              | cons _ _ => rw [hBeq] at hc hv; exact hc.1 v hv
            exact ⟨hvG, fun hvt => hdisj v (List.mem_cons_of_mem r hvt)
              (List.mem_flatten.mpr ⟨rest[j']'hj', hB', hv⟩)⟩
          have hx1 : x ∈ G1.verts := ((hverts' x).mp hx).1
          have hxv : x ≠ v := fun h => G.loopless x (h ▸ hGxv)
          exact hadj_ext' x j' hj' hx hnot ⟨v, hv, (hadj1 x v hx1 hv1 hxv).1 hGxv⟩
      · intro i j hi hj hij ⟨u, hu, v, hv, hGuv⟩
        cases i with
        | zero =>
          cases j with
          | zero => exact False.elim (hij rfl)
          | succ j' =>
            have hj' : j' < rest.length := by simp at hj; omega
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, List.head!] at hu hv ⊢
            have hB' : rest[j']'hj' ∈ rest := List.getElem_mem hj'
            have hvG : v ∈ G.verts := by
              have hc := hconn (rest[j']'hj') (List.mem_cons_of_mem _ hB')
              cases hBeq : rest[j']'hj' with
              | nil => exact False.elim (hne [] (hBeq ▸ List.mem_cons_of_mem _ hB') rfl)
              | cons _ _ => rw [hBeq] at hc hv; exact hc.1 v hv
            have hv1 : v ∈ G1.verts := by
              rw [hverts1]
              exact ⟨hvG, fun hvt => hdisj v (List.mem_cons_of_mem r hvt)
                (List.mem_flatten.mpr ⟨rest[j']'hj', hB', hv⟩)⟩
            have hr1 : r ∈ G1.verts := ((hverts' r).mp hrG').1
            have hrv : r ≠ v := fun h => hdisj r (by simp)
              (List.mem_flatten.mpr ⟨rest[j']'hj', hB', h ▸ hv⟩)
            have hG1rv : G1.adj r v := (hadj1 r v hr1 hv1 hrv).2.1 rfl ⟨u, hu, hGuv⟩
            have hr_not_B' : r ∉ rest[j']'hj' := fun h =>
              hdisj r (by simp) (List.mem_flatten.mpr ⟨rest[j']'hj', hB', h⟩)
            exact hadj_ext' r j' hj' hrG' hr_not_B' ⟨v, hv, hG1rv⟩
        | succ i' =>
          cases j with
          | zero =>
            have hi' : i' < rest.length := by simp at hi; omega
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, List.head!] at hu hv ⊢
            have hB' : rest[i']'hi' ∈ rest := List.getElem_mem hi'
            have huG : u ∈ G.verts := by
              have hc := hconn (rest[i']'hi') (List.mem_cons_of_mem _ hB')
              cases hBeq : rest[i']'hi' with
              | nil => exact False.elim (hne [] (hBeq ▸ List.mem_cons_of_mem _ hB') rfl)
              | cons _ _ => rw [hBeq] at hc hu; exact hc.1 u hu
            have hu1 : u ∈ G1.verts := by
              rw [hverts1]
              exact ⟨huG, fun hvt => hdisj u (List.mem_cons_of_mem r hvt)
                (List.mem_flatten.mpr ⟨rest[i']'hi', hB', hu⟩)⟩
            have hr1 : r ∈ G1.verts := ((hverts' r).mp hrG').1
            have hru : r ≠ u := fun h => hdisj r (by simp)
              (List.mem_flatten.mpr ⟨rest[i']'hi', hB', h ▸ hu⟩)
            have hG1ru : G1.adj r u := (hadj1 r u hr1 hu1 hru).2.1 rfl ⟨v, hv, G.symm hGuv⟩
            have hr_not_B' : r ∉ rest[i']'hi' := fun h =>
              hdisj r (by simp) (List.mem_flatten.mpr ⟨rest[i']'hi', hB', h⟩)
            exact G'.symm (hadj_ext' r i' hi' hrG' hr_not_B' ⟨u, hu, hG1ru⟩)
          | succ j' =>
            have hi' : i' < rest.length := by simp at hi; omega
            have hj' : j' < rest.length := by simp at hj; omega
            dsimp only [List.getElem_cons_succ] at hu hv ⊢
            have hBi : rest[i']'hi' ∈ rest := List.getElem_mem hi'
            have hBj : rest[j']'hj' ∈ rest := List.getElem_mem hj'
            have hu1 : u ∈ G1.verts := by
              rw [hverts1]
              have hc := hconn (rest[i']'hi') (List.mem_cons_of_mem _ hBi)
              have huG : u ∈ G.verts := by
                cases hBeq : rest[i']'hi' with
                | nil => exact False.elim (hne [] (hBeq ▸ List.mem_cons_of_mem _ hBi) rfl)
                | cons _ _ => rw [hBeq] at hc hu; exact hc.1 u hu
              exact ⟨huG, fun hvt => hdisj u (List.mem_cons_of_mem r hvt)
                (List.mem_flatten.mpr ⟨rest[i']'hi', hBi, hu⟩)⟩
            have hv1 : v ∈ G1.verts := by
              rw [hverts1]
              have hc := hconn (rest[j']'hj') (List.mem_cons_of_mem _ hBj)
              have hvG : v ∈ G.verts := by
                cases hBeq : rest[j']'hj' with
                | nil => exact False.elim (hne [] (hBeq ▸ List.mem_cons_of_mem _ hBj) rfl)
                | cons _ _ => rw [hBeq] at hc hv; exact hc.1 v hv
              exact ⟨hvG, fun hvt => hdisj v (List.mem_cons_of_mem r hvt)
                (List.mem_flatten.mpr ⟨rest[j']'hj', hBj, hv⟩)⟩
            have huv : u ≠ v := fun h => G.loopless u (h ▸ hGuv)
            exact hadj_pair' i' j' hi' hj' (by omega) ⟨u, hu, v, hv, (hadj1 u v hu1 hv1 huv).1 hGuv⟩

private theorem heads_nodup_of_flatten_nodup (bs : List (List Nat))
    (hne : ∀ B ∈ bs, B ≠ []) (hnd : bs.flatten.Nodup) :
    (bs.map List.head!).Nodup := by
  induction bs with
  | nil => exact List.nodup_nil
  | cons B rest ih =>
    cases B with
    | nil => exact False.elim (hne [] (by simp) rfl)
    | cons r tail =>
      have hnd_flat : ((r :: tail) ++ rest.flatten).Nodup := by
        simpa [List.flatten] using hnd
      have hnd_rest : rest.flatten.Nodup := (List.nodup_append.mp hnd_flat).2.1
      have hdisj := (List.nodup_append.mp hnd_flat).2.2
      simp only [List.map_cons, List.head!, List.nodup_cons]
      refine ⟨?_, ih (fun B' hB' => hne B' (List.mem_cons_of_mem _ hB')) hnd_rest⟩
      intro hr
      rcases List.mem_map.mp hr with ⟨B', hB', hhead⟩
      cases B' with
      | nil => exact False.elim (hne [] (List.mem_cons_of_mem _ hB') rfl)
      | cons r' t' =>
        dsimp only [List.head!] at hhead
        subst hhead
        exact hdisj r' (by simp) r' (List.mem_flatten.mpr ⟨r' :: t', hB', by simp⟩) rfl

private theorem petersenEdges_lt (m : PetersenMember) {p : Nat × Nat}
    (hp : p ∈ petersenEdges m) : p.1 ≠ p.2 ∧ p.1 < petersenOrder m ∧ p.2 < petersenOrder m := by
  have hall : (allPetersenMembers.all fun m =>
      (petersenEdges m).all fun p =>
        p.1 != p.2 && p.1 < petersenOrder m && p.2 < petersenOrder m) = true := by decide
  have hm := List.all_eq_true.mp hall m (mem_allPetersenMembers m)
  have h := List.all_eq_true.mp hm p hp
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **General Branch-Set Minor Lemma:**
If `bs` is a list of `petersenOrder m` pairwise-disjoint nonempty connected-order branch sets
in `G` with an edge between `bs[i]` and `bs[j]` for every edge `(i, j) ∈ petersenEdges m`,
then `IsMinor (petersenGraph m) G`. -/
theorem branchSets_isMinor (G : ActiveGraph Nat) (m : PetersenMember) (bs : List (List Nat))
    (hlen : bs.length = petersenOrder m)
    (hne : ∀ B ∈ bs, B ≠ [])
    (hnd : bs.flatten.Nodup)
    (hconn : ∀ B ∈ bs, IsConnectedOrder G B)
    (hedges : ∀ p ∈ petersenEdges m,
      ∃ (hi : p.1 < bs.length) (hj : p.2 < bs.length)
        (u : Nat) (_ : u ∈ bs[p.1]'hi) (v : Nat) (_ : v ∈ bs[p.2]'hj), G.adj u v) :
    IsMinor (petersenGraph m) G := by
  rcases contract_all_branches bs hne hnd hconn with
    ⟨G1, hm1, hverts1, _, _, hadj1⟩
  let heads := bs.map List.head!
  have hheads_len : heads.length = petersenOrder m := by simp [heads, hlen]
  have hheads_nd : heads.Nodup := heads_nodup_of_flatten_nodup bs hne hnd
  have hheads_in_G1 : ∀ h ∈ heads, h ∈ G1.verts := by
    intro h hh
    rcases List.mem_map.mp hh with ⟨B, hB, rfl⟩
    rw [hverts1]
    cases B with
    | nil => exact False.elim (hne [] hB rfl)
    | cons r tail =>
      refine ⟨(hconn (r :: tail) hB).1 r (by simp), ?_⟩
      intro B' hB' hrt
      have hhead_not_tail : ∀ (l : List (List Nat)), l.flatten.Nodup →
          ∀ B1 ∈ l, ∀ B2 ∈ l, B1 ≠ [] → B1.head! ∉ B2.tail := by
        intro l
        induction l with
        | nil => intro _ _ h; cases h
        | cons A rest ihl =>
          intro hndl B1 hB1 B2 hB2 hne1
          have hflat : (A ++ rest.flatten).Nodup := by simpa [List.flatten] using hndl
          have hA := (List.nodup_append.mp hflat).1
          have hrest := (List.nodup_append.mp hflat).2.1
          have hdisj := (List.nodup_append.mp hflat).2.2
          rcases List.mem_cons.mp hB1 with h1eq | hB1' <;> rcases List.mem_cons.mp hB2 with h2eq | hB2'
          · subst h1eq; subst h2eq
            cases B2 with
            | nil => exact False.elim (hne1 rfl)
            | cons a t => exact (List.nodup_cons.mp hA).1
          · subst h1eq
            intro hmem
            have h1 : B1.head! ∈ B1 := by cases B1 with | nil => exact False.elim (hne1 rfl) | cons _ _ => simp [List.head!]
            have h2 : B1.head! ∈ B2 := by cases B2 with | nil => cases hmem | cons _ _ => exact List.mem_cons_of_mem _ hmem
            exact hdisj _ h1 _ (List.mem_flatten.mpr ⟨B2, hB2', h2⟩) rfl
          · subst h2eq
            intro hmem
            have h1 : B1.head! ∈ B1 := by cases B1 with | nil => exact False.elim (hne1 rfl) | cons _ _ => simp [List.head!]
            have h2 : B1.head! ∈ B2 := by cases B2 with | nil => cases hmem | cons _ _ => exact List.mem_cons_of_mem _ hmem
            exact hdisj _ h2 _ (List.mem_flatten.mpr ⟨B1, hB1', h1⟩) rfl
          · exact ihl hrest B1 hB1' B2 hB2' hne1
      exact hhead_not_tail bs hnd (r :: tail) hB B' hB' (by simp) hrt
  -- Step 2: Delete all vertices of G1 not in `heads`
  let delVs := G1.verts.filter (fun x => !heads.contains x)
  let G2 := delVs.foldl (fun H v => H.deleteVertex v) G1
  rcases foldl_delVertices_minor G1 delVs with ⟨hm2, hverts2, hadj2⟩
  have hG2_verts : ∀ x, x ∈ G2.verts ↔ x ∈ heads := by
    intro x
    rw [hverts2]
    dsimp only [delVs]
    simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    constructor
    · rintro ⟨hx1, hnot⟩
      by_cases hx : x ∈ heads
      · exact hx
      · exact False.elim (hnot ⟨hx1, hx⟩)
    · intro hx
      exact ⟨hheads_in_G1 x hx, fun h => h.2 hx⟩
  -- Step 3: Delete all extra edges not in `petersenGraph m`
  let extraEdges : List (Nat × Nat) :=
    (List.range (petersenOrder m)).flatMap fun i =>
      ((List.range (petersenOrder m)).filter fun j => !petersenAdj m i j).map fun j =>
        (heads.getD i 0, heads.getD j 0)
  let G3 := G2.deleteEdges extraEdges
  have hm3 : IsMinor G3 G2 := isMinor_deleteEdges_local G2 extraEdges
  -- Step 4: Build GraphIso G3 (petersenGraph m)
  have hgetD_eq : ∀ (l : List Nat) (i : Nat) (hi : i < l.length), l.getD i 0 = l[i]'hi := by
    intro l i hi
    simp [List.getD, hi]
  have hheads_getD : ∀ i (hi : i < petersenOrder m),
      heads.getD i 0 = (bs[i]'(by omega)).head! := by
    intro i hi
    have hi' : i < heads.length := by omega
    rw [hgetD_eq heads i hi']
    simp [heads]
  have hnodup_inj : ∀ {l : List Nat}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j := by
    intro l
    induction l with
    | nil => intro _ _ _ hi; exact False.elim (Nat.not_lt_zero _ hi)
    | cons a t ih =>
      intro hndl i j hi hj heq
      have h1 := List.nodup_cons.mp hndl
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact False.elim (h1.1 (heq ▸ List.getElem_mem (by simp at hj; omega)))
      | succ i' =>
        cases j with
        | zero =>
          dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact False.elim (h1.1 (heq.symm ▸ List.getElem_mem (by simp at hi; omega)))
        | succ j' =>
          dsimp only [List.getElem_cons_succ] at heq
          exact congrArg Nat.succ (ih h1.2 (by simp at hi; omega) (by simp at hj; omega) heq)
  have hgetElem_idxOf : ∀ {l : List Nat} {x : Nat} (hx : x ∈ l),
      l[l.idxOf x]'(List.idxOf_lt_length_of_mem hx) = x := by
    intro l
    induction l with
    | nil => intro _ hx; cases hx
    | cons a t ih =>
      intro x hx
      by_cases hax : a = x
      · subst hax; simp [List.idxOf, List.findIdx_cons]
      · have hne : (a == x) = false := by simp [hax]
        have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
        simp only [List.idxOf, List.findIdx_cons, hne, cond_false, List.getElem_cons_succ]
        exact ih hxt
  have hheads_inj : ∀ i j, i < petersenOrder m → j < petersenOrder m →
      heads.getD i 0 = heads.getD j 0 → i = j := by
    intro i j hi hj heq
    have hi' : i < heads.length := by omega
    have hj' : j < heads.length := by omega
    rw [hgetD_eq heads i hi', hgetD_eq heads j hj'] at heq
    exact hnodup_inj hheads_nd hi' hj' heq
  let findIdx : Nat → Nat := fun x => heads.idxOf x
  have hfind_lt : ∀ x, x ∈ heads → findIdx x < petersenOrder m := by
    intro x hx
    dsimp only [findIdx]
    have := List.idxOf_lt_length_of_mem hx
    omega
  have hfind_getD : ∀ i, i < petersenOrder m → findIdx (heads.getD i 0) = i := by
    intro i hi
    have hi' : i < heads.length := by omega
    have hmem : heads.getD i 0 ∈ heads := by
      rw [hgetD_eq heads i hi']; exact List.getElem_mem hi'
    have hlt := hfind_lt _ hmem
    have hget : heads.getD (findIdx (heads.getD i 0)) 0 = heads.getD i 0 := by
      have hlt' : findIdx (heads.getD i 0) < heads.length := by omega
      rw [hgetD_eq heads _ hlt']
      exact hgetElem_idxOf hmem
    exact hheads_inj _ _ hlt hi hget
  have hgetD_find : ∀ x, x ∈ heads → heads.getD (findIdx x) 0 = x := by
    intro x hx
    have hlt : findIdx x < heads.length := List.idxOf_lt_length_of_mem hx
    rw [hgetD_eq heads _ hlt]
    exact hgetElem_idxOf hx
  have hiso : GraphIso G3 (petersenGraph m) :=
    { toFun := findIdx
      invFun := fun i => heads.getD i 0
      left_inv := fun {x} hx => by
        rw [deleteEdges_verts] at hx
        exact hgetD_find x ((hG2_verts x).mp hx)
      right_inv := fun {i} hi => by
        dsimp only [petersenGraph] at hi
        exact hfind_getD i (List.mem_range.mp hi)
      map_mem := fun {x} hx => by
        rw [deleteEdges_verts] at hx
        dsimp only [petersenGraph]
        exact List.mem_range.mpr (hfind_lt x ((hG2_verts x).mp hx))
      inv_mem := fun {i} hi => by
        dsimp only [petersenGraph] at hi
        rw [deleteEdges_verts, hG2_verts]
        have hi' : i < heads.length := by have := List.mem_range.mp hi; omega
        rw [hgetD_eq heads i hi']
        exact List.getElem_mem hi'
      map_adj := fun {x y} hx hy => by
        rw [deleteEdges_verts] at hx hy
        have hxh : x ∈ heads := (hG2_verts x).mp hx
        have hyh : y ∈ heads := (hG2_verts y).mp hy
        let i := findIdx x
        let j := findIdx y
        have hi : i < petersenOrder m := hfind_lt x hxh
        have hj : j < petersenOrder m := hfind_lt y hyh
        have hxi : heads.getD i 0 = x := hgetD_find x hxh
        have hyj : heads.getD j 0 = y := hgetD_find y hyh
        dsimp only [G3, petersenGraph]
        rw [deleteEdges_adj]
        constructor
        · rintro ⟨_, hnot_extra⟩
          by_cases hadj_m : petersenAdj m i j = true
          · exact hadj_m
          · exfalso
            have hmem_ex : (x, y) ∈ extraEdges := by
              rw [← hxi, ← hyj]
              dsimp only [extraEdges]
              rw [List.mem_flatMap]
              refine ⟨i, List.mem_range.mpr hi, ?_⟩
              rw [List.mem_map]
              refine ⟨j, ?_, rfl⟩
              rw [List.mem_filter]
              exact ⟨List.mem_range.mpr hj, by simp [hadj_m]⟩
            exact hnot_extra (x, y) hmem_ex (Or.inl ⟨rfl, rfl⟩)
        · intro hadj_m
          have hne_ij : i ≠ j := fun h => by
            have h' : findIdx x = findIdx y := h
            exact petersenAdj_loopless m (findIdx x) (by rw [← h'] at hadj_m; exact hadj_m)
          -- Show G1.adj x y from `hedges`
          have hG1xy : G1.adj x y := by
            simp only [petersenAdj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
              beq_iff_eq] at hadj_m
            rcases hadj_m with ⟨p, hp, ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩⟩
            · rcases hedges p hp with ⟨hlt1, hlt2, u, hu, v, hv, hGuv⟩
              have h1 := hadj1 p.1 p.2 hlt1 hlt2 (by omega) ⟨u, hu, v, hv, hGuv⟩
              have h1' : heads.getD p.1 0 = x := by rw [hp1]; exact hxi
              have h2' : heads.getD p.2 0 = y := by rw [hp2]; exact hyj
              rw [← hheads_getD p.1 (by omega), ← hheads_getD p.2 (by omega), h1', h2'] at h1
              exact h1
            · rcases hedges p hp with ⟨hlt1, hlt2, u, hu, v, hv, hGuv⟩
              have h1 := hadj1 p.2 p.1 hlt2 hlt1 (by omega) ⟨v, hv, u, hu, G.symm hGuv⟩
              have h1' : heads.getD p.2 0 = x := by rw [hp2]; exact hxi
              have h2' : heads.getD p.1 0 = y := by rw [hp1]; exact hyj
              rw [← hheads_getD p.2 (by omega), ← hheads_getD p.1 (by omega), h1', h2'] at h1
              exact h1
          have hG2xy : G2.adj x y := by
            rw [hadj2]
            refine ⟨?_, ?_, hG1xy⟩
            · dsimp only [delVs]; simp [hxh]
            · dsimp only [delVs]; simp [hyh]
          refine ⟨hG2xy, ?_⟩
          intro q hq hmatch
          dsimp only [extraEdges] at hq
          rw [List.mem_flatMap] at hq
          rcases hq with ⟨i', hi', hq'⟩
          rw [List.mem_map] at hq'
          rcases hq' with ⟨j', hj', rfl⟩
          rw [List.mem_filter] at hj'
          have hi'_lt : i' < petersenOrder m := List.mem_range.mp hi'
          have hj'_lt : j' < petersenOrder m := List.mem_range.mp hj'.1
          have hnot_m : petersenAdj m i' j' = false := by simpa using hj'.2
          rcases hmatch with ⟨hxq, hyq⟩ | ⟨hxq, hyq⟩
          · have h1 : i = i' := hheads_inj i i' hi hi'_lt (hxi.trans hxq)
            have h2 : j = j' := hheads_inj j j' hj hj'_lt (hyj.trans hyq)
            subst h1; subst h2; rw [hadj_m] at hnot_m; cases hnot_m
          · have h1 : i = j' := hheads_inj i j' hi hj'_lt (hxi.trans hxq)
            have h2 : j = i' := hheads_inj j i' hj hi'_lt (hyj.trans hyq)
            subst h1; subst h2
            have hs := petersenAdj_symm m hadj_m
            rw [hs] at hnot_m; cases hnot_m }
  exact hm1.trans (hm2.trans (hm3.trans (ReflTransGen.single (MinorStep.iso hiso))))

/-! ### Section 3: 4-Terminal Annular Braid Model (`Op`, `FourTermGraph`, `H_top`, `Safe4TermEquiv`) -/

/-- A canonical fresh natural number strictly larger than every element of `vs`. -/
def freshNat (vs : List Nat) : Nat :=
  vs.foldr max 0 + 1

theorem lt_freshNat_of_mem {vs : List Nat} {x : Nat} (hx : x ∈ vs) : x < freshNat vs := by
  dsimp only [freshNat]
  have hle : ∀ {l : List Nat} {y : Nat}, y ∈ l → y ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons a t ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hyt) (Nat.le_max_right _ _)
  have := hle hx
  omega

theorem freshNat_not_mem (vs : List Nat) : freshNat vs ∉ vs := fun h =>
  Nat.lt_irrefl _ (lt_freshNat_of_mem h)

/-- The 3 elementary 4-strand annular braid slice operations (`Op 1 / Op 2 / Op 3`). -/
inductive Op where
  /-- Op 1 (White-pinch): add edge `(a, b)`. -/
  | whitePinch
  /-- Op 2 (Black-pinch A): add fresh vertex `a'` adjacent to `a`, set `a ← a'`. -/
  | blackPinchA
  /-- Op 3 (Black-pinch B): add fresh vertex `b'` adjacent to `b`, set `b ← b'`. -/
  | blackPinchB
  deriving DecidableEq, Repr

/-- A finite simple graph with 4 designated terminals `(u1, v1, a, b)` satisfying
`u1 ≠ v1` and `a ≠ b`. -/
structure FourTermGraph where
  G : ActiveGraph Nat
  u1 : Nat
  v1 : Nat
  a : Nat
  b : Nat
  hu1 : u1 ∈ G.verts
  hv1 : v1 ∈ G.verts
  ha : a ∈ G.verts
  hb : b ∈ G.verts
  huv : u1 ≠ v1
  hab : a ≠ b

/-- Add undirected edge `{p, q}` to an `ActiveGraph Nat`. -/
def addEdgeGraph (G : ActiveGraph Nat) (p q : Nat)
    (hp : p ∈ G.verts) (hq : q ∈ G.verts) (hpq : p ≠ q) : ActiveGraph Nat where
  verts := G.verts
  nodup := G.nodup
  adj x y := G.adj x y ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p)
  symm h := by
    rcases h with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (G.symm hG)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless x h := by
    rcases h with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless x hG
    · exact hpq (h1.symm.trans h2)
    · exact hpq (h2.symm.trans h1)
  supported h := by
    rcases h with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact G.supported hG
    · exact ⟨hp, hq⟩
    · exact ⟨hq, hp⟩

/-- Add a fresh pendant vertex `w ∉ G.verts` adjacent only to `p ∈ G.verts`. -/
def addPendantGraph (G : ActiveGraph Nat) (p w : Nat)
    (hp : p ∈ G.verts) (hw : w ∉ G.verts) : ActiveGraph Nat where
  verts := w :: G.verts
  nodup := List.nodup_cons.mpr ⟨hw, G.nodup⟩
  adj x y := G.adj x y ∨ (x = p ∧ y = w) ∨ (x = w ∧ y = p)
  symm h := by
    rcases h with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (G.symm hG)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless x h := by
    rcases h with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless x hG
    · exact hw (h2 ▸ h1 ▸ hp)
    · exact hw (h1 ▸ h2 ▸ hp)
  supported h := by
    rcases h with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ⟨hx, hy⟩ := G.supported hG
      exact ⟨List.mem_cons_of_mem w hx, List.mem_cons_of_mem w hy⟩
    · subst h1; subst h2; exact ⟨List.mem_cons_of_mem _ hp, by simp⟩
    · subst h1; subst h2; exact ⟨by simp, List.mem_cons_of_mem _ hp⟩

/-- Base 4-terminal state: 2 isolated vertices `{0, 1}` with `u1 = a = 0`, `v1 = b = 1`. -/
def baseFourTerm : FourTermGraph where
  G := {
    verts := [0, 1]
    nodup := by decide
    adj := fun _ _ => False
    symm := fun h => h
    loopless := fun _ h => h
    supported := fun h => False.elim h
  }
  u1 := 0
  v1 := 1
  a := 0
  b := 1
  hu1 := by simp
  hv1 := by simp
  ha := by simp
  hb := by simp
  huv := by decide
  hab := by decide

/-- Apply one elementary braid operation (`Op 1 / Op 2 / Op 3`) to a 4-terminal graph. -/
def applyOp (H : FourTermGraph) : Op → FourTermGraph
  | .whitePinch =>
    { G := addEdgeGraph H.G H.a H.b H.ha H.hb H.hab
      u1 := H.u1, v1 := H.v1, a := H.a, b := H.b
      hu1 := H.hu1, hv1 := H.hv1, ha := H.ha, hb := H.hb
      huv := H.huv, hab := H.hab }
  | .blackPinchA =>
    let w := freshNat H.G.verts
    have hw : w ∉ H.G.verts := freshNat_not_mem H.G.verts
    { G := addPendantGraph H.G H.a w H.ha hw
      u1 := H.u1, v1 := H.v1, a := w, b := H.b
      hu1 := List.mem_cons_of_mem w H.hu1
      hv1 := List.mem_cons_of_mem w H.hv1
      ha := by simp [addPendantGraph]
      hb := List.mem_cons_of_mem w H.hb
      huv := H.huv
      hab := fun h => hw (h ▸ H.hb) }
  | .blackPinchB =>
    let w := freshNat H.G.verts
    have hw : w ∉ H.G.verts := freshNat_not_mem H.G.verts
    { G := addPendantGraph H.G H.b w H.hb hw
      u1 := H.u1, v1 := H.v1, a := H.a, b := w
      hu1 := List.mem_cons_of_mem w H.hu1
      hv1 := List.mem_cons_of_mem w H.hv1
      ha := List.mem_cons_of_mem w H.ha
      hb := by simp [addPendantGraph]
      huv := H.huv
      hab := fun h => hw (h ▸ H.ha) }

/-- The 4-terminal top-collar graph `H_top ops` built from `baseFourTerm` by applying `ops`. -/
def H_top (ops : List Op) : FourTermGraph :=
  ops.foldl applyOp baseFourTerm

/-- Predicate: `v` is not one of the 4 terminals of `H`. -/
def IsNonTerm (H : FourTermGraph) (v : Nat) : Prop :=
  v ≠ H.u1 ∧ v ≠ H.v1 ∧ v ≠ H.a ∧ v ≠ H.b

/-- Safety condition for Δ → Y on triangle `(x, y, z)` in `H`:
1. The triangle does not touch both `{u1, v1}` and `{a, b}` (so it never shares an edge with
   $H_{\text{bot}}(k)$ for any $k \ge 1$);
2. The triangle does not contain both `a` and `b` (so it commutes with `Op.whitePinch`). -/
def IsSafeTriangle (H : FourTermGraph) (x y z : Nat) : Prop :=
  ¬ ((x ∈ [H.u1, H.v1] ∨ y ∈ [H.u1, H.v1] ∨ z ∈ [H.u1, H.v1]) ∧
     (x ∈ [H.a, H.b] ∨ y ∈ [H.a, H.b] ∨ z ∈ [H.a, H.b])) ∧
  ¬ (H.a ∈ [x, y, z] ∧ H.b ∈ [x, y, z])

/-- One atomic completely-safe 4-terminal Y-Δ-Y equivalence step. -/
inductive Safe4TermStep : FourTermGraph → FourTermGraph → Prop where
  | isolated (H : FourTermGraph) (v : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm H v)
      (hN : H.G.HasExactNeighbors v []) :
      Safe4TermStep H
        { G := H.G.deleteVertex v
          u1 := H.u1, v1 := H.v1, a := H.a, b := H.b
          hu1 := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.1.symm, H.hu1⟩
          hv1 := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.2.1.symm, H.hv1⟩
          ha := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.2.2.1.symm, H.ha⟩
          hb := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.2.2.2.symm, H.hb⟩
          huv := H.huv, hab := H.hab }
  | deadEnd (H : FourTermGraph) (v x : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm H v)
      (hN : H.G.HasExactNeighbors v [x]) :
      Safe4TermStep H
        { G := H.G.deleteVertex v
          u1 := H.u1, v1 := H.v1, a := H.a, b := H.b
          hu1 := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.1.symm, H.hu1⟩
          hv1 := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.2.1.symm, H.hv1⟩
          ha := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.2.2.1.symm, H.ha⟩
          hb := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.2.2.2.symm, H.hb⟩
          huv := H.huv, hab := H.hab }
  | series (H : FourTermGraph) (v x y : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm H v)
      (hxy : x ≠ y) (hN : H.G.HasExactNeighbors v [x, y]) :
      Safe4TermStep H
        { G := H.G.deleteVertexAndConnect v [x, y] (hasExactNeighbors_subset_erase hN)
          u1 := H.u1, v1 := H.v1, a := H.a, b := H.b
          hu1 := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.1.symm, H.hu1⟩
          hv1 := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.2.1.symm, H.hv1⟩
          ha := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.2.2.1.symm, H.ha⟩
          hb := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.2.2.2.symm, H.hb⟩
          huv := H.huv, hab := H.hab }
  | wyeDelta (H : FourTermGraph) (v x y z : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm H v)
      (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) (hN : H.G.HasExactNeighbors v [x, y, z]) :
      Safe4TermStep H
        { G := H.G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN)
          u1 := H.u1, v1 := H.v1, a := H.a, b := H.b
          hu1 := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.1.symm, H.hu1⟩
          hv1 := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.2.1.symm, H.hv1⟩
          ha := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.2.2.1.symm, H.ha⟩
          hb := (mem_erase_of_nodup_iff H.G.nodup).mpr ⟨hnt.2.2.2.symm, H.hb⟩
          huv := H.huv, hab := H.hab }
  | deltaWye (H : FourTermGraph) (w x y z : Nat) (hw : w ∉ H.G.verts)
      (hx : x ∈ H.G.verts) (hy : y ∈ H.G.verts) (hz : z ∈ H.G.verts)
      (hxy : H.G.adj x y) (hyz : H.G.adj y z) (hzx : H.G.adj z x)
      (hsafe : IsSafeTriangle H x y z) :
      Safe4TermStep H
        { G := GraphIso.deltaWyeGraph H.G w x y z hw hx hy hz
          u1 := H.u1, v1 := H.v1, a := H.a, b := H.b
          hu1 := List.mem_cons_of_mem w H.hu1
          hv1 := List.mem_cons_of_mem w H.hv1
          ha := List.mem_cons_of_mem w H.ha
          hb := List.mem_cons_of_mem w H.hb
          huv := H.huv, hab := H.hab }
  | iso {H₁ H₂ : FourTermGraph} (e : GraphIso H₁.G H₂.G)
      (hu1 : e.toFun H₁.u1 = H₂.u1) (hv1 : e.toFun H₁.v1 = H₂.v1)
      (ha : e.toFun H₁.a = H₂.a) (hb : e.toFun H₁.b = H₂.b) :
      Safe4TermStep H₁ H₂

/-- Reflexive-transitive closure of completely-safe 4-terminal Y-Δ-Y steps. -/
abbrev Safe4TermEquiv : FourTermGraph → FourTermGraph → Prop :=
  ReflTransGen Safe4TermStep

private theorem fourTermGraph_iso_sameVerts {H₁ H₂ : FourTermGraph}
    (hverts : ∀ x, x ∈ H₁.G.verts ↔ x ∈ H₂.G.verts)
    (hadj : ∀ {x y}, x ∈ H₁.G.verts → y ∈ H₁.G.verts → (H₁.G.adj x y ↔ H₂.G.adj x y))
    (hu1 : H₁.u1 = H₂.u1) (hv1 : H₁.v1 = H₂.v1) (ha : H₁.a = H₂.a) (hb : H₁.b = H₂.b) :
    Safe4TermStep H₁ H₂ :=
  Safe4TermStep.iso (GraphIso.ofSameVerts hverts hadj) hu1 hv1 ha hb

private theorem hasExactNeighbors_addEdge_of_ne {G : ActiveGraph Nat} {p q v : Nat}
    {S : List Nat} (hp : p ∈ G.verts) (hq : q ∈ G.verts) (hpq : p ≠ q)
    (hvp : v ≠ p) (hvq : v ≠ q) (hN : G.HasExactNeighbors v S) :
    (addEdgeGraph G p q hp hq hpq).HasExactNeighbors v S := by
  intro u
  dsimp only [addEdgeGraph]
  constructor
  · rintro (hG | ⟨h1, _⟩ | ⟨h1, _⟩)
    · exact (hN u).mp hG
    · exact False.elim (hvp h1)
    · exact False.elim (hvq h1)
  · intro hu; exact Or.inl ((hN u).mpr hu)

private theorem hasExactNeighbors_addPendant_of_ne {G : ActiveGraph Nat} {p w v : Nat}
    {S : List Nat} (hp : p ∈ G.verts) (hw : w ∉ G.verts)
    (hvp : v ≠ p) (hvw : v ≠ w) (hN : G.HasExactNeighbors v S) :
    (addPendantGraph G p w hp hw).HasExactNeighbors v S := by
  intro u
  dsimp only [addPendantGraph]
  constructor
  · rintro (hG | ⟨h1, _⟩ | ⟨h1, _⟩)
    · exact (hN u).mp hG
    · exact False.elim (hvp h1)
    · exact False.elim (hvw h1)
  · intro hu; exact Or.inl ((hN u).mpr hu)

/-- Helper: extend a `GraphIso` across `addPendantGraph`. -/
private def iso_addPendant_of_iso {G1 G2 : ActiveGraph Nat} (e : GraphIso G1 G2)
    {p1 p2 w1 w2 : Nat} (hp1 : p1 ∈ G1.verts) (hp2 : p2 ∈ G2.verts)
    (hp : e.toFun p1 = p2) (hw1 : w1 ∉ G1.verts) (hw2 : w2 ∉ G2.verts) :
    GraphIso (addPendantGraph G1 p1 w1 hp1 hw1) (addPendantGraph G2 p2 w2 hp2 hw2) where
  toFun x := if x = w1 then w2 else e.toFun x
  invFun y := if y = w2 then w1 else e.invFun y
  left_inv {x} hx := by
    dsimp only [addPendantGraph] at hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · simp
    · have hne1 : x ≠ w1 := fun h => hw1 (h ▸ hx1)
      have hne2 : e.toFun x ≠ w2 := fun h => hw2 (h ▸ e.map_mem hx1)
      simp [hne1, hne2, e.left_inv hx1]
  right_inv {y} hy := by
    dsimp only [addPendantGraph] at hy
    rcases List.mem_cons.mp hy with rfl | hy2
    · simp
    · have hne2 : y ≠ w2 := fun h => hw2 (h ▸ hy2)
      have hne1 : e.invFun y ≠ w1 := fun h => hw1 (h ▸ e.inv_mem hy2)
      simp [hne1, hne2, e.right_inv hy2]
  map_mem {x} hx := by
    dsimp only [addPendantGraph] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx1
    · simp
    · have hne1 : x ≠ w1 := fun h => hw1 (h ▸ hx1)
      simp [hne1]; exact Or.inr (e.map_mem hx1)
  inv_mem {y} hy := by
    dsimp only [addPendantGraph] at hy ⊢
    rcases List.mem_cons.mp hy with rfl | hy2
    · simp
    · have hne2 : y ≠ w2 := fun h => hw2 (h ▸ hy2)
      simp [hne2]; exact Or.inr (e.inv_mem hy2)
  map_adj {x y} hx hy := by
    dsimp only [addPendantGraph] at hx hy ⊢
    by_cases hxw : x = w1 <;> by_cases hyw : y = w1
    · subst hxw; subst hyw
      rw [if_pos rfl]
      constructor
      · rintro (hG | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact False.elim (hw1 (G1.supported hG).1)
        · exact False.elim (hw1 (h1 ▸ hp1))
        · exact False.elim (hw1 (h2 ▸ hp1))
      · rintro (hG | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact False.elim (hw2 (G2.supported hG).1)
        · exact False.elim (hw2 (h1 ▸ hp2))
        · exact False.elim (hw2 (h2 ▸ hp2))
    · subst hxw
      have hy1 : y ∈ G1.verts := (List.mem_cons.mp hy).resolve_left hyw
      have hyne2 : e.toFun y ≠ w2 := fun h => hw2 (h ▸ e.map_mem hy1)
      rw [if_pos rfl, if_neg hyw]
      constructor
      · rintro (hG | ⟨_, h2⟩ | ⟨_, h2⟩)
        · exact False.elim (hw1 (G1.supported hG).1)
        · exact False.elim (hyw h2)
        · exact Or.inr (Or.inr ⟨rfl, h2 ▸ hp⟩)
      · rintro (hG | ⟨_, h2⟩ | ⟨_, h2⟩)
        · exact False.elim (hw2 (G2.supported hG).1)
        · exact False.elim (hyne2 h2)
        · exact Or.inr (Or.inr ⟨rfl, e.toFun_inj hy1 hp1 (h2.trans hp.symm)⟩)
    · subst hyw
      have hx1 : x ∈ G1.verts := (List.mem_cons.mp hx).resolve_left hxw
      have hxne2 : e.toFun x ≠ w2 := fun h => hw2 (h ▸ e.map_mem hx1)
      rw [if_neg hxw, if_pos rfl]
      constructor
      · rintro (hG | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact False.elim (hw1 (G1.supported hG).2)
        · exact Or.inr (Or.inl ⟨h1 ▸ hp, rfl⟩)
        · exact False.elim (hxw h1)
      · rintro (hG | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact False.elim (hw2 (G2.supported hG).2)
        · exact Or.inr (Or.inl ⟨e.toFun_inj hx1 hp1 (h1.trans hp.symm), rfl⟩)
        · exact False.elim (hxne2 h1)
    · have hx1 : x ∈ G1.verts := (List.mem_cons.mp hx).resolve_left hxw
      have hy1 : y ∈ G1.verts := (List.mem_cons.mp hy).resolve_left hyw
      have hxne2 : e.toFun x ≠ w2 := fun h => hw2 (h ▸ e.map_mem hx1)
      have hyne2 : e.toFun y ≠ w2 := fun h => hw2 (h ▸ e.map_mem hy1)
      rw [if_neg hxw, if_neg hyw]
      constructor
      · rintro (hG | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact Or.inl ((e.map_adj hx1 hy1).mp hG)
        · exact False.elim (hyw h2)
        · exact False.elim (hxw h1)
      · rintro (hG | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact Or.inl ((e.map_adj hx1 hy1).mpr hG)
        · exact False.elim (hyne2 h2)
        · exact False.elim (hxne2 h1)

/-- Helper: extend a terminal-preserving `GraphIso` across `applyOp`. -/
private def iso_applyOp {H₁ H₂ : FourTermGraph} (e : GraphIso H₁.G H₂.G)
    (hu1 : e.toFun H₁.u1 = H₂.u1) (hv1 : e.toFun H₁.v1 = H₂.v1)
    (ha : e.toFun H₁.a = H₂.a) (hb : e.toFun H₁.b = H₂.b) (op : Op) :
    Safe4TermStep (applyOp H₁ op) (applyOp H₂ op) := by
  cases op with
  | whitePinch =>
    refine Safe4TermStep.iso
      { toFun := e.toFun
        invFun := e.invFun
        left_inv := e.left_inv
        right_inv := e.right_inv
        map_mem := e.map_mem
        inv_mem := e.inv_mem
        map_adj := fun {x y} hx hy => by
          dsimp only [applyOp, addEdgeGraph]
          constructor
          · rintro (hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inl ((e.map_adj hx hy).mp hG)
            · exact Or.inr (Or.inl ⟨ha, hb⟩)
            · exact Or.inr (Or.inr ⟨hb, ha⟩)
          · rintro (hG | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl ((e.map_adj hx hy).mpr hG)
            · exact Or.inr (Or.inl ⟨e.toFun_inj hx H₁.ha (h1.trans ha.symm),
                                    e.toFun_inj hy H₁.hb (h2.trans hb.symm)⟩)
            · exact Or.inr (Or.inr ⟨e.toFun_inj hx H₁.hb (h1.trans hb.symm),
                                    e.toFun_inj hy H₁.ha (h2.trans ha.symm)⟩) }
      hu1 hv1 ha hb
  | blackPinchA =>
    have hw1 : freshNat H₁.G.verts ∉ H₁.G.verts := freshNat_not_mem H₁.G.verts
    have hw2 : freshNat H₂.G.verts ∉ H₂.G.verts := freshNat_not_mem H₂.G.verts
    exact Safe4TermStep.iso
      (iso_addPendant_of_iso e H₁.ha H₂.ha ha hw1 hw2)
      (by dsimp [iso_addPendant_of_iso, applyOp]; have : H₁.u1 ≠ freshNat H₁.G.verts := fun h => hw1 (h ▸ H₁.hu1); simp [this, hu1])
      (by dsimp [iso_addPendant_of_iso, applyOp]; have : H₁.v1 ≠ freshNat H₁.G.verts := fun h => hw1 (h ▸ H₁.hv1); simp [this, hv1])
      (by dsimp [iso_addPendant_of_iso, applyOp]; simp)
      (by dsimp [iso_addPendant_of_iso, applyOp]; have : H₁.b ≠ freshNat H₁.G.verts := fun h => hw1 (h ▸ H₁.hb); simp [this, hb])
  | blackPinchB =>
    have hw1 : freshNat H₁.G.verts ∉ H₁.G.verts := freshNat_not_mem H₁.G.verts
    have hw2 : freshNat H₂.G.verts ∉ H₂.G.verts := freshNat_not_mem H₂.G.verts
    exact Safe4TermStep.iso
      (iso_addPendant_of_iso e H₁.hb H₂.hb hb hw1 hw2)
      (by dsimp [iso_addPendant_of_iso, applyOp]; have : H₁.u1 ≠ freshNat H₁.G.verts := fun h => hw1 (h ▸ H₁.hu1); simp [this, hu1])
      (by dsimp [iso_addPendant_of_iso, applyOp]; have : H₁.v1 ≠ freshNat H₁.G.verts := fun h => hw1 (h ▸ H₁.hv1); simp [this, hv1])
      (by dsimp [iso_addPendant_of_iso, applyOp]; have : H₁.a ≠ freshNat H₁.G.verts := fun h => hw1 (h ▸ H₁.ha); simp [this, ha])
      (by dsimp [iso_addPendant_of_iso, applyOp]; simp)

/-- Helper: `deleteVertex` commutes with `addEdgeGraph` when `v ∉ {p, q}`. -/
private def iso_deleteVertex_addEdge {G : ActiveGraph Nat} {p q v : Nat}
    (hp : p ∈ G.verts) (hq : q ∈ G.verts) (hpq : p ≠ q)
    (hvp : v ≠ p) (hvq : v ≠ q) :
    GraphIso ((addEdgeGraph G p q hp hq hpq).deleteVertex v)
      (addEdgeGraph (G.deleteVertex v) p q
        ((mem_erase_of_nodup_iff G.nodup).mpr ⟨hvp.symm, hp⟩)
        ((mem_erase_of_nodup_iff G.nodup).mpr ⟨hvq.symm, hq⟩) hpq) :=
  GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => by
    dsimp only [addEdgeGraph, deleteVertex] at hx hy ⊢
    have hxv : x ≠ v := ((mem_erase_of_nodup_iff G.nodup).mp hx).1
    have hyv : y ≠ v := ((mem_erase_of_nodup_iff G.nodup).mp hy).1
    constructor
    · rintro ⟨_, _, hG | h1 | h2⟩
      · exact Or.inl ⟨hxv, hyv, hG⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rintro (⟨_, _, hG⟩ | h1 | h2)
      · exact ⟨hxv, hyv, Or.inl hG⟩
      · exact ⟨hxv, hyv, Or.inr (Or.inl h1)⟩
      · exact ⟨hxv, hyv, Or.inr (Or.inr h2)⟩)

/-- Helper: `deleteVertexAndConnect` commutes with `addEdgeGraph` when `v ∉ {p, q}`. -/
private def iso_deleteVertexAndConnect_addEdge {G : ActiveGraph Nat} {p q v : Nat}
    {S : List Nat} (hp : p ∈ G.verts) (hq : q ∈ G.verts) (hpq : p ≠ q)
    (hvp : v ≠ p) (hvq : v ≠ q) (hS : ∀ u ∈ S, u ∈ G.verts.erase v) :
    GraphIso ((addEdgeGraph G p q hp hq hpq).deleteVertexAndConnect v S hS)
      (addEdgeGraph (G.deleteVertexAndConnect v S hS) p q
        ((mem_erase_of_nodup_iff G.nodup).mpr ⟨hvp.symm, hp⟩)
        ((mem_erase_of_nodup_iff G.nodup).mpr ⟨hvq.symm, hq⟩) hpq) :=
  GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => by
    dsimp only [addEdgeGraph, deleteVertexAndConnect] at hx hy ⊢
    have hxv : x ≠ v := ((mem_erase_of_nodup_iff G.nodup).mp hx).1
    have hyv : y ≠ v := ((mem_erase_of_nodup_iff G.nodup).mp hy).1
    constructor
    · rintro (⟨_, _, hG | h1 | h2⟩ | hclique)
      · exact Or.inl (Or.inl ⟨hxv, hyv, hG⟩)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
      · exact Or.inl (Or.inr hclique)
    · rintro ((⟨_, _, hG⟩ | hclique) | h1 | h2)
      · exact Or.inl ⟨hxv, hyv, Or.inl hG⟩
      · exact Or.inr hclique
      · exact Or.inl ⟨hxv, hyv, Or.inr (Or.inl h1)⟩
      · exact Or.inl ⟨hxv, hyv, Or.inr (Or.inr h2)⟩)

/-- Helper: `deltaWyeGraph` commutes with `addEdgeGraph` when `¬(p ∈ [x,y,z] ∧ q ∈ [x,y,z])`. -/
private def iso_deltaWye_addEdge {G : ActiveGraph Nat} {p q w x y z : Nat}
    (hp : p ∈ G.verts) (hq : q ∈ G.verts) (hpq : p ≠ q)
    (hw : w ∉ G.verts) (hx : x ∈ G.verts) (hy : y ∈ G.verts) (hz : z ∈ G.verts)
    (hnot : ¬(p ∈ [x, y, z] ∧ q ∈ [x, y, z])) :
    GraphIso (GraphIso.deltaWyeGraph (addEdgeGraph G p q hp hq hpq) w x y z hw hx hy hz)
      (addEdgeGraph (GraphIso.deltaWyeGraph G w x y z hw hx hy hz) p q
        (List.mem_cons_of_mem w hp) (List.mem_cons_of_mem w hq) hpq) :=
  GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {u v} _ _ => by
    dsimp only [GraphIso.deltaWyeGraph, addEdgeGraph]
    constructor
    · rintro (h1 | h2 | ⟨hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hnt⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inl (Or.inr (Or.inr ⟨hG, hnt⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro ((h1 | h2 | ⟨hG, hnt⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨Or.inl hG, hnt⟩)
      · exact Or.inr (Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hnot⟩)
      · exact Or.inr (Or.inr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun h => hnot ⟨h.2, h.1⟩⟩))

/-- Helper: swap fresh pendant vertex `w1 ↦ w2` for any two graphs that agree on all
other vertices, used to commute `addPendantGraph` with `deleteVertex` and `deleteVertexAndConnect`. -/
private def iso_pendant_swap {G1 G2 : ActiveGraph Nat} {p w1 w2 : Nat}
    (hw1 : w1 ∉ G1.verts) (hw2 : w2 ∉ G2.verts)
    (hverts : ∀ x, x ∈ G1.verts ↔ x ∈ G2.verts)
    (hadj : ∀ {x y}, x ∈ G1.verts → y ∈ G1.verts → (G1.adj x y ↔ G2.adj x y))
    (hp1 : p ∈ G1.verts) :
    GraphIso (addPendantGraph G1 p w1 hp1 hw1)
      (addPendantGraph G2 p w2 ((hverts p).mp hp1) hw2) :=
  iso_addPendant_of_iso (GraphIso.ofSameVerts hverts hadj) hp1 ((hverts p).mp hp1) rfl hw1 hw2

/-- Helper: `deleteVertex` commutes with `addPendantGraph` (up to fresh vertex relabeling). -/
private def iso_deleteVertex_addPendant {G : ActiveGraph Nat} {p v w1 w2 : Nat}
    (hv : v ∈ G.verts) (hp : p ∈ G.verts) (hw1 : w1 ∉ G.verts) (hvp : v ≠ p)
    (hw2 : w2 ∉ (G.deleteVertex v).verts) :
    GraphIso ((addPendantGraph G p w1 hp hw1).deleteVertex v)
      (addPendantGraph (G.deleteVertex v) p w2
        ((mem_erase_of_nodup_iff G.nodup).mpr ⟨hvp.symm, hp⟩) hw2) :=
  let hw1' : w1 ∉ (G.deleteVertex v).verts := fun h => hw1 (((mem_erase_of_nodup_iff G.nodup).mp h).2)
  let e1 : GraphIso ((addPendantGraph G p w1 hp hw1).deleteVertex v)
      (addPendantGraph (G.deleteVertex v) p w1
        ((mem_erase_of_nodup_iff G.nodup).mpr ⟨hvp.symm, hp⟩) hw1') :=
    GraphIso.ofSameVerts
      (fun x => by
        dsimp only [addPendantGraph, deleteVertex]
        rw [mem_erase_of_nodup_iff (List.nodup_cons.mpr ⟨hw1, G.nodup⟩),
            List.mem_cons, List.mem_cons, mem_erase_of_nodup_iff G.nodup]
        constructor
        · rintro ⟨hxv, rfl | hxG⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxv, hxG⟩
        · rintro (rfl | ⟨hxv, hxG⟩)
          · exact ⟨fun h => hw1 (h ▸ hv), Or.inl rfl⟩
          · exact ⟨hxv, Or.inr hxG⟩)
      (fun {x y} hx hy => by
        dsimp only [addPendantGraph, deleteVertex] at hx hy ⊢
        rw [mem_erase_of_nodup_iff (List.nodup_cons.mpr ⟨hw1, G.nodup⟩)] at hx hy
        constructor
        · rintro ⟨hxv, hyv, hG | h1 | h2⟩
          · exact Or.inl ⟨hxv, hyv, hG⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · rintro (⟨hxv, hyv, hG⟩ | h1 | h2)
          · exact ⟨hxv, hyv, Or.inl hG⟩
          · exact ⟨hx.1, hy.1, Or.inr (Or.inl h1)⟩
          · exact ⟨hx.1, hy.1, Or.inr (Or.inr h2)⟩)
  e1.trans (iso_pendant_swap hw1' hw2 (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) _)

/-- Helper: `deleteVertexAndConnect` commutes with `addPendantGraph`. -/
private def iso_deleteVertexAndConnect_addPendant {G : ActiveGraph Nat} {p v w1 w2 : Nat}
    {S : List Nat} (hv : v ∈ G.verts) (hp : p ∈ G.verts) (hw1 : w1 ∉ G.verts) (hvp : v ≠ p)
    (hS : ∀ u ∈ S, u ∈ G.verts.erase v)
    (hS' : ∀ u ∈ S, u ∈ (addPendantGraph G p w1 hp hw1).verts.erase v)
    (hw2 : w2 ∉ (G.deleteVertexAndConnect v S hS).verts) :
    GraphIso ((addPendantGraph G p w1 hp hw1).deleteVertexAndConnect v S hS')
      (addPendantGraph (G.deleteVertexAndConnect v S hS) p w2
        ((mem_erase_of_nodup_iff G.nodup).mpr ⟨hvp.symm, hp⟩) hw2) :=
  let hw1' : w1 ∉ (G.deleteVertexAndConnect v S hS).verts :=
    fun h => hw1 (((mem_erase_of_nodup_iff G.nodup).mp h).2)
  let e1 : GraphIso ((addPendantGraph G p w1 hp hw1).deleteVertexAndConnect v S hS')
      (addPendantGraph (G.deleteVertexAndConnect v S hS) p w1
        ((mem_erase_of_nodup_iff G.nodup).mpr ⟨hvp.symm, hp⟩) hw1') :=
    GraphIso.ofSameVerts
      (fun x => by
        dsimp only [addPendantGraph, deleteVertexAndConnect]
        rw [mem_erase_of_nodup_iff (List.nodup_cons.mpr ⟨hw1, G.nodup⟩),
            List.mem_cons, List.mem_cons, mem_erase_of_nodup_iff G.nodup]
        constructor
        · rintro ⟨hxv, rfl | hxG⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxv, hxG⟩
        · rintro (rfl | ⟨hxv, hxG⟩)
          · exact ⟨fun h => hw1 (h ▸ hv), Or.inl rfl⟩
          · exact ⟨hxv, Or.inr hxG⟩)
      (fun {x y} hx hy => by
        dsimp only [addPendantGraph, deleteVertexAndConnect] at hx hy ⊢
        rw [mem_erase_of_nodup_iff (List.nodup_cons.mpr ⟨hw1, G.nodup⟩)] at hx hy
        constructor
        · rintro (⟨hxv, hyv, hG | h1 | h2⟩ | hcl)
          · exact Or.inl (Or.inl ⟨hxv, hyv, hG⟩)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl (Or.inr hcl)
        · rintro ((⟨hxv, hyv, hG⟩ | hcl) | h1 | h2)
          · exact Or.inl ⟨hxv, hyv, Or.inl hG⟩
          · exact Or.inr hcl
          · exact Or.inl ⟨hx.1, hy.1, Or.inr (Or.inl h1)⟩
          · exact Or.inl ⟨hx.1, hy.1, Or.inr (Or.inr h2)⟩)
  e1.trans (iso_pendant_swap hw1' hw2 (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) _)

/-- Helper: `deltaWyeGraph` commutes with `addPendantGraph` (with fresh vertices `w1, w2, w_dw, w_dw'`). -/
private def iso_deltaWye_addPendant {G : ActiveGraph Nat} {p w1 w2 w_dw w_dw' x y z : Nat}
    (hp : p ∈ G.verts) (hw1 : w1 ∉ G.verts) (hw_dw : w_dw ∉ G.verts)
    (hw_dw' : w_dw' ∉ (addPendantGraph G p w1 hp hw1).verts)
    (hx : x ∈ G.verts) (hy : y ∈ G.verts) (hz : z ∈ G.verts)
    (hw2 : w2 ∉ (GraphIso.deltaWyeGraph G w_dw x y z hw_dw hx hy hz).verts) :
    GraphIso
      (GraphIso.deltaWyeGraph (addPendantGraph G p w1 hp hw1) w_dw' x y z hw_dw'
        (List.mem_cons_of_mem w1 hx) (List.mem_cons_of_mem w1 hy) (List.mem_cons_of_mem w1 hz))
      (addPendantGraph (GraphIso.deltaWyeGraph G w_dw x y z hw_dw hx hy hz) p w2
        (List.mem_cons_of_mem w_dw hp) hw2) :=
  let G1 := GraphIso.deltaWyeGraph (addPendantGraph G p w1 hp hw1) w_dw' x y z hw_dw'
    (List.mem_cons_of_mem w1 hx) (List.mem_cons_of_mem w1 hy) (List.mem_cons_of_mem w1 hz)
  let G2 := addPendantGraph (GraphIso.deltaWyeGraph G w_dw x y z hw_dw hx hy hz) p w2
    (List.mem_cons_of_mem w_dw hp) hw2
  have hw_dw'_ne_w1 : w_dw' ≠ w1 := fun h => hw_dw' (by dsimp [addPendantGraph]; simp [h])
  have hw2_ne_wdw : w2 ≠ w_dw := fun h => hw2 (by dsimp [GraphIso.deltaWyeGraph]; simp [h])
  have hw_dw'_not_G : w_dw' ∉ G.verts := fun h => hw_dw' (List.mem_cons_of_mem w1 h)
  have hw2_not_G : w2 ∉ G.verts := fun h => hw2 (List.mem_cons_of_mem w_dw h)
  have h1_not_tri : w1 ∉ [x, y, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl) <;> exact hw1 ‹_›
  { toFun := fun u => if u = w_dw' then w_dw else if u = w1 then w2 else u
    invFun := fun v => if v = w_dw then w_dw' else if v = w2 then w1 else v
    left_inv := fun {u} hu => by
      dsimp only [G1, GraphIso.deltaWyeGraph, addPendantGraph] at hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · simp
      · rcases List.mem_cons.mp hu' with rfl | huG
        · simp [hw_dw'_ne_w1.symm, hw2_ne_wdw]
        · have h1 : u ≠ w_dw' := fun h => hw_dw'_not_G (h ▸ huG)
          have h2 : u ≠ w1 := fun h => hw1 (h ▸ huG)
          have h3 : u ≠ w_dw := fun h => hw_dw (h ▸ huG)
          have h4 : u ≠ w2 := fun h => hw2_not_G (h ▸ huG)
          simp [h1, h2, h3, h4]
    right_inv := fun {v} hv => by
      dsimp only [G2, GraphIso.deltaWyeGraph, addPendantGraph] at hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · simp [hw2_ne_wdw, hw_dw'_ne_w1.symm]
      · rcases List.mem_cons.mp hv' with rfl | hvG
        · simp
        · have h1 : v ≠ w_dw' := fun h => hw_dw'_not_G (h ▸ hvG)
          have h2 : v ≠ w1 := fun h => hw1 (h ▸ hvG)
          have h3 : v ≠ w_dw := fun h => hw_dw (h ▸ hvG)
          have h4 : v ≠ w2 := fun h => hw2_not_G (h ▸ hvG)
          simp [h1, h2, h3, h4]
    map_mem := fun {u} hu => by
      dsimp only [G1, G2, GraphIso.deltaWyeGraph, addPendantGraph] at hu ⊢
      rcases List.mem_cons.mp hu with rfl | hu'
      · simp
      · rcases List.mem_cons.mp hu' with rfl | huG
        · simp [hw_dw'_ne_w1.symm]
        · have h1 : u ≠ w_dw' := fun h => hw_dw'_not_G (h ▸ huG)
          have h2 : u ≠ w1 := fun h => hw1 (h ▸ huG)
          simp [h1, h2, huG]
    inv_mem := fun {v} hv => by
      dsimp only [G1, G2, GraphIso.deltaWyeGraph, addPendantGraph] at hv ⊢
      rcases List.mem_cons.mp hv with rfl | hv'
      · simp [hw2_ne_wdw]
      · rcases List.mem_cons.mp hv' with rfl | hvG
        · simp
        · have h3 : v ≠ w_dw := fun h => hw_dw (h ▸ hvG)
          have h4 : v ≠ w2 := fun h => hw2_not_G (h ▸ hvG)
          simp [h3, h4, hvG]
    map_adj := fun {u v} hu hv => by
      have htri_in_G : ∀ {q}, q ∈ [x, y, z] → q ∈ G.verts := by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      dsimp only [G1, G2, GraphIso.deltaWyeGraph, addPendantGraph] at hu hv ⊢
      by_cases hu_dw : u = w_dw' <;> by_cases hv_dw : v = w_dw'
      · subst hu_dw; subst hv_dw
        rw [if_pos rfl]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h1, _⟩)
          · exact False.elim (hw_dw'_not_G (htri_in_G h))
          · exact False.elim (hw_dw'_not_G (htri_in_G h))
          · rcases h1 with hG | ⟨h1, _⟩ | ⟨_, h2⟩
            · exact False.elim (hw_dw'_not_G (G.supported hG).1)
            · exact False.elim (hw_dw'_not_G (h1 ▸ hp))
            · exact False.elim (hw_dw'_not_G (h2 ▸ hp))
        · rintro ((⟨_, h⟩ | ⟨_, h⟩ | ⟨hG, _⟩) | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact False.elim (hw_dw (htri_in_G h))
          · exact False.elim (hw_dw (htri_in_G h))
          · exact False.elim (hw_dw (G.supported hG).1)
          · exact False.elim (hw_dw (h1 ▸ hp))
          · exact False.elim (hw2_ne_wdw.symm h1)
      · subst hu_dw
        have hv' : v ∈ w1 :: G.verts := (List.mem_cons.mp hv).resolve_left hv_dw
        by_cases hv_w1 : v = w1
        · subst hv_w1
          rw [if_pos rfl, if_neg hv_dw, if_pos rfl]
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h1, _⟩)
            · exact False.elim (h1_not_tri h)
            · exact False.elim (hv_dw h)
            · rcases h1 with hG | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact False.elim (hw_dw'_not_G (G.supported hG).1)
              · exact False.elim (hw_dw'_not_G (h1 ▸ hp))
              · exact False.elim (hw_dw'_ne_w1 h1)
          · rintro ((⟨_, h⟩ | ⟨h, _⟩ | ⟨hG, _⟩) | ⟨h1, _⟩ | ⟨h1, _⟩)
            · exact False.elim (hw2_not_G (htri_in_G h))
            · exact False.elim (hw2_ne_wdw h)
            · exact False.elim (hw_dw (G.supported hG).1)
            · exact False.elim (hw_dw (h1 ▸ hp))
            · exact False.elim (hw2_ne_wdw.symm h1)
        · have hvG : v ∈ G.verts := (List.mem_cons.mp hv').resolve_left hv_w1
          have hv3 : v ≠ w_dw := fun h => hw_dw (h ▸ hvG)
          have hv4 : v ≠ w2 := fun h => hw2_not_G (h ▸ hvG)
          rw [if_pos rfl, if_neg hv_dw, if_neg hv_w1]
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h1, _⟩)
            · exact Or.inl (Or.inl ⟨rfl, h⟩)
            · exact False.elim (hv_dw h)
            · rcases h1 with hG | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact False.elim (hw_dw'_not_G (G.supported hG).1)
              · exact False.elim (hw_dw'_not_G (h1 ▸ hp))
              · exact False.elim (hw_dw'_ne_w1 h1)
          · rintro ((⟨_, h⟩ | ⟨h, _⟩ | ⟨hG, _⟩) | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact Or.inl ⟨rfl, h⟩
            · exact False.elim (hv3 h)
            · exact False.elim (hw_dw (G.supported hG).1)
            · exact False.elim (hv4 h2)
            · exact False.elim (hw2_ne_wdw.symm h1)
      · subst hv_dw
        have hu' : u ∈ w1 :: G.verts := (List.mem_cons.mp hu).resolve_left hu_dw
        by_cases hu_w1 : u = w1
        · subst hu_w1
          rw [if_neg hu_dw, if_pos rfl, if_pos rfl]
          constructor
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h1, _⟩)
            · exact False.elim (hu_dw h)
            · exact False.elim (h1_not_tri h)
            · rcases h1 with hG | ⟨_, h2⟩ | ⟨_, h2⟩
              · exact False.elim (hw_dw'_not_G (G.supported hG).2)
              · exact False.elim (hw_dw'_ne_w1 h2)
              · exact False.elim (hw_dw'_not_G (h2 ▸ hp))
          · rintro ((⟨h, _⟩ | ⟨_, h⟩ | ⟨hG, _⟩) | ⟨_, h2⟩ | ⟨_, h2⟩)
            · exact False.elim (hw2_ne_wdw h)
            · exact False.elim (hw2_not_G (htri_in_G h))
            · exact False.elim (hw_dw (G.supported hG).2)
            · exact False.elim (hw2_ne_wdw.symm h2)
            · exact False.elim (hw_dw (h2 ▸ hp))
        · have huG : u ∈ G.verts := (List.mem_cons.mp hu').resolve_left hu_w1
          have hu3 : u ≠ w_dw := fun h => hw_dw (h ▸ huG)
          have hu4 : u ≠ w2 := fun h => hw2_not_G (h ▸ huG)
          rw [if_neg hu_dw, if_neg hu_w1, if_pos rfl]
          constructor
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h1, _⟩)
            · exact False.elim (hu_dw h)
            · exact Or.inl (Or.inr (Or.inl ⟨rfl, h⟩))
            · rcases h1 with hG | ⟨_, h2⟩ | ⟨_, h2⟩
              · exact False.elim (hw_dw'_not_G (G.supported hG).2)
              · exact False.elim (hw_dw'_ne_w1 h2)
              · exact False.elim (hw_dw'_not_G (h2 ▸ hp))
          · rintro ((⟨h, _⟩ | ⟨_, h⟩ | ⟨hG, _⟩) | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact False.elim (hu3 h)
            · exact Or.inr (Or.inl ⟨rfl, h⟩)
            · exact False.elim (hw_dw (G.supported hG).2)
            · exact False.elim (hw2_ne_wdw.symm h2)
            · exact False.elim (hu4 h1)
      · have hu' : u ∈ w1 :: G.verts := (List.mem_cons.mp hu).resolve_left hu_dw
        have hv' : v ∈ w1 :: G.verts := (List.mem_cons.mp hv).resolve_left hv_dw
        by_cases hu_w1 : u = w1 <;> by_cases hv_w1 : v = w1
        · subst hu_w1; subst hv_w1
          rw [if_neg hu_dw, if_pos rfl]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨hG | ⟨h1, _⟩ | ⟨_, h2⟩, _⟩)
            · exact False.elim (hu_dw h)
            · exact False.elim (hv_dw h)
            · exact False.elim (hw1 (G.supported hG).1)
            · exact False.elim (hw1 (h1 ▸ hp))
            · exact False.elim (hw1 (h2 ▸ hp))
          · rintro ((⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, _⟩) | ⟨h1, _⟩ | ⟨_, h2⟩)
            · exact False.elim (hw2_ne_wdw h)
            · exact False.elim (hw2_ne_wdw h)
            · exact False.elim (hw2_not_G (G.supported hG).1)
            · exact False.elim (hw2_not_G (h1 ▸ hp))
            · exact False.elim (hw2_not_G (h2 ▸ hp))
        · subst hu_w1
          have hvG : v ∈ G.verts := (List.mem_cons.mp hv').resolve_left hv_w1
          have hv3 : v ≠ w_dw := fun h => hw_dw (h ▸ hvG)
          have hv4 : v ≠ w2 := fun h => hw2_not_G (h ▸ hvG)
          rw [if_neg hu_dw, if_pos rfl, if_neg hv_dw, if_neg hv_w1]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨hG | ⟨_, h2⟩ | ⟨_, rfl⟩, _⟩)
            · exact False.elim (hu_dw h)
            · exact False.elim (hv_dw h)
            · exact False.elim (hw1 (G.supported hG).1)
            · exact False.elim (hv_w1 h2)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · rintro ((⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, _⟩) | ⟨_, h2⟩ | ⟨_, rfl⟩)
            · exact False.elim (hw2_ne_wdw h)
            · exact False.elim (hv3 h)
            · exact False.elim (hw2_not_G (G.supported hG).1)
            · exact False.elim (hv4 h2)
            · exact Or.inr (Or.inr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun h => h1_not_tri h.1⟩)
        · subst hv_w1
          have huG : u ∈ G.verts := (List.mem_cons.mp hu').resolve_left hu_w1
          have hu3 : u ≠ w_dw := fun h => hw_dw (h ▸ huG)
          have hu4 : u ≠ w2 := fun h => hw2_not_G (h ▸ huG)
          rw [if_neg hu_dw, if_neg hu_w1, if_neg hv_dw, if_pos rfl]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨hG | ⟨rfl, _⟩ | ⟨h1, _⟩, _⟩)
            · exact False.elim (hu_dw h)
            · exact False.elim (hv_dw h)
            · exact False.elim (hw1 (G.supported hG).2)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact False.elim (hu_w1 h1)
          · rintro ((⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, _⟩) | ⟨rfl, _⟩ | ⟨h1, _⟩)
            · exact False.elim (hu3 h)
            · exact False.elim (hw2_ne_wdw h)
            · exact False.elim (hw2_not_G (G.supported hG).2)
            · exact Or.inr (Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => h1_not_tri h.2⟩)
            · exact False.elim (hu4 h1)
        · have huG : u ∈ G.verts := (List.mem_cons.mp hu').resolve_left hu_w1
          have hvG : v ∈ G.verts := (List.mem_cons.mp hv').resolve_left hv_w1
          have hu3 : u ≠ w_dw := fun h => hw_dw (h ▸ huG)
          have hu4 : u ≠ w2 := fun h => hw2_not_G (h ▸ huG)
          have hv3 : v ≠ w_dw := fun h => hw_dw (h ▸ hvG)
          have hv4 : v ≠ w2 := fun h => hw2_not_G (h ▸ hvG)
          rw [if_neg hu_dw, if_neg hu_w1, if_neg hv_dw, if_neg hv_w1]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨hG | ⟨_, h2⟩ | ⟨h1, _⟩, hnt⟩)
            · exact False.elim (hu_dw h)
            · exact False.elim (hv_dw h)
            · exact Or.inl (Or.inr (Or.inr ⟨hG, hnt⟩))
            · exact False.elim (hv_w1 h2)
            · exact False.elim (hu_w1 h1)
          · rintro ((⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, hnt⟩) | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact False.elim (hu3 h)
            · exact False.elim (hv3 h)
            · exact Or.inr (Or.inr ⟨Or.inl hG, hnt⟩)
            · exact False.elim (hv4 h2)
            · exact False.elim (hu4 h1) }

/-- **Congruence of `Safe4TermEquiv` under `applyOp` (Single Step):**
Every completely-safe 4-terminal step commutes with `Op 1`, `Op 2`, and `Op 3`. -/
theorem safe4TermStep_applyOp {H₁ H₂ : FourTermGraph}
    (hs : Safe4TermStep H₁ H₂) (op : Op) :
    Safe4TermEquiv (applyOp H₁ op) (applyOp H₂ op) := by
  cases hs with
  | iso e hu1 hv1 ha hb =>
    exact ReflTransGen.single (iso_applyOp e hu1 hv1 ha hb op)
  | isolated v hv hnt hN =>
    let H := H₁
    cases op with
    | whitePinch =>
      have hN' := hasExactNeighbors_addEdge_of_ne H.ha H.hb H.hab hnt.2.2.1 hnt.2.2.2 hN
      exact ReflTransGen.head (Safe4TermStep.isolated (applyOp H .whitePinch) v hv hnt hN')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deleteVertex_addEdge H.ha H.hb H.hab hnt.2.2.1 hnt.2.2.2) rfl rfl rfl rfl))
    | blackPinchA =>
      let w1 := freshNat H.G.verts
      have hw1 : w1 ∉ H.G.verts := freshNat_not_mem H.G.verts
      have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
      have hN' := hasExactNeighbors_addPendant_of_ne H.ha hw1 hnt.2.2.1 hvw1 hN
      have hnt' : IsNonTerm (applyOp H .blackPinchA) v := ⟨hnt.1, hnt.2.1, hvw1, hnt.2.2.2⟩
      exact ReflTransGen.head (Safe4TermStep.isolated (applyOp H .blackPinchA) v (List.mem_cons_of_mem w1 hv) hnt' hN')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deleteVertex_addPendant hv H.ha hw1 hnt.2.2.1 (freshNat_not_mem _))
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.u1 ≠ w1 := fun h => hw1 (h ▸ H.hu1); simp [this]; rfl)
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.v1 ≠ w1 := fun h => hw1 (h ▸ H.hv1); simp [this]; rfl)
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]; simp [w1])
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.b ≠ w1 := fun h => hw1 (h ▸ H.hb); simp [this]; rfl)))
    | blackPinchB =>
      let w1 := freshNat H.G.verts
      have hw1 : w1 ∉ H.G.verts := freshNat_not_mem H.G.verts
      have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
      have hN' := hasExactNeighbors_addPendant_of_ne H.hb hw1 hnt.2.2.2 hvw1 hN
      have hnt' : IsNonTerm (applyOp H .blackPinchB) v := ⟨hnt.1, hnt.2.1, hnt.2.2.1, hvw1⟩
      exact ReflTransGen.head (Safe4TermStep.isolated (applyOp H .blackPinchB) v (List.mem_cons_of_mem w1 hv) hnt' hN')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deleteVertex_addPendant hv H.hb hw1 hnt.2.2.2 (freshNat_not_mem _))
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.u1 ≠ w1 := fun h => hw1 (h ▸ H.hu1); simp [this]; rfl)
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.v1 ≠ w1 := fun h => hw1 (h ▸ H.hv1); simp [this]; rfl)
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.a ≠ w1 := fun h => hw1 (h ▸ H.ha); simp [this]; rfl)
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]; simp [w1])))
  | deadEnd v x hv hnt hN =>
    let H := H₁
    cases op with
    | whitePinch =>
      have hN' := hasExactNeighbors_addEdge_of_ne H.ha H.hb H.hab hnt.2.2.1 hnt.2.2.2 hN
      exact ReflTransGen.head (Safe4TermStep.deadEnd (applyOp H .whitePinch) v x hv hnt hN')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deleteVertex_addEdge H.ha H.hb H.hab hnt.2.2.1 hnt.2.2.2) rfl rfl rfl rfl))
    | blackPinchA =>
      let w1 := freshNat H.G.verts
      have hw1 : w1 ∉ H.G.verts := freshNat_not_mem H.G.verts
      have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
      have hN' := hasExactNeighbors_addPendant_of_ne H.ha hw1 hnt.2.2.1 hvw1 hN
      have hnt' : IsNonTerm (applyOp H .blackPinchA) v := ⟨hnt.1, hnt.2.1, hvw1, hnt.2.2.2⟩
      exact ReflTransGen.head (Safe4TermStep.deadEnd (applyOp H .blackPinchA) v x (List.mem_cons_of_mem w1 hv) hnt' hN')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deleteVertex_addPendant hv H.ha hw1 hnt.2.2.1 (freshNat_not_mem _))
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.u1 ≠ w1 := fun h => hw1 (h ▸ H.hu1); simp [this]; rfl)
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.v1 ≠ w1 := fun h => hw1 (h ▸ H.hv1); simp [this]; rfl)
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]; simp [w1])
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.b ≠ w1 := fun h => hw1 (h ▸ H.hb); simp [this]; rfl)))
    | blackPinchB =>
      let w1 := freshNat H.G.verts
      have hw1 : w1 ∉ H.G.verts := freshNat_not_mem H.G.verts
      have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
      have hN' := hasExactNeighbors_addPendant_of_ne H.hb hw1 hnt.2.2.2 hvw1 hN
      have hnt' : IsNonTerm (applyOp H .blackPinchB) v := ⟨hnt.1, hnt.2.1, hnt.2.2.1, hvw1⟩
      exact ReflTransGen.head (Safe4TermStep.deadEnd (applyOp H .blackPinchB) v x (List.mem_cons_of_mem w1 hv) hnt' hN')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deleteVertex_addPendant hv H.hb hw1 hnt.2.2.2 (freshNat_not_mem _))
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.u1 ≠ w1 := fun h => hw1 (h ▸ H.hu1); simp [this]; rfl)
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.v1 ≠ w1 := fun h => hw1 (h ▸ H.hv1); simp [this]; rfl)
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.a ≠ w1 := fun h => hw1 (h ▸ H.ha); simp [this]; rfl)
          (by dsimp [iso_deleteVertex_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]; simp [w1])))
  | series v x y hv hnt hxy hN =>
    let H := H₁
    cases op with
    | whitePinch =>
      have hN' := hasExactNeighbors_addEdge_of_ne H.ha H.hb H.hab hnt.2.2.1 hnt.2.2.2 hN
      exact ReflTransGen.head (Safe4TermStep.series (applyOp H .whitePinch) v x y hv hnt hxy hN')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deleteVertexAndConnect_addEdge H.ha H.hb H.hab hnt.2.2.1 hnt.2.2.2
            (hasExactNeighbors_subset_erase hN)) rfl rfl rfl rfl))
    | blackPinchA =>
      let w1 := freshNat H.G.verts
      have hw1 : w1 ∉ H.G.verts := freshNat_not_mem H.G.verts
      have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
      have hN' := hasExactNeighbors_addPendant_of_ne H.ha hw1 hnt.2.2.1 hvw1 hN
      have hnt' : IsNonTerm (applyOp H .blackPinchA) v := ⟨hnt.1, hnt.2.1, hvw1, hnt.2.2.2⟩
      exact ReflTransGen.head (Safe4TermStep.series (applyOp H .blackPinchA) v x y (List.mem_cons_of_mem w1 hv) hnt' hxy hN')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deleteVertexAndConnect_addPendant hv H.ha hw1 hnt.2.2.1
            (hasExactNeighbors_subset_erase hN) (hasExactNeighbors_subset_erase hN') (freshNat_not_mem _))
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.u1 ≠ w1 := fun h => hw1 (h ▸ H.hu1); simp [this]; rfl)
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.v1 ≠ w1 := fun h => hw1 (h ▸ H.hv1); simp [this]; rfl)
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]; simp [w1])
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.b ≠ w1 := fun h => hw1 (h ▸ H.hb); simp [this]; rfl)))
    | blackPinchB =>
      let w1 := freshNat H.G.verts
      have hw1 : w1 ∉ H.G.verts := freshNat_not_mem H.G.verts
      have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
      have hN' := hasExactNeighbors_addPendant_of_ne H.hb hw1 hnt.2.2.2 hvw1 hN
      have hnt' : IsNonTerm (applyOp H .blackPinchB) v := ⟨hnt.1, hnt.2.1, hnt.2.2.1, hvw1⟩
      exact ReflTransGen.head (Safe4TermStep.series (applyOp H .blackPinchB) v x y (List.mem_cons_of_mem w1 hv) hnt' hxy hN')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deleteVertexAndConnect_addPendant hv H.hb hw1 hnt.2.2.2
            (hasExactNeighbors_subset_erase hN) (hasExactNeighbors_subset_erase hN') (freshNat_not_mem _))
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.u1 ≠ w1 := fun h => hw1 (h ▸ H.hu1); simp [this]; rfl)
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.v1 ≠ w1 := fun h => hw1 (h ▸ H.hv1); simp [this]; rfl)
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.a ≠ w1 := fun h => hw1 (h ▸ H.ha); simp [this]; rfl)
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]; simp [w1])))
  | wyeDelta v x y z hv hnt hxy hyz hzx hN =>
    let H := H₁
    cases op with
    | whitePinch =>
      have hN' := hasExactNeighbors_addEdge_of_ne H.ha H.hb H.hab hnt.2.2.1 hnt.2.2.2 hN
      exact ReflTransGen.head (Safe4TermStep.wyeDelta (applyOp H .whitePinch) v x y z hv hnt hxy hyz hzx hN')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deleteVertexAndConnect_addEdge H.ha H.hb H.hab hnt.2.2.1 hnt.2.2.2
            (hasExactNeighbors_subset_erase hN)) rfl rfl rfl rfl))
    | blackPinchA =>
      let w1 := freshNat H.G.verts
      have hw1 : w1 ∉ H.G.verts := freshNat_not_mem H.G.verts
      have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
      have hN' := hasExactNeighbors_addPendant_of_ne H.ha hw1 hnt.2.2.1 hvw1 hN
      have hnt' : IsNonTerm (applyOp H .blackPinchA) v := ⟨hnt.1, hnt.2.1, hvw1, hnt.2.2.2⟩
      exact ReflTransGen.head (Safe4TermStep.wyeDelta (applyOp H .blackPinchA) v x y z (List.mem_cons_of_mem w1 hv) hnt' hxy hyz hzx hN')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deleteVertexAndConnect_addPendant hv H.ha hw1 hnt.2.2.1
            (hasExactNeighbors_subset_erase hN) (hasExactNeighbors_subset_erase hN') (freshNat_not_mem _))
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.u1 ≠ w1 := fun h => hw1 (h ▸ H.hu1); simp [this]; rfl)
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.v1 ≠ w1 := fun h => hw1 (h ▸ H.hv1); simp [this]; rfl)
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]; simp [w1])
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.b ≠ w1 := fun h => hw1 (h ▸ H.hb); simp [this]; rfl)))
    | blackPinchB =>
      let w1 := freshNat H.G.verts
      have hw1 : w1 ∉ H.G.verts := freshNat_not_mem H.G.verts
      have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
      have hN' := hasExactNeighbors_addPendant_of_ne H.hb hw1 hnt.2.2.2 hvw1 hN
      have hnt' : IsNonTerm (applyOp H .blackPinchB) v := ⟨hnt.1, hnt.2.1, hnt.2.2.1, hvw1⟩
      exact ReflTransGen.head (Safe4TermStep.wyeDelta (applyOp H .blackPinchB) v x y z (List.mem_cons_of_mem w1 hv) hnt' hxy hyz hzx hN')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deleteVertexAndConnect_addPendant hv H.hb hw1 hnt.2.2.2
            (hasExactNeighbors_subset_erase hN) (hasExactNeighbors_subset_erase hN') (freshNat_not_mem _))
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.u1 ≠ w1 := fun h => hw1 (h ▸ H.hu1); simp [this]; rfl)
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.v1 ≠ w1 := fun h => hw1 (h ▸ H.hv1); simp [this]; rfl)
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]
              have : H.a ≠ w1 := fun h => hw1 (h ▸ H.ha); simp [this]; rfl)
          (by dsimp [iso_deleteVertexAndConnect_addPendant, iso_pendant_swap, iso_addPendant_of_iso, GraphIso.trans, GraphIso.ofSameVerts, applyOp]; simp [w1])))
  | deltaWye w x y z hw hx hy hz hxy hyz hzx hsafe =>
    let H := H₁
    cases op with
    | whitePinch =>
      exact ReflTransGen.head
        (Safe4TermStep.deltaWye (applyOp H .whitePinch) w x y z hw hx hy hz
          (Or.inl hxy) (Or.inl hyz) (Or.inl hzx) hsafe)
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deltaWye_addEdge H.ha H.hb H.hab hw hx hy hz hsafe.2) rfl rfl rfl rfl))
    | blackPinchA =>
      have hw1 : freshNat H.G.verts ∉ H.G.verts := freshNat_not_mem H.G.verts
      have hw_dw' : freshNat (applyOp H .blackPinchA).G.verts ∉ (applyOp H .blackPinchA).G.verts :=
        freshNat_not_mem _
      have hsafe' : IsSafeTriangle (applyOp H .blackPinchA) x y z := by
        dsimp only [IsSafeTriangle, applyOp]
        constructor
        · rintro ⟨htop, hbot⟩
          apply hsafe.1 ⟨htop, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hbot ⊢
          rcases hbot with (h | h) | (h | h) | (h | h)
          · exact False.elim (hw1 (h ▸ hx))
          · exact Or.inl (Or.inr h)
          · exact False.elim (hw1 (h ▸ hy))
          · exact Or.inr (Or.inl (Or.inr h))
          · exact False.elim (hw1 (h ▸ hz))
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro ⟨hw1_tri, _⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1_tri
          rcases hw1_tri with h | h | h
          · exact hw1 (h ▸ hx)
          · exact hw1 (h ▸ hy)
          · exact hw1 (h ▸ hz)
      have hw_dw'_ne_w1 : freshNat (applyOp H .blackPinchA).G.verts ≠ freshNat H.G.verts :=
        fun h => hw_dw' (by rw [h]; dsimp [applyOp, addPendantGraph]; simp)
      have hw_dw'_not_H : freshNat (applyOp H .blackPinchA).G.verts ∉ H.G.verts :=
        fun h => hw_dw' (List.mem_cons_of_mem _ h)
      exact ReflTransGen.head
        (Safe4TermStep.deltaWye (applyOp H .blackPinchA) (freshNat (applyOp H .blackPinchA).G.verts)
          x y z hw_dw' (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)
          (List.mem_cons_of_mem _ hz) (Or.inl hxy) (Or.inl hyz) (Or.inl hzx) hsafe')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deltaWye_addPendant H.ha hw1 hw hw_dw' hx hy hz (freshNat_not_mem _))
          (by dsimp [iso_deltaWye_addPendant, applyOp]
              have h1 : H.u1 ≠ freshNat (addPendantGraph H.G H.a (freshNat H.G.verts) H.ha hw1).verts :=
                fun h => hw_dw'_not_H (h ▸ H.hu1)
              have h2 : H.u1 ≠ freshNat H.G.verts := fun h => hw1 (h ▸ H.hu1)
              simp [h1, h2]; rfl)
          (by dsimp [iso_deltaWye_addPendant, applyOp]
              have h1 : H.v1 ≠ freshNat (addPendantGraph H.G H.a (freshNat H.G.verts) H.ha hw1).verts :=
                fun h => hw_dw'_not_H (h ▸ H.hv1)
              have h2 : H.v1 ≠ freshNat H.G.verts := fun h => hw1 (h ▸ H.hv1)
              simp [h1, h2]; rfl)
          (by dsimp [iso_deltaWye_addPendant, applyOp]
              have hne : freshNat H.G.verts ≠ freshNat (addPendantGraph H.G H.a (freshNat H.G.verts) H.ha hw1).verts :=
                hw_dw'_ne_w1.symm
              simp [hne]; rfl)
          (by dsimp [iso_deltaWye_addPendant, applyOp]
              have h1 : H.b ≠ freshNat (addPendantGraph H.G H.a (freshNat H.G.verts) H.ha hw1).verts :=
                fun h => hw_dw'_not_H (h ▸ H.hb)
              have h2 : H.b ≠ freshNat H.G.verts := fun h => hw1 (h ▸ H.hb)
              simp [h1, h2]; rfl)))
    | blackPinchB =>
      have hw1 : freshNat H.G.verts ∉ H.G.verts := freshNat_not_mem H.G.verts
      have hw_dw' : freshNat (applyOp H .blackPinchB).G.verts ∉ (applyOp H .blackPinchB).G.verts :=
        freshNat_not_mem _
      have hsafe' : IsSafeTriangle (applyOp H .blackPinchB) x y z := by
        dsimp only [IsSafeTriangle, applyOp]
        constructor
        · rintro ⟨htop, hbot⟩
          apply hsafe.1 ⟨htop, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hbot ⊢
          rcases hbot with (h | h) | (h | h) | (h | h)
          · exact Or.inl (Or.inl h)
          · exact False.elim (hw1 (h ▸ hx))
          · exact Or.inr (Or.inl (Or.inl h))
          · exact False.elim (hw1 (h ▸ hy))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact False.elim (hw1 (h ▸ hz))
        · rintro ⟨_, hw1_tri⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1_tri
          rcases hw1_tri with h | h | h
          · exact hw1 (h ▸ hx)
          · exact hw1 (h ▸ hy)
          · exact hw1 (h ▸ hz)
      have hw_dw'_ne_w1 : freshNat (applyOp H .blackPinchB).G.verts ≠ freshNat H.G.verts :=
        fun h => hw_dw' (by rw [h]; dsimp [applyOp, addPendantGraph]; simp)
      have hw_dw'_not_H : freshNat (applyOp H .blackPinchB).G.verts ∉ H.G.verts :=
        fun h => hw_dw' (List.mem_cons_of_mem _ h)
      exact ReflTransGen.head
        (Safe4TermStep.deltaWye (applyOp H .blackPinchB) (freshNat (applyOp H .blackPinchB).G.verts)
          x y z hw_dw' (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)
          (List.mem_cons_of_mem _ hz) (Or.inl hxy) (Or.inl hyz) (Or.inl hzx) hsafe')
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_deltaWye_addPendant H.hb hw1 hw hw_dw' hx hy hz (freshNat_not_mem _))
          (by dsimp [iso_deltaWye_addPendant, applyOp]
              have h1 : H.u1 ≠ freshNat (addPendantGraph H.G H.b (freshNat H.G.verts) H.hb hw1).verts :=
                fun h => hw_dw'_not_H (h ▸ H.hu1)
              have h2 : H.u1 ≠ freshNat H.G.verts := fun h => hw1 (h ▸ H.hu1)
              simp [h1, h2]; rfl)
          (by dsimp [iso_deltaWye_addPendant, applyOp]
              have h1 : H.v1 ≠ freshNat (addPendantGraph H.G H.b (freshNat H.G.verts) H.hb hw1).verts :=
                fun h => hw_dw'_not_H (h ▸ H.hv1)
              have h2 : H.v1 ≠ freshNat H.G.verts := fun h => hw1 (h ▸ H.hv1)
              simp [h1, h2]; rfl)
          (by dsimp [iso_deltaWye_addPendant, applyOp]
              have h1 : H.a ≠ freshNat (addPendantGraph H.G H.b (freshNat H.G.verts) H.hb hw1).verts :=
                fun h => hw_dw'_not_H (h ▸ H.ha)
              have h2 : H.a ≠ freshNat H.G.verts := fun h => hw1 (h ▸ H.ha)
              simp [h1, h2]; rfl)
          (by dsimp [iso_deltaWye_addPendant, applyOp]
              have hne : freshNat H.G.verts ≠ freshNat (addPendantGraph H.G H.b (freshNat H.G.verts) H.hb hw1).verts :=
                hw_dw'_ne_w1.symm
              simp [hne]; rfl)))

/-- **Congruence of `Safe4TermEquiv` under `applyOp` (Multi-Step).** -/
theorem safe4TermEquiv_applyOp {H₁ H₂ : FourTermGraph}
    (heq : Safe4TermEquiv H₁ H₂) (op : Op) :
    Safe4TermEquiv (applyOp H₁ op) (applyOp H₂ op) := by
  induction heq with
  | refl => exact .refl
  | head hs _ ih => exact (safe4TermStep_applyOp hs op).trans ih

/-! ### Section 4: Toroidal Gluing `glueTorus` & Gluing Soundness -/

/-- Layer vertex `side ∈ {false, true}` at layer `0 ≤ r ≤ k` in `gluePos H k swap` (`k ≥ 1`). -/
def layerVert (H : FourTermGraph) (k : Nat) (swap : Bool) (r : Nat) (side : Bool) : Nat :=
  if r = 0 then (if side then H.v1 else H.u1)
  else if r = k then (if swap then (if side then H.a else H.b) else (if side then H.b else H.a))
  else freshNat H.G.verts + 2 * (r - 1) + (if side then 1 else 0)

/-- The $H_{\text{bot}}(k)$ edges ($K_{2,2}$ between consecutive layers `r` and `r+1`) for `k ≥ 1`. -/
def hbotAdj (H : FourTermGraph) (k : Nat) (swap : Bool) (x y : Nat) : Prop :=
  x ≠ y ∧
  ∃ r, r < k ∧ ∃ s1 s2 : Bool,
    (x = layerVert H k swap r s1 ∧ y = layerVert H k swap (r + 1) s2) ∨
    (y = layerVert H k swap r s1 ∧ x = layerVert H k swap (r + 1) s2)

private theorem layerVert_mem_gluePos (H : FourTermGraph) (k : Nat) (swap : Bool)
    (r : Nat) (hr : r ≤ k) (side : Bool) :
    layerVert H k swap r side ∈ H.G.verts ++ (List.range (2 * (k - 1))).map (· + freshNat H.G.verts) := by
  dsimp only [layerVert]
  by_cases h0 : r = 0
  · rw [if_pos h0]
    cases side
    · exact List.mem_append_left _ H.hu1
    · exact List.mem_append_left _ H.hv1
  · rw [if_neg h0]
    by_cases hk : r = k
    · rw [if_pos hk]
      cases swap <;> cases side
      · exact List.mem_append_left _ H.ha
      · exact List.mem_append_left _ H.hb
      · exact List.mem_append_left _ H.hb
      · exact List.mem_append_left _ H.ha
    · rw [if_neg hk]
      apply List.mem_append_right
      rw [List.mem_map]
      refine ⟨2 * (r - 1) + (if side then 1 else 0), List.mem_range.mpr ?_, ?_⟩
      · cases side <;> simp <;> omega
      · omega

private theorem gluePos_nodup (H : FourTermGraph) (k : Nat) :
    (H.G.verts ++ (List.range (2 * (k - 1))).map (· + freshNat H.G.verts)).Nodup := by
  rw [List.nodup_append]
  refine ⟨H.G.nodup, ?_, ?_⟩
  · -- map (· + c) on List.range is Nodup
    have hmap_nd : ∀ (l : List Nat) (c : Nat), l.Nodup → (l.map (· + c)).Nodup := by
      intro l c
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd
        have h1 := List.nodup_cons.mp hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih h1.2⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
        have : b = a := by omega
        exact h1.1 (this ▸ hb)
    exact hmap_nd _ _ List.nodup_range
  · intro a ha b hb heq
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    have hlt := lt_freshNat_of_mem ha
    omega

/-- Gluing `H` to the $k$-layer bottom collar $H_{\text{bot}}(k)$ for $k \ge 1$. -/
def gluePos (H : FourTermGraph) (k : Nat) (swap : Bool) : ActiveGraph Nat where
  verts := H.G.verts ++ (List.range (2 * (k - 1))).map (· + freshNat H.G.verts)
  nodup := gluePos_nodup H k
  adj x y := H.G.adj x y ∨ hbotAdj H k swap x y
  symm h := by
    rcases h with hG | ⟨hne, r, hr, s1, s2, h1 | h2⟩
    · exact Or.inl (H.G.symm hG)
    · exact Or.inr ⟨hne.symm, r, hr, s1, s2, Or.inr h1⟩
    · exact Or.inr ⟨hne.symm, r, hr, s1, s2, Or.inl h2⟩
  loopless x h := by
    rcases h with hG | ⟨hne, _⟩
    · exact H.G.loopless x hG
    · exact hne rfl
  supported h := by
    rcases h with hG | ⟨_, r, hr, s1, s2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have ⟨hx, hy⟩ := H.G.supported hG
      exact ⟨List.mem_append_left _ hx, List.mem_append_left _ hy⟩
    · exact ⟨layerVert_mem_gluePos H k swap r (by omega) s1,
             layerVert_mem_gluePos H k swap (r + 1) (by omega) s2⟩
    · exact ⟨layerVert_mem_gluePos H k swap (r + 1) (by omega) s2,
             layerVert_mem_gluePos H k swap r (by omega) s1⟩

/-- Quotient representative for $k = 0$ gluing identifying `u1 ≡ targetA` and `v1 ≡ targetB`. -/
def glueZeroRep (u1 v1 a b : Nat) (swap : Bool) (x : Nat) : Nat :=
  let ta := if swap then b else a
  let tb := if swap then a else b
  let f1 z := if z = ta then u1 else z
  if f1 x = f1 tb then f1 v1 else f1 x

private def dedupList : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

private theorem mem_dedupList {l : List Nat} {x : Nat} : x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a t ih =>
    dsimp only [dedupList]
    by_cases h : a ∈ t
    · rw [if_pos h, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | ht); exact h; exact ht
    · rw [if_neg h, List.mem_cons, ih, List.mem_cons]

private theorem dedupList_nodup (l : List Nat) : (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    dsimp only [dedupList]
    by_cases h : a ∈ t
    · rw [if_pos h]; exact ih
    · rw [if_neg h]; exact List.nodup_cons.mpr ⟨fun hm => h (mem_dedupList.mp hm), ih⟩

/-- Gluing `H` at $k = 0$ (identifying `u1 ≡ targetA`, `v1 ≡ targetB` with no extra layers). -/
def glueZero (H : FourTermGraph) (swap : Bool) : ActiveGraph Nat where
  verts := dedupList (H.G.verts.map (glueZeroRep H.u1 H.v1 H.a H.b swap))
  nodup := dedupList_nodup _
  adj x y :=
    x ≠ y ∧
    ∃ p q, H.G.adj p q ∧
      glueZeroRep H.u1 H.v1 H.a H.b swap p = x ∧
      glueZeroRep H.u1 H.v1 H.a H.b swap q = y
  symm := fun ⟨hne, p, q, hadj, hp, hq⟩ => ⟨hne.symm, q, p, H.G.symm hadj, hq, hp⟩
  loopless _ := fun ⟨hne, _⟩ => hne rfl
  supported := fun ⟨_, p, q, hadj, hp, hq⟩ => by
    have ⟨hpG, hqG⟩ := H.G.supported hadj
    rw [mem_dedupList, mem_dedupList, List.mem_map, List.mem_map]
    exact ⟨⟨p, hpG, hp⟩, ⟨q, hqG, hq⟩⟩

/-- The toroidal graph obtained by gluing 4-terminal top collar `H` to $H_{\text{bot}}(k)$
with bottom orientation `swap`. -/
def glueTorus (H : FourTermGraph) (k : Nat) (swap : Bool) : ActiveGraph Nat :=
  if k = 0 then glueZero H swap else gluePos H k swap

/-! #### Gluing Soundness for $k \ge 1$ -/

private theorem nonTerm_ne_layerVert {H : FourTermGraph} {v : Nat}
    (hv : v ∈ H.G.verts) (hnt : IsNonTerm H v) (k : Nat) (swap : Bool) (r : Nat) (side : Bool) :
    v ≠ layerVert H k swap r side := by
  dsimp only [layerVert]
  by_cases h0 : r = 0
  · rw [if_pos h0]
    cases side
    · exact hnt.1
    · exact hnt.2.1
  · rw [if_neg h0]
    by_cases hk : r = k
    · rw [if_pos hk]
      cases swap <;> cases side
      · exact hnt.2.2.1
      · exact hnt.2.2.2
      · exact hnt.2.2.2
      · exact hnt.2.2.1
    · rw [if_neg hk]
      have hlt := lt_freshNat_of_mem hv
      omega

private theorem nonTerm_not_hbotAdj {H : FourTermGraph} {v : Nat}
    (hv : v ∈ H.G.verts) (hnt : IsNonTerm H v) (k : Nat) (swap : Bool) (u : Nat) :
    ¬ hbotAdj H k swap v u := by
  rintro ⟨_, r, _, s1, s2, ⟨h1, _⟩ | ⟨_, h2⟩⟩
  · exact nonTerm_ne_layerVert hv hnt k swap r s1 h1
  · exact nonTerm_ne_layerVert hv hnt k swap (r + 1) s2 h2

private theorem safeTriangle_not_hbotAdj {H : FourTermGraph} {x y z p q : Nat}
    (hsafe : IsSafeTriangle H x y z)
    (hx : x ∈ H.G.verts) (hy : y ∈ H.G.verts) (hz : z ∈ H.G.verts)
    (hp : p ∈ [x, y, z]) (hq : q ∈ [x, y, z]) (k : Nat) (swap : Bool) :
    ¬ hbotAdj H k swap p q := by
  have hpG : p ∈ H.G.verts := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hqG : q ∈ H.G.verts := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  rintro ⟨_, r, hr, s1, s2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · -- p = layerVert r s1, q = layerVert (r+1) s2
    have hr0 : r = 0 := Classical.byContradiction fun hne0 => by
      have hne_k : r ≠ k := by omega
      dsimp only [layerVert] at h1
      rw [if_neg hne0, if_neg hne_k] at h1
      have hlt := lt_freshNat_of_mem hpG
      omega
    have hr1k : r + 1 = k := Classical.byContradiction fun hne_k => by
      dsimp only [layerVert] at h2
      rw [if_neg (by omega), if_neg hne_k] at h2
      have hlt := lt_freshNat_of_mem hqG
      omega
    dsimp only [layerVert] at h1 h2
    rw [if_pos hr0] at h1
    rw [if_neg (by omega), if_pos hr1k] at h2
    have hp_top : p ∈ [H.u1, H.v1] := by cases s1 <;> simp [h1]
    have hq_bot : q ∈ [H.a, H.b] := by cases swap <;> cases s2 <;> simp [h2]
    apply hsafe.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    constructor
    · rcases hp with rfl | rfl | rfl
      · exact Or.inl hp_top
      · exact Or.inr (Or.inl hp_top)
      · exact Or.inr (Or.inr hp_top)
    · rcases hq with rfl | rfl | rfl
      · exact Or.inl hq_bot
      · exact Or.inr (Or.inl hq_bot)
      · exact Or.inr (Or.inr hq_bot)
  · -- q = layerVert r s1, p = layerVert (r+1) s2
    have hr0 : r = 0 := Classical.byContradiction fun hne0 => by
      have hne_k : r ≠ k := by omega
      dsimp only [layerVert] at h1
      rw [if_neg hne0, if_neg hne_k] at h1
      have hlt := lt_freshNat_of_mem hqG
      omega
    have hr1k : r + 1 = k := Classical.byContradiction fun hne_k => by
      dsimp only [layerVert] at h2
      rw [if_neg (by omega), if_neg hne_k] at h2
      have hlt := lt_freshNat_of_mem hpG
      omega
    dsimp only [layerVert] at h1 h2
    rw [if_pos hr0] at h1
    rw [if_neg (by omega), if_pos hr1k] at h2
    have hq_top : q ∈ [H.u1, H.v1] := by cases s1 <;> simp [h1]
    have hp_bot : p ∈ [H.a, H.b] := by cases swap <;> cases s2 <;> simp [h2]
    apply hsafe.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    constructor
    · rcases hq with rfl | rfl | rfl
      · exact Or.inl hq_top
      · exact Or.inr (Or.inl hq_top)
      · exact Or.inr (Or.inr hq_top)
    · rcases hp with rfl | rfl | rfl
      · exact Or.inl hp_bot
      · exact Or.inr (Or.inl hp_bot)
      · exact Or.inr (Or.inr hp_bot)

/-- Helper: extend any terminal-preserving `GraphIso H₁.G H₂.G` to `GraphIso (gluePos H₁ k swap) (gluePos H₂ k swap)`. -/
private def iso_gluePos {H₁ H₂ : FourTermGraph} (e : GraphIso H₁.G H₂.G)
    (hu1 : e.toFun H₁.u1 = H₂.u1) (hv1 : e.toFun H₁.v1 = H₂.v1)
    (ha : e.toFun H₁.a = H₂.a) (hb : e.toFun H₁.b = H₂.b)
    (k : Nat) (swap : Bool) :
    GraphIso (gluePos H₁ k swap) (gluePos H₂ k swap) :=
  let b1 := freshNat H₁.G.verts
  let b2 := freshNat H₂.G.verts
  let toF (x : Nat) : Nat := if x < b1 then e.toFun x else x - b1 + b2
  let invF (y : Nat) : Nat := if y < b2 then e.invFun y else y - b2 + b1
  have hlayer : ∀ (r : Nat) (hr : r ≤ k) (s : Bool),
      toF (layerVert H₁ k swap r s) = layerVert H₂ k swap r s := by
    intro r hr s
    dsimp only [toF, layerVert]
    by_cases h0 : r = 0
    · rw [if_pos h0, if_pos h0]
      cases s
      · have hlt : H₁.u1 < b1 := lt_freshNat_of_mem H₁.hu1
        simp [hlt, hu1]
      · have hlt : H₁.v1 < b1 := lt_freshNat_of_mem H₁.hv1
        simp [hlt, hv1]
    · rw [if_neg h0, if_neg h0]
      by_cases hk : r = k
      · rw [if_pos hk, if_pos hk]
        cases swap <;> cases s
        · have hlt : H₁.a < b1 := lt_freshNat_of_mem H₁.ha; simp [hlt, ha]
        · have hlt : H₁.b < b1 := lt_freshNat_of_mem H₁.hb; simp [hlt, hb]
        · have hlt : H₁.b < b1 := lt_freshNat_of_mem H₁.hb; simp [hlt, hb]
        · have hlt : H₁.a < b1 := lt_freshNat_of_mem H₁.ha; simp [hlt, ha]
      · rw [if_neg hk, if_neg hk]
        have hge : ¬ (b1 + 2 * (r - 1) + (if s then 1 else 0) < b1) := by omega
        rw [if_neg hge]
        omega
  have htoF_inj : ∀ {x y : Nat}, x ∈ (gluePos H₁ k swap).verts → y ∈ (gluePos H₁ k swap).verts →
      toF x = toF y → x = y := by
    intro x y hx hy heq
    dsimp only [gluePos] at hx hy
    rcases List.mem_append.mp hx with hx1 | hx2 <;> rcases List.mem_append.mp hy with hy1 | hy2
    · have h1 : x < b1 := lt_freshNat_of_mem hx1
      have h2 : y < b1 := lt_freshNat_of_mem hy1
      dsimp only [toF] at heq; rw [if_pos h1, if_pos h2] at heq
      exact e.toFun_inj hx1 hy1 heq
    · rcases List.mem_map.mp hy2 with ⟨i, _, rfl⟩
      have h1 : x < b1 := lt_freshNat_of_mem hx1
      have h2 : ¬ (i + b1 < b1) := by omega
      dsimp only [toF] at heq; rw [if_pos h1, if_neg h2] at heq
      have hlt2 : e.toFun x < b2 := lt_freshNat_of_mem (e.map_mem hx1)
      omega
    · rcases List.mem_map.mp hx2 with ⟨i, _, rfl⟩
      have h1 : ¬ (i + b1 < b1) := by omega
      have h2 : y < b1 := lt_freshNat_of_mem hy1
      dsimp only [toF] at heq; rw [if_neg h1, if_pos h2] at heq
      have hlt2 : e.toFun y < b2 := lt_freshNat_of_mem (e.map_mem hy1)
      omega
    · rcases List.mem_map.mp hx2 with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hy2 with ⟨j, _, rfl⟩
      have h1 : ¬ (i + b1 < b1) := by omega
      have h2 : ¬ (j + b1 < b1) := by omega
      dsimp only [toF] at heq; rw [if_neg h1, if_neg h2] at heq
      omega
  { toFun := toF
    invFun := invF
    left_inv := fun {x} hx => by
      dsimp only [gluePos] at hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · have h1 : x < b1 := lt_freshNat_of_mem hx1
        have h2 : e.toFun x < b2 := lt_freshNat_of_mem (e.map_mem hx1)
        dsimp only [toF, invF]; rw [if_pos h1, if_pos h2]; exact e.left_inv hx1
      · rcases List.mem_map.mp hx2 with ⟨i, _, rfl⟩
        have h1 : ¬ (i + b1 < b1) := by omega
        have h2 : ¬ (i + b1 - b1 + b2 < b2) := by omega
        dsimp only [toF, invF]; rw [if_neg h1, if_neg h2]; omega
    right_inv := fun {y} hy => by
      dsimp only [gluePos] at hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · have h2 : y < b2 := lt_freshNat_of_mem hy1
        have h1 : e.invFun y < b1 := lt_freshNat_of_mem (e.inv_mem hy1)
        dsimp only [toF, invF]; rw [if_pos h2, if_pos h1]; exact e.right_inv hy1
      · rcases List.mem_map.mp hy2 with ⟨i, _, rfl⟩
        have h2 : ¬ (i + b2 < b2) := by omega
        have h1 : ¬ (i + b2 - b2 + b1 < b1) := by omega
        dsimp only [toF, invF]; rw [if_neg h2, if_neg h1]; omega
    map_mem := fun {x} hx => by
      dsimp only [gluePos] at hx ⊢
      rcases List.mem_append.mp hx with hx1 | hx2
      · have h1 : x < b1 := lt_freshNat_of_mem hx1
        dsimp only [toF]; rw [if_pos h1]; exact List.mem_append_left _ (e.map_mem hx1)
      · rcases List.mem_map.mp hx2 with ⟨i, hi, rfl⟩
        have h1 : ¬ (i + b1 < b1) := by omega
        dsimp only [toF]; rw [if_neg h1]
        apply List.mem_append_right
        rw [List.mem_map]; exact ⟨i, hi, by omega⟩
    inv_mem := fun {y} hy => by
      dsimp only [gluePos] at hy ⊢
      rcases List.mem_append.mp hy with hy1 | hy2
      · have h2 : y < b2 := lt_freshNat_of_mem hy1
        dsimp only [invF]; rw [if_pos h2]; exact List.mem_append_left _ (e.inv_mem hy1)
      · rcases List.mem_map.mp hy2 with ⟨i, hi, rfl⟩
        have h2 : ¬ (i + b2 < b2) := by omega
        dsimp only [invF]; rw [if_neg h2]
        apply List.mem_append_right
        rw [List.mem_map]; exact ⟨i, hi, by omega⟩
    map_adj := fun {x y} hx hy => by
      dsimp only [gluePos]
      constructor
      · rintro (hG | ⟨hne, r, hr, s1, s2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · have ⟨hx1, hy1⟩ := H₁.G.supported hG
          have h1 : x < b1 := lt_freshNat_of_mem hx1
          have h2 : y < b1 := lt_freshNat_of_mem hy1
          dsimp only [toF]; rw [if_pos h1, if_pos h2]
          exact Or.inl ((e.map_adj hx1 hy1).mp hG)
        · exact Or.inr ⟨fun h => hne (htoF_inj hx hy h), r, hr, s1, s2,
            Or.inl ⟨hlayer r (by omega) s1, hlayer (r + 1) (by omega) s2⟩⟩
        · exact Or.inr ⟨fun h => hne (htoF_inj hx hy h), r, hr, s1, s2,
            Or.inr ⟨hlayer r (by omega) s1, hlayer (r + 1) (by omega) s2⟩⟩
      · rintro (hG | ⟨hne, r, hr, s1, s2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · have ⟨hx2, hy2⟩ := H₂.G.supported hG
          have hx1 : x ∈ H₁.G.verts := by
            rcases List.mem_append.mp hx with hm | hm
            · exact hm
            · rcases List.mem_map.mp hm with ⟨i, _, rfl⟩
              have hge : ¬ (i + b1 < b1) := by omega
              dsimp only [toF] at hx2; rw [if_neg hge] at hx2
              have := lt_freshNat_of_mem hx2; omega
          have hy1 : y ∈ H₁.G.verts := by
            rcases List.mem_append.mp hy with hm | hm
            · exact hm
            · rcases List.mem_map.mp hm with ⟨i, _, rfl⟩
              have hge : ¬ (i + b1 < b1) := by omega
              dsimp only [toF] at hy2; rw [if_neg hge] at hy2
              have := lt_freshNat_of_mem hy2; omega
          have h1 : x < b1 := lt_freshNat_of_mem hx1
          have h2 : y < b1 := lt_freshNat_of_mem hy1
          dsimp only [toF] at hG; rw [if_pos h1, if_pos h2] at hG
          exact Or.inl ((e.map_adj hx1 hy1).mpr hG)
        · have hx' : x = layerVert H₁ k swap r s1 :=
            htoF_inj hx (layerVert_mem_gluePos H₁ k swap r (by omega) s1) (h1.trans (hlayer r (by omega) s1).symm)
          have hy' : y = layerVert H₁ k swap (r + 1) s2 :=
            htoF_inj hy (layerVert_mem_gluePos H₁ k swap (r + 1) (by omega) s2) (h2.trans (hlayer (r + 1) (by omega) s2).symm)
          exact Or.inr ⟨fun h => hne (congrArg toF h), r, hr, s1, s2, Or.inl ⟨hx', hy'⟩⟩
        · have hy' : y = layerVert H₁ k swap r s1 :=
            htoF_inj hy (layerVert_mem_gluePos H₁ k swap r (by omega) s1) (h1.trans (hlayer r (by omega) s1).symm)
          have hx' : x = layerVert H₁ k swap (r + 1) s2 :=
            htoF_inj hx (layerVert_mem_gluePos H₁ k swap (r + 1) (by omega) s2) (h2.trans (hlayer (r + 1) (by omega) s2).symm)
          exact Or.inr ⟨fun h => hne (congrArg toF h), r, hr, s1, s2, Or.inr ⟨hy', hx'⟩⟩ }

/-- Helper: shifting the `H_bot` layer base from `b1 = freshNat H₁.G.verts` to `b2 = freshNat H₂.G.verts`
after a non-terminal vertex deletion/contraction (keeping all `H₂.G.verts` fixed). -/
private def iso_gluePos_shift {G_step : ActiveGraph Nat} {H₂ : FourTermGraph}
    (H₁ : FourTermGraph) (k : Nat) (swap : Bool)
    (hverts : ∀ x, x ∈ G_step.verts ↔
      x ∈ H₂.G.verts ∨ x ∈ (List.range (2 * (k - 1))).map (· + freshNat H₁.G.verts))
    (hsub : ∀ x ∈ H₂.G.verts, x < freshNat H₁.G.verts)
    (hu1 : H₁.u1 = H₂.u1) (hv1 : H₁.v1 = H₂.v1) (ha : H₁.a = H₂.a) (hb : H₁.b = H₂.b)
    (hadj : ∀ {x y}, x ∈ G_step.verts → y ∈ G_step.verts →
      (G_step.adj x y ↔ H₂.G.adj x y ∨ hbotAdj H₁ k swap x y)) :
    GraphIso G_step (gluePos H₂ k swap) :=
  let b1 := freshNat H₁.G.verts
  let b2 := freshNat H₂.G.verts
  let toF (x : Nat) : Nat := if x < b1 then x else x - b1 + b2
  let invF (y : Nat) : Nat := if y < b2 then y else y - b2 + b1
  have hlayer : ∀ (r : Nat) (hr : r ≤ k) (s : Bool),
      toF (layerVert H₁ k swap r s) = layerVert H₂ k swap r s := by
    intro r hr s
    dsimp only [toF, layerVert]
    by_cases h0 : r = 0
    · rw [if_pos h0, if_pos h0]
      cases s
      · rw [hu1]; exact if_pos (hsub _ H₂.hu1)
      · rw [hv1]; exact if_pos (hsub _ H₂.hv1)
    · rw [if_neg h0, if_neg h0]
      by_cases hk : r = k
      · rw [if_pos hk, if_pos hk]
        cases swap <;> cases s
        · rw [ha]; exact if_pos (hsub _ H₂.ha)
        · rw [hb]; exact if_pos (hsub _ H₂.hb)
        · rw [hb]; exact if_pos (hsub _ H₂.hb)
        · rw [ha]; exact if_pos (hsub _ H₂.ha)
      · rw [if_neg hk, if_neg hk]
        have hge : ¬ (b1 + 2 * (r - 1) + (if s then 1 else 0) < b1) := by omega
        rw [if_neg hge]; omega
  have hlayer_mem : ∀ (r : Nat) (hr : r ≤ k) (s : Bool), layerVert H₁ k swap r s ∈ G_step.verts := by
    intro r hr s
    rw [hverts]
    dsimp only [layerVert]
    by_cases h0 : r = 0
    · rw [if_pos h0]
      cases s
      · exact Or.inl (hu1 ▸ H₂.hu1)
      · exact Or.inl (hv1 ▸ H₂.hv1)
    · rw [if_neg h0]
      by_cases hk : r = k
      · rw [if_pos hk]
        cases swap <;> cases s
        · exact Or.inl (ha ▸ H₂.ha)
        · exact Or.inl (hb ▸ H₂.hb)
        · exact Or.inl (hb ▸ H₂.hb)
        · exact Or.inl (ha ▸ H₂.ha)
      · rw [if_neg hk]
        apply Or.inr; rw [List.mem_map]
        refine ⟨2 * (r - 1) + (if s then 1 else 0), List.mem_range.mpr ?_, ?_⟩
        · cases s <;> simp <;> omega
        · omega
  have htoF_inj : ∀ {x y}, x ∈ G_step.verts → y ∈ G_step.verts → toF x = toF y → x = y := by
    intro x y hx hy heq
    rw [hverts] at hx hy
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · dsimp only [toF] at heq; rw [if_pos (hsub _ hx1), if_pos (hsub _ hy1)] at heq; exact heq
    · rcases List.mem_map.mp hy2 with ⟨i, _, rfl⟩
      dsimp only [toF] at heq; rw [if_pos (hsub _ hx1), if_neg (by omega)] at heq
      have := lt_freshNat_of_mem hx1; omega
    · rcases List.mem_map.mp hx2 with ⟨i, _, rfl⟩
      dsimp only [toF] at heq; rw [if_neg (by omega), if_pos (hsub _ hy1)] at heq
      have := lt_freshNat_of_mem hy1; omega
    · rcases List.mem_map.mp hx2 with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hy2 with ⟨j, _, rfl⟩
      dsimp only [toF] at heq; rw [if_neg (by omega), if_neg (by omega)] at heq; omega
  { toFun := toF
    invFun := invF
    left_inv := fun {x} hx => by
      rw [hverts] at hx
      rcases hx with hx1 | hx2
      · dsimp only [toF, invF]; rw [if_pos (hsub _ hx1), if_pos (lt_freshNat_of_mem hx1)]
      · rcases List.mem_map.mp hx2 with ⟨i, _, rfl⟩
        have hge : ¬ (i + b1 < b1) := by omega
        dsimp only [toF, invF]
        change (if (if i + b1 < b1 then i + b1 else i + b1 - b1 + b2) < b2 then _ else _) = _
        rw [if_neg hge, if_neg (by omega)]; omega
    right_inv := fun {y} hy => by
      dsimp only [gluePos] at hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · dsimp only [toF, invF]; rw [if_pos (lt_freshNat_of_mem hy1), if_pos (hsub _ hy1)]
      · rcases List.mem_map.mp hy2 with ⟨i, _, rfl⟩
        have hge : ¬ (i + b2 < b2) := by omega
        dsimp only [toF, invF]
        change (if (if i + b2 < b2 then i + b2 else i + b2 - b2 + b1) < b1 then _ else _) = _
        rw [if_neg hge, if_neg (by omega)]; omega
    map_mem := fun {x} hx => by
      rw [hverts] at hx; dsimp only [gluePos]
      rcases hx with hx1 | hx2
      · dsimp only [toF]; rw [if_pos (hsub _ hx1)]; exact List.mem_append_left _ hx1
      · rcases List.mem_map.mp hx2 with ⟨i, hi, rfl⟩
        dsimp only [toF]; rw [if_neg (by omega)]
        apply List.mem_append_right; rw [List.mem_map]; exact ⟨i, hi, by omega⟩
    inv_mem := fun {y} hy => by
      dsimp only [gluePos] at hy; rw [hverts]
      rcases List.mem_append.mp hy with hy1 | hy2
      · dsimp only [invF]; rw [if_pos (lt_freshNat_of_mem hy1)]; exact Or.inl hy1
      · rcases List.mem_map.mp hy2 with ⟨i, hi, rfl⟩
        dsimp only [invF]; rw [if_neg (by omega)]
        apply Or.inr; rw [List.mem_map]; exact ⟨i, hi, by omega⟩
    map_adj := fun {x y} hx hy => by
      rw [hadj hx hy]; dsimp only [gluePos]
      constructor
      · rintro (hG | ⟨hne, r, hr, s1, s2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · have ⟨hx2, hy2⟩ := H₂.G.supported hG
          dsimp only [toF]; rw [if_pos (hsub _ hx2), if_pos (hsub _ hy2)]
          exact Or.inl hG
        · exact Or.inr ⟨fun h => hne (htoF_inj hx hy h), r, hr, s1, s2,
            Or.inl ⟨hlayer r (by omega) s1, hlayer (r + 1) (by omega) s2⟩⟩
        · exact Or.inr ⟨fun h => hne (htoF_inj hx hy h), r, hr, s1, s2,
            Or.inr ⟨hlayer r (by omega) s1, hlayer (r + 1) (by omega) s2⟩⟩
      · rintro (hG | ⟨hne, r, hr, s1, s2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · have ⟨hx2, hy2⟩ := H₂.G.supported hG
          have hxb : x < b1 := by
            rcases (hverts x).mp hx with hm | hm
            · exact hsub _ hm
            · rcases List.mem_map.mp hm with ⟨i, _, rfl⟩
              dsimp only [toF] at hx2; rw [if_neg (by omega)] at hx2
              have := lt_freshNat_of_mem hx2; omega
          have hyb : y < b1 := by
            rcases (hverts y).mp hy with hm | hm
            · exact hsub _ hm
            · rcases List.mem_map.mp hm with ⟨i, _, rfl⟩
              dsimp only [toF] at hy2; rw [if_neg (by omega)] at hy2
              have := lt_freshNat_of_mem hy2; omega
          dsimp only [toF] at hG; rw [if_pos hxb, if_pos hyb] at hG
          exact Or.inl hG
        · have hx' : x = layerVert H₁ k swap r s1 :=
            htoF_inj hx (hlayer_mem r (by omega) s1) (h1.trans (hlayer r (by omega) s1).symm)
          have hy' : y = layerVert H₁ k swap (r + 1) s2 :=
            htoF_inj hy (hlayer_mem (r + 1) (by omega) s2) (h2.trans (hlayer (r + 1) (by omega) s2).symm)
          exact Or.inr ⟨fun h => hne (congrArg toF h), r, hr, s1, s2, Or.inl ⟨hx', hy'⟩⟩
        · have hy' : y = layerVert H₁ k swap r s1 :=
            htoF_inj hy (hlayer_mem r (by omega) s1) (h1.trans (hlayer r (by omega) s1).symm)
          have hx' : x = layerVert H₁ k swap (r + 1) s2 :=
            htoF_inj hx (hlayer_mem (r + 1) (by omega) s2) (h2.trans (hlayer (r + 1) (by omega) s2).symm)
          exact Or.inr ⟨fun h => hne (congrArg toF h), r, hr, s1, s2, Or.inr ⟨hy', hx'⟩⟩ }

/-- **Gluing Soundness (Single Step, $k \ge 1$):**
Every completely-safe 4-terminal step `Safe4TermStep H₁ H₂` induces a `YDeltaReachable` step
(up to `GraphIso`) on `glueTorus H₁ k swap` for all $k \ge 1$ and `swap : Bool`. -/
theorem safe4TermStep_glue_sound {H₁ H₂ : FourTermGraph}
    (hs : Safe4TermStep H₁ H₂) (k : Nat) (hk : 1 ≤ k) (swap : Bool) :
    ∃ G₂, YDeltaReachable (glueTorus H₁ k swap) G₂ ∧ Nonempty (GraphIso G₂ (glueTorus H₂ k swap)) := by
  have hk0 : k ≠ 0 := by omega
  simp only [glueTorus, if_neg hk0]
  cases hs with
  | iso e hu1 hv1 ha hb =>
    exact ⟨gluePos H₁ k swap, .refl, ⟨iso_gluePos e hu1 hv1 ha hb k swap⟩⟩
  | isolated v hv hnt hN =>
    have hN' : (gluePos H₁ k swap).HasExactNeighbors v [] := by
      intro u; dsimp only [gluePos]
      constructor
      · rintro (hG | hbot)
        · exact (hN u).mp hG
        · exact False.elim (nonTerm_not_hbotAdj hv hnt k swap u hbot)
      · intro hu; exact Or.inl ((hN u).mpr hu)
    refine ⟨(gluePos H₁ k swap).deleteVertex v,
      ReflTransGen.single (YDeltaStep.isolated _ v (List.mem_append_left _ hv) hN'), ⟨?_⟩⟩
    apply iso_gluePos_shift H₁ k swap
    · intro x
      dsimp only [deleteVertex, gluePos]
      rw [mem_erase_of_nodup_iff (gluePos_nodup H₁ k), List.mem_append, mem_erase_of_nodup_iff H₁.G.nodup]
      constructor
      · rintro ⟨hxv, hx1 | hx2⟩
        · exact Or.inl ⟨hxv, hx1⟩
        · exact Or.inr hx2
      · rintro (⟨hxv, hx1⟩ | hx2)
        · exact ⟨hxv, Or.inl hx1⟩
        · rcases List.mem_map.mp hx2 with ⟨i, _, rfl⟩
          have := lt_freshNat_of_mem hv
          exact ⟨by omega, Or.inr hx2⟩
    · intro x hx
      exact lt_freshNat_of_mem ((mem_erase_of_nodup_iff H₁.G.nodup).mp hx).2
    · rfl
    · rfl
    · rfl
    · rfl
    · intro x y hx hy
      dsimp only [deleteVertex, gluePos] at hx hy ⊢
      have hxv : x ≠ v := ((mem_erase_of_nodup_iff (gluePos_nodup H₁ k)).mp hx).1
      have hyv : y ≠ v := ((mem_erase_of_nodup_iff (gluePos_nodup H₁ k)).mp hy).1
      constructor
      · rintro ⟨_, _, hG | hbot⟩
        · exact Or.inl ⟨hxv, hyv, hG⟩
        · exact Or.inr hbot
      · rintro (⟨_, _, hG⟩ | hbot)
        · exact ⟨hxv, hyv, Or.inl hG⟩
        · exact ⟨hxv, hyv, Or.inr hbot⟩
  | deadEnd v x hv hnt hN =>
    have hN' : (gluePos H₁ k swap).HasExactNeighbors v [x] := by
      intro u; dsimp only [gluePos]
      constructor
      · rintro (hG | hbot)
        · exact (hN u).mp hG
        · exact False.elim (nonTerm_not_hbotAdj hv hnt k swap u hbot)
      · intro hu; exact Or.inl ((hN u).mpr hu)
    refine ⟨(gluePos H₁ k swap).deleteVertex v,
      ReflTransGen.single (YDeltaStep.deadEnd _ v x (List.mem_append_left _ hv) hN'), ⟨?_⟩⟩
    apply iso_gluePos_shift H₁ k swap
    · intro u
      dsimp only [deleteVertex, gluePos]
      rw [mem_erase_of_nodup_iff (gluePos_nodup H₁ k), List.mem_append, mem_erase_of_nodup_iff H₁.G.nodup]
      constructor
      · rintro ⟨huv, hu1 | hu2⟩
        · exact Or.inl ⟨huv, hu1⟩
        · exact Or.inr hu2
      · rintro (⟨huv, hu1⟩ | hu2)
        · exact ⟨huv, Or.inl hu1⟩
        · rcases List.mem_map.mp hu2 with ⟨i, _, rfl⟩
          have := lt_freshNat_of_mem hv
          exact ⟨by omega, Or.inr hu2⟩
    · intro u hu; exact lt_freshNat_of_mem ((mem_erase_of_nodup_iff H₁.G.nodup).mp hu).2
    · rfl
    · rfl
    · rfl
    · rfl
    · intro p q hp hq
      dsimp only [deleteVertex, gluePos] at hp hq ⊢
      have hpv : p ≠ v := ((mem_erase_of_nodup_iff (gluePos_nodup H₁ k)).mp hp).1
      have hqv : q ≠ v := ((mem_erase_of_nodup_iff (gluePos_nodup H₁ k)).mp hq).1
      constructor
      · rintro ⟨_, _, hG | hbot⟩
        · exact Or.inl ⟨hpv, hqv, hG⟩
        · exact Or.inr hbot
      · rintro (⟨_, _, hG⟩ | hbot)
        · exact ⟨hpv, hqv, Or.inl hG⟩
        · exact ⟨hpv, hqv, Or.inr hbot⟩
  | series v x y hv hnt hxy hN =>
    have hN' : (gluePos H₁ k swap).HasExactNeighbors v [x, y] := by
      intro u; dsimp only [gluePos]
      constructor
      · rintro (hG | hbot)
        · exact (hN u).mp hG
        · exact False.elim (nonTerm_not_hbotAdj hv hnt k swap u hbot)
      · intro hu; exact Or.inl ((hN u).mpr hu)
    refine ⟨(gluePos H₁ k swap).deleteVertexAndConnect v [x, y] (hasExactNeighbors_subset_erase hN'),
      ReflTransGen.single (YDeltaStep.series _ v x y (List.mem_append_left _ hv) hxy hN'), ⟨?_⟩⟩
    apply iso_gluePos_shift H₁ k swap
    · intro u
      dsimp only [deleteVertexAndConnect, gluePos]
      rw [mem_erase_of_nodup_iff (gluePos_nodup H₁ k), List.mem_append, mem_erase_of_nodup_iff H₁.G.nodup]
      constructor
      · rintro ⟨huv, hu1 | hu2⟩
        · exact Or.inl ⟨huv, hu1⟩
        · exact Or.inr hu2
      · rintro (⟨huv, hu1⟩ | hu2)
        · exact ⟨huv, Or.inl hu1⟩
        · rcases List.mem_map.mp hu2 with ⟨i, _, rfl⟩
          have := lt_freshNat_of_mem hv
          exact ⟨by omega, Or.inr hu2⟩
    · intro u hu; exact lt_freshNat_of_mem ((mem_erase_of_nodup_iff H₁.G.nodup).mp hu).2
    · rfl
    · rfl
    · rfl
    · rfl
    · intro p q hp hq
      dsimp only [deleteVertexAndConnect, gluePos] at hp hq ⊢
      have hpv : p ≠ v := ((mem_erase_of_nodup_iff (gluePos_nodup H₁ k)).mp hp).1
      have hqv : q ≠ v := ((mem_erase_of_nodup_iff (gluePos_nodup H₁ k)).mp hq).1
      constructor
      · rintro (⟨_, _, hG | hbot⟩ | hcl)
        · exact Or.inl (Or.inl ⟨hpv, hqv, hG⟩)
        · exact Or.inr hbot
        · exact Or.inl (Or.inr hcl)
      · rintro ((⟨_, _, hG⟩ | hcl) | hbot)
        · exact Or.inl ⟨hpv, hqv, Or.inl hG⟩
        · exact Or.inr hcl
        · exact Or.inl ⟨hpv, hqv, Or.inr hbot⟩
  | wyeDelta v x y z hv hnt hxy hyz hzx hN =>
    have hN' : (gluePos H₁ k swap).HasExactNeighbors v [x, y, z] := by
      intro u; dsimp only [gluePos]
      constructor
      · rintro (hG | hbot)
        · exact (hN u).mp hG
        · exact False.elim (nonTerm_not_hbotAdj hv hnt k swap u hbot)
      · intro hu; exact Or.inl ((hN u).mpr hu)
    refine ⟨(gluePos H₁ k swap).deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN'),
      ReflTransGen.single (YDeltaStep.wyeDelta _ v x y z (List.mem_append_left _ hv) hxy hyz hzx hN'), ⟨?_⟩⟩
    apply iso_gluePos_shift H₁ k swap
    · intro u
      dsimp only [deleteVertexAndConnect, gluePos]
      rw [mem_erase_of_nodup_iff (gluePos_nodup H₁ k), List.mem_append, mem_erase_of_nodup_iff H₁.G.nodup]
      constructor
      · rintro ⟨huv, hu1 | hu2⟩
        · exact Or.inl ⟨huv, hu1⟩
        · exact Or.inr hu2
      · rintro (⟨huv, hu1⟩ | hu2)
        · exact ⟨huv, Or.inl hu1⟩
        · rcases List.mem_map.mp hu2 with ⟨i, _, rfl⟩
          have := lt_freshNat_of_mem hv
          exact ⟨by omega, Or.inr hu2⟩
    · intro u hu; exact lt_freshNat_of_mem ((mem_erase_of_nodup_iff H₁.G.nodup).mp hu).2
    · rfl
    · rfl
    · rfl
    · rfl
    · intro p q hp hq
      dsimp only [deleteVertexAndConnect, gluePos] at hp hq ⊢
      have hpv : p ≠ v := ((mem_erase_of_nodup_iff (gluePos_nodup H₁ k)).mp hp).1
      have hqv : q ≠ v := ((mem_erase_of_nodup_iff (gluePos_nodup H₁ k)).mp hq).1
      constructor
      · rintro (⟨_, _, hG | hbot⟩ | hcl)
        · exact Or.inl (Or.inl ⟨hpv, hqv, hG⟩)
        · exact Or.inr hbot
        · exact Or.inl (Or.inr hcl)
      · rintro ((⟨_, _, hG⟩ | hcl) | hbot)
        · exact Or.inl ⟨hpv, hqv, Or.inl hG⟩
        · exact Or.inr hcl
        · exact Or.inl ⟨hpv, hqv, Or.inr hbot⟩
  | deltaWye w x y z hw hx hy hz hxy hyz hzx hsafe =>
    let G1 := gluePos H₁ k swap
    let w' := freshNat G1.verts
    have hw' : w' ∉ G1.verts := freshNat_not_mem G1.verts
    let G_dw := GraphIso.deltaWyeGraph G1 w' x y z hw'
      (List.mem_append_left _ hx) (List.mem_append_left _ hy) (List.mem_append_left _ hz)
    have hstep : YDeltaStep G1 G_dw :=
      YDeltaStep.deltaWye G1 G_dw w' x y z hw'
        (List.mem_append_left _ hx) (List.mem_append_left _ hy) (List.mem_append_left _ hz)
        (Or.inl hxy) (Or.inl hyz) (Or.inl hzx) rfl (fun _ _ => Iff.rfl)
    refine ⟨G_dw, ReflTransGen.single hstep, ⟨?_⟩⟩
    -- Build explicit GraphIso from G_dw to gluePos (deltaWye H₁ w x y z) k swap:
    -- map w' ↦ w, H₁.G.verts ↦ id, H_bot layer i + b1 ↦ i + b2
    let H₂_G := GraphIso.deltaWyeGraph H₁.G w x y z hw hx hy hz
    let b1 := freshNat H₁.G.verts
    let b2 := freshNat H₂_G.verts
    have hw_lt_b2 : w < b2 := lt_freshNat_of_mem (by dsimp [H₂_G, GraphIso.deltaWyeGraph]; simp)
    have hH1_lt_b2 : ∀ u ∈ H₁.G.verts, u < b2 := fun u hu =>
      lt_freshNat_of_mem (by dsimp [H₂_G, GraphIso.deltaWyeGraph]; exact List.mem_cons_of_mem w hu)
    have hw'_gt_b1 : b1 ≤ w' := by
      have hfold : ∀ (l1 l2 : List Nat), l1.foldr max 0 ≤ (l1 ++ l2).foldr max 0 := by
        intro l1 l2
        induction l1 with
        | nil => simp
        | cons a t ih =>
          simp only [List.cons_append, List.foldr_cons]
          exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
      have h := hfold H₁.G.verts ((List.range (2 * (k - 1))).map (· + freshNat H₁.G.verts))
      dsimp only [w', b1, freshNat, G1, gluePos]
      exact Nat.add_le_add_right h 1
    have hw'_not_H1 : w' ∉ H₁.G.verts := fun h => hw' (List.mem_append_left _ h)
    have hw'_not_bot : ∀ i < 2 * (k - 1), i + b1 ≠ w' := fun i hi heq =>
      hw' (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, heq⟩))
    let toF (u : Nat) : Nat := if u = w' then w else if u < b1 then u else u - b1 + b2
    let invF (v : Nat) : Nat := if v = w then w' else if v < b2 then v else v - b2 + b1
    have hlayer : ∀ (r : Nat) (hr : r ≤ k) (s : Bool),
        toF (layerVert H₁ k swap r s) =
          layerVert { G := H₂_G, u1 := H₁.u1, v1 := H₁.v1, a := H₁.a, b := H₁.b,
                      hu1 := List.mem_cons_of_mem w H₁.hu1, hv1 := List.mem_cons_of_mem w H₁.hv1,
                      ha := List.mem_cons_of_mem w H₁.ha, hb := List.mem_cons_of_mem w H₁.hb,
                      huv := H₁.huv, hab := H₁.hab } k swap r s := by
      intro r hr s
      dsimp only [toF, layerVert]
      by_cases h0 : r = 0
      · rw [if_pos h0, if_pos h0]
        cases s
        · have h1 : H₁.u1 ≠ w' := fun h => hw'_not_H1 (h ▸ H₁.hu1)
          have h2 : H₁.u1 < b1 := lt_freshNat_of_mem H₁.hu1
          simp [h1, h2]
        · have h1 : H₁.v1 ≠ w' := fun h => hw'_not_H1 (h ▸ H₁.hv1)
          have h2 : H₁.v1 < b1 := lt_freshNat_of_mem H₁.hv1
          simp [h1, h2]
      · rw [if_neg h0, if_neg h0]
        by_cases hk : r = k
        · rw [if_pos hk, if_pos hk]
          cases swap <;> cases s
          · have h1 : H₁.a ≠ w' := fun h => hw'_not_H1 (h ▸ H₁.ha)
            have h2 : H₁.a < b1 := lt_freshNat_of_mem H₁.ha
            simp [h1, h2]
          · have h1 : H₁.b ≠ w' := fun h => hw'_not_H1 (h ▸ H₁.hb)
            have h2 : H₁.b < b1 := lt_freshNat_of_mem H₁.hb
            simp [h1, h2]
          · have h1 : H₁.b ≠ w' := fun h => hw'_not_H1 (h ▸ H₁.hb)
            have h2 : H₁.b < b1 := lt_freshNat_of_mem H₁.hb
            simp [h1, h2]
          · have h1 : H₁.a ≠ w' := fun h => hw'_not_H1 (h ▸ H₁.ha)
            have h2 : H₁.a < b1 := lt_freshNat_of_mem H₁.ha
            simp [h1, h2]
        · rw [if_neg hk, if_neg hk]
          have hi : 2 * (r - 1) + (if s then 1 else 0) < 2 * (k - 1) := by cases s <;> simp <;> omega
          have hne : b1 + 2 * (r - 1) + (if s then 1 else 0) ≠ w' := by
            intro h
            exact hw'_not_bot (2 * (r - 1) + (if s then 1 else 0)) hi (by omega)
          change (if b1 + 2 * (r - 1) + (if s then 1 else 0) = w' then w
            else if b1 + 2 * (r - 1) + (if s then 1 else 0) < b1 then _ else _) = _
          rw [if_neg hne, if_neg (by omega)]
          dsimp only [b1, b2]; omega
    have htoF_inj : ∀ {u v}, u ∈ G_dw.verts → v ∈ G_dw.verts → toF u = toF v → u = v := by
      intro u v hu hv heq
      dsimp only [G_dw, GraphIso.deltaWyeGraph, G1, gluePos] at hu hv
      rcases List.mem_cons.mp hu with rfl | hu1 <;> rcases List.mem_cons.mp hv with rfl | hv1
      · rfl
      · rcases List.mem_append.mp hv1 with hvH | hvB
        · have h1 : v ≠ w' := fun h => hw'_not_H1 (h ▸ hvH)
          dsimp only [toF] at heq; rw [if_pos rfl, if_neg h1, if_pos (lt_freshNat_of_mem hvH)] at heq
          exact False.elim (hw (heq ▸ hvH))
        · rcases List.mem_map.mp hvB with ⟨i, hi, rfl⟩
          have h1 : i + b1 ≠ w' := hw'_not_bot i (List.mem_range.mp hi)
          dsimp only [toF] at heq; rw [if_pos rfl, if_neg h1, if_neg (by omega)] at heq
          omega
      · rcases List.mem_append.mp hu1 with huH | huB
        · have h1 : u ≠ w' := fun h => hw'_not_H1 (h ▸ huH)
          dsimp only [toF] at heq; rw [if_pos rfl, if_neg h1, if_pos (lt_freshNat_of_mem huH)] at heq
          exact False.elim (hw (heq.symm ▸ huH))
        · rcases List.mem_map.mp huB with ⟨i, hi, rfl⟩
          have h1 : i + b1 ≠ w' := hw'_not_bot i (List.mem_range.mp hi)
          dsimp only [toF] at heq; rw [if_pos rfl, if_neg h1, if_neg (by omega)] at heq
          omega
      · rcases List.mem_append.mp hu1 with huH | huB <;> rcases List.mem_append.mp hv1 with hvH | hvB
        · have h1 : u ≠ w' := fun h => hw'_not_H1 (h ▸ huH)
          have h2 : v ≠ w' := fun h => hw'_not_H1 (h ▸ hvH)
          dsimp only [toF] at heq; rw [if_neg h1, if_neg h2, if_pos (lt_freshNat_of_mem huH), if_pos (lt_freshNat_of_mem hvH)] at heq
          exact heq
        · rcases List.mem_map.mp hvB with ⟨i, hi, rfl⟩
          have h1 : u ≠ w' := fun h => hw'_not_H1 (h ▸ huH)
          have h2 : i + b1 ≠ w' := hw'_not_bot i (List.mem_range.mp hi)
          dsimp only [toF] at heq; rw [if_neg h1, if_neg h2, if_pos (lt_freshNat_of_mem huH), if_neg (by omega)] at heq
          have := hH1_lt_b2 u huH; omega
        · rcases List.mem_map.mp huB with ⟨i, hi, rfl⟩
          have h1 : i + b1 ≠ w' := hw'_not_bot i (List.mem_range.mp hi)
          have h2 : v ≠ w' := fun h => hw'_not_H1 (h ▸ hvH)
          dsimp only [toF] at heq; rw [if_neg h1, if_neg h2, if_neg (by omega), if_pos (lt_freshNat_of_mem hvH)] at heq
          have := hH1_lt_b2 v hvH; omega
        · rcases List.mem_map.mp huB with ⟨i, hi, rfl⟩
          rcases List.mem_map.mp hvB with ⟨j, hj, rfl⟩
          have h1 : i + b1 ≠ w' := hw'_not_bot i (List.mem_range.mp hi)
          have h2 : j + b1 ≠ w' := hw'_not_bot j (List.mem_range.mp hj)
          dsimp only [toF] at heq; rw [if_neg h1, if_neg h2, if_neg (by omega), if_neg (by omega)] at heq
          omega
    exact
      { toFun := toF
        invFun := invF
        left_inv := fun {u} hu => by
          dsimp only [G_dw, GraphIso.deltaWyeGraph, G1, gluePos] at hu
          rcases List.mem_cons.mp hu with rfl | hu1
          · dsimp only [toF, invF]; simp
          · rcases List.mem_append.mp hu1 with huH | huB
            · have h1 : u ≠ w' := fun h => hw'_not_H1 (h ▸ huH)
              have h2 : u ≠ w := fun h => hw (h ▸ huH)
              dsimp only [toF, invF]
              rw [if_neg h1, if_pos (lt_freshNat_of_mem huH), if_neg h2, if_pos (hH1_lt_b2 u huH)]
            · rcases List.mem_map.mp huB with ⟨i, hi, rfl⟩
              have hb1_eq : freshNat H₁.G.verts = b1 := rfl
              rw [hb1_eq]
              have h1 : i + b1 ≠ w' := hw'_not_bot i (List.mem_range.mp hi)
              have hge1 : ¬ (i + b1 < b1) := by omega
              have hne_w : i + b1 - b1 + b2 ≠ w := by omega
              have hge2 : ¬ (i + b1 - b1 + b2 < b2) := by omega
              dsimp only [toF, invF]
              rw [if_neg h1, if_neg hge1, if_neg hne_w, if_neg hge2]; omega
        right_inv := fun {v} hv => by
          dsimp only [gluePos, GraphIso.deltaWyeGraph] at hv
          rcases List.mem_append.mp hv with hv1 | hvB
          · rcases List.mem_cons.mp hv1 with rfl | hvH
            · dsimp only [toF, invF]; simp
            · have h1 : v ≠ w := fun h => hw (h ▸ hvH)
              have h2 : v ≠ w' := fun h => hw'_not_H1 (h ▸ hvH)
              dsimp only [toF, invF]
              rw [if_neg h1, if_pos (hH1_lt_b2 v hvH), if_neg h2, if_pos (lt_freshNat_of_mem hvH)]
          · rcases List.mem_map.mp hvB with ⟨i, hi, rfl⟩
            have hb2_eq : freshNat (w :: H₁.G.verts) = b2 := rfl
            rw [hb2_eq]
            have h1 : i + b2 ≠ w := by omega
            have hge2 : ¬ (i + b2 < b2) := by omega
            have h2 : i + b2 - b2 + b1 ≠ w' := by
              have := hw'_not_bot i (List.mem_range.mp hi); omega
            have hge1 : ¬ (i + b2 - b2 + b1 < b1) := by omega
            dsimp only [toF, invF]
            rw [if_neg h1, if_neg hge2, if_neg h2, if_neg hge1]; omega
        map_mem := fun {u} hu => by
          dsimp only [G_dw, GraphIso.deltaWyeGraph, G1, gluePos] at hu ⊢
          rcases List.mem_cons.mp hu with rfl | hu1
          · dsimp only [toF]; rw [if_pos rfl]; exact List.mem_append_left _ (by simp)
          · rcases List.mem_append.mp hu1 with huH | huB
            · have h1 : u ≠ w' := fun h => hw'_not_H1 (h ▸ huH)
              dsimp only [toF]; rw [if_neg h1, if_pos (lt_freshNat_of_mem huH)]
              exact List.mem_append_left _ (List.mem_cons_of_mem w huH)
            · rcases List.mem_map.mp huB with ⟨i, hi, rfl⟩
              have h1 : i + b1 ≠ w' := hw'_not_bot i (List.mem_range.mp hi)
              have hb2_eq : freshNat (w :: H₁.G.verts) = b2 := rfl
              rw [hb2_eq]
              dsimp only [toF]
              change (if i + b1 = w' then w else if i + b1 < b1 then i + b1 else i + b1 - b1 + b2) ∈ _
              rw [if_neg h1, if_neg (by omega)]
              apply List.mem_append_right; rw [List.mem_map]; exact ⟨i, hi, by omega⟩
        inv_mem := fun {v} hv => by
          dsimp only [G_dw, GraphIso.deltaWyeGraph, G1, gluePos] at hv ⊢
          rcases List.mem_append.mp hv with hv1 | hvB
          · rcases List.mem_cons.mp hv1 with rfl | hvH
            · dsimp only [invF]; rw [if_pos rfl]; exact List.mem_cons_self
            · have h1 : v ≠ w := fun h => hw (h ▸ hvH)
              dsimp only [invF]; rw [if_neg h1, if_pos (hH1_lt_b2 v hvH)]
              exact List.mem_cons_of_mem w' (List.mem_append_left _ hvH)
          · rcases List.mem_map.mp hvB with ⟨i, hi, rfl⟩
            have hb2_eq : freshNat (w :: H₁.G.verts) = b2 := rfl
            rw [hb2_eq]
            have h1 : i + b2 ≠ w := by omega
            dsimp only [invF]
            rw [if_neg h1, if_neg (by omega)]
            apply List.mem_cons_of_mem w'; apply List.mem_append_right
            rw [List.mem_map]; exact ⟨i, hi, by dsimp [b1]; omega⟩
        map_adj := fun {u v} hu hv => by
          have htri_H1 : ∀ {q}, q ∈ [x, y, z] → q ∈ H₁.G.verts := by
            intro q hq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> assumption
          dsimp only [G_dw, GraphIso.deltaWyeGraph, G1, gluePos]
          constructor
          · rintro (⟨rfl, hvs⟩ | ⟨rfl, hus⟩ | ⟨hG | hbot, hnt⟩)
            · have hvH := htri_H1 hvs
              have hvne : v ≠ w' := fun h => hw'_not_H1 (h ▸ hvH)
              dsimp only [toF]; rw [if_pos rfl, if_neg hvne, if_pos (lt_freshNat_of_mem hvH)]
              exact Or.inl (Or.inl ⟨rfl, hvs⟩)
            · have huH := htri_H1 hus
              have hune : u ≠ w' := fun h => hw'_not_H1 (h ▸ huH)
              dsimp only [toF]; rw [if_pos rfl, if_neg hune, if_pos (lt_freshNat_of_mem huH)]
              exact Or.inl (Or.inr (Or.inl ⟨rfl, hus⟩))
            · have ⟨huH, hvH⟩ := H₁.G.supported hG
              have hune : u ≠ w' := fun h => hw'_not_H1 (h ▸ huH)
              have hvne : v ≠ w' := fun h => hw'_not_H1 (h ▸ hvH)
              dsimp only [toF]
              rw [if_neg hune, if_pos (lt_freshNat_of_mem huH), if_neg hvne, if_pos (lt_freshNat_of_mem hvH)]
              exact Or.inl (Or.inr (Or.inr ⟨hG, hnt⟩))
            · rcases hbot with ⟨hne, r, hr, s1, s2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact Or.inr ⟨fun h => hne (htoF_inj hu hv h), r, hr, s1, s2,
                  Or.inl ⟨hlayer r (by omega) s1, hlayer (r + 1) (by omega) s2⟩⟩
              · exact Or.inr ⟨fun h => hne (htoF_inj hu hv h), r, hr, s1, s2,
                  Or.inr ⟨hlayer r (by omega) s1, hlayer (r + 1) (by omega) s2⟩⟩
          · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hG, hnt⟩) | ⟨hne, r, hr, s1, s2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
            · have huw' : u = w' := htoF_inj hu (by dsimp [G_dw, GraphIso.deltaWyeGraph]; simp) (h1.trans (by dsimp [toF]; simp))
              have hvH := htri_H1 h2
              have hvne : v ≠ w' := fun h => by
                subst h; dsimp only [toF] at h2; rw [if_pos rfl] at h2; exact hw (htri_H1 h2)
              have hveq : toF v = v := by
                rcases List.mem_cons.mp hv with rfl | hv1
                · exact False.elim (hvne rfl)
                · rcases List.mem_append.mp hv1 with hvH' | hvB
                  · dsimp only [toF]; rw [if_neg hvne, if_pos (lt_freshNat_of_mem hvH')]
                  · rcases List.mem_map.mp hvB with ⟨i, hi, rfl⟩
                    dsimp only [toF] at h2; rw [if_neg hvne, if_neg (by omega)] at h2
                    have := hH1_lt_b2 _ (htri_H1 h2); omega
              rw [hveq] at h2; exact Or.inl ⟨huw', h2⟩
            · have hvw' : v = w' := htoF_inj hv (by dsimp [G_dw, GraphIso.deltaWyeGraph]; simp) (h1.trans (by dsimp [toF]; simp))
              have hune : u ≠ w' := fun h => by
                subst h; dsimp only [toF] at h2; rw [if_pos rfl] at h2; exact hw (htri_H1 h2)
              have hueq : toF u = u := by
                rcases List.mem_cons.mp hu with rfl | hu1
                · exact False.elim (hune rfl)
                · rcases List.mem_append.mp hu1 with huH' | huB
                  · dsimp only [toF]; rw [if_neg hune, if_pos (lt_freshNat_of_mem huH')]
                  · rcases List.mem_map.mp huB with ⟨i, hi, rfl⟩
                    dsimp only [toF] at h2; rw [if_neg hune, if_neg (by omega)] at h2
                    have := hH1_lt_b2 _ (htri_H1 h2); omega
              rw [hueq] at h2; exact Or.inr (Or.inl ⟨hvw', h2⟩)
            · have ⟨hu2, hv2⟩ := H₁.G.supported hG
              have hueq : toF u = u := by
                rcases List.mem_cons.mp hu with rfl | hu1
                · dsimp only [toF] at hu2; rw [if_pos rfl] at hu2; exact False.elim (hw hu2)
                · rcases List.mem_append.mp hu1 with huH' | huB
                  · have h1 : u ≠ w' := fun h => hw'_not_H1 (h ▸ huH')
                    dsimp only [toF]; rw [if_neg h1, if_pos (lt_freshNat_of_mem huH')]
                  · rcases List.mem_map.mp huB with ⟨i, hi, rfl⟩
                    have h1 : i + b1 ≠ w' := hw'_not_bot i (List.mem_range.mp hi)
                    dsimp only [toF] at hu2; rw [if_neg h1, if_neg (by omega)] at hu2
                    have := hH1_lt_b2 _ hu2; omega
              have hveq : toF v = v := by
                rcases List.mem_cons.mp hv with rfl | hv1
                · dsimp only [toF] at hv2; rw [if_pos rfl] at hv2; exact False.elim (hw hv2)
                · rcases List.mem_append.mp hv1 with hvH' | hvB
                  · have h1 : v ≠ w' := fun h => hw'_not_H1 (h ▸ hvH')
                    dsimp only [toF]; rw [if_neg h1, if_pos (lt_freshNat_of_mem hvH')]
                  · rcases List.mem_map.mp hvB with ⟨i, hi, rfl⟩
                    have h1 : i + b1 ≠ w' := hw'_not_bot i (List.mem_range.mp hi)
                    dsimp only [toF] at hv2; rw [if_neg h1, if_neg (by omega)] at hv2
                    have := hH1_lt_b2 _ hv2; omega
              rw [hueq, hveq] at hG hnt
              exact Or.inr (Or.inr ⟨Or.inl hG, hnt⟩)
            · have hu' : u = layerVert H₁ k swap r s1 :=
                htoF_inj hu (List.mem_cons_of_mem w' (layerVert_mem_gluePos H₁ k swap r (by omega) s1))
                  (h1.trans (hlayer r (by omega) s1).symm)
              have hv' : v = layerVert H₁ k swap (r + 1) s2 :=
                htoF_inj hv (List.mem_cons_of_mem w' (layerVert_mem_gluePos H₁ k swap (r + 1) (by omega) s2))
                  (h2.trans (hlayer (r + 1) (by omega) s2).symm)
              have hbot : hbotAdj H₁ k swap u v :=
                ⟨fun h => hne (congrArg toF h), r, hr, s1, s2, Or.inl ⟨hu', hv'⟩⟩
              exact Or.inr (Or.inr ⟨Or.inr hbot, fun ⟨hus, hvs⟩ =>
                safeTriangle_not_hbotAdj hsafe hx hy hz hus hvs k swap hbot⟩)
            · have hv' : v = layerVert H₁ k swap r s1 :=
                htoF_inj hv (List.mem_cons_of_mem w' (layerVert_mem_gluePos H₁ k swap r (by omega) s1))
                  (h1.trans (hlayer r (by omega) s1).symm)
              have hu' : u = layerVert H₁ k swap (r + 1) s2 :=
                htoF_inj hu (List.mem_cons_of_mem w' (layerVert_mem_gluePos H₁ k swap (r + 1) (by omega) s2))
                  (h2.trans (hlayer (r + 1) (by omega) s2).symm)
              have hbot : hbotAdj H₁ k swap u v :=
                ⟨fun h => hne (congrArg toF h), r, hr, s1, s2, Or.inr ⟨hv', hu'⟩⟩
              exact Or.inr (Or.inr ⟨Or.inr hbot, fun ⟨hus, hvs⟩ =>
                safeTriangle_not_hbotAdj hsafe hx hy hz hus hvs k swap hbot⟩) }

/-- **Gluing Soundness (Multi-Step, $k \ge 1$):**
If `Safe4TermEquiv H₁ H₂`, then `glueTorus H₁ k swap` Y-Δ-Y-reaches a graph isomorphic to
`glueTorus H₂ k swap` for all $k \ge 1$ and `swap : Bool`. -/
theorem safe4TermEquiv_glue_sound {H₁ H₂ : FourTermGraph}
    (heq : Safe4TermEquiv H₁ H₂) (k : Nat) (hk : 1 ≤ k) (swap : Bool) :
    ∃ G₂, YDeltaReachable (glueTorus H₁ k swap) G₂ ∧ Nonempty (GraphIso G₂ (glueTorus H₂ k swap)) := by
  induction heq with
  | refl => exact ⟨glueTorus _ k swap, .refl, ⟨GraphIso.refl _⟩⟩
  | head hs _ ih =>
    rcases safe4TermStep_glue_sound hs k hk swap with ⟨G_mid, hr1, ⟨e1⟩⟩
    rcases ih with ⟨G_end, hr2, ⟨e2⟩⟩
    rcases transportYDeltaReachable e1.symm hr2 with ⟨G_end', hr2', ⟨e2'⟩⟩
    exact ⟨G_end', hr1.trans hr2', ⟨e2'.symm.trans e2⟩⟩

/-! #### Reduction of $k = 0$ to $k = 1$ via Minor Inclusion -/

/-- **Minor Inclusion ($k = 0 \preceq k = 1$):**
For EVERY 4-terminal graph `H` and orientation `swap`, `glueTorus H 0 swap` is a graph minor
of `glueTorus H 1 swap` (obtained by contracting at most 2 edges of $H_{\text{bot}}(1)$ and
deleting at most 1 edge). -/
theorem glueTorus_k0_isMinor_k1 (H : FourTermGraph) (swap : Bool) :
    IsMinor (glueTorus H 0 swap) (glueTorus H 1 swap) := by
  simp only [glueTorus, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
  let ta := if swap then H.b else H.a
  let tb := if swap then H.a else H.b
  have hta_mem : ta ∈ H.G.verts := by cases swap; exact H.ha; exact H.hb
  have htb_mem : tb ∈ H.G.verts := by cases swap; exact H.hb; exact H.ha
  let f1 (z : Nat) : Nat := if z = ta then H.u1 else z
  let f2 (z : Nat) : Nat := if f1 z = f1 tb then f1 H.v1 else f1 z
  have hf2_eq : ∀ z, glueZeroRep H.u1 H.v1 H.a H.b swap z = f2 z := fun _ => rfl
  let G1 := gluePos H 1 swap
  have hG1_verts : G1.verts = H.G.verts := by
    dsimp only [G1, gluePos]; simp
  have hG1_hbot : ∀ x y, hbotAdj H 1 swap x y ↔
      x ≠ y ∧ ((x ∈ [H.u1, H.v1] ∧ y ∈ [ta, tb]) ∨ (y ∈ [H.u1, H.v1] ∧ x ∈ [ta, tb])) := by
    intro x y
    dsimp only [hbotAdj]
    constructor
    · rintro ⟨hne, r, hr, s1, s2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hr0 : r = 0 := by omega
        subst hr0
        refine ⟨hne, Or.inl ⟨?_, ?_⟩⟩
        · cases s1 <;> simp [layerVert]
        · cases swap <;> cases s2 <;> simp [layerVert, ta, tb]
      · have hr0 : r = 0 := by omega
        subst hr0
        refine ⟨hne, Or.inr ⟨?_, ?_⟩⟩
        · cases s1 <;> simp [layerVert]
        · cases swap <;> cases s2 <;> simp [layerVert, ta, tb]
    · rintro ⟨hne, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
      · refine ⟨hne, 0, by omega, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact ⟨false, false, Or.inl ⟨by simp [layerVert], by cases swap <;> simp [layerVert, ta]⟩⟩
        · exact ⟨false, true, Or.inl ⟨by simp [layerVert], by cases swap <;> simp [layerVert, tb]⟩⟩
        · exact ⟨true, false, Or.inl ⟨by simp [layerVert], by cases swap <;> simp [layerVert, ta]⟩⟩
        · exact ⟨true, true, Or.inl ⟨by simp [layerVert], by cases swap <;> simp [layerVert, tb]⟩⟩
      · refine ⟨hne, 0, by omega, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hy with rfl | rfl <;> rcases hx with rfl | rfl
        · exact ⟨false, false, Or.inr ⟨by simp [layerVert], by cases swap <;> simp [layerVert, ta]⟩⟩
        · exact ⟨false, true, Or.inr ⟨by simp [layerVert], by cases swap <;> simp [layerVert, tb]⟩⟩
        · exact ⟨true, false, Or.inr ⟨by simp [layerVert], by cases swap <;> simp [layerVert, ta]⟩⟩
        · exact ⟨true, true, Or.inr ⟨by simp [layerVert], by cases swap <;> simp [layerVert, tb]⟩⟩
  -- Step 1: Contract (H.u1, ta) if H.u1 ≠ ta
  have hstep1 : ∃ G1a : ActiveGraph Nat,
      IsMinor G1a G1 ∧
      (∀ x, x ∈ G1a.verts ↔ ∃ p ∈ H.G.verts, f1 p = x) ∧
      (∀ x y, G1a.adj x y ↔
        x ≠ y ∧ ∃ p q, (H.G.adj p q ∨ hbotAdj H 1 swap p q) ∧ f1 p = x ∧ f1 q = y) := by
    by_cases huta : H.u1 = ta
    · refine ⟨G1, .refl, ?_, ?_⟩
      · intro x; rw [hG1_verts]
        have hf1_id : ∀ p, f1 p = p := fun p => by
          dsimp only [f1]; by_cases h : p = ta
          · rw [if_pos h]; exact huta.trans h.symm
          · rw [if_neg h]
        constructor
        · intro hx; exact ⟨x, hx, hf1_id x⟩
        · rintro ⟨p, hp, rfl⟩; rw [hf1_id]; exact hp
      · intro x y
        have hf1_id : ∀ p, f1 p = p := fun p => by
          dsimp only [f1]; by_cases h : p = ta
          · rw [if_pos h]; exact huta.trans h.symm
          · rw [if_neg h]
        constructor
        · intro h; exact ⟨fun heq => G1.loopless x (heq ▸ h), x, y, h, hf1_id x, hf1_id y⟩
        · rintro ⟨_, p, q, h, hp, hq⟩; rw [hf1_id] at hp hq; subst hp; subst hq; exact h
    · have hu1_G1 : H.u1 ∈ G1.verts := by rw [hG1_verts]; exact H.hu1
      have hadj_uta : G1.adj H.u1 ta :=
        Or.inr ((hG1_hbot H.u1 ta).mpr ⟨huta, Or.inl ⟨by simp, by simp⟩⟩)
      refine ⟨G1.contractEdge H.u1 ta hu1_G1 huta,
        ReflTransGen.single (MinorStep.contractEdge G1 H.u1 ta hu1_G1 huta hadj_uta), ?_, ?_⟩
      · intro x
        dsimp only [contractEdge]
        rw [mem_erase_of_nodup_iff G1.nodup, hG1_verts]
        constructor
        · rintro ⟨hxta, hxH⟩; exact ⟨x, hxH, by dsimp [f1]; simp [hxta]⟩
        · rintro ⟨p, hpH, rfl⟩
          dsimp only [f1]; by_cases hpta : p = ta
          · rw [if_pos hpta]; exact ⟨huta, H.hu1⟩
          · rw [if_neg hpta]; exact ⟨hpta, hpH⟩
      · intro x y
        dsimp only [contractEdge, G1, gluePos]
        constructor
        · rintro ⟨hxta, hyta, hxy, hG | ⟨rfl, hta_y⟩ | ⟨rfl, hta_x⟩⟩
          · exact ⟨hxy, x, y, hG, by dsimp [f1]; simp [hxta], by dsimp [f1]; simp [hyta]⟩
          · exact ⟨hxy, ta, y, hta_y, by dsimp [f1]; simp, by dsimp [f1]; simp [hyta]⟩
          · exact ⟨hxy, x, ta, (gluePos H 1 swap).symm hta_x, by dsimp [f1]; simp [hxta], by dsimp [f1]; simp⟩
        · rintro ⟨hxy, p, q, hpq, rfl, rfl⟩
          have hf1_ne : ∀ z, f1 z ≠ ta := fun z => by
            dsimp [f1]; by_cases h : z = ta
            · rw [if_pos h]; exact huta
            · rw [if_neg h]; exact h
          refine ⟨hf1_ne p, hf1_ne q, hxy, ?_⟩
          dsimp only [f1] at hxy ⊢
          by_cases hp : p = ta <;> by_cases hq : q = ta
          · rw [if_pos hp, if_pos hq] at hxy; exact False.elim (hxy rfl)
          · rw [if_pos hp, if_neg hq]; subst hp; exact Or.inr (Or.inl ⟨rfl, hpq⟩)
          · rw [if_neg hp, if_pos hq]; subst hq; exact Or.inr (Or.inr ⟨rfl, (gluePos H 1 swap).symm hpq⟩)
          · rw [if_neg hp, if_neg hq]; exact Or.inl hpq
  rcases hstep1 with ⟨G1a, hm1a, hverts1a, hadj1a⟩
  -- Step 2: Contract (f1 H.v1, f1 tb) in G1a if f1 H.v1 ≠ f1 tb
  have hstep2 : ∃ G1b : ActiveGraph Nat,
      IsMinor G1b G1a ∧
      (∀ x, x ∈ G1b.verts ↔ ∃ p ∈ H.G.verts, f2 p = x) ∧
      (∀ x y, G1b.adj x y ↔
        x ≠ y ∧ ∃ p q, (H.G.adj p q ∨ hbotAdj H 1 swap p q) ∧ f2 p = x ∧ f2 q = y) := by
    by_cases hvtb : f1 H.v1 = f1 tb
    · refine ⟨G1a, .refl, ?_, ?_⟩
      · intro x; rw [hverts1a]
        have hf2_eq1 : ∀ p, f2 p = f1 p := fun p => by
          dsimp only [f2]; by_cases h : f1 p = f1 tb
          · rw [if_pos h]; exact hvtb.trans h.symm
          · rw [if_neg h]
        simp only [hf2_eq1]
      · intro x y; rw [hadj1a]
        have hf2_eq1 : ∀ p, f2 p = f1 p := fun p => by
          dsimp only [f2]; by_cases h : f1 p = f1 tb
          · rw [if_pos h]; exact hvtb.trans h.symm
          · rw [if_neg h]
        simp only [hf2_eq1]
    · have hv1_G1a : f1 H.v1 ∈ G1a.verts := (hverts1a _).mpr ⟨H.v1, H.hv1, rfl⟩
      have hv_ne_tb : H.v1 ≠ tb := fun h => hvtb (congrArg f1 h)
      have hadj_vtb : G1a.adj (f1 H.v1) (f1 tb) :=
        (hadj1a _ _).mpr ⟨hvtb, H.v1, tb,
          Or.inr ((hG1_hbot H.v1 tb).mpr ⟨hv_ne_tb, Or.inl ⟨by simp, by simp⟩⟩), rfl, rfl⟩
      refine ⟨G1a.contractEdge (f1 H.v1) (f1 tb) hv1_G1a hvtb,
        ReflTransGen.single (MinorStep.contractEdge G1a (f1 H.v1) (f1 tb) hv1_G1a hvtb hadj_vtb), ?_, ?_⟩
      · intro x
        dsimp only [contractEdge]
        rw [mem_erase_of_nodup_iff G1a.nodup, hverts1a]
        constructor
        · rintro ⟨hxtb, p, hpH, rfl⟩
          exact ⟨p, hpH, by dsimp [f2]; simp [hxtb]⟩
        · rintro ⟨p, hpH, rfl⟩
          dsimp only [f2]; by_cases hptb : f1 p = f1 tb
          · rw [if_pos hptb]; exact ⟨hvtb, H.v1, H.hv1, rfl⟩
          · rw [if_neg hptb]; exact ⟨hptb, p, hpH, rfl⟩
      · intro x y
        dsimp only [contractEdge]
        rw [hadj1a, hadj1a, hadj1a]
        constructor
        · rintro ⟨hxtb, hytb, hxy, ⟨_, p, q, hpq, hp, hq⟩ | ⟨rfl, _, p, q, hpq, hp, hq⟩ | ⟨rfl, _, p, q, hpq, hp, hq⟩⟩
          · exact ⟨hxy, p, q, hpq, by dsimp [f2]; rw [hp, if_neg hxtb], by dsimp [f2]; rw [hq, if_neg hytb]⟩
          · exact ⟨hxy, p, q, hpq, by dsimp [f2]; rw [hp, if_pos rfl], by dsimp [f2]; rw [hq, if_neg hytb]⟩
          · exact ⟨hxy, q, p, (gluePos H 1 swap).symm hpq, by dsimp [f2]; rw [hq, if_neg hxtb], by dsimp [f2]; rw [hp, if_pos rfl]⟩
        · rintro ⟨hxy, p, q, hpq, rfl, rfl⟩
          have hf2_ne : ∀ z, f2 z ≠ f1 tb := fun z => by
            dsimp [f2]; by_cases h : f1 z = f1 tb
            · rw [if_pos h]; exact hvtb
            · rw [if_neg h]; exact h
          refine ⟨hf2_ne p, hf2_ne q, hxy, ?_⟩
          dsimp only [f2] at hxy ⊢
          by_cases hp : f1 p = f1 tb <;> by_cases hq : f1 q = f1 tb
          · rw [if_pos hp, if_pos hq] at hxy; exact False.elim (hxy rfl)
          · rw [if_pos hp, if_neg hq]
            exact Or.inr (Or.inl ⟨rfl, fun h => hq h.symm, p, q, hpq, hp, rfl⟩)
          · rw [if_neg hp, if_pos hq]
            exact Or.inr (Or.inr ⟨rfl, fun h => hp h.symm, q, p, (gluePos H 1 swap).symm hpq, hq, rfl⟩)
          · rw [if_neg hp, if_neg hq] at hxy ⊢
            exact Or.inl ⟨hxy, p, q, hpq, rfl, rfl⟩
  rcases hstep2 with ⟨G1b, hm1b, hverts1b, hadj1b⟩
  -- Step 3: Any extra edge in G1b not in glueZero H swap MUST be (f2 H.u1, f2 H.v1)!
  have hf2_ta : f2 ta = f2 H.u1 := by dsimp only [f2, f1]; simp
  have hf2_tb : f2 tb = f2 H.v1 := by dsimp only [f2]; simp
  have hbot_image : ∀ p q, hbotAdj H 1 swap p q → f2 p ≠ f2 q →
      (f2 p = f2 H.u1 ∧ f2 q = f2 H.v1) ∨ (f2 p = f2 H.v1 ∧ f2 q = f2 H.u1) := by
    intro p q hbot hne
    rcases (hG1_hbot p q).mp hbot with ⟨_, ⟨hp, hq⟩ | ⟨hq, hp⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · rw [hf2_ta] at hne; exact False.elim (hne rfl)
      · rw [hf2_tb]; exact Or.inl ⟨rfl, rfl⟩
      · rw [hf2_ta]; exact Or.inr ⟨rfl, rfl⟩
      · rw [hf2_tb] at hne; exact False.elim (hne rfl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · rw [hf2_ta] at hne; exact False.elim (hne rfl)
      · rw [hf2_ta]; exact Or.inl ⟨rfl, rfl⟩
      · rw [hf2_tb]; exact Or.inr ⟨rfl, rfl⟩
      · rw [hf2_tb] at hne; exact False.elim (hne rfl)
  by_cases huv_in_zero : (glueZero H swap).adj (f2 H.u1) (f2 H.v1)
  · -- G1b is already isomorphic to glueZero H swap!
    have hiso : GraphIso G1b (glueZero H swap) :=
      GraphIso.ofSameVerts
        (fun x => by
          rw [hverts1b]; dsimp only [glueZero]
          rw [mem_dedupList, List.mem_map]; rfl)
        (fun {x y} _ _ => by
          rw [hadj1b]; dsimp only [glueZero]
          constructor
          · rintro ⟨hxy, p, q, hG | hbot, rfl, rfl⟩
            · exact ⟨hxy, p, q, hG, rfl, rfl⟩
            · rcases hbot_image p q hbot hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]; exact huv_in_zero
              · rw [h1, h2]; exact (glueZero H swap).symm huv_in_zero
          · rintro ⟨hxy, p, q, hG, hp, hq⟩
            exact ⟨hxy, p, q, Or.inl hG, hp, hq⟩)
    exact hm1a.trans (hm1b.trans (ReflTransGen.single (MinorStep.iso hiso)))
  · -- Delete the single edge (f2 H.u1, f2 H.v1) from G1b!
    let G1c := G1b.deleteEdge (f2 H.u1) (f2 H.v1)
    have hm1c : IsMinor G1c G1b := ReflTransGen.single (MinorStep.delEdge G1b (f2 H.u1) (f2 H.v1))
    have hiso : GraphIso G1c (glueZero H swap) :=
      GraphIso.ofSameVerts
        (fun x => by
          dsimp only [G1c, deleteEdge]
          rw [hverts1b]; dsimp only [glueZero]
          rw [mem_dedupList, List.mem_map]; rfl)
        (fun {x y} _ _ => by
          dsimp only [G1c, deleteEdge]
          rw [hadj1b]; dsimp only [glueZero]
          constructor
          · rintro ⟨⟨hxy, p, q, hG | hbot, rfl, rfl⟩, hne_uv⟩
            · exact ⟨hxy, p, q, hG, rfl, rfl⟩
            · exact False.elim (hne_uv (hbot_image p q hbot hxy))
          · rintro ⟨hxy, p, q, hG, hp, hq⟩
            refine ⟨⟨hxy, p, q, Or.inl hG, hp, hq⟩, ?_⟩
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact huv_in_zero ⟨hxy, p, q, hG, hp, hq⟩
            · exact huv_in_zero ⟨hxy.symm, q, p, H.G.symm hG, hq, hp⟩)
    exact hm1a.trans (hm1b.trans (hm1c.trans (ReflTransGen.single (MinorStep.iso hiso))))

/-! ### Section 5: Executable Finite Graph Representation (`FGraph`, `F4Term`) & Certified Checkers -/

/-- Decidable finite graph representation for fast kernel `decide` verification. -/
structure FGraph where
  verts : List Nat
  edges : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Decidable symmetric, loopless adjacency on `FGraph`. -/
def fAdj (g : FGraph) (u v : Nat) : Bool :=
  u != v && g.verts.contains u && g.verts.contains v &&
    g.edges.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

theorem fAdj_symm (g : FGraph) {u v : Nat} (h : fAdj g u v = true) : fAdj g v u = true := by
  simp only [fAdj, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨hne, hu⟩, hv⟩, ⟨p, hp, h1 | h2⟩⟩
  · exact ⟨⟨⟨hne.symm, hv⟩, hu⟩, ⟨p, hp, Or.inr h1⟩⟩
  · exact ⟨⟨⟨hne.symm, hv⟩, hu⟩, ⟨p, hp, Or.inl h2⟩⟩

theorem fAdj_loopless (g : FGraph) (u : Nat) : ¬ (fAdj g u u = true) := by
  simp [fAdj]

/-- Convert `FGraph` to `ActiveGraph Nat` (using `dedupList g.verts` for `nodup`). -/
def fToActive (g : FGraph) : ActiveGraph Nat where
  verts := dedupList g.verts
  nodup := dedupList_nodup g.verts
  adj u v := fAdj g u v = true
  symm h := fAdj_symm g h
  loopless := fAdj_loopless g
  supported h := by
    simp only [fAdj, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    exact ⟨mem_dedupList.mpr h.1.1.2, mem_dedupList.mpr h.1.2⟩

/-- Decidable check that `l` has no duplicate elements. -/
def isNodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && isNodupBool xs

theorem isNodupBool_sound {l : List Nat} (h : isNodupBool l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

/-- Decidable check for `HasExactNeighbors v S` on `FGraph`. -/
def fHasExactNbrs (g : FGraph) (v : Nat) (S : List Nat) : Bool :=
  g.verts.all (fun u => fAdj g v u == S.contains u) && S.all (fun u => g.verts.contains u)

theorem fHasExactNbrs_sound {g : FGraph} {v : Nat} {S : List Nat}
    (h : fHasExactNbrs g v S = true) : (fToActive g).HasExactNeighbors v S := by
  simp only [fHasExactNbrs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    List.contains_eq_mem, decide_eq_true_eq] at h
  intro u
  dsimp only [fToActive]
  by_cases hu : u ∈ g.verts
  · have h1 := h.1 u hu
    rw [h1]; simp
  · constructor
    · intro hadj
      simp only [fAdj, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hadj
      exact False.elim (hu hadj.1.2)
    · intro huS
      exact False.elim (hu (h.2 u huS))

def fDelVertex (g : FGraph) (v : Nat) : FGraph :=
  { verts := g.verts.erase v
    edges := g.edges.filter (fun p => p.1 != v && p.2 != v) }

def fDelConnect (g : FGraph) (v : Nat) (S : List Nat) : FGraph :=
  { verts := g.verts.erase v
    edges := g.edges.filter (fun p => p.1 != v && p.2 != v) ++
      S.flatMap (fun a => S.map (fun b => (a, b))) }

def fDeltaWye (g : FGraph) (w x y z : Nat) : FGraph :=
  { verts := w :: g.verts
    edges := [(w, x), (w, y), (w, z)] ++
      g.edges.filter (fun p => p.1 != w && p.2 != w && !([x, y, z].contains p.1 && [x, y, z].contains p.2)) }

private def iso_fDelVertex (g : FGraph) (v : Nat) (hnd : g.verts.Nodup) :
    GraphIso ((fToActive g).deleteVertex v) (fToActive (fDelVertex g v)) := by
  have hmem : ∀ u, u ∈ (dedupList g.verts).erase v ↔ u ∈ dedupList (g.verts.erase v) := by
    intro u
    rw [mem_erase_of_nodup_iff (dedupList_nodup g.verts), mem_dedupList, mem_dedupList,
        mem_erase_of_nodup_iff hnd]
  apply GraphIso.ofSameVerts hmem
  intro x y hx hy
  dsimp only [deleteVertex, fToActive, fDelVertex] at hx hy ⊢
  have hx' := (mem_erase_of_nodup_iff (dedupList_nodup g.verts)).mp hx
  have hy' := (mem_erase_of_nodup_iff (dedupList_nodup g.verts)).mp hy
  simp only [fAdj, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_filter,
    mem_erase_of_nodup_iff hnd]
  constructor
  · rintro ⟨hxv, hyv, ⟨⟨⟨hxy, hxg⟩, hyg⟩, ⟨p, hp, hmatch⟩⟩⟩
    refine ⟨⟨⟨hxy, ⟨hxv, hxg⟩⟩, ⟨hyv, hyg⟩⟩, ⟨p, ⟨hp, ?_⟩, hmatch⟩⟩
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hxv, hyv⟩
    · exact ⟨hyv, hxv⟩
  · rintro ⟨⟨⟨hxy, ⟨hxv, hxg⟩⟩, ⟨hyv, hyg⟩⟩, ⟨p, ⟨hp, _⟩, hmatch⟩⟩
    exact ⟨hxv, hyv, ⟨⟨⟨hxy, hxg⟩, hyg⟩, ⟨p, hp, hmatch⟩⟩⟩

private def iso_fDelConnect (g : FGraph) (v : Nat) (S : List Nat)
    (hnd : g.verts.Nodup) (hS : ∀ u ∈ S, u ∈ (fToActive g).verts.erase v) :
    GraphIso ((fToActive g).deleteVertexAndConnect v S hS) (fToActive (fDelConnect g v S)) := by
  have hmem : ∀ u, u ∈ (dedupList g.verts).erase v ↔ u ∈ dedupList (g.verts.erase v) := by
    intro u
    rw [mem_erase_of_nodup_iff (dedupList_nodup g.verts), mem_dedupList, mem_dedupList,
        mem_erase_of_nodup_iff hnd]
  apply GraphIso.ofSameVerts hmem
  intro x y hx hy
  dsimp only [deleteVertexAndConnect, fToActive, fDelConnect] at hx hy ⊢
  have hx' := (mem_erase_of_nodup_iff (dedupList_nodup g.verts)).mp hx
  have hy' := (mem_erase_of_nodup_iff (dedupList_nodup g.verts)).mp hy
  have hxg : x ∈ g.verts := mem_dedupList.mp hx'.2
  have hyg : y ∈ g.verts := mem_dedupList.mp hy'.2
  simp only [fAdj, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_append, List.mem_filter,
    List.mem_flatMap, List.mem_map, mem_erase_of_nodup_iff hnd]
  constructor
  · rintro (⟨hxv, hyv, ⟨⟨⟨hxy, _⟩, _⟩, ⟨p, hp, hmatch⟩⟩⟩ | ⟨hxy, hxS, hyS⟩)
    · refine ⟨⟨⟨hxy, ⟨hxv, hxg⟩⟩, ⟨hyv, hyg⟩⟩, ⟨p, Or.inl ⟨hp, ?_⟩, hmatch⟩⟩
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hxv, hyv⟩
      · exact ⟨hyv, hxv⟩
    · exact ⟨⟨⟨hxy, ⟨hx'.1, hxg⟩⟩, ⟨hy'.1, hyg⟩⟩,
        ⟨(x, y), Or.inr ⟨x, hxS, y, hyS, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨⟨⟨hxy, ⟨hxv, _⟩⟩, ⟨hyv, _⟩⟩, ⟨p, ⟨hp, _⟩ | ⟨a, haS, b, hbS, rfl⟩, hmatch⟩⟩
    · exact Or.inl ⟨hxv, hyv, ⟨⟨⟨hxy, hxg⟩, hyg⟩, ⟨p, hp, hmatch⟩⟩⟩
    · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hxy, haS, hbS⟩
      · exact Or.inr ⟨hxy, hbS, haS⟩

private def iso_fDeltaWye (g : FGraph) (w x y z : Nat)
    (hw : w ∉ (fToActive g).verts)
    (hx : x ∈ (fToActive g).verts) (hy : y ∈ (fToActive g).verts) (hz : z ∈ (fToActive g).verts) :
    GraphIso (GraphIso.deltaWyeGraph (fToActive g) w x y z hw hx hy hz)
      (fToActive (fDeltaWye g w x y z)) := by
  have hwg : w ∉ g.verts := fun h => hw (mem_dedupList.mpr h)
  have hxg : x ∈ g.verts := mem_dedupList.mp hx
  have hyg : y ∈ g.verts := mem_dedupList.mp hy
  have hzg : z ∈ g.verts := mem_dedupList.mp hz
  have htri_in : ∀ {u}, u ∈ [x, y, z] → u ∈ g.verts := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hmem : ∀ u, u ∈ w :: dedupList g.verts ↔ u ∈ dedupList (w :: g.verts) := by
    intro u; rw [List.mem_cons, mem_dedupList, mem_dedupList, List.mem_cons]
  apply GraphIso.ofSameVerts hmem
  intro u v hu hv
  dsimp only [GraphIso.deltaWyeGraph, fToActive, fDeltaWye] at hu hv ⊢
  have hu' : u = w ∨ u ∈ g.verts := by
    rw [List.mem_cons, mem_dedupList] at hu; exact hu
  have hv' : v = w ∨ v ∈ g.verts := by
    rw [List.mem_cons, mem_dedupList] at hv; exact hv
  simp only [fAdj, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  constructor
  · rintro (⟨huw, hvs⟩ | ⟨hvw, hus⟩ | ⟨⟨⟨⟨huv, hug⟩, hvg⟩, ⟨p, hp, hmatch⟩⟩, hnt⟩)
    · subst huw
      have hvs' : v ∈ [x, y, z] := by simpa using hvs
      have hne : u ≠ v := fun h => hwg (h ▸ htri_in hvs')
      refine ⟨⟨⟨hne, hu'⟩, hv'⟩, ?_⟩
      rcases hvs with rfl | rfl | rfl
      · exact ⟨(u, v), Or.inl (Or.inl rfl), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(u, v), Or.inl (Or.inr (Or.inl rfl)), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(u, v), Or.inl (Or.inr (Or.inr rfl)), Or.inl ⟨rfl, rfl⟩⟩
    · subst hvw
      have hus' : u ∈ [x, y, z] := by simpa using hus
      have hne : u ≠ v := fun h => hwg (h ▸ htri_in hus')
      refine ⟨⟨⟨hne, hu'⟩, hv'⟩, ?_⟩
      rcases hus with rfl | rfl | rfl
      · exact ⟨(v, u), Or.inl (Or.inl rfl), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨(v, u), Or.inl (Or.inr (Or.inl rfl)), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨(v, u), Or.inl (Or.inr (Or.inr rfl)), Or.inr ⟨rfl, rfl⟩⟩
    · have huw : u ≠ w := fun h => hwg (h ▸ hug)
      have hvw : v ≠ w := fun h => hwg (h ▸ hvg)
      refine ⟨⟨⟨huv, hu'⟩, hv'⟩, ⟨p, Or.inr ⟨hp, ⟨?_, ?_⟩, ?_⟩, hmatch⟩⟩
      · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · have hnot : ¬ ((p.1 = x ∨ p.1 = y ∨ p.1 = z) ∧ (p.2 = x ∨ p.2 = y ∨ p.2 = z)) := by
          rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnt
          · exact fun h => hnt ⟨h.2, h.1⟩
        by_cases hp1 : p.1 = x ∨ p.1 = y ∨ p.1 = z
        · exact Or.inr (fun hp2 => hnot ⟨hp1, hp2⟩)
        · exact Or.inl hp1
  · rintro ⟨⟨⟨huv, _⟩, _⟩, ⟨p, (rfl | rfl | rfl) | ⟨hp, ⟨hp1w, hp2w⟩, hfilt⟩, hmatch⟩⟩
    · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
    · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
    · have huw : u ≠ w := by rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hvw : v ≠ w := by rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hug : u ∈ g.verts := hu'.resolve_left huw
      have hvg : v ∈ g.verts := hv'.resolve_left hvw
      have hnt : ¬ ((u = x ∨ u = y ∨ u = z) ∧ (v = x ∨ v = y ∨ v = z)) := by
        rintro ⟨huS, hvS⟩
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hfilt with h1 | h2
          · exact h1 huS
          · exact h2 hvS
        · rcases hfilt with h1 | h2
          · exact h1 hvS
          · exact h2 huS
      exact Or.inr (Or.inr ⟨⟨⟨⟨huv, hug⟩, hvg⟩, ⟨p, hp, hmatch⟩⟩, hnt⟩)

/-- Executable 4-terminal graph for the 26 automaton states and transition checking. -/
structure F4Term where
  g : FGraph
  u1 : Nat
  v1 : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- Decidable validity check for `F4Term`. -/
def f4Valid (H : F4Term) : Bool :=
  isNodupBool H.g.verts &&
  H.g.verts.contains H.u1 && H.g.verts.contains H.v1 &&
  H.g.verts.contains H.a && H.g.verts.contains H.b &&
  H.u1 != H.v1 && H.a != H.b

/-- Convert a valid `F4Term` to `FourTermGraph`. -/
def f4ToFourTerm (H : F4Term) (h : f4Valid H = true) : FourTermGraph := by
  have h' := h
  simp only [f4Valid, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h'
  exact {
    G := fToActive H.g
    u1 := H.u1, v1 := H.v1, a := H.a, b := H.b
    hu1 := mem_dedupList.mpr h'.1.1.1.1.1.2
    hv1 := mem_dedupList.mpr h'.1.1.1.1.2
    ha := mem_dedupList.mpr h'.1.1.1.2
    hb := mem_dedupList.mpr h'.1.1.2
    huv := h'.1.2
    hab := h'.2
  }

/-- Executable `applyOp` on `F4Term`. -/
def fApplyOp (H : F4Term) : Op → F4Term
  | .whitePinch =>
    { H with g := { H.g with edges := (H.a, H.b) :: H.g.edges } }
  | .blackPinchA =>
    let w := freshNat H.g.verts
    { H with
      g := { verts := w :: H.g.verts
             edges := (H.a, w) :: H.g.edges.filter (fun p => p.1 != w && p.2 != w) }
      a := w }
  | .blackPinchB =>
    let w := freshNat H.g.verts
    { H with
      g := { verts := w :: H.g.verts
             edges := (H.b, w) :: H.g.edges.filter (fun p => p.1 != w && p.2 != w) }
      b := w }

private theorem dedupList_eq_of_nodup {l : List Nat} (hnd : l.Nodup) : dedupList l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have h1 := List.nodup_cons.mp hnd
    dsimp only [dedupList]
    rw [if_neg h1.1, ih h1.2]

private theorem f4Valid_applyOp {H : F4Term} (h : f4Valid H = true) (op : Op) :
    f4Valid (fApplyOp H op) = true := by
  have h' := h
  simp only [f4Valid, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h'
  cases op with
  | whitePinch => exact h
  | blackPinchA =>
    have hw : freshNat H.g.verts ∉ H.g.verts := freshNat_not_mem H.g.verts
    simp only [fApplyOp, f4Valid, isNodupBool, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq, bne_iff_ne, List.mem_cons]
    exact ⟨⟨⟨⟨⟨⟨⟨hw, h'.1.1.1.1.1.1⟩, Or.inr h'.1.1.1.1.1.2⟩, Or.inr h'.1.1.1.1.2⟩,
      Or.inl trivial⟩, Or.inr h'.1.1.2⟩, h'.1.2⟩, fun heq => hw (heq ▸ h'.1.1.2)⟩
  | blackPinchB =>
    have hw : freshNat H.g.verts ∉ H.g.verts := freshNat_not_mem H.g.verts
    simp only [fApplyOp, f4Valid, isNodupBool, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq, bne_iff_ne, List.mem_cons]
    exact ⟨⟨⟨⟨⟨⟨⟨hw, h'.1.1.1.1.1.1⟩, Or.inr h'.1.1.1.1.1.2⟩, Or.inr h'.1.1.1.1.2⟩,
      Or.inr h'.1.1.1.2⟩, Or.inl trivial⟩, h'.1.2⟩, fun heq => hw (heq ▸ h'.1.1.1.2)⟩

/-- `applyOp` on `FourTermGraph` agrees (up to `Safe4TermStep.iso`) with `fApplyOp` on `F4Term`. -/
theorem safe4TermStep_applyOp_f4 {H : F4Term} (h : f4Valid H = true) (op : Op) :
    Safe4TermStep (applyOp (f4ToFourTerm H h) op)
      (f4ToFourTerm (fApplyOp H op) (f4Valid_applyOp h op)) := by
  have h' := h
  simp only [f4Valid, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h'
  have hnd : H.g.verts.Nodup := isNodupBool_sound h'.1.1.1.1.1.1
  have hdedup : dedupList H.g.verts = H.g.verts := dedupList_eq_of_nodup hnd
  cases op with
  | whitePinch =>
    refine Safe4TermStep.iso (GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} _ _ => ?_)) rfl rfl rfl rfl
    dsimp only [applyOp, addEdgeGraph, f4ToFourTerm, fApplyOp, fToActive]
    simp only [fAdj, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
      List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro (⟨⟨⟨hne, hx⟩, hy⟩, ⟨p, hp, hmatch⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨hne, hx⟩, hy⟩, ⟨p, Or.inr hp, hmatch⟩⟩
      · exact ⟨⟨⟨h'.2, h'.1.1.1.2⟩, h'.1.1.2⟩, ⟨(H.a, H.b), Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨⟨⟨h'.2.symm, h'.1.1.2⟩, h'.1.1.1.2⟩, ⟨(H.a, H.b), Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
    · rintro ⟨⟨⟨hne, hx⟩, hy⟩, ⟨p, rfl | hp, hmatch⟩⟩
      · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl ⟨⟨⟨hne, hx⟩, hy⟩, ⟨p, hp, hmatch⟩⟩
  | blackPinchA =>
    have hw : freshNat H.g.verts ∉ H.g.verts := freshNat_not_mem H.g.verts
    have hfresh_eq : freshNat (f4ToFourTerm H h).G.verts = freshNat H.g.verts := by
      dsimp only [f4ToFourTerm, fToActive]; rw [hdedup]
    refine Safe4TermStep.iso
      (GraphIso.ofSameVerts
        (fun x => by
          dsimp only [applyOp, addPendantGraph, f4ToFourTerm, fApplyOp, fToActive]
          rw [hdedup, dedupList_eq_of_nodup (List.nodup_cons.mpr ⟨hw, hnd⟩)])
        (fun {x y} _ _ => by
          dsimp only [applyOp, addPendantGraph, f4ToFourTerm, fApplyOp, fToActive]
          rw [hdedup]
          simp only [fAdj, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
            List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_cons, List.mem_filter]
          constructor
          · rintro (⟨⟨⟨hne, hx⟩, hy⟩, ⟨p, hp, hmatch⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · have hxw : x ≠ freshNat H.g.verts := fun h => hw (h ▸ hx)
              have hyw : y ≠ freshNat H.g.verts := fun h => hw (h ▸ hy)
              refine ⟨⟨⟨hne, Or.inr hx⟩, Or.inr hy⟩, ⟨p, Or.inr ⟨hp, ?_, ?_⟩, hmatch⟩⟩
              · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            · exact ⟨⟨⟨fun h => hw (h ▸ h'.1.1.1.2), Or.inr h'.1.1.1.2⟩, Or.inl rfl⟩,
                ⟨(H.a, freshNat H.g.verts), Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
            · exact ⟨⟨⟨fun h => hw (h ▸ h'.1.1.1.2), Or.inl rfl⟩, Or.inr h'.1.1.1.2⟩,
                ⟨(H.a, freshNat H.g.verts), Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
          · rintro ⟨⟨⟨hne, hx⟩, hy⟩, ⟨p, rfl | ⟨hp, hp1, hp2⟩, hmatch⟩⟩
            · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · have hxw : x ≠ freshNat H.g.verts := by rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              have hyw : y ≠ freshNat H.g.verts := by rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              exact Or.inl ⟨⟨⟨hne, hx.resolve_left hxw⟩, hy.resolve_left hyw⟩, ⟨p, hp, hmatch⟩⟩))
      rfl rfl hfresh_eq rfl
  | blackPinchB =>
    have hw : freshNat H.g.verts ∉ H.g.verts := freshNat_not_mem H.g.verts
    have hfresh_eq : freshNat (f4ToFourTerm H h).G.verts = freshNat H.g.verts := by
      dsimp only [f4ToFourTerm, fToActive]; rw [hdedup]
    refine Safe4TermStep.iso
      (GraphIso.ofSameVerts
        (fun x => by
          dsimp only [applyOp, addPendantGraph, f4ToFourTerm, fApplyOp, fToActive]
          rw [hdedup, dedupList_eq_of_nodup (List.nodup_cons.mpr ⟨hw, hnd⟩)])
        (fun {x y} _ _ => by
          dsimp only [applyOp, addPendantGraph, f4ToFourTerm, fApplyOp, fToActive]
          rw [hdedup]
          simp only [fAdj, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
            List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_cons, List.mem_filter]
          constructor
          · rintro (⟨⟨⟨hne, hx⟩, hy⟩, ⟨p, hp, hmatch⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · have hxw : x ≠ freshNat H.g.verts := fun h => hw (h ▸ hx)
              have hyw : y ≠ freshNat H.g.verts := fun h => hw (h ▸ hy)
              refine ⟨⟨⟨hne, Or.inr hx⟩, Or.inr hy⟩, ⟨p, Or.inr ⟨hp, ?_, ?_⟩, hmatch⟩⟩
              · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            · exact ⟨⟨⟨fun h => hw (h ▸ h'.1.1.2), Or.inr h'.1.1.2⟩, Or.inl rfl⟩,
                ⟨(H.b, freshNat H.g.verts), Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
            · exact ⟨⟨⟨fun h => hw (h ▸ h'.1.1.2), Or.inl rfl⟩, Or.inr h'.1.1.2⟩,
                ⟨(H.b, freshNat H.g.verts), Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
          · rintro ⟨⟨⟨hne, hx⟩, hy⟩, ⟨p, rfl | ⟨hp, hp1, hp2⟩, hmatch⟩⟩
            · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · have hxw : x ≠ freshNat H.g.verts := by rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              have hyw : y ≠ freshNat H.g.verts := by rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              exact Or.inl ⟨⟨⟨hne, hx.resolve_left hxw⟩, hy.resolve_left hyw⟩, ⟨p, hp, hmatch⟩⟩))
      rfl rfl rfl hfresh_eq

/-- Atomic reduction move on an `FGraph` / `F4Term`. -/
inductive AtomicMove where
  | sp0 (v : Nat)
  | sp1 (v x : Nat)
  | sp2 (v x y : Nat)
  | y2d (v x y z : Nat)
  | d2y (w x y z : Nat)
  deriving DecidableEq, Repr

/-- Decidable check that `v` is not a terminal of `H`. -/
def fIsNonTerm (H : F4Term) (v : Nat) : Bool :=
  v != H.u1 && v != H.v1 && v != H.a && v != H.b

/-- Decidable check for `IsSafeTriangle H x y z`. -/
def fIsSafeTri (H : F4Term) (x y z : Nat) : Bool :=
  let topHit := [H.u1, H.v1].contains x || [H.u1, H.v1].contains y || [H.u1, H.v1].contains z
  let botHit := [H.a, H.b].contains x || [H.a, H.b].contains y || [H.a, H.b].contains z
  !(topHit && botHit) && !([x, y, z].contains H.a && [x, y, z].contains H.b)

/-- Apply and validate one `AtomicMove` on `F4Term`. -/
def stepF4Term (H : F4Term) : AtomicMove → Option F4Term
  | .sp0 v =>
    if H.g.verts.contains v && fIsNonTerm H v && fHasExactNbrs H.g v [] then
      some { H with g := fDelVertex H.g v }
    else none
  | .sp1 v x =>
    if H.g.verts.contains v && fIsNonTerm H v && fHasExactNbrs H.g v [x] then
      some { H with g := fDelVertex H.g v }
    else none
  | .sp2 v x y =>
    if H.g.verts.contains v && fIsNonTerm H v && x != y && fHasExactNbrs H.g v [x, y] then
      some { H with g := fDelConnect H.g v [x, y] }
    else none
  | .y2d v x y z =>
    if H.g.verts.contains v && fIsNonTerm H v && x != y && y != z && z != x &&
        fHasExactNbrs H.g v [x, y, z] then
      some { H with g := fDelConnect H.g v [x, y, z] }
    else none
  | .d2y w x y z =>
    if !H.g.verts.contains w && H.g.verts.contains x && H.g.verts.contains y &&
        H.g.verts.contains z && fAdj H.g x y && fAdj H.g y z && fAdj H.g z x &&
        fIsSafeTri H x y z then
      some { H with g := fDeltaWye H.g w x y z }
    else none

private theorem stepF4Term_sound {H H' : F4Term} {mv : AtomicMove}
    (hvH : f4Valid H = true) (hstep : stepF4Term H mv = some H') :
    ∃ hvH' : f4Valid H' = true,
      Safe4TermEquiv (f4ToFourTerm H hvH) (f4ToFourTerm H' hvH') := by
  have hvalid := hvH
  simp only [f4Valid, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at hvalid
  have hnd : H.g.verts.Nodup := isNodupBool_sound hvalid.1.1.1.1.1.1
  have hnodup_bool_of : ∀ {l : List Nat}, l.Nodup → isNodupBool l = true := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro h
      have h1 := List.nodup_cons.mp h
      simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not]
      exact ⟨h1.1, ih h1.2⟩
  cases mv with
  | sp0 v =>
    dsimp only [stepF4Term] at hstep
    by_cases hcond : (H.g.verts.contains v && fIsNonTerm H v && fHasExactNbrs H.g v []) = true
    · rw [if_pos hcond] at hstep; cases hstep
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, fIsNonTerm, bne_iff_ne] at hcond
      have hnt : IsNonTerm (f4ToFourTerm H hvH) v :=
        ⟨hcond.1.2.1.1.1, hcond.1.2.1.1.2, hcond.1.2.1.2, hcond.1.2.2⟩
      have hvH' : f4Valid { H with g := fDelVertex H.g v } = true := by
        simp only [f4Valid, fDelVertex, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
          bne_iff_ne, mem_erase_of_nodup_iff hnd]
        exact ⟨⟨⟨⟨⟨⟨hnodup_bool_of (hnd.erase v), hnt.1.symm, hvalid.1.1.1.1.1.2⟩,
          hnt.2.1.symm, hvalid.1.1.1.1.2⟩, hnt.2.2.1.symm, hvalid.1.1.1.2⟩,
          hnt.2.2.2.symm, hvalid.1.1.2⟩, hvalid.1.2⟩, hvalid.2⟩
      refine ⟨hvH', ReflTransGen.head
        (Safe4TermStep.isolated (f4ToFourTerm H hvH) v (mem_dedupList.mpr hcond.1.1) hnt
          (fHasExactNbrs_sound hcond.2))
        (ReflTransGen.single (Safe4TermStep.iso (iso_fDelVertex H.g v hnd) rfl rfl rfl rfl))⟩
    · rw [if_neg hcond] at hstep; cases hstep
  | sp1 v x =>
    dsimp only [stepF4Term] at hstep
    by_cases hcond : (H.g.verts.contains v && fIsNonTerm H v && fHasExactNbrs H.g v [x]) = true
    · rw [if_pos hcond] at hstep; cases hstep
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, fIsNonTerm, bne_iff_ne] at hcond
      have hnt : IsNonTerm (f4ToFourTerm H hvH) v :=
        ⟨hcond.1.2.1.1.1, hcond.1.2.1.1.2, hcond.1.2.1.2, hcond.1.2.2⟩
      have hvH' : f4Valid { H with g := fDelVertex H.g v } = true := by
        simp only [f4Valid, fDelVertex, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
          bne_iff_ne, mem_erase_of_nodup_iff hnd]
        exact ⟨⟨⟨⟨⟨⟨hnodup_bool_of (hnd.erase v), hnt.1.symm, hvalid.1.1.1.1.1.2⟩,
          hnt.2.1.symm, hvalid.1.1.1.1.2⟩, hnt.2.2.1.symm, hvalid.1.1.1.2⟩,
          hnt.2.2.2.symm, hvalid.1.1.2⟩, hvalid.1.2⟩, hvalid.2⟩
      refine ⟨hvH', ReflTransGen.head
        (Safe4TermStep.deadEnd (f4ToFourTerm H hvH) v x (mem_dedupList.mpr hcond.1.1) hnt
          (fHasExactNbrs_sound hcond.2))
        (ReflTransGen.single (Safe4TermStep.iso (iso_fDelVertex H.g v hnd) rfl rfl rfl rfl))⟩
    · rw [if_neg hcond] at hstep; cases hstep
  | sp2 v x y =>
    dsimp only [stepF4Term] at hstep
    by_cases hcond : (H.g.verts.contains v && fIsNonTerm H v && x != y && fHasExactNbrs H.g v [x, y]) = true
    · rw [if_pos hcond] at hstep; cases hstep
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, fIsNonTerm, bne_iff_ne] at hcond
      have hnt : IsNonTerm (f4ToFourTerm H hvH) v :=
        ⟨hcond.1.1.2.1.1.1, hcond.1.1.2.1.1.2, hcond.1.1.2.1.2, hcond.1.1.2.2⟩
      have hvH' : f4Valid { H with g := fDelConnect H.g v [x, y] } = true := by
        simp only [f4Valid, fDelConnect, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
          bne_iff_ne, mem_erase_of_nodup_iff hnd]
        exact ⟨⟨⟨⟨⟨⟨hnodup_bool_of (hnd.erase v), hnt.1.symm, hvalid.1.1.1.1.1.2⟩,
          hnt.2.1.symm, hvalid.1.1.1.1.2⟩, hnt.2.2.1.symm, hvalid.1.1.1.2⟩,
          hnt.2.2.2.symm, hvalid.1.1.2⟩, hvalid.1.2⟩, hvalid.2⟩
      refine ⟨hvH', ReflTransGen.head
        (Safe4TermStep.series (f4ToFourTerm H hvH) v x y (mem_dedupList.mpr hcond.1.1.1) hnt hcond.1.2
          (fHasExactNbrs_sound hcond.2))
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_fDelConnect H.g v [x, y] hnd (hasExactNeighbors_subset_erase (fHasExactNbrs_sound hcond.2)))
          rfl rfl rfl rfl))⟩
    · rw [if_neg hcond] at hstep; cases hstep
  | y2d v x y z =>
    dsimp only [stepF4Term] at hstep
    by_cases hcond : (H.g.verts.contains v && fIsNonTerm H v && x != y && y != z && z != x &&
        fHasExactNbrs H.g v [x, y, z]) = true
    · rw [if_pos hcond] at hstep; cases hstep
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, fIsNonTerm, bne_iff_ne] at hcond
      have hnt : IsNonTerm (f4ToFourTerm H hvH) v :=
        ⟨hcond.1.1.1.1.2.1.1.1, hcond.1.1.1.1.2.1.1.2, hcond.1.1.1.1.2.1.2, hcond.1.1.1.1.2.2⟩
      have hvH' : f4Valid { H with g := fDelConnect H.g v [x, y, z] } = true := by
        simp only [f4Valid, fDelConnect, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
          bne_iff_ne, mem_erase_of_nodup_iff hnd]
        exact ⟨⟨⟨⟨⟨⟨hnodup_bool_of (hnd.erase v), hnt.1.symm, hvalid.1.1.1.1.1.2⟩,
          hnt.2.1.symm, hvalid.1.1.1.1.2⟩, hnt.2.2.1.symm, hvalid.1.1.1.2⟩,
          hnt.2.2.2.symm, hvalid.1.1.2⟩, hvalid.1.2⟩, hvalid.2⟩
      refine ⟨hvH', ReflTransGen.head
        (Safe4TermStep.wyeDelta (f4ToFourTerm H hvH) v x y z (mem_dedupList.mpr hcond.1.1.1.1.1) hnt
          hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 (fHasExactNbrs_sound hcond.2))
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_fDelConnect H.g v [x, y, z] hnd (hasExactNeighbors_subset_erase (fHasExactNbrs_sound hcond.2)))
          rfl rfl rfl rfl))⟩
    · rw [if_neg hcond] at hstep; cases hstep
  | d2y w x y z =>
    dsimp only [stepF4Term] at hstep
    by_cases hcond : (!H.g.verts.contains w && H.g.verts.contains x && H.g.verts.contains y &&
        H.g.verts.contains z && fAdj H.g x y && fAdj H.g y z && fAdj H.g z x &&
        fIsSafeTri H x y z) = true
    · rw [if_pos hcond] at hstep; cases hstep
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, decide_eq_true_eq] at hcond
      have hw : w ∉ (f4ToFourTerm H hvH).G.verts := fun h => hcond.1.1.1.1.1.1.1 (mem_dedupList.mp h)
      have hsafe : IsSafeTriangle (f4ToFourTerm H hvH) x y z := by
        have hs := hcond.2
        dsimp only [fIsSafeTri] at hs
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not] at hs
        dsimp only [IsSafeTriangle, f4ToFourTerm]
        constructor
        · rintro ⟨htop, hbot⟩
          rcases hs.1 with h1 | h2
          · rcases htop with h | h | h
            · exact h1.1.1 h
            · exact h1.1.2 h
            · exact h1.2 h
          · rcases hbot with h | h | h
            · exact h2.1.1 h
            · exact h2.1.2 h
            · exact h2.2 h
        · rintro ⟨ha, hb⟩
          rcases hs.2 with h1 | h2
          · exact h1 ha
          · exact h2 hb
      have hvH' : f4Valid { H with g := fDeltaWye H.g w x y z } = true := by
        simp only [f4Valid, fDeltaWye, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
          bne_iff_ne, List.mem_cons]
        exact ⟨⟨⟨⟨⟨⟨hnodup_bool_of (List.nodup_cons.mpr ⟨hcond.1.1.1.1.1.1.1, hnd⟩),
          Or.inr hvalid.1.1.1.1.1.2⟩, Or.inr hvalid.1.1.1.1.2⟩,
          Or.inr hvalid.1.1.1.2⟩, Or.inr hvalid.1.1.2⟩, hvalid.1.2⟩, hvalid.2⟩
      refine ⟨hvH', ReflTransGen.head
        (Safe4TermStep.deltaWye (f4ToFourTerm H hvH) w x y z hw
          (mem_dedupList.mpr hcond.1.1.1.1.1.1.2)
          (mem_dedupList.mpr hcond.1.1.1.1.1.2)
          (mem_dedupList.mpr hcond.1.1.1.1.2)
          hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 hsafe)
        (ReflTransGen.single (Safe4TermStep.iso
          (iso_fDeltaWye H.g w x y z hw
            (mem_dedupList.mpr hcond.1.1.1.1.1.1.2)
            (mem_dedupList.mpr hcond.1.1.1.1.1.2)
            (mem_dedupList.mpr hcond.1.1.1.1.2)) rfl rfl rfl rfl))⟩
    · rw [if_neg hcond] at hstep; cases hstep

/-- Lookup a vertex image in a bijection list `perm : List (Nat × Nat)`. -/
def lookupFwd (perm : List (Nat × Nat)) (x : Nat) : Nat :=
  match perm.find? (fun p => p.1 == x) with
  | some p => p.2
  | none => x

/-- Lookup a vertex preimage in a bijection list `perm : List (Nat × Nat)`. -/
def lookupInv (perm : List (Nat × Nat)) (y : Nat) : Nat :=
  match perm.find? (fun p => p.2 == y) with
  | some p => p.1
  | none => y

/-- Decidable check that `perm` is a terminal-preserving graph isomorphism `H₁ ≅ H₂`. -/
def checkF4Iso (H₁ H₂ : F4Term) (perm : List (Nat × Nat)) : Bool :=
  H₁.g.verts.all (fun x =>
    H₂.g.verts.contains (lookupFwd perm x) && lookupInv perm (lookupFwd perm x) == x) &&
  H₂.g.verts.all (fun y =>
    H₁.g.verts.contains (lookupInv perm y) && lookupFwd perm (lookupInv perm y) == y) &&
  H₁.g.verts.all (fun x => H₁.g.verts.all (fun y =>
    fAdj H₁.g x y == fAdj H₂.g (lookupFwd perm x) (lookupFwd perm y))) &&
  lookupFwd perm H₁.u1 == H₂.u1 && lookupFwd perm H₁.v1 == H₂.v1 &&
  lookupFwd perm H₁.a == H₂.a && lookupFwd perm H₁.b == H₂.b

private theorem checkF4Iso_sound {H₁ H₂ : F4Term} {perm : List (Nat × Nat)}
    (hv1 : f4Valid H₁ = true) (hv2 : f4Valid H₂ = true) (h : checkF4Iso H₁ H₂ perm = true) :
    Safe4TermStep (f4ToFourTerm H₁ hv1) (f4ToFourTerm H₂ hv2) := by
  simp only [checkF4Iso, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, beq_iff_eq] at h
  refine Safe4TermStep.iso
    { toFun := lookupFwd perm
      invFun := lookupInv perm
      left_inv := fun {x} hx => (h.1.1.1.1.1.1 x (mem_dedupList.mp hx)).2
      right_inv := fun {y} hy => (h.1.1.1.1.1.2 y (mem_dedupList.mp hy)).2
      map_mem := fun {x} hx => mem_dedupList.mpr (h.1.1.1.1.1.1 x (mem_dedupList.mp hx)).1
      inv_mem := fun {y} hy => mem_dedupList.mpr (h.1.1.1.1.1.2 y (mem_dedupList.mp hy)).1
      map_adj := fun {x y} hx hy => by
        dsimp only [f4ToFourTerm, fToActive]
        rw [h.1.1.1.1.2 x (mem_dedupList.mp hx) y (mem_dedupList.mp hy)] }
    h.1.1.1.2 h.1.1.2 h.1.2 h.2

/-- Decidable verifier for a complete 4-terminal transition certificate `(moves, perm)`. -/
def checkTermCert (H target : F4Term) (moves : List AtomicMove) (perm : List (Nat × Nat)) : Bool :=
  match moves with
  | [] => checkF4Iso H target perm
  | mv :: rest =>
    match stepF4Term H mv with
    | some H' => checkTermCert H' target rest perm
    | none => false

/-- Soundness of `checkTermCert`: any passing certificate yields `Safe4TermEquiv`. -/
theorem checkTermCert_sound (H target : F4Term) (moves : List AtomicMove) (perm : List (Nat × Nat))
    (hvH : f4Valid H = true) (hvT : f4Valid target = true)
    (h : checkTermCert H target moves perm = true) :
    Safe4TermEquiv (f4ToFourTerm H hvH) (f4ToFourTerm target hvT) := by
  induction moves generalizing H with
  | nil =>
    exact ReflTransGen.single (checkF4Iso_sound hvH hvT h)
  | cons mv rest ih =>
    dsimp only [checkTermCert] at h
    cases hst : stepF4Term H mv with
    | none => rw [hst] at h; cases h
    | some H' =>
      rw [hst] at h
      rcases stepF4Term_sound hvH hst with ⟨hvH', heq1⟩
      exact heq1.trans (ih H' hvH' h)

/-! #### Executable Y-Δ-Y Reduction Checker (`checkRedMoves`) -/

/-- Apply and validate one `AtomicMove` on an `FGraph` (unrestricted Y-Δ-Y reduction). -/
def stepFGraph (g : FGraph) : AtomicMove → Option FGraph
  | .sp0 v =>
    if g.verts.contains v && fHasExactNbrs g v [] then some (fDelVertex g v) else none
  | .sp1 v x =>
    if g.verts.contains v && fHasExactNbrs g v [x] then some (fDelVertex g v) else none
  | .sp2 v x y =>
    if g.verts.contains v && x != y && fHasExactNbrs g v [x, y] then some (fDelConnect g v [x, y]) else none
  | .y2d v x y z =>
    if g.verts.contains v && x != y && y != z && z != x && fHasExactNbrs g v [x, y, z] then
      some (fDelConnect g v [x, y, z])
    else none
  | .d2y w x y z =>
    if !g.verts.contains w && g.verts.contains x && g.verts.contains y && g.verts.contains z &&
        fAdj g x y && fAdj g y z && fAdj g z x then
      some (fDeltaWye g w x y z)
    else none

private theorem stepFGraph_sound {g g' : FGraph} {mv : AtomicMove}
    (hnd : g.verts.Nodup) (hst : stepFGraph g mv = some g') :
    g'.verts.Nodup ∧ ∃ Gmid, YDeltaStep (fToActive g) Gmid ∧ Nonempty (GraphIso Gmid (fToActive g')) := by
  cases mv with
  | sp0 v =>
    dsimp only [stepFGraph] at hst
    by_cases h : (g.verts.contains v && fHasExactNbrs g v []) = true
    · rw [if_pos h] at hst; cases hst
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
      exact ⟨hnd.erase v, _,
        YDeltaStep.isolated (fToActive g) v (mem_dedupList.mpr h.1) (fHasExactNbrs_sound h.2),
        ⟨iso_fDelVertex g v hnd⟩⟩
    · rw [if_neg h] at hst; cases hst
  | sp1 v x =>
    dsimp only [stepFGraph] at hst
    by_cases h : (g.verts.contains v && fHasExactNbrs g v [x]) = true
    · rw [if_pos h] at hst; cases hst
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
      exact ⟨hnd.erase v, _,
        YDeltaStep.deadEnd (fToActive g) v x (mem_dedupList.mpr h.1) (fHasExactNbrs_sound h.2),
        ⟨iso_fDelVertex g v hnd⟩⟩
    · rw [if_neg h] at hst; cases hst
  | sp2 v x y =>
    dsimp only [stepFGraph] at hst
    by_cases h : (g.verts.contains v && x != y && fHasExactNbrs g v [x, y]) = true
    · rw [if_pos h] at hst; cases hst
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h
      exact ⟨hnd.erase v, _,
        YDeltaStep.series (fToActive g) v x y (mem_dedupList.mpr h.1.1) h.1.2 (fHasExactNbrs_sound h.2),
        ⟨iso_fDelConnect g v [x, y] hnd _⟩⟩
    · rw [if_neg h] at hst; cases hst
  | y2d v x y z =>
    dsimp only [stepFGraph] at hst
    by_cases h : (g.verts.contains v && x != y && y != z && z != x && fHasExactNbrs g v [x, y, z]) = true
    · rw [if_pos h] at hst; cases hst
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h
      exact ⟨hnd.erase v, _,
        YDeltaStep.wyeDelta (fToActive g) v x y z (mem_dedupList.mpr h.1.1.1.1)
          h.1.1.1.2 h.1.1.2 h.1.2 (fHasExactNbrs_sound h.2),
        ⟨iso_fDelConnect g v [x, y, z] hnd _⟩⟩
    · rw [if_neg h] at hst; cases hst
  | d2y w x y z =>
    dsimp only [stepFGraph] at hst
    by_cases h : (!g.verts.contains w && g.verts.contains x && g.verts.contains y &&
        g.verts.contains z && fAdj g x y && fAdj g y z && fAdj g z x) = true
    · rw [if_pos h] at hst; cases hst
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, decide_eq_true_eq] at h
      have hw : w ∉ (fToActive g).verts := fun hm => h.1.1.1.1.1.1 (mem_dedupList.mp hm)
      refine ⟨List.nodup_cons.mpr ⟨h.1.1.1.1.1.1, hnd⟩, _,
        YDeltaStep.deltaWye (fToActive g)
          (GraphIso.deltaWyeGraph (fToActive g) w x y z hw
            (mem_dedupList.mpr h.1.1.1.1.1.2)
            (mem_dedupList.mpr h.1.1.1.1.2)
            (mem_dedupList.mpr h.1.1.1.2))
          w x y z hw
          (mem_dedupList.mpr h.1.1.1.1.1.2)
          (mem_dedupList.mpr h.1.1.1.1.2)
          (mem_dedupList.mpr h.1.1.1.2)
          h.1.1.2 h.1.2 h.2 rfl (fun _ _ => Iff.rfl),
        ⟨iso_fDeltaWye g w x y z hw _ _ _⟩⟩
    · rw [if_neg h] at hst; cases hst

/-- Decidable verifier for a complete Y-Δ-Y reduction trace to the empty graph. -/
def checkRedMoves (g : FGraph) : List AtomicMove → Bool
  | [] => g.verts.isEmpty
  | mv :: rest =>
    match stepFGraph g mv with
    | some g' => checkRedMoves g' rest
    | none => false

/-- Soundness of `checkRedMoves`: any passing trace witnesses `IsYDeltaReducible`. -/
theorem checkRedMoves_sound (g : FGraph) (moves : List AtomicMove)
    (hnd : g.verts.Nodup) (h : checkRedMoves g moves = true) :
    IsYDeltaReducible (fToActive g) := by
  induction moves generalizing g with
  | nil =>
    dsimp only [checkRedMoves] at h
    have hempty : g.verts = [] := List.isEmpty_iff.mp h
    have hiso : GraphIso (fToActive g) ActiveGraph.empty :=
      GraphIso.ofSameVerts
        (fun x => by dsimp only [fToActive, ActiveGraph.empty]; rw [hempty]; simp [dedupList])
        (fun {x _} hx _ => by dsimp only [fToActive] at hx; rw [hempty] at hx; cases hx)
    exact isYDeltaReducible_of_graphIso hiso empty_reducible
  | cons mv rest ih =>
    dsimp only [checkRedMoves] at h
    cases hst : stepFGraph g mv with
    | none => rw [hst] at h; cases h
    | some g' =>
      rw [hst] at h
      rcases stepFGraph_sound hnd hst with ⟨hnd', Gmid, hstep, ⟨e⟩⟩
      have hred' : IsYDeltaReducible (fToActive g') := ih g' hnd' h
      exact ReflTransGen.head hstep (isYDeltaReducible_of_graphIso e hred')

/-! #### Executable $\mathcal{P}_7$ Minor Checker (`checkMinorCert`) -/

/-- Decidable check that `B` is in connected contraction order in `g`. -/
def fIsConnectedOrder (g : FGraph) : List Nat → Bool
  | [] => false
  | r :: rest =>
    (r :: rest).all (fun v => g.verts.contains v) &&
    (List.range rest.length).all (fun i =>
      (List.range (i + 1)).any (fun j => fAdj g ((r :: rest).getD j 0) (rest.getD i 0)))

private theorem fIsConnectedOrder_sound {g : FGraph} {B : List Nat}
    (h : fIsConnectedOrder g B = true) : IsConnectedOrder (fToActive g) B := by
  cases B with
  | nil => simp [fIsConnectedOrder] at h
  | cons r rest =>
    simp only [fIsConnectedOrder, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
      decide_eq_true_eq, List.mem_range, List.any_eq_true] at h
    refine ⟨fun v hv => mem_dedupList.mpr (h.1 v hv), ?_⟩
    intro i hi
    rcases h.2 i hi with ⟨j, hj, hadj⟩
    refine ⟨j, by omega, ?_⟩
    dsimp only [fToActive]
    have hjlt : j < (r :: rest).length := by simp; omega
    have h1 : (r :: rest).getD j 0 = (r :: rest)[j]'hjlt := by
      rw [List.getD, List.getElem?_eq_getElem hjlt]; rfl
    have h2 : rest.getD i 0 = rest[i]'hi := by simp [List.getD, hi]
    rw [h1, h2] at hadj
    exact hadj

/-- Decidable verifier for a $\mathcal{P}_7$ minor branch-set certificate. -/
def checkMinorCert (g : FGraph) (m : PetersenMember) (bs : List (List Nat)) : Bool :=
  bs.length == petersenOrder m &&
  bs.all (fun B => !B.isEmpty) &&
  isNodupBool bs.flatten &&
  bs.all (fIsConnectedOrder g) &&
  (petersenEdges m).all (fun p =>
    (bs.getD p.1 []).any (fun u => (bs.getD p.2 []).any (fun v => fAdj g u v)))

/-- Soundness of `checkMinorCert`: any passing certificate witnesses `IsMinor (petersenGraph m) (fToActive g)`. -/
theorem checkMinorCert_sound (g : FGraph) (m : PetersenMember) (bs : List (List Nat))
    (h : checkMinorCert g m bs = true) : IsMinor (petersenGraph m) (fToActive g) := by
  simp only [checkMinorCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  refine branchSets_isMinor (fToActive g) m bs h.1.1.1.1
    (fun B hB => h.1.1.1.2 B hB)
    (isNodupBool_sound h.1.1.2)
    (fun B hB => fIsConnectedOrder_sound (h.1.2 B hB)) ?_
  intro p hp
  have hlt := petersenEdges_lt m hp
  have hp1 : p.1 < bs.length := by omega
  have hp2 : p.2 < bs.length := by omega
  have hedge := h.2 p hp
  have hg1 : bs.getD p.1 [] = bs[p.1]'hp1 := by simp [List.getD, hp1]
  have hg2 : bs.getD p.2 [] = bs[p.2]'hp2 := by simp [List.getD, hp2]
  rw [hg1, hg2] at hedge
  simp only [List.any_eq_true] at hedge
  rcases hedge with ⟨u, hu, v, hv, hadj⟩
  exact ⟨hp1, hp2, u, hu, v, hv, hadj⟩

/-! #### Executable `fGluePos` Matching `gluePos` ($k \ge 1$) -/

/-- Executable $k$-layer gluing ($k \ge 1$) on `F4Term`. -/
def fGluePos (H : F4Term) (k : Nat) (swap : Bool) : FGraph :=
  let b := freshNat H.g.verts
  let layerV (r : Nat) (side : Bool) : Nat :=
    if r = 0 then (if side then H.v1 else H.u1)
    else if r = k then (if swap then (if side then H.a else H.b) else (if side then H.b else H.a))
    else b + 2 * (r - 1) + (if side then 1 else 0)
  let hbotEdges : List (Nat × Nat) :=
    (List.range k).flatMap fun r =>
      [(layerV r false, layerV (r + 1) false),
       (layerV r false, layerV (r + 1) true),
       (layerV r true,  layerV (r + 1) false),
       (layerV r true,  layerV (r + 1) true)]
  { verts := H.g.verts ++ (List.range (2 * (k - 1))).map (· + b)
    edges := H.g.edges.filter (fun p => H.g.verts.contains p.1 && H.g.verts.contains p.2) ++ hbotEdges }

/-- `fToActive (fGluePos H k swap)` is isomorphic to `gluePos (f4ToFourTerm H h) k swap` ($k \ge 1$). -/
def iso_fGluePos (H : F4Term) (h : f4Valid H = true) (k : Nat) (swap : Bool) :
    GraphIso (gluePos (f4ToFourTerm H h) k swap) (fToActive (fGluePos H k swap)) := by
  have h' := h
  simp only [f4Valid, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h'
  have hnd : H.g.verts.Nodup := isNodupBool_sound h'.1.1.1.1.1.1
  have hdedup : dedupList H.g.verts = H.g.verts := dedupList_eq_of_nodup hnd
  have hfresh : freshNat (f4ToFourTerm H h).G.verts = freshNat H.g.verts := by
    dsimp only [f4ToFourTerm, fToActive]; rw [hdedup]
  have hverts : ∀ x, x ∈ (gluePos (f4ToFourTerm H h) k swap).verts ↔
      x ∈ (fToActive (fGluePos H k swap)).verts := by
    intro x
    dsimp only [gluePos, f4ToFourTerm, fToActive, fGluePos]
    rw [mem_dedupList, hdedup]
  apply GraphIso.ofSameVerts hverts
  intro x y hx hy
  dsimp only [gluePos, fToActive, fGluePos] at hx hy ⊢
  have hx' : x ∈ H.g.verts ++ (List.range (2 * (k - 1))).map (· + freshNat H.g.verts) := by
    dsimp only [f4ToFourTerm, fToActive] at hx; rw [hdedup] at hx; exact hx
  have hy' : y ∈ H.g.verts ++ (List.range (2 * (k - 1))).map (· + freshNat H.g.verts) := by
    dsimp only [f4ToFourTerm, fToActive] at hy; rw [hdedup] at hy; exact hy
  have hlv : ∀ r s,
      layerVert (f4ToFourTerm H h) k swap r s =
        (if r = 0 then (if s then H.v1 else H.u1)
         else if r = k then (if swap then (if s then H.a else H.b) else (if s then H.b else H.a))
         else freshNat H.g.verts + 2 * (r - 1) + (if s then 1 else 0)) := by
    intro r s; dsimp only [layerVert, f4ToFourTerm, fToActive]; rw [hdedup]
  have hGadj : (f4ToFourTerm H h).G.adj x y ↔ fAdj H.g x y = true := Iff.rfl
  rw [hGadj]
  simp only [fAdj, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_append, List.mem_filter,
    List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨⟨⟨hne, hxH⟩, hyH⟩, ⟨p, hp, hmatch⟩⟩ | ⟨hne, r, hr, s1, s2, hpair⟩)
    · refine ⟨⟨⟨hne, Or.inl hxH⟩, Or.inl hyH⟩,
        ⟨p, Or.inl ⟨hp, ?_, ?_⟩, hmatch⟩⟩
      · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · refine ⟨⟨⟨hne, List.mem_append.mp hx'⟩, List.mem_append.mp hy'⟩, ?_⟩
      rw [hlv, hlv] at hpair
      have hflip : ∀ {a b : Nat}, (x = a ∧ y = b) ∨ (y = a ∧ x = b) →
          ((a, b).1 = x ∧ (a, b).2 = y) ∨ ((a, b).1 = y ∧ (a, b).2 = x) := by
        intro a b hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      cases s1 <;> cases s2
      · exact ⟨(_, _), Or.inr ⟨r, hr, Or.inl rfl⟩, hflip hpair⟩
      · exact ⟨(_, _), Or.inr ⟨r, hr, Or.inr (Or.inl rfl)⟩, hflip hpair⟩
      · exact ⟨(_, _), Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inl rfl))⟩, hflip hpair⟩
      · exact ⟨(_, _), Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inr rfl))⟩, hflip hpair⟩
  · rintro ⟨⟨⟨hne, _⟩, _⟩, ⟨p, ⟨hp, hp1, hp2⟩ | ⟨r, hr, hcase⟩, hmatch⟩⟩
    · left
      have hxH : x ∈ H.g.verts := by rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hyH : y ∈ H.g.verts := by rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      exact ⟨⟨⟨hne, hxH⟩, hyH⟩, ⟨p, hp, hmatch⟩⟩
    · right
      refine ⟨hne, r, hr, ?_⟩
      have hflip2 : ∀ {a b : Nat}, (a = x ∧ b = y) ∨ (a = y ∧ b = x) →
          (x = a ∧ y = b) ∨ (y = a ∧ x = b) := by
        intro a b hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      rcases hcase with rfl | rfl | rfl | rfl
      · exact ⟨false, false, by rw [hlv, hlv]; exact hflip2 hmatch⟩
      · exact ⟨false, true,  by rw [hlv, hlv]; exact hflip2 hmatch⟩
      · exact ⟨true,  false, by rw [hlv, hlv]; exact hflip2 hmatch⟩
      · exact ⟨true,  true,  by rw [hlv, hlv]; exact hflip2 hmatch⟩

theorem fGluePos_nodup (H : F4Term) (h : f4Valid H = true) (k : Nat) (swap : Bool) :
    (fGluePos H k swap).verts.Nodup := by
  have h' := h
  simp only [f4Valid, Bool.and_eq_true] at h'
  have hnd : H.g.verts.Nodup := isNodupBool_sound h'.1.1.1.1.1.1
  have hdedup : dedupList H.g.verts = H.g.verts := dedupList_eq_of_nodup hnd
  have hg := gluePos_nodup (f4ToFourTerm H h) k
  dsimp only [f4ToFourTerm, fToActive] at hg
  rw [hdedup] at hg
  exact hg

/-! ### Section 6: 26-State Finite Automaton & 78 Kernel-Verified Transitions -/

/-- The 26 canonical 4-terminal automaton states (each with $|V| \le 5, |E| \le 6$). -/
def automatonState (s : Fin 26) : F4Term :=
  match s.val with
  | 0 => { g := { verts := [0, 1], edges := [] }, u1 := 0, v1 := 1, a := 0, b := 1 }
  | 1 => { g := { verts := [0, 1], edges := [(0, 1)] }, u1 := 0, v1 := 1, a := 0, b := 1 }
  | 2 => { g := { verts := [0, 1, 2], edges := [(0, 2)] }, u1 := 0, v1 := 1, a := 2, b := 1 }
  | 3 => { g := { verts := [0, 1, 2], edges := [(1, 2)] }, u1 := 0, v1 := 1, a := 0, b := 2 }
  | 4 => { g := { verts := [0, 1, 2], edges := [(0, 1), (0, 2)] }, u1 := 0, v1 := 1, a := 2, b := 1 }
  | 5 => { g := { verts := [0, 1, 2], edges := [(0, 1), (1, 2)] }, u1 := 0, v1 := 1, a := 0, b := 2 }
  | 6 => { g := { verts := [0, 1, 2], edges := [(0, 2), (1, 2)] }, u1 := 0, v1 := 1, a := 2, b := 1 }
  | 7 => { g := { verts := [0, 1, 2, 3], edges := [(0, 2), (1, 3)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 8 => { g := { verts := [0, 1, 2], edges := [(0, 2), (1, 2)] }, u1 := 0, v1 := 1, a := 0, b := 2 }
  | 9 => { g := { verts := [0, 1, 2], edges := [(0, 1), (0, 2), (1, 2)] }, u1 := 0, v1 := 1, a := 2, b := 1 }
  | 10 => { g := { verts := [0, 1, 2, 3], edges := [(0, 1), (0, 2), (1, 3)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 11 => { g := { verts := [0, 1, 2], edges := [(0, 1), (0, 2), (1, 2)] }, u1 := 0, v1 := 1, a := 0, b := 2 }
  | 12 => { g := { verts := [0, 1, 2, 3], edges := [(0, 2), (1, 2), (1, 3)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 13 => { g := { verts := [0, 1, 2, 3], edges := [(0, 2), (1, 3), (2, 3)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 14 => { g := { verts := [0, 1, 2, 3], edges := [(0, 2), (0, 3), (1, 3)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 15 => { g := { verts := [0, 1, 2, 3], edges := [(0, 1), (0, 2), (1, 2), (1, 3)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 16 => { g := { verts := [0, 1, 2, 3], edges := [(0, 1), (0, 2), (1, 3), (2, 3)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 17 => { g := { verts := [0, 1, 2, 3], edges := [(0, 1), (0, 2), (0, 3), (1, 3)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 18 => { g := { verts := [0, 1, 2, 3], edges := [(0, 2), (1, 2), (1, 3), (2, 3)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 19 => { g := { verts := [0, 1, 2, 3], edges := [(0, 2), (0, 3), (1, 3), (2, 3)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 20 => { g := { verts := [0, 1, 2, 3], edges := [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 21 => { g := { verts := [0, 1, 2, 3], edges := [(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 22 => { g := { verts := [0, 1, 2, 3, 4], edges := [(0, 4), (1, 3), (1, 4), (2, 4), (3, 4)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 23 => { g := { verts := [0, 1, 2, 3, 4], edges := [(0, 2), (0, 4), (1, 4), (2, 4), (3, 4)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | 24 => { g := { verts := [0, 1, 2, 3, 4], edges := [(0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] }, u1 := 0, v1 := 1, a := 2, b := 3 }
  | _ => { g := { verts := [0, 1, 2, 3, 4], edges := [(0, 2), (0, 4), (1, 4), (2, 3), (2, 4), (3, 4)] }, u1 := 0, v1 := 1, a := 2, b := 3 }

/-- Deterministic transition function of the 26-state automaton. -/
def trans (s : Fin 26) (op : Op) : Fin 26 :=
  match s.val, op with
  | 0, .whitePinch => ⟨1, by decide⟩
  | 0, .blackPinchA => ⟨2, by decide⟩
  | 0, .blackPinchB => ⟨3, by decide⟩
  | 1, .whitePinch => ⟨1, by decide⟩
  | 1, .blackPinchA => ⟨4, by decide⟩
  | 1, .blackPinchB => ⟨5, by decide⟩
  | 2, .whitePinch => ⟨6, by decide⟩
  | 2, .blackPinchA => ⟨2, by decide⟩
  | 2, .blackPinchB => ⟨7, by decide⟩
  | 3, .whitePinch => ⟨8, by decide⟩
  | 3, .blackPinchA => ⟨7, by decide⟩
  | 3, .blackPinchB => ⟨3, by decide⟩
  | 4, .whitePinch => ⟨9, by decide⟩
  | 4, .blackPinchA => ⟨4, by decide⟩
  | 4, .blackPinchB => ⟨10, by decide⟩
  | 5, .whitePinch => ⟨11, by decide⟩
  | 5, .blackPinchA => ⟨10, by decide⟩
  | 5, .blackPinchB => ⟨5, by decide⟩
  | 6, .whitePinch => ⟨6, by decide⟩
  | 6, .blackPinchA => ⟨9, by decide⟩
  | 6, .blackPinchB => ⟨12, by decide⟩
  | 7, .whitePinch => ⟨13, by decide⟩
  | 7, .blackPinchA => ⟨7, by decide⟩
  | 7, .blackPinchB => ⟨7, by decide⟩
  | 8, .whitePinch => ⟨8, by decide⟩
  | 8, .blackPinchA => ⟨14, by decide⟩
  | 8, .blackPinchB => ⟨11, by decide⟩
  | 9, .whitePinch => ⟨9, by decide⟩
  | 9, .blackPinchA => ⟨9, by decide⟩
  | 9, .blackPinchB => ⟨15, by decide⟩
  | 10, .whitePinch => ⟨16, by decide⟩
  | 10, .blackPinchA => ⟨10, by decide⟩
  | 10, .blackPinchB => ⟨10, by decide⟩
  | 11, .whitePinch => ⟨11, by decide⟩
  | 11, .blackPinchA => ⟨17, by decide⟩
  | 11, .blackPinchB => ⟨11, by decide⟩
  | 12, .whitePinch => ⟨18, by decide⟩
  | 12, .blackPinchA => ⟨15, by decide⟩
  | 12, .blackPinchB => ⟨12, by decide⟩
  | 13, .whitePinch => ⟨13, by decide⟩
  | 13, .blackPinchA => ⟨19, by decide⟩
  | 13, .blackPinchB => ⟨18, by decide⟩
  | 14, .whitePinch => ⟨19, by decide⟩
  | 14, .blackPinchA => ⟨14, by decide⟩
  | 14, .blackPinchB => ⟨17, by decide⟩
  | 15, .whitePinch => ⟨20, by decide⟩
  | 15, .blackPinchA => ⟨15, by decide⟩
  | 15, .blackPinchB => ⟨15, by decide⟩
  | 16, .whitePinch => ⟨16, by decide⟩
  | 16, .blackPinchA => ⟨21, by decide⟩
  | 16, .blackPinchB => ⟨20, by decide⟩
  | 17, .whitePinch => ⟨21, by decide⟩
  | 17, .blackPinchA => ⟨17, by decide⟩
  | 17, .blackPinchB => ⟨17, by decide⟩
  | 18, .whitePinch => ⟨18, by decide⟩
  | 18, .blackPinchA => ⟨22, by decide⟩
  | 18, .blackPinchB => ⟨18, by decide⟩
  | 19, .whitePinch => ⟨19, by decide⟩
  | 19, .blackPinchA => ⟨19, by decide⟩
  | 19, .blackPinchB => ⟨23, by decide⟩
  | 20, .whitePinch => ⟨20, by decide⟩
  | 20, .blackPinchA => ⟨24, by decide⟩
  | 20, .blackPinchB => ⟨20, by decide⟩
  | 21, .whitePinch => ⟨21, by decide⟩
  | 21, .blackPinchA => ⟨21, by decide⟩
  | 21, .blackPinchB => ⟨25, by decide⟩
  | 22, .whitePinch => ⟨24, by decide⟩
  | 22, .blackPinchA => ⟨22, by decide⟩
  | 22, .blackPinchB => ⟨22, by decide⟩
  | 23, .whitePinch => ⟨25, by decide⟩
  | 23, .blackPinchA => ⟨22, by decide⟩
  | 23, .blackPinchB => ⟨23, by decide⟩
  | 24, .whitePinch => ⟨24, by decide⟩
  | 24, .blackPinchA => ⟨24, by decide⟩
  | 24, .blackPinchB => ⟨24, by decide⟩
  | 25, .whitePinch => ⟨25, by decide⟩
  | 25, .blackPinchA => ⟨24, by decide⟩
  | _, _ => ⟨25, by decide⟩

/-- Run the 26-state automaton on any finite braid word `ops : List Op`. -/
def runAutomaton (ops : List Op) : Fin 26 :=
  ops.foldl trans ⟨0, by decide⟩

/-- Explicit atomic move sequence + terminal-preserving isomorphism for each of the 78 transitions. -/
def transCert (s : Fin 26) (op : Op) : List AtomicMove × List (Nat × Nat) :=
  match s.val, op with
  | 0, .whitePinch => ([], [(0, 0), (1, 1)])
  | 0, .blackPinchA => ([], [(0, 0), (1, 1), (2, 2)])
  | 0, .blackPinchB => ([], [(0, 0), (1, 1), (2, 2)])
  | 1, .whitePinch => ([], [(0, 0), (1, 1)])
  | 1, .blackPinchA => ([], [(0, 0), (1, 1), (2, 2)])
  | 1, .blackPinchB => ([], [(0, 0), (1, 1), (2, 2)])
  | 2, .whitePinch => ([], [(0, 0), (1, 1), (2, 2)])
  | 2, .blackPinchA => ([.sp2 2 0 3], [(0, 0), (1, 1), (3, 2)])
  | 2, .blackPinchB => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 3, .whitePinch => ([], [(0, 0), (1, 1), (2, 2)])
  | 3, .blackPinchA => ([], [(0, 0), (1, 1), (2, 3), (3, 2)])
  | 3, .blackPinchB => ([.sp2 2 1 3], [(0, 0), (1, 1), (3, 2)])
  | 4, .whitePinch => ([], [(0, 0), (1, 1), (2, 2)])
  | 4, .blackPinchA => ([.sp2 2 0 3], [(0, 0), (1, 1), (3, 2)])
  | 4, .blackPinchB => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 5, .whitePinch => ([], [(0, 0), (1, 1), (2, 2)])
  | 5, .blackPinchA => ([], [(0, 0), (1, 1), (2, 3), (3, 2)])
  | 5, .blackPinchB => ([.sp2 2 1 3], [(0, 0), (1, 1), (3, 2)])
  | 6, .whitePinch => ([], [(0, 0), (1, 1), (2, 2)])
  | 6, .blackPinchA => ([.y2d 2 0 1 3], [(0, 0), (1, 1), (3, 2)])
  | 6, .blackPinchB => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 7, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 7, .blackPinchA => ([.sp2 2 0 4], [(0, 0), (1, 1), (3, 3), (4, 2)])
  | 7, .blackPinchB => ([.sp2 3 1 4], [(0, 0), (1, 1), (2, 2), (4, 3)])
  | 8, .whitePinch => ([], [(0, 0), (1, 1), (2, 2)])
  | 8, .blackPinchA => ([], [(0, 0), (1, 1), (2, 3), (3, 2)])
  | 8, .blackPinchB => ([.y2d 2 0 1 3], [(0, 0), (1, 1), (3, 2)])
  | 9, .whitePinch => ([], [(0, 0), (1, 1), (2, 2)])
  | 9, .blackPinchA => ([.y2d 2 0 1 3], [(0, 0), (1, 1), (3, 2)])
  | 9, .blackPinchB => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 10, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 10, .blackPinchA => ([.sp2 2 0 4], [(0, 0), (1, 1), (3, 3), (4, 2)])
  | 10, .blackPinchB => ([.sp2 3 1 4], [(0, 0), (1, 1), (2, 2), (4, 3)])
  | 11, .whitePinch => ([], [(0, 0), (1, 1), (2, 2)])
  | 11, .blackPinchA => ([], [(0, 0), (1, 1), (2, 3), (3, 2)])
  | 11, .blackPinchB => ([.y2d 2 0 1 3], [(0, 0), (1, 1), (3, 2)])
  | 12, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 12, .blackPinchA => ([.y2d 2 0 1 4], [(0, 0), (1, 1), (3, 3), (4, 2)])
  | 12, .blackPinchB => ([.sp2 3 1 4], [(0, 0), (1, 1), (2, 2), (4, 3)])
  | 13, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 13, .blackPinchA => ([.y2d 2 0 3 4], [(0, 0), (1, 1), (3, 3), (4, 2)])
  | 13, .blackPinchB => ([.y2d 3 1 2 4], [(0, 0), (1, 1), (2, 2), (4, 3)])
  | 14, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 14, .blackPinchA => ([.sp2 2 0 4], [(0, 0), (1, 1), (3, 3), (4, 2)])
  | 14, .blackPinchB => ([.y2d 3 0 1 4], [(0, 0), (1, 1), (2, 2), (4, 3)])
  | 15, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 15, .blackPinchA => ([.y2d 2 0 1 4], [(0, 0), (1, 1), (3, 3), (4, 2)])
  | 15, .blackPinchB => ([.sp2 3 1 4], [(0, 0), (1, 1), (2, 2), (4, 3)])
  | 16, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 16, .blackPinchA => ([.y2d 2 0 3 4], [(0, 0), (1, 1), (3, 3), (4, 2)])
  | 16, .blackPinchB => ([.y2d 3 1 2 4], [(0, 0), (1, 1), (2, 2), (4, 3)])
  | 17, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 17, .blackPinchA => ([.sp2 2 0 4], [(0, 0), (1, 1), (3, 3), (4, 2)])
  | 17, .blackPinchB => ([.y2d 3 0 1 4], [(0, 0), (1, 1), (2, 2), (4, 3)])
  | 18, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 18, .blackPinchA => ([], [(0, 0), (1, 1), (2, 4), (3, 3), (4, 2)])
  | 18, .blackPinchB => ([.y2d 3 1 2 4], [(0, 0), (1, 1), (2, 2), (4, 3)])
  | 19, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 19, .blackPinchA => ([.y2d 2 0 3 4], [(0, 0), (1, 1), (3, 3), (4, 2)])
  | 19, .blackPinchB => ([], [(0, 0), (1, 1), (2, 2), (3, 4), (4, 3)])
  | 20, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 20, .blackPinchA => ([.d2y 5 0 1 2, .y2d 2 3 4 5], [(0, 0), (1, 1), (3, 3), (4, 2), (5, 4)])
  | 20, .blackPinchB => ([.y2d 3 1 2 4], [(0, 0), (1, 1), (2, 2), (4, 3)])
  | 21, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3)])
  | 21, .blackPinchA => ([.y2d 2 0 3 4], [(0, 0), (1, 1), (3, 3), (4, 2)])
  | 21, .blackPinchB => ([.d2y 5 0 1 3, .y2d 3 2 4 5], [(0, 0), (1, 1), (2, 2), (4, 3), (5, 4)])
  | 22, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)])
  | 22, .blackPinchA => ([.sp2 2 4 5], [(0, 0), (1, 1), (3, 3), (4, 4), (5, 2)])
  | 22, .blackPinchB => ([.y2d 3 1 4 5], [(0, 0), (1, 1), (2, 2), (4, 4), (5, 3)])
  | 23, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)])
  | 23, .blackPinchA => ([.d2y 6 0 4 2, .sp2 2 5 6, .y2d 4 1 3 6], [(0, 0), (1, 1), (3, 3), (5, 2), (6, 4)])
  | 23, .blackPinchB => ([.sp2 3 4 5], [(0, 0), (1, 1), (2, 2), (4, 4), (5, 3)])
  | 24, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)])
  | 24, .blackPinchA => ([.y2d 2 3 4 5], [(0, 0), (1, 1), (3, 3), (4, 4), (5, 2)])
  | 24, .blackPinchB => ([.d2y 6 1 4 3, .y2d 3 2 5 6, .d2y 7 2 4 6, .sp2 4 0 7, .y2d 6 1 5 7], [(0, 0), (1, 1), (2, 2), (5, 3), (7, 4)])
  | 25, .whitePinch => ([], [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)])
  | 25, .blackPinchA => ([.d2y 6 0 4 2, .y2d 4 1 3 6, .y2d 2 3 5 6], [(0, 0), (1, 1), (3, 3), (5, 2), (6, 4)])
  | _, _ => ([.y2d 3 2 4 5], [(0, 0), (1, 1), (2, 2), (4, 4), (5, 3)])

/-! ### Section 7: Complete Classification Certificates for $k \in \{1, 2, 3\}$ (156 Cases) -/

/-- Classification certificate for a glued toroidal graph `fGluePos (automatonState s) k swap`. -/
inductive GluedCert where
  | reducible (moves : List AtomicMove)
  | p7Minor (m : PetersenMember) (branchSets : List (List Nat))
  deriving DecidableEq, Repr

/-- Explicit certificates for all $3 \times 26 \times 2 = 156$ glued cases at $k \in \{1, 2, 3\}$
(126 Y-Δ-Y reductions + 30 explicit $\mathcal{P}_7$ minor branch-set models). -/
def gluedCert (k : Nat) (s : Fin 26) (swap : Bool) : GluedCert :=
  match k, s.val, swap with
  | 1, 0, false => .reducible [.sp1 0 1, .sp0 1]
  | 1, 0, true => .reducible [.sp1 0 1, .sp0 1]
  | 1, 1, false => .reducible [.sp1 0 1, .sp0 1]
  | 1, 1, true => .reducible [.sp1 0 1, .sp0 1]
  | 1, 2, false => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 2, true => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 3, false => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 3, true => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 4, false => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 4, true => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 5, false => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 5, true => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 6, false => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 6, true => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 7, false => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 7, true => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 8, false => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 8, true => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 9, false => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 9, true => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 10, false => .reducible [.sp2 2 0 1, .sp2 0 1 3, .sp1 1 3, .sp0 3]
  | 1, 10, true => .reducible [.sp2 2 0 1, .sp2 0 1 3, .sp1 1 3, .sp0 3]
  | 1, 11, false => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 11, true => .reducible [.sp2 0 1 2, .sp1 1 2, .sp0 2]
  | 1, 12, false => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 12, true => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 13, false => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 13, true => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 14, false => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 14, true => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 15, false => .reducible [.sp2 2 0 1, .sp2 0 1 3, .sp1 1 3, .sp0 3]
  | 1, 15, true => .reducible [.sp2 2 0 1, .sp2 0 1 3, .sp1 1 3, .sp0 3]
  | 1, 16, false => .reducible [.y2d 0 1 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 16, true => .reducible [.y2d 0 1 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 17, false => .reducible [.sp2 2 0 1, .sp2 0 1 3, .sp1 1 3, .sp0 3]
  | 1, 17, true => .reducible [.sp2 2 0 1, .sp2 0 1 3, .sp1 1 3, .sp0 3]
  | 1, 18, false => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 18, true => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 19, false => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 19, true => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 20, false => .reducible [.y2d 0 1 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 20, true => .reducible [.y2d 0 1 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 21, false => .reducible [.y2d 0 1 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 21, true => .reducible [.y2d 0 1 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 1, 22, false => .reducible [.y2d 0 2 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 1, 22, true => .reducible [.y2d 0 2 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 1, 23, false => .reducible [.y2d 0 2 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 1, 23, true => .reducible [.y2d 0 2 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 1, 24, false => .reducible [.y2d 0 2 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 1, 24, true => .reducible [.y2d 0 2 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 1, 25, false => .reducible [.y2d 0 2 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 1, 25, true => .reducible [.y2d 0 2 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 0, false => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 2, 0, true => .reducible [.sp2 0 2 3, .sp2 1 2 3, .sp1 2 3, .sp0 3]
  | 2, 1, false => .reducible [.sp2 2 0 1, .sp2 0 1 3, .sp1 1 3, .sp0 3]
  | 2, 1, true => .reducible [.sp2 2 0 1, .sp2 0 1 3, .sp1 1 3, .sp0 3]
  | 2, 2, false => .reducible [.sp2 1 3 4, .y2d 0 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 2, true => .reducible [.sp2 1 3 4, .y2d 0 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 3, false => .reducible [.sp2 0 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 3, true => .reducible [.sp2 0 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 4, false => .reducible [.y2d 1 0 3 4, .y2d 0 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 4, true => .reducible [.y2d 1 0 3 4, .y2d 0 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 5, false => .reducible [.y2d 0 1 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 5, true => .reducible [.y2d 0 1 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 6, false => .reducible [.y2d 0 2 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 6, true => .reducible [.y2d 0 2 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 7, false => .reducible [.y2d 0 2 4 5, .sp2 2 4 5, .y2d 1 3 4 5, .sp2 3 4 5, .sp1 4 5, .sp0 5]
  | 2, 7, true => .reducible [.y2d 0 2 4 5, .sp2 2 4 5, .y2d 1 3 4 5, .sp2 3 4 5, .sp1 4 5, .sp0 5]
  | 2, 8, false => .reducible [.y2d 0 2 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 8, true => .reducible [.y2d 0 2 3 4, .y2d 1 2 3 4, .sp2 2 3 4, .sp1 3 4, .sp0 4]
  | 2, 9, false => .reducible [.y2d 3 0 1 2, .y2d 0 1 2 4, .sp2 1 2 4, .sp1 2 4, .sp0 4]
  | 2, 9, true => .reducible [.y2d 3 0 1 2, .y2d 0 1 2 4, .sp2 1 2 4, .sp1 2 4, .sp0 4]
  | 2, 10, false => .reducible [.y2d 2 0 4 5, .y2d 0 1 4 5, .y2d 1 3 4 5, .sp2 3 4 5, .sp1 4 5, .sp0 5]
  | 2, 10, true => .reducible [.y2d 2 0 4 5, .y2d 0 1 4 5, .y2d 1 3 4 5, .sp2 3 4 5, .sp1 4 5, .sp0 5]
  | 2, 11, false => .reducible [.y2d 3 0 1 2, .y2d 0 1 2 4, .sp2 1 2 4, .sp1 2 4, .sp0 4]
  | 2, 11, true => .reducible [.y2d 3 0 1 2, .y2d 0 1 2 4, .sp2 1 2 4, .sp1 2 4, .sp0 4]
  | 2, 12, false => .reducible [.y2d 0 2 4 5, .y2d 2 1 4 5, .y2d 1 3 4 5, .sp2 3 4 5, .sp1 4 5, .sp0 5]
  | 2, 12, true => .reducible [.y2d 0 2 4 5, .y2d 2 1 4 5, .y2d 1 3 4 5, .sp2 3 4 5, .sp1 4 5, .sp0 5]
  | 2, 13, false => .reducible [.y2d 0 2 4 5, .y2d 1 3 4 5, .y2d 2 3 4 5, .sp2 3 4 5, .sp1 4 5, .sp0 5]
  | 2, 13, true => .reducible [.y2d 0 2 4 5, .y2d 1 3 4 5, .y2d 2 3 4 5, .sp2 3 4 5, .sp1 4 5, .sp0 5]
  | 2, 14, false => .reducible [.y2d 1 3 4 5, .y2d 2 0 4 5, .y2d 0 3 4 5, .sp2 3 4 5, .sp1 4 5, .sp0 5]
  | 2, 14, true => .reducible [.y2d 1 3 4 5, .y2d 2 0 4 5, .y2d 0 3 4 5, .sp2 3 4 5, .sp1 4 5, .sp0 5]
  | 2, 15, false => .reducible [.y2d 3 1 4 5, .d2y 6 0 1 2, .y2d 0 4 5 6, .y2d 1 4 5 6, .y2d 2 4 5 6, .sp2 4 5 6, .sp1 5 6, .sp0 6]
  | 2, 15, true => .reducible [.y2d 3 1 4 5, .d2y 6 0 1 2, .y2d 0 4 5 6, .y2d 1 4 5 6, .y2d 2 4 5 6, .sp2 4 5 6, .sp1 5 6, .sp0 6]
  | 2, 16, false => .reducible [.d2y 6 0 1 4, .y2d 0 2 5 6, .y2d 1 3 5 6, .y2d 4 2 3 6, .y2d 2 3 5 6, .sp2 3 5 6, .sp1 5 6, .sp0 6]
  | 2, 16, true => .reducible [.d2y 6 0 1 4, .y2d 0 2 5 6, .y2d 1 3 5 6, .y2d 4 2 3 6, .y2d 2 3 5 6, .sp2 3 5 6, .sp1 5 6, .sp0 6]
  | 2, 17, false => .reducible [.y2d 2 0 4 5, .d2y 6 0 1 3, .y2d 0 4 5 6, .y2d 1 4 5 6, .y2d 3 4 5 6, .sp2 4 5 6, .sp1 5 6, .sp0 6]
  | 2, 17, true => .reducible [.y2d 2 0 4 5, .d2y 6 0 1 3, .y2d 0 4 5 6, .y2d 1 4 5 6, .y2d 3 4 5 6, .sp2 4 5 6, .sp1 5 6, .sp0 6]
  | 2, 18, false => .reducible [.y2d 0 2 4 5, .d2y 6 1 2 3, .y2d 1 4 5 6, .y2d 2 4 5 6, .y2d 3 4 5 6, .sp2 4 5 6, .sp1 5 6, .sp0 6]
  | 2, 18, true => .reducible [.y2d 0 2 4 5, .d2y 6 1 2 3, .y2d 1 4 5 6, .y2d 2 4 5 6, .y2d 3 4 5 6, .sp2 4 5 6, .sp1 5 6, .sp0 6]
  | 2, 19, false => .reducible [.y2d 1 3 4 5, .d2y 6 0 2 3, .y2d 0 4 5 6, .y2d 2 4 5 6, .y2d 3 4 5 6, .sp2 4 5 6, .sp1 5 6, .sp0 6]
  | 2, 19, true => .reducible [.y2d 1 3 4 5, .d2y 6 0 2 3, .y2d 0 4 5 6, .y2d 2 4 5 6, .y2d 3 4 5 6, .sp2 4 5 6, .sp1 5 6, .sp0 6]
  | 2, 20, false => .reducible [.d2y 6 0 1 4, .y2d 0 2 5 6, .y2d 4 2 3 6, .d2y 7 1 2 3, .y2d 1 5 6 7, .y2d 2 5 6 7, .y2d 3 5 6 7, .sp2 5 6 7, .sp1 6 7, .sp0 7]
  | 2, 20, true => .reducible [.d2y 6 0 1 4, .y2d 0 2 5 6, .y2d 4 2 3 6, .d2y 7 1 2 3, .y2d 1 5 6 7, .y2d 2 5 6 7, .y2d 3 5 6 7, .sp2 5 6 7, .sp1 6 7, .sp0 7]
  | 2, 21, false => .reducible [.d2y 6 0 1 4, .y2d 1 3 5 6, .y2d 4 2 3 6, .d2y 7 0 2 3, .y2d 0 5 6 7, .y2d 2 5 6 7, .y2d 3 5 6 7, .sp2 5 6 7, .sp1 6 7, .sp0 7]
  | 2, 21, true => .reducible [.d2y 6 0 1 4, .y2d 1 3 5 6, .y2d 4 2 3 6, .d2y 7 0 2 3, .y2d 0 5 6 7, .y2d 2 5 6 7, .y2d 3 5 6 7, .sp2 5 6 7, .sp1 6 7, .sp0 7]
  | 2, 22, false => .reducible [.y2d 0 4 5 6, .y2d 2 4 5 6, .d2y 7 1 3 4, .y2d 1 5 6 7, .y2d 3 5 6 7, .y2d 4 5 6 7, .sp2 5 6 7, .sp1 6 7, .sp0 7]
  | 2, 22, true => .reducible [.y2d 0 4 5 6, .y2d 2 4 5 6, .d2y 7 1 3 4, .y2d 1 5 6 7, .y2d 3 5 6 7, .y2d 4 5 6 7, .sp2 5 6 7, .sp1 6 7, .sp0 7]
  | 2, 23, false => .reducible [.y2d 1 4 5 6, .y2d 3 4 5 6, .d2y 7 0 2 4, .y2d 0 5 6 7, .y2d 2 5 6 7, .y2d 4 5 6 7, .sp2 5 6 7, .sp1 6 7, .sp0 7]
  | 2, 23, true => .reducible [.y2d 1 4 5 6, .y2d 3 4 5 6, .d2y 7 0 2 4, .y2d 0 5 6 7, .y2d 2 5 6 7, .y2d 4 5 6 7, .sp2 5 6 7, .sp1 6 7, .sp0 7]
  | 2, 24, false => .reducible [.y2d 0 4 5 6, .d2y 7 1 3 4, .y2d 1 5 6 7, .d2y 8 2 5 3, .y2d 2 4 6 8, .y2d 3 6 7 8, .d2y 9 4 5 6, .y2d 4 7 8 9, .y2d 5 7 8 9, .y2d 6 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 2, 24, true => .reducible [.y2d 0 4 5 6, .d2y 7 1 3 4, .y2d 1 5 6 7, .d2y 8 2 5 3, .y2d 2 4 6 8, .y2d 3 6 7 8, .d2y 9 4 5 6, .y2d 4 7 8 9, .y2d 5 7 8 9, .y2d 6 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 2, 25, false => .reducible [.y2d 1 4 5 6, .d2y 7 0 2 4, .y2d 0 5 6 7, .d2y 8 2 5 3, .y2d 2 6 7 8, .y2d 3 4 6 8, .d2y 9 4 5 6, .y2d 4 7 8 9, .y2d 5 7 8 9, .y2d 6 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 2, 25, true => .reducible [.y2d 1 4 5 6, .d2y 7 0 2 4, .y2d 0 5 6 7, .d2y 8 2 5 3, .y2d 2 6 7 8, .y2d 3 4 6 8, .d2y 9 4 5 6, .y2d 4 7 8 9, .y2d 5 7 8 9, .y2d 6 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 3, 0, false => .reducible [.d2y 6 0 2 4, .y2d 0 3 5 6, .y2d 2 1 5 6, .y2d 4 1 3 6, .y2d 1 3 5 6, .sp2 3 5 6, .sp1 5 6, .sp0 6]
  | 3, 0, true => .reducible [.d2y 6 0 2 4, .y2d 0 3 5 6, .y2d 2 1 5 6, .y2d 4 1 3 6, .y2d 1 3 5 6, .sp2 3 5 6, .sp1 5 6, .sp0 6]
  | 3, 1, false => .reducible [.d2y 6 2 4 0, .y2d 2 1 5 6, .y2d 4 1 3 6, .d2y 7 0 1 3, .y2d 0 5 6 7, .y2d 1 5 6 7, .y2d 3 5 6 7, .sp2 5 6 7, .sp1 6 7, .sp0 7]
  | 3, 1, true => .reducible [.d2y 6 2 4 0, .y2d 2 1 5 6, .y2d 4 1 3 6, .d2y 7 0 1 3, .y2d 0 5 6 7, .y2d 1 5 6 7, .y2d 3 5 6 7, .sp2 5 6 7, .sp1 6 7, .sp0 7]
  | 3, 2, false => .reducible [.d2y 7 3 5 1, .y2d 1 4 6 7, .y2d 3 0 6 7, .y2d 2 0 5 6, .d2y 8 0 4 5, .y2d 0 6 7 8, .y2d 4 6 7 8, .y2d 5 6 7 8, .sp2 6 7 8, .sp1 7 8, .sp0 8]
  | 3, 2, true => .reducible [.d2y 7 3 5 1, .y2d 1 4 6 7, .y2d 3 0 6 7, .y2d 2 0 5 6, .d2y 8 0 4 5, .y2d 0 6 7 8, .y2d 4 6 7 8, .y2d 5 6 7 8, .sp2 6 7 8, .sp1 7 8, .sp0 8]
  | 3, 3, false => .reducible [.d2y 7 3 5 0, .y2d 0 4 6 7, .y2d 3 1 6 7, .y2d 2 1 5 6, .d2y 8 1 4 5, .y2d 1 6 7 8, .y2d 4 6 7 8, .y2d 5 6 7 8, .sp2 6 7 8, .sp1 7 8, .sp0 8]
  | 3, 3, true => .reducible [.d2y 7 3 5 0, .y2d 0 4 6 7, .y2d 3 1 6 7, .y2d 2 1 5 6, .d2y 8 1 4 5, .y2d 1 6 7 8, .y2d 4 6 7 8, .y2d 5 6 7 8, .sp2 6 7 8, .sp1 7 8, .sp0 8]
  | 3, 4, false => .reducible [.y2d 2 0 5 6, .d2y 7 0 3 1, .y2d 3 5 6 7, .d2y 8 0 4 5, .y2d 0 6 7 8, .y2d 4 1 6 8, .d2y 9 1 5 6, .y2d 1 7 8 9, .y2d 5 7 8 9, .y2d 6 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 3, 4, true => .reducible [.y2d 2 0 5 6, .d2y 7 0 3 1, .y2d 3 5 6 7, .d2y 8 0 4 5, .y2d 0 6 7 8, .y2d 4 1 6 8, .d2y 9 1 5 6, .y2d 1 7 8 9, .y2d 5 7 8 9, .y2d 6 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 3, 5, false => .reducible [.y2d 2 1 5 6, .d2y 7 0 3 1, .y2d 3 5 6 7, .d2y 8 0 4 5, .y2d 0 6 7 8, .y2d 4 1 6 8, .d2y 9 1 5 6, .y2d 1 7 8 9, .y2d 5 7 8 9, .y2d 6 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 3, 5, true => .reducible [.y2d 2 1 5 6, .d2y 7 0 3 1, .y2d 3 5 6 7, .d2y 8 0 4 5, .y2d 0 6 7 8, .y2d 4 1 6 8, .d2y 9 1 5 6, .y2d 1 7 8 9, .y2d 5 7 8 9, .y2d 6 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 3, 6, false => .reducible [.y2d 0 2 3 4, .d2y 7 1 2 5, .y2d 5 3 4 7, .d2y 8 1 6 3, .y2d 1 4 7 8, .y2d 6 2 4 8, .d2y 9 2 3 4, .y2d 2 7 8 9, .y2d 3 7 8 9, .y2d 4 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 3, 6, true => .reducible [.y2d 0 2 3 4, .d2y 7 1 2 5, .y2d 5 3 4 7, .d2y 8 1 6 3, .y2d 1 4 7 8, .y2d 6 2 4 8, .d2y 9 2 3 4, .y2d 2 7 8 9, .y2d 3 7 8 9, .y2d 4 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 3, 7, false => .reducible [.y2d 0 2 4 5, .y2d 1 3 4 5, .d2y 8 4 2 6, .y2d 2 5 7 8, .y2d 6 3 5 8, .d2y 9 3 4 5, .y2d 3 7 8 9, .y2d 4 7 8 9, .y2d 5 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 3, 7, true => .reducible [.y2d 0 2 4 5, .y2d 1 3 4 5, .d2y 8 4 2 6, .y2d 2 5 7 8, .y2d 6 3 5 8, .d2y 9 3 4 5, .y2d 3 7 8 9, .y2d 4 7 8 9, .y2d 5 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 3, 8, false => .reducible [.y2d 1 2 3 4, .d2y 7 0 2 5, .y2d 5 3 4 7, .d2y 8 0 6 3, .y2d 0 4 7 8, .y2d 6 2 4 8, .d2y 9 2 3 4, .y2d 2 7 8 9, .y2d 3 7 8 9, .y2d 4 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 3, 8, true => .reducible [.y2d 1 2 3 4, .d2y 7 0 2 5, .y2d 5 3 4 7, .d2y 8 0 6 3, .y2d 0 4 7 8, .y2d 6 2 4 8, .d2y 9 2 3 4, .y2d 2 7 8 9, .y2d 3 7 8 9, .y2d 4 7 8 9, .sp2 7 8 9, .sp1 8 9, .sp0 9]
  | 3, 9, false => .p7Minor .k331 [[0], [5], [2], [3], [1], [4], [6]]
  | 3, 9, true => .p7Minor .k331 [[0], [5], [2], [3], [1], [4], [6]]
  | 3, 10, false => .reducible [.y2d 2 0 6 7, .y2d 3 1 6 7, .d2y 8 0 1 4, .y2d 4 6 7 8, .d2y 9 0 5 6, .y2d 0 7 8 9, .y2d 5 1 7 9, .d2y 10 1 6 7, .y2d 1 8 9 10, .y2d 6 8 9 10, .y2d 7 8 9 10, .sp2 8 9 10, .sp1 9 10, .sp0 10]
  | 3, 10, true => .reducible [.y2d 3 1 6 7, .y2d 2 0 6 7, .d2y 8 0 1 4, .y2d 4 6 7 8, .d2y 9 0 5 6, .y2d 0 7 8 9, .y2d 5 1 7 9, .d2y 10 1 6 7, .y2d 1 8 9 10, .y2d 6 8 9 10, .y2d 7 8 9 10, .sp2 8 9 10, .sp1 9 10, .sp0 10]
  | 3, 11, false => .p7Minor .k331 [[1], [5], [2], [3], [0], [4], [6]]
  | 3, 11, true => .p7Minor .k331 [[1], [5], [2], [3], [0], [4], [6]]
  | 3, 12, false => .p7Minor .p8b [[2], [4], [5], [1], [6], [7], [0], [3]]
  | 3, 12, true => .p7Minor .p8b [[2], [4], [5], [1], [6], [7], [0], [3]]
  | 3, 13, false => .reducible [.y2d 0 2 4 5, .y2d 1 3 4 5, .d2y 8 2 3 6, .y2d 6 4 5 8, .d2y 9 2 7 4, .y2d 2 5 8 9, .y2d 7 3 5 9, .d2y 10 3 4 5, .y2d 3 8 9 10, .y2d 4 8 9 10, .y2d 5 8 9 10, .sp2 8 9 10, .sp1 9 10, .sp0 10]
  | 3, 13, true => .reducible [.y2d 0 2 4 5, .y2d 1 3 4 5, .d2y 8 2 3 6, .y2d 6 4 5 8, .d2y 9 2 7 4, .y2d 2 5 8 9, .y2d 7 3 5 9, .d2y 10 3 4 5, .y2d 3 8 9 10, .y2d 4 8 9 10, .y2d 5 8 9 10, .sp2 8 9 10, .sp1 9 10, .sp0 10]
  | 3, 14, false => .p7Minor .p8b [[3], [4], [5], [0], [6], [7], [1], [2]]
  | 3, 14, true => .p7Minor .p8b [[3], [4], [5], [0], [6], [7], [1], [2]]
  | 3, 15, false => .p7Minor .p8b [[2], [4], [5], [1], [6], [7], [0], [3]]
  | 3, 15, true => .p7Minor .p8b [[2], [4], [5], [1], [6], [7], [0], [3]]
  | 3, 16, false => .p7Minor .k331 [[1], [6], [4], [5], [0, 2], [3], [7]]
  | 3, 16, true => .p7Minor .k331 [[1], [6], [4], [5], [0, 2], [3], [7]]
  | 3, 17, false => .p7Minor .p8b [[3], [4], [5], [0], [6], [7], [1], [2]]
  | 3, 17, true => .p7Minor .p8b [[3], [4], [5], [0], [6], [7], [1], [2]]
  | 3, 18, false => .p7Minor .p8b [[4], [5], [2], [1], [6], [7], [0], [3]]
  | 3, 18, true => .p7Minor .p8b [[4], [5], [2], [1], [6], [7], [0], [3]]
  | 3, 19, false => .p7Minor .p8b [[4], [5], [3], [0], [6], [7], [1], [2]]
  | 3, 19, true => .p7Minor .p8b [[4], [5], [3], [0], [6], [7], [1], [2]]
  | 3, 20, false => .p7Minor .p8b [[4], [5], [2], [1], [6], [7], [0], [3]]
  | 3, 20, true => .p7Minor .p8b [[4], [5], [2], [1], [6], [7], [0], [3]]
  | 3, 21, false => .p7Minor .p8b [[4], [5], [3], [0], [6], [7], [1], [2]]
  | 3, 21, true => .p7Minor .p8b [[4], [5], [3], [0], [6], [7], [1], [2]]
  | 3, 22, false => .p7Minor .p8a [[4], [5], [6], [7], [8], [1, 3], [0], [2]]
  | 3, 22, true => .p7Minor .p8a [[4], [5], [6], [7], [8], [1, 3], [0], [2]]
  | 3, 23, false => .p7Minor .p8a [[4], [5], [6], [7], [8], [0, 2], [1], [3]]
  | 3, 23, true => .p7Minor .p8a [[4], [5], [6], [7], [8], [0, 2], [1], [3]]
  | 3, 24, false => .p7Minor .p8a [[4], [5], [6], [7], [8], [1, 3], [0], [2]]
  | 3, 24, true => .p7Minor .p8a [[4], [5], [6], [7], [8], [1, 3], [0], [2]]
  | 3, 25, false => .p7Minor .p8a [[4], [5], [6], [7], [8], [0, 2], [1], [3]]
  | _, _, _ => .p7Minor .p8a [[4], [5], [6], [7], [8], [0, 2], [1], [3]]

/-! #### Kernel Verification of All 26 States & 78 Transitions -/

private def allStates : List (Fin 26) :=
  List.finRange 26

private theorem mem_allStates (s : Fin 26) : s ∈ allStates := by
  revert s; decide

private def allOps : List Op :=
  [.whitePinch, .blackPinchA, .blackPinchB]

private def checkAllStatesValid : Bool :=
  allStates.all fun s => f4Valid (automatonState s)

private theorem checkAllStatesValid_eq_true : checkAllStatesValid = true := by decide

theorem automatonState_valid (s : Fin 26) : f4Valid (automatonState s) = true :=
  List.all_eq_true.mp checkAllStatesValid_eq_true s (mem_allStates s)

/-- Canonical `FourTermGraph` for automaton state `s : Fin 26`. -/
def stateGraph (s : Fin 26) : FourTermGraph :=
  f4ToFourTerm (automatonState s) (automatonState_valid s)

private def checkAll78Transitions : Bool :=
  allStates.all fun s =>
    allOps.all fun op =>
      let cert := transCert s op
      checkTermCert (fApplyOp (automatonState s) op) (automatonState (trans s op)) cert.1 cert.2

/-- **Kernel verification of all 78 transitions of the 26-state automaton.** -/
theorem all_78_transitions_valid : checkAll78Transitions = true := by decide

theorem automaton_transition_sound (s : Fin 26) (op : Op) :
    Safe4TermEquiv (applyOp (stateGraph s) op) (stateGraph (trans s op)) := by
  have h1 := List.all_eq_true.mp all_78_transitions_valid s (mem_allStates s)
  have hop : op ∈ allOps := by cases op <;> simp [allOps]
  have h2 := List.all_eq_true.mp h1 op hop
  have hstep := safe4TermStep_applyOp_f4 (automatonState_valid s) op
  have hcert := checkTermCert_sound (fApplyOp (automatonState s) op) (automatonState (trans s op))
    (transCert s op).1 (transCert s op).2 (f4Valid_applyOp (automatonState_valid s) op)
    (automatonState_valid (trans s op)) h2
  exact ReflTransGen.head hstep hcert

private theorem baseFourTerm_equiv_state0 :
    Safe4TermEquiv baseFourTerm (stateGraph ⟨0, by decide⟩) := by
  let e : GraphIso baseFourTerm.G (stateGraph ⟨0, by decide⟩).G :=
    GraphIso.ofSameVerts
      (fun x => by
        dsimp only [baseFourTerm, stateGraph, f4ToFourTerm, fToActive, automatonState, dedupList]
        simp)
      (fun {x y} _ _ => by
        dsimp only [baseFourTerm, stateGraph, f4ToFourTerm, fToActive, automatonState, fAdj]
        simp)
  exact ReflTransGen.single (Safe4TermStep.iso e rfl rfl rfl rfl)

/-- **26-State Finite Automaton Closure Theorem (`all_braids_reduce_to_26_states`):**
For EVERY finite sequence of braid operations `ops : List Op`, the 4-terminal top-collar
graph `H_top ops` is completely-safe 4-terminal Y-Δ-Y equivalent to `stateGraph (runAutomaton ops)`. -/
theorem all_braids_reduce_to_26_states (ops : List Op) :
    Safe4TermEquiv (H_top ops) (stateGraph (runAutomaton ops)) := by
  have aux : ∀ (l : List Op) (H : FourTermGraph) (s : Fin 26),
      Safe4TermEquiv H (stateGraph s) →
      Safe4TermEquiv (l.foldl applyOp H) (stateGraph (l.foldl trans s)) := by
    intro l
    induction l with
    | nil => intro H s h; exact h
    | cons op rest ih =>
      intro H s h
      simp only [List.foldl_cons]
      exact ih (applyOp H op) (trans s op)
        ((safe4TermEquiv_applyOp h op).trans (automaton_transition_sound s op))
  exact aux ops baseFourTerm ⟨0, by decide⟩ baseFourTerm_equiv_state0

/-! #### Kernel Verification of All 156 Glued Cases at $k \in \{1, 2, 3\}$ -/

private def checkGluedCase (k : Nat) (s : Fin 26) (swap : Bool) : Bool :=
  let g := fGluePos (automatonState s) k swap
  match gluedCert k s swap with
  | .reducible moves => checkRedMoves g moves
  | .p7Minor m bs => checkMinorCert g m bs

private def checkAllK1 : Bool :=
  allStates.all fun s => checkGluedCase 1 s false && checkGluedCase 1 s true

private def checkAllK2 : Bool :=
  allStates.all fun s => checkGluedCase 2 s false && checkGluedCase 2 s true

private def checkAllK3 : Bool :=
  allStates.all fun s => checkGluedCase 3 s false && checkGluedCase 3 s true

/-- **Kernel verification of all 52 glued cases at $k = 1$ (all 52 Y-Δ-Y-reducible).** -/
theorem all_k1_cases_valid : checkAllK1 = true := by decide

/-- **Kernel verification of all 52 glued cases at $k = 2$ (all 52 Y-Δ-Y-reducible).** -/
theorem all_k2_cases_valid : checkAllK2 = true := by decide

/-- **Kernel verification of all 52 glued cases at $k = 3$ (22 Y-Δ-Y-reducible + 30 $\mathcal{P}_7$ minors).** -/
theorem all_k3_cases_valid : checkAllK3 = true := by decide

private theorem checkAllK1_reducible (s : Fin 26) (swap : Bool) :
    IsYDeltaReducible (glueTorus (stateGraph s) 1 swap) := by
  have h1 := List.all_eq_true.mp all_k1_cases_valid s (mem_allStates s)
  simp only [Bool.and_eq_true] at h1
  have hc : checkGluedCase 1 s swap = true := by cases swap; exact h1.1; exact h1.2
  have hiso : GraphIso (glueTorus (stateGraph s) 1 swap)
      (fToActive (fGluePos (automatonState s) 1 swap)) := by
    simp only [glueTorus, show (1 : Nat) ≠ 0 by decide, ite_false]
    exact iso_fGluePos (automatonState s) (automatonState_valid s) 1 swap
  have hnd := fGluePos_nodup (automatonState s) (automatonState_valid s) 1 swap
  have hk1_red : (allStates.all fun t =>
      match gluedCert 1 t false, gluedCert 1 t true with
      | .reducible _, .reducible _ => true
      | _, _ => false) = true := by decide
  have hred_flag := List.all_eq_true.mp hk1_red s (mem_allStates s)
  dsimp only [checkGluedCase] at hc
  cases hcf : gluedCert 1 s false <;> cases hct : gluedCert 1 s true
  · cases swap
    · rw [hcf] at hc; exact isYDeltaReducible_of_graphIso hiso (checkRedMoves_sound _ _ hnd hc)
    · rw [hct] at hc; exact isYDeltaReducible_of_graphIso hiso (checkRedMoves_sound _ _ hnd hc)
  · rw [hcf, hct] at hred_flag; cases hred_flag
  · rw [hcf, hct] at hred_flag; cases hred_flag
  · rw [hcf, hct] at hred_flag; cases hred_flag

private theorem glued_state_classified (k : Nat) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (s : Fin 26) (swap : Bool) :
    IsYDeltaReducible (glueTorus (stateGraph s) k swap) ∨
    HasP7Minor (glueTorus (stateGraph s) k swap) := by
  have hk0 : k ≠ 0 := by omega
  have hc : checkGluedCase k s swap = true := by
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have h1 := List.all_eq_true.mp all_k1_cases_valid s (mem_allStates s)
      simp only [Bool.and_eq_true] at h1
      cases swap; exact h1.1; exact h1.2
    · have h1 := List.all_eq_true.mp all_k2_cases_valid s (mem_allStates s)
      simp only [Bool.and_eq_true] at h1
      cases swap; exact h1.1; exact h1.2
    · have h1 := List.all_eq_true.mp all_k3_cases_valid s (mem_allStates s)
      simp only [Bool.and_eq_true] at h1
      cases swap; exact h1.1; exact h1.2
  have hiso : GraphIso (glueTorus (stateGraph s) k swap)
      (fToActive (fGluePos (automatonState s) k swap)) := by
    simp only [glueTorus, if_neg hk0]
    exact iso_fGluePos (automatonState s) (automatonState_valid s) k swap
  have hnd := fGluePos_nodup (automatonState s) (automatonState_valid s) k swap
  dsimp only [checkGluedCase] at hc
  cases hcert : gluedCert k s swap with
  | reducible moves =>
    rw [hcert] at hc
    exact Or.inl (isYDeltaReducible_of_graphIso hiso (checkRedMoves_sound _ moves hnd hc))
  | p7Minor m bs =>
    rw [hcert] at hc
    exact Or.inr (hasP7Minor_of_graphIso hiso ⟨m, checkMinorCert_sound _ m bs hc⟩)

/-- **Complete Classification for $k \le 3$ (`rep2_t4_k_le_3_complete`):**
For EVERY braid word `ops : List Op`, EVERY `k ≤ 3`, and EVERY `swap : Bool`, the glued
toroidal graph `glueTorus (H_top ops) k swap` is either Y-Δ-Y-reducible or contains a
Petersen-family ($\mathcal{P}_7$) minor. -/
theorem rep2_t4_k_le_3_complete (ops : List Op) (k : Nat) (hk : k ≤ 3) (swap : Bool) :
    IsYDeltaReducible (glueTorus (H_top ops) k swap) ∨
    HasP7Minor (glueTorus (H_top ops) k swap) := by
  have heq := all_braids_reduce_to_26_states ops
  by_cases hk0 : k = 0
  · subst hk0
    left
    rcases safe4TermEquiv_glue_sound heq 1 (by omega) swap with ⟨G1, hr1, ⟨e1⟩⟩
    have hred_state := checkAllK1_reducible (runAutomaton ops) swap
    have hred_k1 : IsYDeltaReducible (glueTorus (H_top ops) 1 swap) :=
      hr1.trans (isYDeltaReducible_of_graphIso e1 hred_state)
    exact isYDeltaReducible_of_isMinor exists_fresh_nat (glueTorus_k0_isMinor_k1 (H_top ops) swap) hred_k1
  · have hk1 : 1 ≤ k := by omega
    rcases safe4TermEquiv_glue_sound heq k hk1 swap with ⟨G2, hr2, ⟨e2⟩⟩
    rcases glued_state_classified k hk1 hk (runAutomaton ops) swap with hred | hp7
    · exact Or.inl (hr2.trans (isYDeltaReducible_of_graphIso e2 hred))
    · exact Or.inr (hasP7Minor_of_ydeltaReachable hr2 (hasP7Minor_of_graphIso e2 hp7))

/-! ### Section 8: Universal $k \ge 4$ Obstruction ($K_{4,4} - e$ Minor) -/

private theorem isConnectedOrder_mono {G1 G2 : ActiveGraph Nat} {B : List Nat}
    (hv : ∀ x ∈ G1.verts, x ∈ G2.verts) (ha : ∀ x y, G1.adj x y → G2.adj x y)
    (hc : IsConnectedOrder G1 B) : IsConnectedOrder G2 B := by
  cases B with
  | nil => exact hc
  | cons r rest =>
    refine ⟨fun v hmem => hv v (hc.1 v hmem), fun i hi => ?_⟩
    rcases hc.2 i hi with ⟨j, hj, hadj⟩
    exact ⟨j, hj, ha _ _ hadj⟩

private theorem isConnectedOrder_append_one {G : ActiveGraph Nat} {B : List Nat} {p w : Nat}
    (hc : IsConnectedOrder G B) (hp : p ∈ B) (hw : w ∈ G.verts) (hadj : G.adj p w) :
    IsConnectedOrder G (B ++ [w]) := by
  cases B with
  | nil => exact False.elim hc
  | cons r rest =>
    simp only [List.cons_append]
    refine ⟨?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with hvr | hv'
      · subst hvr; exact hc.1 v (by simp)
      · rcases List.mem_append.mp hv' with hv1 | hv2
        · exact hc.1 v (List.mem_cons_of_mem r hv1)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
          subst hv2; exact hw
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i < rest.length
      · rcases hc.2 i hilt with ⟨j, hj, hadj_ij⟩
        refine ⟨j, hj, ?_⟩
        have h1 : (r :: (rest ++ [w]))[j]'(by simp; omega) = (r :: rest)[j]'(by simp; omega) := by
          cases j with
          | zero => rfl
          | succ j' =>
            simp only [List.getElem_cons_succ]
            exact List.getElem_append_left (by omega)
        have h2 : (rest ++ [w])[i]'(by simp; omega) = rest[i]'hilt :=
          List.getElem_append_left hilt
        rw [h1, h2]; exact hadj_ij
      · have hieq : i = rest.length := by omega
        subst hieq
        have hlast : (rest ++ [w])[rest.length]'(by simp) = w := by
          rw [List.getElem_append_right (Nat.le_refl _)]; simp
        rw [hlast]
        -- Find index j of p in r :: rest
        let j := (r :: rest).idxOf p
        have hjlt : j < (r :: rest).length := List.idxOf_lt_length_of_mem hp
        have hjle : j ≤ rest.length := by simp at hjlt; omega
        refine ⟨j, hjle, ?_⟩
        have hget : ∀ {l : List Nat} {x : Nat} (hx : x ∈ l),
            l[l.idxOf x]'(List.idxOf_lt_length_of_mem hx) = x := by
          intro l
          induction l with
          | nil => intro _ hx; cases hx
          | cons a t ih =>
            intro x hx
            by_cases hax : a = x
            · subst hax; simp [List.idxOf, List.findIdx_cons]
            · have hne : (a == x) = false := by simp [hax]
              have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
              simp only [List.idxOf, List.findIdx_cons, hne, cond_false, List.getElem_cons_succ]
              exact ih hxt
        have h1 : (r :: (rest ++ [w]))[j]'(by simp; omega) = (r :: rest)[j]'hjlt := by
          have h1_aux : ∀ (k : Nat) (hk1 : k < (r :: (rest ++ [w])).length) (hk2 : k < (r :: rest).length),
              (r :: (rest ++ [w]))[k]'hk1 = (r :: rest)[k]'hk2 := by
            intro k hk1 hk2
            cases k with
            | zero => rfl
            | succ k' =>
              simp only [List.getElem_cons_succ]
              exact List.getElem_append_left (by simp at hk2; omega)
          exact h1_aux j _ hjlt
        rw [h1, hget hp]
        exact hadj

/-- **Disjoint Spanning Paths Lemma (`htop_disjoint_paths`):**
For EVERY braid word `ops : List Op`, `H_top ops` contains two vertex-disjoint
connected-order paths $P_A : u_1 \leadsto a$ and $P_B : v_1 \leadsto b$. -/
theorem htop_disjoint_paths (ops : List Op) :
    ∃ pA pB : List Nat,
      pA ≠ [] ∧ pB ≠ [] ∧
      (pA ++ pB).Nodup ∧
      IsConnectedOrder (H_top ops).G pA ∧
      IsConnectedOrder (H_top ops).G pB ∧
      (H_top ops).u1 ∈ pA ∧ (H_top ops).a ∈ pA ∧
      (H_top ops).v1 ∈ pB ∧ (H_top ops).b ∈ pB := by
  have aux : ∀ (l : List Op) (H : FourTermGraph),
      (∃ pA pB : List Nat,
        pA ≠ [] ∧ pB ≠ [] ∧
        (pA ++ pB).Nodup ∧
        IsConnectedOrder H.G pA ∧ IsConnectedOrder H.G pB ∧
        H.u1 ∈ pA ∧ H.a ∈ pA ∧ H.v1 ∈ pB ∧ H.b ∈ pB) →
      (∃ pA pB : List Nat,
        pA ≠ [] ∧ pB ≠ [] ∧
        (pA ++ pB).Nodup ∧
        IsConnectedOrder (l.foldl applyOp H).G pA ∧ IsConnectedOrder (l.foldl applyOp H).G pB ∧
        (l.foldl applyOp H).u1 ∈ pA ∧ (l.foldl applyOp H).a ∈ pA ∧
        (l.foldl applyOp H).v1 ∈ pB ∧ (l.foldl applyOp H).b ∈ pB) := by
    intro l
    induction l with
    | nil => intro H h; exact h
    | cons op rest ih =>
      intro H ⟨pA, pB, hneA, hneB, hnd, hcA, hcB, hu1, ha, hv1, hb⟩
      simp only [List.foldl_cons]
      apply ih (applyOp H op)
      cases op with
      | whitePinch =>
        exact ⟨pA, pB, hneA, hneB, hnd,
          isConnectedOrder_mono (G1 := H.G) (G2 := (applyOp H .whitePinch).G)
            (fun _ h => h) (fun _ _ h => Or.inl h) hcA,
          isConnectedOrder_mono (G1 := H.G) (G2 := (applyOp H .whitePinch).G)
            (fun _ h => h) (fun _ _ h => Or.inl h) hcB,
          hu1, ha, hv1, hb⟩
      | blackPinchA =>
        have hw : freshNat H.G.verts ∉ H.G.verts := freshNat_not_mem H.G.verts
        have hsubA : ∀ x ∈ pA, x ∈ H.G.verts := by
          cases pA with | nil => exact False.elim (hneA rfl) | cons _ _ => exact hcA.1
        have hsubB : ∀ x ∈ pB, x ∈ H.G.verts := by
          cases pB with | nil => exact False.elim (hneB rfl) | cons _ _ => exact hcB.1
        have hnd' : ((pA ++ [freshNat H.G.verts]) ++ pB).Nodup := by
          rw [List.append_assoc, List.nodup_append]
          have hnd1 := List.nodup_append.mp hnd
          refine ⟨hnd1.1, List.nodup_cons.mpr ⟨fun hm => hw (hsubB _ hm), hnd1.2.1⟩, ?_⟩
          intro x hx y hy
          rcases List.mem_cons.mp hy with rfl | hyB
          · exact fun heq => hw (heq ▸ hsubA x hx)
          · exact hnd1.2.2 x hx y hyB
        have hcA1 : IsConnectedOrder (applyOp H .blackPinchA).G pA :=
          isConnectedOrder_mono (G1 := H.G) (G2 := (applyOp H .blackPinchA).G)
            (fun _ h => List.mem_cons_of_mem _ h) (fun _ _ h => Or.inl h) hcA
        have hcB1 : IsConnectedOrder (applyOp H .blackPinchA).G pB :=
          isConnectedOrder_mono (G1 := H.G) (G2 := (applyOp H .blackPinchA).G)
            (fun _ h => List.mem_cons_of_mem _ h) (fun _ _ h => Or.inl h) hcB
        refine ⟨pA ++ [freshNat H.G.verts], pB, by simp, hneB, hnd',
          isConnectedOrder_append_one hcA1 ha (by dsimp [applyOp, addPendantGraph]; simp)
            (Or.inr (Or.inl ⟨rfl, rfl⟩)),
          hcB1, List.mem_append_left _ hu1, List.mem_append_right _ (by dsimp [applyOp]; simp), hv1, hb⟩
      | blackPinchB =>
        have hw : freshNat H.G.verts ∉ H.G.verts := freshNat_not_mem H.G.verts
        have hsubA : ∀ x ∈ pA, x ∈ H.G.verts := by
          cases pA with | nil => exact False.elim (hneA rfl) | cons _ _ => exact hcA.1
        have hsubB : ∀ x ∈ pB, x ∈ H.G.verts := by
          cases pB with | nil => exact False.elim (hneB rfl) | cons _ _ => exact hcB.1
        have hnd' : (pA ++ (pB ++ [freshNat H.G.verts])).Nodup := by
          rw [← List.append_assoc, List.nodup_append]
          refine ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
          intro x hx y hy heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rw [hy] at heq
          rcases List.mem_append.mp hx with hm1 | hm2
          · exact hw (heq ▸ hsubA x hm1)
          · exact hw (heq ▸ hsubB x hm2)
        have hcA1 : IsConnectedOrder (applyOp H .blackPinchB).G pA :=
          isConnectedOrder_mono (G1 := H.G) (G2 := (applyOp H .blackPinchB).G)
            (fun _ h => List.mem_cons_of_mem _ h) (fun _ _ h => Or.inl h) hcA
        have hcB1 : IsConnectedOrder (applyOp H .blackPinchB).G pB :=
          isConnectedOrder_mono (G1 := H.G) (G2 := (applyOp H .blackPinchB).G)
            (fun _ h => List.mem_cons_of_mem _ h) (fun _ _ h => Or.inl h) hcB
        refine ⟨pA, pB ++ [freshNat H.G.verts], hneA, by simp, hnd',
          hcA1,
          isConnectedOrder_append_one hcB1 hb (by dsimp [applyOp, addPendantGraph]; simp)
            (Or.inr (Or.inl ⟨rfl, rfl⟩)),
          hu1, ha, List.mem_append_left _ hv1, List.mem_append_right _ (by dsimp [applyOp]; simp)⟩
  apply aux ops baseFourTerm
  refine ⟨[0], [1], by simp, by simp, by decide, ?_, ?_, by simp [baseFourTerm],
    by simp [baseFourTerm], by simp [baseFourTerm], by simp [baseFourTerm]⟩
  · exact ⟨fun v hv => by simp [baseFourTerm] at hv ⊢; exact Or.inl hv, fun _ hi => by cases hi⟩
  · exact ⟨fun v hv => by simp [baseFourTerm] at hv ⊢; exact Or.inr hv, fun _ hi => by cases hi⟩

/-- **Universal $k \ge 4$ Obstruction Theorem (`rep2_t4_k_ge_4_has_K44e_minor`):**
For EVERY braid word `ops : List Op`, EVERY `k ≥ 4`, and EVERY `swap : Bool`, the glued
toroidal graph `glueTorus (H_top ops) k swap` contains $K_{4,4} - e$ (`petersenGraph .p8b`)
as a graph minor (via $C_k[\overline{K_2}] \succeq C_4[\overline{K_2}] \supseteq K_{4,4} - e$). -/
theorem rep2_t4_k_ge_4_has_K44e_minor (ops : List Op) (k : Nat) (hk : 4 ≤ k) (swap : Bool) :
    IsMinor (petersenGraph .p8b) (glueTorus (H_top ops) k swap) := by
  have hk0 : k ≠ 0 := by omega
  simp only [glueTorus, if_neg hk0]
  let H := H_top ops
  let G := gluePos H k swap
  let b := freshNat H.G.verts
  rcases htop_disjoint_paths ops with ⟨pA, pB, hneA, hneB, hndAB, hcA, hcB, hu1, ha, hv1, hb⟩
  have hsubA : ∀ x ∈ pA, x ∈ H.G.verts := by
    cases pA with | nil => exact False.elim (hneA rfl) | cons _ _ => exact hcA.1
  have hsubB : ∀ x ∈ pB, x ∈ H.G.verts := by
    cases pB with | nil => exact False.elim (hneB rfl) | cons _ _ => exact hcB.1
  let B5 : List Nat := (List.range (k - 3)).map (fun i => b + 2 * (i + 2))
  let B6 : List Nat := (List.range (k - 3)).map (fun i => b + 2 * (i + 2) + 1)
  let bs : List (List Nat) := [pA, pB, [b + 2], [b], [b + 1], B5, B6, [b + 3]]
  -- Helper: layer vertex formula for intermediate layers 1 ≤ r < k
  have hlv_mid : ∀ (r : Nat) (hr1 : 1 ≤ r) (hrk : r < k) (s : Bool),
      layerVert H k swap r s = b + 2 * (r - 1) + (if s then 1 else 0) := by
    intro r hr1 hrk s
    dsimp only [layerVert, b]
    rw [if_neg (by omega), if_neg (by omega)]
  have hbot_edge : ∀ (r : Nat) (hr : r < k) (s1 s2 : Bool),
      layerVert H k swap r s1 ≠ layerVert H k swap (r + 1) s2 →
      G.adj (layerVert H k swap r s1) (layerVert H k swap (r + 1) s2) := fun r hr s1 s2 hne =>
    Or.inr ⟨hne, r, hr, s1, s2, Or.inl ⟨rfl, rfl⟩⟩
  have hmem_bot : ∀ (j : Nat), j < 2 * (k - 1) → b + j ∈ G.verts := by
    intro j hj
    dsimp only [G, gluePos, b]
    apply List.mem_append_right
    rw [List.mem_map]
    exact ⟨j, List.mem_range.mpr hj, Nat.add_comm _ _⟩
  -- Helper: B5 and B6 are in connected order
  have hconn_strip : ∀ (s : Bool),
      IsConnectedOrder G ((List.range (k - 3)).map (fun i => b + 2 * (i + 2) + (if s then 1 else 0))) := by
    intro s
    have hm_pos : k - 3 = (k - 4) + 1 := by omega
    let L := (List.range (k - 3)).map (fun i => b + 2 * (i + 2) + (if s then 1 else 0))
    have hL_len : L.length = k - 3 := by simp [L]
    have hL_get : ∀ (t : Nat) (ht : t < L.length), L[t]'ht = b + 2 * (t + 2) + (if s then 1 else 0) := by
      intro t ht
      simp [L]
    cases hLeq : L with
    | nil =>
      have : L.length = 0 := by rw [hLeq]; rfl
      omega
    | cons r0 rest0 =>
      change IsConnectedOrder G L
      rw [hLeq]
      refine ⟨?_, ?_⟩
      · intro v hv
        rw [← hLeq] at hv
        rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
        have hilt : i < k - 3 := List.mem_range.mp hi
        have := hmem_bot (2 * (i + 2) + (if s then 1 else 0)) (by cases s <;> simp <;> omega)
        simpa [Nat.add_assoc] using this
      · intro i hi
        refine ⟨i, Nat.le_refl i, ?_⟩
        have hlen_rest : rest0.length + 1 = L.length := by rw [hLeq]; simp
        have h1 : (r0 :: rest0)[i]'(by simp; omega) = L[i]'(by omega) := by simp [hLeq]
        have h2 : rest0[i]'hi = L[i + 1]'(by omega) := by simp [hLeq]
        rw [h1, h2, hL_get i (by omega), hL_get (i + 1) (by omega)]
        have hr1 : 1 ≤ i + 3 := by omega
        have hrk : i + 3 < k := by omega
        have hr1' : 1 ≤ i + 4 := by omega
        have hrk' : i + 4 < k := by omega
        have heq1 : b + 2 * (i + 2) + (if s then 1 else 0) = layerVert H k swap (i + 3) s := by
          rw [hlv_mid (i + 3) hr1 hrk s]; rfl
        have heq2 : b + 2 * (i + 1 + 2) + (if s then 1 else 0) = layerVert H k swap (i + 4) s := by
          rw [hlv_mid (i + 4) hr1' hrk' s]; rfl
        rw [heq1, heq2]
        exact hbot_edge (i + 3) hrk s s (by rw [← heq1, ← heq2]; omega)
  -- Apply branchSets_isMinor!
  apply branchSets_isMinor G .p8b bs (by rfl)
  · -- Nonempty
    intro B hB
    simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hneA
    · exact hneB
    · simp
    · simp
    · simp
    · intro h; have : B5.length = 0 := by rw [h]; rfl
      simp [B5] at this; omega
    · intro h; have : B6.length = 0 := by rw [h]; rfl
      simp [B6] at this; omega
    · simp
  · -- Flatten Nodup
    have hflat_eq : bs.flatten = (pA ++ pB) ++ ([b + 2, b, b + 1] ++ B5 ++ B6 ++ [b + 3]) := by
      simp [bs, List.flatten, List.append_assoc]
    rw [hflat_eq, List.nodup_append]
    refine ⟨hndAB, ?_, ?_⟩
    · -- [b + 2, b, b + 1] ++ B5 ++ B6 ++ [b + 3] is Nodup
      have hmap_inj_nd : ∀ (f : Nat → Nat), (∀ x y, f x = f y → x = y) →
          ∀ (l : List Nat), l.Nodup → (l.map f).Nodup := by
        intro f hinj l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x t ih =>
          intro hnd
          have h1 := List.nodup_cons.mp hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih h1.2⟩
          rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
          exact h1.1 (hinj _ _ heq ▸ hy)
      have hB5_nd : B5.Nodup := hmap_inj_nd _ (fun _ _ h => by omega) _ List.nodup_range
      have hB6_nd : B6.Nodup := hmap_inj_nd _ (fun _ _ h => by omega) _ List.nodup_range
      have hB5_ge : ∀ x ∈ B5, b + 4 ≤ x ∧ (x - b) % 2 = 0 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; omega
      have hB6_ge : ∀ x ∈ B6, b + 4 ≤ x ∧ (x - b) % 2 = 1 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; omega
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨?_, hB5_nd, ?_⟩, hB6_nd, ?_⟩, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro x hx y hy heq
        have := hB5_ge y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      · intro x hx y hy heq
        have := hB6_ge y hy
        rcases List.mem_append.mp hx with hx1 | hx2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
          rcases hx1 with rfl | rfl | rfl <;> omega
        · have := hB5_ge x hx2; omega
      · intro x hx y hy heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy; subst heq
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases List.mem_append.mp hx1 with hx11 | hx12
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx11
            rcases hx11 with h | h | h <;> omega
          · have := hB5_ge _ hx12; omega
        · have := hB6_ge _ hx2; omega
    · intro x hx y hy heq
      have hxH : x ∈ H.G.verts := by
        rcases List.mem_append.mp hx with hm | hm
        · exact hsubA x hm
        · exact hsubB x hm
      have hxlt : x < b := lt_freshNat_of_mem hxH
      have hyge : b ≤ y := by
        rcases List.mem_append.mp hy with hy1 | hy2
        · rcases List.mem_append.mp hy1 with hy11 | hy12
          · rcases List.mem_append.mp hy11 with hy111 | hy112
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy111
              rcases hy111 with rfl | rfl | rfl <;> omega
            · rcases List.mem_map.mp hy112 with ⟨i, _, rfl⟩; omega
          · rcases List.mem_map.mp hy12 with ⟨i, _, rfl⟩; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy2; omega
      omega
  · -- Each branch set is in connected order in G
    intro B hB
    simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isConnectedOrder_mono (fun _ h => List.mem_append_left _ h) (fun _ _ h => Or.inl h) hcA
    · exact isConnectedOrder_mono (fun _ h => List.mem_append_left _ h) (fun _ _ h => Or.inl h) hcB
    · exact ⟨fun v hv => by simp at hv; subst hv; exact hmem_bot 2 (by omega), fun _ hi => by cases hi⟩
    · exact ⟨fun v hv => by simp at hv; subst hv; simpa using hmem_bot 0 (by omega), fun _ hi => by cases hi⟩
    · exact ⟨fun v hv => by simp at hv; subst hv; exact hmem_bot 1 (by omega), fun _ hi => by cases hi⟩
    · simpa [B5] using hconn_strip false
    · simpa [B6] using hconn_strip true
    · exact ⟨fun v hv => by simp at hv; subst hv; exact hmem_bot 3 (by omega), fun _ hi => by cases hi⟩
  · -- All 15 edges of petersenGraph .p8b are realized!
    have hB5_first : b + 4 ∈ B5 := List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by omega⟩
    have hB6_first : b + 5 ∈ B6 := List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by omega⟩
    have hB5_last : b + 2 * (k - 2) ∈ B5 :=
      List.mem_map.mpr ⟨k - 4, List.mem_range.mpr (by omega), by omega⟩
    have hB6_last : b + 2 * (k - 2) + 1 ∈ B6 :=
      List.mem_map.mpr ⟨k - 4, List.mem_range.mpr (by omega), by omega⟩
    have ha_bot : ∃ s : Bool, layerVert H k swap k s = H.a := by
      cases swap
      · exact ⟨false, by dsimp [layerVert]; rw [if_neg hk0, if_pos rfl]⟩
      · exact ⟨true,  by dsimp [layerVert]; rw [if_neg hk0, if_pos rfl]⟩
    have hb_bot : ∃ s : Bool, layerVert H k swap k s = H.b := by
      cases swap
      · exact ⟨true,  by dsimp [layerVert]; rw [if_neg hk0, if_pos rfl]⟩
      · exact ⟨false, by dsimp [layerVert]; rw [if_neg hk0, if_pos rfl]⟩
    have hu1_lt : H.u1 < b := lt_freshNat_of_mem H.hu1
    have hv1_lt : H.v1 < b := lt_freshNat_of_mem H.hv1
    have ha_lt : H.a < b := lt_freshNat_of_mem H.ha
    have hb_lt : H.b < b := lt_freshNat_of_mem H.hb
    intro p hp
    simp only [petersenEdges, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- (0, 3): u1 ∈ pA to b = layer 1 false
      refine ⟨by simp [bs], by simp [bs], H.u1, hu1, b, by simp [bs], ?_⟩
      have h1 : H.u1 = layerVert H k swap 0 false := by simp [layerVert]
      have h2 : b = layerVert H k swap 1 false := by rw [hlv_mid 1 (by omega) (by omega) false]; simp
      rw [h1, h2]; exact hbot_edge 0 (by omega) false false (by rw [← h1, ← h2]; omega)
    · -- (0, 4): u1 ∈ pA to b + 1 = layer 1 true
      refine ⟨by simp [bs], by simp [bs], H.u1, hu1, b + 1, by simp [bs], ?_⟩
      have h1 : H.u1 = layerVert H k swap 0 false := by simp [layerVert]
      have h2 : b + 1 = layerVert H k swap 1 true := by rw [hlv_mid 1 (by omega) (by omega) true]; simp
      rw [h1, h2]; exact hbot_edge 0 (by omega) false true (by rw [← h1, ← h2]; omega)
    · -- (0, 5): a ∈ pA to b + 2*(k-2) ∈ B5 (layer k-1 false)
      rcases ha_bot with ⟨sa, hsa⟩
      refine ⟨by simp [bs], by simp [bs], H.a, ha, b + 2 * (k - 2), hB5_last, ?_⟩
      have h1 : b + 2 * (k - 2) = layerVert H k swap (k - 1) false := by
        rw [hlv_mid (k - 1) (by omega) (by omega) false]; simp; omega
      have hkm : k - 1 + 1 = k := by omega
      have he := hbot_edge (k - 1) (by omega) false sa (by rw [hkm, hsa, ← h1]; omega)
      rw [hkm, hsa, ← h1] at he; exact G.symm he
    · -- (0, 6): a ∈ pA to b + 2*(k-2) + 1 ∈ B6 (layer k-1 true)
      rcases ha_bot with ⟨sa, hsa⟩
      refine ⟨by simp [bs], by simp [bs], H.a, ha, b + 2 * (k - 2) + 1, hB6_last, ?_⟩
      have h1 : b + 2 * (k - 2) + 1 = layerVert H k swap (k - 1) true := by
        rw [hlv_mid (k - 1) (by omega) (by omega) true]; simp; omega
      have hkm : k - 1 + 1 = k := by omega
      have he := hbot_edge (k - 1) (by omega) true sa (by rw [hkm, hsa, ← h1]; omega)
      rw [hkm, hsa, ← h1] at he; exact G.symm he
    · -- (1, 3): v1 ∈ pB to b
      refine ⟨by simp [bs], by simp [bs], H.v1, hv1, b, by simp [bs], ?_⟩
      have h1 : H.v1 = layerVert H k swap 0 true := by simp [layerVert]
      have h2 : b = layerVert H k swap 1 false := by rw [hlv_mid 1 (by omega) (by omega) false]; simp
      rw [h1, h2]; exact hbot_edge 0 (by omega) true false (by rw [← h1, ← h2]; omega)
    · -- (1, 4): v1 ∈ pB to b + 1
      refine ⟨by simp [bs], by simp [bs], H.v1, hv1, b + 1, by simp [bs], ?_⟩
      have h1 : H.v1 = layerVert H k swap 0 true := by simp [layerVert]
      have h2 : b + 1 = layerVert H k swap 1 true := by rw [hlv_mid 1 (by omega) (by omega) true]; simp
      rw [h1, h2]; exact hbot_edge 0 (by omega) true true (by rw [← h1, ← h2]; omega)
    · -- (1, 5): b ∈ pB to b + 2*(k-2) ∈ B5
      rcases hb_bot with ⟨sb, hsb⟩
      refine ⟨by simp [bs], by simp [bs], H.b, hb, b + 2 * (k - 2), hB5_last, ?_⟩
      have h1 : b + 2 * (k - 2) = layerVert H k swap (k - 1) false := by
        rw [hlv_mid (k - 1) (by omega) (by omega) false]; simp; omega
      have hkm : k - 1 + 1 = k := by omega
      have he := hbot_edge (k - 1) (by omega) false sb (by rw [hkm, hsb, ← h1]; omega)
      rw [hkm, hsb, ← h1] at he; exact G.symm he
    · -- (1, 6): b ∈ pB to b + 2*(k-2) + 1 ∈ B6
      rcases hb_bot with ⟨sb, hsb⟩
      refine ⟨by simp [bs], by simp [bs], H.b, hb, b + 2 * (k - 2) + 1, hB6_last, ?_⟩
      have h1 : b + 2 * (k - 2) + 1 = layerVert H k swap (k - 1) true := by
        rw [hlv_mid (k - 1) (by omega) (by omega) true]; simp; omega
      have hkm : k - 1 + 1 = k := by omega
      have he := hbot_edge (k - 1) (by omega) true sb (by rw [hkm, hsb, ← h1]; omega)
      rw [hkm, hsb, ← h1] at he; exact G.symm he
    · -- (2, 3): b + 2 (layer 2 false) to b (layer 1 false)
      refine ⟨by simp [bs], by simp [bs], b + 2, by simp [bs], b, by simp [bs], ?_⟩
      have h1 : b = layerVert H k swap 1 false := by rw [hlv_mid 1 (by omega) (by omega) false]; simp
      have h2 : b + 2 = layerVert H k swap 2 false := by rw [hlv_mid 2 (by omega) (by omega) false]; simp
      rw [h2, h1]; exact G.symm (hbot_edge 1 (by omega) false false (by rw [← h1, ← h2]; omega))
    · -- (2, 4): b + 2 (layer 2 false) to b + 1 (layer 1 true)
      refine ⟨by simp [bs], by simp [bs], b + 2, by simp [bs], b + 1, by simp [bs], ?_⟩
      have h1 : b + 1 = layerVert H k swap 1 true := by rw [hlv_mid 1 (by omega) (by omega) true]; simp
      have h2 : b + 2 = layerVert H k swap 2 false := by rw [hlv_mid 2 (by omega) (by omega) false]; simp
      rw [h2, h1]; exact G.symm (hbot_edge 1 (by omega) true false (by rw [← h1, ← h2]; omega))
    · -- (2, 5): b + 2 (layer 2 false) to b + 4 ∈ B5 (layer 3 false)
      refine ⟨by simp [bs], by simp [bs], b + 2, by simp [bs], b + 4, hB5_first, ?_⟩
      have h1 : b + 2 = layerVert H k swap 2 false := by rw [hlv_mid 2 (by omega) (by omega) false]; simp
      have h2 : b + 4 = layerVert H k swap 3 false := by rw [hlv_mid 3 (by omega) (by omega) false]; simp
      rw [h2, h1]; exact hbot_edge 2 (by omega) false false (by rw [← h1, ← h2]; omega)
    · -- (2, 6): b + 2 (layer 2 false) to b + 5 ∈ B6 (layer 3 true)
      refine ⟨by simp [bs], by simp [bs], b + 2, by simp [bs], b + 5, hB6_first, ?_⟩
      have h1 : b + 2 = layerVert H k swap 2 false := by rw [hlv_mid 2 (by omega) (by omega) false]; simp
      have h2 : b + 5 = layerVert H k swap 3 true := by rw [hlv_mid 3 (by omega) (by omega) true]; simp
      rw [h2, h1]; exact hbot_edge 2 (by omega) false true (by rw [← h1, ← h2]; omega)
    · -- (3, 7): b (layer 1 false) to b + 3 (layer 2 true)
      refine ⟨by simp [bs], by simp [bs], b, by simp [bs], b + 3, by simp [bs], ?_⟩
      have h1 : b = layerVert H k swap 1 false := by rw [hlv_mid 1 (by omega) (by omega) false]; simp
      have h2 : b + 3 = layerVert H k swap 2 true := by rw [hlv_mid 2 (by omega) (by omega) true]; simp
      rw [h2, h1]; exact hbot_edge 1 (by omega) false true (by rw [← h1, ← h2]; omega)
    · -- (4, 7): b + 1 (layer 1 true) to b + 3 (layer 2 true)
      refine ⟨by simp [bs], by simp [bs], b + 1, by simp [bs], b + 3, by simp [bs], ?_⟩
      have h1 : b + 1 = layerVert H k swap 1 true := by rw [hlv_mid 1 (by omega) (by omega) true]; simp
      have h2 : b + 3 = layerVert H k swap 2 true := by rw [hlv_mid 2 (by omega) (by omega) true]; simp
      rw [h2, h1]; exact hbot_edge 1 (by omega) true true (by rw [← h1, ← h2]; omega)
    · -- (5, 7): b + 4 ∈ B5 (layer 3 false) to b + 3 (layer 2 true)
      refine ⟨by simp [bs], by simp [bs], b + 4, hB5_first, b + 3, by simp [bs], ?_⟩
      have h1 : b + 3 = layerVert H k swap 2 true := by rw [hlv_mid 2 (by omega) (by omega) true]; simp
      have h2 : b + 4 = layerVert H k swap 3 false := by rw [hlv_mid 3 (by omega) (by omega) false]; simp
      rw [h2, h1]; exact G.symm (hbot_edge 2 (by omega) true false (by rw [← h1, ← h2]; omega))

/-! ### Section 9: Master Completeness Theorem (`rep2_t4_complete`) -/

/-- **Master Theorem (`rep2_t4_complete`):**
For ALL finite 4-strand affine braid words `ops : List Op`, ALL concentric-loop counts
`k : Nat`, and BOTH bottom-collar gluing orientations `swap : Bool`, the toroidal graph
`glueTorus (H_top ops) k swap` is Y-Δ-Y-reducible **if and only if** it has no
Petersen-family ($\mathcal{P}_7$) minor. -/
theorem rep2_t4_complete (ops : List Op) (k : Nat) (swap : Bool) :
    IsYDeltaReducible (glueTorus (H_top ops) k swap) ↔
    ¬ HasP7Minor (glueTorus (H_top ops) k swap) := by
  constructor
  · intro hred hP
    exact not_reducible_of_hasP7Minor hP hred
  · intro hnoP
    by_cases hk : k ≤ 3
    · rcases rep2_t4_k_le_3_complete ops k hk swap with hred | hP
      · exact hred
      · exact False.elim (hnoP hP)
    · exact False.elim (hnoP ⟨.p8b, rep2_t4_k_ge_4_has_K44e_minor ops k (by omega) swap⟩)

end TorusRep2Complete
end ReduceIt
