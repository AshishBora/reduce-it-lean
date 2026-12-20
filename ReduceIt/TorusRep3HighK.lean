/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.TorusRep2Complete

/-!
# Representativity-3 Toroidal Y-Δ-Y Completeness for $k \ge 3$ (`OPEN-TORUS-REP3`)

Machine-checks three major results for representativity-3 toroidal graphs ($t = 6$ transversal
strands, $k \ge 3$ concentric loops, cyclic shift $s \in \mathbb{Z}_3$):

1. **Bipartite / Triangle-Free $\delta \ge 4$ Minor Y-Δ-Y Invariance Lemma**
   (`isMinor_ydeltaStep_iff_of_bipartite_minDegGe4`, `k55m_minor_ydeltaStep_iff`):
   For any triangle-free (in particular bipartite) graph $H$ with minimum degree $\delta(H) \ge 4$
   (such as $K_{5,5} - M$), containing $H$ as a minor is invariant under every atomic Y-Δ / Δ-Y step.
2. **Universal $t = 6, k \ge 4$ Concentric-Loop Collapse & Exact Sharpness at $k = 3$**
   (`bExact_minor_sub_two`, `bExact_k_ge_4_not_reducible`, `bExact_k3_reducible`,
   `glueTorus6_minor_bExact`, `rep3_t6_k_ge_4_not_reducible`):
   Every $t = 6$ toroidal graph with $k \ge 4$ concentric loops contracts onto the alternating-parity
   layered graph `bExact k s`, which contains a $K_6 \in \mathcal{P}_7$ minor for all $k \ge 4$
   (by 2-layer contraction induction from the 6 kernel-verified base cases $k \in \{4, 5\}$) and is
   Y-Δ-Y-reducible for all $s \in \mathrm{Fin}\ 3$ at $k = 3$.
3. **Complete $t = 6, k = 3$ Minor-Pruned Automaton Closure** (`rep3_t6_k3_complete`):
   For all 6-strand braid words `ops : List Op6` and all shifts `s : Fin 3`,
   `IsYDeltaReducible (glueTorus6 (H_top6 ops) 3 s) ↔ ¬ HasP7Minor (glueTorus6 (H_top6 ops) 3 s)`.
-/

set_option autoImplicit false

namespace ReduceIt
namespace TorusRep3HighK

open ActiveGraph
open TorusRep2Complete

/-! ### Section 1: Triangle-Free / Bipartite $\delta \ge 4$ Minor Y-Δ-Y Invariance Lemma -/

/-- A graph `H` is triangle-free if it contains no 3-cycle. -/
def IsTriangleFree {V : Type} (H : ActiveGraph V) : Prop :=
  ∀ a b c : V, H.adj a b → H.adj b c → ¬ H.adj c a

/-- A graph `H` is bipartite if its vertices admit a proper 2-coloring. -/
def IsBipartite {V : Type} (H : ActiveGraph V) : Prop :=
  ∃ color : V → Bool, ∀ u v : V, H.adj u v → color u ≠ color v

/-- Every bipartite graph is triangle-free. -/
theorem isTriangleFree_of_isBipartite {V : Type} {H : ActiveGraph V}
    (hbip : IsBipartite H) : IsTriangleFree H := by
  rcases hbip with ⟨c, hc⟩
  intro a b c' hab hbc hca
  have h1 := hc a b hab
  have h2 := hc b c' hbc
  have h3 := hc c' a hca
  cases ha : c a <;> cases hb : c b <;> cases hcc : c c' <;> simp_all

/-- A graph `H` has minimum degree at least 4 if no active vertex has an exact neighborhood
list of length at most 3. -/
def MinDegGe4 {V : Type} (H : ActiveGraph V) : Prop :=
  ∀ v ∈ H.verts, ∀ S : List V, S.length ≤ 3 → ¬ H.HasExactNeighbors v S

/-- No atomic `YDeltaStep` can be applied to a triangle-free graph with $\delta(H) \ge 4$. -/
theorem no_ydeltaStep_of_triangleFree_minDegGe4 {V : Type} [DecidableEq V]
    {H H' : ActiveGraph V} (htf : IsTriangleFree H) (hd4 : MinDegGe4 H)
    (hs : YDeltaStep H H') : False := by
  cases hs with
  | isolated v hv hN => exact hd4 v hv [] (by simp) hN
  | deadEnd v a hv hN => exact hd4 v hv [a] (by simp) hN
  | series v a b hv _ hN => exact hd4 v hv [a, b] (by simp) hN
  | wyeDelta v a b c hv _ _ _ hN => exact hd4 v hv [a, b, c] (by simp) hN
  | deltaWye _ _ a b c _ _ _ _ hab hbc hca _ _ => exact htf a b c hab hbc hca

/-- Any `YDeltaReachable` chain starting from a triangle-free graph with $\delta(H) \ge 4$
is trivial (`H' = H`). -/
theorem ydeltaReachable_eq_of_triangleFree_minDegGe4 {V : Type} [DecidableEq V]
    {H H' : ActiveGraph V} (htf : IsTriangleFree H) (hd4 : MinDegGe4 H)
    (hr : YDeltaReachable H H') : H' = H := by
  cases hr with
  | refl => rfl
  | head hs _ => exact False.elim (no_ydeltaStep_of_triangleFree_minDegGe4 htf hd4 hs)

private theorem mem_erase_of_nodup_iff' {l : List Nat} (hnd : l.Nodup) {x v : Nat} :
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

private theorem isMinor_deleteVertexAndConnect_pair' {G : ActiveGraph Nat}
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
      have hx' := (mem_erase_of_nodup_iff' G.nodup).mp hx
      have hy' := (mem_erase_of_nodup_iff' G.nodup).mp hy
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

/-- Helper: every `wyeDelta` or `deltaWye` step `YDeltaStep G G'` has a reverse `YDeltaStep G' G_back`
with `IsMinor G_back G`. -/
theorem ydeltaStep_reverse_minor {G G' : ActiveGraph Nat} (hs : YDeltaStep G G') :
    IsMinor G' G ∨ ∃ G_back : ActiveGraph Nat, YDeltaStep G' G_back ∧ IsMinor G_back G := by
  cases hs with
  | isolated v hv _ => exact Or.inl (ReflTransGen.single (MinorStep.delVertex G v hv))
  | deadEnd v _ hv _ => exact Or.inl (ReflTransGen.single (MinorStep.delVertex G v hv))
  | series v a b hv hab hN => exact Or.inl (isMinor_deleteVertexAndConnect_pair' hv hab hN)
  | deltaWye _ w a b c hw ha hb hc hab hbc hca hverts hadj =>
    have hwa : w ≠ a := fun h => hw (h ▸ ha)
    have hwb : w ≠ b := fun h => hw (h ▸ hb)
    have hwc : w ≠ c := fun h => hw (h ▸ hc)
    have hab_ne : a ≠ b := fun h => G.loopless a (h ▸ hab)
    have hbc_ne : b ≠ c := fun h => G.loopless b (h ▸ hbc)
    have hca_ne : c ≠ a := fun h => G.loopless c (h ▸ hca)
    have hwG' : w ∈ G'.verts := by rw [hverts]; simp
    have hNw : G'.HasExactNeighbors w [a, b, c] := by
      intro u; rw [hadj]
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
        (fun x => by dsimp only [G_back, deleteVertexAndConnect]; rw [hverts, List.erase_cons_head])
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
    exact Or.inr ⟨G_back, hstep_back, ReflTransGen.single (MinorStep.iso hiso)⟩
  | wyeDelta v a b c hv hab hbc hca hN =>
    let G1 := G.deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN)
    have hvG1 : v ∉ G1.verts := by
      dsimp only [G1, deleteVertexAndConnect]
      intro hmem
      exact ((mem_erase_of_nodup_iff' G.nodup).mp hmem).1 rfl
    have haG1 : a ∈ G1.verts := hasExactNeighbors_subset_erase hN a (by simp)
    have hbG1 : b ∈ G1.verts := hasExactNeighbors_subset_erase hN b (by simp)
    have hcG1 : c ∈ G1.verts := hasExactNeighbors_subset_erase hN c (by simp)
    let G_dw := GraphIso.deltaWyeGraph G1 v a b c hvG1 haG1 hbG1 hcG1
    have hstep_back : YDeltaStep G1 G_dw :=
      YDeltaStep.deltaWye G1 G_dw v a b c hvG1 haG1 hbG1 hcG1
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
          dsimp only [G_dw, GraphIso.deltaWyeGraph, G1, deleteVertexAndConnect, G_sub, deleteEdge]
          rw [List.mem_cons, mem_erase_of_nodup_iff' G.nodup]
          constructor
          · intro hx
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxv, hx⟩
          · rintro (rfl | ⟨_, hx⟩)
            · exact hv
            · exact hx)
        (fun {x y} _ _ => by
          dsimp only [G_dw, GraphIso.deltaWyeGraph, G1, deleteVertexAndConnect, G_sub, deleteEdge]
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
            · subst hxv; exact Or.inl ⟨rfl, (hN y).mp hG⟩
            · by_cases hyv : y = v
              · subst hyv; exact Or.inr (Or.inl ⟨rfl, (hN x).mp (G.symm hG)⟩)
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
    exact Or.inr ⟨G_dw, hstep_back, hsub_minor.trans (ReflTransGen.single (MinorStep.iso hiso))⟩

/-- **Triangle-Free $\delta \ge 4$ Minor Y-Δ-Y Invariance Lemma:**
For any triangle-free graph `H` with minimum degree at least 4, `IsMinor H G ↔ IsMinor H G'`
whenever `YDeltaStep G G'`. -/
theorem isMinor_ydeltaStep_iff_of_triangleFree_minDegGe4
    {H G G' : ActiveGraph Nat}
    (htf : IsTriangleFree H) (hd4 : MinDegGe4 H) (hs : YDeltaStep G G') :
    IsMinor H G ↔ IsMinor H G' := by
  constructor
  · intro hm
    rcases isMinor_ydeltaReachable_commute exists_fresh_nat hm (ReflTransGen.single hs) with
      ⟨H', hr, hm'⟩
    have heq := ydeltaReachable_eq_of_triangleFree_minDegGe4 htf hd4 hr
    subst heq
    exact hm'
  · intro hm'
    rcases ydeltaStep_reverse_minor hs with hmin | ⟨G_back, hs_back, hmin_back⟩
    · exact hmin.trans hm'
    · rcases isMinor_ydeltaReachable_commute exists_fresh_nat hm' (ReflTransGen.single hs_back) with
        ⟨H', hr, hm_back⟩
      have heq := ydeltaReachable_eq_of_triangleFree_minDegGe4 htf hd4 hr
      subst heq
      exact hmin_back.trans hm_back

/-- **Bipartite $\delta \ge 4$ Minor Y-Δ-Y Invariance Lemma:**
For any bipartite graph `H` with minimum degree at least 4, `IsMinor H G ↔ IsMinor H G'`
whenever `YDeltaStep G G'`. -/
theorem isMinor_ydeltaStep_iff_of_bipartite_minDegGe4
    {H G G' : ActiveGraph Nat}
    (hbip : IsBipartite H) (hd4 : MinDegGe4 H) (hs : YDeltaStep G G') :
    IsMinor H G ↔ IsMinor H G' :=
  isMinor_ydeltaStep_iff_of_triangleFree_minDegGe4 (isTriangleFree_of_isBipartite hbip) hd4 hs

/-- Multi-step Y-Δ-Y invariance for bipartite $\delta \ge 4$ minors. -/
theorem isMinor_ydeltaReachable_iff_of_bipartite_minDegGe4
    {H G G' : ActiveGraph Nat}
    (hbip : IsBipartite H) (hd4 : MinDegGe4 H) (hr : YDeltaReachable G G') :
    IsMinor H G ↔ IsMinor H G' := by
  induction hr with
  | refl => exact Iff.rfl
  | head hs _ ih =>
    exact (isMinor_ydeltaStep_iff_of_bipartite_minDegGe4 hbip hd4 hs).trans ih

/-- Concrete instantiation: $K_{5,5} - M$ on vertices `0..9` (`{0..4}` vs `{5..9}`, missing
matching `(i, i + 5)`). -/
def k55mAdj (u v : Nat) : Bool :=
  u < 10 && v < 10 &&
  ((u < 5 && 5 ≤ v && v != u + 5) || (v < 5 && 5 ≤ u && u != v + 5))

def k55mGraph : ActiveGraph Nat where
  verts := List.range 10
  nodup := List.nodup_range
  adj u v := k55mAdj u v = true
  symm {u v} h := by
    simp only [k55mAdj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢
    rcases h with ⟨⟨hu, hv⟩, h1 | h2⟩
    · exact ⟨⟨hv, hu⟩, Or.inr h1⟩
    · exact ⟨⟨hv, hu⟩, Or.inl h2⟩
  loopless u h := by
    simp only [k55mAdj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    omega
  supported {u v} h := by
    simp only [k55mAdj, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨List.mem_range.mpr h.1.1, List.mem_range.mpr h.1.2⟩

theorem k55m_isBipartite : IsBipartite k55mGraph := by
  refine ⟨fun u => decide (u < 5), fun u v h => ?_⟩
  simp only [k55mGraph, k55mAdj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne] at h
  rcases h with ⟨⟨_, _⟩, ⟨⟨hu, hv⟩, _⟩ | ⟨⟨hv, hu⟩, _⟩⟩
  · have h1 : decide (u < 5) = true := by simp [hu]
    have h2 : decide (v < 5) = false := by simp; omega
    dsimp only; rw [h1, h2]; decide
  · have h1 : decide (u < 5) = false := by simp; omega
    have h2 : decide (v < 5) = true := by simp [hv]
    dsimp only; rw [h1, h2]; decide

theorem k55m_minDegGe4 : MinDegGe4 k55mGraph := by
  intro v hv S hlen hN
  have hv10 : v < 10 := List.mem_range.mp hv
  -- Every vertex v < 10 has 4 distinct neighbors in k55mGraph
  let nbrs : List Nat := (List.range 10).filter (fun u => k55mAdj v u)
  have hnbrs_len : nbrs.length = 4 := by
    have hall : ((List.range 10).all fun x => ((List.range 10).filter (fun u => k55mAdj x u)).length == 4) = true := by
      decide
    have hx := List.all_eq_true.mp hall v hv
    simpa [nbrs] using hx
  have hnbrs_nd : nbrs.Nodup := List.nodup_range.filter _
  have hsub : ∀ u ∈ nbrs, u ∈ S := by
    intro u hu
    have hu' := (List.mem_filter.mp hu).2
    exact (hN u).mp hu'
  have hle : nbrs.length ≤ S.length := by
    have hcard : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
      intro l1
      induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a t ih =>
        intro l2 hnd hs
        have h1 := List.nodup_cons.mp hnd
        have ha : a ∈ l2 := hs a (by simp)
        have ht : ∀ x ∈ t, x ∈ l2.erase a := by
          intro x hx
          have hxa : x ≠ a := fun h => h1.1 (h ▸ hx)
          exact (List.mem_erase_of_ne hxa).mpr (hs x (List.mem_cons_of_mem a hx))
        have hle' := ih (l2.erase a) h1.2 ht
        have herase : (l2.erase a).length + 1 = l2.length := by
          have := List.length_erase_of_mem ha
          have hpos : 0 < l2.length := List.length_pos_of_mem ha
          omega
        simp only [List.length_cons]
        omega
    exact hcard nbrs S hnbrs_nd hsub
  omega

/-- **$K_{5,5} - M$ Minor Y-Δ-Y Invariance:**
For any `YDeltaStep G G'`, `G` has a $K_{5,5} - M$ minor iff `G'` has a $K_{5,5} - M$ minor. -/
theorem k55m_minor_ydeltaStep_iff {G G' : ActiveGraph Nat} (hs : YDeltaStep G G') :
    IsMinor k55mGraph G ↔ IsMinor k55mGraph G' :=
  isMinor_ydeltaStep_iff_of_bipartite_minDegGe4 k55m_isBipartite k55m_minDegGe4 hs

/-! ### Section 2: Alternating-Parity Layered Toroidal Graph `bExact` & $k \ge 4$ Collapse -/

/-- Directed forward adjacency of `bExact k s`: layer `r` connects to layer `(r + 1) % k`
with alternating shift `delta = 2` (even `r`) / `1` (odd `r`), plus cyclic shift `s` at `r = k - 1`. -/
def bExactDir (k : Nat) (s : Fin 3) (u v : Nat) : Bool :=
  u < 3 * k && v < 3 * k && u != v &&
  let r := u / 3
  let i := u % 3
  let nr := (r + 1) % k
  let sh := if r + 1 == k then s.val else 0
  let delta := if r % 2 == 0 then 2 else 1
  v == 3 * nr + (i + sh) % 3 || v == 3 * nr + (i + delta + sh) % 3

/-- Undirected adjacency of `bExact k s`. -/
def bExactAdj (k : Nat) (s : Fin 3) (u v : Nat) : Bool :=
  bExactDir k s u v || bExactDir k s v u

/-- The exact alternating-parity $C_6$-layered toroidal graph $B_{\text{exact}}(k, s)$ on `3 * k`
vertices (`0 .. 3*k - 1`). -/
def bExact (k : Nat) (s : Fin 3) : ActiveGraph Nat where
  verts := List.range (3 * k)
  nodup := List.nodup_range
  adj u v := bExactAdj k s u v = true
  symm {u v} h := by
    simp only [bExactAdj, Bool.or_eq_true] at h ⊢
    exact h.symm
  loopless u h := by
    simp only [bExactAdj, bExactDir, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨⟨_, _⟩, hne⟩, _⟩ | ⟨⟨⟨_, _⟩, hne⟩, _⟩ <;> exact hne rfl
  supported {u v} h := by
    simp only [bExactAdj, bExactDir, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hu, hv⟩, _⟩, _⟩ | ⟨⟨⟨hv, hu⟩, _⟩, _⟩ <;>
      exact ⟨List.mem_range.mpr hu, List.mem_range.mpr hv⟩

/-- Convert `bExact k s` to a decidable `FGraph` for kernel verification at small `k`. -/
def bExactFGraph (k : Nat) (s : Fin 3) : FGraph where
  verts := List.range (3 * k)
  edges :=
    (List.range (3 * k)).flatMap fun u =>
      ((List.range (3 * k)).filter fun v => u < v && bExactAdj k s u v).map fun v => (u, v)

private def bExact_iso_bExactFGraph (k : Nat) (s : Fin 3)
    (hverts : (fToActive (bExactFGraph k s)).verts = List.range (3 * k)) :
    GraphIso (bExact k s) (fToActive (bExactFGraph k s)) :=
  GraphIso.ofSameVerts (fun x => by dsimp only [bExact]; rw [hverts]) (fun {x y} hx hy => by
    have hx' : x < 3 * k := List.mem_range.mp hx
    have hy' : y < 3 * k := List.mem_range.mp hy
    dsimp only [bExact, fToActive, fAdj, bExactFGraph]
    simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, List.any_eq_true,
      List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Bool.or_eq_true,
      beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro hadj
      have hne : x ≠ y := fun h => by
        subst h; exact (bExact k s).loopless x hadj
      refine ⟨⟨⟨hne, hx'⟩, hy'⟩, ?_⟩
      by_cases hxy : x < y
      · exact ⟨(x, y), ⟨x, hx', y, ⟨hy', hxy, hadj⟩, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · have hyx : y < x := by omega
        have hadj' : bExactAdj k s y x = true := (bExact k s).symm hadj
        exact ⟨(y, x), ⟨y, hy', x, ⟨hx', hyx, hadj'⟩, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨_, ⟨p, ⟨u, _, v, ⟨_, _, hadj⟩, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
      · exact hadj
      · exact (bExact k s).symm hadj)

/-! #### 2-Layer Contraction Minor Step `bExact_minor_sub_two` -/

private theorem bExactDir_layer_step {k : Nat} (_hk : 6 ≤ k) (s : Fin 3) {r i : Nat}
    (hr : r + 1 < k) (hi : i < 3) :
    bExactDir k s (3 * r + i) (3 * (r + 1) + i) = true := by
  have h1 : 3 * r + i < 3 * k := by omega
  have h2 : 3 * (r + 1) + i < 3 * k := by omega
  have hne : (3 * r + i != 3 * (r + 1) + i) = true := by simp; omega
  have hdiv : (3 * r + i) / 3 = r := by omega
  have hmod : (3 * r + i) % 3 = i := by omega
  have hnr : (r + 1) % k = r + 1 := Nat.mod_eq_of_lt hr
  have hsh : (r + 1 == k) = false := by simp; omega
  have hi3 : (i + 0) % 3 = i := by omega
  simp only [bExactDir, h1, h2, hne, hdiv, hmod, hnr, hsh, hi3, decide_true,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or]

private theorem bExact_adj_layer_step {k : Nat} (hk : 6 ≤ k) (s : Fin 3) {r i : Nat}
    (hr : r + 1 < k) (hi : i < 3) :
    (bExact k s).adj (3 * r + i) (3 * (r + 1) + i) := by
  dsimp only [bExact, bExactAdj]
  rw [bExactDir_layer_step hk s hr hi]; rfl

/-- **2-Layer Contraction Step:** For all `k ≥ 6` and `s : Fin 3`, contracting the three
3-vertex vertical paths `(0, i) - (1, i) - (2, i)` (`i = 0, 1, 2`) and deleting the three
intra-layer edges on layer `0` produces `bExact (k - 2) s` as a minor of `bExact k s`. -/
theorem bExact_minor_sub_two (k : Nat) (hk : 6 ≤ k) (s : Fin 3) :
    IsMinor (bExact (k - 2) s) (bExact k s) := by
  let G := bExact k s
  -- Contract 0-3, then 0-6, then 1-4, then 1-7, then 2-5, then 2-8
  have h0G : 0 ∈ G.verts := List.mem_range.mpr (by omega)
  have h03 : G.adj 0 3 := bExact_adj_layer_step hk s (r := 0) (i := 0) (by omega) (by omega)
  let G1 := G.contractEdge 0 3 h0G (by decide)
  have hm1 : IsMinor G1 G := ReflTransGen.single (MinorStep.contractEdge G 0 3 h0G (by decide) h03)

  have h0G1 : 0 ∈ G1.verts := (mem_erase_of_nodup_iff' G.nodup).mpr ⟨by decide, h0G⟩
  have h36 : G.adj 3 6 := bExact_adj_layer_step hk s (r := 1) (i := 0) (by omega) (by omega)
  have h06_1 : G1.adj 0 6 := ⟨by decide, by decide, by decide, Or.inr (Or.inl ⟨rfl, h36⟩)⟩
  let G2 := G1.contractEdge 0 6 h0G1 (by decide)
  have hm2 : IsMinor G2 G1 := ReflTransGen.single (MinorStep.contractEdge G1 0 6 h0G1 (by decide) h06_1)

  have h1G : 1 ∈ G.verts := List.mem_range.mpr (by omega)
  have h1G1 : 1 ∈ G1.verts := (mem_erase_of_nodup_iff' G.nodup).mpr ⟨by decide, h1G⟩
  have h1G2 : 1 ∈ G2.verts := (mem_erase_of_nodup_iff' G1.nodup).mpr ⟨by decide, h1G1⟩
  have h14 : G.adj 1 4 := bExact_adj_layer_step hk s (r := 0) (i := 1) (by omega) (by omega)
  have h14_2 : G2.adj 1 4 :=
    ⟨by decide, by decide, by decide, Or.inl ⟨by decide, by decide, by decide, Or.inl h14⟩⟩
  let G3 := G2.contractEdge 1 4 h1G2 (by decide)
  have hm3 : IsMinor G3 G2 := ReflTransGen.single (MinorStep.contractEdge G2 1 4 h1G2 (by decide) h14_2)

  have h1G3 : 1 ∈ G3.verts := (mem_erase_of_nodup_iff' G2.nodup).mpr ⟨by decide, h1G2⟩
  have h47 : G.adj 4 7 := bExact_adj_layer_step hk s (r := 1) (i := 1) (by omega) (by omega)
  have h47_2 : G2.adj 4 7 :=
    ⟨by decide, by decide, by decide, Or.inl ⟨by decide, by decide, by decide, Or.inl h47⟩⟩
  have h17_3 : G3.adj 1 7 := ⟨by decide, by decide, by decide, Or.inr (Or.inl ⟨rfl, h47_2⟩)⟩
  let G4 := G3.contractEdge 1 7 h1G3 (by decide)
  have hm4 : IsMinor G4 G3 := ReflTransGen.single (MinorStep.contractEdge G3 1 7 h1G3 (by decide) h17_3)

  have h2G : 2 ∈ G.verts := List.mem_range.mpr (by omega)
  have h2G1 : 2 ∈ G1.verts := (mem_erase_of_nodup_iff' G.nodup).mpr ⟨by decide, h2G⟩
  have h2G2 : 2 ∈ G2.verts := (mem_erase_of_nodup_iff' G1.nodup).mpr ⟨by decide, h2G1⟩
  have h2G3 : 2 ∈ G3.verts := (mem_erase_of_nodup_iff' G2.nodup).mpr ⟨by decide, h2G2⟩
  have h2G4 : 2 ∈ G4.verts := (mem_erase_of_nodup_iff' G3.nodup).mpr ⟨by decide, h2G3⟩
  have h25 : G.adj 2 5 := bExact_adj_layer_step hk s (r := 0) (i := 2) (by omega) (by omega)
  have h25_4 : G4.adj 2 5 :=
    ⟨by decide, by decide, by decide, Or.inl
      ⟨by decide, by decide, by decide, Or.inl
        ⟨by decide, by decide, by decide, Or.inl
          ⟨by decide, by decide, by decide, Or.inl h25⟩⟩⟩⟩
  let G5 := G4.contractEdge 2 5 h2G4 (by decide)
  have hm5 : IsMinor G5 G4 := ReflTransGen.single (MinorStep.contractEdge G4 2 5 h2G4 (by decide) h25_4)

  have h2G5 : 2 ∈ G5.verts := (mem_erase_of_nodup_iff' G4.nodup).mpr ⟨by decide, h2G4⟩
  have h58 : G.adj 5 8 := bExact_adj_layer_step hk s (r := 1) (i := 2) (by omega) (by omega)
  have h58_4 : G4.adj 5 8 :=
    ⟨by decide, by decide, by decide, Or.inl
      ⟨by decide, by decide, by decide, Or.inl
        ⟨by decide, by decide, by decide, Or.inl
          ⟨by decide, by decide, by decide, Or.inl h58⟩⟩⟩⟩
  have h28_5 : G5.adj 2 8 := ⟨by decide, by decide, by decide, Or.inr (Or.inl ⟨rfl, h58_4⟩)⟩
  let G6 := G5.contractEdge 2 8 h2G5 (by decide)
  have hm6 : IsMinor G6 G5 := ReflTransGen.single (MinorStep.contractEdge G5 2 8 h2G5 (by decide) h28_5)

  let G7 := ((G6.deleteEdge 0 1).deleteEdge 1 2).deleteEdge 2 0
  have hm7 : IsMinor G7 G6 :=
    ((ReflTransGen.single (MinorStep.delEdge G6 0 1)).trans
     (ReflTransGen.single (MinorStep.delEdge (G6.deleteEdge 0 1) 1 2))).trans
     (ReflTransGen.single (MinorStep.delEdge ((G6.deleteEdge 0 1).deleteEdge 1 2) 2 0))

  have hverts7 : ∀ x, x ∈ G7.verts ↔ x < 3 * k ∧ (x < 3 ∨ 9 ≤ x) := by
    intro x
    have h6 : x ∈ G7.verts ↔ x ∈ G5.verts.erase 8 := Iff.rfl
    rw [h6, mem_erase_of_nodup_iff' G5.nodup]
    have h5 : x ∈ G5.verts ↔ x ∈ G4.verts.erase 5 := Iff.rfl
    rw [h5, mem_erase_of_nodup_iff' G4.nodup]
    have h4 : x ∈ G4.verts ↔ x ∈ G3.verts.erase 7 := Iff.rfl
    rw [h4, mem_erase_of_nodup_iff' G3.nodup]
    have h3 : x ∈ G3.verts ↔ x ∈ G2.verts.erase 4 := Iff.rfl
    rw [h3, mem_erase_of_nodup_iff' G2.nodup]
    have h2 : x ∈ G2.verts ↔ x ∈ G1.verts.erase 6 := Iff.rfl
    rw [h2, mem_erase_of_nodup_iff' G1.nodup]
    have h1 : x ∈ G1.verts ↔ x ∈ G.verts.erase 3 := Iff.rfl
    rw [h1, mem_erase_of_nodup_iff' G.nodup]
    dsimp only [G, bExact]
    rw [List.mem_range]
    omega

  -- Helper characterizing G.adj between vertices of layers ≥ 3 and layers 0, 1, 2
  have hG_no_layer1_ge3 : ∀ a b, (a = 3 ∨ a = 4 ∨ a = 5) → 9 ≤ b → b < 3 * k → ¬ G.adj a b := by
    intro a b ha hb hbk hadj
    dsimp only [G, bExact, bExactAdj, bExactDir] at hadj
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hadj
    rcases hadj with ⟨_, h | h⟩ | ⟨_, h | h⟩
    · rcases ha with rfl | rfl | rfl <;>
      · have hnr : (1 + 1) % k = 2 := Nat.mod_eq_of_lt (by omega)
        simp [hnr] at h; omega
    · rcases ha with rfl | rfl | rfl <;>
      · have hnr : (1 + 1) % k = 2 := Nat.mod_eq_of_lt (by omega)
        simp [hnr] at h; omega
    · have hnr : (b / 3 + 1) % k = 0 ∨ 4 ≤ (b / 3 + 1) % k := by
        by_cases hlast : b / 3 + 1 = k
        · left; rw [hlast, Nat.mod_self]
        · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rcases hnr with hnr | hnr <;> omega
    · have hnr : (b / 3 + 1) % k = 0 ∨ 4 ≤ (b / 3 + 1) % k := by
        by_cases hlast : b / 3 + 1 = k
        · left; rw [hlast, Nat.mod_self]
        · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rcases hnr with hnr | hnr <;> omega

  -- Direct adjacency characterization on G7
  have hG7_adj_ge9 : ∀ x y, 9 ≤ x → x < 3 * k → 9 ≤ y → y < 3 * k →
      (G7.adj x y ↔ G.adj x y) := by
    intro x y hx hxk hy hyk
    dsimp only [G7, deleteEdge, G6, G5, G4, G3, G2, G1, contractEdge]
    constructor
    · rintro ⟨⟨⟨⟨_, _, _, h1⟩, _⟩, _⟩, _⟩
      rcases h1 with h2 | ⟨h, _⟩ | ⟨h, _⟩
      · rcases h2 with ⟨_, _, _, h3 | ⟨h, _⟩ | ⟨h, _⟩⟩
        · rcases h3 with ⟨_, _, _, h4 | ⟨h, _⟩ | ⟨h, _⟩⟩
          · rcases h4 with ⟨_, _, _, h5 | ⟨h, _⟩ | ⟨h, _⟩⟩
            · rcases h5 with ⟨_, _, _, h6 | ⟨h, _⟩ | ⟨h, _⟩⟩
              · rcases h6 with ⟨_, _, _, h7 | ⟨h, _⟩ | ⟨h, _⟩⟩
                · exact h7
                · omega
                · omega
              · omega
              · omega
            · omega
            · omega
          · omega
          · omega
        · omega
        · omega
      · omega
      · omega
    · intro hG
      have hne : x ≠ y := fun h => G.loopless x (h ▸ hG)
      refine ⟨⟨⟨⟨by omega, by omega, hne, Or.inl
        ⟨by omega, by omega, hne, Or.inl
          ⟨by omega, by omega, hne, Or.inl
            ⟨by omega, by omega, hne, Or.inl
              ⟨by omega, by omega, hne, Or.inl
                ⟨by omega, by omega, hne, Or.inl hG⟩⟩⟩⟩⟩⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

  have hG7_adj_lt3_ge9 : ∀ i y, i < 3 → 9 ≤ y → y < 3 * k →
      (G7.adj i y ↔ G.adj i y ∨ G.adj (i + 6) y) := by
    intro i y hi hy hyk
    have hno1 : ¬ G.adj (i + 3) y := hG_no_layer1_ge3 (i + 3) y (by omega) hy hyk
    dsimp only [G7, deleteEdge, G6, G5, G4, G3, G2, G1, contractEdge]
    constructor
    · rintro ⟨⟨⟨⟨_, _, _, h6⟩, _⟩, _⟩, _⟩
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl
      · rcases h6 with ⟨_, _, _, h5 | ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rcases h5 with ⟨_, _, _, h4 | ⟨h, _⟩ | ⟨h, _⟩⟩
          · rcases h4 with ⟨_, _, _, h3 | ⟨h, _⟩ | ⟨h, _⟩⟩
            · rcases h3 with ⟨_, _, _, h2 | ⟨_, h2⟩ | ⟨h, _⟩⟩
              · rcases h2 with ⟨_, _, _, h1 | ⟨_, h1⟩ | ⟨h, _⟩⟩
                · exact Or.inl h1
                · exact False.elim (hno1 h1)
                · omega
              · rcases h2 with ⟨_, _, _, h1 | ⟨h, _⟩ | ⟨h, _⟩⟩
                · exact Or.inr h1
                · omega
                · omega
              · omega
            · omega
            · omega
          · omega
          · omega
        · omega
        · omega
        · omega
        · omega
      · rcases h6 with ⟨_, _, _, h5 | ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rcases h5 with ⟨_, _, _, h4 | ⟨_, h4⟩ | ⟨h, _⟩⟩
          · rcases h4 with ⟨_, _, _, h3 | ⟨_, h3⟩ | ⟨h, _⟩⟩
            · rcases h3 with ⟨_, _, _, h2 | ⟨h, _⟩ | ⟨h, _⟩⟩
              · rcases h2 with ⟨_, _, _, h1 | ⟨h, _⟩ | ⟨h, _⟩⟩
                · exact Or.inl h1
                · omega
                · omega
              · omega
              · omega
            · rcases h3 with ⟨_, _, _, h2 | ⟨h, _⟩ | ⟨h, _⟩⟩
              · rcases h2 with ⟨_, _, _, h1 | ⟨h, _⟩ | ⟨h, _⟩⟩
                · exact False.elim (hno1 h1)
                · omega
                · omega
              · omega
              · omega
            · omega
          · rcases h4 with ⟨_, _, _, h3 | ⟨h, _⟩ | ⟨h, _⟩⟩
            · rcases h3 with ⟨_, _, _, h2 | ⟨h, _⟩ | ⟨h, _⟩⟩
              · rcases h2 with ⟨_, _, _, h1 | ⟨h, _⟩ | ⟨h, _⟩⟩
                · exact Or.inr h1
                · omega
                · omega
              · omega
              · omega
            · omega
            · omega
          · omega
        · omega
        · omega
        · omega
        · omega
      · rcases h6 with ⟨_, _, _, h5 | ⟨_, h5⟩ | ⟨h, _⟩⟩ | ⟨_, h5⟩ | ⟨h, _⟩
        · rcases h5 with ⟨_, _, _, h4 | ⟨h, _⟩ | ⟨h, _⟩⟩
          · rcases h4 with ⟨_, _, _, h3 | ⟨h, _⟩ | ⟨h, _⟩⟩
            · rcases h3 with ⟨_, _, _, h2 | ⟨h, _⟩ | ⟨h, _⟩⟩
              · rcases h2 with ⟨_, _, _, h1 | ⟨h, _⟩ | ⟨h, _⟩⟩
                · exact Or.inl h1
                · omega
                · omega
              · omega
              · omega
            · omega
            · omega
          · omega
          · omega
        · rcases h5 with ⟨_, _, _, h4 | ⟨h, _⟩ | ⟨h, _⟩⟩
          · rcases h4 with ⟨_, _, _, h3 | ⟨h, _⟩ | ⟨h, _⟩⟩
            · rcases h3 with ⟨_, _, _, h2 | ⟨h, _⟩ | ⟨h, _⟩⟩
              · rcases h2 with ⟨_, _, _, h1 | ⟨h, _⟩ | ⟨h, _⟩⟩
                · exact False.elim (hno1 h1)
                · omega
                · omega
              · omega
              · omega
            · omega
            · omega
          · omega
          · omega
        · omega
        · rcases h5 with ⟨_, _, _, h4 | ⟨h, _⟩ | ⟨h, _⟩⟩
          · rcases h4 with ⟨_, _, _, h3 | ⟨h, _⟩ | ⟨h, _⟩⟩
            · rcases h3 with ⟨_, _, _, h2 | ⟨h, _⟩ | ⟨h, _⟩⟩
              · rcases h2 with ⟨_, _, _, h1 | ⟨h, _⟩ | ⟨h, _⟩⟩
                · rcases h1 with ⟨_, _, _, h0 | ⟨h, _⟩ | ⟨h, _⟩⟩
                  · exact Or.inr h0
                  · omega
                  · omega
                · omega
                · omega
              · omega
              · omega
            · omega
            · omega
          · omega
          · omega
        · omega
    · intro h
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases h with hG | hG6
      · refine ⟨⟨⟨⟨by omega, by omega, by omega, Or.inl
          ⟨by omega, by omega, by omega, Or.inl
            ⟨by omega, by omega, by omega, Or.inl
              ⟨by omega, by omega, by omega, Or.inl
                ⟨by omega, by omega, by omega, Or.inl
                  ⟨by omega, by omega, by omega, Or.inl hG⟩⟩⟩⟩⟩⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega
      · rcases hi_cases with rfl | rfl | rfl
        · refine ⟨⟨⟨⟨by omega, by omega, by omega, Or.inl
            ⟨by omega, by omega, by omega, Or.inl
              ⟨by omega, by omega, by omega, Or.inl
                ⟨by omega, by omega, by omega, Or.inl
                  ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨rfl,
                    ⟨by omega, by omega, by omega, Or.inl hG6⟩⟩)⟩⟩⟩⟩⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega
        · refine ⟨⟨⟨⟨by omega, by omega, by omega, Or.inl
            ⟨by omega, by omega, by omega, Or.inl
              ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨rfl,
                ⟨by omega, by omega, by omega, Or.inl
                  ⟨by omega, by omega, by omega, Or.inl
                    ⟨by omega, by omega, by omega, Or.inl hG6⟩⟩⟩⟩)⟩⟩⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega
        · refine ⟨⟨⟨⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨rfl,
            ⟨by omega, by omega, by omega, Or.inl
              ⟨by omega, by omega, by omega, Or.inl
                ⟨by omega, by omega, by omega, Or.inl
                  ⟨by omega, by omega, by omega, Or.inl
                    ⟨by omega, by omega, by omega, Or.inl hG6⟩⟩⟩⟩⟩⟩)⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

  have hG7_no_lt3 : ∀ x y, x < 3 → y < 3 → ¬ G7.adj x y := by
    intro x y hx hy h
    dsimp only [G7, deleteEdge] at h
    rcases h with ⟨⟨⟨h6, h01⟩, h12⟩, h20⟩
    have hne : x ≠ y := fun heq => G6.loopless x (heq ▸ h6)
    omega

  -- Build GraphIso G7 (bExact (k - 2) s)
  let toF : Nat → Nat := fun x => if x < 3 then x else x - 6
  let invF : Nat → Nat := fun y => if y < 3 then y else y + 6
  have hiso : GraphIso G7 (bExact (k - 2) s) :=
    { toFun := toF
      invFun := invF
      left_inv := fun {x} hx => by
        have hx' := (hverts7 x).mp hx
        dsimp only [toF, invF]
        by_cases h : x < 3
        · simp [h]
        · have h2 : ¬ (x - 6 < 3) := by omega
          simp [h, h2]; omega
      right_inv := fun {y} hy => by
        have hy' : y < 3 * (k - 2) := List.mem_range.mp hy
        dsimp only [toF, invF]
        by_cases h : y < 3
        · simp [h]
        · have h2 : ¬ (y + 6 < 3) := by omega
          simp [h, h2]
      map_mem := fun {x} hx => by
        have hx' := (hverts7 x).mp hx
        dsimp only [bExact, toF]
        rw [List.mem_range]
        by_cases h : x < 3 <;> simp [h] <;> omega
      inv_mem := fun {y} hy => by
        have hy' : y < 3 * (k - 2) := List.mem_range.mp hy
        rw [hverts7]; dsimp only [invF]
        by_cases h : y < 3 <;> simp [h] <;> omega
      map_adj := fun {x y} hx hy => by
        have hx' := (hverts7 x).mp hx
        have hy' := (hverts7 y).mp hy
        have hdir : ∀ (m u v : Nat),
            bExactDir m s u v = true ↔
              u < 3 * m ∧ v < 3 * m ∧ u ≠ v ∧
              (v = 3 * ((u / 3 + 1) % m) + (u % 3 + (if u / 3 + 1 = m then s.val else 0)) % 3 ∨
               v = 3 * ((u / 3 + 1) % m) +
                     (u % 3 + (if u / 3 % 2 = 0 then 2 else 1) +
                       (if u / 3 + 1 = m then s.val else 0)) % 3) := by
          intro m u v
          dsimp only [bExactDir]
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
            and_assoc]
        -- Helper: for x < 3 and y ≥ 9, relate G7.adj x y to (bExact (k-2) s).adj x (y-6)
        have hcross : ∀ a b, a < 3 → 9 ≤ b → b < 3 * k →
            (G7.adj a b ↔ (bExact (k - 2) s).adj a (b - 6)) := by
          intro a b ha hb hbk
          rw [hG7_adj_lt3_ge9 a b ha hb hbk]
          dsimp only [G, bExact, bExactAdj]
          simp only [Bool.or_eq_true, hdir]
          have hda : a / 3 = 0 := by omega
          have hma : a % 3 = a := by omega
          have hda6 : (a + 6) / 3 = 2 := by omega
          have hma6 : (a + 6) % 3 = a := by omega
          have hdb6 : (b - 6) / 3 = b / 3 - 2 := by omega
          have hmb6 : (b - 6) % 3 = b % 3 := by omega
          have hnr0 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
          have hnr2 : 3 % k = 3 := Nat.mod_eq_of_lt (by omega)
          have hnr0' : 1 % (k - 2) = 1 := Nat.mod_eq_of_lt (by omega)
          have hb_mod_cases : (b / 3 + 1 = k ∧ (b / 3 + 1) % k = 0 ∧ (b / 3 - 2 + 1) % (k - 2) = 0) ∨
              (b / 3 + 1 < k ∧ (b / 3 + 1) % k = b / 3 + 1 ∧ (b / 3 - 2 + 1) % (k - 2) = b / 3 - 2 + 1) := by
            by_cases hlast : b / 3 + 1 = k
            · left
              exact ⟨hlast, by rw [hlast, Nat.mod_self],
                by rw [show b / 3 - 2 + 1 = k - 2 by omega, Nat.mod_self]⟩
            · right
              exact ⟨by omega, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
          rcases hb_mod_cases with ⟨hlast, hmodk, hmodk'⟩ | ⟨hlt, hmodk, hmodk'⟩
          · have hlast' : b / 3 - 2 + 1 = k - 2 := by omega
            have hpar : (if b / 3 % 2 = 0 then 2 else 1) = (if (b / 3 - 2) % 2 = 0 then 2 else 1) := by
              have : b / 3 % 2 = (b / 3 - 2) % 2 := by omega
              rw [this]
            rw [hda, hma, hda6, hma6, hdb6, hmb6, hnr0, hnr2, hnr0', hmodk, hmodk']
            simp only [hlast, hlast', ↓reduceIte, show (1 : Nat) ≠ k by omega,
              show (3 : Nat) ≠ k by omega, show (1 : Nat) ≠ k - 2 by omega,
              show (0 : Nat) % 2 = 0 by decide, hpar]
            constructor
            · rintro ((⟨_, _, _, h⟩ | ⟨_, _, _, h⟩) | (⟨_, _, _, h⟩ | ⟨_, _, _, h⟩))
              · rcases h with h | h <;> omega
              · right; exact ⟨by omega, by omega, by omega, h⟩
              · left; refine ⟨by omega, by omega, by omega, ?_⟩
                rcases h with h | h
                · exact Or.inl (by omega)
                · exact Or.inr (by omega)
              · rcases h with h | h <;> omega
            · rintro (⟨_, _, _, h⟩ | ⟨_, _, _, h⟩)
              · right; left; refine ⟨by omega, by omega, by omega, ?_⟩
                rcases h with h | h
                · exact Or.inl (by omega)
                · exact Or.inr (by omega)
              · left; right; exact ⟨by omega, by omega, by omega, h⟩
          · have hne1 : b / 3 + 1 ≠ k := by omega
            have hne2 : b / 3 - 2 + 1 ≠ k - 2 := by omega
            rw [hda, hma, hda6, hma6, hdb6, hmb6, hnr0, hnr2, hnr0', hmodk, hmodk']
            simp only [hne1, hne2, ↓reduceIte, show (1 : Nat) ≠ k by omega,
              show (3 : Nat) ≠ k by omega, show (1 : Nat) ≠ k - 2 by omega,
              show (0 : Nat) % 2 = 0 by decide]
            constructor
            · rintro ((⟨_, _, _, h⟩ | ⟨_, _, _, h⟩) | (⟨_, _, _, h⟩ | ⟨_, _, _, h⟩))
              · rcases h with h | h <;> omega
              · rcases h with h | h <;> omega
              · left; refine ⟨by omega, by omega, by omega, ?_⟩
                rcases h with h | h
                · exact Or.inl (by omega)
                · exact Or.inr (by omega)
              · rcases h with h | h <;> omega
            · rintro (⟨_, _, _, h⟩ | ⟨_, _, _, h⟩)
              · right; left; refine ⟨by omega, by omega, by omega, ?_⟩
                rcases h with h | h
                · exact Or.inl (by omega)
                · exact Or.inr (by omega)
              · rcases h with h | h <;> omega
        -- Check the 4 cases: (x<3, y<3), (x<3, y≥9), (x≥9, y<3), (x≥9, y≥9)
        by_cases hx3 : x < 3 <;> by_cases hy3 : y < 3
        · have h1 : ¬ G7.adj x y := hG7_no_lt3 x y hx3 hy3
          have h2 : ¬ (bExact (k - 2) s).adj (toF x) (toF y) := by
            dsimp only [toF, bExact, bExactAdj]
            rw [if_pos hx3, if_pos hy3]
            simp only [Bool.or_eq_true, hdir]
            have hnr : 1 % (k - 2) = 1 := Nat.mod_eq_of_lt (by omega)
            have hx0 : x / 3 = 0 := by omega
            have hy0 : y / 3 = 0 := by omega
            rw [hx0, hy0, hnr]; omega
          exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
        · dsimp only [toF]; rw [if_pos hx3, if_neg hy3]
          exact hcross x y hx3 (by omega) hy'.1
        · dsimp only [toF]; rw [if_neg hx3, if_pos hy3]
          have hsym1 : G7.adj x y ↔ G7.adj y x := ⟨G7.symm, G7.symm⟩
          have hsym2 : (bExact (k - 2) s).adj (x - 6) y ↔ (bExact (k - 2) s).adj y (x - 6) :=
            ⟨(bExact (k - 2) s).symm, (bExact (k - 2) s).symm⟩
          rw [hsym1, hsym2]
          exact hcross y x hy3 (by omega) hx'.1
        · rw [hG7_adj_ge9 x y (by omega) hx'.1 (by omega) hy'.1]
          dsimp only [toF]; rw [if_neg hx3, if_neg hy3]
          have hdir_ge9 : ∀ a b, 9 ≤ a → a < 3 * k → 9 ≤ b → b < 3 * k →
              (bExactDir k s a b = true ↔ bExactDir (k - 2) s (a - 6) (b - 6) = true) := by
            intro a b ha hak hb hbk
            rw [hdir, hdir]
            have hda : (a - 6) / 3 = a / 3 - 2 := by omega
            have hma : (a - 6) % 3 = a % 3 := by omega
            rw [hda, hma]
            by_cases hlast : a / 3 + 1 = k
            · have hm1 : (a / 3 + 1) % k = 0 := by rw [hlast, Nat.mod_self]
              have hm2 : (a / 3 - 2 + 1) % (k - 2) = 0 := by
                rw [show a / 3 - 2 + 1 = k - 2 by omega, Nat.mod_self]
              rw [hm1, hm2]; omega
            · have hm1 : (a / 3 + 1) % k = a / 3 + 1 := Nat.mod_eq_of_lt (by omega)
              have hm2 : (a / 3 - 2 + 1) % (k - 2) = a / 3 - 2 + 1 := Nat.mod_eq_of_lt (by omega)
              have hne2 : a / 3 - 2 + 1 ≠ k - 2 := by omega
              have hpar : (if a / 3 % 2 = 0 then 2 else 1) = (if (a / 3 - 2) % 2 = 0 then 2 else 1) := by
                have : a / 3 % 2 = (a / 3 - 2) % 2 := by omega
                rw [this]
              rw [hm1, hm2]
              simp only [hlast, hne2, ↓reduceIte, hpar]
              omega
          dsimp only [G, bExact, bExactAdj]
          simp only [Bool.or_eq_true]
          rw [hdir_ge9 x y (by omega) hx'.1 (by omega) hy'.1,
              hdir_ge9 y x (by omega) hy'.1 (by omega) hx'.1] }
  exact hm1.trans (hm2.trans (hm3.trans (hm4.trans (hm5.trans (hm6.trans (hm7.trans
    (ReflTransGen.single (MinorStep.iso hiso))))))))

/-! #### 6 Base Cases ($k \in \{4, 5\}, s \in \{0, 1, 2\}$) & Universal $k \ge 4$ Collapse -/

private def bExactK6Witness (k : Nat) (s : Fin 3) : List (List Nat) :=
  match k, s.val with
  | 4, 0 => [[0, 11], [1, 9], [2, 10], [3, 7], [4, 8], [5, 6]]
  | 4, 1 => [[0, 11], [1, 9], [2, 10], [3, 7], [4, 8], [5, 6]]
  | 4, 2 => [[0, 10], [1, 11], [2, 9], [3, 7], [4, 8], [5, 6]]
  | 5, 0 => [[0, 13], [1, 14], [2, 12], [3, 7, 9], [4, 8, 10], [5, 6, 11]]
  | 5, 1 => [[0, 14], [1, 12], [2, 13], [3, 7, 10], [4, 8, 11], [5, 6, 9]]
  | _, _ => [[0, 14], [1, 12], [2, 13], [3, 7, 10], [4, 8, 11], [5, 6, 9]]

private def checkAll6BExactK6 : Bool :=
  ([4, 5] : List Nat).all fun k =>
    (List.finRange 3).all fun s =>
      checkMinorCert (bExactFGraph k s) .k6 (bExactK6Witness k s)

private theorem all_6_bExact_k6_valid : checkAll6BExactK6 = true := by decide

private theorem bExactFGraph_verts_eq_range_k345 (k : Nat) (hk : k = 3 ∨ k = 4 ∨ k = 5) (s : Fin 3) :
    (fToActive (bExactFGraph k s)).verts = List.range (3 * k) := by
  rcases hk with rfl | rfl | rfl <;> (revert s; decide)

theorem bExact_k4_k5_has_k6_minor (k : Nat) (hk : k = 4 ∨ k = 5) (s : Fin 3) :
    IsMinor (petersenGraph .k6) (bExact k s) := by
  have hk_mem : k ∈ ([4, 5] : List Nat) := by rcases hk with rfl | rfl <;> simp
  have hs_mem : s ∈ List.finRange 3 := by revert s; decide
  have h1 := List.all_eq_true.mp all_6_bExact_k6_valid k hk_mem
  have h2 := List.all_eq_true.mp h1 s hs_mem
  have hm := checkMinorCert_sound (bExactFGraph k s) .k6 (bExactK6Witness k s) h2
  have hv := bExactFGraph_verts_eq_range_k345 k (Or.inr hk) s
  exact (ReflTransGen.single (MinorStep.iso (bExact_iso_bExactFGraph k s hv))).trans hm

/-- **Universal $K_6$ Minor for $B_{\text{exact}}(k, s)$ ($k \ge 4$):**
For every $k \ge 4$ and every shift $s \in \mathrm{Fin}\ 3$, $K_6$ is a minor of `bExact k s`. -/
theorem bExact_k_ge_4_has_k6_minor : ∀ k, 4 ≤ k → ∀ s : Fin 3,
    IsMinor (petersenGraph .k6) (bExact k s) := by
  intro k
  refine Nat.strongRecOn (motive := fun k => 4 ≤ k → ∀ s : Fin 3, IsMinor (petersenGraph .k6) (bExact k s)) k ?_
  intro k ih hk s
  by_cases hk5 : k ≤ 5
  · exact bExact_k4_k5_has_k6_minor k (by omega) s
  · have hk6 : 6 ≤ k := by omega
    exact (bExact_minor_sub_two k hk6 s).trans (ih (k - 2) (by omega) (by omega) s)

/-- **Universal $k \ge 4$ Non-Reducibility of `bExact`:**
For every $k \ge 4$ and every shift $s \in \mathrm{Fin}\ 3$, `bExact k s` is NOT Y-Δ-Y-reducible. -/
theorem bExact_k_ge_4_not_reducible (k : Nat) (hk : 4 ≤ k) (s : Fin 3) :
    ¬ IsYDeltaReducible (bExact k s) :=
  not_reducible_of_k6_minor (bExact_k_ge_4_has_k6_minor k hk s)

/-! #### Exact Sharpness at $k = 3$: `bExact_k3_reducible` -/

private def bExactK3Moves (s : Fin 3) : List AtomicMove :=
  match s.val with
  | 0 => [.d2y 9 0 3 6, .y2d 3 1 7 9, .y2d 0 5 7 9, .y2d 6 2 5 9, .d2y 10 1 4 7, .y2d 4 2 8 10,
          .y2d 1 8 9 10, .y2d 7 5 9 10, .d2y 11 2 5 8, .y2d 2 9 10 11, .y2d 5 9 10 11,
          .y2d 11 8 9 10, .sp2 10 8 9, .sp1 9 8, .sp0 8]
  | 1 => [.d2y 9 0 3 6, .y2d 0 5 8 9, .y2d 3 1 7 9, .y2d 6 1 5 9, .d2y 10 1 4 7, .y2d 1 5 9 10,
          .y2d 4 2 8 10, .y2d 7 2 9 10, .d2y 11 2 5 8, .y2d 2 9 10 11, .y2d 5 9 10 11,
          .y2d 11 8 9 10, .sp2 10 8 9, .sp1 9 8, .sp0 8]
  | _ => [.d2y 9 0 3 7, .y2d 0 5 8 9, .y2d 3 1 6 9, .d2y 10 2 4 7, .sp2 7 9 10, .y2d 2 5 6 10,
          .d2y 11 1 4 8, .sp2 4 10 11, .y2d 1 6 9 11, .y2d 8 5 9 11, .d2y 12 5 6 9,
          .y2d 9 10 11 12, .y2d 5 10 11 12, .y2d 12 6 10 11, .sp2 11 6 10, .sp1 10 6, .sp0 6]

private def checkAll3BExactK3 : Bool :=
  (List.finRange 3).all fun s => checkRedMoves (bExactFGraph 3 s) (bExactK3Moves s)

private theorem all_3_bExact_k3_valid : checkAll3BExactK3 = true := by decide

/-- **Exact Sharpness at $k = 3$ (`bExact_k3_reducible`):**
For every shift $s \in \mathrm{Fin}\ 3$, `bExact 3 s` IS Y-Δ-Y-reducible. -/
theorem bExact_k3_reducible (s : Fin 3) : IsYDeltaReducible (bExact 3 s) := by
  have hs_mem : s ∈ List.finRange 3 := by revert s; decide
  have hc := List.all_eq_true.mp all_3_bExact_k3_valid s hs_mem
  have hv := bExactFGraph_verts_eq_range_k345 3 (Or.inl rfl) s
  have hnd : (bExactFGraph 3 s).verts.Nodup := List.nodup_range
  exact isYDeltaReducible_of_graphIso (bExact_iso_bExactFGraph 3 s hv)
    (checkRedMoves_sound (bExactFGraph 3 s) (bExactK3Moves s) hnd hc)

/-! ### Section 3: 6-Terminal Annular Braid Model (`Op6`, `SixTermGraph`, `H_top6`, `glueTorus6`) -/

/-- The 6 elementary slice operations (`Op 0..5`) on 6-terminal graphs (`t = 6`). -/
inductive Op6 where
  /-- Op 0: white-pinch adding edge `(a, b)`. -/
  | whiteAB
  /-- Op 1: white-pinch adding edge `(b, c)`. -/
  | whiteBC
  /-- Op 2: white-pinch adding edge `(c, a)`. -/
  | whiteCA
  /-- Op 3: black-pinch adding fresh pendant `a'` to `a`, setting `a ← a'`. -/
  | blackA
  /-- Op 4: black-pinch adding fresh pendant `b'` to `b`, setting `b ← b'`. -/
  | blackB
  /-- Op 5: black-pinch adding fresh pendant `c'` to `c`, setting `c ← c'`. -/
  | blackC
  deriving DecidableEq, Repr

/-- A finite simple graph with 6 designated terminals: top `(u1, v1, w1)` and bottom `(a, b, c)`,
where the 3 top terminals are pairwise distinct and the 3 bottom terminals are pairwise distinct. -/
structure SixTermGraph where
  G : ActiveGraph Nat
  top : Fin 3 → Nat
  bot : Fin 3 → Nat
  htop : ∀ i : Fin 3, top i ∈ G.verts
  hbot : ∀ i : Fin 3, bot i ∈ G.verts
  htop_inj : ∀ i j : Fin 3, top i = top j → i = j
  hbot_inj : ∀ i j : Fin 3, bot i = bot j → i = j

/-- Helper: add undirected edge between `H.bot i` and `H.bot j` (`i ≠ j`). -/
def addEdgeBot6 (H : SixTermGraph) (i j : Fin 3) (hij : i ≠ j) : SixTermGraph where
  G := addEdgeGraph H.G (H.bot i) (H.bot j) (H.hbot i) (H.hbot j) (fun h => hij (H.hbot_inj i j h))
  top := H.top
  bot := H.bot
  htop := H.htop
  hbot := H.hbot
  htop_inj := H.htop_inj
  hbot_inj := H.hbot_inj

/-- Helper: add fresh pendant `w = freshNat H.G.verts` adjacent to `H.bot idx`, updating `bot idx ← w`. -/
def addPendantBot6 (H : SixTermGraph) (idx : Fin 3) : SixTermGraph :=
  let w := freshNat H.G.verts
  have hw : w ∉ H.G.verts := freshNat_not_mem H.G.verts
  { G := addPendantGraph H.G (H.bot idx) w (H.hbot idx) hw
    top := H.top
    bot := fun i => if i = idx then w else H.bot i
    htop := fun i => List.mem_cons_of_mem w (H.htop i)
    hbot := fun i => by
      dsimp only [addPendantGraph]
      by_cases h : i = idx
      · simp [h]
      · simp [h]; exact Or.inr (H.hbot i)
    htop_inj := H.htop_inj
    hbot_inj := fun i j heq => by
      by_cases hi : i = idx <;> by_cases hj : j = idx
      · exact hi.trans hj.symm
      · simp [hi, hj] at heq; exact False.elim (hw (heq ▸ H.hbot j))
      · simp [hi, hj] at heq; exact False.elim (hw (heq.symm ▸ H.hbot i))
      · simp [hi, hj] at heq; exact H.hbot_inj i j heq }

/-- Apply one elementary 6-terminal slice operation `op : Op6`. -/
def applyOp6 (H : SixTermGraph) : Op6 → SixTermGraph
  | .whiteAB => addEdgeBot6 H ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  | .whiteBC => addEdgeBot6 H ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  | .whiteCA => addEdgeBot6 H ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  | .blackA  => addPendantBot6 H ⟨0, by decide⟩
  | .blackB  => addPendantBot6 H ⟨1, by decide⟩
  | .blackC  => addPendantBot6 H ⟨2, by decide⟩

/-- Base 6-terminal state: 3 isolated vertices `{0, 1, 2}` with `top i = bot i = i`. -/
def baseSixTerm : SixTermGraph where
  G := {
    verts := [0, 1, 2]
    nodup := by decide
    adj := fun _ _ => False
    symm := fun h => h
    loopless := fun _ h => h
    supported := fun h => False.elim h
  }
  top := fun i => i.val
  bot := fun i => i.val
  htop := fun i => by revert i; decide
  hbot := fun i => by revert i; decide
  htop_inj := fun i j h => Fin.ext h
  hbot_inj := fun i j h => Fin.ext h

/-- The 6-terminal top-collar graph `H_top6 ops` built from `baseSixTerm` by `ops`. -/
def H_top6 (ops : List Op6) : SixTermGraph :=
  ops.foldl applyOp6 baseSixTerm

/-- Layer vertex `i : Fin 3` at layer `0 ≤ r ≤ k` in `glueTorus6 H k s` (`k ≥ 1`). -/
def layerVert6 (H : SixTermGraph) (k : Nat) (s : Fin 3) (r : Nat) (i : Fin 3) : Nat :=
  if r = 0 then H.bot i
  else if r = k then H.top ⟨(i.val + s.val) % 3, Nat.mod_lt _ (by decide)⟩
  else freshNat H.G.verts + 3 * (r - 1) + i.val

/-- Alternating-parity $C_6$ edges of the $k$-layer bottom collar $H_{\text{bot}}(k, s)$. -/
def hbotAdj6 (H : SixTermGraph) (k : Nat) (s : Fin 3) (x y : Nat) : Prop :=
  x ≠ y ∧
  ∃ r, r < k ∧ ∃ i : Fin 3, ∃ b : Bool,
    let j : Fin 3 := if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
    (x = layerVert6 H k s r i ∧ y = layerVert6 H k s (r + 1) j) ∨
    (y = layerVert6 H k s r i ∧ x = layerVert6 H k s (r + 1) j)

private theorem layerVert6_mem (H : SixTermGraph) (k : Nat) (s : Fin 3)
    (r : Nat) (hr : r ≤ k) (i : Fin 3) :
    layerVert6 H k s r i ∈ H.G.verts ++ (List.range (3 * (k - 1))).map (· + freshNat H.G.verts) := by
  dsimp only [layerVert6]
  by_cases h0 : r = 0
  · rw [if_pos h0]; exact List.mem_append_left _ (H.hbot i)
  · rw [if_neg h0]
    by_cases hk : r = k
    · rw [if_pos hk]; exact List.mem_append_left _ (H.htop _)
    · rw [if_neg hk]
      apply List.mem_append_right
      rw [List.mem_map]
      refine ⟨3 * (r - 1) + i.val, List.mem_range.mpr ?_, ?_⟩
      · have := i.isLt; omega
      · omega

private theorem glueTorus6_nodup (H : SixTermGraph) (k : Nat) :
    (H.G.verts ++ (List.range (3 * (k - 1))).map (· + freshNat H.G.verts)).Nodup := by
  rw [List.nodup_append]
  refine ⟨H.G.nodup, ?_, ?_⟩
  · have hmap_nd : ∀ (l : List Nat) (c : Nat), l.Nodup → (l.map (· + c)).Nodup := by
      intro l c
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd
        have h1 := List.nodup_cons.mp hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih h1.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
        exact h1.1 ((show b = a by omega) ▸ hb)
    exact hmap_nd _ _ List.nodup_range
  · intro a ha b hb heq
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    have := lt_freshNat_of_mem ha
    omega

/-- The toroidal graph obtained by gluing 6-terminal top collar `H` to the $k$-layer
alternating-parity bottom collar $H_{\text{bot}}(k, s)$ ($k \ge 1, s \in \mathrm{Fin}\ 3$). -/
def glueTorus6 (H : SixTermGraph) (k : Nat) (s : Fin 3) : ActiveGraph Nat where
  verts := H.G.verts ++ (List.range (3 * (k - 1))).map (· + freshNat H.G.verts)
  nodup := glueTorus6_nodup H k
  adj x y := H.G.adj x y ∨ hbotAdj6 H k s x y
  symm h := by
    rcases h with hG | ⟨hne, r, hr, i, b, h1 | h2⟩
    · exact Or.inl (H.G.symm hG)
    · exact Or.inr ⟨hne.symm, r, hr, i, b, Or.inr h1⟩
    · exact Or.inr ⟨hne.symm, r, hr, i, b, Or.inl h2⟩
  loopless x h := by
    rcases h with hG | ⟨hne, _⟩
    · exact H.G.loopless x hG
    · exact hne rfl
  supported h := by
    rcases h with hG | ⟨_, r, hr, i, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have ⟨hx, hy⟩ := H.G.supported hG
      exact ⟨List.mem_append_left _ hx, List.mem_append_left _ hy⟩
    · exact ⟨layerVert6_mem H k s r (by omega) i,
             layerVert6_mem H k s (r + 1) (by omega) _⟩
    · exact ⟨layerVert6_mem H k s (r + 1) (by omega) _,
             layerVert6_mem H k s r (by omega) i⟩

/-! #### Minor-Monotonicity of `Op6` & Universal Contraction `glueTorus6_minor_bExact` -/

private theorem freshNat_cons_freshNat (vs : List Nat) :
    freshNat (freshNat vs :: vs) = freshNat vs + 1 := by
  dsimp only [freshNat]
  simp only [List.foldr_cons]
  have : max (vs.foldr max 0 + 1) (vs.foldr max 0) = vs.foldr max 0 + 1 := by omega
  omega

private theorem glueTorus6_minor_addEdgeBot6 (H : SixTermGraph) (i j : Fin 3) (hij : i ≠ j)
    (k : Nat) (s : Fin 3) :
    IsMinor (glueTorus6 H k s) (glueTorus6 (addEdgeBot6 H i j hij) k s) := by
  let G := glueTorus6 H k s
  let G' := glueTorus6 (addEdgeBot6 H i j hij) k s
  have hlv : ∀ r l, layerVert6 (addEdgeBot6 H i j hij) k s r l = layerVert6 H k s r l := by
    intro r l; rfl
  have hhbot : ∀ x y, hbotAdj6 (addEdgeBot6 H i j hij) k s x y ↔ hbotAdj6 H k s x y := by
    intro x y; rfl
  by_cases hadj : G.adj (H.bot i) (H.bot j)
  · have hiso : GraphIso G' G :=
      GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} _ _ => by
        dsimp only [G', G, glueTorus6, addEdgeBot6, addEdgeGraph]
        constructor
        · rintro ((hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hb)
          · exact Or.inl hG
          · exact hadj
          · exact G.symm hadj
          · exact Or.inr hb
        · rintro (hG | hb)
          · exact Or.inl (Or.inl hG)
          · exact Or.inr hb)
    exact ReflTransGen.single (MinorStep.iso hiso)
  · have hm : IsMinor (G'.deleteEdge (H.bot i) (H.bot j)) G' :=
      ReflTransGen.single (MinorStep.delEdge G' (H.bot i) (H.bot j))
    have hiso : GraphIso (G'.deleteEdge (H.bot i) (H.bot j)) G :=
      GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} _ _ => by
        dsimp only [G', G, deleteEdge, glueTorus6, addEdgeBot6, addEdgeGraph]
        constructor
        · rintro ⟨(hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hb, hne⟩
          · exact Or.inl hG
          · exact False.elim (hne (Or.inl ⟨rfl, rfl⟩))
          · exact False.elim (hne (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inr hb
        · intro h
          refine ⟨?_, ?_⟩
          · rcases h with hG | hb
            · exact Or.inl (Or.inl hG)
            · exact Or.inr hb
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hadj h
            · exact hadj (G.symm h))
    exact hm.trans (ReflTransGen.single (MinorStep.iso hiso))

private theorem glueTorus6_minor_addPendantBot6 (H : SixTermGraph) (idx : Fin 3)
    (k : Nat) (hk : 1 ≤ k) (s : Fin 3) :
    IsMinor (glueTorus6 H k s) (glueTorus6 (addPendantBot6 H idx) k s) := by
  let H' := addPendantBot6 H idx
  let w := freshNat H.G.verts
  have hw : w ∉ H.G.verts := freshNat_not_mem H.G.verts
  have hfresh' : freshNat H'.G.verts = w + 1 := freshNat_cons_freshNat H.G.verts
  let G := glueTorus6 H k s
  let G' := glueTorus6 H' k s
  have hp_mem : H.bot idx ∈ G'.verts :=
    List.mem_append_left _ (List.mem_cons_of_mem w (H.hbot idx))
  have hp_ne_w : H.bot idx ≠ w := fun h => hw (h ▸ H.hbot idx)
  have hpw : G'.adj (H.bot idx) w :=
    Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let G1 := G'.contractEdge (H.bot idx) w hp_mem hp_ne_w
  have hm1 : IsMinor G1 G' :=
    ReflTransGen.single (MinorStep.contractEdge G' (H.bot idx) w hp_mem hp_ne_w hpw)
  -- Vertex characterization of G1
  have hG1_verts : ∀ x, x ∈ G1.verts ↔
      x ∈ H.G.verts ∨ ∃ t < 3 * (k - 1), x = w + 1 + t := by
    intro x
    have h1 : x ∈ G1.verts ↔ x ∈ G'.verts.erase w := Iff.rfl
    rw [h1, mem_erase_of_nodup_iff' G'.nodup]
    dsimp only [G', glueTorus6]
    rw [hfresh']
    dsimp only [H', addPendantBot6, addPendantGraph]
    rw [List.mem_append, List.mem_cons, List.mem_map]
    simp only [List.mem_range]
    constructor
    · rintro ⟨hxw, (rfl | hxH) | ⟨t, ht, rfl⟩⟩
      · exact False.elim (hxw rfl)
      · exact Or.inl hxH
      · exact Or.inr ⟨t, ht, by omega⟩
    · rintro (hxH | ⟨t, ht, rfl⟩)
      · exact ⟨fun h => hw (h ▸ hxH), Or.inl (Or.inr hxH)⟩
      · exact ⟨by omega, Or.inr ⟨t, ht, by omega⟩⟩
  have hG_verts : ∀ y, y ∈ G.verts ↔
      y ∈ H.G.verts ∨ ∃ t < 3 * (k - 1), y = w + t := by
    intro y
    dsimp only [G, glueTorus6]
    rw [List.mem_append, List.mem_map]
    simp only [List.mem_range]
    constructor
    · rintro (hyH | ⟨t, ht, rfl⟩)
      · exact Or.inl hyH
      · exact Or.inr ⟨t, ht, by omega⟩
    · rintro (hyH | ⟨t, ht, rfl⟩)
      · exact Or.inl hyH
      · exact Or.inr ⟨t, ht, by omega⟩
  let toF : Nat → Nat := fun x => if x < w then x else x - 1
  let invF : Nat → Nat := fun y => if y < w then y else y + 1
  have htoF_mem : ∀ {x}, x ∈ H.G.verts → toF x = x := fun hx =>
    if_pos (lt_freshNat_of_mem hx)
  have hinvF_mem : ∀ {y}, y ∈ H.G.verts → invF y = y := fun hy =>
    if_pos (lt_freshNat_of_mem hy)
  -- Relate layerVert6 in H' to layerVert6 in H
  have hlv_mid : ∀ r (hr0 : r ≠ 0) (hrk : r ≠ k) (i : Fin 3),
      layerVert6 H' k s r i = layerVert6 H k s r i + 1 := by
    intro r hr0 hrk i
    dsimp only [layerVert6]
    rw [if_neg hr0, if_neg hrk, if_neg hr0, if_neg hrk, hfresh']
    omega
  have hlv_top : ∀ i : Fin 3, layerVert6 H' k s k i = layerVert6 H k s k i := by
    intro i
    dsimp only [layerVert6]
    have hk0 : k ≠ 0 := by omega
    rw [if_neg hk0, if_pos rfl, if_neg hk0, if_pos rfl]; rfl
  have hlv_bot_ne : ∀ i : Fin 3, i ≠ idx → layerVert6 H' k s 0 i = layerVert6 H k s 0 i := by
    intro i hi
    dsimp only [layerVert6, H', addPendantBot6]
    rw [if_pos rfl, if_pos rfl, if_neg hi]
  have hlv_bot_eq : layerVert6 H' k s 0 idx = w := by
    dsimp only [layerVert6, H', addPendantBot6]
    rw [if_pos rfl, if_pos rfl]
  have hlv_ne_w : ∀ r (hr : r ≤ k) (i : Fin 3), layerVert6 H' k s r i = w ↔ r = 0 ∧ i = idx := by
    intro r hr i
    constructor
    · intro heq
      by_cases h0 : r = 0
      · subst h0
        refine ⟨rfl, ?_⟩
        dsimp only [layerVert6, H', addPendantBot6] at heq
        by_cases hi : i = idx
        · exact hi
        · simp [hi] at heq; exact False.elim (hw (heq ▸ H.hbot i))
      · by_cases hrk : r = k
        · subst hrk
          rw [hlv_top] at heq
          dsimp only [layerVert6] at heq
          rw [if_neg h0, if_pos rfl] at heq
          exact False.elim (hw (heq ▸ H.htop _))
        · rw [hlv_mid r h0 hrk i] at heq
          dsimp only [layerVert6] at heq
          rw [if_neg h0, if_neg hrk] at heq
          omega
    · rintro ⟨rfl, rfl⟩; exact hlv_bot_eq
  have htoF_lv : ∀ r (hr : r ≤ k) (i : Fin 3),
      (if layerVert6 H' k s r i = w then H.bot idx else toF (layerVert6 H' k s r i)) =
      layerVert6 H k s r i := by
    intro r hr i
    by_cases h0 : r = 0
    · subst h0
      by_cases hi : i = idx
      · subst hi; rw [hlv_bot_eq, if_pos rfl]; rfl
      · rw [hlv_bot_ne i hi]
        have hne : layerVert6 H k s 0 i ≠ w := fun h => hw (h ▸ H.hbot i)
        rw [if_neg hne]
        exact htoF_mem (H.hbot i)
    · by_cases hrk : r = k
      · subst hrk
        rw [hlv_top]
        have hmem : layerVert6 H r s r i ∈ H.G.verts := by
          dsimp only [layerVert6]; rw [if_neg h0, if_pos rfl]; exact H.htop _
        have hne : layerVert6 H r s r i ≠ w := fun h => hw (h ▸ hmem)
        rw [if_neg hne]; exact htoF_mem hmem
      · rw [hlv_mid r h0 hrk i]
        dsimp only [layerVert6]
        rw [if_neg h0, if_neg hrk]
        dsimp only [toF]
        have hne1 : ¬ (freshNat H.G.verts + 3 * (r - 1) + i.val + 1 = w) := by omega
        have hne2 : ¬ (freshNat H.G.verts + 3 * (r - 1) + i.val + 1 < w) := by omega
        rw [if_neg hne1, if_neg hne2]
        omega
  -- Helper: G'.adj w y ↔ y = H.bot idx ∨ hbotAdj6 H' k s w y
  have hG'_adj_w : ∀ y, G'.adj w y ↔ y = H.bot idx ∨ hbotAdj6 H' k s w y := by
    intro y
    dsimp only [G', glueTorus6, H', addPendantBot6, addPendantGraph]
    constructor
    · rintro ((hH | ⟨h1, _⟩ | ⟨_, rfl⟩) | hb)
      · exact False.elim (hw (H.G.supported hH).1)
      · exact False.elim (hw (h1 ▸ H.hbot idx))
      · exact Or.inl rfl
      · exact Or.inr hb
    · rintro (rfl | hb)
      · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr hb
  have hiso : GraphIso G1 G :=
    { toFun := toF
      invFun := invF
      left_inv := fun {x} hx => by
        rcases (hG1_verts x).mp hx with hxH | ⟨t, _, rfl⟩
        · rw [htoF_mem hxH, hinvF_mem hxH]
        · dsimp only [toF, invF]
          have h1 : ¬ (w + 1 + t < w) := by omega
          have h2 : ¬ (w + 1 + t - 1 < w) := by omega
          rw [if_neg h1, if_neg h2]; omega
      right_inv := fun {y} hy => by
        rcases (hG_verts y).mp hy with hyH | ⟨t, _, rfl⟩
        · rw [hinvF_mem hyH, htoF_mem hyH]
        · dsimp only [toF, invF]
          have h1 : ¬ (w + t < w) := by omega
          have h2 : ¬ (w + t + 1 < w) := by omega
          rw [if_neg h1, if_neg h2]; omega
      map_mem := fun {x} hx => by
        rw [hG_verts]
        rcases (hG1_verts x).mp hx with hxH | ⟨t, ht, rfl⟩
        · exact Or.inl (by rw [htoF_mem hxH]; exact hxH)
        · right; refine ⟨t, ht, ?_⟩
          dsimp only [toF]; rw [if_neg (by omega)]; omega
      inv_mem := fun {y} hy => by
        rw [hG1_verts]
        rcases (hG_verts y).mp hy with hyH | ⟨t, ht, rfl⟩
        · exact Or.inl (by rw [hinvF_mem hyH]; exact hyH)
        · right; refine ⟨t, ht, ?_⟩
          dsimp only [invF]; rw [if_neg (by omega)]; omega
      map_adj := fun {x y} hx hy => by
        have hx' := (hG1_verts x).mp hx
        have hy' := (hG1_verts y).mp hy
        have hxw : x ≠ w := by
          rcases hx' with hxH | ⟨t, _, rfl⟩
          · exact fun h => hw (h ▸ hxH)
          · omega
        have hyw : y ≠ w := by
          rcases hy' with hyH | ⟨t, _, rfl⟩
          · exact fun h => hw (h ▸ hyH)
          · omega
        have htoF_inj_all : ∀ {a b}, a ∈ G1.verts → b ∈ G1.verts → toF a = toF b → a = b := by
          intro a b ha hb h
          rcases (hG1_verts a).mp ha with haH | ⟨ta, _, rfl⟩ <;>
            rcases (hG1_verts b).mp hb with hbH | ⟨tb, _, rfl⟩
          · rw [htoF_mem haH, htoF_mem hbH] at h; exact h
          · rw [htoF_mem haH] at h; dsimp only [toF] at h; rw [if_neg (by omega)] at h
            have := lt_freshNat_of_mem haH; omega
          · rw [htoF_mem hbH] at h; dsimp only [toF] at h; rw [if_neg (by omega)] at h
            have := lt_freshNat_of_mem hbH; omega
          · dsimp only [toF] at h; rw [if_neg (by omega), if_neg (by omega)] at h; omega
        have htoF_inj : toF x = toF y → x = y := htoF_inj_all hx hy
        have hbot_mem1 : H.bot idx ∈ G1.verts := (hG1_verts _).mpr (Or.inl (H.hbot idx))
        have hlv_mem1 : ∀ r (hr : r ≤ k) (i : Fin 3), layerVert6 H' k s r i ≠ w →
            layerVert6 H' k s r i ∈ G1.verts := by
          intro r hr i hnw
          rw [hG1_verts]
          have hmem' := layerVert6_mem H' k s r hr i
          rw [hfresh', List.mem_append, List.mem_map] at hmem'
          simp only [List.mem_range] at hmem'
          rcases hmem' with hm | ⟨t, ht, heq⟩
          · have hm' : layerVert6 H' k s r i = w ∨ layerVert6 H' k s r i ∈ H.G.verts :=
              List.mem_cons.mp hm
            rcases hm' with heq | hmH
            · exact False.elim (hnw heq)
            · exact Or.inl hmH
          · exact Or.inr ⟨t, ht, by omega⟩
        dsimp only [G1, contractEdge]
        constructor
        · rintro ⟨_, _, hxy, hG'xy | ⟨rfl, hG'wy⟩ | ⟨rfl, hG'wx⟩⟩
          · rcases hG'xy with (hH | ⟨_, rfl⟩ | ⟨rfl, _⟩) | ⟨_, r, hr, i, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have hxH : x ∈ H.G.verts := (H.G.supported hH).1
              have hyH : y ∈ H.G.verts := (H.G.supported hH).2
              rw [htoF_mem hxH, htoF_mem hyH]; exact Or.inl hH
            · exact False.elim (hyw rfl)
            · exact False.elim (hxw rfl)
            · right
              refine ⟨fun h => hxy (htoF_inj h), r, hr, i, b, Or.inl ⟨?_, ?_⟩⟩
              · have := htoF_lv r (by omega) i
                rw [← h1, if_neg hxw] at this; exact this
              · have := htoF_lv (r + 1) (by omega)
                  (if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)
                rw [← h2, if_neg hyw] at this; exact this
            · right
              refine ⟨fun h => hxy (htoF_inj h), r, hr, i, b, Or.inr ⟨?_, ?_⟩⟩
              · have := htoF_lv r (by omega) i
                rw [← h1, if_neg hyw] at this; exact this
              · have := htoF_lv (r + 1) (by omega)
                  (if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)
                rw [← h2, if_neg hxw] at this; exact this
          · rcases (hG'_adj_w y).mp hG'wy with rfl | ⟨_, r, hr, i, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact False.elim (hxy rfl)
            · right
              refine ⟨fun h => hxy (htoF_inj h), r, hr, i, b, Or.inl ⟨?_, ?_⟩⟩
              · rw [htoF_mem (H.hbot idx)]
                have := htoF_lv r (by omega) i
                rw [← h1, if_pos rfl] at this; exact this
              · have := htoF_lv (r + 1) (by omega)
                  (if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)
                rw [← h2, if_neg hyw] at this; exact this
            · right
              refine ⟨fun h => hxy (htoF_inj h), r, hr, i, b, Or.inr ⟨?_, ?_⟩⟩
              · have := htoF_lv r (by omega) i
                rw [← h1, if_neg hyw] at this; exact this
              · rw [htoF_mem (H.hbot idx)]
                have := htoF_lv (r + 1) (by omega)
                  (if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)
                rw [← h2, if_pos rfl] at this; exact this
          · rcases (hG'_adj_w x).mp hG'wx with rfl | ⟨_, r, hr, i, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact False.elim (hxy rfl)
            · right
              refine ⟨fun h => hxy (htoF_inj h), r, hr, i, b, Or.inr ⟨?_, ?_⟩⟩
              · rw [htoF_mem (H.hbot idx)]
                have := htoF_lv r (by omega) i
                rw [← h1, if_pos rfl] at this; exact this
              · have := htoF_lv (r + 1) (by omega)
                  (if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)
                rw [← h2, if_neg hxw] at this; exact this
            · right
              refine ⟨fun h => hxy (htoF_inj h), r, hr, i, b, Or.inl ⟨?_, ?_⟩⟩
              · have := htoF_lv r (by omega) i
                rw [← h1, if_neg hxw] at this; exact this
              · rw [htoF_mem (H.hbot idx)]
                have := htoF_lv (r + 1) (by omega)
                  (if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)
                rw [← h2, if_pos rfl] at this; exact this
        · intro hGxy
          have hxy : x ≠ y := fun h => G.loopless (toF x) (h ▸ hGxy)
          refine ⟨hxw, hyw, hxy, ?_⟩
          rcases hGxy with hH | ⟨hne_f, r, hr, i, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hxH : toF x ∈ H.G.verts := (H.G.supported hH).1
            have hyH : toF y ∈ H.G.verts := (H.G.supported hH).2
            have hxx : x = toF x := by
              rcases hx' with hm | ⟨t, _, rfl⟩
              · exact (htoF_mem hm).symm
              · dsimp only [toF] at hxH; rw [if_neg (by omega)] at hxH
                have := lt_freshNat_of_mem hxH; omega
            have hyy : y = toF y := by
              rcases hy' with hm | ⟨t, _, rfl⟩
              · exact (htoF_mem hm).symm
              · dsimp only [toF] at hyH; rw [if_neg (by omega)] at hyH
                have := lt_freshNat_of_mem hyH; omega
            rw [← hxx, ← hyy] at hH
            exact Or.inl (Or.inl (Or.inl hH))
          · -- Match layerVert6 H' with x, y
            let j : Fin 3 := if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
            have hlv1 := htoF_lv r (by omega) i
            have hlv2 := htoF_lv (r + 1) (by omega) j
            have h2w : layerVert6 H' k s (r + 1) j ≠ w := by
              intro hw2; have := (hlv_ne_w (r + 1) (by omega) j).mp hw2; omega
            rw [if_neg h2w] at hlv2
            have hy_eq : y = layerVert6 H' k s (r + 1) j :=
              htoF_inj_all hy (hlv_mem1 (r + 1) (by omega) j h2w) (h2.trans hlv2.symm)
            by_cases h1w : layerVert6 H' k s r i = w
            · rw [if_pos h1w] at hlv1
              have hx_eq : x = H.bot idx :=
                htoF_inj_all hx hbot_mem1 (h1.trans (hlv1.symm.trans (htoF_mem (H.hbot idx)).symm))
              right; left; refine ⟨hx_eq, ?_⟩
              rw [hG'_adj_w]; right
              exact ⟨hyw.symm, r, hr, i, b, Or.inl ⟨h1w.symm, hy_eq⟩⟩
            · rw [if_neg h1w] at hlv1
              have hx_eq : x = layerVert6 H' k s r i :=
                htoF_inj_all hx (hlv_mem1 r (by omega) i h1w) (h1.trans hlv1.symm)
              exact Or.inl (Or.inr ⟨hxy, r, hr, i, b, Or.inl ⟨hx_eq, hy_eq⟩⟩)
          · -- Symmetric case (h1 : toF y = layerVert6 r, h2 : toF x = layerVert6 (r+1))
            let j : Fin 3 := if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
            have hlv1 := htoF_lv r (by omega) i
            have hlv2 := htoF_lv (r + 1) (by omega) j
            have h2w : layerVert6 H' k s (r + 1) j ≠ w := by
              intro hw2; have := (hlv_ne_w (r + 1) (by omega) j).mp hw2; omega
            rw [if_neg h2w] at hlv2
            have hx_eq : x = layerVert6 H' k s (r + 1) j :=
              htoF_inj_all hx (hlv_mem1 (r + 1) (by omega) j h2w) (h2.trans hlv2.symm)
            by_cases h1w : layerVert6 H' k s r i = w
            · rw [if_pos h1w] at hlv1
              have hy_eq : y = H.bot idx :=
                htoF_inj_all hy hbot_mem1 (h1.trans (hlv1.symm.trans (htoF_mem (H.hbot idx)).symm))
              right; right; refine ⟨hy_eq, ?_⟩
              rw [hG'_adj_w]; right
              exact ⟨hxw.symm, r, hr, i, b, Or.inl ⟨h1w.symm, hx_eq⟩⟩
            · rw [if_neg h1w] at hlv1
              have hy_eq : y = layerVert6 H' k s r i :=
                htoF_inj_all hy (hlv_mem1 r (by omega) i h1w) (h1.trans hlv1.symm)
              exact Or.inl (Or.inr ⟨hxy, r, hr, i, b, Or.inr ⟨hy_eq, hx_eq⟩⟩) }
  exact hm1.trans (ReflTransGen.single (MinorStep.iso hiso))

/-- **Minor-Monotonicity of Every Elementary Slice Operation `Op6`:**
For any 6-terminal graph `H`, any `op : Op6`, any `k ≥ 1`, and any `s : Fin 3`,
`glueTorus6 H k s` is a minor of `glueTorus6 (applyOp6 H op) k s`. -/
theorem glueTorus6_minor_applyOp6 (H : SixTermGraph) (op : Op6) (k : Nat) (hk : 1 ≤ k) (s : Fin 3) :
    IsMinor (glueTorus6 H k s) (glueTorus6 (applyOp6 H op) k s) := by
  cases op with
  | whiteAB => exact glueTorus6_minor_addEdgeBot6 H ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) k s
  | whiteBC => exact glueTorus6_minor_addEdgeBot6 H ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) k s
  | whiteCA => exact glueTorus6_minor_addEdgeBot6 H ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) k s
  | blackA  => exact glueTorus6_minor_addPendantBot6 H ⟨0, by decide⟩ k hk s
  | blackB  => exact glueTorus6_minor_addPendantBot6 H ⟨1, by decide⟩ k hk s
  | blackC  => exact glueTorus6_minor_addPendantBot6 H ⟨2, by decide⟩ k hk s

/-- Multi-step minor-monotonicity of `foldl applyOp6` on `glueTorus6`. -/
theorem glueTorus6_minor_foldl_applyOp6 (ops : List Op6) (H : SixTermGraph)
    (k : Nat) (hk : 1 ≤ k) (s : Fin 3) :
    IsMinor (glueTorus6 H k s) (glueTorus6 (ops.foldl applyOp6 H) k s) := by
  induction ops generalizing H with
  | nil => exact .refl
  | cons op rest ih =>
    simp only [List.foldl_cons]
    exact (ih (applyOp6 H op)).trans (glueTorus6_minor_applyOp6 H op k hk s)

/-- Base isomorphism: `glueTorus6 baseSixTerm k s ≅ bExact k s` for all `k ≥ 1, s : Fin 3`. -/
def iso_glueTorus6_baseSixTerm_bExact (k : Nat) (hk : 1 ≤ k) (s : Fin 3) :
    GraphIso (glueTorus6 baseSixTerm k s) (bExact k s) :=
  have hfresh : freshNat [0, 1, 2] = 3 := by decide
  GraphIso.ofSameVerts
    (fun x => by
      dsimp only [glueTorus6, baseSixTerm, bExact]
      rw [hfresh, List.mem_append, List.mem_map, List.mem_range]
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_range]
      constructor
      · rintro ((rfl | rfl | rfl) | ⟨t, ht, rfl⟩) <;> omega
      · intro hxk
        by_cases hx3 : x < 3
        · left; omega
        · right; exact ⟨x - 3, by omega, by omega⟩)
    (fun {x y} hx hy => by
      have hx' : x < 3 * k := by
        dsimp only [glueTorus6, baseSixTerm] at hx
        rw [hfresh, List.mem_append, List.mem_map] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at hx
        rcases hx with (rfl | rfl | rfl) | ⟨t, ht, rfl⟩ <;> omega
      have hy' : y < 3 * k := by
        dsimp only [glueTorus6, baseSixTerm] at hy
        rw [hfresh, List.mem_append, List.mem_map] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at hy
        rcases hy with (rfl | rfl | rfl) | ⟨t, ht, rfl⟩ <;> omega
      have hlv : ∀ r (hr : r ≤ k) (i : Fin 3),
          layerVert6 baseSixTerm k s r i =
          if r = k then (i.val + s.val) % 3 else 3 * r + i.val := by
        intro r hr i
        dsimp only [layerVert6, baseSixTerm]
        rw [hfresh]
        by_cases h0 : r = 0
        · subst h0; have hk0 : (0 : Nat) ≠ k := by omega
          simp [hk0]
        · rw [if_neg h0]
          by_cases hrk : r = k
          · simp [hrk]
          · simp [hrk]; omega
      have hdir : ∀ u v : Nat, u < 3 * k → v < 3 * k →
          (bExactDir k s u v = true ↔
            u ≠ v ∧ ∃ r, r < k ∧ ∃ i : Fin 3, ∃ b : Bool,
              let j : Fin 3 := if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
              u = layerVert6 baseSixTerm k s r i ∧ v = layerVert6 baseSixTerm k s (r + 1) j) := by
        intro u v hu hv
        dsimp only [bExactDir]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
          and_assoc]
        constructor
        · rintro ⟨_, _, huv, h⟩
          refine ⟨huv, u / 3, by omega, ⟨u % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
          have hr_ne_k : u / 3 ≠ k := by omega
          have hu_lv : u = layerVert6 baseSixTerm k s (u / 3) ⟨u % 3, Nat.mod_lt _ (by decide)⟩ := by
            rw [hlv (u / 3) (by omega), if_neg hr_ne_k]; dsimp only; omega
          rcases h with hv1 | hv2
          · refine ⟨true, hu_lv, ?_⟩
            rw [hlv (u / 3 + 1) (by omega)]
            simp only [↓reduceIte]
            by_cases hlast : u / 3 + 1 = k
            · rw [if_pos hlast]; rw [hlast, Nat.mod_self] at hv1
              simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add] at hv1; exact hv1
            · rw [if_neg hlast]
              have hmod : (u / 3 + 1) % k = u / 3 + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hmod] at hv1; simp only [hlast, ↓reduceIte, Nat.add_zero] at hv1; omega
          · refine ⟨false, hu_lv, ?_⟩
            rw [hlv (u / 3 + 1) (by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hlast : u / 3 + 1 = k
            · rw [if_pos hlast]; rw [hlast, Nat.mod_self] at hv2
              simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add] at hv2
              rw [hv2]; omega
            · rw [if_neg hlast]
              have hmod : (u / 3 + 1) % k = u / 3 + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hmod] at hv2; simp only [hlast, ↓reduceIte, Nat.add_zero] at hv2
              exact hv2
        · rintro ⟨huv, r, hr, i, b, hu_lv, hv_lv⟩
          have hr_ne_k : r ≠ k := by omega
          rw [hlv r (by omega), if_neg hr_ne_k] at hu_lv
          rw [hlv (r + 1) (by omega)] at hv_lv
          have hdu : u / 3 = r := by have := i.isLt; omega
          have hmu : u % 3 = i.val := by have := i.isLt; omega
          refine ⟨hu, hv, huv, ?_⟩
          rw [hdu, hmu]
          cases b
          · right
            simp only [Bool.false_eq_true, ↓reduceIte] at hv_lv
            by_cases hlast : r + 1 = k
            · rw [if_pos hlast] at hv_lv
              have hmod : (r + 1) % k = 0 := by rw [hlast, Nat.mod_self]
              rw [hmod]; simp only [hlast, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
              rw [hv_lv]; omega
            · rw [if_neg hlast] at hv_lv
              have hmod : (r + 1) % k = r + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hmod]; simp only [hlast, ↓reduceIte, Nat.add_zero]
              exact hv_lv
          · left
            simp only [↓reduceIte] at hv_lv
            by_cases hlast : r + 1 = k
            · rw [if_pos hlast] at hv_lv
              have hmod : (r + 1) % k = 0 := by rw [hlast, Nat.mod_self]
              rw [hmod]; simp only [hlast, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
              exact hv_lv
            · rw [if_neg hlast] at hv_lv
              have hmod : (r + 1) % k = r + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hmod]; simp only [hlast, ↓reduceIte, Nat.add_zero]
              have hi := i.isLt; rw [hv_lv]; omega
      dsimp only [glueTorus6, baseSixTerm, bExact, bExactAdj, hbotAdj6]
      simp only [false_or, Bool.or_eq_true, hdir x y hx' hy', hdir y x hy' hx']
      constructor
      · rintro ⟨hne, r, hr, i, b, h1 | h2⟩
        · exact Or.inl ⟨hne, r, hr, i, b, h1⟩
        · exact Or.inr ⟨hne.symm, r, hr, i, b, h2⟩
      · rintro (⟨hne, r, hr, i, b, h1⟩ | ⟨hne, r, hr, i, b, h2⟩)
        · exact ⟨hne, r, hr, i, b, Or.inl h1⟩
        · exact ⟨hne.symm, r, hr, i, b, Or.inr h2⟩)

/-- **Universal Contraction onto `bExact` (`glueTorus6_minor_bExact`):**
For EVERY 6-strand braid word `ops : List Op6`, EVERY `k ≥ 1`, and EVERY shift `s : Fin 3`,
`bExact k s` is a minor of `glueTorus6 (H_top6 ops) k s`. -/
theorem glueTorus6_minor_bExact (ops : List Op6) (k : Nat) (hk : 1 ≤ k) (s : Fin 3) :
    IsMinor (bExact k s) (glueTorus6 (H_top6 ops) k s) :=
  (glueTorus6_minor_foldl_applyOp6 ops baseSixTerm k hk s).trans
    (ReflTransGen.single (MinorStep.iso (iso_glueTorus6_baseSixTerm_bExact k hk s)))

/-- **Universal $t = 6, k \ge 4$ $K_6$-Minor Theorem:**
Every $t = 6$ toroidal graph with $k \ge 4$ concentric loops contains a $K_6 \in \mathcal{P}_7$ minor. -/
theorem rep3_t6_k_ge_4_has_k6_minor (ops : List Op6) (k : Nat) (hk : 4 ≤ k) (s : Fin 3) :
    IsMinor (petersenGraph .k6) (glueTorus6 (H_top6 ops) k s) :=
  (glueTorus6_minor_bExact ops k (by omega) s).trans (bExact_k_ge_4_has_k6_minor k hk s)

/-- **Universal $t = 6, k \ge 4$ Collapse (`rep3_t6_k_ge_4_not_reducible`):**
Every $t = 6$ toroidal graph with $k \ge 4$ concentric loops is NOT Y-Δ-Y-reducible. -/
theorem rep3_t6_k_ge_4_not_reducible (ops : List Op6) (k : Nat) (hk : 4 ≤ k) (s : Fin 3) :
    ¬ IsYDeltaReducible (glueTorus6 (H_top6 ops) k s) :=
  not_reducible_of_k6_minor (rep3_t6_k_ge_4_has_k6_minor ops k hk s)

/-! ### Section 4: $C_3$ Rotational Symmetry & 6-Terminal Y-Δ-Y Equivalence (`Equiv6Term`) -/

/-- Cyclic rotation of a `Fin 3` index by `r : Fin 3`. -/
def fin3Add (i r : Fin 3) : Fin 3 :=
  ⟨(i.val + r.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Cyclic rotation of a 6-terminal graph by `r : Fin 3` (rotating both `top` and `bot`). -/
def rot6Term (H : SixTermGraph) (r : Fin 3) : SixTermGraph where
  G := H.G
  top := fun i => H.top (fin3Add i r)
  bot := fun i => H.bot (fin3Add i r)
  htop := fun i => H.htop (fin3Add i r)
  hbot := fun i => H.hbot (fin3Add i r)
  htop_inj := fun i j heq => by
    have h := H.htop_inj _ _ heq
    have hv := congrArg Fin.val h
    dsimp only [fin3Add] at hv
    have hi := i.isLt; have hj := j.isLt; have hr := r.isLt
    exact Fin.ext (by omega)
  hbot_inj := fun i j heq => by
    have h := H.hbot_inj _ _ heq
    have hv := congrArg Fin.val h
    dsimp only [fin3Add] at hv
    have hi := i.isLt; have hj := j.isLt; have hr := r.isLt
    exact Fin.ext (by omega)

/-- Rotate an `Op6` by `r : Fin 3`. -/
def rotOp6 (op : Op6) (r : Fin 3) : Op6 :=
  match op, r.val with
  | .whiteAB, 0 => .whiteAB
  | .whiteAB, 1 => .whiteBC
  | .whiteAB, _ => .whiteCA
  | .whiteBC, 0 => .whiteBC
  | .whiteBC, 1 => .whiteCA
  | .whiteBC, _ => .whiteAB
  | .whiteCA, 0 => .whiteCA
  | .whiteCA, 1 => .whiteAB
  | .whiteCA, _ => .whiteBC
  | .blackA,  0 => .blackA
  | .blackA,  1 => .blackB
  | .blackA,  _ => .blackC
  | .blackB,  0 => .blackB
  | .blackB,  1 => .blackC
  | .blackB,  _ => .blackA
  | .blackC,  0 => .blackC
  | .blackC,  1 => .blackA
  | .blackC,  _ => .blackB

/-- Rotating `H` by `r : Fin 3` preserves `glueTorus6 H k s` up to graph isomorphism (`k ≥ 1`). -/
def iso_glueTorus6_rot6Term (H : SixTermGraph) (k : Nat) (_hk : 1 ≤ k) (s r : Fin 3) :
    GraphIso (glueTorus6 (rot6Term H r) k s) (glueTorus6 H k s) :=
  let b := freshNat H.G.verts
  let rInv : Nat := (3 - r.val) % 3
  let toF : Nat → Nat := fun x =>
    if x < b then x else b + 3 * ((x - b) / 3) + ((x - b) % 3 + r.val) % 3
  let invF : Nat → Nat := fun y =>
    if y < b then y else b + 3 * ((y - b) / 3) + ((y - b) % 3 + rInv) % 3
  have hverts : ∀ x, x ∈ (glueTorus6 H k s).verts ↔
      x ∈ H.G.verts ∨ ∃ t < 3 * (k - 1), x = b + t := by
    intro x
    dsimp only [glueTorus6]
    rw [List.mem_append, List.mem_map]
    simp only [List.mem_range]
    constructor
    · rintro (hx | ⟨t, ht, rfl⟩); exact Or.inl hx; exact Or.inr ⟨t, ht, by omega⟩
    · rintro (hx | ⟨t, ht, rfl⟩); exact Or.inl hx; exact Or.inr ⟨t, ht, by omega⟩
  have htoF_mem : ∀ {x}, x ∈ H.G.verts → toF x = x := fun hx => if_pos (lt_freshNat_of_mem hx)
  have hinvF_mem : ∀ {y}, y ∈ H.G.verts → invF y = y := fun hy => if_pos (lt_freshNat_of_mem hy)
  have htoF_lv : ∀ l (hl : l ≤ k) (i : Fin 3),
      toF (layerVert6 (rot6Term H r) k s l i) = layerVert6 H k s l (fin3Add i r) := by
    intro l hl i
    dsimp only [layerVert6, rot6Term]
    by_cases h0 : l = 0
    · rw [if_pos h0, if_pos h0]; exact htoF_mem (H.hbot _)
    · rw [if_neg h0, if_neg h0]
      by_cases hlk : l = k
      · rw [if_pos hlk, if_pos hlk]
        have heq : fin3Add ⟨(i.val + s.val) % 3, Nat.mod_lt _ (by decide)⟩ r =
            ⟨((fin3Add i r).val + s.val) % 3, Nat.mod_lt _ (by decide)⟩ := by
          apply Fin.ext; dsimp only [fin3Add]; have := i.isLt; have := s.isLt; have := r.isLt; omega
        rw [heq]; exact htoF_mem (H.htop _)
      · rw [if_neg hlk, if_neg hlk]
        dsimp only [toF, fin3Add]
        have hge : ¬ (freshNat H.G.verts + 3 * (l - 1) + i.val < b) := by omega
        rw [if_neg hge]
        have hi := i.isLt
        have h1 : (freshNat H.G.verts + 3 * (l - 1) + i.val - b) / 3 = l - 1 := by omega
        have h2 : (freshNat H.G.verts + 3 * (l - 1) + i.val - b) % 3 = i.val := by omega
        rw [h1, h2]
  { toFun := toF
    invFun := invF
    left_inv := fun {x} hx => by
      rcases (hverts x).mp hx with hxH | ⟨t, ht, rfl⟩
      · rw [htoF_mem hxH, hinvF_mem hxH]
      · dsimp only [toF, invF, rInv]
        have h1 : ¬ (b + t < b) := by omega
        have h2 : ¬ (b + 3 * ((b + t - b) / 3) + ((b + t - b) % 3 + r.val) % 3 < b) := by omega
        rw [if_neg h1, if_neg h2]
        have hr := r.isLt; omega
    right_inv := fun {y} hy => by
      rcases (hverts y).mp hy with hyH | ⟨t, ht, rfl⟩
      · rw [hinvF_mem hyH, htoF_mem hyH]
      · dsimp only [toF, invF, rInv]
        have h1 : ¬ (b + t < b) := by omega
        have h2 : ¬ (b + 3 * ((b + t - b) / 3) + ((b + t - b) % 3 + (3 - r.val) % 3) % 3 < b) := by omega
        rw [if_neg h1, if_neg h2]
        have hr := r.isLt; omega
    map_mem := fun {x} hx => by
      rw [hverts]
      rcases (hverts x).mp hx with hxH | ⟨t, ht, rfl⟩
      · exact Or.inl (by rw [htoF_mem hxH]; exact hxH)
      · right
        refine ⟨3 * ((b + t - b) / 3) + ((b + t - b) % 3 + r.val) % 3, ?_, ?_⟩
        · omega
        · dsimp only [toF]; rw [if_neg (by omega)]; omega
    inv_mem := fun {y} hy => by
      change invF y ∈ (glueTorus6 H k s).verts
      rw [hverts]
      rcases (hverts y).mp hy with hyH | ⟨t, ht, rfl⟩
      · exact Or.inl (by rw [hinvF_mem hyH]; exact hyH)
      · right
        refine ⟨3 * ((b + t - b) / 3) + ((b + t - b) % 3 + rInv) % 3, ?_, ?_⟩
        · omega
        · dsimp only [invF]; rw [if_neg (by omega)]; omega
    map_adj := fun {x y} hx hy => by
      have htoF_inj : ∀ {u v}, u ∈ (glueTorus6 H k s).verts → v ∈ (glueTorus6 H k s).verts →
          toF u = toF v → u = v := by
        intro u v hu hv heq
        rcases (hverts u).mp hu with huH | ⟨tu, _, rfl⟩ <;>
          rcases (hverts v).mp hv with hvH | ⟨tv, _, rfl⟩
        · rw [htoF_mem huH, htoF_mem hvH] at heq; exact heq
        · rw [htoF_mem huH] at heq; dsimp only [toF] at heq; rw [if_neg (by omega)] at heq
          have := lt_freshNat_of_mem huH; omega
        · rw [htoF_mem hvH] at heq; dsimp only [toF] at heq; rw [if_neg (by omega)] at heq
          have := lt_freshNat_of_mem hvH; omega
        · dsimp only [toF] at heq; rw [if_neg (by omega), if_neg (by omega)] at heq
          have hr := r.isLt; omega
      dsimp only [glueTorus6, rot6Term]
      constructor
      · rintro (hH | ⟨hxy, l, hl, i, flg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · have hxH := (H.G.supported hH).1
          have hyH := (H.G.supported hH).2
          rw [htoF_mem hxH, htoF_mem hyH]; exact Or.inl hH
        · right
          refine ⟨fun h => hxy (htoF_inj hx hy h), l, hl, fin3Add i r, flg, Or.inl ⟨?_, ?_⟩⟩
          · exact htoF_lv l (by omega) i
          · let j : Fin 3 := if flg then i else ⟨(i.val + (if l % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
            have hlv := htoF_lv (l + 1) (by omega) j
            have hj : fin3Add j r = (if flg then fin3Add i r else
                ⟨((fin3Add i r).val + (if l % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩) := by
              cases flg
              · apply Fin.ext; dsimp only [fin3Add, j]; simp only [Bool.false_eq_true, ↓reduceIte]
                have := i.isLt; have := r.isLt; omega
              · rfl
            rw [← hj]; exact hlv
        · right
          refine ⟨fun h => hxy (htoF_inj hx hy h), l, hl, fin3Add i r, flg, Or.inr ⟨?_, ?_⟩⟩
          · exact htoF_lv l (by omega) i
          · let j : Fin 3 := if flg then i else ⟨(i.val + (if l % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
            have hlv := htoF_lv (l + 1) (by omega) j
            have hj : fin3Add j r = (if flg then fin3Add i r else
                ⟨((fin3Add i r).val + (if l % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩) := by
              cases flg
              · apply Fin.ext; dsimp only [fin3Add, j]; simp only [Bool.false_eq_true, ↓reduceIte]
                have := i.isLt; have := r.isLt; omega
              · rfl
            rw [← hj]; exact hlv
      · rintro (hH | ⟨hxy, l, hl, i, flg, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · have hxH : toF x ∈ H.G.verts := (H.G.supported hH).1
          have hyH : toF y ∈ H.G.verts := (H.G.supported hH).2
          have hxx : x = toF x := by
            rcases (hverts x).mp hx with hm | ⟨t, _, rfl⟩
            · exact (htoF_mem hm).symm
            · dsimp only [toF] at hxH; rw [if_neg (by omega)] at hxH
              have := lt_freshNat_of_mem hxH; omega
          have hyy : y = toF y := by
            rcases (hverts y).mp hy with hm | ⟨t, _, rfl⟩
            · exact (htoF_mem hm).symm
            · dsimp only [toF] at hyH; rw [if_neg (by omega)] at hyH
              have := lt_freshNat_of_mem hyH; omega
          rw [← hxx, ← hyy] at hH; exact Or.inl hH
        · let i0 : Fin 3 := ⟨(i.val + rInv) % 3, Nat.mod_lt _ (by decide)⟩
          have hi0 : fin3Add i0 r = i := by
            apply Fin.ext; dsimp only [fin3Add, i0, rInv]; have := i.isLt; have := r.isLt; omega
          let j0 : Fin 3 := if flg then i0 else ⟨(i0.val + (if l % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
          have hj0 : fin3Add j0 r = (if flg then i else ⟨(i.val + (if l % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩) := by
            cases flg
            · apply Fin.ext; dsimp only [fin3Add, j0, i0, rInv]; simp only [Bool.false_eq_true, ↓reduceIte]
              have := i.isLt; have := r.isLt; omega
            · exact hi0
          have hx_eq : x = layerVert6 (rot6Term H r) k s l i0 := by
            apply htoF_inj hx (layerVert6_mem (rot6Term H r) k s l (by omega) i0)
            rw [htoF_lv l (by omega) i0, hi0]; exact h1
          have hy_eq : y = layerVert6 (rot6Term H r) k s (l + 1) j0 := by
            apply htoF_inj hy (layerVert6_mem (rot6Term H r) k s (l + 1) (by omega) j0)
            rw [htoF_lv (l + 1) (by omega) j0, hj0]; exact h2
          exact Or.inr ⟨fun h => hxy (congrArg toF h), l, hl, i0, flg, Or.inl ⟨hx_eq, hy_eq⟩⟩
        · let i0 : Fin 3 := ⟨(i.val + rInv) % 3, Nat.mod_lt _ (by decide)⟩
          have hi0 : fin3Add i0 r = i := by
            apply Fin.ext; dsimp only [fin3Add, i0, rInv]; have := i.isLt; have := r.isLt; omega
          let j0 : Fin 3 := if flg then i0 else ⟨(i0.val + (if l % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
          have hj0 : fin3Add j0 r = (if flg then i else ⟨(i.val + (if l % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩) := by
            cases flg
            · apply Fin.ext; dsimp only [fin3Add, j0, i0, rInv]; simp only [Bool.false_eq_true, ↓reduceIte]
              have := i.isLt; have := r.isLt; omega
            · exact hi0
          have hy_eq : y = layerVert6 (rot6Term H r) k s l i0 := by
            apply htoF_inj hy (layerVert6_mem (rot6Term H r) k s l (by omega) i0)
            rw [htoF_lv l (by omega) i0, hi0]; exact h1
          have hx_eq : x = layerVert6 (rot6Term H r) k s (l + 1) j0 := by
            apply htoF_inj hx (layerVert6_mem (rot6Term H r) k s (l + 1) (by omega) j0)
            rw [htoF_lv (l + 1) (by omega) j0, hj0]; exact h2
          exact Or.inr ⟨fun h => hxy (congrArg toF h), l, hl, i0, flg, Or.inr ⟨hy_eq, hx_eq⟩⟩ }

/-- Predicate: `v` is not one of the 6 terminals of `H`. -/
def IsNonTerm6 (H : SixTermGraph) (v : Nat) : Prop :=
  (∀ i : Fin 3, v ≠ H.top i) ∧ (∀ i : Fin 3, v ≠ H.bot i)

/-- One atomic 6-terminal Y-Δ-Y equivalence step (valid for all $k \ge 2$). -/
inductive Equiv6TermStep : SixTermGraph → SixTermGraph → Prop where
  | isolated (H : SixTermGraph) (v : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
      (hN : H.G.HasExactNeighbors v []) :
      Equiv6TermStep H
        { G := H.G.deleteVertex v
          top := H.top, bot := H.bot
          htop := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
          hbot := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
          htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
  | deadEnd (H : SixTermGraph) (v x : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
      (hN : H.G.HasExactNeighbors v [x]) :
      Equiv6TermStep H
        { G := H.G.deleteVertex v
          top := H.top, bot := H.bot
          htop := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
          hbot := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
          htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
  | series (H : SixTermGraph) (v x y : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
      (hxy : x ≠ y) (hN : H.G.HasExactNeighbors v [x, y]) :
      Equiv6TermStep H
        { G := H.G.deleteVertexAndConnect v [x, y] (hasExactNeighbors_subset_erase hN)
          top := H.top, bot := H.bot
          htop := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
          hbot := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
          htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
  | wyeDelta (H : SixTermGraph) (v x y z : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
      (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) (hN : H.G.HasExactNeighbors v [x, y, z]) :
      Equiv6TermStep H
        { G := H.G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN)
          top := H.top, bot := H.bot
          htop := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
          hbot := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
          htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
  | wyeDeltaRev (H : SixTermGraph) (v x y z : Nat) (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
      (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) (hN : H.G.HasExactNeighbors v [x, y, z]) :
      Equiv6TermStep
        { G := H.G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN)
          top := H.top, bot := H.bot
          htop := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
          hbot := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
          htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
        H
  | deltaWye (H : SixTermGraph) (w x y z : Nat) (hw : w ∉ H.G.verts)
      (hx : x ∈ H.G.verts) (hy : y ∈ H.G.verts) (hz : z ∈ H.G.verts)
      (hxy : H.G.adj x y) (hyz : H.G.adj y z) (hzx : H.G.adj z x) :
      Equiv6TermStep H
        { G := GraphIso.deltaWyeGraph H.G w x y z hw hx hy hz
          top := H.top, bot := H.bot
          htop := fun i => List.mem_cons_of_mem w (H.htop i)
          hbot := fun i => List.mem_cons_of_mem w (H.hbot i)
          htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
  | iso {H₁ H₂ : SixTermGraph} (e : GraphIso H₁.G H₂.G)
      (htop : ∀ i : Fin 3, e.toFun (H₁.top i) = H₂.top i)
      (hbot : ∀ i : Fin 3, e.toFun (H₁.bot i) = H₂.bot i) :
      Equiv6TermStep H₁ H₂

/-- Reflexive-transitive closure of 6-terminal Y-Δ-Y equivalence steps. -/
abbrev Equiv6Term : SixTermGraph → SixTermGraph → Prop :=
  ReflTransGen Equiv6TermStep

theorem equiv6TermStep_rot6Term {H₁ H₂ : SixTermGraph} (hs : Equiv6TermStep H₁ H₂) (r : Fin 3) :
    Equiv6TermStep (rot6Term H₁ r) (rot6Term H₂ r) := by
  have hnt_rot : ∀ {H : SixTermGraph} {v : Nat}, IsNonTerm6 H v → IsNonTerm6 (rot6Term H r) v :=
    fun hnt => ⟨fun i => hnt.1 (fin3Add i r), fun i => hnt.2 (fin3Add i r)⟩
  cases hs with
  | isolated _ v hv hnt hN => exact Equiv6TermStep.isolated (rot6Term H₁ r) v hv (hnt_rot hnt) hN
  | deadEnd _ v x hv hnt hN => exact Equiv6TermStep.deadEnd (rot6Term H₁ r) v x hv (hnt_rot hnt) hN
  | series _ v x y hv hnt hxy hN => exact Equiv6TermStep.series (rot6Term H₁ r) v x y hv (hnt_rot hnt) hxy hN
  | wyeDelta _ v x y z hv hnt hxy hyz hzx hN =>
    exact Equiv6TermStep.wyeDelta (rot6Term H₁ r) v x y z hv (hnt_rot hnt) hxy hyz hzx hN
  | wyeDeltaRev _ v x y z hv hnt hxy hyz hzx hN =>
    exact Equiv6TermStep.wyeDeltaRev (rot6Term H₂ r) v x y z hv (hnt_rot hnt) hxy hyz hzx hN
  | deltaWye _ w x y z hw hx hy hz hxy hyz hzx =>
    exact Equiv6TermStep.deltaWye (rot6Term H₁ r) w x y z hw hx hy hz hxy hyz hzx
  | iso e htop hbot =>
    exact Equiv6TermStep.iso e (fun i => htop (fin3Add i r)) (fun i => hbot (fin3Add i r))

theorem equiv6Term_rot6Term {H₁ H₂ : SixTermGraph} (heq : Equiv6Term H₁ H₂) (r : Fin 3) :
    Equiv6Term (rot6Term H₁ r) (rot6Term H₂ r) := by
  induction heq with
  | refl => exact .refl
  | head hs _ ih => exact ReflTransGen.head (equiv6TermStep_rot6Term hs r) ih

theorem equiv6TermStep_rot6Term_add (H : SixTermGraph) (r1 r2 : Fin 3) :
    Equiv6TermStep (rot6Term (rot6Term H r2) r1) (rot6Term H (fin3Add r1 r2)) := by
  refine Equiv6TermStep.iso (GraphIso.refl H.G) (fun i => ?_) (fun i => ?_)
  · dsimp only [GraphIso.refl, id, rot6Term]
    congr 1; apply Fin.ext; dsimp only [fin3Add]; have := i.isLt; have := r1.isLt; have := r2.isLt; omega
  · dsimp only [GraphIso.refl, id, rot6Term]
    congr 1; apply Fin.ext; dsimp only [fin3Add]; have := i.isLt; have := r1.isLt; have := r2.isLt; omega

theorem equiv6TermStep_applyOp6_rot6Term (H : SixTermGraph) (r : Fin 3) (op : Op6) :
    Equiv6TermStep (applyOp6 (rot6Term H r) op) (rot6Term (applyOp6 H (rotOp6 op r)) r) := by
  have hadd_edge : ∀ (i j : Fin 3) (hij : i ≠ j) (hij' : fin3Add i r ≠ fin3Add j r),
      Equiv6TermStep (addEdgeBot6 (rot6Term H r) i j hij)
        (rot6Term (addEdgeBot6 H (fin3Add i r) (fin3Add j r) hij') r) := by
    intro i j hij hij'
    exact Equiv6TermStep.iso (GraphIso.refl _) (fun _ => rfl) (fun _ => rfl)
  have hadd_pend : ∀ (idx : Fin 3),
      Equiv6TermStep (addPendantBot6 (rot6Term H r) idx)
        (rot6Term (addPendantBot6 H (fin3Add idx r)) r) := by
    intro idx
    refine Equiv6TermStep.iso (GraphIso.refl _) (fun _ => rfl) (fun i => ?_)
    dsimp only [GraphIso.refl, id, rot6Term, addPendantBot6]
    by_cases h : i = idx
    · subst h; simp
    · have h' : fin3Add i r ≠ fin3Add idx r := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only [fin3Add] at hv
        have := i.isLt; have := idx.isLt; have := r.isLt
        exact h (Fin.ext (by omega))
      simp [h, h']
  have hr_cases : r = ⟨0, by decide⟩ ∨ r = ⟨1, by decide⟩ ∨ r = ⟨2, by decide⟩ := by
    rcases r with ⟨rv, hrv⟩
    have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  cases op <;> rcases hr_cases with rfl | rfl | rfl
  · exact hadd_edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
  · exact hadd_edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
  · exact hadd_edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
  · exact hadd_edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
  · exact hadd_edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
  · exact hadd_edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
  · exact hadd_edge ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
  · exact hadd_edge ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
  · exact hadd_edge ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
  · exact hadd_pend ⟨0, by decide⟩
  · exact hadd_pend ⟨0, by decide⟩
  · exact hadd_pend ⟨0, by decide⟩
  · exact hadd_pend ⟨1, by decide⟩
  · exact hadd_pend ⟨1, by decide⟩
  · exact hadd_pend ⟨1, by decide⟩
  · exact hadd_pend ⟨2, by decide⟩
  · exact hadd_pend ⟨2, by decide⟩
  · exact hadd_pend ⟨2, by decide⟩

/-! #### Commutation of `Equiv6Term` with `applyOp6` -/

private theorem hasExactNeighbors_addEdge_of_ne6 {G : ActiveGraph Nat} {p q v : Nat}
    {S : List Nat} (hp : p ∈ G.verts) (hq : q ∈ G.verts) (hpq : p ≠ q)
    (hvp : v ≠ p) (hvq : v ≠ q) (hN : G.HasExactNeighbors v S) :
    (addEdgeGraph G p q hp hq hpq).HasExactNeighbors v S := by
  intro u; dsimp only [addEdgeGraph]
  constructor
  · rintro (hG | ⟨h1, _⟩ | ⟨h1, _⟩)
    · exact (hN u).mp hG
    · exact False.elim (hvp h1)
    · exact False.elim (hvq h1)
  · intro hu; exact Or.inl ((hN u).mpr hu)

private theorem hasExactNeighbors_addPendant_of_ne6 {G : ActiveGraph Nat} {p w v : Nat}
    {S : List Nat} (hp : p ∈ G.verts) (hw : w ∉ G.verts)
    (hvp : v ≠ p) (hvw : v ≠ w) (hN : G.HasExactNeighbors v S) :
    (addPendantGraph G p w hp hw).HasExactNeighbors v S := by
  intro u; dsimp only [addPendantGraph]
  constructor
  · rintro (hG | ⟨h1, _⟩ | ⟨h1, _⟩)
    · exact (hN u).mp hG
    · exact False.elim (hvp h1)
    · exact False.elim (hvw h1)
  · intro hu; exact Or.inl ((hN u).mpr hu)

private def iso_addPendant6 {G1 G2 : ActiveGraph Nat} (e : GraphIso G1 G2)
    {p1 p2 w1 w2 : Nat} (hp1 : p1 ∈ G1.verts) (hp2 : p2 ∈ G2.verts)
    (hp : e.toFun p1 = p2) (hw1 : w1 ∉ G1.verts) (hw2 : w2 ∉ G2.verts) :
    GraphIso (addPendantGraph G1 p1 w1 hp1 hw1) (addPendantGraph G2 p2 w2 hp2 hw2) where
  toFun x := if x = w1 then w2 else e.toFun x
  invFun y := if y = w2 then w1 else e.invFun y
  left_inv {x} hx := by
    dsimp only [addPendantGraph] at hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · simp
    · have h1 : x ≠ w1 := fun h => hw1 (h ▸ hx1)
      have h2 : e.toFun x ≠ w2 := fun h => hw2 (h ▸ e.map_mem hx1)
      simp [h1, h2, e.left_inv hx1]
  right_inv {y} hy := by
    dsimp only [addPendantGraph] at hy
    rcases List.mem_cons.mp hy with rfl | hy2
    · simp
    · have h2 : y ≠ w2 := fun h => hw2 (h ▸ hy2)
      have h1 : e.invFun y ≠ w1 := fun h => hw1 (h ▸ e.inv_mem hy2)
      simp [h1, h2, e.right_inv hy2]
  map_mem {x} hx := by
    dsimp only [addPendantGraph] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx1
    · simp
    · have h1 : x ≠ w1 := fun h => hw1 (h ▸ hx1)
      simp [h1]; exact Or.inr (e.map_mem hx1)
  inv_mem {y} hy := by
    dsimp only [addPendantGraph] at hy ⊢
    rcases List.mem_cons.mp hy with rfl | hy2
    · simp
    · have h2 : y ≠ w2 := fun h => hw2 (h ▸ hy2)
      simp [h2]; exact Or.inr (e.inv_mem hy2)
  map_adj {x y} hx hy := by
    dsimp only [addPendantGraph] at hx hy ⊢
    by_cases hxw : x = w1 <;> by_cases hyw : y = w1
    · subst hxw; subst hyw; rw [if_pos rfl]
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
      have hy2 : e.toFun y ≠ w2 := fun h => hw2 (h ▸ e.map_mem hy1)
      rw [if_pos rfl, if_neg hyw]
      constructor
      · rintro (hG | ⟨_, h2⟩ | ⟨_, h2⟩)
        · exact False.elim (hw1 (G1.supported hG).1)
        · exact False.elim (hyw h2)
        · exact Or.inr (Or.inr ⟨rfl, h2 ▸ hp⟩)
      · rintro (hG | ⟨_, h2⟩ | ⟨_, h2⟩)
        · exact False.elim (hw2 (G2.supported hG).1)
        · exact False.elim (hy2 h2)
        · exact Or.inr (Or.inr ⟨rfl, e.toFun_inj hy1 hp1 (h2.trans hp.symm)⟩)
    · subst hyw
      have hx1 : x ∈ G1.verts := (List.mem_cons.mp hx).resolve_left hxw
      have hx2 : e.toFun x ≠ w2 := fun h => hw2 (h ▸ e.map_mem hx1)
      rw [if_neg hxw, if_pos rfl]
      constructor
      · rintro (hG | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact False.elim (hw1 (G1.supported hG).2)
        · exact Or.inr (Or.inl ⟨h1 ▸ hp, rfl⟩)
        · exact False.elim (hxw h1)
      · rintro (hG | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact False.elim (hw2 (G2.supported hG).2)
        · exact Or.inr (Or.inl ⟨e.toFun_inj hx1 hp1 (h1.trans hp.symm), rfl⟩)
        · exact False.elim (hx2 h1)
    · have hx1 : x ∈ G1.verts := (List.mem_cons.mp hx).resolve_left hxw
      have hy1 : y ∈ G1.verts := (List.mem_cons.mp hy).resolve_left hyw
      have hx2 : e.toFun x ≠ w2 := fun h => hw2 (h ▸ e.map_mem hx1)
      have hy2 : e.toFun y ≠ w2 := fun h => hw2 (h ▸ e.map_mem hy1)
      rw [if_neg hxw, if_neg hyw]
      constructor
      · rintro (hG | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact Or.inl ((e.map_adj hx1 hy1).mp hG)
        · exact False.elim (hyw h2)
        · exact False.elim (hxw h1)
      · rintro (hG | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact Or.inl ((e.map_adj hx1 hy1).mpr hG)
        · exact False.elim (hy2 h2)
        · exact False.elim (hx2 h1)

private theorem equiv6TermStep_addEdgeBot6 {H₁ H₂ : SixTermGraph}
    (hs : Equiv6TermStep H₁ H₂) (i j : Fin 3) (hij : i ≠ j) :
    Equiv6Term (addEdgeBot6 H₁ i j hij) (addEdgeBot6 H₂ i j hij) := by
  cases hs with
  | isolated _ v hv hnt hN =>
    have hN' := hasExactNeighbors_addEdge_of_ne6 (H₁.hbot i) (H₁.hbot j)
      (fun h => hij (H₁.hbot_inj i j h)) (hnt.2 i) (hnt.2 j) hN
    have hs1 := Equiv6TermStep.isolated (addEdgeBot6 H₁ i j hij) v hv hnt hN'
    let Hdel : SixTermGraph :=
      { G := H₁.G.deleteVertex v, top := H₁.top, bot := H₁.bot,
        htop := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.1 l).symm, H₁.htop l⟩,
        hbot := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.2 l).symm, H₁.hbot l⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let hiso : GraphIso ((addEdgeBot6 H₁ i j hij).G.deleteVertex v) (addEdgeBot6 Hdel i j hij).G :=
      GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => by
        have hx' := (mem_erase_of_nodup_iff' H₁.G.nodup).mp hx
        have hy' := (mem_erase_of_nodup_iff' H₁.G.nodup).mp hy
        dsimp only [addEdgeBot6, addEdgeGraph, deleteVertex, Hdel]
        constructor
        · rintro ⟨hxv, hyv, hG | h1 | h2⟩
          · exact Or.inl ⟨hxv, hyv, hG⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · rintro (⟨hxv, hyv, hG⟩ | h1 | h2)
          · exact ⟨hxv, hyv, Or.inl hG⟩
          · exact ⟨hx'.1, hy'.1, Or.inr (Or.inl h1)⟩
          · exact ⟨hx'.1, hy'.1, Or.inr (Or.inr h2)⟩)
    exact ReflTransGen.head hs1 (ReflTransGen.single (Equiv6TermStep.iso hiso (fun _ => rfl) (fun _ => rfl)))
  | deadEnd _ v x hv hnt hN =>
    have hN' := hasExactNeighbors_addEdge_of_ne6 (H₁.hbot i) (H₁.hbot j)
      (fun h => hij (H₁.hbot_inj i j h)) (hnt.2 i) (hnt.2 j) hN
    have hs1 := Equiv6TermStep.deadEnd (addEdgeBot6 H₁ i j hij) v x hv hnt hN'
    let Hdel : SixTermGraph :=
      { G := H₁.G.deleteVertex v, top := H₁.top, bot := H₁.bot,
        htop := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.1 l).symm, H₁.htop l⟩,
        hbot := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.2 l).symm, H₁.hbot l⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let hiso : GraphIso ((addEdgeBot6 H₁ i j hij).G.deleteVertex v) (addEdgeBot6 Hdel i j hij).G :=
      GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => by
        have hx' := (mem_erase_of_nodup_iff' H₁.G.nodup).mp hx
        have hy' := (mem_erase_of_nodup_iff' H₁.G.nodup).mp hy
        dsimp only [addEdgeBot6, addEdgeGraph, deleteVertex, Hdel]
        constructor
        · rintro ⟨hxv, hyv, hG | h1 | h2⟩
          · exact Or.inl ⟨hxv, hyv, hG⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · rintro (⟨hxv, hyv, hG⟩ | h1 | h2)
          · exact ⟨hxv, hyv, Or.inl hG⟩
          · exact ⟨hx'.1, hy'.1, Or.inr (Or.inl h1)⟩
          · exact ⟨hx'.1, hy'.1, Or.inr (Or.inr h2)⟩)
    exact ReflTransGen.head hs1 (ReflTransGen.single (Equiv6TermStep.iso hiso (fun _ => rfl) (fun _ => rfl)))
  | series _ v x y hv hnt hxy hN =>
    have hN' := hasExactNeighbors_addEdge_of_ne6 (H₁.hbot i) (H₁.hbot j)
      (fun h => hij (H₁.hbot_inj i j h)) (hnt.2 i) (hnt.2 j) hN
    have hs1 := Equiv6TermStep.series (addEdgeBot6 H₁ i j hij) v x y hv hnt hxy hN'
    let Hdel : SixTermGraph :=
      { G := H₁.G.deleteVertexAndConnect v [x, y] (hasExactNeighbors_subset_erase hN),
        top := H₁.top, bot := H₁.bot,
        htop := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.1 l).symm, H₁.htop l⟩,
        hbot := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.2 l).symm, H₁.hbot l⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let hiso : GraphIso ((addEdgeBot6 H₁ i j hij).G.deleteVertexAndConnect v [x, y] (hasExactNeighbors_subset_erase hN'))
        (addEdgeBot6 Hdel i j hij).G :=
      GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {a b} ha hb => by
        have ha' := (mem_erase_of_nodup_iff' H₁.G.nodup).mp ha
        have hb' := (mem_erase_of_nodup_iff' H₁.G.nodup).mp hb
        dsimp only [addEdgeBot6, addEdgeGraph, deleteVertexAndConnect, Hdel]
        constructor
        · rintro (⟨hav, hbv, hG | h1 | h2⟩ | hc)
          · exact Or.inl (Or.inl ⟨hav, hbv, hG⟩)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl (Or.inr hc)
        · rintro ((⟨hav, hbv, hG⟩ | hc) | h1 | h2)
          · exact Or.inl ⟨hav, hbv, Or.inl hG⟩
          · exact Or.inr hc
          · exact Or.inl ⟨ha'.1, hb'.1, Or.inr (Or.inl h1)⟩
          · exact Or.inl ⟨ha'.1, hb'.1, Or.inr (Or.inr h2)⟩)
    exact ReflTransGen.head hs1 (ReflTransGen.single (Equiv6TermStep.iso hiso (fun _ => rfl) (fun _ => rfl)))
  | wyeDelta _ v x y z hv hnt hxy hyz hzx hN =>
    have hN' := hasExactNeighbors_addEdge_of_ne6 (H₁.hbot i) (H₁.hbot j)
      (fun h => hij (H₁.hbot_inj i j h)) (hnt.2 i) (hnt.2 j) hN
    have hs1 := Equiv6TermStep.wyeDelta (addEdgeBot6 H₁ i j hij) v x y z hv hnt hxy hyz hzx hN'
    let Hdel : SixTermGraph :=
      { G := H₁.G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN),
        top := H₁.top, bot := H₁.bot,
        htop := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.1 l).symm, H₁.htop l⟩,
        hbot := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.2 l).symm, H₁.hbot l⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let hiso : GraphIso ((addEdgeBot6 H₁ i j hij).G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN'))
        (addEdgeBot6 Hdel i j hij).G :=
      GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {a b} ha hb => by
        have ha' := (mem_erase_of_nodup_iff' H₁.G.nodup).mp ha
        have hb' := (mem_erase_of_nodup_iff' H₁.G.nodup).mp hb
        dsimp only [addEdgeBot6, addEdgeGraph, deleteVertexAndConnect, Hdel]
        constructor
        · rintro (⟨hav, hbv, hG | h1 | h2⟩ | hc)
          · exact Or.inl (Or.inl ⟨hav, hbv, hG⟩)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl (Or.inr hc)
        · rintro ((⟨hav, hbv, hG⟩ | hc) | h1 | h2)
          · exact Or.inl ⟨hav, hbv, Or.inl hG⟩
          · exact Or.inr hc
          · exact Or.inl ⟨ha'.1, hb'.1, Or.inr (Or.inl h1)⟩
          · exact Or.inl ⟨ha'.1, hb'.1, Or.inr (Or.inr h2)⟩)
    exact ReflTransGen.head hs1 (ReflTransGen.single (Equiv6TermStep.iso hiso (fun _ => rfl) (fun _ => rfl)))
  | wyeDeltaRev _ v x y z hv hnt hxy hyz hzx hN =>
    have hN' := hasExactNeighbors_addEdge_of_ne6 (H₂.hbot i) (H₂.hbot j)
      (fun h => hij (H₂.hbot_inj i j h)) (hnt.2 i) (hnt.2 j) hN
    have hs1 := Equiv6TermStep.wyeDeltaRev (addEdgeBot6 H₂ i j hij) v x y z hv hnt hxy hyz hzx hN'
    let Hdel : SixTermGraph :=
      { G := H₂.G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN),
        top := H₂.top, bot := H₂.bot,
        htop := fun l => (mem_erase_of_nodup_iff' H₂.G.nodup).mpr ⟨(hnt.1 l).symm, H₂.htop l⟩,
        hbot := fun l => (mem_erase_of_nodup_iff' H₂.G.nodup).mpr ⟨(hnt.2 l).symm, H₂.hbot l⟩,
        htop_inj := H₂.htop_inj, hbot_inj := H₂.hbot_inj }
    let hiso : GraphIso (addEdgeBot6 Hdel i j hij).G
        ((addEdgeBot6 H₂ i j hij).G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN')) :=
      GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {a b} ha hb => by
        have ha' := (mem_erase_of_nodup_iff' H₂.G.nodup).mp ha
        have hb' := (mem_erase_of_nodup_iff' H₂.G.nodup).mp hb
        dsimp only [addEdgeBot6, addEdgeGraph, deleteVertexAndConnect, Hdel]
        constructor
        · rintro ((⟨hav, hbv, hG⟩ | hc) | h1 | h2)
          · exact Or.inl ⟨hav, hbv, Or.inl hG⟩
          · exact Or.inr hc
          · exact Or.inl ⟨ha'.1, hb'.1, Or.inr (Or.inl h1)⟩
          · exact Or.inl ⟨ha'.1, hb'.1, Or.inr (Or.inr h2)⟩
        · rintro (⟨hav, hbv, hG | h1 | h2⟩ | hc)
          · exact Or.inl (Or.inl ⟨hav, hbv, hG⟩)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl (Or.inr hc))
    exact ReflTransGen.head (Equiv6TermStep.iso hiso (fun _ => rfl) (fun _ => rfl)) (ReflTransGen.single hs1)
  | deltaWye _ w x y z hw hx hy hz hxy hyz hzx =>
    let H2 : SixTermGraph :=
      { G := GraphIso.deltaWyeGraph H₁.G w x y z hw hx hy hz
        top := H₁.top, bot := H₁.bot
        htop := fun l => List.mem_cons_of_mem w (H₁.htop l)
        hbot := fun l => List.mem_cons_of_mem w (H₁.hbot l)
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    by_cases hboth : H₁.bot i ∈ [x, y, z] ∧ H₁.bot j ∈ [x, y, z]
    · -- Both bot i and bot j are in the triangle {x, y, z}:
      -- addEdgeBot6 H₁ i j ≅ H₁, and wyeDelta on w in (addEdgeBot6 H2 i j) gives H₁!
      have hadj_ij : H₁.G.adj (H₁.bot i) (H₁.bot j) := by
        have hne : H₁.bot i ≠ H₁.bot j := fun h => hij (H₁.hbot_inj i j h)
        rcases hboth with ⟨hi, hj⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
        rcases hi with h1 | h1 | h1 <;> rcases hj with h2 | h2 | h2 <;> rw [h1, h2]
        · exact False.elim (hne (h1.trans h2.symm))
        · exact hxy
        · exact H₁.G.symm hzx
        · exact H₁.G.symm hxy
        · exact False.elim (hne (h1.trans h2.symm))
        · exact hyz
        · exact hzx
        · exact H₁.G.symm hyz
        · exact False.elim (hne (h1.trans h2.symm))
      have hnt_w : IsNonTerm6 (addEdgeBot6 H2 i j hij) w :=
        ⟨fun l h => hw (h ▸ H₁.htop l), fun l h => hw (h ▸ H₁.hbot l)⟩
      have hNw : (addEdgeBot6 H2 i j hij).G.HasExactNeighbors w [x, y, z] := by
        intro u
        dsimp only [addEdgeBot6, addEdgeGraph, H2, GraphIso.deltaWyeGraph]
        constructor
        · rintro ((⟨_, hu⟩ | ⟨huw, hws⟩ | ⟨hG, _⟩) | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hu
          · exfalso; simp only [List.mem_cons, List.not_mem_nil, or_false] at hws
            rcases hws with rfl | rfl | rfl <;> exact hw (by assumption)
          · exact False.elim (hw (H₁.G.supported hG).1)
          · exact False.elim (hw (h1 ▸ H₁.hbot i))
          · exact False.elim (hw (h1 ▸ H₁.hbot j))
        · intro hu; exact Or.inl (Or.inl ⟨rfl, hu⟩)
      have hxy_ne : x ≠ y := fun h => H₁.G.loopless x (h ▸ hxy)
      have hyz_ne : y ≠ z := fun h => H₁.G.loopless y (h ▸ hyz)
      have hzx_ne : z ≠ x := fun h => H₁.G.loopless z (h ▸ hzx)
      have hw_mem : w ∈ (addEdgeBot6 H2 i j hij).G.verts := by simp [addEdgeBot6, addEdgeGraph, H2, GraphIso.deltaWyeGraph]
      have hs_rev := Equiv6TermStep.wyeDeltaRev (addEdgeBot6 H2 i j hij) w x y z hw_mem hnt_w
        hxy_ne hyz_ne hzx_ne hNw
      let hiso : GraphIso (addEdgeBot6 H₁ i j hij).G
          ((addEdgeBot6 H2 i j hij).G.deleteVertexAndConnect w [x, y, z] (hasExactNeighbors_subset_erase hNw)) :=
        GraphIso.ofSameVerts
          (fun u => by
            dsimp only [addEdgeBot6, addEdgeGraph, H2, GraphIso.deltaWyeGraph, deleteVertexAndConnect]
            rw [List.erase_cons_head])
          (fun {a b} ha hb => by
            have haw : a ≠ w := fun h => hw (h ▸ ha)
            have hbw : b ≠ w := fun h => hw (h ▸ hb)
            dsimp only [addEdgeBot6, addEdgeGraph, H2, GraphIso.deltaWyeGraph, deleteVertexAndConnect]
            constructor
            · rintro (hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · by_cases htri : a ∈ [x, y, z] ∧ b ∈ [x, y, z]
                · exact Or.inr ⟨fun h => H₁.G.loopless a (h ▸ hG), htri.1, htri.2⟩
                · exact Or.inl ⟨haw, hbw, Or.inl (Or.inr (Or.inr ⟨hG, htri⟩))⟩
              · exact Or.inr ⟨fun h => hij (H₁.hbot_inj i j h), hboth.1, hboth.2⟩
              · exact Or.inr ⟨fun h => hij (H₁.hbot_inj i j h.symm), hboth.2, hboth.1⟩
            · rintro (⟨_, _, (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hG, _⟩) | h1 | h2⟩ | ⟨hab, h1, h2⟩)
              · exact False.elim (haw h1)
              · exact False.elim (hbw h1)
              · exact Or.inl hG
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr h2)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
                rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
                · exact False.elim (hab rfl)
                · exact Or.inl hxy
                · exact Or.inl (H₁.G.symm hzx)
                · exact Or.inl (H₁.G.symm hxy)
                · exact False.elim (hab rfl)
                · exact Or.inl hyz
                · exact Or.inl hzx
                · exact Or.inl (H₁.G.symm hyz)
                · exact False.elim (hab rfl))
      exact ReflTransGen.head (Equiv6TermStep.iso hiso (fun _ => rfl) (fun _ => rfl))
        (ReflTransGen.single hs_rev)
    · -- Not both bot i and bot j are in {x, y, z}: deltaWye commutes strictly!
      have hs1 := Equiv6TermStep.deltaWye (addEdgeBot6 H₁ i j hij) w x y z hw hx hy hz
        (Or.inl hxy) (Or.inl hyz) (Or.inl hzx)
      let hiso : GraphIso (GraphIso.deltaWyeGraph (addEdgeBot6 H₁ i j hij).G w x y z hw hx hy hz)
          (addEdgeBot6 H2 i j hij).G :=
        GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {a b} _ _ => by
          dsimp only [addEdgeBot6, addEdgeGraph, H2, GraphIso.deltaWyeGraph]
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
            · exact Or.inr (Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hboth⟩)
            · exact Or.inr (Or.inr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun h => hboth ⟨h.2, h.1⟩⟩))
      exact ReflTransGen.head hs1 (ReflTransGen.single (Equiv6TermStep.iso hiso (fun _ => rfl) (fun _ => rfl)))
  | iso e htop hbot =>
    refine ReflTransGen.single (Equiv6TermStep.iso
      { toFun := e.toFun, invFun := e.invFun, left_inv := e.left_inv, right_inv := e.right_inv,
        map_mem := e.map_mem, inv_mem := e.inv_mem,
        map_adj := fun {a b} ha hb => by
          dsimp only [addEdgeBot6, addEdgeGraph]
          constructor
          · rintro (hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inl ((e.map_adj ha hb).mp hG)
            · exact Or.inr (Or.inl ⟨hbot i, hbot j⟩)
            · exact Or.inr (Or.inr ⟨hbot j, hbot i⟩)
          · rintro (hG | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl ((e.map_adj ha hb).mpr hG)
            · exact Or.inr (Or.inl ⟨e.toFun_inj ha (H₁.hbot i) (h1.trans (hbot i).symm),
                                    e.toFun_inj hb (H₁.hbot j) (h2.trans (hbot j).symm)⟩)
            · exact Or.inr (Or.inr ⟨e.toFun_inj ha (H₁.hbot j) (h1.trans (hbot j).symm),
                                    e.toFun_inj hb (H₁.hbot i) (h2.trans (hbot i).symm)⟩) }
      htop hbot)

private theorem equiv6TermStep_addPendantBot6 {H₁ H₂ : SixTermGraph}
    (hs : Equiv6TermStep H₁ H₂) (idx : Fin 3) :
    Equiv6Term (addPendantBot6 H₁ idx) (addPendantBot6 H₂ idx) := by
  cases hs with
  | isolated _ v hv hnt hN =>
    let w1 := freshNat H₁.G.verts
    have hw1 : w1 ∉ H₁.G.verts := freshNat_not_mem H₁.G.verts
    have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
    have hN' := hasExactNeighbors_addPendant_of_ne6 (H₁.hbot idx) hw1 (hnt.2 idx) hvw1 hN
    have hnt' : IsNonTerm6 (addPendantBot6 H₁ idx) v :=
      ⟨hnt.1, fun l => by dsimp only [addPendantBot6]; split; exact hvw1; exact hnt.2 l⟩
    have hs1 := Equiv6TermStep.isolated (addPendantBot6 H₁ idx) v (List.mem_cons_of_mem w1 hv) hnt' hN'
    let Hdel : SixTermGraph :=
      { G := H₁.G.deleteVertex v, top := H₁.top, bot := H₁.bot,
        htop := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.1 l).symm, H₁.htop l⟩,
        hbot := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.2 l).symm, H₁.hbot l⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let w2 := freshNat Hdel.G.verts
    have hw2 : w2 ∉ Hdel.G.verts := freshNat_not_mem Hdel.G.verts
    have hw1_del : w1 ∉ Hdel.G.verts := fun h => hw1 ((mem_erase_of_nodup_iff' H₁.G.nodup).mp h).2
    let hiso1 : GraphIso ((addPendantBot6 H₁ idx).G.deleteVertex v)
        (addPendantGraph Hdel.G (H₁.bot idx) w1 (Hdel.hbot idx) hw1_del) :=
      GraphIso.ofSameVerts
        (fun x => by
          dsimp only [addPendantBot6, addPendantGraph, deleteVertex, Hdel]
          rw [mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₁.G.nodup⟩),
              List.mem_cons, List.mem_cons, mem_erase_of_nodup_iff' H₁.G.nodup]
          constructor
          · rintro ⟨hxv, rfl | hx⟩; exact Or.inl rfl; exact Or.inr ⟨hxv, hx⟩
          · rintro (rfl | ⟨hxv, hx⟩); exact ⟨hvw1.symm, Or.inl rfl⟩; exact ⟨hxv, Or.inr hx⟩)
        (fun {a b} ha hb => by
          dsimp only [addPendantBot6, addPendantGraph, deleteVertex, Hdel] at ha hb ⊢
          have ha' := (mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₁.G.nodup⟩)).mp ha
          have hb' := (mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₁.G.nodup⟩)).mp hb
          constructor
          · rintro ⟨hav, hbv, hG | h1 | h2⟩
            · exact Or.inl ⟨hav, hbv, hG⟩
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
          · rintro (⟨hav, hbv, hG⟩ | h1 | h2)
            · exact ⟨hav, hbv, Or.inl hG⟩
            · exact ⟨ha'.1, hb'.1, Or.inr (Or.inl h1)⟩
            · exact ⟨ha'.1, hb'.1, Or.inr (Or.inr h2)⟩)
    let hiso2 := iso_addPendant6 (GraphIso.refl Hdel.G) (Hdel.hbot idx) (Hdel.hbot idx) rfl hw1_del hw2
    let hiso := hiso1.trans hiso2
    refine ReflTransGen.head hs1 (ReflTransGen.single (Equiv6TermStep.iso hiso (fun l => ?_) (fun l => ?_)))
    · dsimp only [hiso, hiso1, hiso2, GraphIso.trans, GraphIso.ofSameVerts, iso_addPendant6, GraphIso.refl, id, addPendantBot6]
      have hne : H₁.top l ≠ w1 := fun h => hw1 (h ▸ H₁.htop l)
      simp [hne]
    · dsimp only [hiso, hiso1, hiso2, GraphIso.trans, GraphIso.ofSameVerts, iso_addPendant6, GraphIso.refl, id, addPendantBot6]
      by_cases hl : l = idx
      · subst hl; simp only [↓reduceIte]; rw [if_pos rfl]
      · have hne : H₁.bot l ≠ w1 := fun h => hw1 (h ▸ H₁.hbot l)
        simp [hl, hne]
  | deadEnd _ v x hv hnt hN =>
    let w1 := freshNat H₁.G.verts
    have hw1 : w1 ∉ H₁.G.verts := freshNat_not_mem H₁.G.verts
    have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
    have hN' := hasExactNeighbors_addPendant_of_ne6 (H₁.hbot idx) hw1 (hnt.2 idx) hvw1 hN
    have hnt' : IsNonTerm6 (addPendantBot6 H₁ idx) v :=
      ⟨hnt.1, fun l => by dsimp only [addPendantBot6]; split; exact hvw1; exact hnt.2 l⟩
    have hs1 := Equiv6TermStep.deadEnd (addPendantBot6 H₁ idx) v x (List.mem_cons_of_mem w1 hv) hnt' hN'
    let Hdel : SixTermGraph :=
      { G := H₁.G.deleteVertex v, top := H₁.top, bot := H₁.bot,
        htop := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.1 l).symm, H₁.htop l⟩,
        hbot := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.2 l).symm, H₁.hbot l⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let w2 := freshNat Hdel.G.verts
    have hw2 : w2 ∉ Hdel.G.verts := freshNat_not_mem Hdel.G.verts
    have hw1_del : w1 ∉ Hdel.G.verts := fun h => hw1 ((mem_erase_of_nodup_iff' H₁.G.nodup).mp h).2
    let hiso1 : GraphIso ((addPendantBot6 H₁ idx).G.deleteVertex v)
        (addPendantGraph Hdel.G (H₁.bot idx) w1 (Hdel.hbot idx) hw1_del) :=
      GraphIso.ofSameVerts
        (fun x => by
          dsimp only [addPendantBot6, addPendantGraph, deleteVertex, Hdel]
          rw [mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₁.G.nodup⟩),
              List.mem_cons, List.mem_cons, mem_erase_of_nodup_iff' H₁.G.nodup]
          constructor
          · rintro ⟨hxv, rfl | hx⟩; exact Or.inl rfl; exact Or.inr ⟨hxv, hx⟩
          · rintro (rfl | ⟨hxv, hx⟩); exact ⟨hvw1.symm, Or.inl rfl⟩; exact ⟨hxv, Or.inr hx⟩)
        (fun {a b} ha hb => by
          dsimp only [addPendantBot6, addPendantGraph, deleteVertex, Hdel] at ha hb ⊢
          have ha' := (mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₁.G.nodup⟩)).mp ha
          have hb' := (mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₁.G.nodup⟩)).mp hb
          constructor
          · rintro ⟨hav, hbv, hG | h1 | h2⟩
            · exact Or.inl ⟨hav, hbv, hG⟩
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
          · rintro (⟨hav, hbv, hG⟩ | h1 | h2)
            · exact ⟨hav, hbv, Or.inl hG⟩
            · exact ⟨ha'.1, hb'.1, Or.inr (Or.inl h1)⟩
            · exact ⟨ha'.1, hb'.1, Or.inr (Or.inr h2)⟩)
    let hiso2 := iso_addPendant6 (GraphIso.refl Hdel.G) (Hdel.hbot idx) (Hdel.hbot idx) rfl hw1_del hw2
    let hiso := hiso1.trans hiso2
    refine ReflTransGen.head hs1 (ReflTransGen.single (Equiv6TermStep.iso hiso (fun l => ?_) (fun l => ?_)))
    · dsimp only [hiso, hiso1, hiso2, GraphIso.trans, GraphIso.ofSameVerts, iso_addPendant6, GraphIso.refl, id, addPendantBot6]
      have hne : H₁.top l ≠ w1 := fun h => hw1 (h ▸ H₁.htop l)
      simp [hne]
    · dsimp only [hiso, hiso1, hiso2, GraphIso.trans, GraphIso.ofSameVerts, iso_addPendant6, GraphIso.refl, id, addPendantBot6]
      by_cases hl : l = idx
      · subst hl; simp only [↓reduceIte]; rw [if_pos rfl]
      · have hne : H₁.bot l ≠ w1 := fun h => hw1 (h ▸ H₁.hbot l)
        simp [hl, hne]
  | series _ v x y hv hnt hxy hN =>
    let w1 := freshNat H₁.G.verts
    have hw1 : w1 ∉ H₁.G.verts := freshNat_not_mem H₁.G.verts
    have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
    have hN' := hasExactNeighbors_addPendant_of_ne6 (H₁.hbot idx) hw1 (hnt.2 idx) hvw1 hN
    have hnt' : IsNonTerm6 (addPendantBot6 H₁ idx) v :=
      ⟨hnt.1, fun l => by dsimp only [addPendantBot6]; split; exact hvw1; exact hnt.2 l⟩
    have hs1 := Equiv6TermStep.series (addPendantBot6 H₁ idx) v x y (List.mem_cons_of_mem w1 hv) hnt' hxy hN'
    let Hdel : SixTermGraph :=
      { G := H₁.G.deleteVertexAndConnect v [x, y] (hasExactNeighbors_subset_erase hN),
        top := H₁.top, bot := H₁.bot,
        htop := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.1 l).symm, H₁.htop l⟩,
        hbot := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.2 l).symm, H₁.hbot l⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let w2 := freshNat Hdel.G.verts
    have hw2 : w2 ∉ Hdel.G.verts := freshNat_not_mem Hdel.G.verts
    have hw1_del : w1 ∉ Hdel.G.verts := fun h => hw1 ((mem_erase_of_nodup_iff' H₁.G.nodup).mp h).2
    let hiso1 : GraphIso ((addPendantBot6 H₁ idx).G.deleteVertexAndConnect v [x, y] (hasExactNeighbors_subset_erase hN'))
        (addPendantGraph Hdel.G (H₁.bot idx) w1 (Hdel.hbot idx) hw1_del) :=
      GraphIso.ofSameVerts
        (fun u => by
          dsimp only [addPendantBot6, addPendantGraph, deleteVertexAndConnect, Hdel]
          rw [mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₁.G.nodup⟩),
              List.mem_cons, List.mem_cons, mem_erase_of_nodup_iff' H₁.G.nodup]
          constructor
          · rintro ⟨huv, rfl | hu⟩; exact Or.inl rfl; exact Or.inr ⟨huv, hu⟩
          · rintro (rfl | ⟨huv, hu⟩); exact ⟨hvw1.symm, Or.inl rfl⟩; exact ⟨huv, Or.inr hu⟩)
        (fun {a b} ha hb => by
          dsimp only [addPendantBot6, addPendantGraph, deleteVertexAndConnect, Hdel] at ha hb ⊢
          have ha' := (mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₁.G.nodup⟩)).mp ha
          have hb' := (mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₁.G.nodup⟩)).mp hb
          constructor
          · rintro (⟨hav, hbv, hG | h1 | h2⟩ | hc)
            · exact Or.inl (Or.inl ⟨hav, hbv, hG⟩)
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
            · exact Or.inl (Or.inr hc)
          · rintro ((⟨hav, hbv, hG⟩ | hc) | h1 | h2)
            · exact Or.inl ⟨hav, hbv, Or.inl hG⟩
            · exact Or.inr hc
            · exact Or.inl ⟨ha'.1, hb'.1, Or.inr (Or.inl h1)⟩
            · exact Or.inl ⟨ha'.1, hb'.1, Or.inr (Or.inr h2)⟩)
    let hiso2 := iso_addPendant6 (GraphIso.refl Hdel.G) (Hdel.hbot idx) (Hdel.hbot idx) rfl hw1_del hw2
    let hiso := hiso1.trans hiso2
    refine ReflTransGen.head hs1 (ReflTransGen.single (Equiv6TermStep.iso hiso (fun l => ?_) (fun l => ?_)))
    · dsimp only [hiso, hiso1, hiso2, GraphIso.trans, GraphIso.ofSameVerts, iso_addPendant6, GraphIso.refl, id, addPendantBot6]
      have hne : H₁.top l ≠ w1 := fun h => hw1 (h ▸ H₁.htop l)
      simp [hne]
    · dsimp only [hiso, hiso1, hiso2, GraphIso.trans, GraphIso.ofSameVerts, iso_addPendant6, GraphIso.refl, id, addPendantBot6]
      by_cases hl : l = idx
      · subst hl; simp only [↓reduceIte]; rw [if_pos rfl]
      · have hne : H₁.bot l ≠ w1 := fun h => hw1 (h ▸ H₁.hbot l)
        simp [hl, hne]
  | wyeDelta _ v x y z hv hnt hxy hyz hzx hN =>
    let w1 := freshNat H₁.G.verts
    have hw1 : w1 ∉ H₁.G.verts := freshNat_not_mem H₁.G.verts
    have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
    have hN' := hasExactNeighbors_addPendant_of_ne6 (H₁.hbot idx) hw1 (hnt.2 idx) hvw1 hN
    have hnt' : IsNonTerm6 (addPendantBot6 H₁ idx) v :=
      ⟨hnt.1, fun l => by dsimp only [addPendantBot6]; split; exact hvw1; exact hnt.2 l⟩
    have hs1 := Equiv6TermStep.wyeDelta (addPendantBot6 H₁ idx) v x y z (List.mem_cons_of_mem w1 hv) hnt' hxy hyz hzx hN'
    let Hdel : SixTermGraph :=
      { G := H₁.G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN),
        top := H₁.top, bot := H₁.bot,
        htop := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.1 l).symm, H₁.htop l⟩,
        hbot := fun l => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.2 l).symm, H₁.hbot l⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let w2 := freshNat Hdel.G.verts
    have hw2 : w2 ∉ Hdel.G.verts := freshNat_not_mem Hdel.G.verts
    have hw1_del : w1 ∉ Hdel.G.verts := fun h => hw1 ((mem_erase_of_nodup_iff' H₁.G.nodup).mp h).2
    let hiso1 : GraphIso ((addPendantBot6 H₁ idx).G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN'))
        (addPendantGraph Hdel.G (H₁.bot idx) w1 (Hdel.hbot idx) hw1_del) :=
      GraphIso.ofSameVerts
        (fun u => by
          dsimp only [addPendantBot6, addPendantGraph, deleteVertexAndConnect, Hdel]
          rw [mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₁.G.nodup⟩),
              List.mem_cons, List.mem_cons, mem_erase_of_nodup_iff' H₁.G.nodup]
          constructor
          · rintro ⟨huv, rfl | hu⟩; exact Or.inl rfl; exact Or.inr ⟨huv, hu⟩
          · rintro (rfl | ⟨huv, hu⟩); exact ⟨hvw1.symm, Or.inl rfl⟩; exact ⟨huv, Or.inr hu⟩)
        (fun {a b} ha hb => by
          dsimp only [addPendantBot6, addPendantGraph, deleteVertexAndConnect, Hdel] at ha hb ⊢
          have ha' := (mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₁.G.nodup⟩)).mp ha
          have hb' := (mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₁.G.nodup⟩)).mp hb
          constructor
          · rintro (⟨hav, hbv, hG | h1 | h2⟩ | hc)
            · exact Or.inl (Or.inl ⟨hav, hbv, hG⟩)
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
            · exact Or.inl (Or.inr hc)
          · rintro ((⟨hav, hbv, hG⟩ | hc) | h1 | h2)
            · exact Or.inl ⟨hav, hbv, Or.inl hG⟩
            · exact Or.inr hc
            · exact Or.inl ⟨ha'.1, hb'.1, Or.inr (Or.inl h1)⟩
            · exact Or.inl ⟨ha'.1, hb'.1, Or.inr (Or.inr h2)⟩)
    let hiso2 := iso_addPendant6 (GraphIso.refl Hdel.G) (Hdel.hbot idx) (Hdel.hbot idx) rfl hw1_del hw2
    let hiso := hiso1.trans hiso2
    refine ReflTransGen.head hs1 (ReflTransGen.single (Equiv6TermStep.iso hiso (fun l => ?_) (fun l => ?_)))
    · dsimp only [hiso, hiso1, hiso2, GraphIso.trans, GraphIso.ofSameVerts, iso_addPendant6, GraphIso.refl, id, addPendantBot6]
      have hne : H₁.top l ≠ w1 := fun h => hw1 (h ▸ H₁.htop l)
      simp [hne]
    · dsimp only [hiso, hiso1, hiso2, GraphIso.trans, GraphIso.ofSameVerts, iso_addPendant6, GraphIso.refl, id, addPendantBot6]
      by_cases hl : l = idx
      · subst hl; simp only [↓reduceIte]; rw [if_pos rfl]
      · have hne : H₁.bot l ≠ w1 := fun h => hw1 (h ▸ H₁.hbot l)
        simp [hl, hne]
  | wyeDeltaRev _ v x y z hv hnt hxy hyz hzx hN =>
    let w1 := freshNat H₂.G.verts
    have hw1 : w1 ∉ H₂.G.verts := freshNat_not_mem H₂.G.verts
    have hvw1 : v ≠ w1 := fun h => hw1 (h ▸ hv)
    have hN' := hasExactNeighbors_addPendant_of_ne6 (H₂.hbot idx) hw1 (hnt.2 idx) hvw1 hN
    have hnt' : IsNonTerm6 (addPendantBot6 H₂ idx) v :=
      ⟨hnt.1, fun l => by dsimp only [addPendantBot6]; split; exact hvw1; exact hnt.2 l⟩
    have hs1 := Equiv6TermStep.wyeDeltaRev (addPendantBot6 H₂ idx) v x y z (List.mem_cons_of_mem w1 hv) hnt' hxy hyz hzx hN'
    let Hdel : SixTermGraph :=
      { G := H₂.G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN),
        top := H₂.top, bot := H₂.bot,
        htop := fun l => (mem_erase_of_nodup_iff' H₂.G.nodup).mpr ⟨(hnt.1 l).symm, H₂.htop l⟩,
        hbot := fun l => (mem_erase_of_nodup_iff' H₂.G.nodup).mpr ⟨(hnt.2 l).symm, H₂.hbot l⟩,
        htop_inj := H₂.htop_inj, hbot_inj := H₂.hbot_inj }
    let w2 := freshNat Hdel.G.verts
    have hw2 : w2 ∉ Hdel.G.verts := freshNat_not_mem Hdel.G.verts
    have hw1_del : w1 ∉ Hdel.G.verts := fun h => hw1 ((mem_erase_of_nodup_iff' H₂.G.nodup).mp h).2
    let hiso1 : GraphIso ((addPendantBot6 H₂ idx).G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN'))
        (addPendantGraph Hdel.G (H₂.bot idx) w1 (Hdel.hbot idx) hw1_del) :=
      GraphIso.ofSameVerts
        (fun u => by
          dsimp only [addPendantBot6, addPendantGraph, deleteVertexAndConnect, Hdel]
          rw [mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₂.G.nodup⟩),
              List.mem_cons, List.mem_cons, mem_erase_of_nodup_iff' H₂.G.nodup]
          constructor
          · rintro ⟨huv, rfl | hu⟩; exact Or.inl rfl; exact Or.inr ⟨huv, hu⟩
          · rintro (rfl | ⟨huv, hu⟩); exact ⟨hvw1.symm, Or.inl rfl⟩; exact ⟨huv, Or.inr hu⟩)
        (fun {a b} ha hb => by
          dsimp only [addPendantBot6, addPendantGraph, deleteVertexAndConnect, Hdel] at ha hb ⊢
          have ha' := (mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₂.G.nodup⟩)).mp ha
          have hb' := (mem_erase_of_nodup_iff' (List.nodup_cons.mpr ⟨hw1, H₂.G.nodup⟩)).mp hb
          constructor
          · rintro (⟨hav, hbv, hG | h1 | h2⟩ | hc)
            · exact Or.inl (Or.inl ⟨hav, hbv, hG⟩)
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
            · exact Or.inl (Or.inr hc)
          · rintro ((⟨hav, hbv, hG⟩ | hc) | h1 | h2)
            · exact Or.inl ⟨hav, hbv, Or.inl hG⟩
            · exact Or.inr hc
            · exact Or.inl ⟨ha'.1, hb'.1, Or.inr (Or.inl h1)⟩
            · exact Or.inl ⟨ha'.1, hb'.1, Or.inr (Or.inr h2)⟩)
    let hiso2 := iso_addPendant6 (GraphIso.refl Hdel.G) (Hdel.hbot idx) (Hdel.hbot idx) rfl hw1_del hw2
    let hiso : GraphIso (addPendantBot6 Hdel idx).G ((addPendantBot6 H₂ idx).G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN')) := (hiso1.trans hiso2).symm
    refine ReflTransGen.head (Equiv6TermStep.iso hiso (fun l => ?_) (fun l => ?_)) (ReflTransGen.single hs1)
    · dsimp only [hiso, hiso1, hiso2, GraphIso.symm, GraphIso.trans, GraphIso.ofSameVerts, iso_addPendant6, GraphIso.refl, id, addPendantBot6]
      have hne : H₂.top l ≠ w2 := fun h => hw2 (h ▸ Hdel.htop l)
      rw [if_neg hne]
    · dsimp only [hiso, hiso1, hiso2, GraphIso.symm, GraphIso.trans, GraphIso.ofSameVerts, iso_addPendant6, GraphIso.refl, id, addPendantBot6]
      by_cases hl : l = idx
      · subst hl; simp only [↓reduceIte]; rw [if_pos rfl]
      · have hne : H₂.bot l ≠ w2 := fun h => hw2 (h ▸ Hdel.hbot l)
        simp [hl, hne]
  | deltaWye _ w x y z hw hx hy hz hxy hyz hzx =>
    let w1 := freshNat H₁.G.verts
    have hw1 : w1 ∉ H₁.G.verts := freshNat_not_mem H₁.G.verts
    let H1 := addPendantBot6 H₁ idx
    let w' := freshNat H1.G.verts
    have hw' : w' ∉ H1.G.verts := freshNat_not_mem H1.G.verts
    have hs1 := Equiv6TermStep.deltaWye H1 w' x y z hw'
      (List.mem_cons_of_mem w1 hx) (List.mem_cons_of_mem w1 hy) (List.mem_cons_of_mem w1 hz)
      (Or.inl hxy) (Or.inl hyz) (Or.inl hzx)
    let H2 : SixTermGraph :=
      { G := GraphIso.deltaWyeGraph H₁.G w x y z hw hx hy hz,
        top := H₁.top, bot := H₁.bot,
        htop := fun l => List.mem_cons_of_mem w (H₁.htop l),
        hbot := fun l => List.mem_cons_of_mem w (H₁.hbot l),
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let w2 := freshNat H2.G.verts
    have hw2 : w2 ∉ H2.G.verts := freshNat_not_mem H2.G.verts
    have hw'_ne_w1 : w' ≠ w1 := fun h => hw' (h ▸ List.mem_cons_self)
    have hw2_ne_w : w2 ≠ w := fun h => hw2 (h ▸ List.mem_cons_self)
    let hmap_iso : GraphIso (GraphIso.deltaWyeGraph H1.G w' x y z hw'
        (List.mem_cons_of_mem w1 hx) (List.mem_cons_of_mem w1 hy) (List.mem_cons_of_mem w1 hz))
        (addPendantBot6 H2 idx).G :=
      { toFun := fun u => if u = w' then w else if u = w1 then w2 else u
        invFun := fun u => if u = w then w' else if u = w2 then w1 else u
        left_inv := fun {u} hu => by
          dsimp only [GraphIso.deltaWyeGraph, H1, addPendantBot6, addPendantGraph] at hu
          rcases List.mem_cons.mp hu with rfl | hu1
          · simp
          · rcases List.mem_cons.mp hu1 with rfl | huH
            · rw [if_neg hw'_ne_w1.symm, if_pos rfl, if_neg hw2_ne_w, if_pos rfl]
            · have h1 : u ≠ w' := fun h => hw' (h ▸ List.mem_cons_of_mem w1 huH)
              have h2 : u ≠ w1 := fun h => hw1 (h ▸ huH)
              have h3 : u ≠ w := fun h => hw (h ▸ huH)
              have h4 : u ≠ w2 := fun h => hw2 (h ▸ List.mem_cons_of_mem w huH)
              simp [h1, h2, h3, h4]
        right_inv := fun {u} hu => by
          dsimp only [addPendantBot6, addPendantGraph, H2, GraphIso.deltaWyeGraph] at hu
          rcases List.mem_cons.mp hu with rfl | hu1
          · have h1 : freshNat (w :: H₁.G.verts) ≠ w := hw2_ne_w
            have h2 : freshNat (w :: H₁.G.verts) = w2 := rfl
            rw [if_neg h1, if_pos h2, if_neg hw'_ne_w1.symm, if_pos rfl]; rfl
          · rcases List.mem_cons.mp hu1 with rfl | huH
            · simp
            · have h1 : u ≠ w := fun h => hw (h ▸ huH)
              have h2 : u ≠ w2 := fun h => hw2 (h ▸ List.mem_cons_of_mem w huH)
              have h3 : u ≠ w' := fun h => hw' (h ▸ List.mem_cons_of_mem w1 huH)
              have h4 : u ≠ w1 := fun h => hw1 (h ▸ huH)
              simp [h1, h2, h3, h4]
        map_mem := fun {u} hu => by
          dsimp only [GraphIso.deltaWyeGraph, H1, addPendantBot6, addPendantGraph, H2] at hu ⊢
          rcases List.mem_cons.mp hu with rfl | hu1
          · simp
          · rcases List.mem_cons.mp hu1 with rfl | huH
            · rw [if_neg hw'_ne_w1.symm, if_pos rfl]; exact List.mem_cons_self
            · have h1 : u ≠ w' := fun h => hw' (h ▸ List.mem_cons_of_mem w1 huH)
              have h2 : u ≠ w1 := fun h => hw1 (h ▸ huH)
              simp [h1, h2]; exact Or.inr (Or.inr huH)
        inv_mem := fun {u} hu => by
          dsimp only [GraphIso.deltaWyeGraph, H1, addPendantBot6, addPendantGraph, H2] at hu ⊢
          rcases List.mem_cons.mp hu with rfl | hu1
          · change (if w2 = w then w' else if w2 = w2 then w1 else w2) ∈ _; rw [if_neg hw2_ne_w, if_pos rfl]; exact List.mem_cons_of_mem w' List.mem_cons_self
          · rcases List.mem_cons.mp hu1 with rfl | huH
            · simp
            · have h1 : u ≠ w := fun h => hw (h ▸ huH)
              have h2 : u ≠ w2 := fun h => hw2 (h ▸ List.mem_cons_of_mem w huH)
              simp [h1, h2]; exact Or.inr (Or.inr huH)
        map_adj := fun {a b} ha hb => by
          have hw1_not_tri : w1 ∉ [x, y, z] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro (h | h | h)
            · exact hw1 (h ▸ hx)
            · exact hw1 (h ▸ hy)
            · exact hw1 (h ▸ hz)
          have hw2_not_tri : w2 ∉ [x, y, z] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro (h | h | h)
            · exact hw2 (h ▸ List.mem_cons_of_mem w hx)
            · exact hw2 (h ▸ List.mem_cons_of_mem w hy)
            · exact hw2 (h ▸ List.mem_cons_of_mem w hz)
          have hw_not_tri : w ∉ [x, y, z] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro (h | h | h)
            · exact hw (h ▸ hx)
            · exact hw (h ▸ hy)
            · exact hw (h ▸ hz)
          have hbot_ne_w' : H₁.bot idx ≠ w' := fun h => hw' (h ▸ List.mem_cons_of_mem w1 (H₁.hbot idx))
          have hbot_ne_w1 : H₁.bot idx ≠ w1 := fun h => hw1 (h ▸ H₁.hbot idx)
          have hbot_ne_w : H₁.bot idx ≠ w := fun h => hw (h ▸ H₁.hbot idx)
          have hbot_ne_w2 : H₁.bot idx ≠ w2 := fun h => hw2 (h ▸ List.mem_cons_of_mem w (H₁.hbot idx))
          dsimp only [GraphIso.deltaWyeGraph, H1, addPendantBot6, addPendantGraph, H2] at ha hb ⊢
          rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
          · rw [if_pos rfl]
            constructor
            · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨hG | ⟨h1, _⟩ | ⟨h1, _⟩, _⟩)
              · exact False.elim (hw' (List.mem_cons_of_mem w1 (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with h | h | h
                  · exact h ▸ hx
                  · exact h ▸ hy
                  · exact h ▸ hz)))
              · exact False.elim (hw' (List.mem_cons_of_mem w1 (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with h | h | h
                  · exact h ▸ hx
                  · exact h ▸ hy
                  · exact h ▸ hz)))
              · exact False.elim (hw' (List.mem_cons_of_mem w1 (H₁.G.supported hG).1))
              · exact False.elim (hbot_ne_w' h1.symm)
              · exact False.elim (hw'_ne_w1 h1)
            · rintro ((⟨_, h⟩ | ⟨_, h⟩ | ⟨hG, _⟩) | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact False.elim (hw_not_tri h)
              · exact False.elim (hw_not_tri h)
              · exact False.elim (hw (H₁.G.supported hG).1)
              · exact False.elim (hbot_ne_w h1.symm)
              · exact False.elim (hw2_ne_w h1.symm)
          · rcases List.mem_cons.mp hb1 with rfl | hbH
            · rw [if_pos rfl, if_neg hw'_ne_w1.symm, if_pos rfl]
              constructor
              · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨hG | ⟨h1, _⟩ | ⟨h1, _⟩, _⟩)
                · exact False.elim (hw1_not_tri h)
                · exact False.elim (hw'_ne_w1 h.symm)
                · exact False.elim (hw' (List.mem_cons_of_mem w1 (H₁.G.supported hG).1))
                · exact False.elim (hbot_ne_w' h1.symm)
                · exact False.elim (hw'_ne_w1 h1)
              · rintro ((⟨_, h⟩ | ⟨h, _⟩ | ⟨hG, _⟩) | ⟨h1, _⟩ | ⟨h1, _⟩)
                · exact False.elim (hw2_not_tri h)
                · exact False.elim (hw2_ne_w h)
                · exact False.elim (hw (H₁.G.supported hG).1)
                · exact False.elim (hbot_ne_w h1.symm)
                · exact False.elim (hw2_ne_w h1.symm)
            · have hb_nw' : b ≠ w' := fun h => hw' (h ▸ List.mem_cons_of_mem w1 hbH)
              have hb_nw1 : b ≠ w1 := fun h => hw1 (h ▸ hbH)
              have hb_nw : b ≠ w := fun h => hw (h ▸ hbH)
              have hb_nw2 : b ≠ w2 := fun h => hw2 (h ▸ List.mem_cons_of_mem w hbH)
              rw [if_pos rfl, if_neg hb_nw', if_neg hb_nw1]
              constructor
              · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨hG | ⟨_, h2⟩ | ⟨h1, _⟩, _⟩)
                · exact Or.inl (Or.inl ⟨rfl, h⟩)
                · exact False.elim (hb_nw' h)
                · exact False.elim (hw' (List.mem_cons_of_mem w1 (H₁.G.supported hG).1))
                · exact False.elim (hb_nw1 h2)
                · exact False.elim (hw'_ne_w1 h1)
              · rintro ((⟨_, h⟩ | ⟨h, _⟩ | ⟨hG, _⟩) | ⟨h1, _⟩ | ⟨h1, _⟩)
                · exact Or.inl ⟨rfl, h⟩
                · exact False.elim (hb_nw h)
                · exact False.elim (hw (H₁.G.supported hG).1)
                · exact False.elim (hbot_ne_w h1.symm)
                · exact False.elim (hw2_ne_w h1.symm)
          · rcases List.mem_cons.mp ha1 with rfl | haH
            · rw [if_neg hw'_ne_w1.symm, if_pos rfl, if_pos rfl]
              constructor
              · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨hG | ⟨_, h2⟩ | ⟨_, h2⟩, _⟩)
                · exact False.elim (hw'_ne_w1 h.symm)
                · exact False.elim (hw1_not_tri h)
                · exact False.elim (hw1 (H₁.G.supported hG).1)
                · exact False.elim (hw'_ne_w1 h2)
                · exact False.elim (hbot_ne_w' h2.symm)
              · rintro ((⟨h, _⟩ | ⟨_, h⟩ | ⟨hG, _⟩) | ⟨_, h2⟩ | ⟨_, h2⟩)
                · exact False.elim (hw2_ne_w h)
                · exact False.elim (hw2_not_tri h)
                · exact False.elim (hw (H₁.G.supported hG).2)
                · exact False.elim (hw2_ne_w h2.symm)
                · exact False.elim (hbot_ne_w h2.symm)
            · have ha_nw' : a ≠ w' := fun h => hw' (h ▸ List.mem_cons_of_mem w1 haH)
              have ha_nw1 : a ≠ w1 := fun h => hw1 (h ▸ haH)
              have ha_nw : a ≠ w := fun h => hw (h ▸ haH)
              have ha_nw2 : a ≠ w2 := fun h => hw2 (h ▸ List.mem_cons_of_mem w haH)
              rw [if_neg ha_nw', if_neg ha_nw1, if_pos rfl]
              constructor
              · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨hG | ⟨_, h2⟩ | ⟨h1, _⟩, _⟩)
                · exact False.elim (ha_nw' h)
                · exact Or.inl (Or.inr (Or.inl ⟨rfl, h⟩))
                · exact False.elim (hw' (List.mem_cons_of_mem w1 (H₁.G.supported hG).2))
                · exact False.elim (hw'_ne_w1 h2)
                · exact False.elim (ha_nw1 h1)
              · rintro ((⟨h, _⟩ | ⟨_, h⟩ | ⟨hG, _⟩) | ⟨_, h2⟩ | ⟨_, h2⟩)
                · exact False.elim (ha_nw h)
                · exact Or.inr (Or.inl ⟨rfl, h⟩)
                · exact False.elim (hw (H₁.G.supported hG).2)
                · exact False.elim (hw2_ne_w h2.symm)
                · exact False.elim (hbot_ne_w h2.symm)
          · rcases List.mem_cons.mp ha1 with rfl | haH <;> rcases List.mem_cons.mp hb1 with rfl | hbH
            · rw [if_neg hw'_ne_w1.symm, if_pos rfl]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨hG | ⟨h1, _⟩ | ⟨_, h2⟩, _⟩)
                · exact False.elim (hw'_ne_w1 h.symm)
                · exact False.elim (hw'_ne_w1 h.symm)
                · exact False.elim (hw1 (H₁.G.supported hG).1)
                · exact False.elim (hbot_ne_w1 h1.symm)
                · exact False.elim (hbot_ne_w1 h2.symm)
              · rintro ((⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, _⟩) | ⟨h1, _⟩ | ⟨_, h2⟩)
                · exact False.elim (hw2_ne_w h)
                · exact False.elim (hw2_ne_w h)
                · exact False.elim (hw2 (List.mem_cons_of_mem w (H₁.G.supported hG).1))
                · exact False.elim (hbot_ne_w2 h1.symm)
                · exact False.elim (hbot_ne_w2 h2.symm)
            · have hb_nw' : b ≠ w' := fun h => hw' (h ▸ List.mem_cons_of_mem w1 hbH)
              have hb_nw1 : b ≠ w1 := fun h => hw1 (h ▸ hbH)
              have hb_nw : b ≠ w := fun h => hw (h ▸ hbH)
              have hb_nw2 : b ≠ w2 := fun h => hw2 (h ▸ List.mem_cons_of_mem w hbH)
              rw [if_neg hw'_ne_w1.symm, if_pos rfl, if_neg hb_nw', if_neg hb_nw1]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨hG | ⟨_, h2⟩ | ⟨_, h2⟩, _⟩)
                · exact False.elim (hw'_ne_w1 h.symm)
                · exact False.elim (hb_nw' h)
                · exact False.elim (hw1 (H₁.G.supported hG).1)
                · exact False.elim (hb_nw1 h2)
                · exact Or.inr (Or.inr ⟨rfl, h2⟩)
              · rintro ((⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, _⟩) | ⟨_, h2⟩ | ⟨_, h2⟩)
                · exact False.elim (hw2_ne_w h)
                · exact False.elim (hb_nw h)
                · exact False.elim (hw2 (List.mem_cons_of_mem w (H₁.G.supported hG).1))
                · exact False.elim (hb_nw2 h2)
                · exact Or.inr (Or.inr ⟨Or.inr (Or.inr ⟨rfl, h2⟩), fun h => hw1_not_tri h.1⟩)
            · have ha_nw' : a ≠ w' := fun h => hw' (h ▸ List.mem_cons_of_mem w1 haH)
              have ha_nw1 : a ≠ w1 := fun h => hw1 (h ▸ haH)
              have ha_nw : a ≠ w := fun h => hw (h ▸ haH)
              have ha_nw2 : a ≠ w2 := fun h => hw2 (h ▸ List.mem_cons_of_mem w haH)
              rw [if_neg ha_nw', if_neg ha_nw1, if_neg hw'_ne_w1.symm, if_pos rfl]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨hG | ⟨h1, _⟩ | ⟨h1, _⟩, _⟩)
                · exact False.elim (ha_nw' h)
                · exact False.elim (hw'_ne_w1 h.symm)
                · exact False.elim (hw1 (H₁.G.supported hG).2)
                · exact Or.inr (Or.inl ⟨h1, rfl⟩)
                · exact False.elim (ha_nw1 h1)
              · rintro ((⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, _⟩) | ⟨h1, _⟩ | ⟨h1, _⟩)
                · exact False.elim (ha_nw h)
                · exact False.elim (hw2_ne_w h)
                · exact False.elim (hw2 (List.mem_cons_of_mem w (H₁.G.supported hG).2))
                · exact Or.inr (Or.inr ⟨Or.inr (Or.inl ⟨h1, rfl⟩), fun h => hw1_not_tri h.2⟩)
                · exact False.elim (ha_nw2 h1)
            · have ha_nw' : a ≠ w' := fun h => hw' (h ▸ List.mem_cons_of_mem w1 haH)
              have ha_nw1 : a ≠ w1 := fun h => hw1 (h ▸ haH)
              have ha_nw : a ≠ w := fun h => hw (h ▸ haH)
              have ha_nw2 : a ≠ w2 := fun h => hw2 (h ▸ List.mem_cons_of_mem w haH)
              have hb_nw' : b ≠ w' := fun h => hw' (h ▸ List.mem_cons_of_mem w1 hbH)
              have hb_nw1 : b ≠ w1 := fun h => hw1 (h ▸ hbH)
              have hb_nw : b ≠ w := fun h => hw (h ▸ hbH)
              have hb_nw2 : b ≠ w2 := fun h => hw2 (h ▸ List.mem_cons_of_mem w hbH)
              rw [if_neg ha_nw', if_neg ha_nw1, if_neg hb_nw', if_neg hb_nw1]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨hG | ⟨_, h2⟩ | ⟨h1, _⟩, hnt⟩)
                · exact False.elim (ha_nw' h)
                · exact False.elim (hb_nw' h)
                · exact Or.inl (Or.inr (Or.inr ⟨hG, hnt⟩))
                · exact False.elim (hb_nw1 h2)
                · exact False.elim (ha_nw1 h1)
              · rintro ((⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, hnt⟩) | ⟨_, h2⟩ | ⟨h1, _⟩)
                · exact False.elim (ha_nw h)
                · exact False.elim (hb_nw h)
                · exact Or.inr (Or.inr ⟨Or.inl hG, hnt⟩)
                · exact False.elim (hb_nw2 h2)
                · exact False.elim (ha_nw2 h1) }
    refine ReflTransGen.head hs1 (ReflTransGen.single (Equiv6TermStep.iso hmap_iso (fun l => ?_) (fun l => ?_)))
    · dsimp only [hmap_iso, H1, addPendantBot6, H2]
      have h1 : H₁.top l ≠ w' := fun h => hw' (h ▸ List.mem_cons_of_mem w1 (H₁.htop l))
      have h2 : H₁.top l ≠ w1 := fun h => hw1 (h ▸ H₁.htop l)
      rw [if_neg h1, if_neg h2]
    · dsimp only [hmap_iso, H1, addPendantBot6, H2]
      by_cases hl : l = idx
      · subst hl; simp only [↓reduceIte]; rw [if_neg hw'_ne_w1.symm, if_pos rfl]
      · have h1 : H₁.bot l ≠ w' := fun h => hw' (h ▸ List.mem_cons_of_mem w1 (H₁.hbot l))
        have h2 : H₁.bot l ≠ w1 := fun h => hw1 (h ▸ H₁.hbot l)
        simp only [hl, ↓reduceIte]; rw [if_neg h1, if_neg h2]
  | iso e htop hbot =>
    have hw1 : freshNat H₁.G.verts ∉ H₁.G.verts := freshNat_not_mem H₁.G.verts
    have hw2 : freshNat H₂.G.verts ∉ H₂.G.verts := freshNat_not_mem H₂.G.verts
    refine ReflTransGen.single (Equiv6TermStep.iso
      (iso_addPendant6 e (H₁.hbot idx) (H₂.hbot idx) (hbot idx) hw1 hw2)
      (fun l => by
        dsimp only [iso_addPendant6, addPendantBot6]
        have hne : H₁.top l ≠ freshNat H₁.G.verts := fun h => hw1 (h ▸ H₁.htop l)
        simp [hne, htop l])
      (fun l => by
        dsimp only [iso_addPendant6, addPendantBot6]
        by_cases hl : l = idx
        · subst hl; simp
        · have hne : H₁.bot l ≠ freshNat H₁.G.verts := fun h => hw1 (h ▸ H₁.hbot l)
          simp [hl, hne, hbot l]))

/-- `Equiv6Term` is a congruence for every elementary slice operation `op : Op6`. -/
theorem equiv6Term_applyOp6 {H₁ H₂ : SixTermGraph} (heq : Equiv6Term H₁ H₂) (op : Op6) :
    Equiv6Term (applyOp6 H₁ op) (applyOp6 H₂ op) := by
  induction heq with
  | refl => exact .refl
  | head hs _ ih =>
    cases op with
    | whiteAB => exact (equiv6TermStep_addEdgeBot6 hs ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)).trans ih
    | whiteBC => exact (equiv6TermStep_addEdgeBot6 hs ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)).trans ih
    | whiteCA => exact (equiv6TermStep_addEdgeBot6 hs ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)).trans ih
    | blackA  => exact (equiv6TermStep_addPendantBot6 hs ⟨0, by decide⟩).trans ih
    | blackB  => exact (equiv6TermStep_addPendantBot6 hs ⟨1, by decide⟩).trans ih
    | blackC  => exact (equiv6TermStep_addPendantBot6 hs ⟨2, by decide⟩).trans ih

/-! #### Gluing Soundness of `Equiv6Term` at $k \ge 2$ -/

private theorem nonTerm6_ne_layerVert6 {H : SixTermGraph} {v : Nat}
    (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v) (k : Nat) (s : Fin 3) (r : Nat) (i : Fin 3) :
    v ≠ layerVert6 H k s r i := by
  dsimp only [layerVert6]
  by_cases h0 : r = 0
  · rw [if_pos h0]; exact hnt.2 i
  · rw [if_neg h0]
    by_cases hrk : r = k
    · rw [if_pos hrk]; exact hnt.1 _
    · rw [if_neg hrk]; have := lt_freshNat_of_mem hv; omega

private theorem hasExactNeighbors_glueTorus6_of_nonTerm6 {H : SixTermGraph} {v : Nat}
    {S : List Nat} (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
    (hN : H.G.HasExactNeighbors v S) (k : Nat) (s : Fin 3) :
    (glueTorus6 H k s).HasExactNeighbors v S := by
  intro u
  dsimp only [glueTorus6]
  constructor
  · rintro (hG | ⟨_, r, _, i, b, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
    · exact (hN u).mp hG
    · exact False.elim (nonTerm6_ne_layerVert6 hv hnt k s r i h1)
    · exact False.elim (nonTerm6_ne_layerVert6 hv hnt k s (r + 1) _ h2)
  · intro hu; exact Or.inl ((hN u).mpr hu)

private theorem hbotAdj6_no_both_in_H {H : SixTermGraph} {k : Nat} (hk : 2 ≤ k) (s : Fin 3)
    {x y : Nat} (hx : x ∈ H.G.verts) (hy : y ∈ H.G.verts) :
    ¬ hbotAdj6 H k s x y := by
  rintro ⟨_, r, hr, i, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · by_cases h0 : r = 0
    · subst h0
      have hne0 : (1 : Nat) ≠ 0 := by decide
      have hnek : (1 : Nat) ≠ k := by omega
      dsimp only [layerVert6] at h2
      rw [if_neg hne0, if_neg hnek] at h2
      have := lt_freshNat_of_mem hy; omega
    · have hrk : r ≠ k := by omega
      dsimp only [layerVert6] at h1
      rw [if_neg h0, if_neg hrk] at h1
      have := lt_freshNat_of_mem hx; omega
  · by_cases h0 : r = 0
    · subst h0
      have hne0 : (1 : Nat) ≠ 0 := by decide
      have hnek : (1 : Nat) ≠ k := by omega
      dsimp only [layerVert6] at h2
      rw [if_neg hne0, if_neg hnek] at h2
      have := lt_freshNat_of_mem hx; omega
    · have hrk : r ≠ k := by omega
      dsimp only [layerVert6] at h1
      rw [if_neg h0, if_neg hrk] at h1
      have := lt_freshNat_of_mem hy; omega

private def iso_glueTorus6_of_iso {H₁ H₂ : SixTermGraph} (e : GraphIso H₁.G H₂.G)
    (htop : ∀ i : Fin 3, e.toFun (H₁.top i) = H₂.top i)
    (hbot : ∀ i : Fin 3, e.toFun (H₁.bot i) = H₂.bot i)
    (k : Nat) (s : Fin 3) :
    GraphIso (glueTorus6 H₁ k s) (glueTorus6 H₂ k s) :=
  let b1 := freshNat H₁.G.verts
  let b2 := freshNat H₂.G.verts
  let toF : Nat → Nat := fun x => if x < b1 then e.toFun x else b2 + (x - b1)
  let invF : Nat → Nat := fun y => if y < b2 then e.invFun y else b1 + (y - b2)
  have hverts1 : ∀ x, x ∈ (glueTorus6 H₁ k s).verts ↔ x ∈ H₁.G.verts ∨ ∃ t < 3 * (k - 1), x = b1 + t := by
    intro x; dsimp only [glueTorus6]; rw [List.mem_append, List.mem_map]; simp only [List.mem_range]
    constructor
    · rintro (hx | ⟨t, ht, rfl⟩); exact Or.inl hx; exact Or.inr ⟨t, ht, by omega⟩
    · rintro (hx | ⟨t, ht, rfl⟩); exact Or.inl hx; exact Or.inr ⟨t, ht, by omega⟩
  have hverts2 : ∀ y, y ∈ (glueTorus6 H₂ k s).verts ↔ y ∈ H₂.G.verts ∨ ∃ t < 3 * (k - 1), y = b2 + t := by
    intro y; dsimp only [glueTorus6]; rw [List.mem_append, List.mem_map]; simp only [List.mem_range]
    constructor
    · rintro (hy | ⟨t, ht, rfl⟩); exact Or.inl hy; exact Or.inr ⟨t, ht, by omega⟩
    · rintro (hy | ⟨t, ht, rfl⟩); exact Or.inl hy; exact Or.inr ⟨t, ht, by omega⟩
  have htoF_mem : ∀ {x}, x ∈ H₁.G.verts → toF x = e.toFun x := fun hx => if_pos (lt_freshNat_of_mem hx)
  have hinvF_mem : ∀ {y}, y ∈ H₂.G.verts → invF y = e.invFun y := fun hy => if_pos (lt_freshNat_of_mem hy)
  have htoF_lv : ∀ r (hr : r ≤ k) (i : Fin 3),
      toF (layerVert6 H₁ k s r i) = layerVert6 H₂ k s r i := by
    intro r hr i
    dsimp only [layerVert6]
    by_cases h0 : r = 0
    · rw [if_pos h0, if_pos h0, htoF_mem (H₁.hbot i), hbot i]
    · rw [if_neg h0, if_neg h0]
      by_cases hrk : r = k
      · rw [if_pos hrk, if_pos hrk, htoF_mem (H₁.htop _), htop _]
      · rw [if_neg hrk, if_neg hrk]; dsimp only [toF]; rw [if_neg (by omega)]; omega
  { toFun := toF
    invFun := invF
    left_inv := fun {x} hx => by
      rcases (hverts1 x).mp hx with hxH | ⟨t, _, rfl⟩
      · rw [htoF_mem hxH, hinvF_mem (e.map_mem hxH), e.left_inv hxH]
      · dsimp only [toF, invF]; first
          | (rw [if_neg (show ¬ (b1 + t < b1) by omega), if_neg (show ¬ (b2 + (b1 + t - b1) < b2) by omega)]; omega)
          | (rw [if_neg (show ¬ (b2 + t < b2) by omega), if_neg (show ¬ (b1 + (b2 + t - b2) < b1) by omega)]; omega)
    right_inv := fun {y} hy => by
      rcases (hverts2 y).mp hy with hyH | ⟨t, _, rfl⟩
      · rw [hinvF_mem hyH, htoF_mem (e.inv_mem hyH), e.right_inv hyH]
      · dsimp only [toF, invF]; first
          | (rw [if_neg (show ¬ (b1 + t < b1) by omega), if_neg (show ¬ (b2 + (b1 + t - b1) < b2) by omega)]; omega)
          | (rw [if_neg (show ¬ (b2 + t < b2) by omega), if_neg (show ¬ (b1 + (b2 + t - b2) < b1) by omega)]; omega)
    map_mem := fun {x} hx => by
      rw [hverts2]
      rcases (hverts1 x).mp hx with hxH | ⟨t, ht, rfl⟩
      · exact Or.inl (by rw [htoF_mem hxH]; exact e.map_mem hxH)
      · right; refine ⟨t, ht, ?_⟩; dsimp only [toF]; rw [if_neg (by omega)]; omega
    inv_mem := fun {y} hy => by
      rw [hverts1]
      rcases (hverts2 y).mp hy with hyH | ⟨t, ht, rfl⟩
      · exact Or.inl (by rw [hinvF_mem hyH]; exact e.inv_mem hyH)
      · right; refine ⟨t, ht, ?_⟩; dsimp only [invF]; rw [if_neg (by omega)]; omega
    map_adj := fun {x y} hx hy => by
      have htoF_inj : ∀ {u v}, u ∈ (glueTorus6 H₁ k s).verts → v ∈ (glueTorus6 H₁ k s).verts →
          toF u = toF v → u = v := by
        intro u v hu hv heq
        rcases (hverts1 u).mp hu with huH | ⟨tu, _, rfl⟩ <;>
          rcases (hverts1 v).mp hv with hvH | ⟨tv, _, rfl⟩
        · rw [htoF_mem huH, htoF_mem hvH] at heq; exact e.toFun_inj huH hvH heq
        · rw [htoF_mem huH] at heq; dsimp only [toF] at heq; rw [if_neg (by omega)] at heq
          have := lt_freshNat_of_mem (e.map_mem huH); omega
        · rw [htoF_mem hvH] at heq; dsimp only [toF] at heq; rw [if_neg (by omega)] at heq
          have := lt_freshNat_of_mem (e.map_mem hvH); omega
        · dsimp only [toF] at heq; rw [if_neg (by omega), if_neg (by omega)] at heq; omega
      dsimp only [glueTorus6]
      constructor
      · rintro (hG | ⟨hxy, r, hr, i, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · have hxH := (H₁.G.supported hG).1
          have hyH := (H₁.G.supported hG).2
          rw [htoF_mem hxH, htoF_mem hyH]; exact Or.inl ((e.map_adj hxH hyH).mp hG)
        · exact Or.inr ⟨fun h => hxy (htoF_inj hx hy h), r, hr, i, b,
            Or.inl ⟨htoF_lv r (by omega) i, htoF_lv (r + 1) (by omega) (if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)⟩⟩
        · exact Or.inr ⟨fun h => hxy (htoF_inj hx hy h), r, hr, i, b,
            Or.inr ⟨htoF_lv r (by omega) i, htoF_lv (r + 1) (by omega) (if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)⟩⟩
      · rintro (hG | ⟨hxy, r, hr, i, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · have hxH : x ∈ H₁.G.verts := by
            rcases (hverts1 x).mp hx with hm | ⟨t, _, rfl⟩
            · exact hm
            · dsimp only [toF] at hG; rw [if_neg (by omega)] at hG
              have : _ < b2 := lt_freshNat_of_mem (H₂.G.supported hG).1; omega
          have hyH : y ∈ H₁.G.verts := by
            rcases (hverts1 y).mp hy with hm | ⟨t, _, rfl⟩
            · exact hm
            · dsimp only [toF] at hG; rw [if_neg (show ¬ (b1 + t < b1) by omega)] at hG
              have : _ < b2 := lt_freshNat_of_mem (H₂.G.supported hG).2; omega
          rw [htoF_mem hxH, htoF_mem hyH] at hG
          exact Or.inl ((e.map_adj hxH hyH).mpr hG)
        · let j : Fin 3 := if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
          have hx_eq : x = layerVert6 H₁ k s r i :=
            htoF_inj hx (layerVert6_mem H₁ k s r (by omega) i) (h1.trans (htoF_lv r (by omega) i).symm)
          have hy_eq : y = layerVert6 H₁ k s (r + 1) j :=
            htoF_inj hy (layerVert6_mem H₁ k s (r + 1) (by omega) j) (h2.trans (htoF_lv (r + 1) (by omega) j).symm)
          exact Or.inr ⟨fun h => hxy (congrArg toF h), r, hr, i, b, Or.inl ⟨hx_eq, hy_eq⟩⟩
        · let j : Fin 3 := if b then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
          have hy_eq : y = layerVert6 H₁ k s r i :=
            htoF_inj hy (layerVert6_mem H₁ k s r (by omega) i) (h1.trans (htoF_lv r (by omega) i).symm)
          have hx_eq : x = layerVert6 H₁ k s (r + 1) j :=
            htoF_inj hx (layerVert6_mem H₁ k s (r + 1) (by omega) j) (h2.trans (htoF_lv (r + 1) (by omega) j).symm)
          exact Or.inr ⟨fun h => hxy (congrArg toF h), r, hr, i, b, Or.inr ⟨hy_eq, hx_eq⟩⟩ }

private theorem glueTorus6_wyeDelta_step (H : SixTermGraph) (v x y z : Nat)
    (hv : v ∈ H.G.verts) (hnt : IsNonTerm6 H v)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hN : H.G.HasExactNeighbors v [x, y, z]) (k : Nat) (s : Fin 3) :
    ∃ Gmid, YDeltaStep (glueTorus6 H k s) Gmid ∧
      Nonempty (GraphIso Gmid (glueTorus6
        { G := H.G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN)
          top := H.top, bot := H.bot
          htop := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
          hbot := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
          htop_inj := H.htop_inj, hbot_inj := H.hbot_inj } k s)) := by
  have hNG := hasExactNeighbors_glueTorus6_of_nonTerm6 hv hnt hN k s
  let Gmid := (glueTorus6 H k s).deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hNG)
  have hstep : YDeltaStep (glueTorus6 H k s) Gmid :=
    YDeltaStep.wyeDelta (glueTorus6 H k s) v x y z (List.mem_append_left _ hv) hxy hyz hzx hNG
  let H2 : SixTermGraph :=
    { G := H.G.deleteVertexAndConnect v [x, y, z] (hasExactNeighbors_subset_erase hN)
      top := H.top, bot := H.bot
      htop := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.1 i).symm, H.htop i⟩
      hbot := fun i => (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨(hnt.2 i).symm, H.hbot i⟩
      htop_inj := H.htop_inj, hbot_inj := H.hbot_inj }
  let b1 := freshNat H.G.verts
  let b2 := freshNat H2.G.verts
  let toF : Nat → Nat := fun u => if u < b1 then u else b2 + (u - b1)
  let invF : Nat → Nat := fun u => if u < b2 then u else b1 + (u - b2)
  have hverts_mid : ∀ u, u ∈ Gmid.verts ↔ (u ≠ v ∧ u ∈ H.G.verts) ∨ ∃ t < 3 * (k - 1), u = b1 + t := by
    intro u
    have h1 : u ∈ Gmid.verts ↔ u ∈ (glueTorus6 H k s).verts.erase v := Iff.rfl
    rw [h1, mem_erase_of_nodup_iff' (glueTorus6 H k s).nodup]
    dsimp only [glueTorus6]; rw [List.mem_append, List.mem_map]; simp only [List.mem_range]
    have hltv : v < b1 := lt_freshNat_of_mem hv
    constructor
    · rintro ⟨huv, huH | ⟨t, ht, rfl⟩⟩; exact Or.inl ⟨huv, huH⟩; exact Or.inr ⟨t, ht, by omega⟩
    · rintro (⟨huv, huH⟩ | ⟨t, ht, rfl⟩); exact ⟨huv, Or.inl huH⟩; exact ⟨by omega, Or.inr ⟨t, ht, by omega⟩⟩
  have hverts2 : ∀ u, u ∈ (glueTorus6 H2 k s).verts ↔ (u ≠ v ∧ u ∈ H.G.verts) ∨ ∃ t < 3 * (k - 1), u = b2 + t := by
    intro u
    dsimp only [glueTorus6]; change u ∈ H2.G.verts ++ _ ↔ _; dsimp only [H2, deleteVertexAndConnect]
    rw [List.mem_append, mem_erase_of_nodup_iff' H.G.nodup, List.mem_map]; simp only [List.mem_range]
    constructor
    · rintro (hu | ⟨t, ht, rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht, by dsimp only [b2, H2, deleteVertexAndConnect]; omega⟩
    · rintro (hu | ⟨t, ht, rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht, by dsimp only [b2, H2, deleteVertexAndConnect]; omega⟩
  have htoF_H : ∀ {u}, u ∈ H.G.verts → toF u = u := fun hu => if_pos (lt_freshNat_of_mem hu)
  have hinvF_H2 : ∀ {u}, u ≠ v ∧ u ∈ H.G.verts → invF u = u := fun hu =>
    if_pos (lt_freshNat_of_mem ((mem_erase_of_nodup_iff' H.G.nodup).mpr hu))
  have htoF_lv : ∀ r (hr : r ≤ k) (i : Fin 3), toF (layerVert6 H k s r i) = layerVert6 H2 k s r i := by
    intro r hr i
    dsimp only [layerVert6]
    by_cases h0 : r = 0
    · rw [if_pos h0, if_pos h0, htoF_H (H.hbot i)]
    · rw [if_neg h0, if_neg h0]
      by_cases hrk : r = k
      · rw [if_pos hrk, if_pos hrk, htoF_H (H.htop _)]
      · rw [if_neg hrk, if_neg hrk]; dsimp only [toF]; rw [if_neg (show ¬ (b1 + 3 * (r - 1) + i.val < b1) by omega)]; dsimp only [b1, b2]; omega
  have hiso : GraphIso Gmid (glueTorus6 H2 k s) :=
    { toFun := toF, invFun := invF,
      left_inv := fun {u} hu => by
        rcases (hverts_mid u).mp hu with huH | ⟨t, _, rfl⟩
        · rw [htoF_H huH.2, hinvF_H2 huH]
        · dsimp only [toF, invF]; first
          | (rw [if_neg (show ¬ (b1 + t < b1) by omega), if_neg (show ¬ (b2 + (b1 + t - b1) < b2) by omega)]; omega)
          | (rw [if_neg (show ¬ (b2 + t < b2) by omega), if_neg (show ¬ (b1 + (b2 + t - b2) < b1) by omega)]; omega)
      right_inv := fun {u} hu => by
        rcases (hverts2 u).mp hu with huH | ⟨t, _, rfl⟩
        · rw [hinvF_H2 huH, htoF_H huH.2]
        · dsimp only [toF, invF]; first
          | (rw [if_neg (show ¬ (b1 + t < b1) by omega), if_neg (show ¬ (b2 + (b1 + t - b1) < b2) by omega)]; omega)
          | (rw [if_neg (show ¬ (b2 + t < b2) by omega), if_neg (show ¬ (b1 + (b2 + t - b2) < b1) by omega)]; omega)
      map_mem := fun {u} hu => by
        rw [hverts2]
        rcases (hverts_mid u).mp hu with huH | ⟨t, ht, rfl⟩
        · exact Or.inl (by rw [htoF_H huH.2]; exact huH)
        · right; refine ⟨t, ht, ?_⟩; dsimp only [toF]; rw [if_neg (by omega)]; omega
      inv_mem := fun {u} hu => by
        rw [hverts_mid]
        rcases (hverts2 u).mp hu with huH | ⟨t, ht, rfl⟩
        · exact Or.inl (by rw [hinvF_H2 huH]; exact huH)
        · right; refine ⟨t, ht, ?_⟩; dsimp only [invF]; rw [if_neg (by omega)]; omega
      map_adj := fun {a b} ha hb => by
        have htoF_inj : ∀ {u1 u2}, u1 ∈ Gmid.verts → u2 ∈ Gmid.verts → toF u1 = toF u2 → u1 = u2 := by
          intro u1 u2 h1 h2 heq
          rcases (hverts_mid u1).mp h1 with hu1 | ⟨t1, _, rfl⟩ <;>
            rcases (hverts_mid u2).mp h2 with hu2 | ⟨t2, _, rfl⟩
          · rw [htoF_H hu1.2, htoF_H hu2.2] at heq; exact heq
          · rw [htoF_H hu1.2] at heq; dsimp only [toF] at heq; rw [if_neg (by omega)] at heq
            have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H.G.nodup).mpr hu1); omega
          · rw [htoF_H hu2.2] at heq; dsimp only [toF] at heq; rw [if_neg (by omega)] at heq
            have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H.G.nodup).mpr hu2); omega
          · dsimp only [toF] at heq; rw [if_neg (by omega), if_neg (by omega)] at heq; omega
        have hS_in_H : ∀ u ∈ [x, y, z], u ∈ H.G.verts := fun u hu => (H.G.supported ((hN u).mpr hu)).2
        dsimp only [Gmid, deleteVertexAndConnect, glueTorus6, H2]
        constructor
        · rintro (⟨hav, hbv, hG | ⟨hne, r, hr, i, flg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ | ⟨hab, haS, hbS⟩)
          · have haH := (H.G.supported hG).1; have hbH := (H.G.supported hG).2
            rw [htoF_H haH, htoF_H hbH]; exact Or.inl (Or.inl ⟨hav, hbv, hG⟩)
          · exact Or.inr ⟨fun h => hne (htoF_inj ha hb h), r, hr, i, flg,
              Or.inl ⟨htoF_lv r (by omega) i, htoF_lv (r + 1) (by omega) (if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)⟩⟩
          · exact Or.inr ⟨fun h => hne (htoF_inj ha hb h), r, hr, i, flg,
              Or.inr ⟨htoF_lv r (by omega) i, htoF_lv (r + 1) (by omega) (if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)⟩⟩
          · rw [htoF_H (hS_in_H a haS), htoF_H (hS_in_H b hbS)]
            exact Or.inl (Or.inr ⟨hab, haS, hbS⟩)
        · rintro ((⟨hav, hbv, hG⟩ | ⟨hab, haS, hbS⟩) | ⟨hne, r, hr, i, flg, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
          · have haH : a ∈ H.G.verts := by
              rcases (hverts_mid a).mp ha with hm | ⟨t, _, rfl⟩
              · exact hm.2
              · dsimp only [toF] at hav hG; rw [if_neg (show ¬ (b1 + t < b1) by omega)] at hav hG
                have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨hav, (H.G.supported hG).1⟩); omega
            have hbH : b ∈ H.G.verts := by
              rcases (hverts_mid b).mp hb with hm | ⟨t, _, rfl⟩
              · exact hm.2
              · dsimp only [toF] at hbv hG; rw [if_neg (show ¬ (b1 + t < b1) by omega)] at hbv hG
                have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨hbv, (H.G.supported hG).2⟩); omega
            rw [htoF_H haH] at hav hG; rw [htoF_H hbH] at hbv hG
            exact Or.inl ⟨hav, hbv, Or.inl hG⟩
          · have haH : a ∈ H.G.verts := by
              rcases (hverts_mid a).mp ha with hm | ⟨t, _, rfl⟩
              · exact hm.2
              · dsimp only [toF] at haS; rw [if_neg (by omega)] at haS
                have hne_v : b2 + (b1 + t - b1) ≠ v := fun h => H.G.loopless v (h ▸ (hN _).mpr haS)
                have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨hne_v, hS_in_H _ haS⟩); omega
            have hbH : b ∈ H.G.verts := by
              rcases (hverts_mid b).mp hb with hm | ⟨t, _, rfl⟩
              · exact hm.2
              · dsimp only [toF] at hbS; rw [if_neg (by omega)] at hbS
                have hne_v : b2 + (b1 + t - b1) ≠ v := fun h => H.G.loopless v (h ▸ (hN _).mpr hbS)
                have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H.G.nodup).mpr ⟨hne_v, hS_in_H _ hbS⟩); omega
            rw [htoF_H haH] at hab haS; rw [htoF_H hbH] at hab hbS
            exact Or.inr ⟨hab, haS, hbS⟩
          · let j : Fin 3 := if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
            have hlv1_mem : layerVert6 H k s r i ∈ Gmid.verts :=
              (mem_erase_of_nodup_iff' (glueTorus6 H k s).nodup).mpr
                ⟨(nonTerm6_ne_layerVert6 hv hnt k s r i).symm, layerVert6_mem H k s r (by omega) i⟩
            have hlv2_mem : layerVert6 H k s (r + 1) j ∈ Gmid.verts :=
              (mem_erase_of_nodup_iff' (glueTorus6 H k s).nodup).mpr
                ⟨(nonTerm6_ne_layerVert6 hv hnt k s (r + 1) j).symm, layerVert6_mem H k s (r + 1) (by omega) j⟩
            have ha_eq : a = layerVert6 H k s r i :=
              htoF_inj ha hlv1_mem (h1.trans (htoF_lv r (by omega) i).symm)
            have hb_eq : b = layerVert6 H k s (r + 1) j :=
              htoF_inj hb hlv2_mem (h2.trans (htoF_lv (r + 1) (by omega) j).symm)
            exact Or.inl ⟨((mem_erase_of_nodup_iff' (glueTorus6 H k s).nodup).mp ha).1,
              ((mem_erase_of_nodup_iff' (glueTorus6 H k s).nodup).mp hb).1,
              Or.inr ⟨fun h => hne (congrArg toF h), r, hr, i, flg, Or.inl ⟨ha_eq, hb_eq⟩⟩⟩
          · let j : Fin 3 := if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
            have hlv1_mem : layerVert6 H k s r i ∈ Gmid.verts :=
              (mem_erase_of_nodup_iff' (glueTorus6 H k s).nodup).mpr
                ⟨(nonTerm6_ne_layerVert6 hv hnt k s r i).symm, layerVert6_mem H k s r (by omega) i⟩
            have hlv2_mem : layerVert6 H k s (r + 1) j ∈ Gmid.verts :=
              (mem_erase_of_nodup_iff' (glueTorus6 H k s).nodup).mpr
                ⟨(nonTerm6_ne_layerVert6 hv hnt k s (r + 1) j).symm, layerVert6_mem H k s (r + 1) (by omega) j⟩
            have hb_eq : b = layerVert6 H k s r i :=
              htoF_inj hb hlv1_mem (h1.trans (htoF_lv r (by omega) i).symm)
            have ha_eq : a = layerVert6 H k s (r + 1) j :=
              htoF_inj ha hlv2_mem (h2.trans (htoF_lv (r + 1) (by omega) j).symm)
            exact Or.inl ⟨((mem_erase_of_nodup_iff' (glueTorus6 H k s).nodup).mp ha).1,
              ((mem_erase_of_nodup_iff' (glueTorus6 H k s).nodup).mp hb).1,
              Or.inr ⟨fun h => hne (congrArg toF h), r, hr, i, flg, Or.inr ⟨hb_eq, ha_eq⟩⟩⟩ }
  exact ⟨Gmid, hstep, ⟨hiso⟩⟩

/-- **Gluing Soundness of `Equiv6TermStep` for all $k \ge 2$:**
Every atomic `Equiv6TermStep H₁ H₂` preserves both `IsYDeltaReducible` and `HasP7Minor`
backwards across `glueTorus6 _ k s`. -/
theorem equiv6TermStep_glue_sound {H₁ H₂ : SixTermGraph} (hs : Equiv6TermStep H₁ H₂)
    (k : Nat) (hk : 2 ≤ k) (s : Fin 3) :
    (IsYDeltaReducible (glueTorus6 H₂ k s) → IsYDeltaReducible (glueTorus6 H₁ k s)) ∧
    (HasP7Minor (glueTorus6 H₂ k s) → HasP7Minor (glueTorus6 H₁ k s)) := by
  have hof_step : ∀ {G1 G2 Gmid : ActiveGraph Nat},
      YDeltaStep G1 Gmid → GraphIso Gmid G2 →
      (IsYDeltaReducible G2 → IsYDeltaReducible G1) ∧ (HasP7Minor G2 → HasP7Minor G1) := by
    intro G1 G2 Gmid hst e
    exact ⟨fun hr => ReflTransGen.head hst (isYDeltaReducible_of_graphIso e hr),
           fun hP => hasP7Minor_of_ydeltaStep hst (hasP7Minor_of_graphIso e hP)⟩
  cases hs with
  | isolated _ v hv hnt hN =>
    have hNG := hasExactNeighbors_glueTorus6_of_nonTerm6 hv hnt hN k s
    let Gmid := (glueTorus6 H₁ k s).deleteVertex v
    have hst : YDeltaStep (glueTorus6 H₁ k s) Gmid :=
      YDeltaStep.isolated (glueTorus6 H₁ k s) v (List.mem_append_left _ hv) hNG
    -- Same isomorphism structure as wyeDelta (just deleteVertex instead of deleteVertexAndConnect)
    let H2 : SixTermGraph :=
      { G := H₁.G.deleteVertex v, top := H₁.top, bot := H₁.bot,
        htop := fun i => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩,
        hbot := fun i => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let b1 := freshNat H₁.G.verts
    let b2 := freshNat H2.G.verts
    let toF : Nat → Nat := fun u => if u < b1 then u else b2 + (u - b1)
    let invF : Nat → Nat := fun u => if u < b2 then u else b1 + (u - b2)
    have hverts_mid : ∀ u, u ∈ Gmid.verts ↔ (u ≠ v ∧ u ∈ H₁.G.verts) ∨ ∃ t < 3 * (k - 1), u = b1 + t := by
      intro u
      have h1 : u ∈ Gmid.verts ↔ u ∈ (glueTorus6 H₁ k s).verts.erase v := Iff.rfl
      rw [h1, mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup]
      dsimp only [glueTorus6]; rw [List.mem_append, List.mem_map]; simp only [List.mem_range]
      have hltv : v < b1 := lt_freshNat_of_mem hv
      constructor
      · rintro ⟨huv, huH | ⟨t, ht, rfl⟩⟩; exact Or.inl ⟨huv, huH⟩; exact Or.inr ⟨t, ht, by omega⟩
      · rintro (⟨huv, huH⟩ | ⟨t, ht, rfl⟩); exact ⟨huv, Or.inl huH⟩; exact ⟨by omega, Or.inr ⟨t, ht, by omega⟩⟩
    have hverts2 : ∀ u, u ∈ (glueTorus6 H2 k s).verts ↔ (u ≠ v ∧ u ∈ H₁.G.verts) ∨ ∃ t < 3 * (k - 1), u = b2 + t := by
      intro u
      dsimp only [glueTorus6]; change u ∈ H2.G.verts ++ _ ↔ _; dsimp only [H2, deleteVertex]
      rw [List.mem_append, mem_erase_of_nodup_iff' H₁.G.nodup, List.mem_map]; simp only [List.mem_range]
      constructor
      · rintro (hu | ⟨t, ht, rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht, by dsimp only [b2, H2, deleteVertex, deleteVertexAndConnect]; omega⟩
      · rintro (hu | ⟨t, ht, rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht, by dsimp only [b2, H2, deleteVertex, deleteVertexAndConnect]; omega⟩
    have htoF_H : ∀ {u}, u ∈ H₁.G.verts → toF u = u := fun hu => if_pos (lt_freshNat_of_mem hu)
    have hinvF_H2 : ∀ {u}, u ≠ v ∧ u ∈ H₁.G.verts → invF u = u := fun hu =>
      if_pos (lt_freshNat_of_mem ((mem_erase_of_nodup_iff' H₁.G.nodup).mpr hu))
    have htoF_lv : ∀ r (hr : r ≤ k) (i : Fin 3), toF (layerVert6 H₁ k s r i) = layerVert6 H2 k s r i := by
      intro r hr i; dsimp only [layerVert6]
      by_cases h0 : r = 0
      · rw [if_pos h0, if_pos h0, htoF_H (H₁.hbot i)]
      · rw [if_neg h0, if_neg h0]
        by_cases hrk : r = k
        · rw [if_pos hrk, if_pos hrk, htoF_H (H₁.htop _)]
        · rw [if_neg hrk, if_neg hrk]; dsimp only [toF]; rw [if_neg (show ¬ (b1 + 3 * (r - 1) + i.val < b1) by omega)]; dsimp only [b1, b2]; omega
    have hiso : GraphIso Gmid (glueTorus6 H2 k s) :=
      { toFun := toF, invFun := invF,
        left_inv := fun {u} hu => by
          rcases (hverts_mid u).mp hu with huH | ⟨t, _, rfl⟩
          · rw [htoF_H huH.2, hinvF_H2 huH]
          · dsimp only [toF, invF]; first
          | (rw [if_neg (show ¬ (b1 + t < b1) by omega), if_neg (show ¬ (b2 + (b1 + t - b1) < b2) by omega)]; omega)
          | (rw [if_neg (show ¬ (b2 + t < b2) by omega), if_neg (show ¬ (b1 + (b2 + t - b2) < b1) by omega)]; omega)
        right_inv := fun {u} hu => by
          rcases (hverts2 u).mp hu with huH | ⟨t, _, rfl⟩
          · rw [hinvF_H2 huH, htoF_H huH.2]
          · dsimp only [toF, invF]; first
          | (rw [if_neg (show ¬ (b1 + t < b1) by omega), if_neg (show ¬ (b2 + (b1 + t - b1) < b2) by omega)]; omega)
          | (rw [if_neg (show ¬ (b2 + t < b2) by omega), if_neg (show ¬ (b1 + (b2 + t - b2) < b1) by omega)]; omega)
        map_mem := fun {u} hu => by
          rw [hverts2]; rcases (hverts_mid u).mp hu with huH | ⟨t, ht, rfl⟩
          · exact Or.inl (by rw [htoF_H huH.2]; exact huH)
          · right; refine ⟨t, ht, ?_⟩; dsimp only [toF]; rw [if_neg (by omega)]; omega
        inv_mem := fun {u} hu => by
          rw [hverts_mid]; rcases (hverts2 u).mp hu with huH | ⟨t, ht, rfl⟩
          · exact Or.inl (by rw [hinvF_H2 huH]; exact huH)
          · right; refine ⟨t, ht, ?_⟩; dsimp only [invF]; rw [if_neg (by omega)]; omega
        map_adj := fun {a b} ha hb => by
          have htoF_inj : ∀ {u1 u2}, u1 ∈ Gmid.verts → u2 ∈ Gmid.verts → toF u1 = toF u2 → u1 = u2 := by
            intro u1 u2 h1 h2 heq
            rcases (hverts_mid u1).mp h1 with hu1 | ⟨t1, _, rfl⟩ <;>
              rcases (hverts_mid u2).mp h2 with hu2 | ⟨t2, _, rfl⟩
            · rw [htoF_H hu1.2, htoF_H hu2.2] at heq; exact heq
            · rw [htoF_H hu1.2] at heq; dsimp only [toF] at heq; rw [if_neg (by omega)] at heq
              have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr hu1); omega
            · rw [htoF_H hu2.2] at heq; dsimp only [toF] at heq; rw [if_neg (by omega)] at heq
              have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr hu2); omega
            · dsimp only [toF] at heq; rw [if_neg (by omega), if_neg (by omega)] at heq; omega
          dsimp only [Gmid, deleteVertex, glueTorus6, H2]
          constructor
          · rintro ⟨hav, hbv, hG | ⟨hne, r, hr, i, flg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
            · have haH := (H₁.G.supported hG).1; have hbH := (H₁.G.supported hG).2
              rw [htoF_H haH, htoF_H hbH]; exact Or.inl ⟨hav, hbv, hG⟩
            · exact Or.inr ⟨fun h => hne (htoF_inj ha hb h), r, hr, i, flg,
                Or.inl ⟨htoF_lv r (by omega) i, htoF_lv (r + 1) (by omega) (if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)⟩⟩
            · exact Or.inr ⟨fun h => hne (htoF_inj ha hb h), r, hr, i, flg,
                Or.inr ⟨htoF_lv r (by omega) i, htoF_lv (r + 1) (by omega) (if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)⟩⟩
          · rintro (⟨hav, hbv, hG⟩ | ⟨hne, r, hr, i, flg, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
            · have haH : a ∈ H₁.G.verts := by
                rcases (hverts_mid a).mp ha with hm | ⟨t, _, rfl⟩
                · exact hm.2
                · dsimp only [toF] at hav hG; rw [if_neg (show ¬ (b1 + t < b1) by omega)] at hav hG
                  have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨hav, (H₁.G.supported hG).1⟩); omega
              have hbH : b ∈ H₁.G.verts := by
                rcases (hverts_mid b).mp hb with hm | ⟨t, _, rfl⟩
                · exact hm.2
                · dsimp only [toF] at hbv hG; rw [if_neg (show ¬ (b1 + t < b1) by omega)] at hbv hG
                  have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨hbv, (H₁.G.supported hG).2⟩); omega
              rw [htoF_H haH] at hav hG; rw [htoF_H hbH] at hbv hG
              exact ⟨hav, hbv, Or.inl hG⟩
            · let j : Fin 3 := if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
              have hlv1_mem : layerVert6 H₁ k s r i ∈ Gmid.verts :=
                (mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mpr
                  ⟨(nonTerm6_ne_layerVert6 hv hnt k s r i).symm, layerVert6_mem H₁ k s r (by omega) i⟩
              have hlv2_mem : layerVert6 H₁ k s (r + 1) j ∈ Gmid.verts :=
                (mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mpr
                  ⟨(nonTerm6_ne_layerVert6 hv hnt k s (r + 1) j).symm, layerVert6_mem H₁ k s (r + 1) (by omega) j⟩
              exact ⟨((mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mp ha).1,
                ((mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mp hb).1,
                Or.inr ⟨fun h => hne (congrArg toF h), r, hr, i, flg,
                  Or.inl ⟨htoF_inj ha hlv1_mem (h1.trans (htoF_lv r (by omega) i).symm),
                          htoF_inj hb hlv2_mem (h2.trans (htoF_lv (r + 1) (by omega) j).symm)⟩⟩⟩
            · let j : Fin 3 := if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
              have hlv1_mem : layerVert6 H₁ k s r i ∈ Gmid.verts :=
                (mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mpr
                  ⟨(nonTerm6_ne_layerVert6 hv hnt k s r i).symm, layerVert6_mem H₁ k s r (by omega) i⟩
              have hlv2_mem : layerVert6 H₁ k s (r + 1) j ∈ Gmid.verts :=
                (mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mpr
                  ⟨(nonTerm6_ne_layerVert6 hv hnt k s (r + 1) j).symm, layerVert6_mem H₁ k s (r + 1) (by omega) j⟩
              exact ⟨((mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mp ha).1,
                ((mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mp hb).1,
                Or.inr ⟨fun h => hne (congrArg toF h), r, hr, i, flg,
                  Or.inr ⟨htoF_inj hb hlv1_mem (h1.trans (htoF_lv r (by omega) i).symm),
                          htoF_inj ha hlv2_mem (h2.trans (htoF_lv (r + 1) (by omega) j).symm)⟩⟩⟩ }
    exact hof_step hst hiso
  | deadEnd _ v x hv hnt hN =>
    have hNG := hasExactNeighbors_glueTorus6_of_nonTerm6 hv hnt hN k s
    let Gmid := (glueTorus6 H₁ k s).deleteVertex v
    have hst : YDeltaStep (glueTorus6 H₁ k s) Gmid :=
      YDeltaStep.deadEnd (glueTorus6 H₁ k s) v x (List.mem_append_left _ hv) hNG
    let H2 : SixTermGraph :=
      { G := H₁.G.deleteVertex v, top := H₁.top, bot := H₁.bot,
        htop := fun i => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩,
        hbot := fun i => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let b1 := freshNat H₁.G.verts
    let b2 := freshNat H2.G.verts
    let toF : Nat → Nat := fun u => if u < b1 then u else b2 + (u - b1)
    let invF : Nat → Nat := fun u => if u < b2 then u else b1 + (u - b2)
    have hverts_mid : ∀ u, u ∈ Gmid.verts ↔ (u ≠ v ∧ u ∈ H₁.G.verts) ∨ ∃ t < 3 * (k - 1), u = b1 + t := by
      intro u
      have h1 : u ∈ Gmid.verts ↔ u ∈ (glueTorus6 H₁ k s).verts.erase v := Iff.rfl
      rw [h1, mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup]
      dsimp only [glueTorus6]; rw [List.mem_append, List.mem_map]; simp only [List.mem_range]
      have hltv : v < b1 := lt_freshNat_of_mem hv
      constructor
      · rintro ⟨huv, huH | ⟨t, ht, rfl⟩⟩; exact Or.inl ⟨huv, huH⟩; exact Or.inr ⟨t, ht, by omega⟩
      · rintro (⟨huv, huH⟩ | ⟨t, ht, rfl⟩); exact ⟨huv, Or.inl huH⟩; exact ⟨by omega, Or.inr ⟨t, ht, by omega⟩⟩
    have hverts2 : ∀ u, u ∈ (glueTorus6 H2 k s).verts ↔ (u ≠ v ∧ u ∈ H₁.G.verts) ∨ ∃ t < 3 * (k - 1), u = b2 + t := by
      intro u
      dsimp only [glueTorus6]; change u ∈ H2.G.verts ++ _ ↔ _; dsimp only [H2, deleteVertex]
      rw [List.mem_append, mem_erase_of_nodup_iff' H₁.G.nodup, List.mem_map]; simp only [List.mem_range]
      constructor
      · rintro (hu | ⟨t, ht, rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht, by dsimp only [b2, H2, deleteVertex, deleteVertexAndConnect]; omega⟩
      · rintro (hu | ⟨t, ht, rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht, by dsimp only [b2, H2, deleteVertex, deleteVertexAndConnect]; omega⟩
    have htoF_H : ∀ {u}, u ∈ H₁.G.verts → toF u = u := fun hu => if_pos (lt_freshNat_of_mem hu)
    have hinvF_H2 : ∀ {u}, u ≠ v ∧ u ∈ H₁.G.verts → invF u = u := fun hu =>
      if_pos (lt_freshNat_of_mem ((mem_erase_of_nodup_iff' H₁.G.nodup).mpr hu))
    have htoF_lv : ∀ r (hr : r ≤ k) (i : Fin 3), toF (layerVert6 H₁ k s r i) = layerVert6 H2 k s r i := by
      intro r hr i; dsimp only [layerVert6]
      by_cases h0 : r = 0
      · rw [if_pos h0, if_pos h0, htoF_H (H₁.hbot i)]
      · rw [if_neg h0, if_neg h0]
        by_cases hrk : r = k
        · rw [if_pos hrk, if_pos hrk, htoF_H (H₁.htop _)]
        · rw [if_neg hrk, if_neg hrk]; dsimp only [toF]; rw [if_neg (show ¬ (b1 + 3 * (r - 1) + i.val < b1) by omega)]; dsimp only [b1, b2]; omega
    have hiso : GraphIso Gmid (glueTorus6 H2 k s) :=
      { toFun := toF, invFun := invF,
        left_inv := fun {u} hu => by
          rcases (hverts_mid u).mp hu with huH | ⟨t, _, rfl⟩
          · rw [htoF_H huH.2, hinvF_H2 huH]
          · dsimp only [toF, invF]; first
          | (rw [if_neg (show ¬ (b1 + t < b1) by omega), if_neg (show ¬ (b2 + (b1 + t - b1) < b2) by omega)]; omega)
          | (rw [if_neg (show ¬ (b2 + t < b2) by omega), if_neg (show ¬ (b1 + (b2 + t - b2) < b1) by omega)]; omega)
        right_inv := fun {u} hu => by
          rcases (hverts2 u).mp hu with huH | ⟨t, _, rfl⟩
          · rw [hinvF_H2 huH, htoF_H huH.2]
          · dsimp only [toF, invF]; first
          | (rw [if_neg (show ¬ (b1 + t < b1) by omega), if_neg (show ¬ (b2 + (b1 + t - b1) < b2) by omega)]; omega)
          | (rw [if_neg (show ¬ (b2 + t < b2) by omega), if_neg (show ¬ (b1 + (b2 + t - b2) < b1) by omega)]; omega)
        map_mem := fun {u} hu => by
          rw [hverts2]; rcases (hverts_mid u).mp hu with huH | ⟨t, ht, rfl⟩
          · exact Or.inl (by rw [htoF_H huH.2]; exact huH)
          · right; refine ⟨t, ht, ?_⟩; dsimp only [toF]; rw [if_neg (by omega)]; omega
        inv_mem := fun {u} hu => by
          rw [hverts_mid]; rcases (hverts2 u).mp hu with huH | ⟨t, ht, rfl⟩
          · exact Or.inl (by rw [hinvF_H2 huH]; exact huH)
          · right; refine ⟨t, ht, ?_⟩; dsimp only [invF]; rw [if_neg (by omega)]; omega
        map_adj := fun {a b} ha hb => by
          have htoF_inj : ∀ {u1 u2}, u1 ∈ Gmid.verts → u2 ∈ Gmid.verts → toF u1 = toF u2 → u1 = u2 := by
            intro u1 u2 h1 h2 heq
            rcases (hverts_mid u1).mp h1 with hu1 | ⟨t1, _, rfl⟩ <;>
              rcases (hverts_mid u2).mp h2 with hu2 | ⟨t2, _, rfl⟩
            · rw [htoF_H hu1.2, htoF_H hu2.2] at heq; exact heq
            · rw [htoF_H hu1.2] at heq; dsimp only [toF] at heq; rw [if_neg (by omega)] at heq
              have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr hu1); omega
            · rw [htoF_H hu2.2] at heq; dsimp only [toF] at heq; rw [if_neg (by omega)] at heq
              have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr hu2); omega
            · dsimp only [toF] at heq; rw [if_neg (by omega), if_neg (by omega)] at heq; omega
          dsimp only [Gmid, deleteVertex, glueTorus6, H2]
          constructor
          · rintro ⟨hav, hbv, hG | ⟨hne, r, hr, i, flg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
            · have haH := (H₁.G.supported hG).1; have hbH := (H₁.G.supported hG).2
              rw [htoF_H haH, htoF_H hbH]; exact Or.inl ⟨hav, hbv, hG⟩
            · exact Or.inr ⟨fun h => hne (htoF_inj ha hb h), r, hr, i, flg,
                Or.inl ⟨htoF_lv r (by omega) i, htoF_lv (r + 1) (by omega) (if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)⟩⟩
            · exact Or.inr ⟨fun h => hne (htoF_inj ha hb h), r, hr, i, flg,
                Or.inr ⟨htoF_lv r (by omega) i, htoF_lv (r + 1) (by omega) (if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)⟩⟩
          · rintro (⟨hav, hbv, hG⟩ | ⟨hne, r, hr, i, flg, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
            · have haH : a ∈ H₁.G.verts := by
                rcases (hverts_mid a).mp ha with hm | ⟨t, _, rfl⟩
                · exact hm.2
                · dsimp only [toF] at hav hG; rw [if_neg (show ¬ (b1 + t < b1) by omega)] at hav hG
                  have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨hav, (H₁.G.supported hG).1⟩); omega
              have hbH : b ∈ H₁.G.verts := by
                rcases (hverts_mid b).mp hb with hm | ⟨t, _, rfl⟩
                · exact hm.2
                · dsimp only [toF] at hbv hG; rw [if_neg (show ¬ (b1 + t < b1) by omega)] at hbv hG
                  have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨hbv, (H₁.G.supported hG).2⟩); omega
              rw [htoF_H haH] at hav hG; rw [htoF_H hbH] at hbv hG
              exact ⟨hav, hbv, Or.inl hG⟩
            · let j : Fin 3 := if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
              have hlv1_mem : layerVert6 H₁ k s r i ∈ Gmid.verts :=
                (mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mpr
                  ⟨(nonTerm6_ne_layerVert6 hv hnt k s r i).symm, layerVert6_mem H₁ k s r (by omega) i⟩
              have hlv2_mem : layerVert6 H₁ k s (r + 1) j ∈ Gmid.verts :=
                (mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mpr
                  ⟨(nonTerm6_ne_layerVert6 hv hnt k s (r + 1) j).symm, layerVert6_mem H₁ k s (r + 1) (by omega) j⟩
              exact ⟨((mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mp ha).1,
                ((mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mp hb).1,
                Or.inr ⟨fun h => hne (congrArg toF h), r, hr, i, flg,
                  Or.inl ⟨htoF_inj ha hlv1_mem (h1.trans (htoF_lv r (by omega) i).symm),
                          htoF_inj hb hlv2_mem (h2.trans (htoF_lv (r + 1) (by omega) j).symm)⟩⟩⟩
            · let j : Fin 3 := if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
              have hlv1_mem : layerVert6 H₁ k s r i ∈ Gmid.verts :=
                (mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mpr
                  ⟨(nonTerm6_ne_layerVert6 hv hnt k s r i).symm, layerVert6_mem H₁ k s r (by omega) i⟩
              have hlv2_mem : layerVert6 H₁ k s (r + 1) j ∈ Gmid.verts :=
                (mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mpr
                  ⟨(nonTerm6_ne_layerVert6 hv hnt k s (r + 1) j).symm, layerVert6_mem H₁ k s (r + 1) (by omega) j⟩
              exact ⟨((mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mp ha).1,
                ((mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mp hb).1,
                Or.inr ⟨fun h => hne (congrArg toF h), r, hr, i, flg,
                  Or.inr ⟨htoF_inj hb hlv1_mem (h1.trans (htoF_lv r (by omega) i).symm),
                          htoF_inj ha hlv2_mem (h2.trans (htoF_lv (r + 1) (by omega) j).symm)⟩⟩⟩ }
    exact hof_step hst hiso
  | series _ v x y hv hnt hxy hN =>
    have hNG := hasExactNeighbors_glueTorus6_of_nonTerm6 hv hnt hN k s
    let Gmid := (glueTorus6 H₁ k s).deleteVertexAndConnect v [x, y] (hasExactNeighbors_subset_erase hNG)
    have hst : YDeltaStep (glueTorus6 H₁ k s) Gmid :=
      YDeltaStep.series (glueTorus6 H₁ k s) v x y (List.mem_append_left _ hv) hxy hNG
    let H2 : SixTermGraph :=
      { G := H₁.G.deleteVertexAndConnect v [x, y] (hasExactNeighbors_subset_erase hN),
        top := H₁.top, bot := H₁.bot,
        htop := fun i => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.1 i).symm, H₁.htop i⟩,
        hbot := fun i => (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨(hnt.2 i).symm, H₁.hbot i⟩,
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let b1 := freshNat H₁.G.verts
    let b2 := freshNat H2.G.verts
    let toF : Nat → Nat := fun u => if u < b1 then u else b2 + (u - b1)
    let invF : Nat → Nat := fun u => if u < b2 then u else b1 + (u - b2)
    have hverts_mid : ∀ u, u ∈ Gmid.verts ↔ (u ≠ v ∧ u ∈ H₁.G.verts) ∨ ∃ t < 3 * (k - 1), u = b1 + t := by
      intro u
      have h1 : u ∈ Gmid.verts ↔ u ∈ (glueTorus6 H₁ k s).verts.erase v := Iff.rfl
      rw [h1, mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup]
      dsimp only [glueTorus6]; rw [List.mem_append, List.mem_map]; simp only [List.mem_range]
      have hltv : v < b1 := lt_freshNat_of_mem hv
      constructor
      · rintro ⟨huv, huH | ⟨t, ht, rfl⟩⟩; exact Or.inl ⟨huv, huH⟩; exact Or.inr ⟨t, ht, by omega⟩
      · rintro (⟨huv, huH⟩ | ⟨t, ht, rfl⟩); exact ⟨huv, Or.inl huH⟩; exact ⟨by omega, Or.inr ⟨t, ht, by omega⟩⟩
    have hverts2 : ∀ u, u ∈ (glueTorus6 H2 k s).verts ↔ (u ≠ v ∧ u ∈ H₁.G.verts) ∨ ∃ t < 3 * (k - 1), u = b2 + t := by
      intro u
      dsimp only [glueTorus6]; change u ∈ H2.G.verts ++ _ ↔ _; dsimp only [H2, deleteVertexAndConnect]
      rw [List.mem_append, mem_erase_of_nodup_iff' H₁.G.nodup, List.mem_map]; simp only [List.mem_range]
      constructor
      · rintro (hu | ⟨t, ht, rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht, by dsimp only [b2, H2, deleteVertex, deleteVertexAndConnect]; omega⟩
      · rintro (hu | ⟨t, ht, rfl⟩); exact Or.inl hu; exact Or.inr ⟨t, ht, by dsimp only [b2, H2, deleteVertex, deleteVertexAndConnect]; omega⟩
    have htoF_H : ∀ {u}, u ∈ H₁.G.verts → toF u = u := fun hu => if_pos (lt_freshNat_of_mem hu)
    have hinvF_H2 : ∀ {u}, u ≠ v ∧ u ∈ H₁.G.verts → invF u = u := fun hu =>
      if_pos (lt_freshNat_of_mem ((mem_erase_of_nodup_iff' H₁.G.nodup).mpr hu))
    have htoF_lv : ∀ r (hr : r ≤ k) (i : Fin 3), toF (layerVert6 H₁ k s r i) = layerVert6 H2 k s r i := by
      intro r hr i; dsimp only [layerVert6]
      by_cases h0 : r = 0
      · rw [if_pos h0, if_pos h0, htoF_H (H₁.hbot i)]
      · rw [if_neg h0, if_neg h0]
        by_cases hrk : r = k
        · rw [if_pos hrk, if_pos hrk, htoF_H (H₁.htop _)]
        · rw [if_neg hrk, if_neg hrk]; dsimp only [toF]; rw [if_neg (show ¬ (b1 + 3 * (r - 1) + i.val < b1) by omega)]; dsimp only [b1, b2]; omega
    have hiso : GraphIso Gmid (glueTorus6 H2 k s) :=
      { toFun := toF, invFun := invF,
        left_inv := fun {u} hu => by
          rcases (hverts_mid u).mp hu with huH | ⟨t, _, rfl⟩
          · rw [htoF_H huH.2, hinvF_H2 huH]
          · dsimp only [toF, invF]; first
          | (rw [if_neg (show ¬ (b1 + t < b1) by omega), if_neg (show ¬ (b2 + (b1 + t - b1) < b2) by omega)]; omega)
          | (rw [if_neg (show ¬ (b2 + t < b2) by omega), if_neg (show ¬ (b1 + (b2 + t - b2) < b1) by omega)]; omega)
        right_inv := fun {u} hu => by
          rcases (hverts2 u).mp hu with huH | ⟨t, _, rfl⟩
          · rw [hinvF_H2 huH, htoF_H huH.2]
          · dsimp only [toF, invF]; first
          | (rw [if_neg (show ¬ (b1 + t < b1) by omega), if_neg (show ¬ (b2 + (b1 + t - b1) < b2) by omega)]; omega)
          | (rw [if_neg (show ¬ (b2 + t < b2) by omega), if_neg (show ¬ (b1 + (b2 + t - b2) < b1) by omega)]; omega)
        map_mem := fun {u} hu => by
          rw [hverts2]; rcases (hverts_mid u).mp hu with huH | ⟨t, ht, rfl⟩
          · exact Or.inl (by rw [htoF_H huH.2]; exact huH)
          · right; refine ⟨t, ht, ?_⟩; dsimp only [toF]; rw [if_neg (by omega)]; omega
        inv_mem := fun {u} hu => by
          rw [hverts_mid]; rcases (hverts2 u).mp hu with huH | ⟨t, ht, rfl⟩
          · exact Or.inl (by rw [hinvF_H2 huH]; exact huH)
          · right; refine ⟨t, ht, ?_⟩; dsimp only [invF]; rw [if_neg (by omega)]; omega
        map_adj := fun {a b} ha hb => by
          have htoF_inj : ∀ {u1 u2}, u1 ∈ Gmid.verts → u2 ∈ Gmid.verts → toF u1 = toF u2 → u1 = u2 := by
            intro u1 u2 h1 h2 heq
            rcases (hverts_mid u1).mp h1 with hu1 | ⟨t1, _, rfl⟩ <;>
              rcases (hverts_mid u2).mp h2 with hu2 | ⟨t2, _, rfl⟩
            · rw [htoF_H hu1.2, htoF_H hu2.2] at heq; exact heq
            · rw [htoF_H hu1.2] at heq; dsimp only [toF] at heq; rw [if_neg (by omega)] at heq
              have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr hu1); omega
            · rw [htoF_H hu2.2] at heq; dsimp only [toF] at heq; rw [if_neg (by omega)] at heq
              have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr hu2); omega
            · dsimp only [toF] at heq; rw [if_neg (by omega), if_neg (by omega)] at heq; omega
          have hS_in_H : ∀ u ∈ [x, y], u ∈ H₁.G.verts := fun u hu => (H₁.G.supported ((hN u).mpr hu)).2
          dsimp only [Gmid, deleteVertexAndConnect, glueTorus6, H2]
          constructor
          · rintro (⟨hav, hbv, hG | ⟨hne, r, hr, i, flg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ | ⟨hab, haS, hbS⟩)
            · have haH := (H₁.G.supported hG).1; have hbH := (H₁.G.supported hG).2
              rw [htoF_H haH, htoF_H hbH]; exact Or.inl (Or.inl ⟨hav, hbv, hG⟩)
            · exact Or.inr ⟨fun h => hne (htoF_inj ha hb h), r, hr, i, flg,
                Or.inl ⟨htoF_lv r (by omega) i, htoF_lv (r + 1) (by omega) (if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)⟩⟩
            · exact Or.inr ⟨fun h => hne (htoF_inj ha hb h), r, hr, i, flg,
                Or.inr ⟨htoF_lv r (by omega) i, htoF_lv (r + 1) (by omega) (if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)⟩⟩
            · rw [htoF_H (hS_in_H a haS), htoF_H (hS_in_H b hbS)]
              exact Or.inl (Or.inr ⟨hab, haS, hbS⟩)
          · rintro ((⟨hav, hbv, hG⟩ | ⟨hab, haS, hbS⟩) | ⟨hne, r, hr, i, flg, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
            · have haH : a ∈ H₁.G.verts := by
                rcases (hverts_mid a).mp ha with hm | ⟨t, _, rfl⟩
                · exact hm.2
                · dsimp only [toF] at hav hG; rw [if_neg (show ¬ (b1 + t < b1) by omega)] at hav hG
                  have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨hav, (H₁.G.supported hG).1⟩); omega
              have hbH : b ∈ H₁.G.verts := by
                rcases (hverts_mid b).mp hb with hm | ⟨t, _, rfl⟩
                · exact hm.2
                · dsimp only [toF] at hbv hG; rw [if_neg (show ¬ (b1 + t < b1) by omega)] at hbv hG
                  have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨hbv, (H₁.G.supported hG).2⟩); omega
              rw [htoF_H haH] at hav hG; rw [htoF_H hbH] at hbv hG
              exact Or.inl ⟨hav, hbv, Or.inl hG⟩
            · have haH : a ∈ H₁.G.verts := by
                rcases (hverts_mid a).mp ha with hm | ⟨t, _, rfl⟩
                · exact hm.2
                · dsimp only [toF] at haS; rw [if_neg (by omega)] at haS
                  have hne_v : b2 + (b1 + t - b1) ≠ v := fun h => H₁.G.loopless v (h ▸ (hN _).mpr haS)
                  have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨hne_v, hS_in_H _ haS⟩); omega
              have hbH : b ∈ H₁.G.verts := by
                rcases (hverts_mid b).mp hb with hm | ⟨t, _, rfl⟩
                · exact hm.2
                · dsimp only [toF] at hbS; rw [if_neg (by omega)] at hbS
                  have hne_v : b2 + (b1 + t - b1) ≠ v := fun h => H₁.G.loopless v (h ▸ (hN _).mpr hbS)
                  have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from (mem_erase_of_nodup_iff' H₁.G.nodup).mpr ⟨hne_v, hS_in_H _ hbS⟩); omega
              rw [htoF_H haH] at hab haS; rw [htoF_H hbH] at hab hbS
              exact Or.inr ⟨hab, haS, hbS⟩
            · let j : Fin 3 := if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
              have hlv1_mem : layerVert6 H₁ k s r i ∈ Gmid.verts :=
                (mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mpr
                  ⟨(nonTerm6_ne_layerVert6 hv hnt k s r i).symm, layerVert6_mem H₁ k s r (by omega) i⟩
              have hlv2_mem : layerVert6 H₁ k s (r + 1) j ∈ Gmid.verts :=
                (mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mpr
                  ⟨(nonTerm6_ne_layerVert6 hv hnt k s (r + 1) j).symm, layerVert6_mem H₁ k s (r + 1) (by omega) j⟩
              exact Or.inl ⟨((mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mp ha).1,
                ((mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mp hb).1,
                Or.inr ⟨fun h => hne (congrArg toF h), r, hr, i, flg,
                  Or.inl ⟨htoF_inj ha hlv1_mem (h1.trans (htoF_lv r (by omega) i).symm),
                          htoF_inj hb hlv2_mem (h2.trans (htoF_lv (r + 1) (by omega) j).symm)⟩⟩⟩
            · let j : Fin 3 := if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
              have hlv1_mem : layerVert6 H₁ k s r i ∈ Gmid.verts :=
                (mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mpr
                  ⟨(nonTerm6_ne_layerVert6 hv hnt k s r i).symm, layerVert6_mem H₁ k s r (by omega) i⟩
              have hlv2_mem : layerVert6 H₁ k s (r + 1) j ∈ Gmid.verts :=
                (mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mpr
                  ⟨(nonTerm6_ne_layerVert6 hv hnt k s (r + 1) j).symm, layerVert6_mem H₁ k s (r + 1) (by omega) j⟩
              exact Or.inl ⟨((mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mp ha).1,
                ((mem_erase_of_nodup_iff' (glueTorus6 H₁ k s).nodup).mp hb).1,
                Or.inr ⟨fun h => hne (congrArg toF h), r, hr, i, flg,
                  Or.inr ⟨htoF_inj hb hlv1_mem (h1.trans (htoF_lv r (by omega) i).symm),
                          htoF_inj ha hlv2_mem (h2.trans (htoF_lv (r + 1) (by omega) j).symm)⟩⟩⟩ }
    exact hof_step hst hiso
  | wyeDelta _ v x y z hv hnt hxy hyz hzx hN =>
    rcases glueTorus6_wyeDelta_step H₁ v x y z hv hnt hxy hyz hzx hN k s with ⟨Gmid, hst, ⟨e⟩⟩
    exact hof_step hst e
  | wyeDeltaRev _ v x y z hv hnt hxy hyz hzx hN =>
    rcases glueTorus6_wyeDelta_step H₂ v x y z hv hnt hxy hyz hzx hN k s with ⟨Gmid, hst, ⟨e⟩⟩
    constructor
    · intro hred
      rcases ydeltaStep_reverse_minor hst with hmin | ⟨G_back, hst_back, hmin_back⟩
      · exact isYDeltaReducible_of_graphIso e.symm (isYDeltaReducible_of_isMinor exists_fresh_nat hmin hred)
      · exact isYDeltaReducible_of_graphIso e.symm
          (ReflTransGen.head hst_back (isYDeltaReducible_of_isMinor exists_fresh_nat hmin_back hred))
    · intro hP
      rcases hP with ⟨m, hm⟩
      rcases isMinor_ydeltaReachable_commute exists_fresh_nat hm (ReflTransGen.single hst) with
        ⟨P', hrP, hmP⟩
      rcases inPetersenFamily_reachable ⟨m, ⟨GraphIso.refl _⟩⟩ hrP with ⟨m', ⟨eP⟩⟩
      exact hasP7Minor_of_graphIso e.symm ⟨m', hmP.trans (ReflTransGen.single (MinorStep.iso eP))⟩
  | deltaWye _ w x y z hw hx hy hz hxy hyz hzx =>
    let G1 := glueTorus6 H₁ k s
    let w' := freshNat G1.verts
    have hw' : w' ∉ G1.verts := freshNat_not_mem G1.verts
    let Gmid := GraphIso.deltaWyeGraph G1 w' x y z hw'
      (List.mem_append_left _ hx) (List.mem_append_left _ hy) (List.mem_append_left _ hz)
    have hst : YDeltaStep G1 Gmid :=
      YDeltaStep.deltaWye G1 Gmid w' x y z hw'
        (List.mem_append_left _ hx) (List.mem_append_left _ hy) (List.mem_append_left _ hz)
        (Or.inl hxy) (Or.inl hyz) (Or.inl hzx) rfl (fun _ _ => Iff.rfl)
    let H2 : SixTermGraph :=
      { G := GraphIso.deltaWyeGraph H₁.G w x y z hw hx hy hz,
        top := H₁.top, bot := H₁.bot,
        htop := fun i => List.mem_cons_of_mem w (H₁.htop i),
        hbot := fun i => List.mem_cons_of_mem w (H₁.hbot i),
        htop_inj := H₁.htop_inj, hbot_inj := H₁.hbot_inj }
    let b1 := freshNat H₁.G.verts
    let b2 := freshNat H2.G.verts
    have hw_lt_b2 : w < b2 := lt_freshNat_of_mem (by simp [H2, GraphIso.deltaWyeGraph])
    have hw'_ge_b1 : b1 ≤ w' := by
      have hsub : ∀ u ∈ H₁.G.verts, u < w' := fun u hu => lt_freshNat_of_mem (List.mem_append_left _ hu)
      dsimp only [b1, freshNat]
      have hfold : ∀ l : List Nat, (∀ u ∈ l, u < w') → l.foldr max 0 < w' := by
        intro l
        induction l with
        | nil => intro _; dsimp only [w', freshNat, List.foldr_nil]; omega
        | cons a t ih =>
          intro hall
          simp only [List.foldr_cons]
          have ha := hall a (by simp)
          have ht := ih (fun u hu => hall u (List.mem_cons_of_mem a hu))
          omega
      have := hfold H₁.G.verts hsub
      omega
    let toF : Nat → Nat := fun u => if u = w' then w else if u < b1 then u else b2 + (u - b1)
    let invF : Nat → Nat := fun u => if u = w then w' else if u < b2 then u else b1 + (u - b2)
    have hverts_mid : ∀ u, u ∈ Gmid.verts ↔ u = w' ∨ u ∈ H₁.G.verts ∨ ∃ t < 3 * (k - 1), u = b1 + t := by
      intro u; dsimp only [Gmid, GraphIso.deltaWyeGraph, G1, glueTorus6]
      rw [List.mem_cons, List.mem_append, List.mem_map]; simp only [List.mem_range]
      constructor
      · rintro (rfl | huH | ⟨t, ht, rfl⟩); exact Or.inl rfl; exact Or.inr (Or.inl huH); exact Or.inr (Or.inr ⟨t, ht, by omega⟩)
      · rintro (rfl | huH | ⟨t, ht, rfl⟩); exact Or.inl rfl; exact Or.inr (Or.inl huH); exact Or.inr (Or.inr ⟨t, ht, by omega⟩)
    have hverts2 : ∀ u, u ∈ (glueTorus6 H2 k s).verts ↔ u = w ∨ u ∈ H₁.G.verts ∨ ∃ t < 3 * (k - 1), u = b2 + t := by
      intro u; dsimp only [glueTorus6]; change u ∈ H2.G.verts ++ _ ↔ _; dsimp only [H2, GraphIso.deltaWyeGraph]
      rw [List.mem_append, List.mem_cons, List.mem_map]; simp only [List.mem_range]
      constructor
      · rintro ((rfl | huH) | ⟨t, ht, rfl⟩); exact Or.inl rfl; exact Or.inr (Or.inl huH); exact Or.inr (Or.inr ⟨t, ht, by dsimp only [b2, H2, GraphIso.deltaWyeGraph]; omega⟩)
      · rintro (rfl | huH | ⟨t, ht, rfl⟩); exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr huH); exact Or.inr ⟨t, ht, by dsimp only [b2, H2, GraphIso.deltaWyeGraph]; omega⟩
    have htoF_H : ∀ {u}, u ∈ H₁.G.verts → toF u = u := fun {u} hu => by
      dsimp only [toF]
      have h1 : u ≠ w' := fun h => hw' (h ▸ List.mem_append_left _ hu)
      rw [if_neg h1, if_pos (lt_freshNat_of_mem hu)]
    have hinvF_H : ∀ {u}, u ∈ H₁.G.verts → invF u = u := fun {u} hu => by
      dsimp only [invF]
      have h1 : u ≠ w := fun h => hw (h ▸ hu)
      rw [if_neg h1, if_pos (show u < b2 from lt_freshNat_of_mem (show u ∈ H2.G.verts from List.mem_cons_of_mem w hu))]
    have htoF_lv : ∀ r (hr : r ≤ k) (i : Fin 3), toF (layerVert6 H₁ k s r i) = layerVert6 H2 k s r i := by
      intro r hr i; dsimp only [layerVert6]
      by_cases h0 : r = 0
      · rw [if_pos h0, if_pos h0, htoF_H (H₁.hbot i)]
      · rw [if_neg h0, if_neg h0]
        by_cases hrk : r = k
        · rw [if_pos hrk, if_pos hrk, htoF_H (H₁.htop _)]
        · rw [if_neg hrk, if_neg hrk]; dsimp only [toF]
          have hmem : b1 + 3 * (r - 1) + i.val ∈ G1.verts := by
            have := layerVert6_mem H₁ k s r hr i
            dsimp only [layerVert6] at this; rw [if_neg h0, if_neg hrk] at this; exact this
          have hnw' : b1 + 3 * (r - 1) + i.val ≠ w' := fun h => hw' (h ▸ hmem)
          rw [if_neg hnw', if_neg (show ¬ (_ < b1) by omega)]; dsimp only [b1, b2]; omega
    have hiso : GraphIso Gmid (glueTorus6 H2 k s) :=
      { toFun := toF, invFun := invF,
        left_inv := fun {u} hu => by
          rcases (hverts_mid u).mp hu with rfl | huH | ⟨t, ht, rfl⟩
          · dsimp only [toF, invF]; simp
          · rw [htoF_H huH, hinvF_H huH]
          · have hnw' : b1 + t ≠ w' := fun h => hw' (h ▸ List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, by omega⟩))
            dsimp only [toF, invF]
            rw [if_neg hnw', if_neg (show ¬ (b1 + t < b1) by omega),
                if_neg (show b2 + (b1 + t - b1) ≠ w by omega),
                if_neg (show ¬ (b2 + (b1 + t - b1) < b2) by omega)]
            omega
        right_inv := fun {u} hu => by
          rcases (hverts2 u).mp hu with rfl | huH | ⟨t, ht, rfl⟩
          · dsimp only [toF, invF]; simp
          · rw [hinvF_H huH, htoF_H huH]
          · have hnw' : b1 + (b2 + t - b2) ≠ w' := fun h => hw' (h ▸ List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, by omega⟩))
            dsimp only [toF, invF]
            rw [if_neg (show b2 + t ≠ w by omega),
                if_neg (show ¬ (b2 + t < b2) by omega),
                if_neg hnw',
                if_neg (show ¬ (b1 + (b2 + t - b2) < b1) by omega)]
            omega
        map_mem := fun {u} hu => by
          rw [hverts2]; rcases (hverts_mid u).mp hu with rfl | huH | ⟨t, ht, rfl⟩
          · exact Or.inl (by dsimp only [toF]; simp)
          · exact Or.inr (Or.inl (by rw [htoF_H huH]; exact huH))
          · have hnw' : b1 + t ≠ w' := fun h => hw' (h ▸ List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, by omega⟩))
            exact Or.inr (Or.inr ⟨t, ht, by dsimp only [toF]; rw [if_neg hnw', if_neg (show ¬ (_ < b1) by omega)]; dsimp only [b1, b2]; omega⟩)
        inv_mem := fun {u} hu => by
          rw [hverts_mid]; rcases (hverts2 u).mp hu with rfl | huH | ⟨t, ht, rfl⟩
          · exact Or.inl (by dsimp only [invF]; simp)
          · exact Or.inr (Or.inl (by rw [hinvF_H huH]; exact huH))
          · exact Or.inr (Or.inr ⟨t, ht, by dsimp only [invF]; rw [if_neg (by omega), if_neg (by omega)]; omega⟩)
        map_adj := fun {a b} ha hb => by
          have htoF_inj : ∀ {u1 u2}, u1 ∈ Gmid.verts → u2 ∈ Gmid.verts → toF u1 = toF u2 → u1 = u2 := by
            intro u1 u2 h1 h2 heq
            rcases (hverts_mid u1).mp h1 with rfl | hu1 | ⟨t1, ht1, rfl⟩ <;>
              rcases (hverts_mid u2).mp h2 with rfl | hu2 | ⟨t2, ht2, rfl⟩
            · rfl
            · dsimp only [toF] at heq; rw [if_pos rfl] at heq
              have hnw' : u2 ≠ w' := fun h => hw' (h ▸ List.mem_append_left _ hu2)
              rw [if_neg hnw', if_pos (lt_freshNat_of_mem hu2)] at heq; exact False.elim (hw (heq ▸ hu2))
            · have hnw' : b1 + t2 ≠ w' := fun h => hw' (h ▸ List.mem_append_right _ (List.mem_map.mpr ⟨t2, List.mem_range.mpr ht2, by omega⟩))
              dsimp only [toF] at heq; rw [if_pos rfl, if_neg hnw', if_neg (by omega)] at heq; omega
            · dsimp only [toF] at heq; rw [if_pos rfl] at heq
              have hnw' : u1 ≠ w' := fun h => hw' (h ▸ List.mem_append_left _ hu1)
              rw [if_neg hnw', if_pos (lt_freshNat_of_mem hu1)] at heq; exact False.elim (hw (heq.symm ▸ hu1))
            · rw [htoF_H hu1, htoF_H hu2] at heq; exact heq
            · have hnw' : b1 + t2 ≠ w' := fun h => hw' (h ▸ List.mem_append_right _ (List.mem_map.mpr ⟨t2, List.mem_range.mpr ht2, by omega⟩))
              rw [htoF_H hu1] at heq; dsimp only [toF] at heq; rw [if_neg hnw', if_neg (by omega)] at heq
              have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from List.mem_cons_of_mem w hu1); omega
            · have hnw' : b1 + t1 ≠ w' := fun h => hw' (h ▸ List.mem_append_right _ (List.mem_map.mpr ⟨t1, List.mem_range.mpr ht1, by omega⟩))
              dsimp only [toF] at heq; rw [if_pos rfl, if_neg hnw', if_neg (by omega)] at heq; omega
            · have hnw' : b1 + t1 ≠ w' := fun h => hw' (h ▸ List.mem_append_right _ (List.mem_map.mpr ⟨t1, List.mem_range.mpr ht1, by omega⟩))
              rw [htoF_H hu2] at heq; dsimp only [toF] at heq; rw [if_neg hnw', if_neg (by omega)] at heq
              have : _ < b2 := lt_freshNat_of_mem (show _ ∈ H2.G.verts from List.mem_cons_of_mem w hu2); omega
            · have hnw1 : b1 + t1 ≠ w' := fun h => hw' (h ▸ List.mem_append_right _ (List.mem_map.mpr ⟨t1, List.mem_range.mpr ht1, by omega⟩))
              have hnw2 : b1 + t2 ≠ w' := fun h => hw' (h ▸ List.mem_append_right _ (List.mem_map.mpr ⟨t2, List.mem_range.mpr ht2, by omega⟩))
              dsimp only [toF] at heq; rw [if_neg hnw1, if_neg hnw2, if_neg (by omega), if_neg (by omega)] at heq; omega
          have htri_in_H : ∀ u ∈ [x, y, z], u ∈ H₁.G.verts := by
            intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          have htoF_tri : ∀ u, u ∈ Gmid.verts → (toF u ∈ [x, y, z] ↔ u ∈ [x, y, z]) := by
            intro u hu
            constructor
            · intro h
              have hu_eq := htoF_inj hu (List.mem_cons_of_mem w' (List.mem_append_left _ (htri_in_H _ h))) (by rw [htoF_H (htri_in_H _ h)])
              exact hu_eq ▸ h
            · intro h; rw [htoF_H (htri_in_H u h)]; exact h
          have htoF_w_iff : ∀ u, u ∈ Gmid.verts → (toF u = w ↔ u = w') := by
            intro u hu
            constructor
            · intro h; exact htoF_inj hu (by simp [Gmid, GraphIso.deltaWyeGraph]) (by rw [h]; dsimp only [toF]; simp)
            · rintro rfl; dsimp only [toF]; simp
          dsimp only [Gmid, GraphIso.deltaWyeGraph, G1, glueTorus6, H2]
          constructor
          · rintro (⟨rfl, hb_tri⟩ | ⟨rfl, ha_tri⟩ | ⟨hG | hb_adj, hnt⟩)
            · exact Or.inl (Or.inl ⟨(htoF_w_iff w' ha).mpr rfl, (htoF_tri b hb).mpr hb_tri⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨(htoF_w_iff w' hb).mpr rfl, (htoF_tri a ha).mpr ha_tri⟩))
            · have haH := (H₁.G.supported hG).1; have hbH := (H₁.G.supported hG).2
              rw [htoF_H haH, htoF_H hbH]
              exact Or.inl (Or.inr (Or.inr ⟨hG, hnt⟩))
            · rcases hb_adj with ⟨hne, r, hr, i, flg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact Or.inr ⟨fun h => hne (htoF_inj ha hb h), r, hr, i, flg,
                  Or.inl ⟨htoF_lv r (by omega) i, htoF_lv (r + 1) (by omega) (if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)⟩⟩
              · exact Or.inr ⟨fun h => hne (htoF_inj ha hb h), r, hr, i, flg,
                  Or.inr ⟨htoF_lv r (by omega) i, htoF_lv (r + 1) (by omega) (if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩)⟩⟩
          · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hG, hnt⟩) | ⟨hne, r, hr, i, flg, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
            · exact Or.inl ⟨(htoF_w_iff a ha).mp h1, (htoF_tri b hb).mp h2⟩
            · exact Or.inr (Or.inl ⟨(htoF_w_iff b hb).mp h1, (htoF_tri a ha).mp h2⟩)
            · have haH : a ∈ H₁.G.verts := by
                have := htoF_inj ha (List.mem_cons_of_mem w' (List.mem_append_left _ (H₁.G.supported hG).1))
                  (by rw [htoF_H (H₁.G.supported hG).1])
                exact this ▸ (H₁.G.supported hG).1
              have hbH : b ∈ H₁.G.verts := by
                have := htoF_inj hb (List.mem_cons_of_mem w' (List.mem_append_left _ (H₁.G.supported hG).2))
                  (by rw [htoF_H (H₁.G.supported hG).2])
                exact this ▸ (H₁.G.supported hG).2
              rw [htoF_H haH, htoF_H hbH] at hG hnt
              exact Or.inr (Or.inr ⟨Or.inl hG, hnt⟩)
            · let j : Fin 3 := if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
              have ha_eq : a = layerVert6 H₁ k s r i :=
                htoF_inj ha (List.mem_cons_of_mem w' (layerVert6_mem H₁ k s r (by omega) i)) (h1.trans (htoF_lv r (by omega) i).symm)
              have hb_eq : b = layerVert6 H₁ k s (r + 1) j :=
                htoF_inj hb (List.mem_cons_of_mem w' (layerVert6_mem H₁ k s (r + 1) (by omega) j)) (h2.trans (htoF_lv (r + 1) (by omega) j).symm)
              have hbot_ab : hbotAdj6 H₁ k s a b := ⟨fun h => hne (congrArg toF h), r, hr, i, flg, Or.inl ⟨ha_eq, hb_eq⟩⟩
              exact Or.inr (Or.inr ⟨Or.inr hbot_ab, fun ⟨hat, hbt⟩ =>
                hbotAdj6_no_both_in_H hk s (htri_in_H a hat) (htri_in_H b hbt) hbot_ab⟩)
            · let j : Fin 3 := if flg then i else ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩
              have hb_eq : b = layerVert6 H₁ k s r i :=
                htoF_inj hb (List.mem_cons_of_mem w' (layerVert6_mem H₁ k s r (by omega) i)) (h1.trans (htoF_lv r (by omega) i).symm)
              have ha_eq : a = layerVert6 H₁ k s (r + 1) j :=
                htoF_inj ha (List.mem_cons_of_mem w' (layerVert6_mem H₁ k s (r + 1) (by omega) j)) (h2.trans (htoF_lv (r + 1) (by omega) j).symm)
              have hbot_ab : hbotAdj6 H₁ k s a b := ⟨fun h => hne (congrArg toF h), r, hr, i, flg, Or.inr ⟨hb_eq, ha_eq⟩⟩
              exact Or.inr (Or.inr ⟨Or.inr hbot_ab, fun ⟨hat, hbt⟩ =>
                hbotAdj6_no_both_in_H hk s (htri_in_H a hat) (htri_in_H b hbt) hbot_ab⟩) }
    exact hof_step hst hiso
  | iso e htop hbot =>
    have hiso := iso_glueTorus6_of_iso e htop hbot k s
    exact ⟨isYDeltaReducible_of_graphIso hiso, hasP7Minor_of_graphIso hiso⟩

/-- Multi-step gluing soundness of `Equiv6Term` for all $k \ge 2$. -/
theorem equiv6Term_glue_sound {H₁ H₂ : SixTermGraph} (heq : Equiv6Term H₁ H₂)
    (k : Nat) (hk : 2 ≤ k) (s : Fin 3) :
    (IsYDeltaReducible (glueTorus6 H₂ k s) → IsYDeltaReducible (glueTorus6 H₁ k s)) ∧
    (HasP7Minor (glueTorus6 H₂ k s) → HasP7Minor (glueTorus6 H₁ k s)) := by
  induction heq with
  | refl => exact ⟨id, id⟩
  | head hs _ ih =>
    have h1 := equiv6TermStep_glue_sound hs k hk s
    exact ⟨fun hr => h1.1 (ih.1 hr), fun hP => h1.2 (ih.2 hP)⟩

/-! ### Section 5: Decidable Certificate Checker & Complete $t = 6, k = 3$ Pruned Automaton -/

/-- Convert a duplicate-free `FGraph` directly to `ActiveGraph Nat` (preserving `verts`). -/
def fToActive6 (g : FGraph) (hnd : g.verts.Nodup) : ActiveGraph Nat where
  verts := g.verts
  nodup := hnd
  adj u v := fAdj g u v = true
  symm h := fAdj_symm g h
  loopless := fAdj_loopless g
  supported h := by
    simp only [fAdj, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    exact ⟨h.1.1.2, h.1.2⟩

theorem fHasExactNbrs6_sound {g : FGraph} (hnd : g.verts.Nodup) {v : Nat} {S : List Nat}
    (h : fHasExactNbrs g v S = true) : (fToActive6 g hnd).HasExactNeighbors v S := by
  simp only [fHasExactNbrs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    List.contains_eq_mem, decide_eq_true_eq] at h
  intro u
  dsimp only [fToActive6]
  by_cases hu : u ∈ g.verts
  · have h1 := h.1 u hu
    constructor
    · intro hadj
      rw [hadj] at h1
      simpa using h1.symm
    · intro huS
      have hS : (decide (u ∈ S)) = true := decide_eq_true huS
      rw [hS] at h1
      exact h1
  · constructor
    · intro hadj
      simp only [fAdj, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hadj
      exact False.elim (hu hadj.1.2)
    · intro huS
      exact False.elim (hu (h.2 u huS))

/-- Safe Δ → Y on `FGraph` filtering any stale edges touching `w`. -/
def fDeltaWye6 (g : FGraph) (w x y z : Nat) : FGraph :=
  let tri := [x, y, z]
  { verts := w :: g.verts
    edges := (w, x) :: (w, y) :: (w, z) ::
      g.edges.filter (fun p => p.1 != w && p.2 != w && !(tri.contains p.1 && tri.contains p.2)) }

private theorem fDelVertex_nodup6 {g : FGraph} (hnd : g.verts.Nodup) (v : Nat) :
    (fDelVertex g v).verts.Nodup := by
  dsimp only [fDelVertex]; exact hnd.erase v

private theorem fDelConnect_nodup6 {g : FGraph} (hnd : g.verts.Nodup) (v : Nat) (S : List Nat) :
    (fDelConnect g v S).verts.Nodup := by
  dsimp only [fDelConnect]; exact hnd.erase v

private theorem fDeltaWye6_nodup {g : FGraph} (hnd : g.verts.Nodup) {w x y z : Nat}
    (hw : w ∉ g.verts) : (fDeltaWye6 g w x y z).verts.Nodup := by
  dsimp only [fDeltaWye6]; exact List.nodup_cons.mpr ⟨hw, hnd⟩

private def iso_fDelVertex6 {g : FGraph} (hnd : g.verts.Nodup) (v : Nat) :
    GraphIso ((fToActive6 g hnd).deleteVertex v)
      (fToActive6 (fDelVertex g v) (fDelVertex_nodup6 hnd v)) :=
  GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {a b} ha hb => by
    dsimp only [deleteVertex, fToActive6, fDelVertex, fAdj] at ha hb ⊢
    have ha' := (mem_erase_of_nodup_iff' hnd).mp ha
    have hb' := (mem_erase_of_nodup_iff' hnd).mp hb
    simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, List.mem_filter,
      decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hav, hbv, ⟨⟨⟨hab, haG⟩, hbG⟩, p, hp, hmatch⟩⟩
      refine ⟨⟨⟨hab, ha⟩, hb⟩, p, ⟨hp, ?_, ?_⟩, hmatch⟩
      · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · rintro ⟨⟨⟨hab, _⟩, _⟩, p, ⟨hp, _, _⟩, hmatch⟩
      exact ⟨ha'.1, hb'.1, ⟨⟨⟨hab, ha'.2⟩, hb'.2⟩, p, hp, hmatch⟩⟩)

private def iso_fDelConnect6 {g : FGraph} (hnd : g.verts.Nodup) (v : Nat) (S : List Nat)
    (hS : ∀ u ∈ S, u ∈ (fToActive6 g hnd).verts.erase v) :
    GraphIso ((fToActive6 g hnd).deleteVertexAndConnect v S hS)
      (fToActive6 (fDelConnect g v S) (fDelConnect_nodup6 hnd v S)) :=
  GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {a b} ha hb => by
    dsimp only [deleteVertexAndConnect, fToActive6, fDelConnect, fAdj] at ha hb ⊢
    have ha' := (mem_erase_of_nodup_iff' hnd).mp ha
    have hb' := (mem_erase_of_nodup_iff' hnd).mp hb
    simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, List.mem_filter,
      decide_eq_true_eq, List.any_eq_true, List.mem_append, List.mem_flatMap, List.mem_map,
      Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨hav, hbv, ⟨⟨⟨hab, haG⟩, hbG⟩, p, hp, hmatch⟩⟩ | ⟨hab, haS, hbS⟩)
      · refine ⟨⟨⟨hab, ha⟩, hb⟩, p, Or.inl ⟨hp, ?_, ?_⟩, hmatch⟩
        · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · refine ⟨⟨⟨hab, ha⟩, hb⟩, (a, b),
          Or.inr ⟨a, haS, b, hbS, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨⟨hab, _⟩, _⟩, p, ⟨hp, _, _⟩ | ⟨p1, hp1, p2, hp2, rfl⟩, hmatch⟩
      · exact Or.inl ⟨ha'.1, hb'.1, ⟨⟨⟨hab, ha'.2⟩, hb'.2⟩, p, hp, hmatch⟩⟩
      · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨hab, hp1, hp2⟩
        · exact Or.inr ⟨hab, hp2, hp1⟩)

private def iso_fDeltaWye6 {g : FGraph} (hnd : g.verts.Nodup) {w x y z : Nat}
    (hw : w ∉ (fToActive6 g hnd).verts) (hx : x ∈ (fToActive6 g hnd).verts)
    (hy : y ∈ (fToActive6 g hnd).verts) (hz : z ∈ (fToActive6 g hnd).verts) :
    GraphIso (GraphIso.deltaWyeGraph (fToActive6 g hnd) w x y z hw hx hy hz)
      (fToActive6 (fDeltaWye6 g w x y z) (fDeltaWye6_nodup hnd hw)) :=
  GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {a b} ha hb => by
    dsimp only [GraphIso.deltaWyeGraph, fToActive6, fDeltaWye6, fAdj] at ha hb ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
      List.any_eq_true, List.mem_cons, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Bool.or_eq_true, beq_iff_eq]
    have htri_in : ∀ u ∈ [x, y, z], u ∈ g.verts := by
      intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have htri_nw : ∀ u ∈ [x, y, z], u ≠ w := fun u hu h => hw (h ▸ htri_in u hu)
    constructor
    · rintro (⟨haw, hbS⟩ | ⟨hbw, haS⟩ | ⟨⟨⟨⟨hab, haG⟩, hbG⟩, p, hp, hmatch⟩, hnt⟩)
      · subst haw
        simp only [List.not_mem_nil, or_false] at hbS
        have hbm : b ∈ [x, y, z] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hbS
        refine ⟨⟨⟨(htri_nw b hbm).symm, Or.inl rfl⟩, Or.inr (htri_in b hbm)⟩, ?_⟩
        rcases hbS with rfl | rfl | rfl
        · exact ⟨(a, b), Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(a, b), Or.inr (Or.inl rfl), Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(a, b), Or.inr (Or.inr (Or.inl rfl)), Or.inl ⟨rfl, rfl⟩⟩
      · subst hbw
        simp only [List.not_mem_nil, or_false] at haS
        have ham : a ∈ [x, y, z] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact haS
        refine ⟨⟨⟨htri_nw a ham, Or.inr (htri_in a ham)⟩, Or.inl rfl⟩, ?_⟩
        rcases haS with rfl | rfl | rfl
        · exact ⟨(b, a), Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨(b, a), Or.inr (Or.inl rfl), Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨(b, a), Or.inr (Or.inr (Or.inl rfl)), Or.inr ⟨rfl, rfl⟩⟩
      · have haw : a ≠ w := fun h => hw (h ▸ haG)
        have hbw : b ≠ w := fun h => hw (h ▸ hbG)
        refine ⟨⟨⟨hab, Or.inr haG⟩, Or.inr hbG⟩, p, Or.inr (Or.inr (Or.inr ⟨hp, ⟨?_, ?_⟩, ?_⟩)), hmatch⟩
        · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases h1 : p.1 ∈ [x, y, z]
            · right; exact fun h2 => hnt ⟨by simpa using h1, by simpa using h2⟩
            · left; simpa using h1
          · by_cases h1 : p.1 ∈ [x, y, z]
            · right; exact fun h2 => hnt ⟨by simpa using h2, by simpa using h1⟩
            · left; simpa using h1
    · rintro ⟨⟨⟨hab, ha'⟩, hb'⟩, p, (rfl | rfl | rfl | ⟨hp, ⟨hp1w, hp2w⟩, hnt⟩), hmatch⟩
      · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, by simp⟩
        · exact Or.inr (Or.inl ⟨rfl, by simp⟩)
      · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, by simp⟩
        · exact Or.inr (Or.inl ⟨rfl, by simp⟩)
      · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, by simp⟩
        · exact Or.inr (Or.inl ⟨rfl, by simp⟩)
      · have haG : a ∈ g.verts := by
          rcases ha' with rfl | h
          · rcases hmatch with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact False.elim (hp1w h1)
            · exact False.elim (hp2w h2)
          · exact h
        have hbG : b ∈ g.verts := by
          rcases hb' with rfl | h
          · rcases hmatch with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact False.elim (hp2w h2)
            · exact False.elim (hp1w h1)
          · exact h
        refine Or.inr (Or.inr ⟨⟨⟨⟨hab, haG⟩, hbG⟩, p, hp, hmatch⟩, fun ⟨hat, hbt⟩ => ?_⟩)
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnt.elim (fun h => h hat) (fun h => h hbt)
        · exact hnt.elim (fun h => h hbt) (fun h => h hat))

/-- Execute one atomic Y-Δ-Y move on `FGraph` using `fDeltaWye6`. -/
def stepFGraph6 (g : FGraph) : AtomicMove → Option FGraph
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
      some (fDeltaWye6 g w x y z)
    else none

private theorem stepFGraph6_sound {g g' : FGraph} {mv : AtomicMove}
    (hnd : g.verts.Nodup) (hst : stepFGraph6 g mv = some g') :
    ∃ (hnd' : g'.verts.Nodup) (Gmid : ActiveGraph Nat),
      YDeltaStep (fToActive6 g hnd) Gmid ∧ Nonempty (GraphIso Gmid (fToActive6 g' hnd')) := by
  cases mv with
  | sp0 v =>
    dsimp only [stepFGraph6] at hst
    split at hst
    · rename_i h; cases hst
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
      exact ⟨fDelVertex_nodup6 hnd v, _, YDeltaStep.isolated (fToActive6 g hnd) v h.1 (fHasExactNbrs6_sound hnd h.2),
        ⟨iso_fDelVertex6 hnd v⟩⟩
    · cases hst
  | sp1 v x =>
    dsimp only [stepFGraph6] at hst
    split at hst
    · rename_i h; cases hst
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
      exact ⟨fDelVertex_nodup6 hnd v, _, YDeltaStep.deadEnd (fToActive6 g hnd) v x h.1 (fHasExactNbrs6_sound hnd h.2),
        ⟨iso_fDelVertex6 hnd v⟩⟩
    · cases hst
  | sp2 v x y =>
    dsimp only [stepFGraph6] at hst
    split at hst
    · rename_i h; cases hst
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h
      have hN := fHasExactNbrs6_sound hnd h.2
      exact ⟨fDelConnect_nodup6 hnd v [x, y], _, YDeltaStep.series (fToActive6 g hnd) v x y h.1.1 h.1.2 hN,
        ⟨iso_fDelConnect6 hnd v [x, y] (hasExactNeighbors_subset_erase hN)⟩⟩
    · cases hst
  | y2d v x y z =>
    dsimp only [stepFGraph6] at hst
    split at hst
    · rename_i h; cases hst
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h
      have hN := fHasExactNbrs6_sound hnd h.2
      exact ⟨fDelConnect_nodup6 hnd v [x, y, z], _,
        YDeltaStep.wyeDelta (fToActive6 g hnd) v x y z h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 hN,
        ⟨iso_fDelConnect6 hnd v [x, y, z] (hasExactNeighbors_subset_erase hN)⟩⟩
    · cases hst
  | d2y w x y z =>
    dsimp only [stepFGraph6] at hst
    split at hst
    · rename_i h; cases hst
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
        decide_eq_false_iff_not] at h
      exact ⟨fDeltaWye6_nodup hnd h.1.1.1.1.1.1, _,
        YDeltaStep.deltaWye (fToActive6 g hnd)
          (GraphIso.deltaWyeGraph (fToActive6 g hnd) w x y z
            h.1.1.1.1.1.1 h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2)
          w x y z h.1.1.1.1.1.1 h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2
          h.1.1.2 h.1.2 h.2 rfl (fun _ _ => Iff.rfl),
        ⟨iso_fDeltaWye6 hnd h.1.1.1.1.1.1 h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2⟩⟩
    · cases hst

/-- Check a sequence of Y-Δ-Y moves reducing `g` to the empty graph. -/
def checkRedMoves6 (g : FGraph) : List AtomicMove → Bool
  | [] => g.verts.isEmpty
  | mv :: rest =>
    match stepFGraph6 g mv with
    | none => false
    | some g' => checkRedMoves6 g' rest

theorem checkRedMoves6_sound (g : FGraph) (moves : List AtomicMove)
    (hnd : g.verts.Nodup) (h : checkRedMoves6 g moves = true) :
    IsYDeltaReducible (fToActive6 g hnd) := by
  induction moves generalizing g with
  | nil =>
    dsimp only [checkRedMoves6] at h
    have hempty : g.verts = [] := List.isEmpty_iff.mp h
    have hiso : GraphIso (fToActive6 g hnd) ActiveGraph.empty :=
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mem := fun {x} hx => by
          dsimp only [fToActive6] at hx; rw [hempty] at hx; cases hx
        inv_mem := fun {x} hx => by cases hx
        map_adj := fun {x _} hx _ => by
          dsimp only [fToActive6] at hx; rw [hempty] at hx; cases hx }
    exact isYDeltaReducible_of_graphIso hiso .refl
  | cons mv rest ih =>
    dsimp only [checkRedMoves6] at h
    cases hst : stepFGraph6 g mv with
    | none => rw [hst] at h; cases h
    | some g' =>
      rw [hst] at h
      rcases stepFGraph6_sound hnd hst with ⟨hnd', Gmid, hstep, ⟨e⟩⟩
      exact ReflTransGen.head hstep (isYDeltaReducible_of_graphIso e (ih g' hnd' h))

/-- Check a branch-set minor certificate on `fToActive6 g hnd`. -/
theorem checkMinorCert6_sound (g : FGraph) (hnd : g.verts.Nodup) (m : PetersenMember)
    (bs : List (List Nat)) (h : checkMinorCert g m bs = true) :
    IsMinor (petersenGraph m) (fToActive6 g hnd) := by
  dsimp only [checkMinorCert] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff_exists_mem] at h
  rcases h with ⟨⟨⟨⟨hlen, hne⟩, hnd_flat⟩, hconn⟩, hedges⟩
  apply branchSets_isMinor (fToActive6 g hnd) m bs hlen
  · intro B hB hnil
    rcases hne B hB with ⟨u, hu⟩
    rw [hnil] at hu; cases hu
  · exact isNodupBool_sound hnd_flat
  · intro B hB
    have hc := hconn B hB
    cases B with
    | nil => cases hc
    | cons r rest =>
      dsimp only [fIsConnectedOrder] at hc
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hc
      refine ⟨fun v hv => by simpa [fToActive6, List.contains_eq_mem] using hc.1 v hv, ?_⟩
      intro i hi
      have hci := hc.2 i (List.mem_range.mpr hi)
      rw [List.any_eq_true] at hci
      rcases hci with ⟨j, hj, hadj⟩
      have hj' : j ≤ i := by have := List.mem_range.mp hj; omega
      have heq1 : (r :: rest).getD j 0 = (r :: rest)[j]'(by simp; omega) := by
        have hlt : j < (r :: rest).length := by simp; omega
        simp [List.getD, List.getElem?_eq_getElem hlt]
      have heq2 : rest.getD i 0 = rest[i]'hi := by simp [List.getD, hi]
      rw [heq1, heq2] at hadj
      exact ⟨j, hj', hadj⟩
  · intro p hp
    have he := hedges p hp
    have hlt : p.1 < bs.length ∧ p.2 < bs.length := by
      have hall : (allPetersenMembers.all fun m =>
          (petersenEdges m).all fun q => q.1 < petersenOrder m && q.2 < petersenOrder m) = true := by decide
      have hm := List.all_eq_true.mp hall m (mem_allPetersenMembers m)
      have hq := List.all_eq_true.mp hm p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      omega
    have hget1 : bs.getD p.1 [] = bs[p.1]'hlt.1 := by simp [List.getD, hlt.1]
    have hget2 : bs.getD p.2 [] = bs[p.2]'hlt.2 := by simp [List.getD, hlt.2]
    rw [hget1, hget2, List.any_eq_true] at he
    rcases he with ⟨u, hu, he2⟩
    rw [List.any_eq_true] at he2
    rcases he2 with ⟨v, hv, hadj⟩
    exact ⟨hlt.1, hlt.2, u, hu, v, hv, hadj⟩

/-- Check that `g` reduces via `moves` to a graph containing `petersenGraph m` as a minor. -/
def checkPrunedCert (g : FGraph) (moves : List AtomicMove) (m : PetersenMember)
    (bs : List (List Nat)) : Bool :=
  match moves with
  | [] => checkMinorCert g m bs
  | mv :: rest =>
    match stepFGraph6 g mv with
    | none => false
    | some g' => checkPrunedCert g' rest m bs

theorem checkPrunedCert_sound (g : FGraph) (moves : List AtomicMove) (m : PetersenMember)
    (bs : List (List Nat)) (hnd : g.verts.Nodup) (h : checkPrunedCert g moves m bs = true) :
    HasP7Minor (fToActive6 g hnd) := by
  induction moves generalizing g with
  | nil => exact ⟨m, checkMinorCert6_sound g hnd m bs h⟩
  | cons mv rest ih =>
    dsimp only [checkPrunedCert] at h
    cases hst : stepFGraph6 g mv with
    | none => rw [hst] at h; cases h
    | some g' =>
      rw [hst] at h
      rcases stepFGraph6_sound hnd hst with ⟨hnd', Gmid, hstep, ⟨e⟩⟩
      exact hasP7Minor_of_ydeltaStep hstep (hasP7Minor_of_graphIso e (ih g' hnd' h))

/-! #### Decidable 6-Terminal Graph `F6Term` & Transition / Gluing Checkers -/

/-- Decidable 6-terminal graph representation. -/
structure F6Term where
  g : FGraph
  u1 : Nat
  v1 : Nat
  w1 : Nat
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

def f6Valid (H : F6Term) : Bool :=
  isNodupBool H.g.verts &&
  H.g.edges.all (fun p => H.g.verts.contains p.1 && H.g.verts.contains p.2) &&
  H.g.verts.contains H.u1 && H.g.verts.contains H.v1 && H.g.verts.contains H.w1 &&
  H.g.verts.contains H.a  && H.g.verts.contains H.b  && H.g.verts.contains H.c  &&
  H.u1 != H.v1 && H.v1 != H.w1 && H.w1 != H.u1 &&
  H.a  != H.b  && H.b  != H.c  && H.c  != H.a

private theorem f6Valid_nodup {H : F6Term} (h : f6Valid H = true) : H.g.verts.Nodup := by
  dsimp only [f6Valid] at h
  simp only [Bool.and_eq_true] at h
  exact isNodupBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1

private theorem f6Valid_edges {H : F6Term} (h : f6Valid H = true) {p : Nat × Nat} (hp : p ∈ H.g.edges) :
    p.1 ∈ H.g.verts ∧ p.2 ∈ H.g.verts := by
  dsimp only [f6Valid] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.2 p hp

def f6ToSixTerm (H : F6Term) (h : f6Valid H = true) : SixTermGraph := by
  have hnd := f6Valid_nodup h
  dsimp only [f6Valid] at h
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h
  refine
    { G := fToActive6 H.g hnd
      top := fun i => match i.val with | 0 => H.u1 | 1 => H.v1 | _ => H.w1
      bot := fun i => match i.val with | 0 => H.a  | 1 => H.b  | _ => H.c
      htop := fun i => by
        rcases i with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact h.1.1.1.1.1.1.1.1.1.1.1.2
        · exact h.1.1.1.1.1.1.1.1.1.1.2
        · exact h.1.1.1.1.1.1.1.1.1.2
      hbot := fun i => by
        rcases i with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact h.1.1.1.1.1.1.1.1.2
        · exact h.1.1.1.1.1.1.1.2
        · exact h.1.1.1.1.1.1.2
      htop_inj := fun i j heq => by
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
        have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> dsimp only at heq
        · rfl
        · exact False.elim (h.1.1.1.1.1.2 heq)
        · exact False.elim (h.1.1.1.2 heq.symm)
        · exact False.elim (h.1.1.1.1.1.2 heq.symm)
        · rfl
        · exact False.elim (h.1.1.1.1.2 heq)
        · exact False.elim (h.1.1.1.2 heq)
        · exact False.elim (h.1.1.1.1.2 heq.symm)
        · rfl
      hbot_inj := fun i j heq => by
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
        have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> dsimp only at heq
        · rfl
        · exact False.elim (h.1.1.2 heq)
        · exact False.elim (h.2 heq.symm)
        · exact False.elim (h.1.1.2 heq.symm)
        · rfl
        · exact False.elim (h.1.2 heq)
        · exact False.elim (h.2 heq)
        · exact False.elim (h.1.2 heq.symm)
        · rfl }

def fRot6Term (H : F6Term) (r : Fin 3) : F6Term :=
  match r.val with
  | 0 => H
  | 1 => { g := H.g, u1 := H.v1, v1 := H.w1, w1 := H.u1, a := H.b, b := H.c, c := H.a }
  | _ => { g := H.g, u1 := H.w1, v1 := H.u1, w1 := H.v1, a := H.c, b := H.a, c := H.b }

def fApplyOp6 (H : F6Term) : Op6 → F6Term
  | .whiteAB => { H with g := { H.g with edges := (H.a, H.b) :: H.g.edges } }
  | .whiteBC => { H with g := { H.g with edges := (H.b, H.c) :: H.g.edges } }
  | .whiteCA => { H with g := { H.g with edges := (H.c, H.a) :: H.g.edges } }
  | .blackA  =>
    let w := freshNat H.g.verts
    { H with g := { verts := w :: H.g.verts, edges := (H.a, w) :: H.g.edges }, a := w }
  | .blackB  =>
    let w := freshNat H.g.verts
    { H with g := { verts := w :: H.g.verts, edges := (H.b, w) :: H.g.edges }, b := w }
  | .blackC  =>
    let w := freshNat H.g.verts
    { H with g := { verts := w :: H.g.verts, edges := (H.c, w) :: H.g.edges }, c := w }

private theorem isNodupBool_of_nodup6 {l : List Nat} (h : l.Nodup) : isNodupBool l = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have h1 := List.nodup_cons.mp h
    simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    exact ⟨h1.1, ih h1.2⟩

theorem f6Valid_applyOp6 {H : F6Term} (h : f6Valid H = true) (op : Op6) :
    f6Valid (fApplyOp6 H op) = true := by
  have hnd := f6Valid_nodup h
  have hedges : ∀ p ∈ H.g.edges, p.1 ∈ H.g.verts ∧ p.2 ∈ H.g.verts :=
    fun _ hp => f6Valid_edges h hp
  dsimp only [f6Valid] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    bne_iff_ne] at h
  have hw : freshNat H.g.verts ∉ H.g.verts := freshNat_not_mem H.g.verts
  have hnd' : isNodupBool (freshNat H.g.verts :: H.g.verts) = true :=
    isNodupBool_of_nodup6 (List.nodup_cons.mpr ⟨hw, hnd⟩)
  cases op with
  | whiteAB =>
    dsimp only [fApplyOp6, f6Valid]
    simp only [h.1.1.1.1.1.1.1.1.1.1.1.1.1, Bool.and_eq_true, List.all_eq_true, List.mem_cons,
      List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne, true_and]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, h.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.2⟩,
      h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩,
      h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
    intro p hp; rcases hp with rfl | hp
    · exact ⟨h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2⟩
    · exact hedges p hp
  | whiteBC =>
    dsimp only [fApplyOp6, f6Valid]
    simp only [h.1.1.1.1.1.1.1.1.1.1.1.1.1, Bool.and_eq_true, List.all_eq_true, List.mem_cons,
      List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne, true_and]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, h.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.2⟩,
      h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩,
      h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
    intro p hp; rcases hp with rfl | hp
    · exact ⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2⟩
    · exact hedges p hp
  | whiteCA =>
    dsimp only [fApplyOp6, f6Valid]
    simp only [h.1.1.1.1.1.1.1.1.1.1.1.1.1, Bool.and_eq_true, List.all_eq_true, List.mem_cons,
      List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne, true_and]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, h.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.2⟩,
      h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩,
      h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
    intro p hp; rcases hp with rfl | hp
    · exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2⟩
    · exact hedges p hp
  | blackA =>
    dsimp only [fApplyOp6, f6Valid]
    simp only [hnd', Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, List.mem_cons,
      decide_eq_true_eq, bne_iff_ne, true_and, true_or, and_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, Or.inr h.1.1.1.1.1.1.1.1.1.1.1.2⟩, Or.inr h.1.1.1.1.1.1.1.1.1.1.2⟩,
      Or.inr h.1.1.1.1.1.1.1.1.1.2⟩, Or.inr h.1.1.1.1.1.1.1.2⟩,
      Or.inr h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩,
      fun heq => hw (heq ▸ h.1.1.1.1.1.1.1.2)⟩, h.1.2⟩, fun heq => hw (heq.symm ▸ h.1.1.1.1.1.1.2)⟩
    intro p hp; rcases hp with rfl | hp
    · exact ⟨Or.inr h.1.1.1.1.1.1.1.1.2, Or.inl rfl⟩
    · exact ⟨Or.inr (hedges p hp).1, Or.inr (hedges p hp).2⟩
  | blackB =>
    dsimp only [fApplyOp6, f6Valid]
    simp only [hnd', Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, List.mem_cons,
      decide_eq_true_eq, bne_iff_ne, true_and, true_or, and_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, Or.inr h.1.1.1.1.1.1.1.1.1.1.1.2⟩, Or.inr h.1.1.1.1.1.1.1.1.1.1.2⟩,
      Or.inr h.1.1.1.1.1.1.1.1.1.2⟩, Or.inr h.1.1.1.1.1.1.1.1.2⟩,
      Or.inr h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩,
      fun heq => hw (heq.symm ▸ h.1.1.1.1.1.1.1.1.2)⟩,
      fun heq => hw (heq ▸ h.1.1.1.1.1.1.2)⟩, h.2⟩
    intro p hp; rcases hp with rfl | hp
    · exact ⟨Or.inr h.1.1.1.1.1.1.1.2, Or.inl rfl⟩
    · exact ⟨Or.inr (hedges p hp).1, Or.inr (hedges p hp).2⟩
  | blackC =>
    dsimp only [fApplyOp6, f6Valid]
    simp only [hnd', Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, List.mem_cons,
      decide_eq_true_eq, bne_iff_ne, true_and, true_or, and_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, Or.inr h.1.1.1.1.1.1.1.1.1.1.1.2⟩, Or.inr h.1.1.1.1.1.1.1.1.1.1.2⟩,
      Or.inr h.1.1.1.1.1.1.1.1.1.2⟩, Or.inr h.1.1.1.1.1.1.1.1.2⟩, Or.inr h.1.1.1.1.1.1.1.2⟩,
      h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩,
      fun heq => hw (heq.symm ▸ h.1.1.1.1.1.1.1.2)⟩, fun heq => hw (heq ▸ h.1.1.1.1.1.1.1.1.2)⟩
    intro p hp; rcases hp with rfl | hp
    · exact ⟨Or.inr h.1.1.1.1.1.1.2, Or.inl rfl⟩
    · exact ⟨Or.inr (hedges p hp).1, Or.inr (hedges p hp).2⟩

theorem equiv6TermStep_applyOp6_f6 {H : F6Term} (h : f6Valid H = true) (op : Op6) :
    Equiv6TermStep (applyOp6 (f6ToSixTerm H h) op)
      (f6ToSixTerm (fApplyOp6 H op) (f6Valid_applyOp6 h op)) := by
  have hedges : ∀ p ∈ H.g.edges, p.1 ∈ H.g.verts ∧ p.2 ∈ H.g.verts :=
    fun _ hp => f6Valid_edges h hp
  let hedge : ∀ (p q : Nat) (hp : p ∈ H.g.verts) (hq : q ∈ H.g.verts) (hpq : p ≠ q)
      (hnd : H.g.verts.Nodup) (hnd' : H.g.verts.Nodup),
      GraphIso (addEdgeGraph (fToActive6 H.g hnd) p q hp hq hpq)
        (fToActive6 { H.g with edges := (p, q) :: H.g.edges } hnd') := by
    intro p q hp hq hpq hnd hnd'
    exact GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => by
      dsimp only [addEdgeGraph, fToActive6, fAdj] at hx hy ⊢
      simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
        List.any_eq_true, List.mem_cons, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (⟨⟨⟨hne, hx'⟩, hy'⟩, e, he, hm⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hne, hx'⟩, hy'⟩, e, Or.inr he, hm⟩
        · exact ⟨⟨⟨hpq, hp⟩, hq⟩, (x, y), Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hpq.symm, hq⟩, hp⟩, (y, x), Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨⟨⟨hne, hx'⟩, hy'⟩, e, rfl | he, hm⟩
        · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl ⟨⟨⟨hne, hx'⟩, hy'⟩, e, he, hm⟩)
  let hpend : ∀ (p : Nat) (hp : p ∈ H.g.verts) (hnd : H.g.verts.Nodup)
      (hnd' : (freshNat H.g.verts :: H.g.verts).Nodup),
      GraphIso (addPendantGraph (fToActive6 H.g hnd) p (freshNat H.g.verts) hp (freshNat_not_mem H.g.verts))
        (fToActive6 { verts := freshNat H.g.verts :: H.g.verts, edges := (p, freshNat H.g.verts) :: H.g.edges } hnd') := by
    intro p hp hnd hnd'
    have hw := freshNat_not_mem H.g.verts
    have hpw : p ≠ freshNat H.g.verts := fun heq => hw (heq ▸ hp)
    exact GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => by
      dsimp only [addPendantGraph, fToActive6, fAdj] at hx hy ⊢
      simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, List.mem_cons,
        decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (⟨⟨⟨hne, hx'⟩, hy'⟩, e, he, hm⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hne, Or.inr hx'⟩, Or.inr hy'⟩, e, Or.inr he, hm⟩
        · exact ⟨⟨⟨hpw, Or.inr hp⟩, Or.inl rfl⟩, (x, freshNat H.g.verts), Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hpw.symm, Or.inl rfl⟩, Or.inr hp⟩, (y, freshNat H.g.verts), Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨⟨⟨hne, hx'⟩, hy'⟩, e, rfl | he, hm⟩
        · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · have hxG : x ∈ H.g.verts := by
            rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hedges e he).1
            · exact (hedges e he).2
          have hyG : y ∈ H.g.verts := by
            rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hedges e he).2
            · exact (hedges e he).1
          exact Or.inl ⟨⟨⟨hne, hxG⟩, hyG⟩, e, he, hm⟩)
  have hv := h
  dsimp only [f6Valid] at hv
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    bne_iff_ne] at hv
  have hnd := f6Valid_nodup h
  have ha : H.a ∈ H.g.verts := hv.1.1.1.1.1.1.1.1.2
  have hb : H.b ∈ H.g.verts := hv.1.1.1.1.1.1.1.2
  have hc : H.c ∈ H.g.verts := hv.1.1.1.1.1.1.2
  have hab : H.a ≠ H.b := hv.1.1.2
  have hbc : H.b ≠ H.c := hv.1.2
  have hca : H.c ≠ H.a := hv.2
  have hnd_pend : (freshNat H.g.verts :: H.g.verts).Nodup :=
    List.nodup_cons.mpr ⟨freshNat_not_mem H.g.verts, hnd⟩
  cases op with
  | whiteAB =>
    dsimp only [applyOp6, addEdgeBot6, fApplyOp6, f6ToSixTerm]
    exact Equiv6TermStep.iso (hedge H.a H.b ha hb hab hnd hnd) (fun _ => rfl) (fun _ => rfl)
  | whiteBC =>
    dsimp only [applyOp6, addEdgeBot6, fApplyOp6, f6ToSixTerm]
    exact Equiv6TermStep.iso (hedge H.b H.c hb hc hbc hnd hnd) (fun _ => rfl) (fun _ => rfl)
  | whiteCA =>
    dsimp only [applyOp6, addEdgeBot6, fApplyOp6, f6ToSixTerm]
    exact Equiv6TermStep.iso (hedge H.c H.a hc ha hca hnd hnd) (fun _ => rfl) (fun _ => rfl)
  | blackA  =>
    dsimp only [applyOp6, addPendantBot6, fApplyOp6, f6ToSixTerm]
    refine Equiv6TermStep.iso (hpend H.a ha hnd hnd_pend) (fun _ => rfl) (fun i => ?_)
    rcases i with ⟨iv, hiv⟩; have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  | blackB  =>
    dsimp only [applyOp6, addPendantBot6, fApplyOp6, f6ToSixTerm]
    refine Equiv6TermStep.iso (hpend H.b hb hnd hnd_pend) (fun _ => rfl) (fun i => ?_)
    rcases i with ⟨iv, hiv⟩; have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  | blackC  =>
    dsimp only [applyOp6, addPendantBot6, fApplyOp6, f6ToSixTerm]
    refine Equiv6TermStep.iso (hpend H.c hc hnd hnd_pend) (fun _ => rfl) (fun i => ?_)
    rcases i with ⟨iv, hiv⟩; have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl

def fIsNonTerm6 (H : F6Term) (v : Nat) : Bool :=
  v != H.u1 && v != H.v1 && v != H.w1 && v != H.a && v != H.b && v != H.c

def stepF6Term (H : F6Term) (mv : AtomicMove) : Option F6Term :=
  match mv with
  | .sp0 v =>
    if fIsNonTerm6 H v then (stepFGraph6 H.g mv).map (fun g' => { H with g := g' }) else none
  | .sp1 v _ =>
    if fIsNonTerm6 H v then (stepFGraph6 H.g mv).map (fun g' => { H with g := g' }) else none
  | .sp2 v _ _ =>
    if fIsNonTerm6 H v then (stepFGraph6 H.g mv).map (fun g' => { H with g := g' }) else none
  | .y2d v _ _ _ =>
    if fIsNonTerm6 H v then (stepFGraph6 H.g mv).map (fun g' => { H with g := g' }) else none
  | .d2y _ _ _ _ =>
    (stepFGraph6 H.g mv).map (fun g' => { H with g := g' })

def checkF6Iso (H₁ H₂ : F6Term) (perm : List (Nat × Nat)) : Bool :=
  H₁.g.verts.all (fun x =>
    let y := lookupFwd perm x
    H₂.g.verts.contains y && lookupInv perm y == x) &&
  H₂.g.verts.all (fun y =>
    let x := lookupInv perm y
    H₁.g.verts.contains x && lookupFwd perm x == y) &&
  lookupFwd perm H₁.u1 == H₂.u1 && lookupFwd perm H₁.v1 == H₂.v1 && lookupFwd perm H₁.w1 == H₂.w1 &&
  lookupFwd perm H₁.a  == H₂.a  && lookupFwd perm H₁.b  == H₂.b  && lookupFwd perm H₁.c  == H₂.c  &&
  H₁.g.verts.all (fun x =>
    H₁.g.verts.all (fun y =>
      fAdj H₁.g x y == fAdj H₂.g (lookupFwd perm x) (lookupFwd perm y)))

def checkTermCert6 (H target : F6Term) (rot : Fin 3) (moves : List AtomicMove)
    (perm : List (Nat × Nat)) : Bool :=
  match moves with
  | [] => checkF6Iso H (fRot6Term target rot) perm
  | mv :: rest =>
    match stepF6Term H mv with
    | none => false
    | some H' => checkTermCert6 H' target rot rest perm

private theorem fIsNonTerm6_sound {H : F6Term} (h : f6Valid H = true) {v : Nat}
    (hnt : fIsNonTerm6 H v = true) : IsNonTerm6 (f6ToSixTerm H h) v := by
  dsimp only [fIsNonTerm6] at hnt
  simp only [Bool.and_eq_true, bne_iff_ne] at hnt
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rcases i with ⟨iv, hiv⟩; have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hnt.1.1.1.1.1
    · exact hnt.1.1.1.1.2
    · exact hnt.1.1.1.2
  · rcases i with ⟨iv, hiv⟩; have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hnt.1.1.2
    · exact hnt.1.2
    · exact hnt.2

private theorem stepF6Term_sound {H H' : F6Term} {mv : AtomicMove}
    (h : f6Valid H = true) (hst : stepF6Term H mv = some H') :
    ∃ (h' : f6Valid H' = true), Equiv6Term (f6ToSixTerm H h) (f6ToSixTerm H' h') := by
  have hnd := f6Valid_nodup h
  have hedges : ∀ p ∈ H.g.edges, p.1 ∈ H.g.verts ∧ p.2 ∈ H.g.verts :=
    fun _ hp => f6Valid_edges h hp
  have hv_all := h
  dsimp only [f6Valid] at hv_all
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    bne_iff_ne] at hv_all
  have mk_valid : ∀ (g' : FGraph) (hnd' : g'.verts.Nodup)
      (hed' : ∀ p ∈ g'.edges, p.1 ∈ g'.verts ∧ p.2 ∈ g'.verts)
      (ht : H.u1 ∈ g'.verts ∧ H.v1 ∈ g'.verts ∧ H.w1 ∈ g'.verts ∧
            H.a ∈ g'.verts ∧ H.b ∈ g'.verts ∧ H.c ∈ g'.verts),
      f6Valid { H with g := g' } = true := by
    intro g' hnd' hed' ht
    dsimp only [f6Valid]
    simp only [isNodupBool_of_nodup6 hnd', Bool.and_eq_true, List.all_eq_true,
      List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne, true_and]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hed', ht.1⟩, ht.2.1⟩, ht.2.2.1⟩, ht.2.2.2.1⟩, ht.2.2.2.2.1⟩, ht.2.2.2.2.2⟩,
      hv_all.1.1.1.1.1.2⟩, hv_all.1.1.1.1.2⟩, hv_all.1.1.1.2⟩, hv_all.1.1.2⟩, hv_all.1.2⟩, hv_all.2⟩
  cases mv with
  | sp0 v =>
    dsimp only [stepF6Term, stepFGraph6] at hst
    split at hst
    · rename_i hnt; split at hst
      · rename_i hcond; simp only [Option.map_some, Option.some.injEq] at hst; subst hst
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcond
        have hnt' := fIsNonTerm6_sound h hnt
        have h' : f6Valid { H with g := fDelVertex H.g v } = true := by
          apply mk_valid _ (fDelVertex_nodup6 hnd v)
          · intro p hp; dsimp only [fDelVertex] at hp ⊢
            rcases List.mem_filter.mp hp with ⟨hpE, hpne⟩
            simp only [Bool.and_eq_true, bne_iff_ne] at hpne
            exact ⟨(mem_erase_of_nodup_iff' hnd).mpr ⟨hpne.1, (hedges p hpE).1⟩,
                   (mem_erase_of_nodup_iff' hnd).mpr ⟨hpne.2, (hedges p hpE).2⟩⟩
          · dsimp only [fDelVertex]
            dsimp only [fIsNonTerm6] at hnt; simp only [Bool.and_eq_true, bne_iff_ne] at hnt
            refine ⟨(mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.1.1.1.symm, hv_all.1.1.1.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.2.symm, hv_all.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.2.symm, hv_all.1.1.1.1.1.1.2⟩⟩
        exact ⟨h', ReflTransGen.head
          (Equiv6TermStep.isolated (f6ToSixTerm H h) v hcond.1 hnt' (fHasExactNbrs6_sound hnd hcond.2))
          (ReflTransGen.single (Equiv6TermStep.iso (iso_fDelVertex6 hnd v) (fun _ => rfl) (fun _ => rfl)))⟩
      · cases hst
    · cases hst
  | sp1 v x =>
    dsimp only [stepF6Term, stepFGraph6] at hst
    split at hst
    · rename_i hnt; split at hst
      · rename_i hcond; simp only [Option.map_some, Option.some.injEq] at hst; subst hst
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcond
        have hnt' := fIsNonTerm6_sound h hnt
        have h' : f6Valid { H with g := fDelVertex H.g v } = true := by
          apply mk_valid _ (fDelVertex_nodup6 hnd v)
          · intro p hp; dsimp only [fDelVertex] at hp ⊢
            rcases List.mem_filter.mp hp with ⟨hpE, hpne⟩
            simp only [Bool.and_eq_true, bne_iff_ne] at hpne
            exact ⟨(mem_erase_of_nodup_iff' hnd).mpr ⟨hpne.1, (hedges p hpE).1⟩,
                   (mem_erase_of_nodup_iff' hnd).mpr ⟨hpne.2, (hedges p hpE).2⟩⟩
          · dsimp only [fDelVertex]
            dsimp only [fIsNonTerm6] at hnt; simp only [Bool.and_eq_true, bne_iff_ne] at hnt
            refine ⟨(mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.1.1.1.symm, hv_all.1.1.1.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.2.symm, hv_all.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.2.symm, hv_all.1.1.1.1.1.1.2⟩⟩
        exact ⟨h', ReflTransGen.head
          (Equiv6TermStep.deadEnd (f6ToSixTerm H h) v x hcond.1 hnt' (fHasExactNbrs6_sound hnd hcond.2))
          (ReflTransGen.single (Equiv6TermStep.iso (iso_fDelVertex6 hnd v) (fun _ => rfl) (fun _ => rfl)))⟩
      · cases hst
    · cases hst
  | sp2 v x y =>
    dsimp only [stepF6Term, stepFGraph6] at hst
    split at hst
    · rename_i hnt; split at hst
      · rename_i hcond; simp only [Option.map_some, Option.some.injEq] at hst; subst hst
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at hcond
        have hnt' := fIsNonTerm6_sound h hnt
        have hN := fHasExactNbrs6_sound hnd hcond.2
        have h' : f6Valid { H with g := fDelConnect H.g v [x, y] } = true := by
          apply mk_valid _ (fDelConnect_nodup6 hnd v [x, y])
          · intro p hp; dsimp only [fDelConnect] at hp ⊢
            rcases List.mem_append.mp hp with hp1 | hp2
            · rcases List.mem_filter.mp hp1 with ⟨hpE, hpne⟩
              simp only [Bool.and_eq_true, bne_iff_ne] at hpne
              exact ⟨(mem_erase_of_nodup_iff' hnd).mpr ⟨hpne.1, (hedges p hpE).1⟩,
                     (mem_erase_of_nodup_iff' hnd).mpr ⟨hpne.2, (hedges p hpE).2⟩⟩
            · rcases List.mem_flatMap.mp hp2 with ⟨a, haS, hp3⟩
              rcases List.mem_map.mp hp3 with ⟨b, hbS, rfl⟩
              exact ⟨hasExactNeighbors_subset_erase hN a haS,
                     hasExactNeighbors_subset_erase hN b hbS⟩
          · dsimp only [fDelConnect]
            dsimp only [fIsNonTerm6] at hnt; simp only [Bool.and_eq_true, bne_iff_ne] at hnt
            refine ⟨(mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.1.1.1.symm, hv_all.1.1.1.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.2.symm, hv_all.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.2.symm, hv_all.1.1.1.1.1.1.2⟩⟩
        exact ⟨h', ReflTransGen.head
          (Equiv6TermStep.series (f6ToSixTerm H h) v x y hcond.1.1 hnt' hcond.1.2 hN)
          (ReflTransGen.single (Equiv6TermStep.iso (iso_fDelConnect6 hnd v [x, y] (hasExactNeighbors_subset_erase hN)) (fun _ => rfl) (fun _ => rfl)))⟩
      · cases hst
    · cases hst
  | y2d v x y z =>
    dsimp only [stepF6Term, stepFGraph6] at hst
    split at hst
    · rename_i hnt; split at hst
      · rename_i hcond; simp only [Option.map_some, Option.some.injEq] at hst; subst hst
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at hcond
        have hnt' := fIsNonTerm6_sound h hnt
        have hN := fHasExactNbrs6_sound hnd hcond.2
        have h' : f6Valid { H with g := fDelConnect H.g v [x, y, z] } = true := by
          apply mk_valid _ (fDelConnect_nodup6 hnd v [x, y, z])
          · intro p hp; dsimp only [fDelConnect] at hp ⊢
            rcases List.mem_append.mp hp with hp1 | hp2
            · rcases List.mem_filter.mp hp1 with ⟨hpE, hpne⟩
              simp only [Bool.and_eq_true, bne_iff_ne] at hpne
              exact ⟨(mem_erase_of_nodup_iff' hnd).mpr ⟨hpne.1, (hedges p hpE).1⟩,
                     (mem_erase_of_nodup_iff' hnd).mpr ⟨hpne.2, (hedges p hpE).2⟩⟩
            · rcases List.mem_flatMap.mp hp2 with ⟨a, haS, hp3⟩
              rcases List.mem_map.mp hp3 with ⟨b, hbS, rfl⟩
              exact ⟨hasExactNeighbors_subset_erase hN a haS,
                     hasExactNeighbors_subset_erase hN b hbS⟩
          · dsimp only [fDelConnect]
            dsimp only [fIsNonTerm6] at hnt; simp only [Bool.and_eq_true, bne_iff_ne] at hnt
            refine ⟨(mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.1.1.1.symm, hv_all.1.1.1.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.1.2.symm, hv_all.1.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.1.2.symm, hv_all.1.1.1.1.1.1.1.2⟩,
                    (mem_erase_of_nodup_iff' hnd).mpr ⟨hnt.2.symm, hv_all.1.1.1.1.1.1.2⟩⟩
        exact ⟨h', ReflTransGen.head
          (Equiv6TermStep.wyeDelta (f6ToSixTerm H h) v x y z hcond.1.1.1.1 hnt' hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 hN)
          (ReflTransGen.single (Equiv6TermStep.iso (iso_fDelConnect6 hnd v [x, y, z] (hasExactNeighbors_subset_erase hN)) (fun _ => rfl) (fun _ => rfl)))⟩
      · cases hst
    · cases hst
  | d2y w x y z =>
    dsimp only [stepF6Term, stepFGraph6] at hst
    split at hst
    · rename_i hcond; simp only [Option.map_some, Option.some.injEq] at hst; subst hst
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
        decide_eq_false_iff_not] at hcond
      have h' : f6Valid { H with g := fDeltaWye6 H.g w x y z } = true := by
        apply mk_valid _ (fDeltaWye6_nodup hnd hcond.1.1.1.1.1.1)
        · intro p hp; dsimp only [fDeltaWye6] at hp ⊢
          rcases List.mem_cons.mp hp with rfl | hp1
          · exact ⟨List.mem_cons.mpr (Or.inl rfl), List.mem_cons.mpr (Or.inr hcond.1.1.1.1.1.2)⟩
          · rcases List.mem_cons.mp hp1 with rfl | hp2
            · exact ⟨List.mem_cons.mpr (Or.inl rfl), List.mem_cons.mpr (Or.inr hcond.1.1.1.1.2)⟩
            · rcases List.mem_cons.mp hp2 with rfl | hp3
              · exact ⟨List.mem_cons.mpr (Or.inl rfl), List.mem_cons.mpr (Or.inr hcond.1.1.1.2)⟩
              · have hpE := (List.mem_filter.mp hp3).1
                exact ⟨List.mem_cons.mpr (Or.inr (hedges p hpE).1), List.mem_cons.mpr (Or.inr (hedges p hpE).2)⟩
        · dsimp only [fDeltaWye6]
          exact ⟨List.mem_cons.mpr (Or.inr hv_all.1.1.1.1.1.1.1.1.1.1.1.2),
                 List.mem_cons.mpr (Or.inr hv_all.1.1.1.1.1.1.1.1.1.1.2),
                 List.mem_cons.mpr (Or.inr hv_all.1.1.1.1.1.1.1.1.1.2),
                 List.mem_cons.mpr (Or.inr hv_all.1.1.1.1.1.1.1.1.2),
                 List.mem_cons.mpr (Or.inr hv_all.1.1.1.1.1.1.1.2),
                 List.mem_cons.mpr (Or.inr hv_all.1.1.1.1.1.1.2)⟩
      exact ⟨h', ReflTransGen.head
        (Equiv6TermStep.deltaWye (f6ToSixTerm H h) w x y z
          hcond.1.1.1.1.1.1 hcond.1.1.1.1.1.2 hcond.1.1.1.1.2 hcond.1.1.1.2
          hcond.1.1.2 hcond.1.2 hcond.2)
        (ReflTransGen.single (Equiv6TermStep.iso
          (iso_fDeltaWye6 hnd hcond.1.1.1.1.1.1 hcond.1.1.1.1.1.2 hcond.1.1.1.1.2 hcond.1.1.1.2)
          (fun _ => rfl) (fun _ => rfl)))⟩
    · cases hst

private theorem checkF6Iso_sound {H₁ H₂ : F6Term} (rot : Fin 3) (perm : List (Nat × Nat))
    (h1 : f6Valid H₁ = true) (h2 : f6Valid H₂ = true)
    (hiso : checkF6Iso H₁ (fRot6Term H₂ rot) perm = true) :
    Equiv6TermStep (f6ToSixTerm H₁ h1) (rot6Term (f6ToSixTerm H₂ h2) rot) := by
  dsimp only [checkF6Iso] at hiso
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    beq_iff_eq] at hiso
  rcases hiso with ⟨⟨⟨⟨⟨⟨⟨⟨hfwd, hinv⟩, hu1⟩, hv1⟩, hw1⟩, ha⟩, hb⟩, hc⟩, hadj⟩
  have hrot_verts : (fRot6Term H₂ rot).g.verts = H₂.g.verts := by
    rcases rot with ⟨rv, hrv⟩; have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  have hrot_adj : ∀ x y, fAdj (fRot6Term H₂ rot).g x y = fAdj H₂.g x y := by
    intro x y; rcases rot with ⟨rv, hrv⟩; have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  let e : GraphIso (f6ToSixTerm H₁ h1).G (rot6Term (f6ToSixTerm H₂ h2) rot).G :=
    { toFun := lookupFwd perm
      invFun := lookupInv perm
      left_inv := fun {x} hx => (hfwd x hx).2
      right_inv := fun {y} hy => (hinv y (hrot_verts.symm ▸ hy)).2
      map_mem := fun {x} hx => by
        have hmem := (hfwd x hx).1
        rw [hrot_verts] at hmem
        exact hmem
      inv_mem := fun {y} hy => (hinv y (hrot_verts.symm ▸ hy)).1
      map_adj := fun {x y} hx hy => by
        dsimp only [f6ToSixTerm, rot6Term, fToActive6]
        have hxy := hadj x hx y hy
        rw [hrot_adj] at hxy
        rw [hxy] }
  refine Equiv6TermStep.iso e (fun i => ?_) (fun i => ?_)
  · rcases rot with ⟨rv, hrv⟩; have hrv_c : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
    rcases i with ⟨iv, hiv⟩; have hiv_c : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases hrv_c with rfl | rfl | rfl <;> rcases hiv_c with rfl | rfl | rfl <;>
      dsimp only [e, f6ToSixTerm, rot6Term, fin3Add, fRot6Term] at hu1 hv1 hw1 ⊢ <;> assumption
  · rcases rot with ⟨rv, hrv⟩; have hrv_c : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
    rcases i with ⟨iv, hiv⟩; have hiv_c : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases hrv_c with rfl | rfl | rfl <;> rcases hiv_c with rfl | rfl | rfl <;>
      dsimp only [e, f6ToSixTerm, rot6Term, fin3Add, fRot6Term] at ha hb hc ⊢ <;> assumption

theorem checkTermCert6_sound (H target : F6Term) (rot : Fin 3) (moves : List AtomicMove)
    (perm : List (Nat × Nat)) (h1 : f6Valid H = true) (h2 : f6Valid target = true)
    (hc : checkTermCert6 H target rot moves perm = true) :
    Equiv6Term (f6ToSixTerm H h1) (rot6Term (f6ToSixTerm target h2) rot) := by
  induction moves generalizing H with
  | nil => exact ReflTransGen.single (checkF6Iso_sound rot perm h1 h2 hc)
  | cons mv rest ih =>
    dsimp only [checkTermCert6] at hc
    cases hst : stepF6Term H mv with
    | none => rw [hst] at hc; cases hc
    | some H' =>
      rw [hst] at hc
      rcases stepF6Term_sound h1 hst with ⟨h1', hstep⟩
      exact hstep.trans (ih H' h1' hc)

/-! #### Decidable Toroidal Gluing `fGluePos6` & Isomorphism to `glueTorus6` -/

def fLayerVert6 (H : F6Term) (k : Nat) (s : Fin 3) (r : Nat) (i : Fin 3) : Nat :=
  let b := freshNat H.g.verts
  if r = 0 then
    match i.val with | 0 => H.a | 1 => H.b | _ => H.c
  else if r = k then
    match (i.val + s.val) % 3 with | 0 => H.u1 | 1 => H.v1 | _ => H.w1
  else b + 3 * (r - 1) + i.val

def fGluePos6 (H : F6Term) (k : Nat) (s : Fin 3) : FGraph :=
  let b := freshNat H.g.verts
  let botVerts := (List.range (3 * (k - 1))).map (· + b)
  let botEdges : List (Nat × Nat) :=
    (List.range k).flatMap fun r =>
      let delta := if r % 2 == 0 then 2 else 1
      (List.finRange 3).flatMap fun i =>
        let u := fLayerVert6 H k s r i
        let v1 := fLayerVert6 H k s (r + 1) i
        let v2 := fLayerVert6 H k s (r + 1) ⟨(i.val + delta) % 3, Nat.mod_lt _ (by decide)⟩
        [(u, v1), (u, v2)]
  { verts := H.g.verts ++ botVerts, edges := H.g.edges ++ botEdges }

theorem fGluePos6_nodup {H : F6Term} (h : f6Valid H = true) (k : Nat) (s : Fin 3) :
    (fGluePos6 H k s).verts.Nodup :=
  glueTorus6_nodup (f6ToSixTerm H h) k

def iso_fGluePos6 {H : F6Term} (h : f6Valid H = true) (k : Nat) (s : Fin 3) :
    GraphIso (glueTorus6 (f6ToSixTerm H h) k s)
      (fToActive6 (fGluePos6 H k s) (fGluePos6_nodup h k s)) := by
  have hedges : ∀ p ∈ H.g.edges, p.1 ∈ H.g.verts ∧ p.2 ∈ H.g.verts :=
    fun _ hp => f6Valid_edges h hp
  have hmem_fin3 : ∀ i : Fin 3, i ∈ List.finRange 3 := by
    intro i; rw [List.finRange]; exact List.mem_ofFn.mpr ⟨i, rfl⟩
  refine GraphIso.ofSameVerts (fun _ => Iff.rfl) (fun {x y} hx hy => ?_)
  have hx' : x ∈ H.g.verts ∨ x ∈ (List.range (3 * (k - 1))).map (· + freshNat H.g.verts) :=
    List.mem_append.mp hx
  have hy' : y ∈ H.g.verts ∨ y ∈ (List.range (3 * (k - 1))).map (· + freshNat H.g.verts) :=
    List.mem_append.mp hy
  dsimp only [glueTorus6, fToActive6, fAdj, fGluePos6, f6ToSixTerm]
  simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (⟨⟨⟨hne, hxH⟩, hyH⟩, p, hp, hm⟩ | ⟨hne, r, hr, i, flg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨⟨⟨hne, hx'⟩, hy'⟩, p, Or.inl hp, hm⟩
    · refine ⟨⟨⟨hne, hx'⟩, hy'⟩, ?_⟩
      cases flg
      · exact ⟨(fLayerVert6 H k s r i, fLayerVert6 H k s (r + 1) ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩),
          Or.inr ⟨r, hr, i, hmem_fin3 i, Or.inr rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(fLayerVert6 H k s r i, fLayerVert6 H k s (r + 1) i),
          Or.inr ⟨r, hr, i, hmem_fin3 i, Or.inl rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨⟨⟨hne, hx'⟩, hy'⟩, ?_⟩
      cases flg
      · exact ⟨(fLayerVert6 H k s r i, fLayerVert6 H k s (r + 1) ⟨(i.val + (if r % 2 = 0 then 2 else 1)) % 3, Nat.mod_lt _ (by decide)⟩),
          Or.inr ⟨r, hr, i, hmem_fin3 i, Or.inr rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨(fLayerVert6 H k s r i, fLayerVert6 H k s (r + 1) i),
          Or.inr ⟨r, hr, i, hmem_fin3 i, Or.inl rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨⟨hne, _⟩, _⟩, p, hp | ⟨r, hr, i, _, rfl | rfl⟩, hm⟩
    · have hxH : x ∈ H.g.verts := by
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hedges p hp).1
        · exact (hedges p hp).2
      have hyH : y ∈ H.g.verts := by
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hedges p hp).2
        · exact (hedges p hp).1
      exact Or.inl ⟨⟨⟨hne, hxH⟩, hyH⟩, p, hp, hm⟩
    · right
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne, r, hr, i, true, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hne, r, hr, i, true, Or.inr ⟨rfl, rfl⟩⟩
    · right
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne, r, hr, i, false, Or.inl ⟨rfl, by simp; rfl⟩⟩
      · exact ⟨hne, r, hr, i, false, Or.inr ⟨rfl, by simp; rfl⟩⟩

/-! #### Complete $k = 3$ Minor-Pruned Automaton Tables (`sh = 0, 1, 2`) -/

/-- A transition in the $k = 3$ minor-pruned automaton: either a live target `(tid, rot)` with
an explicit 6-terminal Y-Δ-Y reduction + isomorphism certificate, or a pruned branch with an
explicit glued SP-reduction + $\mathcal{P}_7$ minor branch-set certificate. -/
inductive K3Trans (n : Nat) where
  | live (target : Fin n) (rot : Fin 3) (moves : List AtomicMove) (perm : List (Nat × Nat))
  | pruned (moves : List AtomicMove) (m : PetersenMember) (bs : List (List Nat))
  deriving DecidableEq, Repr

/-- Number of live states in the $k = 3$ pruned automaton for shift `s : Fin 3`. -/
def numLiveK3 (s : Fin 3) : Nat :=
  match s.val with
  | 0 => 37
  | 1 => 37
  | _ => 41

/-- Live automaton states for $k = 3, s = 0$ (37 states, max $V = 5$). -/
def k3State_0 (sid : Fin 37) : F6Term :=
  match sid.val with
  | 0 => ⟨⟨[0, 1, 2], []⟩, 0, 1, 2, 0, 1, 2⟩
  | 1 => ⟨⟨[0, 1, 2], [(1, 2)]⟩, 0, 1, 2, 0, 1, 2⟩
  | 2 => ⟨⟨[0, 1, 2, 3], [(2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 3 => ⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 0, 1, 2, 0, 1, 2⟩
  | 4 => ⟨⟨[0, 1, 2, 3], [(0, 1), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 5 => ⟨⟨[0, 1, 2, 3], [(1, 2), (1, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 6 => ⟨⟨[0, 1, 2, 3], [(1, 2), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 7 => ⟨⟨[0, 1, 2, 3], [(1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 8 => ⟨⟨[0, 1, 2, 3], [(1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 9 => ⟨⟨[0, 1, 2, 3, 4], [(1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 10 => ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 2), (1, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 11 => ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 12 => ⟨⟨[0, 1, 2, 3], [(0, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 13 => ⟨⟨[0, 1, 2, 3, 4], [(0, 1), (1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 14 => ⟨⟨[0, 1, 2, 3], [(1, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 15 => ⟨⟨[0, 1, 2, 3, 4], [(1, 2), (1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 16 => ⟨⟨[0, 1, 2, 3], [(1, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 17 => ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 18 => ⟨⟨[0, 1, 2, 3], [(0, 3), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 19 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 3), (2, 4)]⟩, 0, 1, 2, 3, 1, 4⟩
  | 20 => ⟨⟨[0, 1, 2, 3, 4], [(1, 3), (2, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 21 => ⟨⟨[0, 1, 2, 3, 4], [(1, 3), (2, 4), (3, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 22 => ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 23 => ⟨⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 24 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 2), (1, 3), (2, 4)]⟩, 0, 1, 2, 3, 1, 4⟩
  | 25 => ⟨⟨[0, 1, 2, 3, 4], [(1, 2), (1, 3), (2, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 26 => ⟨⟨[0, 1, 2, 3, 4], [(1, 2), (1, 3), (2, 4), (3, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 27 => ⟨⟨[0, 1, 2, 3], [(0, 3), (1, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 28 => ⟨⟨[0, 1, 2, 3, 4], [(0, 1), (1, 3), (2, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 29 => ⟨⟨[0, 1, 2, 3, 4], [(0, 4), (1, 4), (2, 4), (3, 4)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 30 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 3), (2, 4), (3, 4)]⟩, 0, 1, 2, 3, 1, 4⟩
  | 31 => ⟨⟨[0, 1, 2, 3, 4], [(1, 3), (2, 3), (2, 4), (3, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 32 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 3), (1, 4), (2, 4)]⟩, 0, 1, 2, 3, 4, 2⟩
  | 33 => ⟨⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (1, 3), (2, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 34 => ⟨⟨[0, 1, 2, 3, 4], [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 35 => ⟨⟨[0, 1, 2, 3, 4], [(0, 4), (1, 4), (2, 3), (2, 4), (3, 4)]⟩, 0, 1, 2, 0, 3, 2⟩
  | _ => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 3), (1, 4), (2, 4), (3, 4)]⟩, 0, 1, 2, 3, 4, 2⟩

/-- Glued Y-Δ-Y reduction certificates for all 37 live states at $k = 3, s = 0$. -/
def k3LiveMoves_0 (sid : Fin 37) : List AtomicMove :=
  match sid.val with
  | 0 => [.d2y 9 0 3 6, .y2d 3 1 7 9, .y2d 0 5 7 9, .y2d 6 2 5 9, .d2y 10 1 4 7, .y2d 4 2 8 10, .y2d 1 8 9 10, .y2d 7 5 9 10, .d2y 11 2 5 8, .y2d 2 9 10 11, .y2d 5 9 10 11, .y2d 11 8 9 10, .sp2 10 8 9, .sp1 9 8, .sp0 8]
  | 1 => [.d2y 9 0 3 6, .y2d 3 1 7 9, .y2d 0 5 7 9, .y2d 6 2 5 9, .d2y 10 1 2 9, .d2y 11 5 7 9, .sp2 9 10 11, .y2d 5 2 8 11, .y2d 10 1 2 11, .y2d 7 1 4 11, .d2y 12 1 2 4, .y2d 1 8 11 12, .y2d 2 8 11 12, .y2d 12 4 8 11, .sp2 11 4 8, .sp1 4 8, .sp0 8]
  | 2 => [.y2d 2 3 7 9, .d2y 10 0 4 7, .y2d 4 1 8 10, .d2y 11 0 8 10, .sp2 0 6 11, .y2d 8 1 5 11, .d2y 12 1 10 11, .sp2 10 7 12, .y2d 1 5 9 12, .d2y 13 5 11 12, .sp2 11 6 13, .y2d 12 7 9 13, .y2d 5 3 9 13, .d2y 14 3 6 7, .y2d 3 9 13 14, .y2d 6 9 13 14, .y2d 14 7 9 13, .sp2 13 7 9, .sp1 7 9, .sp0 9]
  | 3 => [.d2y 9 0 3 6, .y2d 3 1 7 9, .y2d 6 2 5 9, .d2y 10 0 1 7, .y2d 0 5 9 10, .y2d 7 4 9 10, .d2y 11 1 4 8, .d2y 12 2 5 8, .sp2 8 11 12, .y2d 5 9 10 12, .y2d 11 1 4 12, .d2y 13 1 2 4, .y2d 2 9 12 13, .d2y 14 1 9 10, .y2d 10 4 12 14, .y2d 1 12 13 14, .d2y 15 4 9 12, .y2d 12 13 14 15, .y2d 9 13 14 15, .y2d 15 4 13 14, .sp2 14 4 13, .sp1 13 4, .sp0 4]
  | 4 => [.y2d 2 3 7 9, .d2y 10 0 4 7, .d2y 11 1 4 8, .sp2 4 10 11, .y2d 10 0 7 11, .y2d 8 0 5 11, .d2y 12 0 1 11, .y2d 1 5 9 12, .y2d 11 5 7 12, .d2y 13 0 5 12, .y2d 12 7 9 13, .y2d 0 6 7 13, .d2y 14 3 5 7, .y2d 3 6 9 14, .y2d 5 9 13 14, .d2y 15 6 7 9, .y2d 6 13 14 15, .y2d 7 13 14 15, .y2d 15 9 13 14, .sp2 14 9 13, .sp1 13 9, .sp0 9]
  | 5 => [.y2d 3 1 4 5, .d2y 10 0 4 7, .y2d 7 2 6 10, .d2y 11 0 6 10, .sp2 0 8 11, .y2d 6 2 9 11, .y2d 10 2 4 11, .d2y 12 1 5 8, .d2y 13 4 8 11, .sp2 8 12 13, .y2d 11 2 9 13, .y2d 12 1 5 13, .d2y 14 1 2 4, .y2d 4 5 13 14, .d2y 15 1 5 9, .y2d 1 13 14 15, .y2d 9 2 13 15, .d2y 16 2 5 13, .y2d 13 14 15 16, .y2d 2 14 15 16, .y2d 16 5 14 15, .sp2 15 5 14, .sp1 14 5, .sp0 5]
  | 6 => [.y2d 3 2 5 6, .d2y 10 0 4 7, .y2d 4 1 8 10, .y2d 0 6 8 10, .y2d 7 2 6 10, .d2y 11 1 2 9, .y2d 9 5 6 11, .d2y 12 1 5 8, .y2d 8 6 10 12, .d2y 13 1 10 12, .sp2 1 11 13, .y2d 12 5 6 13, .y2d 10 2 6 13, .d2y 14 2 5 6, .y2d 2 11 13 14, .y2d 5 11 13 14, .y2d 14 6 11 13, .sp2 13 6 11, .sp1 11 6, .sp0 6]
  | 7 => [.y2d 2 3 7 9, .d2y 10 0 4 7, .y2d 4 1 8 10, .d2y 11 0 8 10, .sp2 0 6 11, .y2d 8 1 5 11, .y2d 10 1 7 11, .d2y 12 1 5 11, .y2d 11 6 7 12, .y2d 5 3 9 12, .d2y 13 1 3 7, .y2d 1 9 12 13, .d2y 14 3 6 9, .y2d 3 12 13 14, .y2d 6 7 12 14, .d2y 15 7 9 12, .y2d 12 13 14 15, .y2d 7 13 14 15, .y2d 15 9 13 14, .sp2 14 9 13, .sp1 13 9, .sp0 9]
  | 8 => [.y2d 1 3 8 9, .d2y 10 0 4 7, .y2d 4 3 8 10, .y2d 0 6 8 10, .y2d 7 2 6 10, .d2y 11 2 3 5, .y2d 5 8 9 11, .d2y 12 2 6 9, .y2d 6 8 10 12, .d2y 13 2 10 12, .sp2 2 11 13, .y2d 12 8 9 13, .y2d 10 3 8 13, .d2y 14 3 8 9, .y2d 3 11 13 14, .y2d 8 11 13 14, .y2d 14 9 11 13, .sp2 13 9 11, .sp1 11 9, .sp0 9]
  | 9 => [.y2d 1 3 9 10, .y2d 2 4 8 10, .d2y 11 0 5 8, .y2d 5 3 9 11, .y2d 0 7 9 11, .d2y 12 3 6 9, .y2d 6 4 10 12, .y2d 3 10 11 12, .d2y 13 4 7 8, .y2d 4 10 12 13, .y2d 8 10 11 13, .d2y 14 7 9 10, .y2d 7 11 13 14, .y2d 9 11 12 14, .d2y 15 10 11 12, .y2d 12 13 14 15, .y2d 11 13 14 15, .y2d 15 10 13 14, .sp2 14 10 13, .sp1 13 10, .sp0 10]
  | 10 => [.y2d 3 1 4 5, .d2y 10 0 1 8, .y2d 8 4 5 10, .d2y 11 0 4 7, .y2d 7 2 6 11, .d2y 12 0 6 11, .sp2 0 10 12, .y2d 6 2 9 12, .y2d 11 2 4 12, .d2y 13 1 5 9, .d2y 14 2 9 12, .sp2 9 13 14, .y2d 12 4 10 14, .y2d 13 1 5 14, .d2y 15 1 2 4, .y2d 2 5 14 15, .d2y 16 1 5 10, .y2d 10 4 14 16, .y2d 1 14 15 16, .d2y 17 4 5 14, .y2d 14 15 16 17, .y2d 4 15 16 17, .y2d 17 5 15 16, .sp2 16 5 15, .sp1 15 5, .sp0 5]
  | 11 => [.y2d 3 2 5 6, .d2y 10 0 4 7, .y2d 4 1 8 10, .y2d 7 2 6 10, .d2y 11 0 1 8, .y2d 0 6 10 11, .y2d 8 5 10 11, .d2y 12 1 2 9, .y2d 9 5 6 12, .d2y 13 1 5 11, .y2d 11 6 10 13, .d2y 14 1 10 13, .sp2 1 12 14, .y2d 13 5 6 14, .d2y 15 2 5 10, .y2d 10 6 14 15, .y2d 2 6 12 15, .d2y 16 5 6 12, .y2d 12 14 15 16, .y2d 5 14 15 16, .y2d 16 6 14 15, .sp2 15 6 14, .sp1 14 6, .sp0 6]
  | 12 => [.y2d 1 3 8 9, .d2y 10 0 4 7, .y2d 4 3 8 10, .y2d 7 2 6 10, .d2y 11 0 2 6, .y2d 0 8 10 11, .y2d 6 9 10 11, .d2y 12 2 3 5, .y2d 5 8 9 12, .d2y 13 2 9 11, .y2d 11 8 10 13, .d2y 14 2 10 13, .sp2 2 12 14, .y2d 13 8 9 14, .d2y 15 3 8 10, .y2d 10 9 14 15, .y2d 3 9 12 15, .d2y 16 8 9 12, .y2d 12 14 15 16, .y2d 8 14 15 16, .y2d 16 9 14 15, .sp2 15 9 14, .sp1 14 9, .sp0 9]
  | 13 => [.y2d 2 4 8 10, .y2d 3 1 5 6, .d2y 11 0 1 9, .y2d 9 5 6 11, .d2y 12 0 5 11, .y2d 11 1 6 12, .d2y 13 0 7 8, .sp2 0 12 13, .d2y 14 4 7 10, .sp2 7 13 14, .y2d 13 8 12 14, .y2d 4 6 8 14, .d2y 15 1 5 6, .y2d 5 8 12 15, .d2y 16 1 12 15, .sp2 1 10 16, .y2d 15 6 8 16, .d2y 17 6 10 14, .y2d 14 8 12 17, .y2d 10 8 16 17, .d2y 18 6 8 12, .y2d 12 16 17 18, .y2d 6 16 17 18, .y2d 18 8 16 17, .sp2 17 8 16, .sp1 16 8, .sp0 8]
  | 14 => [.d2y 10 0 4 7, .y2d 7 2 6 10, .y2d 0 6 8 10, .d2y 11 4 8 10, .sp2 4 3 11, .d2y 12 2 6 10, .sp2 10 11 12, .y2d 11 3 8 12, .d2y 13 6 8 12, .sp2 6 9 13, .y2d 12 2 3 13, .d2y 14 1 2 9, .y2d 1 3 8 14, .y2d 9 5 13 14, .d2y 15 2 3 5, .y2d 2 13 14 15, .d2y 16 3 8 13, .y2d 3 14 15 16, .y2d 8 5 14 16, .d2y 17 5 13 14, .y2d 14 15 16 17, .y2d 13 15 16 17, .y2d 17 5 15 16, .sp2 16 5 15, .sp1 15 5, .sp0 5]
  | 15 => [.y2d 3 1 5 6, .y2d 4 2 6 7, .d2y 11 0 5 8, .y2d 8 2 7 11, .y2d 0 7 9 11, .d2y 12 1 2 10, .y2d 10 6 7 12, .d2y 13 1 5 6, .y2d 5 9 11 13, .y2d 1 9 12 13, .d2y 14 2 6 12, .d2y 15 2 7 11, .sp2 2 14 15, .y2d 11 9 13 15, .y2d 14 6 12 15, .d2y 16 6 7 9, .y2d 7 12 15 16, .d2y 17 6 12 13, .y2d 13 9 15 17, .y2d 6 15 16 17, .d2y 18 9 12 15, .y2d 15 16 17 18, .y2d 12 16 17 18, .y2d 18 9 16 17, .sp2 17 9 16, .sp1 16 9, .sp0 9]
  | 16 => [.d2y 10 0 4 7, .y2d 4 1 8 10, .y2d 0 6 8 10, .d2y 11 6 7 10, .sp2 7 2 11, .d2y 12 1 8 10, .sp2 10 11 12, .y2d 11 2 6 12, .d2y 13 6 8 12, .sp2 8 5 13, .y2d 12 1 2 13, .d2y 14 1 3 5, .y2d 3 2 6 14, .y2d 5 9 13 14, .d2y 15 1 2 9, .y2d 1 13 14 15, .d2y 16 2 6 13, .y2d 2 14 15 16, .y2d 6 9 14 16, .d2y 17 9 13 14, .y2d 14 15 16 17, .y2d 13 15 16 17, .y2d 17 9 15 16, .sp2 16 9 15, .sp1 15 9, .sp0 9]
  | 17 => [.d2y 10 0 1 8, .y2d 1 3 9 10, .y2d 8 4 5 10, .d2y 11 0 4 7, .y2d 7 2 6 11, .d2y 12 0 6 11, .sp2 0 10 12, .y2d 6 2 9 12, .d2y 13 2 11 12, .sp2 11 4 13, .y2d 12 9 10 13, .d2y 14 2 3 5, .d2y 15 2 9 13, .sp2 2 14 15, .y2d 13 4 10 15, .y2d 14 3 5 15, .d2y 16 3 4 5, .y2d 4 10 15 16, .d2y 17 3 9 10, .y2d 3 15 16 17, .y2d 9 5 15 17, .d2y 18 5 10 15, .y2d 15 16 17 18, .y2d 10 16 17 18, .y2d 18 5 16 17, .sp2 17 5 16, .sp1 16 5, .sp0 5]
  | 18 => [.y2d 2 3 7 9, .d2y 10 0 3 6, .y2d 6 7 9 10, .d2y 11 0 4 7, .y2d 4 1 8 11, .d2y 12 0 8 11, .sp2 0 10 12, .y2d 8 1 5 12, .y2d 11 1 7 12, .d2y 13 1 5 12, .y2d 12 7 10 13, .y2d 5 3 9 13, .d2y 14 1 3 7, .y2d 1 9 13 14, .d2y 15 3 9 10, .y2d 10 7 13 15, .y2d 3 13 14 15, .d2y 16 7 9 13, .y2d 13 14 15 16, .y2d 7 14 15 16, .y2d 16 9 14 15, .sp2 15 9 14, .sp1 14 9, .sp0 9]
  | 19 => [.y2d 0 3 8 9, .y2d 2 4 8 10, .d2y 11 1 3 5, .y2d 5 8 9 11, .d2y 12 1 6 9, .y2d 6 4 10 12, .y2d 1 10 11 12, .d2y 13 3 7 8, .y2d 3 9 11 13, .y2d 7 4 10 13, .d2y 14 4 8 13, .d2y 15 4 10 12, .sp2 4 14 15, .y2d 12 9 11 15, .y2d 14 8 13 15, .d2y 16 8 9 11, .y2d 9 13 15 16, .d2y 17 8 10 13, .y2d 8 15 16 17, .y2d 10 11 15 17, .d2y 18 11 13 15, .y2d 15 16 17 18, .y2d 13 16 17 18, .y2d 18 11 16 17, .sp2 17 11 16, .sp1 16 11, .sp0 11]
  | 20 => [.y2d 1 3 9 10, .y2d 4 2 6 7, .d2y 11 0 5 8, .y2d 5 3 9 11, .y2d 0 7 9 11, .y2d 8 2 7 11, .d2y 12 2 3 11, .y2d 11 7 9 12, .d2y 13 2 6 10, .d2y 14 2 7 12, .sp2 2 13 14, .y2d 12 3 9 14, .y2d 13 6 10 14, .d2y 15 3 6 9, .y2d 3 10 14 15, .d2y 16 6 7 10, .y2d 6 14 15 16, .y2d 7 9 14 16, .d2y 17 9 10 14, .y2d 14 15 16 17, .y2d 9 15 16 17, .y2d 17 10 15 16, .sp2 16 10 15, .sp1 15 10, .sp0 10]
  | 21 => [.y2d 1 3 9 10, .y2d 2 4 8 10, .d2y 11 0 5 8, .y2d 5 3 9 11, .y2d 0 7 9 11, .d2y 12 3 4 6, .y2d 6 9 10 12, .d2y 13 3 9 11, .y2d 11 7 8 13, .y2d 3 10 12 13, .d2y 14 4 7 8, .y2d 4 10 12 14, .y2d 8 10 13 14, .d2y 15 7 9 10, .y2d 7 13 14 15, .y2d 9 12 13 15, .d2y 16 10 12 13, .y2d 13 14 15 16, .y2d 12 14 15 16, .y2d 16 10 14 15, .sp2 15 10 14, .sp1 14 10, .sp0 10]
  | 22 => [.d2y 10 0 4 7, .y2d 7 2 6 10, .y2d 4 3 8 10, .d2y 11 0 1 8, .d2y 12 0 6 10, .sp2 0 11 12, .y2d 6 2 9 12, .y2d 11 1 8 12, .d2y 13 1 9 12, .d2y 14 2 5 9, .sp2 9 13 14, .y2d 5 3 8 14, .y2d 13 1 12 14, .d2y 15 2 3 10, .y2d 10 8 12 15, .d2y 16 1 2 14, .d2y 17 2 12 15, .sp2 2 16 17, .y2d 15 3 8 17, .y2d 16 1 14 17, .d2y 18 1 3 8, .y2d 3 14 17 18, .d2y 19 1 12 14, .y2d 12 8 17 19, .y2d 1 17 18 19, .d2y 20 8 14 17, .y2d 17 18 19 20, .y2d 14 18 19 20, .y2d 20 8 18 19, .sp2 19 8 18, .sp1 18 8, .sp0 8]
  | 23 => [.y2d 3 1 5 6, .y2d 4 2 6 7, .d2y 11 0 1 9, .y2d 9 5 6 11, .d2y 12 0 5 8, .y2d 8 2 7 12, .y2d 0 7 11 12, .d2y 13 1 2 10, .y2d 10 6 7 13, .d2y 14 1 5 6, .y2d 5 11 12 14, .y2d 1 11 13 14, .d2y 15 2 6 13, .d2y 16 2 7 12, .sp2 2 15 16, .y2d 12 11 14 16, .y2d 15 6 13 16, .d2y 17 6 7 11, .y2d 7 13 16 17, .d2y 18 6 13 14, .y2d 14 11 16 18, .y2d 6 16 17 18, .d2y 19 11 13 16, .y2d 16 17 18 19, .y2d 13 17 18 19, .y2d 19 11 17 18, .sp2 18 11 17, .sp1 17 11, .sp0 11]
  | 24 => [.y2d 0 3 8 9, .y2d 4 2 6 7, .d2y 11 1 2 10, .y2d 10 6 7 11, .d2y 12 1 3 5, .y2d 5 8 9 12, .d2y 13 1 6 11, .y2d 11 2 7 13, .d2y 14 1 9 12, .sp2 1 13 14, .d2y 15 3 8 12, .sp2 12 14 15, .y2d 14 9 13 15, .y2d 3 7 9 15, .d2y 16 2 6 7, .y2d 6 9 13 16, .d2y 17 2 13 16, .sp2 2 8 17, .y2d 16 7 9 17, .d2y 18 7 8 15, .y2d 15 9 13 18, .y2d 8 9 17 18, .d2y 19 7 9 13, .y2d 13 17 18 19, .y2d 7 17 18 19, .y2d 19 9 17 18, .sp2 18 9 17, .sp1 17 9, .sp0 9]
  | 25 => [.y2d 4 2 6 7, .d2y 11 0 5 8, .y2d 8 2 7 11, .y2d 0 7 9 11, .d2y 12 5 9 11, .sp2 5 3 12, .y2d 11 2 7 12, .d2y 13 1 2 10, .y2d 10 6 7 13, .y2d 1 3 9 13, .d2y 14 2 3 12, .y2d 12 7 9 14, .d2y 15 2 6 13, .d2y 16 2 7 14, .sp2 2 15 16, .y2d 14 3 9 16, .y2d 15 6 13 16, .d2y 17 3 6 9, .y2d 3 13 16 17, .d2y 18 6 7 13, .y2d 6 16 17 18, .y2d 7 9 16 18, .d2y 19 9 13 16, .y2d 16 17 18 19, .y2d 13 17 18 19, .y2d 19 9 17 18, .sp2 18 9 17, .sp1 17 9, .sp0 9]
  | 26 => [.d2y 11 0 5 8, .y2d 0 7 9 11, .y2d 5 3 9 11, .d2y 12 7 8 11, .sp2 8 2 12, .y2d 11 3 9 12, .d2y 13 1 2 10, .y2d 1 3 9 13, .y2d 2 4 12 13, .d2y 14 3 4 6, .y2d 6 9 10 14, .d2y 15 3 9 14, .y2d 3 12 13 15, .y2d 14 4 10 15, .d2y 16 4 7 10, .y2d 7 9 12 16, .d2y 17 4 12 16, .y2d 16 9 10 17, .y2d 4 13 15 17, .d2y 18 9 10 13, .y2d 10 15 17 18, .d2y 19 9 12 15, .y2d 12 13 17 19, .y2d 9 17 18 19, .d2y 20 13 15 17, .y2d 17 18 19 20, .y2d 15 18 19 20, .y2d 20 13 18 19, .sp2 19 13 18, .sp1 18 13, .sp0 13]
  | 27 => [.d2y 10 0 4 7, .y2d 4 1 8 10, .y2d 7 2 6 10, .d2y 11 0 3 6, .d2y 12 0 8 10, .sp2 0 11 12, .y2d 8 1 5 12, .y2d 11 3 6 12, .d2y 13 1 2 10, .y2d 10 6 12 13, .d2y 14 1 5 9, .y2d 5 3 12 14, .y2d 9 2 6 14, .d2y 15 1 3 14, .d2y 16 1 12 13, .sp2 1 15 16, .y2d 13 2 6 16, .y2d 15 3 14 16, .d2y 17 2 3 6, .y2d 2 14 16 17, .d2y 18 3 12 14, .y2d 12 6 16 18, .y2d 3 16 17 18, .d2y 19 6 14 16, .y2d 16 17 18 19, .y2d 14 17 18 19, .y2d 19 6 17 18, .sp2 18 6 17, .sp1 17 6, .sp0 6]
  | 28 => [.y2d 4 2 6 7, .d2y 11 0 1 9, .y2d 1 3 10 11, .y2d 9 5 6 11, .d2y 12 0 5 8, .y2d 8 2 7 12, .y2d 0 7 11 12, .d2y 13 2 7 12, .d2y 14 5 11 12, .sp2 12 13 14, .d2y 15 3 5 6, .sp2 5 14 15, .y2d 14 11 13 15, .d2y 16 2 3 10, .y2d 3 11 15 16, .y2d 2 6 13 16, .d2y 17 6 7 10, .y2d 7 11 13 17, .y2d 10 11 16 17, .d2y 18 6 11 15, .y2d 15 13 16 18, .d2y 19 6 13 17, .y2d 17 11 16 19, .y2d 6 16 18 19, .d2y 20 11 13 16, .y2d 16 18 19 20, .y2d 13 18 19 20, .y2d 20 11 18 19, .sp2 19 11 18, .sp1 18 11, .sp0 11]
  | 29 => [.y2d 2 4 8 10, .y2d 3 4 6 7, .d2y 11 0 5 8, .d2y 12 1 5 9, .sp2 5 11 12, .y2d 11 0 8 12, .y2d 9 0 6 12, .d2y 13 0 8 12, .d2y 14 1 6 12, .sp2 12 13 14, .d2y 15 1 4 10, .sp2 1 14 15, .y2d 14 6 13 15, .d2y 16 0 4 7, .d2y 17 0 6 13, .sp2 0 16 17, .y2d 16 4 7 17, .y2d 13 8 15 17, .d2y 18 6 7 10, .y2d 10 8 15 18, .d2y 19 4 6 17, .d2y 20 6 15 18, .sp2 6 19 20, .y2d 18 7 8 20, .y2d 19 4 17 20, .d2y 21 4 7 8, .y2d 7 17 20 21, .d2y 22 4 15 17, .y2d 15 8 20 22, .y2d 4 20 21 22, .d2y 23 8 17 20, .y2d 20 21 22 23, .y2d 17 21 22 23, .y2d 23 8 21 22, .sp2 22 8 21, .sp1 21 8, .sp0 8]
  | 30 => [.y2d 0 3 8 9, .y2d 2 4 8 10, .d2y 11 1 3 5, .y2d 5 8 9 11, .d2y 12 1 6 9, .y2d 6 4 10 12, .y2d 1 10 11 12, .d2y 13 3 4 7, .y2d 7 8 10 13, .d2y 14 3 8 9, .y2d 9 11 12 14, .y2d 3 11 13 14, .d2y 15 4 8 13, .d2y 16 4 10 12, .sp2 4 15 16, .y2d 12 11 14 16, .y2d 15 8 13 16, .d2y 17 8 10 11, .y2d 10 13 16 17, .d2y 18 8 13 14, .y2d 14 11 16 18, .y2d 8 16 17 18, .d2y 19 11 13 16, .y2d 16 17 18 19, .y2d 13 17 18 19, .y2d 19 11 17 18, .sp2 18 11 17, .sp1 17 11, .sp0 11]
  | 31 => [.y2d 1 3 9 10, .d2y 11 0 5 8, .y2d 5 3 9 11, .y2d 0 7 9 11, .d2y 12 7 8 11, .sp2 8 2 12, .y2d 11 3 9 12, .d2y 13 2 3 12, .y2d 12 7 9 13, .y2d 2 4 10 13, .d2y 14 3 4 6, .y2d 6 9 10 14, .d2y 15 3 9 13, .d2y 16 3 10 14, .sp2 3 15 16, .y2d 15 9 13 16, .d2y 17 9 14 16, .sp2 14 4 17, .y2d 16 10 13 17, .d2y 18 4 7 10, .y2d 4 13 17 18, .y2d 7 9 13 18, .d2y 19 9 10 13, .y2d 13 17 18 19, .y2d 9 17 18 19, .y2d 19 10 17 18, .sp2 18 10 17, .sp1 17 10, .sp0 10]
  | 32 => [.y2d 0 3 8 9, .d2y 11 2 4 6, .y2d 4 1 5 11, .y2d 6 9 10 11, .d2y 12 2 7 8, .y2d 2 10 11 12, .y2d 7 3 10 12, .d2y 13 3 8 12, .y2d 12 10 11 13, .d2y 14 5 8 9, .sp2 8 13 14, .d2y 15 1 3 5, .y2d 5 11 14 15, .d2y 16 1 9 10, .d2y 17 1 11 15, .sp2 1 16 17, .y2d 16 9 10 17, .y2d 15 3 14 17, .d2y 18 3 10 13, .y2d 13 11 14 18, .d2y 19 3 9 17, .d2y 20 3 14 18, .sp2 3 19 20, .y2d 18 10 11 20, .y2d 19 9 17 20, .d2y 21 9 10 11, .y2d 10 17 20 21, .d2y 22 9 14 17, .y2d 14 11 20 22, .y2d 9 20 21 22, .d2y 23 11 17 20, .y2d 20 21 22 23, .y2d 17 21 22 23, .y2d 23 11 21 22, .sp2 22 11 21, .sp1 21 11, .sp0 11]
  | 33 => [.y2d 4 2 6 7, .d2y 11 0 5 8, .y2d 8 2 7 11, .y2d 5 3 9 11, .d2y 12 0 1 9, .y2d 0 7 11 12, .d2y 13 1 2 10, .y2d 10 6 7 13, .y2d 1 3 12 13, .d2y 14 3 6 9, .d2y 15 9 11 12, .sp2 9 14 15, .y2d 14 3 6 15, .d2y 16 2 7 11, .y2d 11 3 15 16, .d2y 17 2 3 16, .y2d 2 6 13 17, .y2d 16 7 15 17, .d2y 18 3 12 13, .y2d 12 7 15 18, .d2y 19 3 6 17, .d2y 20 3 15 18, .sp2 3 19 20, .y2d 18 7 13 20, .y2d 19 6 17 20, .d2y 21 6 7 13, .y2d 13 17 20 21, .d2y 22 6 15 17, .y2d 15 7 20 22, .y2d 6 20 21 22, .d2y 23 7 17 20, .y2d 20 21 22 23, .y2d 17 21 22 23, .y2d 23 7 21 22, .sp2 22 7 21, .sp1 21 7, .sp0 7]
  | 34 => [.d2y 11 0 5 8, .y2d 0 7 9 11, .y2d 5 3 9 11, .d2y 12 7 8 11, .sp2 8 2 12, .y2d 11 3 9 12, .d2y 13 1 2 10, .y2d 1 3 9 13, .y2d 10 6 7 13, .d2y 14 2 3 4, .d2y 15 4 6 7, .sp2 4 14 15, .y2d 14 2 3 15, .d2y 16 2 3 12, .y2d 12 7 9 16, .y2d 2 13 15 16, .d2y 17 3 6 9, .y2d 6 13 15 17, .d2y 18 3 13 16, .d2y 19 3 15 17, .sp2 3 18 19, .y2d 17 9 13 19, .y2d 18 13 16 19, .d2y 20 7 9 13, .y2d 7 15 16 20, .y2d 9 16 19 20, .d2y 21 13 15 16, .y2d 16 19 20 21, .y2d 15 19 20 21, .y2d 21 13 19 20, .sp2 20 13 19, .sp1 19 13, .sp0 13]
  | 35 => [.y2d 1 4 9 10, .d2y 11 0 5 8, .y2d 8 2 7 11, .y2d 5 3 9 11, .d2y 12 0 4 9, .d2y 13 0 7 11, .sp2 0 12 13, .y2d 7 2 10 13, .y2d 12 4 9 13, .d2y 14 2 3 6, .y2d 6 9 10 14, .d2y 15 2 10 14, .y2d 14 3 9 15, .d2y 16 2 11 13, .y2d 11 3 9 16, .y2d 2 4 15 16, .d2y 17 3 4 9, .y2d 3 15 16 17, .d2y 18 4 10 13, .y2d 13 9 16 18, .y2d 10 9 15 18, .d2y 19 4 15 17, .y2d 17 9 16 19, .y2d 4 16 18 19, .d2y 20 9 15 16, .y2d 16 18 19 20, .y2d 15 18 19 20, .y2d 20 9 18 19, .sp2 19 9 18, .sp1 18 9, .sp0 9]
  | _ => [.y2d 0 3 8 9, .d2y 11 2 6 10, .y2d 6 4 9 11, .y2d 10 1 7 11, .d2y 12 2 4 11, .y2d 2 7 8 12, .d2y 13 1 9 11, .d2y 14 7 11 12, .sp2 11 13 14, .y2d 13 1 9 14, .y2d 12 4 8 14, .d2y 15 1 3 7, .y2d 7 8 14 15, .d2y 16 1 4 9, .d2y 17 1 14 15, .sp2 1 16 17, .y2d 15 3 8 17, .y2d 16 4 9 17, .d2y 18 3 4 5, .y2d 5 8 9 18, .d2y 19 3 8 17, .d2y 20 3 9 18, .sp2 3 19 20, .y2d 18 4 8 20, .d2y 21 8 19 20, .sp2 19 17 21, .y2d 20 4 9 21, .d2y 22 4 8 14, .y2d 14 9 17 22, .y2d 8 9 21 22, .d2y 23 4 9 17, .y2d 17 21 22 23, .y2d 4 21 22 23, .y2d 23 9 21 22, .sp2 22 9 21, .sp1 21 9, .sp0 9]

/-- Transitions (live or pruned) for $k = 3, s = 0$ (37 × 6 = 222 entries). -/
def k3Trans_0 (sid : Fin 37) (op : Op6) : K3Trans 37 :=
  match sid.val, op with
  | 0, .whiteAB => .live ⟨1, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0)]
  | 0, .whiteBC => .live ⟨1, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 0, .whiteCA => .live ⟨1, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1)]
  | 0, .blackA => .live ⟨2, by decide⟩ ⟨2, by decide⟩ [] [(3, 3), (0, 2), (1, 0), (2, 1)]
  | 0, .blackB => .live ⟨2, by decide⟩ ⟨1, by decide⟩ [] [(3, 3), (0, 1), (1, 2), (2, 0)]
  | 0, .blackC => .live ⟨2, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 1, .whiteAB => .live ⟨3, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 1, .whiteBC => .live ⟨1, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 1, .whiteCA => .live ⟨3, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1)]
  | 1, .blackA => .live ⟨4, by decide⟩ ⟨2, by decide⟩ [] [(3, 3), (0, 2), (1, 0), (2, 1)]
  | 1, .blackB => .live ⟨5, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 1, .blackC => .live ⟨6, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 2, .whiteAB => .live ⟨4, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 2, .whiteBC => .live ⟨7, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 2, .whiteCA => .live ⟨8, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3)]
  | 2, .blackA => .live ⟨9, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 2, .blackB => .live ⟨9, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 2, .blackC => .live ⟨2, by decide⟩ ⟨0, by decide⟩ [.sp2 3 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 3, .whiteAB => .live ⟨3, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 3, .whiteBC => .live ⟨3, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 3, .whiteCA => .pruned [] .k6 [[0], [1], [2], [3, 6], [4, 7], [5, 8]]
  | 3, .blackA => .pruned [] .p7 [[0], [4], [9], [1], [2, 7], [5, 8], [3, 6]]
  | 3, .blackB => .live ⟨10, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 3, .blackC => .live ⟨11, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 4, .whiteAB => .live ⟨4, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 4, .whiteBC => .pruned [] .p7 [[3], [4], [9], [1], [0, 6], [5, 8], [2, 7]]
  | 4, .whiteCA => .live ⟨12, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3)]
  | 4, .blackA => .pruned [] .p7 [[0], [5], [3, 6], [4, 7], [1, 10], [2, 8], [9]]
  | 4, .blackB => .live ⟨13, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 4, .blackC => .live ⟨4, by decide⟩ ⟨0, by decide⟩ [.sp2 3 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 5, .whiteAB => .pruned [] .k331 [[1], [5], [2], [3], [0, 6, 9], [8], [4, 7]]
  | 5, .whiteBC => .live ⟨14, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 5, .whiteCA => .pruned [] .p7 [[1], [5], [7], [2], [0, 8], [6, 9], [3, 4]]
  | 5, .blackA => .pruned [] .p7 [[1], [6], [4, 7], [0, 9], [2, 8], [3, 5], [10]]
  | 5, .blackB => .live ⟨5, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 5, .blackC => .live ⟨15, by decide⟩ ⟨0, by decide⟩ [] [(4, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 6, .whiteAB => .live ⟨11, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 6, .whiteBC => .live ⟨16, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 6, .whiteCA => .live ⟨17, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3)]
  | 6, .blackA => .live ⟨13, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 6, .blackB => .live ⟨15, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 6, .blackC => .live ⟨6, by decide⟩ ⟨0, by decide⟩ [.sp2 3 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 7, .whiteAB => .pruned [] .p7 [[3], [4], [9], [1], [0, 6], [5, 8], [2, 7]]
  | 7, .whiteBC => .live ⟨7, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 7, .whiteCA => .live ⟨18, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 7, .blackA => .pruned [] .p7 [[3], [10], [0, 9], [4, 7], [1, 5], [2, 8], [6]]
  | 7, .blackB => .pruned [] .k331 [[1], [6], [3], [10], [0, 7, 9], [4, 5], [2, 8]]
  | 7, .blackC => .live ⟨16, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 8, .whiteAB => .live ⟨18, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 3)]
  | 8, .whiteBC => .live ⟨8, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 8, .whiteCA => .live ⟨12, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 8, .blackA => .live ⟨19, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 8, .blackB => .live ⟨14, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 8, .blackC => .live ⟨20, by decide⟩ ⟨0, by decide⟩ [] [(4, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 9, .whiteAB => .pruned [] .p7 [[3], [9], [2, 8], [0, 7], [1, 10], [4, 6], [5]]
  | 9, .whiteBC => .live ⟨21, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 9, .whiteCA => .live ⟨19, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)]
  | 9, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 9, .blackB => .live ⟨9, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 9, .blackC => .live ⟨9, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 10, .whiteAB => .pruned [] .p7 [[3], [8], [6, 9], [0], [1], [2, 7, 4], [5]]
  | 10, .whiteBC => .live ⟨22, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 10, .whiteCA => .pruned [] .k6 [[0], [1], [2], [5, 8], [6, 9], [3, 4, 7]]
  | 10, .blackA => .pruned [] .p7 [[0], [10], [3, 5], [1], [2, 8], [6, 9], [4, 7]]
  | 10, .blackB => .live ⟨10, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 10, .blackC => .live ⟨23, by decide⟩ ⟨0, by decide⟩ [] [(4, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 11, .whiteAB => .live ⟨11, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 11, .whiteBC => .pruned [] .p7 [[3], [4], [9], [1], [0, 6], [2, 7], [5, 8]]
  | 11, .whiteCA => .pruned [] .k6 [[0], [1], [2, 3], [4, 7], [5, 8], [6, 9]]
  | 11, .blackA => .pruned [] .p7 [[0], [5], [3, 6], [1], [2, 8], [4, 7, 10], [9]]
  | 11, .blackB => .live ⟨23, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 11, .blackC => .live ⟨11, by decide⟩ ⟨0, by decide⟩ [.sp2 3 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 12, .whiteAB => .pruned [] .k6 [[0], [2], [3], [4, 7], [5, 8], [1, 9, 6]]
  | 12, .whiteBC => .live ⟨12, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 12, .whiteCA => .live ⟨12, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 12, .blackA => .live ⟨24, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 12, .blackB => .pruned [] .p7 [[6], [8], [1, 3], [2], [0, 9], [7, 10], [4, 5]]
  | 12, .blackC => .pruned [] .k6 [[2], [4, 6], [0, 9], [1, 10], [3, 5], [7, 8]]
  | 13, .whiteAB => .pruned [] .p7 [[3], [7], [9], [0], [1, 10], [2, 8, 5], [4, 6]]
  | 13, .whiteBC => .pruned [] .p7 [[1], [5], [4, 7], [0], [6, 9], [2, 8, 10], [3]]
  | 13, .whiteCA => .live ⟨24, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)]
  | 13, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 13, .blackB => .live ⟨13, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 13, .blackC => .live ⟨13, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 14, .whiteAB => .pruned [] .p7 [[1], [5], [4, 7], [2], [3], [0, 6, 9], [8]]
  | 14, .whiteBC => .live ⟨14, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 14, .whiteCA => .pruned [] .p7 [[1], [5], [7], [2], [0, 8], [3, 4], [6, 9]]
  | 14, .blackA => .pruned [] .p7 [[1], [6], [8], [2], [3, 5], [4, 7, 10], [0, 9]]
  | 14, .blackB => .live ⟨14, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 14, .blackC => .live ⟨25, by decide⟩ ⟨0, by decide⟩ [] [(4, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 15, .whiteAB => .pruned [] .p7 [[3], [9], [2, 8], [0, 7], [1, 10], [4, 6], [5]]
  | 15, .whiteBC => .live ⟨26, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 15, .whiteCA => .pruned [] .p7 [[4], [8], [1, 9], [0], [7, 10], [3, 5, 6], [2]]
  | 15, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 15, .blackB => .live ⟨15, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 15, .blackC => .live ⟨15, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 16, .whiteAB => .pruned [] .p7 [[3], [4], [9], [1], [0, 6], [2, 7], [5, 8]]
  | 16, .whiteBC => .live ⟨16, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 16, .whiteCA => .live ⟨27, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 16, .blackA => .pruned [] .p7 [[3], [10], [0, 9], [1], [2, 8], [4, 5, 7], [6]]
  | 16, .blackB => .pruned [] .p7 [[3], [9], [10], [1], [4, 6], [2, 8, 5], [0, 7]]
  | 16, .blackC => .live ⟨16, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 17, .whiteAB => .live ⟨27, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 3)]
  | 17, .whiteBC => .live ⟨17, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 17, .whiteCA => .pruned [] .k6 [[0], [2], [1, 3], [4, 7], [5, 8], [6, 9]]
  | 17, .blackA => .pruned [] .p7 [[3], [10], [0, 8], [2], [6, 9], [4, 5, 7], [1]]
  | 17, .blackB => .live ⟨22, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 17, .blackC => .live ⟨28, by decide⟩ ⟨0, by decide⟩ [] [(4, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 18, .whiteAB => .pruned [] .k6 [[0], [1], [3], [5, 8], [6, 9], [2, 7, 4]]
  | 18, .whiteBC => .live ⟨18, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 18, .whiteCA => .live ⟨18, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 18, .blackA => .pruned [] .k6 [[3], [4, 7], [0, 9], [1, 5], [2, 8], [6, 10]]
  | 18, .blackB => .pruned [] .p7 [[1], [6], [2, 8], [3], [0, 9], [7, 10], [4, 5]]
  | 18, .blackC => .live ⟨29, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 19, .whiteAB => .live ⟨19, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 19, .whiteBC => .pruned [] .p7 [[4], [5], [10], [1], [3, 7], [0, 9, 6], [2, 8]]
  | 19, .whiteCA => .live ⟨30, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 19, .blackA => .pruned [] .p7 [[6], [0, 3], [4, 7], [5, 8], [1, 11], [2, 9], [10]]
  | 19, .blackB => .pruned [] .k6 [[5, 6], [0, 10], [1, 11], [2, 9], [3, 8], [4, 7]]
  | 19, .blackC => .live ⟨19, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 20, .whiteAB => .pruned [] .k6 [[3], [0, 7], [1, 10], [2, 8], [4, 6], [5, 9]]
  | 20, .whiteBC => .live ⟨31, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 20, .whiteCA => .live ⟨32, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3), (4, 4)]
  | 20, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 20, .blackB => .live ⟨25, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 20, .blackC => .live ⟨20, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 21, .whiteAB => .pruned [] .p7 [[4], [5], [1, 10], [3], [0, 7], [6, 9], [2, 8]]
  | 21, .whiteBC => .live ⟨21, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 21, .whiteCA => .live ⟨30, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)]
  | 21, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 21, .blackB => .pruned [] .k331 [[4], [11], [7], [1, 3], [0, 8, 10], [2, 9], [5, 6]]
  | 21, .blackC => .live ⟨31, by decide⟩ ⟨0, by decide⟩ [.y2d 4 2 3 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 22, .whiteAB => .pruned [] .k6 [[0], [1], [3], [2, 7], [4, 8], [5, 9, 6]]
  | 22, .whiteBC => .live ⟨22, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 22, .whiteCA => .pruned [] .k6 [[0], [1], [2], [3, 4], [5, 8], [6, 7, 9]]
  | 22, .blackA => .pruned [] .k6 [[1], [2], [0, 8], [3, 5], [6, 9], [4, 7, 10]]
  | 22, .blackB => .live ⟨22, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 22, .blackC => .live ⟨33, by decide⟩ ⟨0, by decide⟩ [] [(4, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 23, .whiteAB => .pruned [] .p7 [[3], [9], [7, 10], [0], [1], [2, 8, 5], [6]]
  | 23, .whiteBC => .pruned [] .k6 [[1], [0, 7], [2, 8], [3, 4], [5, 9], [6, 10]]
  | 23, .whiteCA => .pruned [] .k6 [[0], [1], [2, 4], [6, 9], [7, 10], [3, 5, 8]]
  | 23, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 23, .blackB => .live ⟨23, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 23, .blackC => .live ⟨23, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 24, .whiteAB => .live ⟨24, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 24, .whiteBC => .pruned [] .p7 [[4], [5], [10], [1], [2, 8], [3, 7], [6, 9]]
  | 24, .whiteCA => .pruned [] .k6 [[1], [3], [2, 4], [5, 8], [7, 10], [0, 9, 6]]
  | 24, .blackA => .pruned [] .p7 [[6], [0, 3], [4, 7], [1], [2, 9], [5, 8, 11], [10]]
  | 24, .blackB => .pruned [] .k6 [[1], [5, 6], [0, 10], [2, 9], [3, 8], [7, 11]]
  | 24, .blackC => .live ⟨24, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 25, .whiteAB => .pruned [] .k6 [[3], [0, 7], [1, 10], [2, 8], [4, 6], [5, 9]]
  | 25, .whiteBC => .live ⟨34, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 25, .whiteCA => .pruned [] .k6 [[2], [0, 4], [1, 9], [3, 6], [5, 8], [7, 10]]
  | 25, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 25, .blackB => .live ⟨25, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 25, .blackC => .live ⟨25, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 26, .whiteAB => .pruned [] .p7 [[4], [5], [1, 10], [3], [0, 7], [6, 9], [2, 8]]
  | 26, .whiteBC => .live ⟨26, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 26, .whiteCA => .pruned [] .k6 [[4], [0, 9], [1, 2], [3, 5], [6, 10], [7, 8]]
  | 26, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 26, .blackB => .pruned [] .k6 [[5, 6], [0, 8], [1, 10], [2, 9], [3, 4], [7, 11]]
  | 26, .blackC => .live ⟨34, by decide⟩ ⟨0, by decide⟩ [.y2d 4 2 3 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 27, .whiteAB => .pruned [] .k6 [[0], [1], [3], [2, 7], [6, 9], [4, 8, 5]]
  | 27, .whiteBC => .live ⟨27, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 27, .whiteCA => .live ⟨27, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 27, .blackA => .pruned [] .k6 [[1], [3], [0, 9], [2, 8], [6, 10], [4, 5, 7]]
  | 27, .blackB => .pruned [] .k6 [[0], [3], [1, 9], [2, 8], [7, 10], [4, 5, 6]]
  | 27, .blackC => .live ⟨35, by decide⟩ ⟨2, by decide⟩ [.d2y 5 1 2 3, .y2d 3 0 4 5] [(5, 4), (4, 3), (0, 2), (1, 0), (2, 1)]
  | 28, .whiteAB => .pruned [] .k6 [[0], [3], [1, 10], [2, 8], [5, 9], [4, 6, 7]]
  | 28, .whiteBC => .pruned [] .k6 [[3], [0, 1], [2, 10], [4, 7], [5, 8], [6, 9]]
  | 28, .whiteCA => .pruned [] .k6 [[0], [1, 3], [2, 4], [5, 8], [6, 9], [7, 10]]
  | 28, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 28, .blackB => .live ⟨33, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 28, .blackC => .live ⟨28, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 29, .whiteAB => .pruned [] .k6 [[0], [1], [2, 4], [5, 8], [7, 10], [3, 6, 9]]
  | 29, .whiteBC => .pruned [] .k6 [[1], [0, 4], [2, 10], [3, 7], [5, 8], [6, 9]]
  | 29, .whiteCA => .live ⟨35, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3), (4, 4)]
  | 29, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 6], [2, 9], [3, 4], [7, 11]]
  | 29, .blackB => .pruned [] .p7 [[4], [6], [8], [0], [2, 9], [1, 10, 11], [5, 7, 3]]
  | 29, .blackC => .live ⟨29, by decide⟩ ⟨0, by decide⟩ [.sp2 3 4 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 30, .whiteAB => .live ⟨30, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 30, .whiteBC => .pruned [] .k6 [[1], [3], [4], [7, 10], [0, 9, 6], [2, 8, 5]]
  | 30, .whiteCA => .live ⟨30, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 30, .blackA => .pruned [] .k6 [[5, 8], [0, 3], [1, 11], [2, 9], [4, 7], [6, 10]]
  | 30, .blackB => .pruned [] .k6 [[3], [5, 6], [0, 10], [1, 11], [4, 7], [8, 9]]
  | 30, .blackC => .pruned [] .p7 [[8], [0, 10], [2, 4], [3], [1, 11], [6, 9], [5, 7]]
  | 31, .whiteAB => .pruned [] .k6 [[3], [0, 7], [1, 10], [2, 8], [4, 6], [5, 9]]
  | 31, .whiteBC => .live ⟨31, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 31, .whiteCA => .live ⟨36, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3), (4, 4)]
  | 31, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 31, .blackB => .pruned [] .p7 [[3], [6], [11], [5, 7], [1, 10], [0, 8, 4], [2, 9]]
  | 31, .blackC => .live ⟨31, by decide⟩ ⟨0, by decide⟩ [.y2d 4 2 3 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 32, .whiteAB => .live ⟨36, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 32, .whiteBC => .live ⟨32, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 32, .whiteCA => .pruned [] .k6 [[2], [3], [1, 10], [4, 5], [7, 8], [0, 9, 6]]
  | 32, .blackA => .pruned [] .k6 [[5, 6], [0, 9], [1, 3], [2, 4], [7, 10], [8, 11]]
  | 32, .blackB => .pruned [] .k6 [[5, 6], [0, 10], [1, 4], [2, 9], [3, 8], [7, 11]]
  | 32, .blackC => .pruned [] .k6 [[5, 7], [0, 10], [1, 11], [2, 9], [3, 8], [4, 6]]
  | 33, .whiteAB => .pruned [] .k6 [[0], [1], [3], [2, 8], [5, 9], [6, 10, 7]]
  | 33, .whiteBC => .pruned [] .k6 [[1], [2], [3], [6, 10], [0, 7, 4], [5, 8, 9]]
  | 33, .whiteCA => .pruned [] .k6 [[0], [1], [2, 4], [3, 5], [6, 9], [7, 8, 10]]
  | 33, .blackA => .pruned [] .k6 [[1], [2], [0, 9], [3, 6], [5, 8, 11], [4, 7, 10]]
  | 33, .blackB => .live ⟨33, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 33, .blackC => .live ⟨33, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 34, .whiteAB => .pruned [] .k6 [[3], [0, 7], [1, 10], [2, 8], [4, 6], [5, 9]]
  | 34, .whiteBC => .live ⟨34, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 34, .whiteCA => .pruned [] .k6 [[2], [3], [4], [6, 10], [0, 9, 1], [5, 8, 7]]
  | 34, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 34, .blackB => .pruned [] .k6 [[5, 6], [0, 8], [1, 10], [2, 9], [3, 4], [7, 11]]
  | 34, .blackC => .live ⟨34, by decide⟩ ⟨0, by decide⟩ [.y2d 4 2 3 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 35, .whiteAB => .pruned [] .k6 [[0], [3], [1, 4], [2, 8], [5, 9], [6, 10, 7]]
  | 35, .whiteBC => .live ⟨35, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 35, .whiteCA => .pruned [] .k6 [[0], [2], [1, 4], [3, 5], [6, 9], [7, 8, 10]]
  | 35, .blackA => .pruned [] .k6 [[2], [0, 9], [1, 4], [3, 6], [7, 10], [5, 8, 11]]
  | 35, .blackB => .live ⟨35, by decide⟩ ⟨0, by decide⟩ [.y2d 3 2 4 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 35, .blackC => .pruned [] .k6 [[2], [5, 8], [0, 4], [1, 11], [3, 7], [6, 9, 10]]
  | _, .whiteAB => .live ⟨36, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | _, .whiteBC => .live ⟨36, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | _, .whiteCA => .pruned [] .k6 [[2], [3], [4], [1, 10], [0, 9, 6], [5, 8, 7]]
  | _, .blackA => .pruned [] .k6 [[2], [4], [1, 11], [7, 10], [5, 6, 8], [0, 3, 9]]
  | _, .blackB => .pruned [] .k6 [[3], [5, 6], [0, 9], [1, 10], [2, 4], [7, 11, 8]]
  | _, .blackC => .pruned [] .k6 [[3], [4], [1, 11], [6, 10], [5, 7, 8], [0, 9, 2]]

/-- Live automaton states for $k = 3, s = 1$ (37 states, max $V = 5$). -/
def k3State_1 (sid : Fin 37) : F6Term :=
  match sid.val with
  | 0 => ⟨⟨[0, 1, 2], []⟩, 0, 1, 2, 0, 1, 2⟩
  | 1 => ⟨⟨[0, 1, 2], [(1, 2)]⟩, 0, 1, 2, 0, 1, 2⟩
  | 2 => ⟨⟨[0, 1, 2, 3], [(2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 3 => ⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 0, 1, 2, 0, 1, 2⟩
  | 4 => ⟨⟨[0, 1, 2, 3], [(0, 1), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 5 => ⟨⟨[0, 1, 2, 3], [(1, 2), (1, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 6 => ⟨⟨[0, 1, 2, 3], [(1, 2), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 7 => ⟨⟨[0, 1, 2, 3], [(1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 8 => ⟨⟨[0, 1, 2, 3], [(1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 9 => ⟨⟨[0, 1, 2, 3, 4], [(1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 10 => ⟨⟨[0, 1, 2, 3], [(0, 2), (1, 2), (1, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 11 => ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 2), (1, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 12 => ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 13 => ⟨⟨[0, 1, 2, 3, 4], [(0, 2), (1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 14 => ⟨⟨[0, 1, 2, 3], [(0, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 15 => ⟨⟨[0, 1, 2, 3], [(1, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 16 => ⟨⟨[0, 1, 2, 3, 4], [(1, 2), (1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 17 => ⟨⟨[0, 1, 2, 3], [(1, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 18 => ⟨⟨[0, 1, 2, 3], [(0, 3), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 19 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 20 => ⟨⟨[0, 1, 2, 3, 4], [(1, 3), (1, 4), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 21 => ⟨⟨[0, 1, 2, 3, 4], [(1, 3), (2, 4), (3, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 22 => ⟨⟨[0, 1, 2, 3, 4], [(0, 2), (1, 2), (1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 23 => ⟨⟨[0, 1, 2, 3], [(0, 2), (1, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 24 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 2), (1, 4), (2, 3)]⟩, 0, 1, 2, 3, 4, 2⟩
  | 25 => ⟨⟨[0, 1, 2, 3], [(0, 3), (1, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 26 => ⟨⟨[0, 1, 2, 3, 4], [(0, 2), (1, 3), (1, 4), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 27 => ⟨⟨[0, 1, 2, 3, 4], [(1, 2), (1, 3), (2, 4), (3, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 28 => ⟨⟨[0, 1, 2, 3, 4], [(1, 2), (1, 3), (1, 4), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 29 => ⟨⟨[0, 1, 2, 3, 4], [(0, 4), (1, 4), (2, 4), (3, 4)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 30 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 3), (2, 4), (3, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 31 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 4), (2, 3), (2, 4)]⟩, 0, 1, 2, 3, 1, 4⟩
  | 32 => ⟨⟨[0, 1, 2, 3, 4], [(1, 3), (1, 4), (2, 4), (3, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 33 => ⟨⟨[0, 1, 2, 3, 4], [(0, 2), (1, 2), (1, 3), (1, 4), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 34 => ⟨⟨[0, 1, 2, 3, 4], [(0, 4), (1, 4), (2, 3), (2, 4), (3, 4)]⟩, 0, 1, 2, 3, 1, 2⟩
  | 35 => ⟨⟨[0, 1, 2, 3, 4], [(1, 2), (1, 3), (1, 4), (2, 4), (3, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | _ => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 4), (2, 3), (2, 4), (3, 4)]⟩, 0, 1, 2, 3, 1, 4⟩

/-- Glued Y-Δ-Y reduction certificates for all 37 live states at $k = 3, s = 1$. -/
def k3LiveMoves_1 (sid : Fin 37) : List AtomicMove :=
  match sid.val with
  | 0 => [.d2y 9 0 3 6, .y2d 0 5 8 9, .y2d 3 1 7 9, .y2d 6 1 5 9, .d2y 10 1 4 7, .y2d 1 5 9 10, .y2d 4 2 8 10, .y2d 7 2 9 10, .d2y 11 2 5 8, .y2d 2 9 10 11, .y2d 5 9 10 11, .y2d 11 8 9 10, .sp2 10 8 9, .sp1 9 8, .sp0 8]
  | 1 => [.d2y 9 0 3 6, .y2d 0 5 8 9, .y2d 3 1 7 9, .y2d 6 1 5 9, .d2y 10 1 2 5, .d2y 11 5 8 9, .sp2 5 10 11, .y2d 9 1 7 11, .y2d 10 1 2 11, .y2d 8 2 4 11, .d2y 12 1 2 4, .y2d 1 7 11 12, .y2d 2 7 11 12, .y2d 12 4 7 11, .sp2 11 4 7, .sp1 4 7, .sp0 7]
  | 2 => [.y2d 2 3 8 9, .d2y 10 0 4 7, .y2d 0 6 9 10, .y2d 4 1 8 10, .y2d 7 1 6 10, .d2y 11 1 5 8, .y2d 1 6 10 11, .y2d 5 3 9 11, .d2y 12 3 6 9, .y2d 3 8 11 12, .y2d 6 10 11 12, .d2y 13 8 9 10, .y2d 10 11 12 13, .y2d 8 11 12 13, .y2d 13 9 11 12, .sp2 12 9 11, .sp1 11 9, .sp0 9]
  | 3 => [.d2y 9 0 3 6, .y2d 3 1 7 9, .y2d 6 1 5 9, .d2y 10 0 1 9, .y2d 0 5 8 10, .y2d 9 5 7 10, .d2y 11 1 4 7, .d2y 12 2 4 8, .sp2 4 11 12, .y2d 8 5 10 12, .y2d 11 1 7 12, .d2y 13 1 2 5, .y2d 2 7 12 13, .d2y 14 1 7 10, .y2d 10 5 12 14, .y2d 1 12 13 14, .d2y 15 5 7 12, .y2d 12 13 14 15, .y2d 5 13 14 15, .y2d 15 7 13 14, .sp2 14 7 13, .sp1 13 7, .sp0 7]
  | 4 => [.y2d 2 3 8 9, .d2y 10 0 4 7, .y2d 4 1 8 10, .y2d 7 1 6 10, .d2y 11 0 1 10, .y2d 0 6 9 11, .y2d 10 6 8 11, .d2y 12 1 5 8, .y2d 1 6 11 12, .d2y 13 3 5 9, .sp2 5 12 13, .y2d 3 6 8 13, .d2y 14 6 9 11, .y2d 11 8 12 14, .y2d 9 8 13 14, .d2y 15 6 8 12, .y2d 12 13 14 15, .y2d 6 13 14 15, .y2d 15 8 13 14, .sp2 14 8 13, .sp1 13 8, .sp0 8]
  | 5 => [.y2d 3 1 4 5, .d2y 10 0 4 7, .y2d 0 6 9 10, .d2y 11 6 7 10, .sp2 7 1 11, .y2d 6 2 9 11, .d2y 12 9 10 11, .sp2 10 4 12, .y2d 11 1 2 12, .y2d 9 2 5 12, .d2y 13 1 2 8, .y2d 2 5 12 13, .y2d 8 4 5 13, .d2y 14 1 4 5, .y2d 1 12 13 14, .y2d 4 12 13 14, .y2d 14 5 12 13, .sp2 13 5 12, .sp1 12 5, .sp0 5]
  | 6 => [.y2d 3 2 5 6, .d2y 10 0 4 7, .y2d 0 6 9 10, .y2d 4 1 8 10, .y2d 7 1 6 10, .d2y 11 1 8 10, .y2d 10 6 9 11, .y2d 8 2 5 11, .d2y 12 1 2 5, .y2d 1 6 11 12, .d2y 13 2 6 9, .y2d 2 11 12 13, .y2d 9 5 11 13, .d2y 14 5 6 11, .y2d 11 12 13 14, .y2d 5 12 13 14, .y2d 14 6 12 13, .sp2 13 6 12, .sp1 12 6, .sp0 6]
  | 7 => [.y2d 2 3 8 9, .d2y 10 0 4 7, .y2d 0 6 9 10, .y2d 4 1 8 10, .y2d 7 1 6 10, .d2y 11 1 3 5, .y2d 5 8 9 11, .d2y 12 1 6 10, .y2d 10 8 9 12, .y2d 1 8 11 12, .y2d 6 3 9 12, .d2y 13 3 8 9, .y2d 3 11 12 13, .y2d 8 11 12 13, .y2d 13 9 11 12, .sp2 12 9 11, .sp1 11 9, .sp0 9]
  | 8 => [.y2d 1 3 7 8, .d2y 10 0 4 7, .y2d 0 6 9 10, .y2d 4 3 8 10, .d2y 11 2 5 9, .y2d 5 3 8 11, .y2d 9 6 10 11, .d2y 12 2 3 8, .d2y 13 2 6 11, .sp2 2 12 13, .y2d 6 7 10 13, .y2d 12 3 8 13, .d2y 14 3 7 8, .y2d 7 10 13 14, .d2y 15 3 10 11, .y2d 11 8 13 15, .y2d 3 13 14 15, .d2y 16 8 10 13, .y2d 13 14 15 16, .y2d 10 14 15 16, .y2d 16 8 14 15, .sp2 15 8 14, .sp1 14 8, .sp0 8]
  | 9 => [.y2d 1 3 8 9, .y2d 2 4 9 10, .d2y 11 0 5 8, .y2d 0 7 10 11, .y2d 5 3 9 11, .d2y 12 3 6 9, .y2d 3 8 11 12, .y2d 6 4 10 12, .d2y 13 4 7 10, .y2d 4 9 12 13, .d2y 14 7 8 11, .sp2 7 13 14, .y2d 8 9 12 14, .d2y 15 9 10 11, .y2d 11 12 14 15, .y2d 10 12 13 15, .d2y 16 9 12 13, .y2d 13 14 15 16, .y2d 12 14 15 16, .y2d 16 9 14 15, .sp2 15 9 14, .sp1 14 9, .sp0 9]
  | 10 => [.y2d 3 1 4 5, .d2y 10 0 6 7, .y2d 6 2 9 10, .y2d 7 1 4 10, .d2y 11 0 2 9, .y2d 0 4 10 11, .y2d 9 5 10 11, .d2y 12 1 2 8, .y2d 8 4 5 12, .d2y 13 1 4 10, .d2y 14 1 5 12, .sp2 1 13 14, .y2d 13 4 10 14, .d2y 15 4 12 14, .sp2 12 2 15, .y2d 14 5 10 15, .d2y 16 2 5 11, .y2d 11 4 10 16, .y2d 2 10 15 16, .d2y 17 4 5 10, .y2d 10 15 16 17, .y2d 4 15 16 17, .y2d 17 5 15 16, .sp2 16 5 15, .sp1 15 5, .sp0 5]
  | 11 => [.y2d 3 1 4 5, .d2y 10 0 6 7, .y2d 6 2 9 10, .y2d 7 1 4 10, .d2y 11 0 1 4, .d2y 12 0 9 10, .sp2 0 11 12, .y2d 9 2 5 12, .y2d 11 1 4 12, .d2y 13 1 2 8, .y2d 8 4 5 13, .d2y 14 1 4 10, .d2y 15 2 10 12, .sp2 10 14 15, .y2d 2 5 13 15, .y2d 14 1 4 15, .d2y 16 1 4 12, .y2d 12 5 15 16, .d2y 17 1 5 13, .y2d 13 4 15 17, .y2d 1 15 16 17, .d2y 18 4 5 15, .y2d 15 16 17 18, .y2d 4 16 17 18, .y2d 18 5 16 17, .sp2 17 5 16, .sp1 16 5, .sp0 5]
  | 12 => [.y2d 2 3 8 9, .d2y 10 0 4 7, .y2d 4 1 8 10, .y2d 7 1 6 10, .d2y 11 0 1 10, .y2d 0 6 9 11, .y2d 10 6 8 11, .d2y 12 1 3 5, .y2d 5 8 9 12, .d2y 13 1 6 11, .y2d 11 8 9 13, .y2d 1 8 12 13, .d2y 14 3 6 8, .y2d 3 9 12 14, .y2d 6 9 13 14, .d2y 15 8 9 12, .y2d 12 13 14 15, .y2d 8 13 14 15, .y2d 15 9 13 14, .sp2 14 9 13, .sp1 13 9, .sp0 9]
  | 13 => [.y2d 1 3 8 9, .y2d 4 2 6 7, .d2y 11 0 2 10, .y2d 10 6 7 11, .d2y 12 0 5 8, .y2d 0 7 11 12, .y2d 5 3 9 12, .d2y 13 2 6 9, .d2y 14 2 7 11, .sp2 2 13 14, .y2d 13 6 9 14, .y2d 11 6 12 14, .d2y 15 3 6 9, .d2y 16 3 8 12, .sp2 3 15 16, .y2d 15 6 9 16, .d2y 17 8 9 16, .sp2 8 7 17, .y2d 16 6 12 17, .d2y 18 6 7 14, .y2d 14 9 12 18, .y2d 7 12 17 18, .d2y 19 6 9 12, .y2d 12 17 18 19, .y2d 6 17 18 19, .y2d 19 9 17 18, .sp2 18 9 17, .sp1 17 9, .sp0 9]
  | 14 => [.d2y 10 0 2 9, .y2d 2 3 8 10, .y2d 9 5 6 10, .d2y 11 0 4 7, .y2d 0 6 10 11, .y2d 4 1 8 11, .y2d 7 1 6 11, .d2y 12 1 6 11, .y2d 11 8 10 12, .d2y 13 1 3 5, .d2y 14 1 8 12, .sp2 1 13 14, .y2d 12 6 10 14, .y2d 13 3 5 14, .d2y 15 3 5 6, .y2d 6 10 14 15, .d2y 16 3 8 10, .y2d 3 14 15 16, .y2d 8 5 14 16, .d2y 17 5 10 14, .y2d 14 15 16 17, .y2d 10 15 16 17, .y2d 17 5 15 16, .sp2 16 5 15, .sp1 15 5, .sp0 5]
  | 15 => [.d2y 10 0 4 7, .y2d 0 6 9 10, .y2d 7 1 6 10, .y2d 4 3 8 10, .d2y 11 1 2 6, .d2y 12 6 9 10, .sp2 6 11 12, .y2d 9 2 5 12, .y2d 11 1 2 12, .d2y 13 1 10 12, .y2d 12 2 5 13, .y2d 10 3 8 13, .d2y 14 1 2 3, .y2d 1 8 13 14, .d2y 15 2 5 8, .y2d 2 13 14 15, .y2d 5 3 13 15, .d2y 16 3 8 13, .y2d 13 14 15 16, .y2d 3 14 15 16, .y2d 16 8 14 15, .sp2 15 8 14, .sp1 14 8, .sp0 8]
  | 16 => [.y2d 3 1 5 6, .y2d 4 2 6 7, .d2y 11 0 5 8, .y2d 0 7 10 11, .y2d 8 1 7 11, .d2y 12 1 2 9, .d2y 13 5 6 9, .sp2 9 12 13, .y2d 5 1 11 13, .y2d 12 1 2 13, .d2y 14 1 11 13, .y2d 13 2 6 14, .d2y 15 7 10 11, .sp2 11 14 15, .y2d 10 2 6 15, .d2y 16 1 2 7, .y2d 1 6 14 16, .y2d 7 6 15 16, .d2y 17 2 6 14, .y2d 14 15 16 17, .y2d 2 15 16 17, .y2d 17 6 15 16, .sp2 16 6 15, .sp1 15 6, .sp0 6]
  | 17 => [.d2y 10 0 4 7, .y2d 0 6 9 10, .y2d 4 1 8 10, .y2d 7 1 6 10, .d2y 11 1 2 3, .y2d 2 8 9 11, .y2d 3 5 6 11, .d2y 12 1 6 10, .y2d 10 8 9 12, .d2y 13 1 5 11, .d2y 14 1 8 12, .sp2 1 13 14, .y2d 12 6 9 14, .y2d 13 5 11 14, .d2y 15 5 6 9, .y2d 6 11 14 15, .d2y 16 5 8 11, .y2d 5 14 15 16, .y2d 8 9 14 16, .d2y 17 9 11 14, .y2d 14 15 16 17, .y2d 11 15 16 17, .y2d 17 9 15 16, .sp2 16 9 15, .sp1 15 9, .sp0 9]
  | 18 => [.y2d 2 3 8 9, .d2y 10 0 4 7, .y2d 4 1 8 10, .y2d 7 1 6 10, .d2y 11 0 3 9, .d2y 12 0 6 10, .sp2 0 11 12, .y2d 10 1 8 12, .y2d 11 3 9 12, .d2y 13 1 3 5, .y2d 5 8 9 13, .d2y 14 1 6 12, .y2d 1 8 13 14, .y2d 6 3 9 14, .d2y 15 3 8 12, .y2d 12 9 14 15, .d2y 16 3 9 13, .y2d 13 8 14 16, .y2d 3 14 15 16, .d2y 17 8 9 14, .y2d 14 15 16 17, .y2d 8 15 16 17, .y2d 17 9 15 16, .sp2 16 9 15, .sp1 15 9, .sp0 9]
  | 19 => [.y2d 1 3 8 9, .y2d 2 4 9 10, .d2y 11 0 3 5, .y2d 5 8 9 11, .d2y 12 0 7 8, .y2d 7 4 10 12, .y2d 0 10 11 12, .d2y 13 3 6 9, .y2d 3 8 11 13, .y2d 6 4 10 13, .d2y 14 4 9 13, .d2y 15 4 10 12, .sp2 4 14 15, .y2d 12 8 11 15, .y2d 14 9 13 15, .d2y 16 8 9 11, .y2d 8 13 15 16, .d2y 17 9 10 13, .y2d 9 15 16 17, .y2d 10 11 15 17, .d2y 18 11 13 15, .y2d 15 16 17 18, .y2d 13 16 17 18, .y2d 18 11 16 17, .sp2 17 11 16, .sp1 16 11, .sp0 11]
  | 20 => [.y2d 2 4 9 10, .y2d 3 1 5 6, .d2y 11 0 5 8, .y2d 0 7 10 11, .d2y 12 7 8 11, .sp2 8 1 12, .y2d 7 4 10 12, .d2y 13 10 11 12, .sp2 11 5 13, .y2d 12 1 4 13, .d2y 14 1 5 13, .y2d 13 4 10 14, .y2d 5 6 9 14, .d2y 15 1 4 6, .y2d 1 9 14 15, .d2y 16 4 9 10, .y2d 4 14 15 16, .y2d 10 6 14 16, .d2y 17 6 9 14, .y2d 14 15 16 17, .y2d 6 15 16 17, .y2d 17 9 15 16, .sp2 16 9 15, .sp1 15 9, .sp0 9]
  | 21 => [.y2d 1 3 8 9, .y2d 2 4 9 10, .d2y 11 0 5 8, .y2d 0 7 10 11, .y2d 5 3 9 11, .d2y 12 3 4 6, .y2d 6 9 10 12, .d2y 13 3 8 9, .y2d 8 7 11 13, .y2d 3 11 12 13, .d2y 14 4 7 10, .y2d 4 9 12 14, .d2y 15 7 11 13, .sp2 7 14 15, .y2d 13 9 12 15, .d2y 16 9 10 11, .y2d 11 12 15 16, .y2d 10 12 14 16, .d2y 17 9 12 14, .y2d 14 15 16 17, .y2d 12 15 16 17, .y2d 17 9 15 16, .sp2 16 9 15, .sp1 15 9, .sp0 9]
  | 22 => [.y2d 3 1 5 6, .y2d 4 2 6 7, .d2y 11 0 2 10, .y2d 10 6 7 11, .d2y 12 0 5 8, .y2d 0 7 11 12, .y2d 8 1 7 12, .d2y 13 1 2 9, .d2y 14 5 6 9, .sp2 9 13 14, .y2d 5 1 12 14, .y2d 13 1 2 14, .d2y 15 1 12 14, .y2d 14 2 6 15, .d2y 16 7 11 12, .sp2 12 15 16, .y2d 11 2 6 16, .d2y 17 1 2 7, .y2d 1 6 15 17, .y2d 7 6 16 17, .d2y 18 2 6 15, .y2d 15 16 17 18, .y2d 2 16 17 18, .y2d 18 6 16 17, .sp2 17 6 16, .sp1 16 6, .sp0 6]
  | 23 => [.d2y 10 0 4 7, .y2d 4 1 8 10, .y2d 7 1 6 10, .d2y 11 0 2 9, .y2d 0 6 10 11, .y2d 9 5 6 11, .d2y 12 1 2 3, .y2d 3 5 6 12, .y2d 2 8 11 12, .d2y 13 1 6 10, .y2d 10 8 11 13, .d2y 14 1 5 12, .d2y 15 1 8 13, .sp2 1 14 15, .y2d 13 6 11 15, .y2d 14 5 12 15, .d2y 16 5 6 11, .y2d 6 12 15 16, .d2y 17 5 8 12, .y2d 5 15 16 17, .y2d 8 11 15 17, .d2y 18 11 12 15, .y2d 15 16 17 18, .y2d 12 16 17 18, .y2d 18 11 16 17, .sp2 17 11 16, .sp1 16 11, .sp0 11]
  | 24 => [.y2d 0 3 8 10, .y2d 4 1 5 6, .d2y 11 1 2 9, .y2d 9 5 6 11, .d2y 12 1 5 8, .d2y 13 1 6 11, .sp2 1 12 13, .y2d 12 5 8 13, .y2d 11 2 5 13, .d2y 14 2 3 7, .y2d 7 8 10 14, .d2y 15 2 6 10, .d2y 16 5 6 13, .sp2 6 15 16, .y2d 15 2 10 16, .y2d 13 2 8 16, .d2y 17 2 5 16, .y2d 16 8 10 17, .y2d 5 3 8 17, .d2y 18 2 8 14, .y2d 14 3 10 18, .y2d 2 10 17 18, .d2y 19 3 8 10, .y2d 3 17 18 19, .y2d 8 17 18 19, .y2d 19 10 17 18, .sp2 18 10 17, .sp1 17 10, .sp0 10]
  | 25 => [.d2y 10 0 4 7, .y2d 4 3 8 10, .y2d 7 1 6 10, .d2y 11 0 3 10, .d2y 12 0 6 9, .sp2 0 11 12, .y2d 9 2 5 12, .y2d 11 3 10 12, .d2y 13 1 2 6, .y2d 6 10 12 13, .d2y 14 1 3 8, .d2y 15 1 10 13, .sp2 1 14 15, .y2d 13 2 12 15, .y2d 14 3 8 15, .d2y 16 2 5 8, .y2d 5 3 12 16, .d2y 17 2 3 15, .d2y 18 2 12 16, .sp2 2 17 18, .y2d 16 3 8 18, .y2d 17 3 15 18, .d2y 19 3 8 10, .y2d 10 12 15 19, .y2d 8 15 18 19, .d2y 20 3 12 15, .y2d 15 18 19 20, .y2d 12 18 19 20, .y2d 20 3 18 19, .sp2 19 3 18, .sp1 18 3, .sp0 3]
  | 26 => [.y2d 3 1 5 6, .d2y 11 0 2 10, .y2d 2 4 9 11, .y2d 10 6 7 11, .d2y 12 0 5 8, .y2d 0 7 11 12, .y2d 8 1 7 12, .d2y 13 1 5 12, .y2d 12 7 11 13, .d2y 14 5 6 9, .sp2 5 13 14, .d2y 15 1 4 9, .y2d 9 11 14 15, .d2y 16 1 7 13, .y2d 13 11 14 16, .y2d 1 6 15 16, .d2y 17 4 6 7, .y2d 4 11 15 17, .y2d 7 11 16 17, .d2y 18 6 11 14, .y2d 14 15 16 18, .d2y 19 6 15 17, .y2d 17 11 16 19, .y2d 6 16 18 19, .d2y 20 11 15 16, .y2d 16 18 19 20, .y2d 15 18 19 20, .y2d 20 11 18 19, .sp2 19 11 18, .sp1 18 11, .sp0 11]
  | 27 => [.d2y 11 0 5 8, .y2d 0 7 10 11, .y2d 8 1 7 11, .y2d 5 3 9 11, .d2y 12 3 4 6, .y2d 4 2 7 12, .y2d 6 9 10 12, .d2y 13 1 3 11, .y2d 3 9 12 13, .d2y 14 1 2 7, .y2d 1 9 13 14, .d2y 15 2 9 14, .y2d 2 10 12 15, .y2d 14 7 13 15, .d2y 16 7 10 11, .y2d 11 9 13 16, .d2y 17 7 12 15, .d2y 18 7 13 16, .sp2 7 17 18, .y2d 16 9 10 18, .y2d 17 12 15 18, .d2y 19 9 10 12, .y2d 10 15 18 19, .d2y 20 9 13 15, .y2d 13 12 18 20, .y2d 9 18 19 20, .d2y 21 12 15 18, .y2d 18 19 20 21, .y2d 15 19 20 21, .y2d 21 12 19 20, .sp2 20 12 19, .sp1 19 12, .sp0 12]
  | 28 => [.y2d 3 1 5 6, .d2y 11 0 5 8, .y2d 0 7 10 11, .d2y 12 7 8 11, .sp2 8 1 12, .y2d 11 5 10 12, .d2y 13 7 10 12, .sp2 7 4 13, .y2d 12 1 5 13, .d2y 14 1 2 9, .y2d 9 5 6 14, .y2d 2 4 10 14, .d2y 15 1 4 13, .y2d 13 5 10 15, .d2y 16 1 5 15, .y2d 15 4 10 16, .y2d 1 6 14 16, .d2y 17 4 6 10, .y2d 4 14 16 17, .d2y 18 5 6 14, .y2d 5 10 16 18, .y2d 6 16 17 18, .d2y 19 10 14 16, .y2d 16 17 18 19, .y2d 14 17 18 19, .y2d 19 10 17 18, .sp2 18 10 17, .sp1 17 10, .sp0 10]
  | 29 => [.y2d 2 4 9 10, .y2d 3 4 6 7, .d2y 11 0 5 8, .y2d 5 1 9 11, .y2d 8 1 7 11, .d2y 12 0 4 10, .d2y 13 0 7 11, .sp2 0 12 13, .d2y 14 1 9 11, .sp2 11 13 14, .y2d 13 7 12 14, .d2y 15 1 4 6, .d2y 16 1 7 14, .sp2 1 15 16, .y2d 15 4 6 16, .y2d 14 9 12 16, .d2y 17 6 7 10, .y2d 10 9 12 17, .d2y 18 4 6 16, .d2y 19 6 9 17, .sp2 6 18 19, .y2d 17 7 12 19, .y2d 18 4 16 19, .d2y 20 4 7 12, .y2d 7 16 19 20, .d2y 21 4 9 16, .y2d 4 19 20 21, .y2d 9 12 19 21, .d2y 22 12 16 19, .y2d 19 20 21 22, .y2d 16 20 21 22, .y2d 22 12 20 21, .sp2 21 12 20, .sp1 20 12, .sp0 12]
  | 30 => [.y2d 1 3 8 9, .y2d 2 4 9 10, .d2y 11 0 3 5, .y2d 5 8 9 11, .d2y 12 0 7 8, .y2d 7 4 10 12, .y2d 0 10 11 12, .d2y 13 3 4 6, .y2d 6 9 10 13, .d2y 14 3 8 9, .y2d 8 11 12 14, .y2d 3 11 13 14, .d2y 15 4 9 13, .d2y 16 4 10 12, .sp2 4 15 16, .y2d 12 11 14 16, .y2d 15 9 13 16, .d2y 17 9 10 11, .y2d 10 13 16 17, .d2y 18 9 13 14, .y2d 14 11 16 18, .y2d 9 16 17 18, .d2y 19 11 13 16, .y2d 16 17 18 19, .y2d 13 17 18 19, .y2d 19 11 17 18, .sp2 18 11 17, .sp1 17 11, .sp0 11]
  | 31 => [.y2d 0 3 8 10, .d2y 11 1 4 6, .y2d 4 2 7 11, .y2d 6 9 10 11, .d2y 12 1 5 8, .y2d 1 9 11 12, .y2d 5 3 9 12, .d2y 13 3 8 12, .y2d 12 9 11 13, .d2y 14 7 8 10, .sp2 8 13 14, .d2y 15 2 3 7, .y2d 7 11 14 15, .d2y 16 2 9 10, .d2y 17 2 11 15, .sp2 2 16 17, .y2d 16 9 10 17, .y2d 15 3 14 17, .d2y 18 3 9 13, .y2d 13 11 14 18, .d2y 19 3 10 17, .d2y 20 3 14 18, .sp2 3 19 20, .y2d 18 9 11 20, .y2d 19 10 17 20, .d2y 21 9 10 11, .y2d 9 17 20 21, .d2y 22 10 14 17, .y2d 14 11 20 22, .y2d 10 20 21 22, .d2y 23 11 17 20, .y2d 20 21 22 23, .y2d 17 21 22 23, .y2d 23 11 21 22, .sp2 22 11 21, .sp1 21 11, .sp0 11]
  | 32 => [.y2d 2 4 9 10, .d2y 11 0 5 8, .y2d 0 7 10 11, .y2d 8 1 7 11, .y2d 5 3 9 11, .d2y 12 1 4 7, .y2d 7 10 11 12, .d2y 13 1 3 9, .d2y 14 1 11 12, .sp2 1 13 14, .y2d 12 4 10 14, .y2d 13 3 9 14, .d2y 15 3 4 6, .y2d 6 9 10 15, .d2y 16 3 9 11, .y2d 11 10 14 16, .d2y 17 3 14 16, .sp2 3 15 17, .y2d 16 9 10 17, .d2y 18 4 9 14, .y2d 14 10 17 18, .y2d 4 10 15 18, .d2y 19 9 10 15, .y2d 15 17 18 19, .y2d 9 17 18 19, .y2d 19 10 17 18, .sp2 18 10 17, .sp1 17 10, .sp0 10]
  | 33 => [.y2d 3 1 5 6, .d2y 11 0 7 8, .y2d 8 1 5 11, .y2d 7 4 10 11, .d2y 12 0 2 10, .y2d 0 5 11 12, .d2y 13 1 2 9, .y2d 9 5 6 13, .y2d 2 4 12 13, .d2y 14 4 6 10, .d2y 15 10 11 12, .sp2 10 14 15, .y2d 14 4 6 15, .d2y 16 1 5 11, .y2d 11 4 15 16, .d2y 17 1 4 16, .y2d 1 6 13 17, .y2d 16 5 15 17, .d2y 18 4 12 13, .y2d 12 5 15 18, .d2y 19 4 6 17, .d2y 20 4 15 18, .sp2 4 19 20, .y2d 18 5 13 20, .y2d 19 6 17 20, .d2y 21 5 6 13, .y2d 13 17 20 21, .d2y 22 5 15 17, .y2d 15 6 20 22, .y2d 5 20 21 22, .d2y 23 6 17 20, .y2d 20 21 22 23, .y2d 17 21 22 23, .y2d 23 6 21 22, .sp2 22 6 21, .sp1 21 6, .sp0 6]
  | 34 => [.y2d 0 4 8 10, .d2y 11 1 5 9, .y2d 9 2 6 11, .y2d 5 3 8 11, .d2y 12 1 4 8, .d2y 13 1 6 11, .sp2 1 12 13, .y2d 6 2 10 13, .y2d 12 4 8 13, .d2y 14 2 3 7, .y2d 7 8 10 14, .d2y 15 2 10 14, .y2d 14 3 8 15, .d2y 16 2 11 13, .y2d 11 3 8 16, .y2d 2 4 15 16, .d2y 17 3 4 8, .y2d 3 15 16 17, .d2y 18 4 10 13, .y2d 13 8 16 18, .y2d 10 8 15 18, .d2y 19 4 15 17, .y2d 17 8 16 19, .y2d 4 16 18 19, .d2y 20 8 15 16, .y2d 16 18 19 20, .y2d 15 18 19 20, .y2d 20 8 18 19, .sp2 19 8 18, .sp1 18 8, .sp0 8]
  | 35 => [.d2y 11 0 5 8, .y2d 0 7 10 11, .y2d 8 1 7 11, .y2d 5 3 9 11, .d2y 12 1 4 7, .d2y 13 7 10 11, .sp2 7 12 13, .y2d 12 1 4 13, .y2d 10 2 6 13, .d2y 14 1 11 13, .d2y 15 3 9 11, .sp2 11 14 15, .y2d 14 1 13 15, .d2y 16 1 3 15, .d2y 17 3 4 6, .sp2 3 16 17, .y2d 16 1 15 17, .d2y 18 1 4 17, .y2d 4 2 13 18, .y2d 17 6 15 18, .d2y 19 1 2 9, .y2d 9 6 15 19, .d2y 20 1 13 18, .d2y 21 1 15 19, .sp2 1 20 21, .y2d 19 2 6 21, .y2d 20 13 18 21, .d2y 22 2 6 13, .y2d 2 18 21 22, .d2y 23 6 15 18, .y2d 15 13 21 23, .y2d 6 21 22 23, .d2y 24 13 18 21, .y2d 21 22 23 24, .y2d 18 22 23 24, .y2d 24 13 22 23, .sp2 23 13 22, .sp1 22 13, .sp0 13]
  | _ => [.y2d 0 3 8 10, .d2y 11 1 5 9, .y2d 5 3 8 11, .y2d 9 2 6 11, .d2y 12 1 4 6, .y2d 1 8 11 12, .d2y 13 2 6 10, .d2y 14 6 11 12, .sp2 6 13 14, .y2d 13 2 10 14, .y2d 12 4 8 14, .d2y 15 2 3 11, .y2d 11 8 14 15, .d2y 16 2 14 15, .y2d 15 3 8 16, .y2d 2 4 10 16, .d2y 17 3 4 7, .y2d 7 8 10 17, .d2y 18 3 8 16, .d2y 19 3 10 17, .sp2 3 18 19, .y2d 17 4 8 19, .d2y 20 8 18 19, .sp2 18 16 20, .y2d 19 4 10 20, .d2y 21 4 8 14, .y2d 14 10 16 21, .y2d 8 10 20 21, .d2y 22 4 10 16, .y2d 16 20 21 22, .y2d 4 20 21 22, .y2d 22 10 20 21, .sp2 21 10 20, .sp1 20 10, .sp0 10]

/-- Transitions (live or pruned) for $k = 3, s = 1$ (37 × 6 = 222 entries). -/
def k3Trans_1 (sid : Fin 37) (op : Op6) : K3Trans 37 :=
  match sid.val, op with
  | 0, .whiteAB => .live ⟨1, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0)]
  | 0, .whiteBC => .live ⟨1, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 0, .whiteCA => .live ⟨1, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1)]
  | 0, .blackA => .live ⟨2, by decide⟩ ⟨2, by decide⟩ [] [(3, 3), (0, 2), (1, 0), (2, 1)]
  | 0, .blackB => .live ⟨2, by decide⟩ ⟨1, by decide⟩ [] [(3, 3), (0, 1), (1, 2), (2, 0)]
  | 0, .blackC => .live ⟨2, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 1, .whiteAB => .live ⟨3, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 1, .whiteBC => .live ⟨1, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 1, .whiteCA => .live ⟨3, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1)]
  | 1, .blackA => .live ⟨4, by decide⟩ ⟨2, by decide⟩ [] [(3, 3), (0, 2), (1, 0), (2, 1)]
  | 1, .blackB => .live ⟨5, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 1, .blackC => .live ⟨6, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 2, .whiteAB => .live ⟨4, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 2, .whiteBC => .live ⟨7, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 2, .whiteCA => .live ⟨8, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3)]
  | 2, .blackA => .live ⟨9, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 2, .blackB => .live ⟨9, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 2, .blackC => .live ⟨2, by decide⟩ ⟨0, by decide⟩ [.sp2 3 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 3, .whiteAB => .live ⟨3, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 3, .whiteBC => .live ⟨3, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 3, .whiteCA => .pruned [] .k6 [[0], [1], [2], [3, 7], [4, 8], [5, 6]]
  | 3, .blackA => .live ⟨10, by decide⟩ ⟨1, by decide⟩ [] [(3, 3), (0, 1), (1, 2), (2, 0)]
  | 3, .blackB => .live ⟨11, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 3, .blackC => .pruned [] .p7 [[2], [5], [7], [1], [0, 9], [4, 8], [3, 6]]
  | 4, .whiteAB => .live ⟨4, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 4, .whiteBC => .live ⟨12, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 4, .whiteCA => .pruned [] .p7 [[3], [4], [9], [0], [1, 5], [6, 7], [2, 8]]
  | 4, .blackA => .live ⟨13, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 4, .blackB => .pruned [] .p7 [[1], [5], [3, 7], [4, 6], [0, 10], [2, 9], [8]]
  | 4, .blackC => .live ⟨4, by decide⟩ ⟨0, by decide⟩ [.sp2 3 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 5, .whiteAB => .live ⟨14, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 3)]
  | 5, .whiteBC => .live ⟨15, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 5, .whiteCA => .live ⟨10, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 5, .blackA => .live ⟨13, by decide⟩ ⟨1, by decide⟩ [] [(4, 3), (0, 1), (1, 2), (2, 0), (3, 4)]
  | 5, .blackB => .live ⟨5, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 5, .blackC => .live ⟨16, by decide⟩ ⟨0, by decide⟩ [] [(4, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 6, .whiteAB => .pruned [] .p7 [[2], [5], [7], [1], [0, 9], [4, 8], [3, 6]]
  | 6, .whiteBC => .live ⟨17, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 6, .whiteCA => .pruned [] .k331 [[1], [3], [2], [5], [0, 4, 8], [6, 7], [9]]
  | 6, .blackA => .pruned [] .p7 [[2], [6], [4, 5], [0, 10], [1, 8], [3, 7], [9]]
  | 6, .blackB => .live ⟨16, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 6, .blackC => .live ⟨6, by decide⟩ ⟨0, by decide⟩ [.sp2 3 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 7, .whiteAB => .live ⟨12, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 7, .whiteBC => .live ⟨7, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 7, .whiteCA => .live ⟨18, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 7, .blackA => .live ⟨19, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 7, .blackB => .live ⟨20, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 7, .blackC => .live ⟨17, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 8, .whiteAB => .live ⟨18, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 3)]
  | 8, .whiteBC => .live ⟨8, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 8, .whiteCA => .pruned [] .p7 [[3], [6], [8], [2], [0, 4], [5, 9], [1, 7]]
  | 8, .blackA => .pruned [] .p7 [[3], [9], [0, 10], [4, 5], [1, 8], [2, 7], [6]]
  | 8, .blackB => .live ⟨15, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 8, .blackC => .pruned [] .k331 [[2], [6], [3], [9], [0, 5, 10], [4, 7], [1, 8]]
  | 9, .whiteAB => .live ⟨19, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 9, .whiteBC => .live ⟨21, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 9, .whiteCA => .pruned [] .p7 [[4], [10], [1, 8], [0, 5], [2, 9], [3, 6], [7]]
  | 9, .blackA => .pruned [] .k6 [[5, 6], [0, 11], [1, 9], [2, 10], [3, 7], [4, 8]]
  | 9, .blackB => .live ⟨9, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 9, .blackC => .live ⟨9, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 10, .whiteAB => .pruned [] .k6 [[0], [2], [1, 3], [4, 8], [5, 9], [6, 7]]
  | 10, .whiteBC => .pruned [] .p7 [[3], [6], [8], [2], [0, 4], [1, 7], [5, 9]]
  | 10, .whiteCA => .live ⟨10, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 10, .blackA => .pruned [] .p7 [[0], [7], [3, 6], [2], [1, 8], [4, 5, 9], [10]]
  | 10, .blackB => .live ⟨10, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 10, .blackC => .live ⟨22, by decide⟩ ⟨0, by decide⟩ [] [(4, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 11, .whiteAB => .live ⟨23, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 3)]
  | 11, .whiteBC => .pruned [] .p7 [[3], [8], [6, 7], [1], [2], [0, 9, 5], [4]]
  | 11, .whiteCA => .pruned [] .k6 [[0], [1], [2], [4, 8], [6, 7], [3, 5, 9]]
  | 11, .blackA => .live ⟨22, by decide⟩ ⟨1, by decide⟩ [] [(4, 3), (0, 1), (1, 2), (2, 0), (3, 4)]
  | 11, .blackB => .live ⟨11, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 11, .blackC => .pruned [] .p7 [[2], [8], [3, 6], [1], [0, 10], [5, 9], [4, 7]]
  | 12, .whiteAB => .live ⟨12, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 12, .whiteBC => .live ⟨12, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 12, .whiteCA => .pruned [] .k6 [[0], [1], [3], [5, 9], [6, 7], [2, 8, 4]]
  | 12, .blackA => .live ⟨24, by decide⟩ ⟨1, by decide⟩ [] [(4, 4), (0, 1), (1, 2), (2, 0), (3, 3)]
  | 12, .blackB => .pruned [] .k6 [[1], [4, 6], [0, 10], [2, 9], [3, 7], [5, 8]]
  | 12, .blackC => .pruned [] .p7 [[6], [8], [2, 3], [1], [0, 10], [5, 9], [4, 7]]
  | 13, .whiteAB => .live ⟨24, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3), (4, 4)]
  | 13, .whiteBC => .pruned [] .p7 [[2], [7], [3, 5], [0], [6, 10], [1, 8, 9], [4]]
  | 13, .whiteCA => .pruned [] .p7 [[4], [5], [10], [0], [2, 9], [1, 8, 7], [3, 6]]
  | 13, .blackA => .pruned [] .k6 [[5, 6], [0, 11], [1, 9], [2, 10], [3, 7], [4, 8]]
  | 13, .blackB => .live ⟨13, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 13, .blackC => .live ⟨13, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 14, .whiteAB => .pruned [] .k6 [[0], [1], [2, 3], [4, 8], [5, 9], [6, 7]]
  | 14, .whiteBC => .live ⟨14, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 14, .whiteCA => .live ⟨25, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3)]
  | 14, .blackA => .pruned [] .p7 [[3], [9], [0, 8], [1], [6, 10], [4, 5, 7], [2]]
  | 14, .blackB => .live ⟨26, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 14, .blackC => .live ⟨23, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 15, .whiteAB => .live ⟨25, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 15, .whiteBC => .live ⟨15, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 15, .whiteCA => .pruned [] .p7 [[3], [6], [8], [2], [0, 4], [1, 7], [5, 9]]
  | 15, .blackA => .pruned [] .p7 [[3], [9], [0, 10], [2], [1, 8], [4, 5, 7], [6]]
  | 15, .blackB => .live ⟨15, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 15, .blackC => .pruned [] .p7 [[3], [9], [10], [2], [4, 6], [1, 8, 7], [0, 5]]
  | 16, .whiteAB => .pruned [] .p7 [[3], [8], [2, 10], [0], [5, 9], [4, 6, 7], [1]]
  | 16, .whiteBC => .live ⟨27, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 16, .whiteCA => .pruned [] .p7 [[4], [10], [1, 8], [0, 5], [2, 9], [3, 6], [7]]
  | 16, .blackA => .pruned [] .k6 [[5, 6], [0, 11], [1, 9], [2, 10], [3, 7], [4, 8]]
  | 16, .blackB => .live ⟨16, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 16, .blackC => .live ⟨16, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 17, .whiteAB => .pruned [] .p7 [[2], [5], [7], [1], [0, 9], [3, 6], [4, 8]]
  | 17, .whiteBC => .live ⟨17, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 17, .whiteCA => .pruned [] .p7 [[2], [5], [6, 7], [1], [3], [0, 4, 8], [9]]
  | 17, .blackA => .pruned [] .p7 [[2], [6], [8], [1], [3, 7], [4, 5, 9], [0, 10]]
  | 17, .blackB => .live ⟨28, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 17, .blackC => .live ⟨17, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 18, .whiteAB => .pruned [] .k6 [[0], [1], [3], [5, 9], [6, 7], [2, 8, 4]]
  | 18, .whiteBC => .live ⟨18, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 18, .whiteCA => .live ⟨18, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 18, .blackA => .pruned [] .p7 [[0], [7], [2, 9], [3], [1, 8], [6, 10], [4, 5]]
  | 18, .blackB => .pruned [] .k6 [[3], [4, 6], [0, 5], [1, 8], [2, 9], [7, 10]]
  | 18, .blackC => .live ⟨29, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 19, .whiteAB => .live ⟨19, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 19, .whiteBC => .live ⟨30, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 19, .whiteCA => .pruned [] .p7 [[4], [5], [10], [0], [3, 6], [1, 8, 7], [2, 9]]
  | 19, .blackA => .pruned [] .k6 [[5, 6], [0, 11], [1, 9], [2, 10], [3, 7], [4, 8]]
  | 19, .blackB => .pruned [] .p7 [[6], [1, 3], [4, 8], [5, 7], [0, 11], [2, 10], [9]]
  | 19, .blackC => .live ⟨19, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 20, .whiteAB => .live ⟨31, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)]
  | 20, .whiteBC => .live ⟨32, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 20, .whiteCA => .pruned [] .k6 [[4], [0, 5], [1, 8], [2, 9], [3, 6], [7, 10]]
  | 20, .blackA => .pruned [] .k6 [[5, 6], [0, 11], [1, 9], [2, 10], [3, 7], [4, 8]]
  | 20, .blackB => .live ⟨20, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 20, .blackC => .live ⟨28, by decide⟩ ⟨0, by decide⟩ [.y2d 4 1 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 21, .whiteAB => .live ⟨30, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 21, .whiteBC => .live ⟨21, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 21, .whiteCA => .pruned [] .p7 [[3], [7], [2, 9], [4], [0, 5], [6, 10], [1, 8]]
  | 21, .blackA => .pruned [] .k6 [[5, 6], [0, 11], [1, 9], [2, 10], [3, 7], [4, 8]]
  | 21, .blackB => .live ⟨32, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 4 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 21, .blackC => .pruned [] .k331 [[3], [10], [7], [1, 9], [0, 6, 11], [2, 4], [5, 8]]
  | 22, .whiteAB => .pruned [] .k6 [[0], [2], [1, 3], [5, 9], [6, 10], [4, 7, 8]]
  | 22, .whiteBC => .pruned [] .k6 [[2], [0, 5], [1, 8], [3, 4], [6, 9], [7, 10]]
  | 22, .whiteCA => .pruned [] .p7 [[4], [10], [5, 9], [0], [2], [1, 8, 7], [6]]
  | 22, .blackA => .pruned [] .k6 [[5, 6], [0, 11], [1, 9], [2, 10], [3, 7], [4, 8]]
  | 22, .blackB => .live ⟨22, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 22, .blackC => .live ⟨22, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 23, .whiteAB => .pruned [] .k6 [[0], [1], [2], [3, 6], [5, 9], [4, 7, 8]]
  | 23, .whiteBC => .live ⟨23, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 23, .whiteCA => .pruned [] .k6 [[0], [2], [3], [1, 7], [6, 9], [4, 8, 5]]
  | 23, .blackA => .pruned [] .k6 [[1], [2], [0, 8], [3, 7], [6, 10], [4, 5, 9]]
  | 23, .blackB => .live ⟨33, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 23, .blackC => .live ⟨23, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 24, .whiteAB => .pruned [] .k6 [[2], [3], [1, 4], [5, 9], [7, 8], [0, 10, 6]]
  | 24, .whiteBC => .pruned [] .p7 [[4], [7], [9], [2], [1, 8], [3, 5], [6, 10]]
  | 24, .whiteCA => .live ⟨24, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 24, .blackA => .pruned [] .p7 [[8], [0, 3], [4, 7], [2], [1, 9], [5, 6, 10], [11]]
  | 24, .blackB => .live ⟨24, by decide⟩ ⟨0, by decide⟩ [.sp2 4 1 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 24, .blackC => .pruned [] .k6 [[2], [5, 8], [0, 11], [1, 9], [3, 6], [7, 10]]
  | 25, .whiteAB => .live ⟨25, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 25, .whiteBC => .live ⟨25, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 25, .whiteCA => .pruned [] .k6 [[0], [2], [3], [1, 7], [4, 8], [5, 9, 6]]
  | 25, .blackA => .pruned [] .k6 [[2], [3], [0, 10], [1, 8], [6, 9], [4, 5, 7]]
  | 25, .blackB => .live ⟨34, by decide⟩ ⟨2, by decide⟩ [.d2y 5 1 2 3, .y2d 3 0 4 5] [(5, 4), (4, 3), (0, 2), (1, 0), (2, 1)]
  | 25, .blackC => .pruned [] .k6 [[0], [3], [1, 8], [2, 10], [5, 9], [4, 6, 7]]
  | 26, .whiteAB => .pruned [] .k6 [[0], [1, 3], [2, 4], [5, 9], [6, 10], [7, 8]]
  | 26, .whiteBC => .pruned [] .k6 [[4], [0, 2], [1, 9], [3, 5], [6, 10], [7, 8]]
  | 26, .whiteCA => .pruned [] .k6 [[0], [4], [1, 8], [2, 9], [7, 10], [3, 5, 6]]
  | 26, .blackA => .pruned [] .k6 [[5, 6], [0, 11], [1, 9], [2, 10], [3, 7], [4, 8]]
  | 26, .blackB => .live ⟨26, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 26, .blackC => .live ⟨33, by decide⟩ ⟨0, by decide⟩ [.y2d 4 1 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 27, .whiteAB => .pruned [] .k6 [[3], [0, 10], [1, 2], [4, 7], [5, 8], [6, 9]]
  | 27, .whiteBC => .live ⟨27, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 27, .whiteCA => .pruned [] .p7 [[3], [7], [2, 9], [4], [0, 5], [6, 10], [1, 8]]
  | 27, .blackA => .pruned [] .k6 [[5, 6], [0, 11], [1, 9], [2, 10], [3, 7], [4, 8]]
  | 27, .blackB => .live ⟨35, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 4 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 27, .blackC => .pruned [] .k6 [[5, 8], [0, 6], [1, 9], [2, 11], [3, 4], [7, 10]]
  | 28, .whiteAB => .pruned [] .k6 [[1], [0, 3], [2, 10], [4, 6], [5, 9], [7, 8]]
  | 28, .whiteBC => .live ⟨35, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 28, .whiteCA => .pruned [] .k6 [[4], [0, 5], [1, 8], [2, 9], [3, 6], [7, 10]]
  | 28, .blackA => .pruned [] .k6 [[5, 6], [0, 11], [1, 9], [2, 10], [3, 7], [4, 8]]
  | 28, .blackB => .live ⟨28, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 28, .blackC => .live ⟨28, by decide⟩ ⟨0, by decide⟩ [.y2d 4 1 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 29, .whiteAB => .pruned [] .k6 [[0], [1], [2, 4], [5, 9], [6, 10], [3, 7, 8]]
  | 29, .whiteBC => .live ⟨34, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 3), (4, 4)]
  | 29, .whiteCA => .pruned [] .k6 [[0], [1, 4], [2, 10], [3, 6], [5, 9], [7, 8]]
  | 29, .blackA => .pruned [] .p7 [[4], [6], [7], [1], [2, 10], [0, 9, 11], [5, 8, 3]]
  | 29, .blackB => .pruned [] .k6 [[5, 7], [0, 6], [1, 9], [2, 10], [3, 4], [8, 11]]
  | 29, .blackC => .live ⟨29, by decide⟩ ⟨0, by decide⟩ [.sp2 3 4 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 30, .whiteAB => .live ⟨30, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 30, .whiteBC => .live ⟨30, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 30, .whiteCA => .pruned [] .k6 [[0], [3], [4], [6, 10], [1, 8, 7], [2, 9, 5]]
  | 30, .blackA => .pruned [] .k6 [[3], [5, 6], [0, 11], [1, 9], [4, 8], [7, 10]]
  | 30, .blackB => .pruned [] .k6 [[5, 7], [0, 11], [1, 3], [2, 10], [4, 8], [6, 9]]
  | 30, .blackC => .pruned [] .p7 [[7], [1, 9], [2, 4], [3], [0, 11], [6, 10], [5, 8]]
  | 31, .whiteAB => .pruned [] .k6 [[1], [3], [2, 9], [4, 7], [5, 8], [0, 10, 6]]
  | 31, .whiteBC => .live ⟨31, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 31, .whiteCA => .live ⟨36, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 31, .blackA => .pruned [] .k6 [[5, 8], [0, 9], [1, 4], [2, 3], [6, 10], [7, 11]]
  | 31, .blackB => .pruned [] .k6 [[5, 7], [0, 11], [1, 9], [2, 10], [3, 6], [4, 8]]
  | 31, .blackC => .pruned [] .k6 [[5, 8], [0, 11], [1, 9], [2, 4], [3, 6], [7, 10]]
  | 32, .whiteAB => .live ⟨36, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)]
  | 32, .whiteBC => .live ⟨32, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 32, .whiteCA => .pruned [] .k6 [[4], [0, 5], [1, 8], [2, 9], [3, 6], [7, 10]]
  | 32, .blackA => .pruned [] .k6 [[5, 6], [0, 11], [1, 9], [2, 10], [3, 7], [4, 8]]
  | 32, .blackB => .live ⟨32, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 4 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 32, .blackC => .pruned [] .p7 [[0], [4], [7], [5, 8], [2, 11], [1, 9, 10], [3, 6]]
  | 33, .whiteAB => .pruned [] .k6 [[0], [2], [1, 3], [4, 7], [6, 10], [5, 8, 9]]
  | 33, .whiteBC => .pruned [] .k6 [[1], [2], [4], [6, 9], [0, 5, 3], [7, 8, 10]]
  | 33, .whiteCA => .pruned [] .k6 [[0], [2], [4], [1, 8], [7, 10], [5, 9, 6]]
  | 33, .blackA => .pruned [] .k6 [[1], [2], [0, 9], [4, 8], [5, 6, 10], [3, 7, 11]]
  | 33, .blackB => .live ⟨33, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 33, .blackC => .live ⟨33, by decide⟩ ⟨0, by decide⟩ [.y2d 4 1 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 34, .whiteAB => .pruned [] .k6 [[1], [3], [0, 4], [2, 9], [5, 8], [6, 10, 7]]
  | 34, .whiteBC => .pruned [] .k6 [[1], [2], [0, 4], [3, 5], [7, 8], [6, 9, 10]]
  | 34, .whiteCA => .live ⟨34, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 34, .blackA => .live ⟨34, by decide⟩ ⟨0, by decide⟩ [.y2d 3 2 4 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 34, .blackB => .pruned [] .k6 [[2], [0, 4], [1, 10], [3, 6], [8, 9], [5, 7, 11]]
  | 34, .blackC => .pruned [] .k6 [[2], [5, 7], [0, 11], [1, 4], [3, 8], [6, 9, 10]]
  | 35, .whiteAB => .pruned [] .k6 [[1], [3], [4], [6, 9], [0, 10, 2], [5, 8, 7]]
  | 35, .whiteBC => .live ⟨35, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 35, .whiteCA => .pruned [] .k6 [[4], [0, 5], [1, 8], [2, 9], [3, 6], [7, 10]]
  | 35, .blackA => .pruned [] .k6 [[5, 6], [0, 11], [1, 9], [2, 10], [3, 7], [4, 8]]
  | 35, .blackB => .live ⟨35, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 4 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 35, .blackC => .pruned [] .k6 [[5, 8], [0, 6], [1, 9], [2, 11], [3, 4], [7, 10]]
  | _, .whiteAB => .pruned [] .k6 [[1], [3], [4], [2, 9], [0, 10, 6], [5, 8, 7]]
  | _, .whiteBC => .live ⟨36, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | _, .whiteCA => .live ⟨36, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | _, .blackA => .pruned [] .k6 [[1], [4], [2, 10], [7, 11], [5, 6, 8], [0, 3, 9]]
  | _, .blackB => .pruned [] .k6 [[3], [4], [2, 10], [8, 11], [5, 6, 7], [0, 9, 1]]
  | _, .blackC => .pruned [] .k6 [[3], [5, 8], [0, 9], [1, 4], [2, 11], [6, 10, 7]]

/-- Live automaton states for $k = 3, s = 2$ (41 states, max $V = 5$). -/
def k3State_2 (sid : Fin 41) : F6Term :=
  match sid.val with
  | 0 => ⟨⟨[0, 1, 2], []⟩, 0, 1, 2, 0, 1, 2⟩
  | 1 => ⟨⟨[0, 1, 2], [(1, 2)]⟩, 0, 1, 2, 0, 1, 2⟩
  | 2 => ⟨⟨[0, 1, 2, 3], [(2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 3 => ⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 0, 1, 2, 0, 1, 2⟩
  | 4 => ⟨⟨[0, 1, 2, 3], [(0, 1), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 5 => ⟨⟨[0, 1, 2, 3], [(1, 2), (1, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 6 => ⟨⟨[0, 1, 2, 3], [(1, 2), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 7 => ⟨⟨[0, 1, 2, 3], [(1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 8 => ⟨⟨[0, 1, 2, 3], [(1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 9 => ⟨⟨[0, 1, 2, 3, 4], [(1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 10 => ⟨⟨[0, 1, 2, 3], [(0, 2), (1, 2), (1, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 11 => ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 12 => ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 13 => ⟨⟨[0, 1, 2, 3], [(0, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 14 => ⟨⟨[0, 1, 2, 3, 4], [(0, 2), (1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 15 => ⟨⟨[0, 1, 2, 3, 4], [(0, 1), (1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 16 => ⟨⟨[0, 1, 2, 3], [(0, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 17 => ⟨⟨[0, 1, 2, 3], [(1, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 18 => ⟨⟨[0, 1, 2, 3], [(1, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 19 => ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 20 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 21 => ⟨⟨[0, 1, 2, 3, 4], [(1, 3), (1, 4), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 22 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 3), (2, 4)]⟩, 0, 1, 2, 3, 1, 4⟩
  | 23 => ⟨⟨[0, 1, 2, 3, 4], [(1, 3), (2, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 24 => ⟨⟨[0, 1, 2, 3], [(0, 2), (1, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 3, 2⟩
  | 25 => ⟨⟨[0, 1, 2, 3, 4], [(0, 1), (0, 2), (1, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 26 => ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 2), (1, 3), (2, 3)]⟩, 0, 1, 2, 0, 1, 3⟩
  | 27 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 2), (1, 4), (2, 3)]⟩, 0, 1, 2, 3, 4, 2⟩
  | 28 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 2), (1, 3), (2, 4)]⟩, 0, 1, 2, 3, 1, 4⟩
  | 29 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 2), (1, 4), (2, 4)]⟩, 0, 1, 2, 3, 4, 2⟩
  | 30 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 2), (1, 4), (2, 4)]⟩, 0, 1, 2, 3, 1, 4⟩
  | 31 => ⟨⟨[0, 1, 2, 3, 4], [(0, 2), (1, 3), (1, 4), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 32 => ⟨⟨[0, 1, 2, 3, 4], [(0, 1), (1, 3), (2, 3), (2, 4)]⟩, 0, 1, 2, 0, 3, 4⟩
  | 33 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 4), (2, 3), (2, 4)]⟩, 0, 1, 2, 3, 4, 2⟩
  | 34 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 4), (2, 3), (2, 4)]⟩, 0, 1, 2, 3, 1, 4⟩
  | 35 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 3), (1, 4), (2, 4)]⟩, 0, 1, 2, 3, 4, 2⟩
  | 36 => ⟨⟨[0, 1, 2, 3, 4], [(0, 1), (0, 3), (1, 2), (1, 3), (2, 4)]⟩, 0, 1, 2, 3, 1, 4⟩
  | 37 => ⟨⟨[0, 1, 2, 3, 4], [(0, 1), (0, 3), (1, 2), (1, 4), (2, 4)]⟩, 0, 1, 2, 3, 1, 4⟩
  | 38 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 2), (1, 4), (2, 3), (2, 4)]⟩, 0, 1, 2, 3, 4, 2⟩
  | 39 => ⟨⟨[0, 1, 2, 3, 4], [(0, 3), (1, 2), (1, 3), (1, 4), (2, 4)]⟩, 0, 1, 2, 3, 1, 4⟩
  | _ => ⟨⟨[0, 1, 2, 3, 4], [(0, 1), (0, 3), (1, 2), (1, 3), (1, 4), (2, 4)]⟩, 0, 1, 2, 3, 1, 4⟩

/-- Glued Y-Δ-Y reduction certificates for all 41 live states at $k = 3, s = 2$. -/
def k3LiveMoves_2 (sid : Fin 41) : List AtomicMove :=
  match sid.val with
  | 0 => [.d2y 9 0 3 7, .y2d 0 5 8 9, .y2d 3 1 6 9, .d2y 10 2 4 7, .sp2 7 9 10, .y2d 2 5 6 10, .d2y 11 1 4 8, .sp2 4 10 11, .y2d 1 6 9 11, .y2d 8 5 9 11, .d2y 12 5 6 9, .y2d 9 10 11 12, .y2d 5 10 11 12, .y2d 12 6 10 11, .sp2 11 6 10, .sp1 10 6, .sp0 6]
  | 1 => [.d2y 9 0 3 7, .y2d 0 5 8 9, .y2d 3 1 6 9, .d2y 10 2 4 7, .sp2 7 9 10, .d2y 11 1 4 8, .sp2 4 10 11, .y2d 8 5 9 11, .y2d 10 2 9 11, .d2y 12 1 2 6, .y2d 1 9 11 12, .y2d 6 5 9 12, .d2y 13 2 5 9, .y2d 9 11 12 13, .y2d 2 11 12 13, .y2d 13 5 11 12, .sp2 12 5 11, .sp1 11 5, .sp0 5]
  | 2 => [.y2d 2 3 7 8, .d2y 10 0 4 8, .y2d 0 6 9 10, .d2y 11 1 4 7, .sp2 4 10 11, .d2y 12 1 5 9, .sp2 1 11 12, .y2d 5 3 8 12, .y2d 9 6 10 12, .y2d 11 7 10 12, .d2y 13 3 6 7, .y2d 3 8 12 13, .y2d 6 10 12 13, .d2y 14 7 8 10, .y2d 10 12 13 14, .y2d 7 12 13 14, .y2d 14 8 12 13, .sp2 13 8 12, .sp1 12 8, .sp0 8]
  | 3 => [.d2y 9 0 3 7, .y2d 3 1 6 9, .d2y 10 2 4 7, .sp2 7 9 10, .d2y 11 1 4 8, .sp2 4 10 11, .y2d 8 0 5 11, .y2d 10 2 9 11, .d2y 12 0 1 9, .d2y 13 0 5 11, .sp2 0 12 13, .y2d 5 2 6 13, .y2d 12 1 9 13, .d2y 14 1 2 6, .y2d 6 9 13 14, .d2y 15 1 9 11, .y2d 11 2 13 15, .y2d 1 13 14 15, .d2y 16 2 9 13, .y2d 13 14 15 16, .y2d 9 14 15 16, .y2d 16 2 14 15, .sp2 15 2 14, .sp1 14 2, .sp0 2]
  | 4 => [.y2d 2 3 7 8, .d2y 10 0 1 4, .y2d 4 7 8 10, .d2y 11 0 6 9, .y2d 0 8 10 11, .y2d 6 3 7 11, .d2y 12 1 5 9, .sp2 9 11 12, .y2d 1 7 10 12, .d2y 13 3 5 8, .sp2 5 12 13, .y2d 3 7 11 13, .d2y 14 7 8 10, .y2d 10 11 12 14, .y2d 8 11 13 14, .d2y 15 7 11 12, .y2d 12 13 14 15, .y2d 11 13 14 15, .y2d 15 7 13 14, .sp2 14 7 13, .sp1 13 7, .sp0 7]
  | 5 => [.y2d 3 1 4 5, .d2y 10 0 4 8, .y2d 0 6 9 10, .y2d 8 2 5 10, .d2y 11 1 4 7, .y2d 4 5 10 11, .d2y 12 2 6 7, .sp2 7 11 12, .d2y 13 6 9 10, .sp2 6 12 13, .y2d 9 1 5 13, .y2d 12 2 11 13, .d2y 14 1 2 5, .y2d 1 11 13 14, .d2y 15 2 10 11, .y2d 10 5 13 15, .y2d 2 13 14 15, .d2y 16 5 11 13, .y2d 13 14 15 16, .y2d 11 14 15 16, .y2d 16 5 14 15, .sp2 15 5 14, .sp1 14 5, .sp0 5]
  | 6 => [.y2d 3 2 5 6, .d2y 10 0 4 8, .y2d 0 6 9 10, .y2d 4 1 7 10, .y2d 8 2 5 10, .d2y 11 1 2 7, .y2d 7 6 10 11, .d2y 12 1 5 9, .y2d 1 10 11 12, .y2d 9 6 10 12, .d2y 13 2 5 6, .y2d 2 10 11 13, .y2d 5 10 12 13, .d2y 14 6 10 11, .y2d 11 12 13 14, .y2d 10 12 13 14, .y2d 14 6 12 13, .sp2 13 6 12, .sp1 12 6, .sp0 6]
  | 7 => [.y2d 2 3 7 8, .d2y 10 0 4 8, .y2d 0 6 9 10, .y2d 4 1 7 10, .d2y 11 1 5 9, .y2d 5 3 8 11, .d2y 12 6 9 10, .sp2 9 11 12, .y2d 6 3 7 12, .d2y 13 1 3 11, .y2d 1 7 10 13, .y2d 11 8 12 13, .d2y 14 3 7 8, .y2d 3 12 13 14, .d2y 15 7 10 12, .y2d 10 8 13 15, .y2d 7 13 14 15, .d2y 16 8 12 13, .y2d 13 14 15 16, .y2d 12 14 15 16, .y2d 16 8 14 15, .sp2 15 8 14, .sp1 14 8, .sp0 8]
  | 8 => [.y2d 1 3 7 9, .d2y 10 0 4 8, .y2d 0 6 9 10, .y2d 4 3 7 10, .d2y 11 2 5 8, .sp2 8 10 11, .y2d 5 3 9 11, .d2y 12 2 3 11, .y2d 11 9 10 12, .d2y 13 2 6 7, .sp2 2 12 13, .y2d 6 9 10 13, .d2y 14 3 7 9, .y2d 3 10 12 14, .y2d 7 10 13 14, .d2y 15 9 10 12, .y2d 12 13 14 15, .y2d 10 13 14 15, .y2d 15 9 13 14, .sp2 14 9 13, .sp1 13 9, .sp0 9]
  | 9 => [.y2d 1 3 8 10, .y2d 2 4 8 9, .d2y 11 0 5 9, .y2d 0 7 10 11, .d2y 12 3 5 8, .sp2 5 11 12, .d2y 13 3 6 10, .sp2 3 12 13, .y2d 6 4 9 13, .y2d 12 8 11 13, .d2y 14 4 7 8, .y2d 4 9 13 14, .d2y 15 7 10 11, .sp2 7 14 15, .y2d 10 8 13 15, .d2y 16 8 9 11, .y2d 11 13 15 16, .y2d 9 13 14 16, .d2y 17 8 13 14, .y2d 14 15 16 17, .y2d 13 15 16 17, .y2d 17 8 15 16, .sp2 16 8 15, .sp1 15 8, .sp0 8]
  | 10 => [.y2d 3 1 4 5, .d2y 10 0 2 8, .y2d 8 4 5 10, .d2y 11 0 4 10, .y2d 10 2 5 11, .d2y 12 0 6 9, .sp2 0 11 12, .y2d 6 2 7 12, .y2d 9 1 5 12, .d2y 13 1 4 7, .y2d 4 5 11 13, .y2d 7 2 12 13, .d2y 14 1 2 5, .y2d 1 12 13 14, .d2y 15 2 11 12, .y2d 11 5 13 15, .y2d 2 13 14 15, .d2y 16 5 12 13, .y2d 13 14 15 16, .y2d 12 14 15 16, .y2d 16 5 14 15, .sp2 15 5 14, .sp1 14 5, .sp0 5]
  | 11 => [.y2d 3 2 5 6, .d2y 10 0 1 9, .y2d 9 5 6 10, .d2y 11 0 4 8, .y2d 0 6 10 11, .y2d 4 1 7 11, .y2d 8 2 5 11, .d2y 12 1 2 7, .y2d 7 6 11 12, .d2y 13 1 5 10, .y2d 10 6 11 13, .y2d 1 11 12 13, .d2y 14 2 5 6, .y2d 2 11 12 14, .y2d 5 11 13 14, .d2y 15 6 11 12, .y2d 12 13 14 15, .y2d 11 13 14 15, .y2d 15 6 13 14, .sp2 14 6 13, .sp1 13 6, .sp0 6]
  | 12 => [.y2d 2 3 7 8, .d2y 10 0 1 4, .y2d 4 7 8 10, .d2y 11 0 6 9, .y2d 0 8 10 11, .y2d 6 3 7 11, .d2y 12 1 5 9, .sp2 9 11 12, .y2d 5 3 8 12, .d2y 13 1 3 12, .y2d 12 8 11 13, .d2y 14 1 7 10, .sp2 1 13 14, .y2d 10 8 11 14, .d2y 15 3 7 8, .y2d 3 11 13 15, .y2d 7 11 14 15, .d2y 16 8 11 13, .y2d 13 14 15 16, .y2d 11 14 15 16, .y2d 16 8 14 15, .sp2 15 8 14, .sp1 14 8, .sp0 8]
  | 13 => [.y2d 1 3 7 9, .d2y 10 0 2 6, .y2d 6 7 9 10, .d2y 11 0 4 8, .y2d 0 9 10 11, .y2d 4 3 7 11, .d2y 12 2 5 8, .sp2 8 11 12, .y2d 5 3 9 12, .d2y 13 2 3 12, .y2d 12 9 11 13, .d2y 14 2 7 10, .sp2 2 13 14, .y2d 10 9 11 14, .d2y 15 3 7 9, .y2d 3 11 13 15, .y2d 7 11 14 15, .d2y 16 9 11 13, .y2d 13 14 15 16, .y2d 11 14 15 16, .y2d 16 9 14 15, .sp2 15 9 14, .sp1 14 9, .sp0 9]
  | 14 => [.y2d 1 3 8 10, .y2d 4 2 6 7, .d2y 11 0 5 9, .y2d 5 3 8 11, .y2d 9 2 6 11, .d2y 12 0 2 11, .y2d 0 7 10 12, .d2y 13 2 7 12, .y2d 12 10 11 13, .y2d 2 6 8 13, .d2y 14 3 6 8, .y2d 3 10 11 14, .d2y 15 6 7 10, .y2d 7 8 13 15, .d2y 16 6 11 14, .y2d 14 8 10 16, .d2y 17 6 13 15, .sp2 6 16 17, .y2d 15 8 10 17, .d2y 18 8 11 13, .y2d 13 10 17 18, .y2d 11 10 16 18, .d2y 19 8 10 16, .y2d 16 17 18 19, .y2d 8 17 18 19, .y2d 19 10 17 18, .sp2 18 10 17, .sp1 17 10, .sp0 10]
  | 15 => [.y2d 2 4 8 9, .y2d 3 1 5 6, .d2y 11 0 7 10, .y2d 7 4 8 11, .y2d 10 1 6 11, .d2y 12 0 1 11, .y2d 0 5 9 12, .d2y 13 1 5 12, .y2d 12 9 11 13, .y2d 1 6 8 13, .d2y 14 4 6 8, .y2d 4 9 11 14, .d2y 15 5 6 9, .y2d 5 8 13 15, .d2y 16 6 11 14, .y2d 14 8 9 16, .d2y 17 6 13 15, .sp2 6 16 17, .y2d 15 8 9 17, .d2y 18 8 11 13, .y2d 13 9 17 18, .y2d 11 9 16 18, .d2y 19 8 9 16, .y2d 16 17 18 19, .y2d 8 17 18 19, .y2d 19 9 17 18, .sp2 18 9 17, .sp1 17 9, .sp0 9]
  | 16 => [.d2y 10 0 2 8, .y2d 2 3 7 10, .y2d 8 4 5 10, .d2y 11 0 4 10, .d2y 12 0 6 9, .sp2 0 11 12, .y2d 6 3 7 12, .y2d 9 1 5 12, .d2y 13 1 4 5, .y2d 4 7 11 13, .d2y 14 1 3 12, .d2y 15 1 7 13, .sp2 1 14 15, .y2d 14 3 12 15, .y2d 13 5 11 15, .d2y 16 3 5 10, .y2d 10 7 11 16, .d2y 17 3 7 16, .y2d 16 5 11 17, .y2d 3 12 15 17, .d2y 18 5 11 12, .y2d 5 15 17 18, .d2y 19 7 11 15, .y2d 11 17 18 19, .y2d 7 12 17 19, .d2y 20 12 15 17, .y2d 17 18 19 20, .y2d 15 18 19 20, .y2d 20 12 18 19, .sp2 19 12 18, .sp1 18 12, .sp0 12]
  | 17 => [.d2y 10 0 4 8, .y2d 0 6 9 10, .y2d 8 2 5 10, .y2d 4 3 7 10, .d2y 11 2 3 5, .y2d 5 9 10 11, .d2y 12 1 3 7, .y2d 3 10 11 12, .y2d 1 2 9 12, .d2y 13 2 6 7, .y2d 6 9 10 13, .y2d 7 10 12 13, .d2y 14 2 9 11, .y2d 11 10 12 14, .d2y 15 2 10 13, .y2d 13 9 12 15, .y2d 2 12 14 15, .d2y 16 9 10 12, .y2d 12 14 15 16, .y2d 10 14 15 16, .y2d 16 9 14 15, .sp2 15 9 14, .sp1 14 9, .sp0 9]
  | 18 => [.d2y 10 0 4 8, .y2d 0 6 9 10, .y2d 4 1 7 10, .y2d 8 2 5 10, .d2y 11 1 2 7, .y2d 7 6 10 11, .d2y 12 1 5 9, .d2y 13 6 9 10, .sp2 9 12 13, .y2d 12 1 5 13, .y2d 6 3 11 13, .d2y 14 2 3 5, .y2d 2 10 11 14, .d2y 15 1 3 13, .d2y 16 3 11 14, .sp2 3 15 16, .y2d 14 5 10 16, .y2d 15 1 13 16, .d2y 17 1 5 10, .y2d 5 13 16 17, .d2y 18 1 11 13, .y2d 11 10 16 18, .y2d 1 16 17 18, .d2y 19 10 13 16, .y2d 16 17 18 19, .y2d 13 17 18 19, .y2d 19 10 17 18, .sp2 18 10 17, .sp1 17 10, .sp0 10]
  | 19 => [.d2y 10 0 1 9, .y2d 1 3 7 10, .y2d 9 5 6 10, .d2y 11 0 4 8, .y2d 0 6 10 11, .y2d 4 3 7 11, .d2y 12 2 5 8, .sp2 8 11 12, .d2y 13 2 3 7, .y2d 2 6 12 13, .d2y 14 3 5 10, .y2d 5 6 12 14, .y2d 3 11 13 14, .d2y 15 6 7 10, .y2d 10 11 14 15, .y2d 7 11 13 15, .d2y 16 6 11 12, .y2d 12 13 14 16, .d2y 17 6 13 15, .y2d 15 11 14 17, .y2d 6 14 16 17, .d2y 18 11 13 14, .y2d 14 16 17 18, .y2d 13 16 17 18, .y2d 18 11 16 17, .sp2 17 11 16, .sp1 16 11, .sp0 11]
  | 20 => [.y2d 1 3 8 10, .y2d 2 4 8 9, .d2y 11 0 3 5, .y2d 5 8 9 11, .d2y 12 0 7 10, .y2d 0 9 11 12, .d2y 13 4 7 8, .sp2 7 12 13, .d2y 14 4 6 9, .sp2 4 13 14, .y2d 6 3 10 14, .y2d 13 8 12 14, .d2y 15 3 8 10, .y2d 10 12 14 15, .d2y 16 3 14 15, .sp2 3 11 16, .y2d 15 8 12 16, .d2y 17 8 9 11, .y2d 11 12 16 17, .y2d 9 12 14 17, .d2y 18 8 12 14, .y2d 14 16 17 18, .y2d 12 16 17 18, .y2d 18 8 16 17, .sp2 17 8 16, .sp1 16 8, .sp0 8]
  | 21 => [.y2d 2 4 8 9, .y2d 3 1 5 6, .d2y 11 0 5 9, .d2y 12 0 7 10, .sp2 0 11 12, .y2d 7 4 8 12, .y2d 10 1 6 12, .d2y 13 1 5 6, .y2d 5 8 11 13, .d2y 14 1 4 12, .d2y 15 1 8 13, .sp2 1 14 15, .y2d 14 4 12 15, .y2d 13 6 11 15, .d2y 16 4 6 9, .y2d 9 8 11 16, .d2y 17 4 8 16, .y2d 16 6 11 17, .y2d 4 12 15 17, .d2y 18 6 11 12, .y2d 6 15 17 18, .d2y 19 8 11 15, .y2d 11 17 18 19, .y2d 8 12 17 19, .d2y 20 12 15 17, .y2d 17 18 19 20, .y2d 15 18 19 20, .y2d 20 12 18 19, .sp2 19 12 18, .sp1 18 12, .sp0 12]
  | 22 => [.y2d 0 3 9 10, .y2d 2 4 8 9, .d2y 11 1 3 5, .y2d 5 8 9 11, .d2y 12 1 6 10, .y2d 1 8 11 12, .d2y 13 4 6 9, .sp2 6 12 13, .d2y 14 4 7 8, .sp2 4 13 14, .y2d 7 3 10 14, .y2d 13 9 12 14, .d2y 15 3 9 10, .y2d 10 12 14 15, .d2y 16 3 14 15, .sp2 3 11 16, .y2d 15 9 12 16, .d2y 17 8 9 11, .y2d 11 12 16 17, .y2d 8 12 14 17, .d2y 18 9 12 14, .y2d 14 16 17 18, .y2d 12 16 17 18, .y2d 18 9 16 17, .sp2 17 9 16, .sp1 16 9, .sp0 9]
  | 23 => [.y2d 1 3 8 10, .y2d 4 2 6 7, .d2y 11 0 5 9, .y2d 0 7 10 11, .y2d 5 3 8 11, .d2y 12 2 6 9, .sp2 9 11 12, .d2y 13 2 3 8, .y2d 2 7 12 13, .d2y 14 3 6 10, .y2d 6 7 12 14, .y2d 3 11 13 14, .d2y 15 7 8 10, .y2d 8 11 13 15, .y2d 10 11 14 15, .d2y 16 7 11 12, .y2d 12 13 14 16, .d2y 17 7 13 15, .y2d 15 11 14 17, .y2d 7 14 16 17, .d2y 18 11 13 14, .y2d 14 16 17 18, .y2d 13 16 17 18, .y2d 18 11 16 17, .sp2 17 11 16, .sp1 16 11, .sp0 11]
  | 24 => [.d2y 10 0 4 8, .y2d 8 2 5 10, .y2d 4 3 7 10, .d2y 11 0 2 6, .y2d 0 9 10 11, .d2y 12 6 9 11, .sp2 6 7 12, .y2d 11 2 10 12, .d2y 13 2 3 5, .y2d 5 9 10 13, .d2y 14 1 3 7, .y2d 3 10 13 14, .y2d 1 2 9 14, .d2y 15 2 7 12, .y2d 12 9 10 15, .y2d 7 10 14 15, .d2y 16 2 9 13, .y2d 13 10 14 16, .d2y 17 2 10 15, .y2d 15 9 14 17, .y2d 2 14 16 17, .d2y 18 9 10 14, .y2d 14 16 17 18, .y2d 10 16 17 18, .y2d 18 9 16 17, .sp2 17 9 16, .sp1 16 9, .sp0 9]
  | 25 => [.y2d 3 1 5 6, .y2d 4 2 6 7, .d2y 11 0 1 10, .y2d 10 6 7 11, .d2y 12 0 2 9, .y2d 9 5 6 12, .d2y 13 0 5 12, .y2d 12 2 6 13, .d2y 14 0 7 11, .sp2 0 13 14, .d2y 15 1 6 11, .sp2 11 14 15, .y2d 1 5 8 15, .y2d 14 7 13 15, .d2y 16 2 6 13, .d2y 17 2 7 8, .sp2 2 16 17, .y2d 8 5 15 17, .y2d 16 6 13 17, .d2y 18 5 6 13, .y2d 5 15 17 18, .d2y 19 6 7 15, .y2d 6 17 18 19, .y2d 7 13 17 19, .d2y 20 13 15 17, .y2d 17 18 19 20, .y2d 15 18 19 20, .y2d 20 13 18 19, .sp2 19 13 18, .sp1 18 13, .sp0 13]
  | 26 => [.d2y 10 0 4 8, .y2d 4 1 7 10, .y2d 8 2 5 10, .d2y 11 0 1 9, .y2d 0 6 10 11, .d2y 12 6 9 11, .sp2 9 5 12, .y2d 11 1 10 12, .d2y 13 1 2 7, .y2d 7 6 10 13, .d2y 14 1 5 12, .d2y 15 6 10 12, .sp2 12 14 15, .y2d 14 1 5 15, .y2d 6 3 13 15, .d2y 16 2 3 5, .y2d 2 10 13 16, .d2y 17 1 3 15, .d2y 18 3 13 16, .sp2 3 17 18, .y2d 16 5 10 18, .y2d 17 1 15 18, .d2y 19 1 5 10, .y2d 5 15 18 19, .d2y 20 1 13 15, .y2d 13 10 18 20, .y2d 1 18 19 20, .d2y 21 10 15 18, .y2d 18 19 20 21, .y2d 15 19 20 21, .y2d 21 10 19 20, .sp2 20 10 19, .sp1 19 10, .sp0 10]
  | 27 => [.y2d 0 3 9 10, .y2d 4 1 5 6, .d2y 11 1 5 8, .d2y 12 2 7 8, .sp2 8 11 12, .d2y 13 3 7 10, .sp2 7 12 13, .y2d 12 2 11 13, .d2y 14 1 2 11, .y2d 1 6 10 14, .y2d 11 5 13 14, .d2y 15 2 3 9, .y2d 3 5 13 15, .d2y 16 2 6 14, .d2y 17 2 13 15, .sp2 2 16 17, .y2d 15 5 9 17, .y2d 16 6 14 17, .d2y 18 5 9 17, .d2y 19 6 9 10, .sp2 9 18 19, .y2d 10 13 14 19, .y2d 18 5 17 19, .d2y 20 5 6 14, .y2d 6 17 19 20, .d2y 21 5 13 17, .y2d 13 14 19 21, .y2d 5 19 20 21, .d2y 22 14 17 19, .y2d 19 20 21 22, .y2d 17 20 21 22, .y2d 22 14 20 21, .sp2 21 14 20, .sp1 20 14, .sp0 14]
  | 28 => [.y2d 0 3 9 10, .y2d 4 2 6 7, .d2y 11 1 5 8, .y2d 5 3 9 11, .d2y 12 2 7 8, .sp2 8 11 12, .d2y 13 1 2 6, .y2d 2 9 12 13, .d2y 14 1 3 11, .y2d 11 9 12 14, .y2d 1 10 13 14, .d2y 15 3 7 10, .d2y 16 3 9 14, .sp2 3 15 16, .y2d 15 7 10 16, .d2y 17 6 7 10, .y2d 6 9 13 17, .y2d 7 12 16 17, .d2y 18 10 13 14, .y2d 14 12 16 18, .d2y 19 9 10 17, .d2y 20 10 16 18, .sp2 10 19 20, .y2d 18 12 13 20, .y2d 19 9 17 20, .d2y 21 9 12 13, .y2d 13 17 20 21, .d2y 22 9 16 17, .y2d 16 12 20 22, .y2d 9 20 21 22, .d2y 23 12 17 20, .y2d 20 21 22 23, .y2d 17 21 22 23, .y2d 23 12 21 22, .sp2 22 12 21, .sp1 21 12, .sp0 12]
  | 29 => [.y2d 0 3 9 10, .d2y 11 1 2 4, .y2d 1 8 10 11, .y2d 4 5 6 11, .d2y 12 2 7 8, .d2y 13 3 7 10, .sp2 7 12 13, .d2y 14 3 5 9, .sp2 3 13 14, .y2d 13 10 12 14, .d2y 15 2 6 9, .y2d 9 10 14 15, .y2d 2 11 12 15, .d2y 16 5 6 11, .d2y 17 6 10 15, .sp2 6 16 17, .y2d 16 5 11 17, .d2y 18 5 8 11, .y2d 8 10 12 18, .y2d 5 14 17 18, .d2y 19 11 12 15, .y2d 15 14 17 19, .d2y 20 10 11 18, .d2y 21 11 17 19, .sp2 11 20 21, .y2d 19 12 14 21, .y2d 20 10 18 21, .d2y 22 10 12 14, .y2d 12 18 21 22, .d2y 23 10 17 18, .y2d 17 14 21 23, .y2d 10 21 22 23, .d2y 24 14 18 21, .y2d 21 22 23 24, .y2d 18 22 23 24, .y2d 24 14 22 23, .sp2 23 14 22, .sp1 22 14, .sp0 14]
  | 30 => [.y2d 0 3 9 10, .d2y 11 1 2 4, .y2d 2 8 9 11, .y2d 4 6 7 11, .d2y 12 1 5 8, .d2y 13 3 5 9, .sp2 5 12 13, .d2y 14 3 7 10, .sp2 3 13 14, .y2d 13 9 12 14, .d2y 15 1 6 10, .y2d 10 9 14 15, .y2d 1 11 12 15, .d2y 16 6 7 11, .d2y 17 6 9 15, .sp2 6 16 17, .y2d 16 7 11 17, .d2y 18 7 8 11, .y2d 8 9 12 18, .y2d 7 14 17 18, .d2y 19 11 12 15, .y2d 15 14 17 19, .d2y 20 9 11 18, .d2y 21 11 17 19, .sp2 11 20 21, .y2d 19 12 14 21, .y2d 20 9 18 21, .d2y 22 9 12 14, .y2d 12 18 21 22, .d2y 23 9 17 18, .y2d 17 14 21 23, .y2d 9 21 22 23, .d2y 24 14 18 21, .y2d 21 22 23 24, .y2d 18 22 23 24, .y2d 24 14 22 23, .sp2 23 14 22, .sp1 22 14, .sp0 14]
  | 31 => [.y2d 3 1 5 6, .d2y 11 0 2 9, .y2d 9 5 6 11, .y2d 2 4 8 11, .d2y 12 0 5 11, .d2y 13 0 7 10, .sp2 0 12 13, .y2d 7 4 8 13, .y2d 10 1 6 13, .d2y 14 1 5 6, .y2d 5 8 12 14, .d2y 15 1 4 13, .d2y 16 1 8 14, .sp2 1 15 16, .y2d 15 4 13 16, .y2d 14 6 12 16, .d2y 17 4 6 11, .y2d 11 8 12 17, .d2y 18 4 8 17, .y2d 17 6 12 18, .y2d 4 13 16 18, .d2y 19 6 12 13, .y2d 6 16 18 19, .d2y 20 8 12 16, .y2d 12 18 19 20, .y2d 8 13 18 20, .d2y 21 13 16 18, .y2d 18 19 20 21, .y2d 16 19 20 21, .y2d 21 13 19 20, .sp2 20 13 19, .sp1 19 13, .sp0 13]
  | 32 => [.y2d 4 2 6 7, .d2y 11 0 1 10, .y2d 10 6 7 11, .y2d 1 3 8 11, .d2y 12 0 5 9, .y2d 0 7 11 12, .y2d 5 3 8 12, .d2y 13 2 6 9, .sp2 9 12 13, .d2y 14 2 3 8, .y2d 2 7 13 14, .d2y 15 3 6 11, .y2d 6 7 13 15, .y2d 3 12 14 15, .d2y 16 7 8 11, .y2d 11 12 15 16, .y2d 8 12 14 16, .d2y 17 7 12 13, .y2d 13 14 15 17, .d2y 18 7 14 16, .y2d 16 12 15 18, .y2d 7 15 17 18, .d2y 19 12 14 15, .y2d 15 17 18 19, .y2d 14 17 18 19, .y2d 19 12 17 18, .sp2 18 12 17, .sp1 17 12, .sp0 12]
  | 33 => [.y2d 0 3 9 10, .y2d 1 4 8 10, .d2y 11 2 3 7, .y2d 7 8 10 11, .d2y 12 2 4 6, .y2d 6 9 10 12, .d2y 13 2 8 11, .y2d 11 3 10 13, .d2y 14 2 9 12, .sp2 2 13 14, .d2y 15 4 10 12, .sp2 12 14 15, .y2d 4 5 8 15, .y2d 14 9 13 15, .d2y 16 3 5 9, .y2d 3 10 13 16, .d2y 17 5 8 15, .sp2 5 16 17, .y2d 8 10 13 17, .d2y 18 9 10 15, .y2d 15 13 17 18, .y2d 9 13 16 18, .d2y 19 10 13 16, .y2d 16 17 18 19, .y2d 13 17 18 19, .y2d 19 10 17 18, .sp2 18 10 17, .sp1 17 10, .sp0 10]
  | 34 => [.y2d 0 3 9 10, .d2y 11 1 4 6, .y2d 6 9 10 11, .y2d 4 2 7 11, .d2y 12 1 5 8, .y2d 1 10 11 12, .y2d 5 3 9 12, .d2y 13 2 7 8, .sp2 8 12 13, .d2y 14 2 3 9, .y2d 2 11 13 14, .d2y 15 3 7 10, .y2d 7 11 13 15, .y2d 3 12 14 15, .d2y 16 9 10 11, .y2d 9 12 14 16, .y2d 10 12 15 16, .d2y 17 11 12 13, .y2d 13 14 15 17, .d2y 18 11 14 16, .y2d 16 12 15 18, .y2d 11 15 17 18, .d2y 19 12 14 15, .y2d 15 17 18 19, .y2d 14 17 18 19, .y2d 19 12 17 18, .sp2 18 12 17, .sp1 17 12, .sp0 12]
  | 35 => [.y2d 0 3 9 10, .d2y 11 2 4 6, .y2d 6 9 10 11, .y2d 4 1 5 11, .d2y 12 1 5 8, .d2y 13 2 7 8, .sp2 8 12 13, .y2d 2 9 11 13, .y2d 7 3 10 13, .d2y 14 1 3 10, .y2d 1 11 12 14, .d2y 15 3 5 9, .y2d 5 11 12 15, .y2d 3 13 14 15, .d2y 16 9 10 11, .y2d 9 13 15 16, .y2d 10 13 14 16, .d2y 17 11 12 13, .y2d 12 14 15 17, .d2y 18 11 14 16, .y2d 16 13 15 18, .y2d 11 15 17 18, .d2y 19 13 14 15, .y2d 15 17 18 19, .y2d 14 17 18 19, .y2d 19 13 17 18, .sp2 18 13 17, .sp1 17 13, .sp0 13]
  | 36 => [.y2d 4 2 6 7, .d2y 11 0 1 3, .y2d 0 9 10 11, .y2d 3 5 7 11, .d2y 12 1 2 8, .y2d 8 5 7 12, .d2y 13 1 5 12, .d2y 14 2 7 12, .sp2 12 13 14, .d2y 15 2 6 9, .sp2 2 14 15, .y2d 14 7 13 15, .d2y 16 1 6 10, .y2d 6 7 15 16, .y2d 1 11 13 16, .d2y 17 5 7 13, .y2d 5 9 11 17, .d2y 18 7 10 16, .d2y 19 9 10 11, .sp2 10 18 19, .y2d 18 7 16 19, .y2d 9 15 17 19, .d2y 20 11 13 16, .y2d 13 15 17 20, .d2y 21 7 11 19, .d2y 22 11 17 20, .sp2 11 21 22, .y2d 20 15 16 22, .y2d 21 7 19 22, .d2y 23 7 15 16, .y2d 16 19 22 23, .d2y 24 7 17 19, .y2d 17 15 22 24, .y2d 7 22 23 24, .d2y 25 15 19 22, .y2d 22 23 24 25, .y2d 19 23 24 25, .y2d 25 15 23 24, .sp2 24 15 23, .sp1 23 15, .sp0 15]
  | 37 => [.y2d 3 0 5 7, .d2y 11 0 7 10, .d2y 12 1 6 10, .sp2 10 11 12, .y2d 11 0 7 12, .y2d 6 4 9 12, .d2y 13 1 2 8, .y2d 2 4 9 13, .d2y 14 5 7 8, .sp2 8 13 14, .d2y 15 0 1 5, .y2d 5 9 14 15, .d2y 16 0 7 12, .y2d 0 9 15 16, .y2d 7 4 14 16, .d2y 17 1 4 12, .d2y 18 9 12 16, .sp2 12 17 18, .y2d 17 1 4 18, .d2y 19 1 4 13, .y2d 13 9 14 19, .y2d 1 15 18 19, .d2y 20 4 14 16, .y2d 16 15 18 20, .d2y 21 4 9 19, .d2y 22 4 18 20, .sp2 4 21 22, .y2d 20 14 15 22, .y2d 21 9 19 22, .d2y 23 9 14 15, .y2d 14 19 22 23, .d2y 24 9 18 19, .y2d 18 15 22 24, .y2d 9 22 23 24, .d2y 25 15 19 22, .y2d 22 23 24 25, .y2d 19 23 24 25, .y2d 25 15 23 24, .sp2 24 15 23, .sp1 23 15, .sp0 15]
  | 38 => [.y2d 0 3 9 10, .d2y 11 1 2 4, .y2d 1 8 10 11, .y2d 4 5 6 11, .d2y 12 2 3 7, .y2d 7 8 10 12, .d2y 13 2 8 12, .d2y 14 3 10 12, .sp2 12 13 14, .d2y 15 3 5 9, .sp2 3 14 15, .y2d 14 10 13 15, .d2y 16 2 6 9, .y2d 9 10 15 16, .y2d 2 11 13 16, .d2y 17 5 6 11, .d2y 18 6 10 16, .sp2 6 17 18, .y2d 17 5 11 18, .d2y 19 5 8 11, .y2d 8 10 13 19, .y2d 5 15 18 19, .d2y 20 11 13 16, .y2d 16 15 18 20, .d2y 21 10 11 19, .d2y 22 11 18 20, .sp2 11 21 22, .y2d 20 13 15 22, .y2d 21 10 19 22, .d2y 23 10 13 15, .y2d 13 19 22 23, .d2y 24 10 18 19, .y2d 18 15 22 24, .y2d 10 22 23 24, .d2y 25 15 19 22, .y2d 22 23 24 25, .y2d 19 23 24 25, .y2d 25 15 23 24, .sp2 24 15 23, .sp1 23 15, .sp0 15]
  | 39 => [.y2d 0 3 9 10, .d2y 11 1 2 4, .y2d 2 8 9 11, .y2d 4 6 7 11, .d2y 12 1 3 5, .y2d 5 8 9 12, .d2y 13 1 8 12, .d2y 14 3 9 12, .sp2 12 13 14, .d2y 15 3 7 10, .sp2 3 14 15, .y2d 14 9 13 15, .d2y 16 1 6 10, .y2d 10 9 15 16, .y2d 1 11 13 16, .d2y 17 6 7 11, .d2y 18 6 9 16, .sp2 6 17 18, .y2d 17 7 11 18, .d2y 19 7 8 11, .y2d 8 9 13 19, .y2d 7 15 18 19, .d2y 20 11 13 16, .y2d 16 15 18 20, .d2y 21 9 11 19, .d2y 22 11 18 20, .sp2 11 21 22, .y2d 20 13 15 22, .y2d 21 9 19 22, .d2y 23 9 13 15, .y2d 13 19 22 23, .d2y 24 9 18 19, .y2d 18 15 22 24, .y2d 9 22 23 24, .d2y 25 15 19 22, .y2d 22 23 24 25, .y2d 19 23 24 25, .y2d 25 15 23 24, .sp2 24 15 23, .sp1 23 15, .sp0 15]
  | _ => [.d2y 11 0 1 3, .y2d 0 9 10 11, .y2d 3 5 7 11, .d2y 12 1 2 8, .y2d 8 5 7 12, .y2d 2 4 9 12, .d2y 13 1 4 6, .y2d 6 9 10 13, .d2y 14 1 10 13, .d2y 15 4 9 13, .sp2 13 14 15, .d2y 16 4 7 12, .sp2 4 15 16, .y2d 15 9 14 16, .d2y 17 1 5 12, .y2d 12 9 16 17, .y2d 1 11 14 17, .d2y 18 5 7 11, .d2y 19 5 9 17, .sp2 5 18 19, .y2d 18 7 11 19, .d2y 20 7 10 11, .y2d 10 9 14 20, .y2d 7 16 19 20, .d2y 21 11 14 17, .y2d 17 16 19 21, .d2y 22 9 11 20, .d2y 23 11 19 21, .sp2 11 22 23, .y2d 21 14 16 23, .y2d 22 9 20 23, .d2y 24 9 14 16, .y2d 14 20 23 24, .d2y 25 9 19 20, .y2d 19 16 23 25, .y2d 9 23 24 25, .d2y 26 16 20 23, .y2d 23 24 25 26, .y2d 20 24 25 26, .y2d 26 16 24 25, .sp2 25 16 24, .sp1 24 16, .sp0 16]

/-- Transitions (live or pruned) for $k = 3, s = 2$ (41 × 6 = 246 entries). -/
def k3Trans_2 (sid : Fin 41) (op : Op6) : K3Trans 41 :=
  match sid.val, op with
  | 0, .whiteAB => .live ⟨1, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0)]
  | 0, .whiteBC => .live ⟨1, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 0, .whiteCA => .live ⟨1, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1)]
  | 0, .blackA => .live ⟨2, by decide⟩ ⟨2, by decide⟩ [] [(3, 3), (0, 2), (1, 0), (2, 1)]
  | 0, .blackB => .live ⟨2, by decide⟩ ⟨1, by decide⟩ [] [(3, 3), (0, 1), (1, 2), (2, 0)]
  | 0, .blackC => .live ⟨2, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 1, .whiteAB => .live ⟨3, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 1, .whiteBC => .live ⟨1, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 1, .whiteCA => .live ⟨3, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1)]
  | 1, .blackA => .live ⟨4, by decide⟩ ⟨2, by decide⟩ [] [(3, 3), (0, 2), (1, 0), (2, 1)]
  | 1, .blackB => .live ⟨5, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 1, .blackC => .live ⟨6, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 2, .whiteAB => .live ⟨4, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 2, .whiteBC => .live ⟨7, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 2, .whiteCA => .live ⟨8, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3)]
  | 2, .blackA => .live ⟨9, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 2, .blackB => .live ⟨9, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 2, .blackC => .live ⟨2, by decide⟩ ⟨0, by decide⟩ [.sp2 3 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 3, .whiteAB => .live ⟨3, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 3, .whiteBC => .live ⟨3, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2)]
  | 3, .whiteCA => .pruned [] .k6 [[0], [1], [2], [3, 7], [4, 8], [5, 6]]
  | 3, .blackA => .live ⟨10, by decide⟩ ⟨1, by decide⟩ [] [(3, 3), (0, 1), (1, 2), (2, 0)]
  | 3, .blackB => .pruned [] .k6 [[0], [1], [3, 4], [2, 8], [5, 9], [6, 7]]
  | 3, .blackC => .live ⟨11, by decide⟩ ⟨0, by decide⟩ [] [(3, 3), (0, 0), (1, 1), (2, 2)]
  | 4, .whiteAB => .live ⟨4, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 4, .whiteBC => .live ⟨12, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 4, .whiteCA => .live ⟨13, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3)]
  | 4, .blackA => .live ⟨14, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 4, .blackB => .live ⟨15, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 4, .blackC => .live ⟨4, by decide⟩ ⟨0, by decide⟩ [.sp2 3 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 5, .whiteAB => .live ⟨16, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 3)]
  | 5, .whiteBC => .live ⟨17, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 5, .whiteCA => .live ⟨10, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 5, .blackA => .live ⟨14, by decide⟩ ⟨1, by decide⟩ [] [(4, 3), (0, 1), (1, 2), (2, 0), (3, 4)]
  | 5, .blackB => .live ⟨5, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 5, .blackC => .pruned [] .p7 [[0], [6], [8], [4, 7], [1, 10], [2, 9], [3, 5]]
  | 6, .whiteAB => .live ⟨11, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 6, .whiteBC => .live ⟨18, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 6, .whiteCA => .live ⟨19, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3)]
  | 6, .blackA => .live ⟨15, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 6, .blackB => .pruned [] .p7 [[1], [5], [3, 7], [4, 6], [0, 10], [2, 9], [8]]
  | 6, .blackC => .live ⟨6, by decide⟩ ⟨0, by decide⟩ [.sp2 3 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 7, .whiteAB => .live ⟨12, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 7, .whiteBC => .live ⟨7, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 7, .whiteCA => .pruned [] .k6 [[0], [3], [1, 4], [2, 8], [5, 9], [6, 7]]
  | 7, .blackA => .live ⟨20, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 7, .blackB => .live ⟨21, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 7, .blackC => .live ⟨18, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 8, .whiteAB => .pruned [] .k6 [[0], [3], [1, 9], [2, 6], [4, 7], [5, 8]]
  | 8, .whiteBC => .live ⟨8, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 8, .whiteCA => .live ⟨13, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 8, .blackA => .live ⟨22, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 8, .blackB => .live ⟨17, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 8, .blackC => .live ⟨23, by decide⟩ ⟨0, by decide⟩ [] [(4, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 9, .whiteAB => .live ⟨20, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 9, .whiteBC => .pruned [] .p7 [[4], [9], [1, 10], [0, 7], [2, 8], [3, 5], [6]]
  | 9, .whiteCA => .live ⟨22, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)]
  | 9, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 9, .blackB => .live ⟨9, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 9, .blackC => .live ⟨9, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 10, .whiteAB => .pruned [] .k6 [[0], [2], [1, 3], [4, 8], [5, 9], [6, 7]]
  | 10, .whiteBC => .live ⟨24, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 10, .whiteCA => .live ⟨10, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 10, .blackA => .live ⟨25, by decide⟩ ⟨1, by decide⟩ [] [(4, 3), (0, 1), (1, 2), (2, 0), (3, 4)]
  | 10, .blackB => .live ⟨10, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 10, .blackC => .pruned [] .k6 [[0], [2], [4, 7], [1, 10], [5, 8], [6, 9]]
  | 11, .whiteAB => .live ⟨11, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 11, .whiteBC => .live ⟨26, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 11, .whiteCA => .pruned [] .k6 [[0], [1], [2, 3], [4, 8], [5, 9], [6, 7]]
  | 11, .blackA => .live ⟨25, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 11, .blackB => .pruned [] .k6 [[0], [1], [4, 5], [2, 9], [6, 10], [7, 8]]
  | 11, .blackC => .live ⟨11, by decide⟩ ⟨0, by decide⟩ [.sp2 3 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 12, .whiteAB => .live ⟨12, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 12, .whiteBC => .live ⟨12, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 12, .whiteCA => .pruned [] .k6 [[0], [1], [3], [5, 9], [6, 7], [2, 8, 4]]
  | 12, .blackA => .live ⟨27, by decide⟩ ⟨1, by decide⟩ [] [(4, 4), (0, 1), (1, 2), (2, 0), (3, 3)]
  | 12, .blackB => .pruned [] .k6 [[0], [1], [4, 5], [6, 10], [7, 8], [2, 3, 9]]
  | 12, .blackC => .live ⟨26, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 13, .whiteAB => .pruned [] .k6 [[0], [2], [3], [4, 8], [5, 9], [1, 7, 6]]
  | 13, .whiteBC => .live ⟨13, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 13, .whiteCA => .live ⟨13, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 13, .blackA => .live ⟨28, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 13, .blackB => .live ⟨24, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 13, .blackC => .pruned [] .k6 [[0], [2], [4, 7], [5, 8], [6, 9], [1, 3, 10]]
  | 14, .whiteAB => .live ⟨27, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3), (4, 4)]
  | 14, .whiteBC => .pruned [] .k6 [[0], [1, 10], [2, 8], [3, 5], [4, 7], [6, 9]]
  | 14, .whiteCA => .live ⟨29, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3), (4, 4)]
  | 14, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 14, .blackB => .live ⟨14, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 14, .blackC => .live ⟨14, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 15, .whiteAB => .live ⟨30, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)]
  | 15, .whiteBC => .pruned [] .k6 [[0], [1, 8], [2, 9], [3, 5], [4, 7], [6, 10]]
  | 15, .whiteCA => .live ⟨28, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)]
  | 15, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 15, .blackB => .live ⟨15, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 15, .blackC => .live ⟨15, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 16, .whiteAB => .pruned [] .k6 [[0], [1], [2, 3], [4, 8], [5, 9], [6, 7]]
  | 16, .whiteBC => .live ⟨16, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 16, .whiteCA => .pruned [] .k6 [[0], [3], [1, 4], [2, 8], [5, 9], [6, 7]]
  | 16, .blackA => .pruned [] .k6 [[1], [4, 5], [0, 10], [2, 8], [3, 7], [6, 9]]
  | 16, .blackB => .live ⟨31, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 16, .blackC => .pruned [] .k6 [[0], [4, 7], [1, 10], [2, 3], [5, 8], [6, 9]]
  | 17, .whiteAB => .pruned [] .k6 [[0], [3], [1, 9], [2, 6], [4, 7], [5, 8]]
  | 17, .whiteBC => .live ⟨17, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 17, .whiteCA => .live ⟨24, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 17, .blackA => .live ⟨29, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 17, .blackB => .live ⟨17, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 17, .blackC => .pruned [] .k6 [[2], [4, 7], [0, 9], [1, 10], [3, 6], [5, 8]]
  | 18, .whiteAB => .live ⟨26, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 18, .whiteBC => .live ⟨18, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 18, .whiteCA => .pruned [] .k6 [[0], [3], [1, 4], [2, 8], [5, 9], [6, 7]]
  | 18, .blackA => .live ⟨30, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 18, .blackB => .pruned [] .k6 [[1], [4, 6], [0, 10], [2, 9], [3, 7], [5, 8]]
  | 18, .blackC => .live ⟨18, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 19, .whiteAB => .pruned [] .k6 [[0], [3], [1, 9], [2, 6], [4, 7], [5, 8]]
  | 19, .whiteBC => .live ⟨19, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 19, .whiteCA => .pruned [] .k6 [[0], [2], [1, 3], [4, 8], [5, 9], [6, 7]]
  | 19, .blackA => .pruned [] .k6 [[2], [4, 7], [0, 9], [1, 8], [3, 5], [6, 10]]
  | 19, .blackB => .pruned [] .k6 [[0], [4, 5], [1, 3], [2, 9], [6, 10], [7, 8]]
  | 19, .blackC => .live ⟨32, by decide⟩ ⟨0, by decide⟩ [] [(4, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 20, .whiteAB => .live ⟨20, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 20, .whiteBC => .pruned [] .k6 [[0], [3], [1, 10], [4, 7], [5, 8], [6, 9]]
  | 20, .whiteCA => .live ⟨33, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3), (4, 4)]
  | 20, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 20, .blackB => .live ⟨30, by decide⟩ ⟨1, by decide⟩ [.y2d 3 0 1 5] [(5, 4), (0, 1), (1, 2), (2, 0), (4, 3)]
  | 20, .blackC => .live ⟨20, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 21, .whiteAB => .live ⟨34, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)]
  | 21, .whiteBC => .pruned [] .k6 [[4], [0, 7], [1, 10], [2, 8], [3, 5], [6, 9]]
  | 21, .whiteCA => .pruned [] .k6 [[0], [4], [2, 9], [6, 10], [7, 8], [1, 3, 5]]
  | 21, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 21, .blackB => .live ⟨21, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 21, .blackC => .pruned [] .k6 [[5, 7], [0, 11], [1, 4], [2, 10], [3, 6], [8, 9]]
  | 22, .whiteAB => .live ⟨22, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 22, .whiteBC => .live ⟨33, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)]
  | 22, .whiteCA => .pruned [] .k6 [[1], [3], [0, 10], [4, 6], [5, 9], [7, 8]]
  | 22, .blackA => .live ⟨29, by decide⟩ ⟨1, by decide⟩ [.y2d 3 0 1 5] [(5, 4), (0, 1), (1, 2), (2, 0), (4, 3)]
  | 22, .blackB => .pruned [] .k6 [[5, 7], [0, 11], [1, 9], [2, 10], [3, 6], [4, 8]]
  | 22, .blackC => .live ⟨22, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 23, .whiteAB => .pruned [] .k6 [[0], [3], [1, 10], [5, 8], [6, 9], [2, 4, 7]]
  | 23, .whiteBC => .pruned [] .k6 [[3], [0, 5], [1, 10], [2, 8], [4, 7], [6, 9]]
  | 23, .whiteCA => .live ⟨35, by decide⟩ ⟨2, by decide⟩ [] [(0, 2), (1, 0), (2, 1), (3, 3), (4, 4)]
  | 23, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 23, .blackB => .pruned [] .k6 [[5, 7], [0, 10], [1, 11], [2, 3], [4, 8], [6, 9]]
  | 23, .blackC => .live ⟨23, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 24, .whiteAB => .pruned [] .k6 [[0], [2], [3], [1, 9], [4, 7], [5, 8]]
  | 24, .whiteBC => .live ⟨24, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 24, .whiteCA => .live ⟨24, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 24, .blackA => .live ⟨36, by decide⟩ ⟨2, by decide⟩ [] [(4, 4), (0, 2), (1, 0), (2, 1), (3, 3)]
  | 24, .blackB => .live ⟨24, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 24, .blackC => .pruned [] .k6 [[0], [2], [4, 7], [1, 10], [5, 8], [6, 9]]
  | 25, .whiteAB => .live ⟨37, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)]
  | 25, .whiteBC => .pruned [] .k6 [[0], [1, 10], [2, 8], [3, 5], [4, 7], [6, 9]]
  | 25, .whiteCA => .live ⟨36, by decide⟩ ⟨1, by decide⟩ [] [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)]
  | 25, .blackA => .pruned [] .k6 [[0], [5, 8], [1, 9], [2, 4], [6, 10], [7, 11]]
  | 25, .blackB => .live ⟨25, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 25, .blackC => .live ⟨25, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 26, .whiteAB => .live ⟨26, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 26, .whiteBC => .live ⟨26, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3)]
  | 26, .whiteCA => .pruned [] .k6 [[0], [1], [3], [2, 8], [5, 9], [6, 7]]
  | 26, .blackA => .live ⟨37, by decide⟩ ⟨0, by decide⟩ [] [(4, 3), (0, 0), (1, 1), (2, 2), (3, 4)]
  | 26, .blackB => .pruned [] .k6 [[0], [1], [4, 5], [2, 9], [6, 10], [7, 8]]
  | 26, .blackC => .live ⟨26, by decide⟩ ⟨0, by decide⟩ [.y2d 3 1 2 4] [(4, 3), (0, 0), (1, 1), (2, 2)]
  | 27, .whiteAB => .pruned [] .k6 [[2], [3], [0, 9], [4, 6], [5, 8], [7, 10]]
  | 27, .whiteBC => .live ⟨38, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 27, .whiteCA => .live ⟨27, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 27, .blackA => .live ⟨37, by decide⟩ ⟨2, by decide⟩ [.y2d 3 0 2 5] [(5, 4), (0, 2), (1, 0), (2, 1), (4, 3)]
  | 27, .blackB => .live ⟨27, by decide⟩ ⟨0, by decide⟩ [.sp2 4 1 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 27, .blackC => .pruned [] .k6 [[2], [5, 8], [0, 3], [1, 11], [6, 9], [7, 10]]
  | 28, .whiteAB => .live ⟨28, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 28, .whiteBC => .live ⟨39, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 28, .whiteCA => .pruned [] .k6 [[1], [3], [0, 10], [4, 6], [5, 9], [7, 8]]
  | 28, .blackA => .live ⟨36, by decide⟩ ⟨0, by decide⟩ [.y2d 3 0 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 28, .blackB => .pruned [] .k6 [[1], [5, 7], [0, 11], [2, 10], [3, 6], [4, 8, 9]]
  | 28, .blackC => .live ⟨28, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 29, .whiteAB => .pruned [] .k6 [[2], [4], [1, 10], [3, 7], [5, 8], [0, 9, 6]]
  | 29, .whiteBC => .live ⟨29, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 29, .whiteCA => .live ⟨38, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 29, .blackA => .live ⟨29, by decide⟩ ⟨0, by decide⟩ [.sp2 3 0 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 29, .blackB => .live ⟨29, by decide⟩ ⟨0, by decide⟩ [.y2d 4 1 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 29, .blackC => .pruned [] .k6 [[2], [5, 8], [1, 11], [4, 7], [6, 9], [0, 3, 10]]
  | 30, .whiteAB => .live ⟨39, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 30, .whiteBC => .live ⟨30, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 30, .whiteCA => .pruned [] .k6 [[1], [4], [2, 9], [3, 5], [7, 8], [0, 10, 6]]
  | 30, .blackA => .live ⟨30, by decide⟩ ⟨0, by decide⟩ [.sp2 3 0 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 30, .blackB => .pruned [] .k6 [[1], [5, 7], [0, 11], [2, 10], [4, 8], [3, 6, 9]]
  | 30, .blackC => .live ⟨30, by decide⟩ ⟨0, by decide⟩ [.y2d 4 1 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 31, .whiteAB => .pruned [] .k6 [[0], [1, 3], [2, 4], [5, 9], [6, 10], [7, 8]]
  | 31, .whiteBC => .pruned [] .k6 [[0], [1, 10], [2, 8], [3, 5], [4, 7], [6, 9]]
  | 31, .whiteCA => .pruned [] .k6 [[0], [4], [2, 9], [6, 10], [7, 8], [1, 3, 5]]
  | 31, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 31, .blackB => .live ⟨31, by decide⟩ ⟨0, by decide⟩ [.sp2 3 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 31, .blackC => .pruned [] .k6 [[0], [5, 8], [1, 11], [2, 4], [6, 9], [7, 10]]
  | 32, .whiteAB => .pruned [] .k6 [[0], [3], [1, 10], [5, 8], [6, 9], [2, 4, 7]]
  | 32, .whiteBC => .pruned [] .k6 [[0], [1, 8], [2, 9], [3, 5], [4, 7], [6, 10]]
  | 32, .whiteCA => .pruned [] .k6 [[0], [1, 3], [2, 4], [5, 9], [6, 10], [7, 8]]
  | 32, .blackA => .pruned [] .k6 [[5, 8], [0, 10], [1, 11], [2, 9], [3, 6], [4, 7]]
  | 32, .blackB => .pruned [] .k6 [[0], [5, 6], [1, 3], [2, 10], [7, 11], [8, 9]]
  | 32, .blackC => .live ⟨32, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 33, .whiteAB => .pruned [] .k6 [[2], [3], [4], [5, 9], [0, 10, 6], [1, 8, 7]]
  | 33, .whiteBC => .live ⟨33, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 33, .whiteCA => .live ⟨33, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 33, .blackA => .live ⟨39, by decide⟩ ⟨2, by decide⟩ [.y2d 3 0 2 5] [(5, 4), (0, 2), (1, 0), (2, 1), (4, 3)]
  | 33, .blackB => .live ⟨38, by decide⟩ ⟨0, by decide⟩ [.y2d 4 1 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 33, .blackC => .pruned [] .k6 [[2], [5, 8], [0, 3], [6, 9], [7, 10], [1, 4, 11]]
  | 34, .whiteAB => .pruned [] .k6 [[1], [3], [0, 10], [5, 9], [7, 8], [2, 4, 6]]
  | 34, .whiteBC => .live ⟨34, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 34, .whiteCA => .pruned [] .k6 [[1], [4], [2, 8], [3, 5], [6, 9], [7, 10]]
  | 34, .blackA => .pruned [] .k6 [[1], [5, 6], [2, 9], [4, 8], [7, 10], [0, 3, 11]]
  | 34, .blackB => .pruned [] .k6 [[5, 7], [0, 11], [1, 9], [2, 10], [3, 6], [4, 8]]
  | 34, .blackC => .pruned [] .k6 [[1], [5, 7], [0, 11], [6, 10], [8, 9], [2, 3, 4]]
  | 35, .whiteAB => .pruned [] .k6 [[2], [4], [1, 8], [3, 7], [5, 9], [6, 10]]
  | 35, .whiteBC => .live ⟨35, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 35, .whiteCA => .pruned [] .k6 [[2], [3], [0, 9], [5, 8], [7, 10], [1, 4, 6]]
  | 35, .blackA => .pruned [] .k6 [[2], [5, 8], [1, 9], [4, 6], [7, 11], [0, 3, 10]]
  | 35, .blackB => .pruned [] .k6 [[2], [5, 7], [0, 10], [6, 9], [8, 11], [1, 3, 4]]
  | 35, .blackC => .pruned [] .k6 [[5, 8], [0, 11], [1, 9], [2, 10], [3, 6], [4, 7]]
  | 36, .whiteAB => .live ⟨36, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 36, .whiteBC => .live ⟨40, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 36, .whiteCA => .pruned [] .k6 [[1], [3], [0, 10], [4, 6], [5, 9], [7, 8]]
  | 36, .blackA => .live ⟨36, by decide⟩ ⟨0, by decide⟩ [.y2d 3 0 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 36, .blackB => .pruned [] .k6 [[1], [5, 7], [0, 11], [2, 10], [3, 6], [4, 8, 9]]
  | 36, .blackC => .live ⟨36, by decide⟩ ⟨0, by decide⟩ [.sp2 4 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 37, .whiteAB => .live ⟨40, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 37, .whiteBC => .live ⟨37, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 37, .whiteCA => .pruned [] .k6 [[1], [4], [0, 3], [2, 9], [6, 10], [7, 8]]
  | 37, .blackA => .live ⟨37, by decide⟩ ⟨0, by decide⟩ [.sp2 3 0 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 37, .blackB => .pruned [] .k6 [[1], [5, 7], [0, 11], [2, 10], [4, 8], [3, 6, 9]]
  | 37, .blackC => .live ⟨37, by decide⟩ ⟨0, by decide⟩ [.y2d 4 1 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 38, .whiteAB => .pruned [] .k6 [[2], [3], [4], [5, 9], [0, 10, 6], [1, 8, 7]]
  | 38, .whiteBC => .live ⟨38, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 38, .whiteCA => .live ⟨38, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 38, .blackA => .live ⟨40, by decide⟩ ⟨2, by decide⟩ [.y2d 3 0 2 5] [(5, 4), (0, 2), (1, 0), (2, 1), (4, 3)]
  | 38, .blackB => .live ⟨38, by decide⟩ ⟨0, by decide⟩ [.y2d 4 1 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | 38, .blackC => .pruned [] .k6 [[2], [5, 8], [0, 3], [1, 11], [6, 9], [7, 10]]
  | 39, .whiteAB => .live ⟨39, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 39, .whiteBC => .live ⟨39, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | 39, .whiteCA => .pruned [] .k6 [[1], [3], [4], [7, 10], [0, 9, 6], [2, 8, 5]]
  | 39, .blackA => .live ⟨40, by decide⟩ ⟨0, by decide⟩ [.y2d 3 0 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | 39, .blackB => .pruned [] .k6 [[1], [5, 7], [0, 11], [2, 10], [3, 6], [4, 8]]
  | 39, .blackC => .live ⟨39, by decide⟩ ⟨0, by decide⟩ [.y2d 4 1 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]
  | _, .whiteAB => .live ⟨40, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | _, .whiteBC => .live ⟨40, by decide⟩ ⟨0, by decide⟩ [] [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  | _, .whiteCA => .pruned [] .k6 [[1], [3], [4], [7, 10], [0, 9, 6], [2, 8, 5]]
  | _, .blackA => .live ⟨40, by decide⟩ ⟨0, by decide⟩ [.y2d 3 0 1 5] [(5, 3), (0, 0), (1, 1), (2, 2), (4, 4)]
  | _, .blackB => .pruned [] .k6 [[1], [5, 7], [0, 11], [2, 10], [3, 6], [4, 8]]
  | _, .blackC => .live ⟨40, by decide⟩ ⟨0, by decide⟩ [.y2d 4 1 2 5] [(5, 4), (0, 0), (1, 1), (2, 2), (3, 3)]

/-! #### Kernel Verification of All 115 Live States & 690 Transitions at $k = 3$ -/

private def allOp6 : List Op6 :=
  [.whiteAB, .whiteBC, .whiteCA, .blackA, .blackB, .blackC]

private theorem mem_allOp6 (op : Op6) : op ∈ allOp6 := by
  cases op <;> simp [allOp6]

private def checkK3State (n : Nat) (s : Fin 3)
    (stateFn : Fin n → F6Term)
    (liveMovesFn : Fin n → List AtomicMove)
    (transFn : Fin n → Op6 → K3Trans n) (sid : Fin n) : Bool :=
  let st := stateFn sid
  f6Valid st &&
  checkRedMoves6 (fGluePos6 st 3 s) (liveMovesFn sid) &&
  allOp6.all fun op =>
    let st' := fApplyOp6 st op
    match transFn sid op with
    | .live tid rot moves perm => checkTermCert6 st' (stateFn tid) rot moves perm
    | .pruned moves m bs => checkPrunedCert (fGluePos6 st' 3 s) moves m bs

private def checkK3Chunk (n : Nat) (s : Fin 3)
    (stateFn : Fin n → F6Term)
    (liveMovesFn : Fin n → List AtomicMove)
    (transFn : Fin n → Op6 → K3Trans n) (lo hi : Nat) : Bool :=
  (List.finRange n).all fun sid =>
    if lo ≤ sid.val && sid.val < hi then
      checkK3State n s stateFn liveMovesFn transFn sid
    else true

private theorem mem_finRange_all {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  rw [List.finRange]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

private theorem checkK3State_of_chunk {n : Nat} {s : Fin 3}
    {stateFn : Fin n → F6Term} {liveMovesFn : Fin n → List AtomicMove}
    {transFn : Fin n → Op6 → K3Trans n} {lo hi : Nat}
    (hc : checkK3Chunk n s stateFn liveMovesFn transFn lo hi = true)
    (sid : Fin n) (hlo : lo ≤ sid.val) (hhi : sid.val < hi) :
    checkK3State n s stateFn liveMovesFn transFn sid = true := by
  have h1 := List.all_eq_true.mp hc sid (mem_finRange_all sid)
  have hcond : (lo ≤ sid.val && sid.val < hi) = true := by
    simp [hlo, hhi]
  simpa [hcond] using h1

private theorem k3_s0_c0 : checkK3Chunk 37 ⟨0, by decide⟩ k3State_0 k3LiveMoves_0 k3Trans_0 0 8 = true := by decide
private theorem k3_s0_c1 : checkK3Chunk 37 ⟨0, by decide⟩ k3State_0 k3LiveMoves_0 k3Trans_0 8 16 = true := by decide
private theorem k3_s0_c2 : checkK3Chunk 37 ⟨0, by decide⟩ k3State_0 k3LiveMoves_0 k3Trans_0 16 24 = true := by decide
private theorem k3_s0_c3 : checkK3Chunk 37 ⟨0, by decide⟩ k3State_0 k3LiveMoves_0 k3Trans_0 24 32 = true := by decide
private theorem k3_s0_c4 : checkK3Chunk 37 ⟨0, by decide⟩ k3State_0 k3LiveMoves_0 k3Trans_0 32 37 = true := by decide

/-- **Kernel verification of the complete $k = 3, s = 0$ pruned automaton (37 live, 222 transitions).** -/
theorem k3_automaton_valid_0 :
    ∀ sid : Fin 37, checkK3State 37 ⟨0, by decide⟩ k3State_0 k3LiveMoves_0 k3Trans_0 sid = true := by
  intro sid
  by_cases h0 : sid.val < 8
  · exact checkK3State_of_chunk k3_s0_c0 sid (by omega) h0
  · by_cases h1 : sid.val < 16
    · exact checkK3State_of_chunk k3_s0_c1 sid (by omega) h1
    · by_cases h2 : sid.val < 24
      · exact checkK3State_of_chunk k3_s0_c2 sid (by omega) h2
      · by_cases h3 : sid.val < 32
        · exact checkK3State_of_chunk k3_s0_c3 sid (by omega) h3
        · exact checkK3State_of_chunk k3_s0_c4 sid (by omega) sid.isLt

private theorem k3_s1_c0 : checkK3Chunk 37 ⟨1, by decide⟩ k3State_1 k3LiveMoves_1 k3Trans_1 0 8 = true := by decide
private theorem k3_s1_c1 : checkK3Chunk 37 ⟨1, by decide⟩ k3State_1 k3LiveMoves_1 k3Trans_1 8 16 = true := by decide
private theorem k3_s1_c2 : checkK3Chunk 37 ⟨1, by decide⟩ k3State_1 k3LiveMoves_1 k3Trans_1 16 24 = true := by decide
private theorem k3_s1_c3 : checkK3Chunk 37 ⟨1, by decide⟩ k3State_1 k3LiveMoves_1 k3Trans_1 24 32 = true := by decide
private theorem k3_s1_c4 : checkK3Chunk 37 ⟨1, by decide⟩ k3State_1 k3LiveMoves_1 k3Trans_1 32 37 = true := by decide

/-- **Kernel verification of the complete $k = 3, s = 1$ pruned automaton (37 live, 222 transitions).** -/
theorem k3_automaton_valid_1 :
    ∀ sid : Fin 37, checkK3State 37 ⟨1, by decide⟩ k3State_1 k3LiveMoves_1 k3Trans_1 sid = true := by
  intro sid
  by_cases h0 : sid.val < 8
  · exact checkK3State_of_chunk k3_s1_c0 sid (by omega) h0
  · by_cases h1 : sid.val < 16
    · exact checkK3State_of_chunk k3_s1_c1 sid (by omega) h1
    · by_cases h2 : sid.val < 24
      · exact checkK3State_of_chunk k3_s1_c2 sid (by omega) h2
      · by_cases h3 : sid.val < 32
        · exact checkK3State_of_chunk k3_s1_c3 sid (by omega) h3
        · exact checkK3State_of_chunk k3_s1_c4 sid (by omega) sid.isLt

private theorem k3_s2_c0 : checkK3Chunk 41 ⟨2, by decide⟩ k3State_2 k3LiveMoves_2 k3Trans_2 0 8 = true := by decide
private theorem k3_s2_c1 : checkK3Chunk 41 ⟨2, by decide⟩ k3State_2 k3LiveMoves_2 k3Trans_2 8 16 = true := by decide
private theorem k3_s2_c2 : checkK3Chunk 41 ⟨2, by decide⟩ k3State_2 k3LiveMoves_2 k3Trans_2 16 24 = true := by decide
private theorem k3_s2_c3 : checkK3Chunk 41 ⟨2, by decide⟩ k3State_2 k3LiveMoves_2 k3Trans_2 24 32 = true := by decide
private theorem k3_s2_c4 : checkK3Chunk 41 ⟨2, by decide⟩ k3State_2 k3LiveMoves_2 k3Trans_2 32 41 = true := by decide

/-- **Kernel verification of the complete $k = 3, s = 2$ pruned automaton (41 live, 246 transitions).** -/
theorem k3_automaton_valid_2 :
    ∀ sid : Fin 41, checkK3State 41 ⟨2, by decide⟩ k3State_2 k3LiveMoves_2 k3Trans_2 sid = true := by
  intro sid
  by_cases h0 : sid.val < 8
  · exact checkK3State_of_chunk k3_s2_c0 sid (by omega) h0
  · by_cases h1 : sid.val < 16
    · exact checkK3State_of_chunk k3_s2_c1 sid (by omega) h1
    · by_cases h2 : sid.val < 24
      · exact checkK3State_of_chunk k3_s2_c2 sid (by omega) h2
      · by_cases h3 : sid.val < 32
        · exact checkK3State_of_chunk k3_s2_c3 sid (by omega) h3
        · exact checkK3State_of_chunk k3_s2_c4 sid (by omega) sid.isLt

/-- Generic soundness theorem for a kernel-verified $k = 3$ minor-pruned automaton. -/
private theorem k3_automaton_complete_of_table {n : Nat} (hn : 0 < n) (s : Fin 3)
    (stateFn : Fin n → F6Term)
    (liveMovesFn : Fin n → List AtomicMove)
    (transFn : Fin n → Op6 → K3Trans n)
    (hvalid : ∀ sid : Fin n, checkK3State n s stateFn liveMovesFn transFn sid = true)
    (hbase : stateFn ⟨0, hn⟩ = ⟨⟨[0, 1, 2], []⟩, 0, 1, 2, 0, 1, 2⟩)
    (ops : List Op6) :
    IsYDeltaReducible (glueTorus6 (H_top6 ops) 3 s) ∨
    HasP7Minor (glueTorus6 (H_top6 ops) 3 s) := by
  have hst_all : ∀ sid : Fin n,
      f6Valid (stateFn sid) = true ∧
      checkRedMoves6 (fGluePos6 (stateFn sid) 3 s) (liveMovesFn sid) = true ∧
      ∀ op : Op6,
        match transFn sid op with
        | .live tid rot moves perm => checkTermCert6 (fApplyOp6 (stateFn sid) op) (stateFn tid) rot moves perm = true
        | .pruned moves m bs => checkPrunedCert (fGluePos6 (fApplyOp6 (stateFn sid) op) 3 s) moves m bs = true := by
    intro sid
    have h1 := hvalid sid
    dsimp only [checkK3State] at h1
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    refine ⟨h1.1.1, h1.1.2, fun op => ?_⟩
    have h2 := h1.2 op (mem_allOp6 op)
    cases htr : transFn sid op <;> rw [htr] at h2 <;> exact h2
  let stGraph (sid : Fin n) : SixTermGraph := f6ToSixTerm (stateFn sid) (hst_all sid).1
  have hlive_red : ∀ sid : Fin n, IsYDeltaReducible (glueTorus6 (stGraph sid) 3 s) := by
    intro sid
    have hred := checkRedMoves6_sound (fGluePos6 (stateFn sid) 3 s) (liveMovesFn sid)
      (fGluePos6_nodup (hst_all sid).1 3 s) (hst_all sid).2.1
    exact isYDeltaReducible_of_graphIso (iso_fGluePos6 (hst_all sid).1 3 s) hred
  have aux : ∀ (l : List Op6) (H : SixTermGraph) (sid : Fin n) (r : Fin 3),
      Equiv6Term H (rot6Term (stGraph sid) r) →
      IsYDeltaReducible (glueTorus6 (l.foldl applyOp6 H) 3 s) ∨
      HasP7Minor (glueTorus6 (l.foldl applyOp6 H) 3 s) := by
    intro l
    induction l with
    | nil =>
      intro H sid r heq
      left
      have hr1 := (equiv6Term_glue_sound heq 3 (by decide) s).1
      have hr2 := isYDeltaReducible_of_graphIso (iso_glueTorus6_rot6Term (stGraph sid) 3 (by decide) s r)
        (hlive_red sid)
      exact hr1 hr2
    | cons op rest ih =>
      intro H sid r heq
      simp only [List.foldl_cons]
      let op' := rotOp6 op r
      have heq_op : Equiv6Term (applyOp6 H op) (rot6Term (applyOp6 (stGraph sid) op') r) :=
        (equiv6Term_applyOp6 heq op).trans
          (ReflTransGen.single (equiv6TermStep_applyOp6_rot6Term (stGraph sid) r op))
      have htr := (hst_all sid).2.2 op'
      cases hcase : transFn sid op' with
      | live tid rot moves perm =>
        rw [hcase] at htr
        have hstep_f6 := equiv6TermStep_applyOp6_f6 (hst_all sid).1 op'
        have hcert := checkTermCert6_sound (fApplyOp6 (stateFn sid) op') (stateFn tid) rot moves perm
          (f6Valid_applyOp6 (hst_all sid).1 op') (hst_all tid).1 htr
        have htrans : Equiv6Term (applyOp6 (stGraph sid) op') (rot6Term (stGraph tid) rot) :=
          ReflTransGen.head hstep_f6 hcert
        have heq_next : Equiv6Term (applyOp6 H op) (rot6Term (stGraph tid) (fin3Add r rot)) :=
          heq_op.trans ((equiv6Term_rot6Term htrans r).trans
            (ReflTransGen.single (equiv6TermStep_rot6Term_add (stGraph tid) r rot)))
        exact ih (applyOp6 H op) tid (fin3Add r rot) heq_next
      | pruned moves m bs =>
        rw [hcase] at htr
        right
        have hP_f6 : HasP7Minor (fToActive6 (fGluePos6 (fApplyOp6 (stateFn sid) op') 3 s)
            (fGluePos6_nodup (f6Valid_applyOp6 (hst_all sid).1 op') 3 s)) :=
          checkPrunedCert_sound _ moves m bs _ htr
        have hP_app : HasP7Minor (glueTorus6 (applyOp6 (stGraph sid) op') 3 s) :=
          (equiv6TermStep_glue_sound (equiv6TermStep_applyOp6_f6 (hst_all sid).1 op') 3 (by decide) s).2
            (hasP7Minor_of_graphIso (iso_fGluePos6 (f6Valid_applyOp6 (hst_all sid).1 op') 3 s) hP_f6)
        have hP_rot : HasP7Minor (glueTorus6 (rot6Term (applyOp6 (stGraph sid) op') r) 3 s) :=
          hasP7Minor_of_graphIso (iso_glueTorus6_rot6Term (applyOp6 (stGraph sid) op') 3 (by decide) s r) hP_app
        have hP_H : HasP7Minor (glueTorus6 (applyOp6 H op) 3 s) :=
          (equiv6Term_glue_sound heq_op 3 (by decide) s).2 hP_rot
        rcases hP_H with ⟨pm, hpm⟩
        exact ⟨pm, (glueTorus6_minor_foldl_applyOp6 rest (applyOp6 H op) 3 (by decide) s).trans hpm⟩
  have hbase_equiv : Equiv6Term baseSixTerm (rot6Term (stGraph ⟨0, hn⟩) ⟨0, by decide⟩) := by
    let e : GraphIso baseSixTerm.G (rot6Term (stGraph ⟨0, hn⟩) ⟨0, by decide⟩).G :=
      GraphIso.ofSameVerts
        (fun x => by dsimp only [baseSixTerm, rot6Term, stGraph, f6ToSixTerm, fToActive6]; rw [hbase])
        (fun {x y} _ _ => by
          dsimp only [baseSixTerm, rot6Term, stGraph, f6ToSixTerm, fToActive6]
          rw [hbase]; simp [fAdj])
    refine ReflTransGen.single (Equiv6TermStep.iso e (fun i => ?_) (fun i => ?_))
    · dsimp only [e, GraphIso.ofSameVerts, id, baseSixTerm, rot6Term, stGraph, f6ToSixTerm, fin3Add]
      rw [hbase]; rcases i with ⟨iv, hiv⟩; have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    · dsimp only [e, GraphIso.ofSameVerts, id, baseSixTerm, rot6Term, stGraph, f6ToSixTerm, fin3Add]
      rw [hbase]; rcases i with ⟨iv, hiv⟩; have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
  exact aux ops baseSixTerm ⟨0, hn⟩ ⟨0, by decide⟩ hbase_equiv

/-- **Complete $t = 6, k = 3$ Toroidal Y-Δ-Y Completeness Theorem (`rep3_t6_k3_complete`):**
For EVERY 6-strand braid word `ops : List Op6` and EVERY cyclic shift `s : Fin 3`,
the toroidal graph `glueTorus6 (H_top6 ops) 3 s` is Y-Δ-Y-reducible **if and only if**
it has no Petersen-family ($\mathcal{P}_7$) minor. -/
theorem rep3_t6_k3_complete (ops : List Op6) (s : Fin 3) :
    IsYDeltaReducible (glueTorus6 (H_top6 ops) 3 s) ↔
    ¬ HasP7Minor (glueTorus6 (H_top6 ops) 3 s) := by
  constructor
  · intro hred hP
    exact not_reducible_of_hasP7Minor hP hred
  · intro hnoP
    have hcases : IsYDeltaReducible (glueTorus6 (H_top6 ops) 3 s) ∨
                  HasP7Minor (glueTorus6 (H_top6 ops) 3 s) := by
      rcases s with ⟨sv, hsv⟩
      have : sv = 0 ∨ sv = 1 ∨ sv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact k3_automaton_complete_of_table (by decide) ⟨0, by decide⟩
          k3State_0 k3LiveMoves_0 k3Trans_0 k3_automaton_valid_0 rfl ops
      · exact k3_automaton_complete_of_table (by decide) ⟨1, by decide⟩
          k3State_1 k3LiveMoves_1 k3Trans_1 k3_automaton_valid_1 rfl ops
      · exact k3_automaton_complete_of_table (by decide) ⟨2, by decide⟩
          k3State_2 k3LiveMoves_2 k3Trans_2 k3_automaton_valid_2 rfl ops
    rcases hcases with hred | hP
    · exact hred
    · exact False.elim (hnoP hP)

/-- **Master $t = 6, k \ge 3$ Toroidal Y-Δ-Y Completeness Theorem (`rep3_t6_k_ge_3_complete`):**
For EVERY 6-strand braid word `ops : List Op6`, EVERY concentric-loop count `k ≥ 3`, and
EVERY cyclic shift `s : Fin 3`, `glueTorus6 (H_top6 ops) k s` is Y-Δ-Y-reducible
**if and only if** it has no Petersen-family ($\mathcal{P}_7$) minor. -/
theorem rep3_t6_k_ge_3_complete (ops : List Op6) (k : Nat) (hk : 3 ≤ k) (s : Fin 3) :
    IsYDeltaReducible (glueTorus6 (H_top6 ops) k s) ↔
    ¬ HasP7Minor (glueTorus6 (H_top6 ops) k s) := by
  by_cases hk3 : k = 3
  · subst hk3; exact rep3_t6_k3_complete ops s
  · have hk4 : 4 ≤ k := by omega
    constructor
    · intro hred; exact False.elim (rep3_t6_k_ge_4_not_reducible ops k hk4 s hred)
    · intro hnoP; exact False.elim (hnoP ⟨.k6, rep3_t6_k_ge_4_has_k6_minor ops k hk4 s⟩)

end TorusRep3HighK
end ReduceIt
