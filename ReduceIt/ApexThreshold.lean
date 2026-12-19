/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.Minors
import ReduceIt.PlaneMap
import ReduceIt.TorusRep2

/-!
# Exact 1-Apex Planar Non-Reducibility Thresholds (`LEAN-APEX-THRESHOLD`)

Machine-checks the exact 1-apex planar thresholds for Y-Δ / Δ-Y reducibility:

1. **Euler Lower Bound for Frozen 1-Apex Planar Graphs** (`frozen_one_apex_deg_ge_8`,
   `frozen_one_apex_verts_ge_15`):
   - If $G$ is YΔY-frozen ($\delta(G) \ge 4$, triangle-free) and 1-apex planar with apex $a$
     of degree $d$, then $H = G - a$ is a triangle-free planar map (`SurfaceProfile 2` with
     face lengths $\ge 4$) in which at most $d$ vertices have degree $3$ and all others have
     degree $\ge 4$.
   - Using `TorusRep2.bipartite_planar_edge_bound` ($E + 4 \le 2V$), we prove **`8 ≤ d`**.
   - Furthermore, since $N(a)$ is an independent set of $d \ge 8$ vertices of degree $\ge 3$
     in $H$, $3d \le E(H) \le 2V(H) - 4$, forcing $V(H) \ge 14$ and **`|V(G)| ≥ 15`**.

2. **Tightness at $d_{\text{frozen}}^* = 8, |V| = 15$: Robertson's Graph $G_{15}$** (`g15`):
   - $G_{15}$ is the Rhombic Dodecahedron (14 vertices, 24 edges, 12 quadrangular faces) plus
     an apex vertex `14` adjacent to all 8 degree-3 cube vertices (`0..7`).
   - Proves `g15_apex_deg : (g15.neighbors 14).length = 8`, `g15_no_step : ∀ G', ¬ YDeltaStep g15 G'`,
     and `g15_not_reducible : ¬ IsYDeltaReducible g15`.
   - Certifies planarity of `g15 - 14` via an explicit 48-dart `CombMap` `rhombicDodecMap`
     satisfying `rhombicDodecMap.IsConnectedPlaneMap` ($14 - 24 + 12 = 2$, kernel-verified via
     `decide`) together with an explicit graph isomorphism
     `rhombicDodecMap_iso_g15_minus_apex : GraphIso (g15.deleteVertex 14) (toActiveGraph rhombicDodecMap)`.

3. **Unfrozen Non-Reducibility Threshold $d^* \le 4$: 19-Vertex Witness $G_{19}$** (`g19`):
   - Splits 4 opposite z-axis rhombic faces of the Rhombic Dodecahedron by inserting degree-3
     vertices `14, 15, 16, 17` and connects the apex `18` exclusively to `{14, 15, 16, 17}`.
   - Proves `g19_apex_deg : (g19.neighbors 18).length = 4`.
   - Proves `g15_isMinor_g19 : IsMinor g15 g19` via 4 explicit `MinorStep.contractEdge` steps
     contracting `(18, 14), (18, 15), (18, 16), (18, 17)` followed by `MinorStep.iso`.
   - Deduces **`g19_not_reducible : ¬ IsYDeltaReducible g19`** in 2 lines from Truemper's
     Minor-Closure Theorem (`isYDeltaReducible_of_isMinor`) and `g15_not_reducible`.
   - Certifies planarity of `g19 - 18` via an explicit 64-dart `CombMap` `h4Map` satisfying
     `h4Map.IsConnectedPlaneMap` ($18 - 32 + 16 = 2$, kernel-verified via `decide`) together
     with an explicit graph isomorphism
     `h4Map_iso_g19_minus_apex : GraphIso (g19.deleteVertex 18) (toActiveGraph h4Map)`.
-/

set_option autoImplicit false

namespace ReduceIt

/-! ### ActiveGraph Neighborhood Helper -/

namespace ActiveGraph

/-- Decidable neighbor list of `v` in `G`. -/
def neighbors {V : Type} (G : ActiveGraph V) [∀ u w, Decidable (G.adj u w)] (v : V) : List V :=
  G.verts.filter (fun u => decide (G.adj v u))

end ActiveGraph

namespace ApexThreshold

open ActiveGraph
open CombMap
open SurfaceEuler
open TorusRep2

/-! ### 1. Euler Lower Bounds for Frozen 1-Apex Planar Graphs ($d \ge 8$, $|V| \ge 15$) -/

/-- If every element of `l : List Nat` is `≥ 3`, then `4 * l.length ≤ l.sum + (l.filter (· < 4)).length`. -/
private theorem four_mul_length_le_sum_add_lt4 (l : List Nat) (h : ∀ k ∈ l, 3 ≤ k) :
    4 * l.length ≤ l.sum + (l.filter (fun k => decide (k < 4))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 3 ≤ a := h a (by simp)
    have ht := ih (fun k hk => h k (List.mem_cons_of_mem a hk))
    simp only [List.length_cons, List.sum_cons, List.filter_cons, Nat.mul_succ]
    by_cases hlt : a < 4
    · simp only [hlt, decide_true, ite_true, List.length_cons]
      omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]
      omega

/-- **Euler Lower Bound for Frozen 1-Apex Planar Graphs (`frozen_one_apex_deg_ge_8`)**:
Let `P : SurfaceProfile 2` be a planar embedding of $H = G - a$ where $G$ is YΔY-frozen
and $a$ has degree $d$:
- All faces of $H$ have length $\ge 4$ (triangle-free).
- Every vertex of $H$ has degree $\ge 3$.
- At most $d$ vertices of $H$ (the neighbors of $a$) have degree $< 4$ (the remaining $V - d$
  vertices have degree $\ge 4$).

Then **`8 ≤ d`**. -/
theorem frozen_one_apex_deg_ge_8 (P : SurfaceProfile 2) (d : Nat)
    (hminF : ∀ l ∈ P.fLens, 4 ≤ l)
    (hminV : ∀ k ∈ P.vDegs, 3 ≤ k)
    (hsmall : (P.vDegs.filter (fun k => decide (k < 4))).length ≤ d) :
    8 ≤ d := by
  have hdeg : 4 * P.vDegs.length ≤ P.vDegs.sum + (P.vDegs.filter (fun k => decide (k < 4))).length :=
    four_mul_length_le_sum_add_lt4 P.vDegs hminV
  have hhand : P.vDegs.sum = 2 * P.numEdges := P.vertex_handshake
  have hbound : P.numEdges + 4 ≤ 2 * P.vDegs.length := bipartite_planar_edge_bound P hminF
  omega

/-- **Vertex Lower Bound for Frozen 1-Apex Planar Graphs (`frozen_one_apex_verts_ge_15`)**:
Under the same hypotheses, if in addition the $d$ neighbors of $a$ form an independent set in $H$
(forced by triangle-freeness of $G$), so that $3d \le E(H)$, then $V(H) \ge 14$ and hence
**$|V(G)| = V(H) + 1 \ge 15$**. -/
theorem frozen_one_apex_verts_ge_15 (P : SurfaceProfile 2) (d : Nat)
    (hminF : ∀ l ∈ P.fLens, 4 ≤ l)
    (hminV : ∀ k ∈ P.vDegs, 3 ≤ k)
    (hsmall : (P.vDegs.filter (fun k => decide (k < 4))).length ≤ d)
    (hind : 3 * d ≤ P.numEdges) :
    15 ≤ P.vDegs.length + 1 := by
  have hd : 8 ≤ d := frozen_one_apex_deg_ge_8 P d hminF hminV hsmall
  have hbound : P.numEdges + 4 ≤ 2 * P.vDegs.length := bipartite_planar_edge_bound P hminF
  omega

/-! ### 2. Robertson's 15-Vertex Frozen 1-Apex Graph $G_{15}$ -/

/-- Directed adjacency from cube vertices `0..7` (`4*x + 2*y + z`) to octahedron vertices `8..13`
(`8: x=0, 9: x=1, 10: y=0, 11: y=1, 12: z=0, 13: z=1`) in the Rhombic Dodecahedron. -/
def rdDir (u v : Nat) : Bool :=
  u < 8 && (v == 8 + u / 4 || v == 10 + (u / 2) % 2 || v == 12 + u % 2)

/-- Symmetric adjacency of the 14-vertex, 24-edge Rhombic Dodecahedron on `0..13`. -/
def rdAdj (u v : Nat) : Bool :=
  rdDir u v || rdDir v u

private theorem rdAdj_symm {u v : Nat} (h : rdAdj u v = true) : rdAdj v u = true := by
  dsimp only [rdAdj] at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  exact h.symm

private theorem rdAdj_loopless (u : Nat) (h : rdAdj u u = true) : False := by
  dsimp only [rdAdj, rdDir] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

private theorem rdAdj_supported {u v : Nat} (h : rdAdj u v = true) : u < 14 ∧ v < 14 := by
  dsimp only [rdAdj, rdDir] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

/-- Symmetric adjacency of Robertson's 15-vertex frozen 1-apex graph $G_{15}$ on `0..14`:
Rhombic Dodecahedron on `0..13` plus apex `14` adjacent to all 8 cube vertices `0..7`. -/
def g15Adj (u v : Nat) : Bool :=
  rdAdj u v || (u == 14 && v < 8) || (v == 14 && u < 8)

/-- Robertson's 15-vertex frozen 1-apex graph $G_{15}$ as an `ActiveGraph Nat`. -/
def g15 : ActiveGraph Nat where
  verts := List.range 15
  nodup := List.nodup_range
  adj u v := g15Adj u v = true
  symm := by
    intro u v h
    dsimp only [g15Adj] at h ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (rdAdj_symm h))
    · exact Or.inr ⟨h.1, h.2⟩
    · exact Or.inl (Or.inr ⟨h.1, h.2⟩)
  loopless := by
    intro u h
    dsimp only [g15Adj] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact rdAdj_loopless u h
    · omega
    · omega
  supported := by
    intro u v h
    dsimp only [g15Adj] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.mem_range] at h ⊢
    rcases h with (h | h) | h
    · have ⟨hu, hv⟩ := rdAdj_supported h; omega
    · omega
    · omega

instance instDecidableAdjG15 : ∀ u v, Decidable (g15.adj u v) :=
  fun u v => inferInstanceAs (Decidable (g15Adj u v = true))

/-- The apex vertex `14` of $G_{15}$ has degree exactly `8`. -/
theorem g15_apex_deg : (g15.neighbors 14).length = 8 := by
  decide

/-- Elementary Pigeonhole Principle on duplicate-free lists. -/
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    (l1 l2 : List α) (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have ha : a ∈ l2 := hsub a (by simp)
    have hc := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun e => hc.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih' := ih (l2.erase a) hc.2 hsub'
    have hlen_e := List.length_erase_of_mem ha
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- $G_{15}$ is **completely YΔY-frozen**: every vertex has degree $\ge 4$ (specifically 4 for
vertices `0..13` and 8 for apex `14`) and $G_{15}$ is triangle-free, so NO atomic `YDeltaStep`
applies! -/
theorem g15_no_step (G' : ActiveGraph Nat) : ¬ YDeltaStep g15 G' := by
  intro hstep
  have hdeg4 : ∀ v ∈ List.range 15,
      4 ≤ ((List.range 15).filter (fun u => g15Adj v u)).length := by decide
  have hnotri : ∀ a ∈ List.range 15, ∀ b ∈ List.range 15, ∀ c ∈ List.range 15,
      !(g15Adj a b && g15Adj b c && g15Adj c a) = true := by decide
  have hnoSmall : ∀ v ∈ List.range 15, ∀ S : List Nat, S.length ≤ 3 →
      ¬ g15.HasExactNeighbors v S := by
    intro v hv S hlen hN
    have h4 := hdeg4 v hv
    have hnd : ((List.range 15).filter (fun u => g15Adj v u)).Nodup := List.nodup_range.filter _
    have hsub : ∀ u ∈ (List.range 15).filter (fun u => g15Adj v u), u ∈ S := by
      intro u hu
      simp only [List.mem_filter] at hu
      exact (hN u).mp hu.2
    have hle := nodup_length_le_of_subset _ S hnd hsub
    omega
  cases hstep with
  | isolated v hv hN => exact hnoSmall v hv [] (by simp) hN
  | deadEnd v a hv hN => exact hnoSmall v hv [a] (by simp) hN
  | series v a b hv _ hN => exact hnoSmall v hv [a, b] (by simp) hN
  | wyeDelta v a b c hv _ _ _ hN => exact hnoSmall v hv [a, b, c] (by simp) hN
  | deltaWye _ v a b c _ ha hb hc hab hbc hca _ _ =>
    have h := hnotri a ha b hb c hc
    simp only [Bool.not_eq_true'] at h
    dsimp only [g15] at hab hbc hca
    rw [hab, hbc, hca] at h
    simp at h

/-- $G_{15}$ is **not** Y-Δ-Y-reducible! -/
theorem g15_not_reducible : ¬ IsYDeltaReducible g15 := by
  intro hred
  cases hred with
  | head hstep _ =>
    exact g15_no_step _ hstep

/-- Explicit 48-dart combinatorial plane map of the Rhombic Dodecahedron `g15 - 14`:
14 vertices, 24 edges, 12 quadrangular faces ($14 - 24 + 12 = 2$). -/
def rhombicDodecMap : CombMap :=
  ofTables 48
    [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14,
     17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30,
     33, 32, 35, 34, 37, 36, 39, 38, 41, 40, 43, 42, 45, 44, 47, 46]
    [2, 13, 4, 9, 0, 29, 10, 1, 6, 33, 8, 23, 16, 19, 12, 39,
     14, 5, 20, 7, 22, 15, 18, 47, 28, 31, 24, 3, 26, 41, 32, 43,
     34, 27, 30, 11, 38, 25, 40, 45, 36, 17, 46, 37, 42, 21, 44, 35]
    [4, 7, 0, 27, 2, 17, 8, 19, 10, 3, 6, 35, 14, 1, 16, 21,
     12, 41, 22, 13, 18, 45, 20, 11, 26, 37, 28, 33, 24, 5, 34, 25,
     30, 9, 32, 47, 40, 43, 36, 15, 38, 29, 44, 31, 46, 39, 42, 23]
    (by decide)

/-- Exact combinatorial invariants of `rhombicDodecMap`: $V = 14, E = 24, F = 12$. -/
theorem rhombicDodecMap_counts :
    rhombicDodecMap.numVertices = 14 ∧
    rhombicDodecMap.numEdges = 24 ∧
    rhombicDodecMap.numFaces = 12 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Kernel-verified planarity of the Rhombic Dodecahedron `g15 - 14`:
connected ($C = 1$) and $V + F = 14 + 12 = 26 = 24 + 2 = E + 2$. -/
theorem rhombicDodecMap_planar : rhombicDodecMap.IsConnectedPlaneMap := by
  refine ⟨by decide, by decide⟩

/-- Canonical vertex-to-dart representative map for `rhombicDodecMap` (`v ∈ 0..13 ↦ min dart`). -/
private def rdRepTable : List Nat :=
  [0, 6, 12, 18, 24, 30, 36, 42, 1, 25, 3, 15, 5, 11]

private def rdToRep (v : Nat) : Nat := rdRepTable.getD v 0

private def rdFromRep (r : Nat) : Nat :=
  match rdRepTable.idxOf? r with
  | some i => i
  | none => 0

/-- Exact graph isomorphism certifying that the planar map `rhombicDodecMap` is literally
the underlying graph `g15.deleteVertex 14`. -/
def rhombicDodecMap_iso_g15_minus_apex :
    GraphIso (g15.deleteVertex 14) (toActiveGraph rhombicDodecMap) where
  toFun := rdToRep
  invFun := rdFromRep
  left_inv := by
    have h : ∀ v ∈ (g15.deleteVertex 14).verts, rdFromRep (rdToRep v) = v := by decide
    intro v hv; exact h v hv
  right_inv := by
    have h : ∀ w ∈ (toActiveGraph rhombicDodecMap).verts, rdToRep (rdFromRep w) = w := by decide
    intro w hw; exact h w hw
  map_mem := by
    have h : ∀ v ∈ (g15.deleteVertex 14).verts, rdToRep v ∈ (toActiveGraph rhombicDodecMap).verts := by
      decide
    intro v hv; exact h v hv
  inv_mem := by
    have h : ∀ w ∈ (toActiveGraph rhombicDodecMap).verts, rdFromRep w ∈ (g15.deleteVertex 14).verts := by
      decide
    intro w hw; exact h w hw
  map_adj := by
    have h : ∀ u ∈ (g15.deleteVertex 14).verts, ∀ v ∈ (g15.deleteVertex 14).verts,
        (u ≠ 14 ∧ v ≠ 14 ∧ g15Adj u v = true) ↔
        (rdToRep u ≠ rdToRep v ∧
          ∃ d ∈ rhombicDodecMap.darts,
            vertexRep rhombicDodecMap d = rdToRep u ∧
            vertexRep rhombicDodecMap (rhombicDodecMap.alpha d) = rdToRep v) := by
      decide
    intro u v hu hv; exact h u hu v hv

/-! ### 3. 19-Vertex Degree-4 Apex Non-Reducible Witness $G_{19}$ ($d^* \le 4$) -/

/-- Symmetric adjacency of the 19-vertex 1-apex planar witness $G_{19}$ on `0..18`:
- `0..13`: Rhombic Dodecahedron (`rdAdj`)
- `14..17`: four face-split vertices (`14` adjacent to `0, 1`; `15` to `2, 3`; `16` to `4, 5`;
  `17` to `6, 7`)
- `18`: apex vertex of degree `4`, adjacent exclusively to `14, 15, 16, 17`. -/
def g19Adj (u v : Nat) : Bool :=
  rdAdj u v ||
  (u < 8 && v == 14 + u / 2) || (v < 8 && u == 14 + v / 2) ||
  (u == 18 && 14 ≤ v && v < 18) || (v == 18 && 14 ≤ u && u < 18)

/-- The 19-vertex degree-4 apex witness $G_{19}$ as an `ActiveGraph Nat`. -/
def g19 : ActiveGraph Nat where
  verts := List.range 19
  nodup := List.nodup_range
  adj u v := g19Adj u v = true
  symm := by
    intro u v h
    dsimp only [g19Adj] at h ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
    rcases h with (((h | h) | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (rdAdj_symm h))))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  loopless := by
    intro u h
    dsimp only [g19Adj] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (((h | h) | h) | h) | h
    · exact rdAdj_loopless u h
    · omega
    · omega
    · omega
    · omega
  supported := by
    intro u v h
    dsimp only [g19Adj] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.mem_range] at h ⊢
    rcases h with (((h | h) | h) | h) | h
    · have ⟨hu, hv⟩ := rdAdj_supported h; omega
    · omega
    · omega
    · omega
    · omega

instance instDecidableAdjG19 : ∀ u v, Decidable (g19.adj u v) :=
  fun u v => inferInstanceAs (Decidable (g19Adj u v = true))

instance instDecidableAdjContractEdge {V : Type} [DecidableEq V]
    (G : ActiveGraph V) [∀ u v, Decidable (G.adj u v)]
    (a b : V) (ha : a ∈ G.verts) (hab : a ≠ b) :
    ∀ u v, Decidable ((G.contractEdge a b ha hab).adj u v) :=
  fun u v =>
    inferInstanceAs (Decidable (u ≠ b ∧ v ≠ b ∧ u ≠ v ∧
      (G.adj u v ∨ (u = a ∧ G.adj b v) ∨ (v = a ∧ G.adj b u))))

/-- The apex vertex `18` of $G_{19}$ has degree exactly `4`. -/
theorem g19_apex_deg : (g19.neighbors 18).length = 4 := by
  decide

/-- Intermediate graphs along the 4 explicit edge contractions `(18, 14), (18, 15), (18, 16), (18, 17)`. -/
private def g19_c1 : ActiveGraph Nat :=
  g19.contractEdge 18 14 (by decide) (by decide)

private def g19_c2 : ActiveGraph Nat :=
  g19_c1.contractEdge 18 15 (by decide) (by decide)

private def g19_c3 : ActiveGraph Nat :=
  g19_c2.contractEdge 18 16 (by decide) (by decide)

private def g19_c4 : ActiveGraph Nat :=
  g19_c3.contractEdge 18 17 (by decide) (by decide)

private instance : ∀ u v, Decidable (g19_c1.adj u v) :=
  instDecidableAdjContractEdge g19 18 14 _ _

private instance : ∀ u v, Decidable (g19_c2.adj u v) :=
  instDecidableAdjContractEdge g19_c1 18 15 _ _

private instance : ∀ u v, Decidable (g19_c3.adj u v) :=
  instDecidableAdjContractEdge g19_c2 18 16 _ _

private instance : ∀ u v, Decidable (g19_c4.adj u v) :=
  instDecidableAdjContractEdge g19_c3 18 17 _ _

/-- Graph isomorphism from `g19_c4` (active vertices `{0..13, 18}`) to `g15` (`{0..14}`),
relabeling `18 ↦ 14`. -/
private def g19c4_iso_g15 : GraphIso g19_c4 g15 where
  toFun v := if v == 18 then 14 else v
  invFun v := if v == 14 then 18 else v
  left_inv := by
    have h : ∀ v ∈ g19_c4.verts, (if (if v == 18 then 14 else v) == 14 then 18 else (if v == 18 then 14 else v)) = v := by
      decide
    intro v hv; exact h v hv
  right_inv := by
    have h : ∀ w ∈ g15.verts, (if (if w == 14 then 18 else w) == 18 then 14 else (if w == 14 then 18 else w)) = w := by
      decide
    intro w hw; exact h w hw
  map_mem := by
    have h : ∀ v ∈ g19_c4.verts, (if v == 18 then 14 else v) ∈ g15.verts := by decide
    intro v hv; exact h v hv
  inv_mem := by
    have h : ∀ w ∈ g15.verts, (if w == 14 then 18 else w) ∈ g19_c4.verts := by decide
    intro w hw; exact h w hw
  map_adj := by
    have h : ∀ u ∈ g19_c4.verts, ∀ v ∈ g19_c4.verts,
        (g19_c4.adj u v ↔ g15.adj (if u == 18 then 14 else u) (if v == 18 then 14 else v)) := by
      decide
    intro u v hu hv; exact h u hu v hv

/-- **$G_{15}$ is a minor of $G_{19}$**: obtained by 4 explicit `contractEdge` steps
contracting `(18, 14)`, `(18, 15)`, `(18, 16)`, and `(18, 17)`, followed by relabeling `18 ↦ 14`. -/
theorem g15_isMinor_g19 : IsMinor g15 g19 :=
  ReflTransGen.head (MinorStep.contractEdge g19 18 14 (by decide) (by decide) (by decide))
  (ReflTransGen.head (MinorStep.contractEdge g19_c1 18 15 (by decide) (by decide) (by decide))
  (ReflTransGen.head (MinorStep.contractEdge g19_c2 18 16 (by decide) (by decide) (by decide))
  (ReflTransGen.head (MinorStep.contractEdge g19_c3 18 17 (by decide) (by decide) (by decide))
  (ReflTransGen.single (MinorStep.iso g19c4_iso_g15)))))

/-- **$G_{19}$ is NOT Y-Δ-Y-reducible** ($d^* \le 4$ for 1-apex planar graphs!):
follows in 2 lines from Truemper's Minor-Closure Theorem (`isYDeltaReducible_of_isMinor`)
and `g15_not_reducible`. -/
theorem g19_not_reducible : ¬ IsYDeltaReducible g19 :=
  fun hred => g15_not_reducible (isYDeltaReducible_of_isMinor exists_fresh_nat g15_isMinor_g19 hred)

/-- Explicit 64-dart combinatorial plane map of `g19 - 18`:
18 vertices, 32 edges, 16 quadrangular faces ($18 - 32 + 16 = 2$). -/
def h4Map : CombMap :=
  ofTables 64
    [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14,
     17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30,
     33, 32, 35, 34, 37, 36, 39, 38, 41, 40, 43, 42, 45, 44, 47, 46,
     49, 48, 51, 50, 53, 52, 55, 54, 57, 56, 59, 58, 61, 60, 63, 62]
    [6, 17, 4, 11, 0, 37, 2, 15, 12, 1, 14, 43, 10, 29, 8, 7,
     20, 25, 22, 51, 18, 5, 16, 31, 30, 9, 28, 19, 24, 61, 26, 23,
     36, 41, 38, 3, 34, 53, 32, 47, 46, 57, 44, 35, 40, 13, 42, 39,
     54, 33, 52, 59, 48, 21, 50, 63, 60, 49, 62, 27, 58, 45, 56, 55]
    [4, 9, 6, 35, 2, 21, 0, 15, 14, 25, 12, 3, 8, 45, 10, 7,
     22, 1, 20, 27, 16, 53, 18, 31, 28, 17, 30, 59, 26, 13, 24, 23,
     38, 49, 36, 43, 32, 5, 34, 47, 44, 33, 46, 11, 42, 61, 40, 39,
     52, 57, 54, 19, 50, 37, 48, 63, 62, 41, 60, 51, 56, 29, 58, 55]
    (by decide)

/-- Exact combinatorial invariants of `h4Map`: $V = 18, E = 32, F = 16$. -/
theorem h4Map_counts :
    h4Map.numVertices = 18 ∧
    h4Map.numEdges = 32 ∧
    h4Map.numFaces = 16 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Kernel-verified planarity of `g19 - 18`:
connected ($C = 1$) and $V + F = 18 + 16 = 34 = 32 + 2 = E + 2$. -/
theorem h4Map_planar : h4Map.IsConnectedPlaneMap := by
  refine ⟨by decide, by decide⟩

/-- Canonical vertex-to-dart representative map for `h4Map` (`v ∈ 0..17 ↦ min dart`). -/
private def h4RepTable : List Nat :=
  [0, 8, 16, 24, 32, 40, 48, 56, 1, 33, 3, 19, 5, 13, 7, 23, 39, 55]

private def h4ToRep (v : Nat) : Nat := h4RepTable.getD v 0

private def h4FromRep (r : Nat) : Nat :=
  match h4RepTable.idxOf? r with
  | some i => i
  | none => 0

/-- Exact graph isomorphism certifying that the planar map `h4Map` is literally
the underlying graph `g19.deleteVertex 18`. -/
def h4Map_iso_g19_minus_apex :
    GraphIso (g19.deleteVertex 18) (toActiveGraph h4Map) where
  toFun := h4ToRep
  invFun := h4FromRep
  left_inv := by
    have h : ∀ v ∈ (g19.deleteVertex 18).verts, h4FromRep (h4ToRep v) = v := by decide
    intro v hv; exact h v hv
  right_inv := by
    have h : ∀ w ∈ (toActiveGraph h4Map).verts, h4ToRep (h4FromRep w) = w := by decide
    intro w hw; exact h w hw
  map_mem := by
    have h : ∀ v ∈ (g19.deleteVertex 18).verts, h4ToRep v ∈ (toActiveGraph h4Map).verts := by
      decide
    intro v hv; exact h v hv
  inv_mem := by
    have h : ∀ w ∈ (toActiveGraph h4Map).verts, h4FromRep w ∈ (g19.deleteVertex 18).verts := by
      decide
    intro w hw; exact h w hw
  map_adj := by
    have h : ∀ u ∈ (g19.deleteVertex 18).verts, ∀ v ∈ (g19.deleteVertex 18).verts,
        (u ≠ 18 ∧ v ≠ 18 ∧ g19Adj u v = true) ↔
        (h4ToRep u ≠ h4ToRep v ∧
          ∃ d ∈ h4Map.darts,
            vertexRep h4Map d = h4ToRep u ∧
            vertexRep h4Map (h4Map.alpha d) = h4ToRep v) := by
      decide
    intro u v hu hv; exact h u hu v hv

end ApexThreshold
end ReduceIt
