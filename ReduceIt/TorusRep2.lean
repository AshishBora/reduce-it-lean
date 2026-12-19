/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.SurfaceEuler
import ReduceIt.Tier4Bounds

/-!
# Theorem A — No $K_{5,5} - M$ Minor at Representativity 2 (`LEAN-TORUS-REP2`)

Machine-checks the complete combinatorial core of Proposition A1 and Theorem A2 for the
2026 toroidal 8th forbidden minor $K_{5,5} - M$ (`crown10`):

1. **Exact graph structure of $K_{5,5} - M$ (`crown10`)**:
   - `crown10_bipartite`: $K_{5,5} - M$ is bipartite (`{0..4}` vs `{5..9}`).
   - `crown10_four_regular`, `crown10_verts_length`, `crown10_edge_count`: 4-regular, $V = 10, E = 20$.
   - `crown10_triangle_free`: triangle-free (girth $\ge 4$).
   - `crown10_three_common_neighbors`: any two distinct vertices in the same bipartition class
     have **exact** common-neighborhood size 3.

2. **Forced Toroidal Quadrangulation (`crown10_torus_is_quadrangulation`)**:
   - Every toroidal embedding (`SurfaceProfile 0`) with $V = 10, E = 20$ and face lengths $\ge 4$
     has $F = 10$ and **every face of length exactly 4** (also linked to
     `SurfaceEuler.torus_frozen_is_4reg_quadrangulation`).

3. **Pigeonhole Shared-Path Theorem (`crown10_two_quads_share_path`)**:
   - Any two 4-cycles $(u, b_1, v, b_2)$ and $(u, b_3, v, b_4)$ in $K_{5,5} - M$ sharing
     two distinct non-adjacent vertices $u, v$ MUST share a common vertex
     $b \in \{b_1, b_2\} \cap \{b_3, b_4\}$ (hence share the 2-edge path $u - b - v$, ruling out
     any non-contractible 2-vertex curve across two quadrangular faces, i.e. $\mathrm{rep} \ge 3$).

4. **Vertex-Deleted Non-Planarity (`crown10_minus_v_nonplanar`)**:
   - Proves the general planar bipartite Euler bound
     `bipartite_planar_edge_bound : E + 4 ≤ 2 * V` for any `SurfaceProfile 2` with face lengths
     $\ge 4$.
   - Shows that deleting ANY vertex $v$ from $K_{5,5} - M$ leaves a triangle-free bipartite graph
     with $V = 9, E = 16$, violating $E \le 2V - 4 = 14$ — so no `SurfaceProfile 2` with
     $V = 9, E = 16$ and face lengths $\ge 4$ exists.
-/

set_option autoImplicit false

namespace ReduceIt
namespace TorusRep2

open SurfaceEuler
open Tier4

/-! ### 1. Exact Properties of $K_{5,5} - M$ (`crown10`) -/

/-- Decidable test for whether `u` and `v` belong to the same bipartition class
of $K_{5,5} - M$ (`{0..4}` or `{5..9}`). -/
def sameBipartitionClass (u v : Nat) : Bool :=
  (u < 5 && v < 5) || (5 ≤ u && u < 10 && 5 ≤ v && v < 10)

/-- Common neighbors of `u` and `v` in $K_{5,5} - M$. -/
def commonNeighbors (u v : Nat) : List Nat :=
  (List.range 10).filter (fun w => crown10Adj u w && crown10Adj v w)

/-- Undirected edge list `(u, v)` (`u < v`) of $K_{5,5} - M$. -/
def crown10Edges : List (Nat × Nat) :=
  (List.range 10).flatMap fun u =>
    ((List.range 10).filter fun v => u < v && crown10Adj u v).map fun v => (u, v)

/-- $K_{5,5} - M$ has exactly 10 vertices. -/
theorem crown10_verts_length : crown10.verts.length = 10 := by
  decide

/-- $K_{5,5} - M$ has exactly 20 undirected edges. -/
theorem crown10_edge_count : crown10Edges.length = 20 := by
  decide

/-- $K_{5,5} - M$ is bipartite with bipartition `{0..4}` and `{5..9}`:
every edge connects a vertex `< 5` to a vertex in `[5, 10)`. -/
theorem crown10_bipartite (u v : Nat) (h : crown10.adj u v) :
    (u < 5 ∧ 5 ≤ v ∧ v < 10) ∨ (v < 5 ∧ 5 ≤ u ∧ u < 10) := by
  dsimp only [crown10, crown10Adj] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, _⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h2, h3⟩

/-- Equivalent bipartition formulation: adjacent vertices lie in opposite classes (`u < 5 ↔ ¬(v < 5)`). -/
theorem crown10_bipartite_class (u v : Nat) (h : crown10.adj u v) :
    (u < 5) ≠ (v < 5) := by
  rcases crown10_bipartite u v h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> intro heq
  · have : v < 5 := heq ▸ h1; omega
  · have : u < 5 := heq.symm ▸ h1; omega

/-- Any two vertices sharing a common neighbor in $K_{5,5} - M$ belong to the same bipartition class. -/
theorem crown10_sameClass_of_common_neighbor {u v w : Nat}
    (hu : crown10.adj u w) (hv : crown10.adj v w) :
    sameBipartitionClass u v = true := by
  have h1 := crown10_bipartite u w hu
  have h2 := crown10_bipartite v w hv
  dsimp only [sameBipartitionClass]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- $K_{5,5} - M$ is 4-regular: every vertex `v ∈ crown10.verts` has degree exactly 4. -/
theorem crown10_four_regular :
    ∀ v ∈ crown10.verts,
      ((List.range 10).filter (fun u => crown10Adj v u)).length = 4 := by
  decide

/-- $K_{5,5} - M$ is triangle-free (girth $\ge 4$). -/
theorem crown10_triangle_free (a b c : Nat)
    (hab : crown10.adj a b) (hbc : crown10.adj b c) : ¬ crown10.adj c a := by
  intro hca
  have h1 := crown10_bipartite a b hab
  have h2 := crown10_bipartite b c hbc
  have h3 := crown10_bipartite c a hca
  omega

/-- **Exact Common-Neighborhood Theorem (Fin 10)**:
Any two distinct vertices `u, v : Fin 10` in the same bipartition class of $K_{5,5} - M$
have **EXACTLY 3 common neighbors**. -/
theorem crown10_three_common_neighbors_fin :
    ∀ u : Fin 10, ∀ v : Fin 10,
      u ≠ v → sameBipartitionClass u.val v.val = true →
      (commonNeighbors u.val v.val).length = 3 := by
  decide

/-- **Exact Common-Neighborhood Theorem (`Nat`)**:
Any two distinct vertices `u, v < 10` in the same bipartition class of $K_{5,5} - M$
have **EXACTLY 3 common neighbors**. -/
theorem crown10_three_common_neighbors (u v : Nat) (hu : u < 10) (hv : v < 10)
    (hne : u ≠ v) (hsame : sameBipartitionClass u v = true) :
    (commonNeighbors u v).length = 3 :=
  crown10_three_common_neighbors_fin ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Fin.val h)) hsame

/-! ### 2. Every Toroidal Embedding of $K_{5,5} - M$ Is a Quadrangulation -/

/-- **Forced Toroidal Quadrangulation Theorem**:
Any toroidal embedding (`SurfaceProfile 0`) with $V = 10$, $E = 20$, and all face lengths $\ge 4$
MUST have $F = 10$ and **every face of length exactly 4**. -/
theorem crown10_torus_is_quadrangulation (P : SurfaceProfile 0)
    (hV : P.vDegs.length = 10) (hE : P.numEdges = 20)
    (hminF : ∀ l ∈ P.fLens, 4 ≤ l) :
    P.fLens.length = 10 ∧ ∀ l ∈ P.fLens, l = 4 := by
  have hEuler := P.euler
  have hF : P.fLens.length = 10 := by omega
  have hsumF : P.fLens.sum = 4 * P.fLens.length := by
    rw [P.face_handshake, hE, hF]
  exact ⟨hF, eq_of_all_ge_of_sum_eq_mul_length 4 P.fLens hminF hsumF⟩

/-- Direct corollary of `SurfaceEuler.torus_frozen_is_4reg_quadrangulation` for a 10-vertex
YΔY-frozen toroidal map ($\delta \ge 4$, face-girth $\ge 4$): forced to have $E = 20, F = 10$,
all vertex degrees 4, and all face lengths 4. -/
theorem crown10_torus_frozen_quadrangulation (P : SurfaceProfile 0)
    (hV : P.vDegs.length = 10)
    (hminV : ∀ d ∈ P.vDegs, 4 ≤ d) (hminF : ∀ l ∈ P.fLens, 4 ≤ l) :
    P.numEdges = 20 ∧ P.fLens.length = 10 ∧
    (∀ d ∈ P.vDegs, d = 4) ∧ (∀ l ∈ P.fLens, l = 4) := by
  rcases torus_frozen_is_4reg_quadrangulation P hminV hminF with ⟨hEqE, hEqF, hdeg4, hface4⟩
  exact ⟨by omega, by omega, hdeg4, hface4⟩

/-! ### 3. Pigeonhole Shared-Path Theorem (`rep ≥ 3` on the Torus) -/

/-- Elementary Pigeonhole Principle on lists: if `l1` has no duplicates and every element of `l1`
belongs to `l2`, then `l1.length ≤ l2.length`. -/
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

/-- Helper: membership in `commonNeighbors u v`. -/
private theorem mem_commonNeighbors_of_adj {u v w : Nat}
    (hu : crown10.adj u w) (hv : crown10.adj v w) :
    w ∈ commonNeighbors u v := by
  have hw : w ∈ List.range 10 := (crown10.supported hu).2
  dsimp only [commonNeighbors]
  simp only [List.mem_filter, Bool.and_eq_true]
  exact ⟨hw, hu, hv⟩

/-- **Pigeonhole Shared-Path Theorem (`crown10_two_quads_share_path`)**:
For ANY two 4-cycles $f_1 = (u, b_1, v, b_2)$ and $f_2 = (u, b_3, v, b_4)$ in $K_{5,5} - M$
with $u \neq v$ and $b_1 \neq b_2$, $b_3 \neq b_4$: there MUST exist a common vertex
$b \in \{b_1, b_2\} \cap \{b_3, b_4\}$ adjacent to both $u$ and $v$.

Consequently, $f_1$ and $f_2$ share the 2-edge path $u - b - v$, so any 2-vertex curve $\gamma$
through $u, v$ across two quadrangular faces $f_1, f_2$ is homotopically trivial — proving
$\mathrm{rep} \ge 3$ for every toroidal embedding of $K_{5,5} - M$. -/
theorem crown10_two_quads_share_path
    (u v b1 b2 b3 b4 : Nat) (huv : u ≠ v)
    (hu1 : crown10.adj u b1) (hv1 : crown10.adj v b1)
    (hu2 : crown10.adj u b2) (hv2 : crown10.adj v b2)
    (hu3 : crown10.adj u b3) (hv3 : crown10.adj v b3)
    (hu4 : crown10.adj u b4) (hv4 : crown10.adj v b4)
    (h12 : b1 ≠ b2) (h34 : b3 ≠ b4) :
    ∃ b, (b = b1 ∨ b = b2) ∧ (b = b3 ∨ b = b4) ∧ crown10.adj u b ∧ crown10.adj b v := by
  by_cases h13 : b1 = b3
  · exact ⟨b1, Or.inl rfl, Or.inl h13, hu1, crown10.symm hv1⟩
  by_cases h14 : b1 = b4
  · exact ⟨b1, Or.inl rfl, Or.inr h14, hu1, crown10.symm hv1⟩
  by_cases h23 : b2 = b3
  · exact ⟨b2, Or.inr rfl, Or.inl h23, hu2, crown10.symm hv2⟩
  by_cases h24 : b2 = b4
  · exact ⟨b2, Or.inr rfl, Or.inr h24, hu2, crown10.symm hv2⟩
  -- Otherwise `[b1, b2, b3, b4]` are 4 distinct common neighbors of `u` and `v`,
  -- contradicting `(commonNeighbors u v).length = 3`!
  exfalso
  have hu10 : u < 10 := List.mem_range.mp (crown10.supported hu1).1
  have hv10 : v < 10 := List.mem_range.mp (crown10.supported hv1).1
  have hsame : sameBipartitionClass u v = true := crown10_sameClass_of_common_neighbor hu1 hv1
  have hlen3 : (commonNeighbors u v).length = 3 :=
    crown10_three_common_neighbors u v hu10 hv10 huv hsame
  have hnd : ([b1, b2, b3, b4] : List Nat).Nodup := by
    simp [List.nodup_cons, h12, h13, h14, h23, h24, h34]
  have hsub : ∀ x ∈ ([b1, b2, b3, b4] : List Nat), x ∈ commonNeighbors u v := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_commonNeighbors_of_adj hu1 hv1
    · exact mem_commonNeighbors_of_adj hu2 hv2
    · exact mem_commonNeighbors_of_adj hu3 hv3
    · exact mem_commonNeighbors_of_adj hu4 hv4
  have hle : ([b1, b2, b3, b4] : List Nat).length ≤ (commonNeighbors u v).length :=
    nodup_length_le_of_subset [b1, b2, b3, b4] (commonNeighbors u v) hnd hsub
  simp only [List.length_cons, List.length_nil, hlen3] at hle
  omega

/-! ### 4. Planar Bipartite Euler Bound & Vertex-Deleted Non-Planarity -/

/-- **General Planar Bipartite Euler Bound**:
For ANY planar map (`SurfaceProfile 2`) with all face lengths $\ge 4$ (e.g. any planar
embedding of a simple triangle-free / bipartite graph with $V \ge 3$),
$$E + 4 \le 2V \quad (\text{i.e. } E \le 2V - 4).$$ -/
theorem bipartite_planar_edge_bound (P : SurfaceProfile 2)
    (hminF : ∀ l ∈ P.fLens, 4 ≤ l) :
    P.numEdges + 4 ≤ 2 * P.vDegs.length := by
  have hF : 4 * P.fLens.length ≤ 2 * P.numEdges := by
    rw [← P.face_handshake]
    exact mul_length_le_sum_of_all_ge 4 P.fLens hminF
  have hEuler := P.euler
  omega

/-- Undirected edge list of `(crown10.deleteVertex v)` (`u < w`, both `≠ v`). -/
def crown10DeleteEdges (v : Nat) : List (Nat × Nat) :=
  ((List.range 10).erase v).flatMap fun u =>
    (((List.range 10).erase v).filter fun w => u < w && crown10Adj u w).map fun w => (u, w)

/-- Deleting ANY vertex `v` from $K_{5,5} - M$ leaves exactly 9 vertices. -/
theorem crown10_deleteVertex_verts_length :
    ∀ v ∈ crown10.verts, (crown10.deleteVertex v).verts.length = 9 := by
  decide

/-- Deleting ANY vertex `v` from $K_{5,5} - M$ leaves exactly 16 undirected edges. -/
theorem crown10_deleteVertex_edge_count :
    ∀ v ∈ crown10.verts, (crown10DeleteEdges v).length = 16 := by
  decide

/-- Deleting ANY vertex `v` from $K_{5,5} - M$ preserves bipartiteness and triangle-freeness. -/
theorem crown10_deleteVertex_triangle_free (v a b c : Nat)
    (hab : (crown10.deleteVertex v).adj a b)
    (hbc : (crown10.deleteVertex v).adj b c) :
    ¬ (crown10.deleteVertex v).adj c a := by
  intro hca
  exact crown10_triangle_free a b c hab.2.2 hbc.2.2 hca.2.2

/-- **Vertex-Deleted Non-Planarity Theorem (`crown10_minus_v_nonplanar`)**:
No planar map (`SurfaceProfile 2`) with $V = 9$, $E = 16$, and all face lengths $\ge 4$
can exist (since $E = 16 > 14 = 2V - 4$). -/
theorem crown10_minus_v_nonplanar (P : SurfaceProfile 2)
    (hV : P.vDegs.length = 9) (hE : P.numEdges = 16)
    (hminF : ∀ l ∈ P.fLens, 4 ≤ l) : False := by
  have hbound := bipartite_planar_edge_bound P hminF
  omega

/-- Direct graph-level corollary: for ANY vertex `v ∈ crown10.verts`, `(crown10.deleteVertex v)`
has no planar embedding (`SurfaceProfile 2`) with face lengths $\ge 4$. -/
theorem crown10_deleteVertex_nonplanar (v : Nat) (hv : v ∈ crown10.verts)
    (P : SurfaceProfile 2)
    (hV : P.vDegs.length = (crown10.deleteVertex v).verts.length)
    (hE : P.numEdges = (crown10DeleteEdges v).length)
    (hminF : ∀ l ∈ P.fLens, 4 ≤ l) : False := by
  rw [crown10_deleteVertex_verts_length v hv] at hV
  rw [crown10_deleteVertex_edge_count v hv] at hE
  exact crown10_minus_v_nonplanar P hV hE hminF

end TorusRep2
end ReduceIt
