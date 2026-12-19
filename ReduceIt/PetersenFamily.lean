/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.YDelta

/-!
# The Petersen Family Closure & Non-Reducibility Theorem

This file formalizes the classic obstruction to Y-Δ / Δ-Y graph reducibility:
the 7-graph **Petersen family** (`K₆`, `P₇`, `P₈a`, `P₈b`, `K₃,₃,₁`, `P₉`, and the
**Petersen graph** `P₁₀`) is completely closed under all atomic Y-Δ / Δ-Y steps
(`ActiveGraph.YDeltaStep`), and therefore no graph isomorphic to any member of the
Petersen family is Y-Δ-Y-reducible.

## Main results

- `GraphIso`: Vertex-bijective, adjacency-preserving isomorphism between `ActiveGraph V` and
  `ActiveGraph W`.
- `PetersenMember` & `petersenGraph`: Canonical definitions of all 7 members of the Petersen family.
- `inPetersenFamily_closed`: Every atomic `YDeltaStep` from a graph in the Petersen family stays
  inside the Petersen family.
- `inPetersenFamily_not_reducible`: No graph in the Petersen family is Y-Δ-Y-reducible.
- `k6_not_reducible`, `completeGraph_six_not_reducible`, `petersen_not_reducible`: Concrete
  corollaries that $K_6$ and the Petersen graph are not Y-Δ-Y-reducible.
-/

set_option autoImplicit false

universe u v w

namespace ReduceIt

open ActiveGraph

/-! ### Graph Isomorphisms -/

/-- A graph isomorphism between two finite active graphs `G` and `H`. -/
structure GraphIso {V : Type u} {W : Type v} (G : ActiveGraph V) (H : ActiveGraph W) where
  /-- Forward vertex map. -/
  toFun : V → W
  /-- Inverse vertex map. -/
  invFun : W → V
  /-- `invFun` is a left inverse on active vertices of `G`. -/
  left_inv : ∀ {v}, v ∈ G.verts → invFun (toFun v) = v
  /-- `invFun` is a right inverse on active vertices of `H`. -/
  right_inv : ∀ {w}, w ∈ H.verts → toFun (invFun w) = w
  /-- Forward map preserves active membership. -/
  map_mem : ∀ {v}, v ∈ G.verts → toFun v ∈ H.verts
  /-- Inverse map preserves active membership. -/
  inv_mem : ∀ {w}, w ∈ H.verts → invFun w ∈ G.verts
  /-- Adjacency equivalence on active vertices. -/
  map_adj : ∀ {u v}, u ∈ G.verts → v ∈ G.verts → (G.adj u v ↔ H.adj (toFun u) (toFun v))

namespace GraphIso

variable {U : Type u} {V : Type v} {W : Type w}

/-- Identity isomorphism. -/
def refl (G : ActiveGraph V) : GraphIso G G where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mem h := h
  inv_mem h := h
  map_adj _ _ := Iff.rfl

/-- Inverse isomorphism. -/
def symm {G : ActiveGraph V} {H : ActiveGraph W} (e : GraphIso G H) : GraphIso H G where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_mem := e.inv_mem
  inv_mem := e.map_mem
  map_adj hx hy := by
    have h := e.map_adj (e.inv_mem hx) (e.inv_mem hy)
    rw [e.right_inv hx, e.right_inv hy] at h
    exact h.symm

/-- Composition of graph isomorphisms. -/
def trans {G : ActiveGraph U} {H : ActiveGraph V} {K : ActiveGraph W}
    (e1 : GraphIso G H) (e2 : GraphIso H K) : GraphIso G K where
  toFun u := e2.toFun (e1.toFun u)
  invFun w := e1.invFun (e2.invFun w)
  left_inv hu := by rw [e2.left_inv (e1.map_mem hu), e1.left_inv hu]
  right_inv hw := by rw [e1.right_inv (e2.inv_mem hw), e2.right_inv hw]
  map_mem hu := e2.map_mem (e1.map_mem hu)
  inv_mem hw := e1.inv_mem (e2.inv_mem hw)
  map_adj hu hv := (e1.map_adj hu hv).trans (e2.map_adj (e1.map_mem hu) (e1.map_mem hv))

theorem toFun_inj {G : ActiveGraph V} {H : ActiveGraph W} (e : GraphIso G H)
    {u v : V} (hu : u ∈ G.verts) (hv : v ∈ G.verts) (heq : e.toFun u = e.toFun v) : u = v := by
  have h := congrArg e.invFun heq
  rw [e.left_inv hu, e.left_inv hv] at h
  exact h

theorem invFun_inj {G : ActiveGraph V} {H : ActiveGraph W} (e : GraphIso G H)
    {x y : W} (hx : x ∈ H.verts) (hy : y ∈ H.verts) (heq : e.invFun x = e.invFun y) : x = y :=
  e.symm.toFun_inj hx hy heq

theorem map_hasExactNeighbors {G : ActiveGraph V} {H : ActiveGraph W} (e : GraphIso G H)
    {v : V} {S : List V} (hv : v ∈ G.verts) (hN : G.HasExactNeighbors v S) :
    H.HasExactNeighbors (e.toFun v) (S.map e.toFun) := by
  intro w
  constructor
  · intro hadj
    have hw : w ∈ H.verts := (H.supported hadj).2
    have hinv : e.invFun w ∈ G.verts := e.inv_mem hw
    have hadj' : H.adj (e.toFun v) (e.toFun (e.invFun w)) := by
      rw [e.right_inv hw]; exact hadj
    have hG : G.adj v (e.invFun w) := (e.map_adj hv hinv).mpr hadj'
    have hmem : e.invFun w ∈ S := (hN (e.invFun w)).mp hG
    rw [← e.right_inv hw]
    exact List.mem_map_of_mem hmem
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨u, huS, rfl⟩
    have hG : G.adj v u := (hN u).mpr huS
    have hu : u ∈ G.verts := (G.supported hG).2
    exact (e.map_adj hv hu).mp hG

/-- Construct the active graph obtained by a Δ → Y move on triangle `[a, b, c]` with fresh `w`. -/
def deltaWyeGraph {W : Type w} [DecidableEq W] (H : ActiveGraph W) (w a b c : W)
    (hw : w ∉ H.verts) (ha : a ∈ H.verts) (hb : b ∈ H.verts) (hc : c ∈ H.verts) :
    ActiveGraph W where
  verts := w :: H.verts
  nodup := List.nodup_cons.mpr ⟨hw, H.nodup⟩
  adj x y :=
    (x = w ∧ y ∈ [a, b, c]) ∨
    (y = w ∧ x ∈ [a, b, c]) ∨
    (H.adj x y ∧ ¬(x ∈ [a, b, c] ∧ y ∈ [a, b, c]))
  symm h := by
    rcases h with ⟨rfl, hy⟩ | ⟨rfl, hx⟩ | ⟨hadj, hnt⟩
    · exact Or.inr (Or.inl ⟨rfl, hy⟩)
    · exact Or.inl ⟨rfl, hx⟩
    · exact Or.inr (Or.inr ⟨H.symm hadj, fun ⟨hy, hx⟩ => hnt ⟨hx, hy⟩⟩)
  loopless x h := by
    rcases h with ⟨hxw, hx⟩ | ⟨hxw, hx⟩ | ⟨hadj, _⟩
    · rw [hxw] at hx
      have : w ∈ H.verts := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      exact hw this
    · rw [hxw] at hx
      have : w ∈ H.verts := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      exact hw this
    · exact H.loopless x hadj
  supported h := by
    rcases h with ⟨hxw, hy⟩ | ⟨hyw, hx⟩ | ⟨hadj, _⟩
    · refine ⟨by simp [hxw], List.mem_cons_of_mem w ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    · refine ⟨List.mem_cons_of_mem w ?_, by simp [hyw]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · have ⟨hx, hy⟩ := H.supported hadj
      exact ⟨List.mem_cons_of_mem w hx, List.mem_cons_of_mem w hy⟩

private theorem ne_of_mem_erase_nodup {α : Type u} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {u v : α}, u ∈ l.erase v → u ≠ v
  | [], _, _, _, h => by cases h
  | a :: t, hnd, u, v, h => by
    have hnd' := List.nodup_cons.mp hnd
    by_cases hav : a = v
    · subst hav
      simp only [List.erase_cons_head] at h
      intro heq
      subst heq
      exact hnd'.1 h
    · have hne_beq : ¬ (a == v) = true := by simp [hav]
      simp only [List.erase_cons_tail hne_beq] at h
      cases List.mem_cons.mp h with
      | inl hua =>
        subst hua
        exact hav
      | inr hut =>
        exact ne_of_mem_erase_nodup hnd'.2 hut

/-- Transport `deleteVertexAndConnect` across a graph isomorphism. -/
def transportDeleteVertexAndConnect [DecidableEq V] [DecidableEq W]
    {G : ActiveGraph V} {H : ActiveGraph W} (e : GraphIso G H)
    (v : V) (S : List V) (hv : v ∈ G.verts) (hN : G.HasExactNeighbors v S) :
    GraphIso
      (G.deleteVertexAndConnect v S (hasExactNeighbors_subset_erase hN))
      (H.deleteVertexAndConnect (e.toFun v) (S.map e.toFun)
        (hasExactNeighbors_subset_erase (e.map_hasExactNeighbors hv hN))) where
  toFun := e.toFun
  invFun := e.invFun
  left_inv hu := e.left_inv (List.mem_of_mem_erase hu)
  right_inv hw := e.right_inv (List.mem_of_mem_erase hw)
  map_mem hu := by
    have huG : _ ∈ G.verts := List.mem_of_mem_erase hu
    have hne : _ ≠ v := ne_of_mem_erase_nodup G.nodup hu
    have hne' : e.toFun _ ≠ e.toFun v := fun h => hne (e.toFun_inj huG hv h)
    exact (List.mem_erase_of_ne hne').mpr (e.map_mem huG)
  inv_mem hw := by
    have hwH : _ ∈ H.verts := List.mem_of_mem_erase hw
    have hne : _ ≠ e.toFun v := ne_of_mem_erase_nodup H.nodup hw
    have hne' : e.invFun _ ≠ v := fun h => hne (by rw [← h, e.right_inv hwH])
    exact (List.mem_erase_of_ne hne').mpr (e.inv_mem hwH)
  map_adj hx hy := by
    have hxG : _ ∈ G.verts := List.mem_of_mem_erase hx
    have hyG : _ ∈ G.verts := List.mem_of_mem_erase hy
    have hxv : _ ≠ v := ne_of_mem_erase_nodup G.nodup hx
    have hyv : _ ≠ v := ne_of_mem_erase_nodup G.nodup hy
    have hxv' : e.toFun _ ≠ e.toFun v := fun h => hxv (e.toFun_inj hxG hv h)
    have hyv' : e.toFun _ ≠ e.toFun v := fun h => hyv (e.toFun_inj hyG hv h)
    have hSsub : ∀ u ∈ S, u ∈ G.verts := fun u hu => (G.supported ((hN u).mpr hu)).2
    have hmemS : ∀ {u}, u ∈ G.verts → (u ∈ S ↔ e.toFun u ∈ S.map e.toFun) := by
      intro u huG
      constructor
      · exact List.mem_map_of_mem
      · intro h
        rcases List.mem_map.mp h with ⟨u', hu'S, heq⟩
        have := e.toFun_inj (hSsub u' hu'S) huG heq
        subst this
        exact hu'S
    dsimp only [deleteVertexAndConnect]
    constructor
    · intro h
      rcases h with ⟨_, _, hadj⟩ | ⟨hne, hxS, hyS⟩
      · exact Or.inl ⟨hxv', hyv', (e.map_adj hxG hyG).mp hadj⟩
      · exact Or.inr ⟨fun heq => hne (e.toFun_inj hxG hyG heq),
          (hmemS hxG).mp hxS, (hmemS hyG).mp hyS⟩
    · intro h
      rcases h with ⟨_, _, hadj⟩ | ⟨hne, hxS, hyS⟩
      · exact Or.inl ⟨hxv, hyv, (e.map_adj hxG hyG).mpr hadj⟩
      · exact Or.inr ⟨fun heq => hne (congrArg e.toFun heq),
          (hmemS hxG).mpr hxS, (hmemS hyG).mpr hyS⟩

/-- Transport a `deltaWye` step across a graph isomorphism to `deltaWyeGraph`. -/
def transportDeltaWye [DecidableEq V] [DecidableEq W]
    {G G' : ActiveGraph V} {H : ActiveGraph W} (e : GraphIso G H)
    {v a b c : V} (w : W)
    (hv : v ∉ G.verts) (ha : a ∈ G.verts) (hb : b ∈ G.verts) (hc : c ∈ G.verts)
    (hverts : G'.verts = v :: G.verts)
    (hadj : ∀ x y, G'.adj x y ↔
      ((x = v ∧ y ∈ [a, b, c]) ∨
       (y = v ∧ x ∈ [a, b, c]) ∨
       (G.adj x y ∧ ¬(x ∈ [a, b, c] ∧ y ∈ [a, b, c]))))
    (hw : w ∉ H.verts) :
    GraphIso G' (deltaWyeGraph H w (e.toFun a) (e.toFun b) (e.toFun c)
      hw (e.map_mem ha) (e.map_mem hb) (e.map_mem hc)) where
  toFun x := if x = v then w else e.toFun x
  invFun y := if y = w then v else e.invFun y
  left_inv {x} hx := by
    rw [hverts] at hx
    cases List.mem_cons.mp hx with
    | inl hxv => simp [hxv]
    | inr hxG =>
      have hne : x ≠ v := fun h => hv (h ▸ hxG)
      have hnew : e.toFun x ≠ w := fun h => hw (h ▸ e.map_mem hxG)
      simp [hne, hnew, e.left_inv hxG]
  right_inv {y} hy := by
    dsimp only [deltaWyeGraph] at hy
    cases List.mem_cons.mp hy with
    | inl hyw => simp [hyw]
    | inr hyH =>
      have hne : y ≠ w := fun h => hw (h ▸ hyH)
      have hnev : e.invFun y ≠ v := fun h => hv (h ▸ e.inv_mem hyH)
      simp [hne, hnev, e.right_inv hyH]
  map_mem {x} hx := by
    rw [hverts] at hx
    dsimp only [deltaWyeGraph]
    cases List.mem_cons.mp hx with
    | inl hxv => simp [hxv]
    | inr hxG =>
      have hne : x ≠ v := fun h => hv (h ▸ hxG)
      simp only [hne, ite_false]
      exact List.mem_cons_of_mem w (e.map_mem hxG)
  inv_mem {y} hy := by
    dsimp only [deltaWyeGraph] at hy
    rw [hverts]
    cases List.mem_cons.mp hy with
    | inl hyw => simp [hyw]
    | inr hyH =>
      have hne : y ≠ w := fun h => hw (h ▸ hyH)
      simp only [hne, ite_false]
      exact List.mem_cons_of_mem v (e.inv_mem hyH)
  map_adj {x y} hx hy := by
    rw [hverts] at hx hy
    rw [hadj]
    dsimp only [deltaWyeGraph]
    have htri : ∀ {u}, u ∈ G.verts →
        (u ∈ [a, b, c] ↔ e.toFun u ∈ [e.toFun a, e.toFun b, e.toFun c]) := by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (h | h | h)
        · exact Or.inl (e.toFun_inj hu ha h)
        · exact Or.inr (Or.inl (e.toFun_inj hu hb h))
        · exact Or.inr (Or.inr (e.toFun_inj hu hc h))
    cases List.mem_cons.mp hx with
    | inl hxv =>
      rw [hxv]
      cases List.mem_cons.mp hy with
      | inl hyv =>
        rw [hyv]
        simp only [ite_true]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨hG, _⟩)
          · have : v ∈ G.verts := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl <;> assumption
            exact False.elim (hv this)
          · have : v ∈ G.verts := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl <;> assumption
            exact False.elim (hv this)
          · exact False.elim (hv (G.supported hG).1)
        · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨hH, _⟩)
          · have : w ∈ H.verts := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h | h | h
              · exact h ▸ e.map_mem ha
              · exact h ▸ e.map_mem hb
              · exact h ▸ e.map_mem hc
            exact False.elim (hw this)
          · have : w ∈ H.verts := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h | h | h
              · exact h ▸ e.map_mem ha
              · exact h ▸ e.map_mem hb
              · exact h ▸ e.map_mem hc
            exact False.elim (hw this)
          · exact False.elim (hw (H.supported hH).1)
      | inr hyG =>
        have hyv : y ≠ v := fun h => hv (h ▸ hyG)
        have hyw : e.toFun y ≠ w := fun h => hw (h ▸ e.map_mem hyG)
        simp only [ite_true, hyv, ite_false]
        constructor
        · rintro (⟨_, hyS⟩ | ⟨h, _⟩ | ⟨hG, _⟩)
          · exact Or.inl ⟨trivial, (htri hyG).mp hyS⟩
          · exact False.elim h
          · exact False.elim (hv (G.supported hG).1)
        · rintro (⟨_, hyS⟩ | ⟨h, _⟩ | ⟨hH, _⟩)
          · exact Or.inl ⟨trivial, (htri hyG).mpr hyS⟩
          · exact False.elim (hyw h)
          · exact False.elim (hw (H.supported hH).1)
    | inr hxG =>
      have hxv : x ≠ v := fun h => hv (h ▸ hxG)
      have hxw : e.toFun x ≠ w := fun h => hw (h ▸ e.map_mem hxG)
      cases List.mem_cons.mp hy with
      | inl hyv =>
        rw [hyv]
        simp only [hxv, ite_false, ite_true]
        constructor
        · rintro (⟨h, _⟩ | ⟨_, hxS⟩ | ⟨hG, _⟩)
          · exact False.elim h
          · exact Or.inr (Or.inl ⟨trivial, (htri hxG).mp hxS⟩)
          · exact False.elim (hv (G.supported hG).2)
        · rintro (⟨h, _⟩ | ⟨_, hxS⟩ | ⟨hH, _⟩)
          · exact False.elim (hxw h)
          · exact Or.inr (Or.inl ⟨trivial, (htri hxG).mpr hxS⟩)
          · exact False.elim (hw (H.supported hH).2)
      | inr hyG =>
        have hyv : y ≠ v := fun h => hv (h ▸ hyG)
        have hyw : e.toFun y ≠ w := fun h => hw (h ▸ e.map_mem hyG)
        simp only [hxv, hyv, ite_false]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, hnt⟩)
          · exact False.elim h
          · exact False.elim h
          · refine Or.inr (Or.inr ⟨(e.map_adj hxG hyG).mp hG, fun ⟨hxS, hyS⟩ => ?_⟩)
            exact hnt ⟨(htri hxG).mpr hxS, (htri hyG).mpr hyS⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨hH, hnt⟩)
          · exact False.elim (hxw h)
          · exact False.elim (hyw h)
          · refine Or.inr (Or.inr ⟨(e.map_adj hxG hyG).mpr hH, fun ⟨hxS, hyS⟩ => ?_⟩)
            exact hnt ⟨(htri hxG).mp hxS, (htri hyG).mp hyS⟩

end GraphIso

/-! ### The 7-Graph Petersen Family -/

/-- The 7 members of the Petersen family (all 15-edge graphs obtained from $K_6$ by Y-Δ / Δ-Y). -/
inductive PetersenMember where
  /-- $K_6$ (6 vertices, 15 edges, 5-regular). -/
  | k6
  /-- $P_7$ (7 vertices, 15 edges; $K_6$ after one Δ → Y move). -/
  | p7
  /-- $P_{8a}$ (8 vertices, 15 edges). -/
  | p8a
  /-- $P_{8b}$ (8 vertices, 15 edges, triangle-free). -/
  | p8b
  /-- $K_{3,3,1}$ (7 vertices, 15 edges, no degree-3 vertices). -/
  | k331
  /-- $P_9$ (9 vertices, 15 edges). -/
  | p9
  /-- The Petersen graph $P_{10}$ (10 vertices, 15 edges, 3-regular, girth 5). -/
  | petersen
  deriving DecidableEq, Repr

/-- List of all 7 members of the Petersen family. -/
def allPetersenMembers : List PetersenMember :=
  [.k6, .p7, .p8a, .p8b, .k331, .p9, .petersen]

theorem mem_allPetersenMembers (m : PetersenMember) : m ∈ allPetersenMembers := by
  cases m <;> simp [allPetersenMembers]

/-- Number of vertices of each Petersen family member. -/
def petersenOrder : PetersenMember → Nat
  | .k6 => 6
  | .p7 => 7
  | .p8a => 8
  | .p8b => 8
  | .k331 => 7
  | .p9 => 9
  | .petersen => 10

/-- Canonical edge lists (15 undirected edges each) for all 7 Petersen family members. -/
def petersenEdges : PetersenMember → List (Nat × Nat)
  | .k6 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4),
            (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
  | .p7 => [(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6),
            (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (4, 5)]
  | .p8a => [(0, 5), (0, 6), (0, 7), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3),
             (2, 4), (2, 5), (2, 6), (3, 5), (3, 7), (4, 5), (4, 7)]
  | .p8b => [(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6),
             (2, 3), (2, 4), (2, 5), (2, 6), (3, 7), (4, 7), (5, 7)]
  | .k331 => [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
              (2, 4), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)]
  | .p9 => [(0, 5), (0, 6), (0, 7), (1, 4), (1, 6), (1, 8), (2, 3), (2, 4),
            (2, 5), (2, 6), (3, 7), (3, 8), (4, 5), (4, 7), (5, 8)]
  | .petersen => [(0, 5), (0, 6), (0, 7), (1, 4), (1, 6), (1, 8), (2, 3), (2, 6),
                  (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)]

/-- Decidable adjacency function for each Petersen family member. -/
def petersenAdj (m : PetersenMember) (u v : Nat) : Bool :=
  (petersenEdges m).any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

private def checkValidEdges : Bool :=
  allPetersenMembers.all fun m =>
    (petersenEdges m).all fun p =>
      p.1 != p.2 && p.1 < petersenOrder m && p.2 < petersenOrder m

private theorem checkValidEdges_eq_true : checkValidEdges = true := by decide

private theorem petersenEdges_valid (m : PetersenMember) {p : Nat × Nat}
    (hp : p ∈ petersenEdges m) : p.1 ≠ p.2 ∧ p.1 < petersenOrder m ∧ p.2 < petersenOrder m := by
  have hall := List.all_eq_true.mp checkValidEdges_eq_true m (mem_allPetersenMembers m)
  have h := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem petersenAdj_symm (m : PetersenMember) {u v : Nat}
    (h : petersenAdj m u v = true) : petersenAdj m v u = true := by
  simp only [petersenAdj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h ⊢
  rcases h with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩

theorem petersenAdj_loopless (m : PetersenMember) (u : Nat) :
    ¬ (petersenAdj m u u = true) := by
  intro h
  simp only [petersenAdj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact (petersenEdges_valid m hp).1 (h1.trans h2.symm)
  · exact (petersenEdges_valid m hp).1 (h1.trans h2.symm)

theorem petersenAdj_supported (m : PetersenMember) {u v : Nat}
    (h : petersenAdj m u v = true) :
    u ∈ List.range (petersenOrder m) ∧ v ∈ List.range (petersenOrder m) := by
  simp only [petersenAdj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have ⟨_, h1, h2⟩ := petersenEdges_valid m hp
    exact ⟨List.mem_range.mpr h1, List.mem_range.mpr h2⟩
  · have ⟨_, h1, h2⟩ := petersenEdges_valid m hp
    exact ⟨List.mem_range.mpr h2, List.mem_range.mpr h1⟩

/-- Canonical `ActiveGraph Nat` for each member of the Petersen family. -/
def petersenGraph (m : PetersenMember) : ActiveGraph Nat where
  verts := List.range (petersenOrder m)
  nodup := List.nodup_range
  adj u v := petersenAdj m u v = true
  symm := petersenAdj_symm m
  loopless := petersenAdj_loopless m
  supported := petersenAdj_supported m

/-- A graph `G` belongs to the Petersen family if it is isomorphic to one of the 7 canonical members. -/
def InPetersenFamily {V : Type u} (G : ActiveGraph V) : Prop :=
  ∃ m : PetersenMember, Nonempty (GraphIso G (petersenGraph m))

/-! ### Minimum Degree ≥ 3 (No Isolated, Dead-End, or Series Moves) -/

/-- Neighbor list of `v` in `petersenGraph m`. -/
def petersenNeighbors (m : PetersenMember) (v : Nat) : List Nat :=
  (List.range (petersenOrder m)).filter (fun u => petersenAdj m v u)

private def checkMinDeg3 : Bool :=
  allPetersenMembers.all fun m =>
    (List.range (petersenOrder m)).all fun v =>
      3 ≤ (petersenNeighbors m v).length

private theorem checkMinDeg3_eq_true : checkMinDeg3 = true := by decide

private theorem petersenNeighbors_len_ge_three (m : PetersenMember) {v : Nat}
    (hv : v ∈ List.range (petersenOrder m)) :
    3 ≤ (petersenNeighbors m v).length := by
  have hm := List.all_eq_true.mp checkMinDeg3_eq_true m (mem_allPetersenMembers m)
  have hv' := List.all_eq_true.mp hm v hv
  exact of_decide_eq_true hv'

private theorem nodup_subset_length_le {α : Type u} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    have ha : a ∈ l2 := hsub a (by simp)
    have hnd_cons := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd_cons.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_subset_length_le t (l2.erase a) hnd_cons.2 hsub'
    have hlen : (l2.erase a).length = l2.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < l2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem petersenGraph_no_small_neighborhood (m : PetersenMember) {v : Nat}
    (hv : v ∈ (petersenGraph m).verts) {S : List Nat} (hlen : S.length ≤ 2) :
    ¬ (petersenGraph m).HasExactNeighbors v S := by
  intro hN
  have hge3 : 3 ≤ (petersenNeighbors m v).length := petersenNeighbors_len_ge_three m hv
  have hnd : (petersenNeighbors m v).Nodup := List.nodup_range.filter _
  have hsub : ∀ u ∈ petersenNeighbors m v, u ∈ S := by
    intro u hu
    simp only [petersenNeighbors, List.mem_filter] at hu
    exact (hN u).mp hu.2
  have hle : (petersenNeighbors m v).length ≤ S.length :=
    nodup_subset_length_le (petersenNeighbors m v) S hnd hsub
  omega

/-! ### Exact Closure under Wye-Delta (Y → Δ) Moves -/

/-- Boolean adjacency of `(petersenGraph m)` after a Wye-Delta move at degree-3 vertex `v`. -/
def wyeDeltaAdj (m : PetersenMember) (v x y : Nat) : Bool :=
  (x != v && y != v && petersenAdj m x y) ||
  (x != y && petersenAdj m v x && petersenAdj m v y)

/-- Explicit isomorphism witnesses `(m', toList, invList)` for all 22 degree-3 vertices across
the Petersen family. -/
def wyeDeltaWitness : PetersenMember → Nat → PetersenMember × List Nat × List Nat
  | .p7, 6 => (.k6, [0, 1, 2, 3, 4, 5, 0], [0, 1, 2, 3, 4, 5])
  | .p8a, 0 => (.k331, [0, 0, 1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6, 7])
  | .p8a, 6 => (.p7, [0, 3, 4, 1, 2, 5, 0, 6], [0, 3, 4, 1, 2, 5, 7])
  | .p8a, 7 => (.p7, [0, 1, 2, 3, 4, 5, 6, 0], [0, 1, 2, 3, 4, 5, 6])
  | .p8b, 6 => (.p7, [3, 4, 5, 0, 1, 2, 0, 6], [3, 4, 5, 0, 1, 2, 7])
  | .p8b, 7 => (.p7, [0, 1, 2, 3, 4, 5, 6, 0], [0, 1, 2, 3, 4, 5, 6])
  | .p9, 0 => (.p8a, [0, 7, 1, 6, 3, 5, 4, 2, 0], [8, 2, 7, 4, 6, 5, 3, 1])
  | .p9, 1 => (.p8a, [7, 0, 1, 6, 5, 3, 4, 0, 2], [7, 2, 8, 5, 6, 4, 3, 0])
  | .p9, 3 => (.p8a, [7, 6, 5, 0, 1, 3, 0, 4, 2], [6, 4, 8, 5, 7, 2, 1, 0])
  | .p9, 6 => (.p8a, [1, 3, 5, 0, 2, 4, 0, 6, 7], [3, 0, 4, 1, 5, 2, 7, 8])
  | .p9, 7 => (.p8a, [1, 0, 2, 3, 5, 4, 6, 0, 7], [1, 0, 2, 3, 5, 4, 6, 8])
  | .p9, 8 => (.p8a, [0, 1, 2, 3, 4, 5, 6, 7, 0], [0, 1, 2, 3, 4, 5, 6, 7])
  | .petersen, 0 => (.p9, [0, 1, 7, 0, 8, 2, 4, 5, 6, 3], [3, 1, 5, 9, 6, 7, 8, 2, 4])
  | .petersen, 1 => (.p9, [1, 0, 7, 0, 2, 8, 4, 6, 5, 3], [3, 0, 4, 9, 6, 8, 7, 2, 5])
  | .petersen, 2 => (.p9, [1, 7, 0, 2, 0, 8, 4, 6, 3, 5], [4, 0, 3, 8, 6, 9, 7, 1, 5])
  | .petersen, 3 => (.p9, [1, 0, 2, 0, 7, 8, 6, 4, 5, 3], [1, 0, 2, 9, 7, 8, 6, 4, 5])
  | .petersen, 4 => (.p9, [1, 2, 0, 7, 0, 8, 6, 4, 3, 5], [2, 0, 1, 8, 7, 9, 6, 3, 5])
  | .petersen, 5 => (.p9, [2, 1, 0, 7, 8, 0, 6, 3, 4, 5], [2, 1, 0, 7, 8, 9, 6, 3, 4])
  | .petersen, 6 => (.p9, [2, 4, 5, 0, 1, 3, 0, 6, 7, 8], [3, 4, 0, 5, 1, 2, 7, 8, 9])
  | .petersen, 7 => (.p9, [2, 0, 1, 4, 5, 3, 6, 0, 7, 8], [1, 2, 0, 5, 3, 4, 6, 8, 9])
  | .petersen, 8 => (.p9, [0, 2, 1, 4, 3, 5, 6, 7, 0, 8], [0, 2, 1, 4, 3, 5, 6, 7, 9])
  | .petersen, 9 => (.p9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8])
  | _, _ => (.k6, [], [])

/-- Boolean verifier for a finite graph isomorphism between vertex sets `vs` and `ws`. -/
def checkIso (vs ws : List Nat) (adj1 adj2 : Nat → Nat → Bool)
    (toList invList : List Nat) : Bool :=
  (vs.all fun u =>
    let w := toList.getD u 0
    ws.contains w && invList.getD w 0 == u) &&
  (ws.all fun w =>
    let u := invList.getD w 0
    vs.contains u && toList.getD u 0 == w) &&
  (vs.all fun u =>
    vs.all fun v =>
      adj1 u v == adj2 (toList.getD u 0) (toList.getD v 0))

private def checkIso_sound {G H : ActiveGraph Nat}
    {adj1 adj2 : Nat → Nat → Bool} {toList invList : List Nat}
    (hGadj : ∀ {u v}, u ∈ G.verts → v ∈ G.verts → (G.adj u v ↔ adj1 u v = true))
    (hHadj : ∀ {u v}, u ∈ H.verts → v ∈ H.verts → (H.adj u v ↔ adj2 u v = true))
    (hcheck : checkIso G.verts H.verts adj1 adj2 toList invList = true) :
    GraphIso G H := by
  simp only [checkIso, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨h1, h2⟩, h3⟩
  exact
    { toFun := fun u => toList.getD u 0
      invFun := fun w => invList.getD w 0
      left_inv := fun hu => (h1 _ hu).2
      right_inv := fun hw => (h2 _ hw).2
      map_mem := fun hu => (h1 _ hu).1
      inv_mem := fun hw => (h2 _ hw).1
      map_adj := fun hu hv => by
        rw [hGadj hu hv, hHadj (h1 _ hu).1 (h1 _ hv).1, h3 _ hu _ hv] }

private def checkWyeDeltaAll : Bool :=
  allPetersenMembers.all fun m =>
    (List.range (petersenOrder m)).all fun v =>
      if (petersenNeighbors m v).length == 3 then
        let (m', toL, invL) := wyeDeltaWitness m v
        checkIso ((List.range (petersenOrder m)).erase v) (List.range (petersenOrder m'))
          (wyeDeltaAdj m v) (petersenAdj m') toL invL
      else true

private theorem checkWyeDeltaAll_eq_true : checkWyeDeltaAll = true := by decide

theorem petersenGraph_wyeDelta_closed (m : PetersenMember) (v a b c : Nat)
    (hv : v ∈ (petersenGraph m).verts)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hN : (petersenGraph m).HasExactNeighbors v [a, b, c]) :
    InPetersenFamily
      ((petersenGraph m).deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN)) := by
  have hdeg3 : (petersenNeighbors m v).length = 3 := by
    have hnd1 : (petersenNeighbors m v).Nodup := List.nodup_range.filter _
    have hnd2 : ([a, b, c] : List Nat).Nodup := by
      simp [hab, hbc, hca.symm]
    have hsub1 : ∀ u ∈ petersenNeighbors m v, u ∈ [a, b, c] := by
      intro u hu
      simp only [petersenNeighbors, List.mem_filter] at hu
      exact (hN u).mp hu.2
    have hsub2 : ∀ u ∈ [a, b, c], u ∈ petersenNeighbors m v := by
      intro u hu
      have hadj : petersenAdj m v u = true := (hN u).mpr hu
      simp only [petersenNeighbors, List.mem_filter]
      exact ⟨(petersenAdj_supported m hadj).2, hadj⟩
    have hle1 := nodup_subset_length_le _ _ hnd1 hsub1
    have hle2 := nodup_subset_length_le _ _ hnd2 hsub2
    simp only [List.length_cons, List.length_nil] at hle1 hle2
    omega
  have hm := List.all_eq_true.mp checkWyeDeltaAll_eq_true m (mem_allPetersenMembers m)
  have hcheck := List.all_eq_true.mp hm v hv
  simp only [hdeg3, beq_self_eq_true, ite_true] at hcheck
  refine ⟨(wyeDeltaWitness m v).1, ⟨checkIso_sound ?_ ?_ hcheck⟩⟩
  · intro x y _ _
    dsimp only [deleteVertexAndConnect, petersenGraph, wyeDeltaAdj]
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne]
    constructor
    · rintro (⟨hx, hy, hadj⟩ | ⟨hne, hxS, hyS⟩)
      · exact Or.inl ⟨⟨hx, hy⟩, hadj⟩
      · exact Or.inr ⟨⟨hne, (hN x).mpr hxS⟩, (hN y).mpr hyS⟩
    · rintro (⟨⟨hx, hy⟩, hadj⟩ | ⟨⟨hne, hx⟩, hy⟩)
      · exact Or.inl ⟨hx, hy, hadj⟩
      · exact Or.inr ⟨hne, (hN x).mp hx, (hN y).mp hy⟩
  · intro _ _ _ _
    exact Iff.rfl

/-! ### Exact Closure under Delta-Wye (Δ → Y) Moves -/

/-- Sort three natural numbers into ascending order. -/
def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  if y ≤ c then (x, y, c)
  else if x ≤ c then (x, c, y)
  else (c, x, y)

private theorem sort3_ordered {a b c : Nat} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    let (a0, b0, c0) := sort3 a b c
    a0 < b0 ∧ b0 < c0 := by
  dsimp only [sort3]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    simp [h1, h2, h3] <;> omega

private theorem mem_sort3_iff (a b c x : Nat) :
    let (a0, b0, c0) := sort3 a b c
    x ∈ [a, b, c] ↔ x ∈ [a0, b0, c0] := by
  dsimp only [sort3]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    simp [h1, h2, h3] <;> grind

/-- Boolean adjacency of `deltaWyeGraph (petersenGraph m) (petersenOrder m) a b c`. -/
def deltaWyeAdj (m : PetersenMember) (a b c x y : Nat) : Bool :=
  let w := petersenOrder m
  let inTri (u : Nat) := u == a || u == b || u == c
  (x == w && inTri y) ||
  (y == w && inTri x) ||
  (petersenAdj m x y && !(inTri x && inTri y))

/-- Explicit isomorphism witnesses `(m', toList, invList)` for all 44 sorted triangles across
the Petersen family. -/
def deltaWyeWitness : PetersenMember → Nat → Nat → Nat → PetersenMember × List Nat × List Nat
  | .k6, 0, 1, 2 => (.p7, [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6])
  | .k6, 0, 1, 3 => (.p7, [0, 1, 3, 2, 4, 5, 6], [0, 1, 3, 2, 4, 5, 6])
  | .k6, 0, 1, 4 => (.p7, [0, 1, 3, 4, 2, 5, 6], [0, 1, 4, 2, 3, 5, 6])
  | .k6, 0, 1, 5 => (.p7, [0, 1, 3, 4, 5, 2, 6], [0, 1, 5, 2, 3, 4, 6])
  | .k6, 0, 2, 3 => (.p7, [0, 3, 1, 2, 4, 5, 6], [0, 2, 3, 1, 4, 5, 6])
  | .k6, 0, 2, 4 => (.p7, [0, 3, 1, 4, 2, 5, 6], [0, 2, 4, 1, 3, 5, 6])
  | .k6, 0, 2, 5 => (.p7, [0, 3, 1, 4, 5, 2, 6], [0, 2, 5, 1, 3, 4, 6])
  | .k6, 0, 3, 4 => (.p7, [0, 3, 4, 1, 2, 5, 6], [0, 3, 4, 1, 2, 5, 6])
  | .k6, 0, 3, 5 => (.p7, [0, 3, 4, 1, 5, 2, 6], [0, 3, 5, 1, 2, 4, 6])
  | .k6, 0, 4, 5 => (.p7, [0, 3, 4, 5, 1, 2, 6], [0, 4, 5, 1, 2, 3, 6])
  | .k6, 1, 2, 3 => (.p7, [3, 0, 1, 2, 4, 5, 6], [1, 2, 3, 0, 4, 5, 6])
  | .k6, 1, 2, 4 => (.p7, [3, 0, 1, 4, 2, 5, 6], [1, 2, 4, 0, 3, 5, 6])
  | .k6, 1, 2, 5 => (.p7, [3, 0, 1, 4, 5, 2, 6], [1, 2, 5, 0, 3, 4, 6])
  | .k6, 1, 3, 4 => (.p7, [3, 0, 4, 1, 2, 5, 6], [1, 3, 4, 0, 2, 5, 6])
  | .k6, 1, 3, 5 => (.p7, [3, 0, 4, 1, 5, 2, 6], [1, 3, 5, 0, 2, 4, 6])
  | .k6, 1, 4, 5 => (.p7, [3, 0, 4, 5, 1, 2, 6], [1, 4, 5, 0, 2, 3, 6])
  | .k6, 2, 3, 4 => (.p7, [3, 4, 0, 1, 2, 5, 6], [2, 3, 4, 0, 1, 5, 6])
  | .k6, 2, 3, 5 => (.p7, [3, 4, 0, 1, 5, 2, 6], [2, 3, 5, 0, 1, 4, 6])
  | .k6, 2, 4, 5 => (.p7, [3, 4, 0, 5, 1, 2, 6], [2, 4, 5, 0, 1, 3, 6])
  | .k6, 3, 4, 5 => (.p7, [3, 4, 5, 0, 1, 2, 6], [3, 4, 5, 0, 1, 2, 6])
  | .p7, 0, 3, 4 => (.p8a, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7])
  | .p7, 0, 3, 5 => (.p8a, [0, 1, 2, 3, 5, 4, 6, 7], [0, 1, 2, 3, 5, 4, 6, 7])
  | .p7, 0, 4, 5 => (.p8a, [0, 1, 2, 5, 3, 4, 6, 7], [0, 1, 2, 4, 5, 3, 6, 7])
  | .p7, 1, 3, 4 => (.p8a, [1, 0, 2, 3, 4, 5, 6, 7], [1, 0, 2, 3, 4, 5, 6, 7])
  | .p7, 1, 3, 5 => (.p8a, [1, 0, 2, 3, 5, 4, 6, 7], [1, 0, 2, 3, 5, 4, 6, 7])
  | .p7, 1, 4, 5 => (.p8a, [1, 0, 2, 5, 3, 4, 6, 7], [1, 0, 2, 4, 5, 3, 6, 7])
  | .p7, 2, 3, 4 => (.p8a, [1, 2, 0, 3, 4, 5, 6, 7], [2, 0, 1, 3, 4, 5, 6, 7])
  | .p7, 2, 3, 5 => (.p8a, [1, 2, 0, 3, 5, 4, 6, 7], [2, 0, 1, 3, 5, 4, 6, 7])
  | .p7, 2, 4, 5 => (.p8a, [1, 2, 0, 5, 3, 4, 6, 7], [2, 0, 1, 4, 5, 3, 6, 7])
  | .p7, 3, 4, 5 => (.p8b, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7])
  | .p8a, 1, 3, 5 => (.p9, [0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8])
  | .p8a, 1, 4, 5 => (.p9, [0, 1, 2, 4, 3, 5, 6, 7, 8], [0, 1, 2, 4, 3, 5, 6, 7, 8])
  | .p8a, 2, 3, 5 => (.p9, [0, 2, 1, 3, 4, 5, 6, 7, 8], [0, 2, 1, 3, 4, 5, 6, 7, 8])
  | .p8a, 2, 4, 5 => (.p9, [0, 2, 1, 4, 3, 5, 6, 7, 8], [0, 2, 1, 4, 3, 5, 6, 7, 8])
  | .k331, 0, 2, 4 => (.p8a, [7, 1, 6, 3, 5, 4, 2, 0], [7, 1, 6, 3, 5, 4, 2, 0])
  | .k331, 0, 3, 4 => (.p8a, [7, 1, 3, 6, 5, 4, 2, 0], [7, 1, 6, 2, 5, 4, 3, 0])
  | .k331, 0, 4, 5 => (.p8a, [7, 1, 3, 4, 5, 6, 2, 0], [7, 1, 6, 2, 3, 4, 5, 0])
  | .k331, 1, 2, 4 => (.p8a, [1, 7, 6, 3, 5, 4, 2, 0], [7, 0, 6, 3, 5, 4, 2, 1])
  | .k331, 1, 3, 4 => (.p8a, [1, 7, 3, 6, 5, 4, 2, 0], [7, 0, 6, 2, 5, 4, 3, 1])
  | .k331, 1, 4, 5 => (.p8a, [1, 7, 3, 4, 5, 6, 2, 0], [7, 0, 6, 2, 3, 4, 5, 1])
  | .k331, 2, 4, 6 => (.p8a, [1, 2, 6, 3, 5, 4, 7, 0], [7, 0, 1, 3, 5, 4, 2, 6])
  | .k331, 3, 4, 6 => (.p8a, [1, 2, 3, 6, 5, 4, 7, 0], [7, 0, 1, 2, 5, 4, 3, 6])
  | .k331, 4, 5, 6 => (.p8a, [1, 2, 3, 4, 5, 6, 7, 0], [7, 0, 1, 2, 3, 4, 5, 6])
  | .p9, 2, 4, 5 => (.petersen, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | _, _, _, _ => (.k6, [], [])

private def checkDeltaWyeAll : Bool :=
  allPetersenMembers.all fun m =>
    let n := petersenOrder m
    (List.range n).all fun a =>
      (List.range n).all fun b =>
        (List.range n).all fun c =>
          if a < b && b < c &&
              petersenAdj m a b && petersenAdj m b c && petersenAdj m c a then
            let (m', toL, invL) := deltaWyeWitness m a b c
            checkIso (n :: List.range n) (List.range (petersenOrder m'))
              (deltaWyeAdj m a b c) (petersenAdj m') toL invL
          else true

private theorem checkDeltaWyeAll_eq_true : checkDeltaWyeAll = true := by decide

theorem petersenGraph_deltaWye_closed (m : PetersenMember) (a b c : Nat)
    (ha : a ∈ (petersenGraph m).verts) (hb : b ∈ (petersenGraph m).verts)
    (hc : c ∈ (petersenGraph m).verts)
    (hab : (petersenGraph m).adj a b) (hbc : (petersenGraph m).adj b c)
    (hca : (petersenGraph m).adj c a) :
    InPetersenFamily
      (GraphIso.deltaWyeGraph (petersenGraph m) (petersenOrder m) a b c
        (by simp [petersenGraph]) ha hb hc) := by
  have hab_ne : a ≠ b := fun h => (petersenGraph m).loopless a (h ▸ hab)
  have hbc_ne : b ≠ c := fun h => (petersenGraph m).loopless b (h ▸ hbc)
  have hca_ne : c ≠ a := fun h => (petersenGraph m).loopless c (h ▸ hca)
  have hord := sort3_ordered hab_ne hbc_ne hca_ne
  have hmem := mem_sort3_iff a b c
  rcases hsort : sort3 a b c with ⟨a0, b0, c0⟩
  rw [hsort] at hord hmem
  have hmem' : ∀ x, x ∈ [a, b, c] ↔ x ∈ [a0, b0, c0] := fun x => by
    have := hmem x
    simpa [hsort] using this
  have hsub_tri : ∀ u ∈ [a0, b0, c0], u ∈ [a, b, c] := fun u hu => (hmem' u).mpr hu
  have hadj_tri : ∀ u v, u ∈ [a, b, c] → v ∈ [a, b, c] → u ≠ v → petersenAdj m u v = true := by
    intro u v hu hv hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact hab
    · exact petersenAdj_symm m hca
    · exact petersenAdj_symm m hab
    · exact False.elim (hne rfl)
    · exact hbc
    · exact hca
    · exact petersenAdj_symm m hbc
    · exact False.elim (hne rfl)
  have ha0b0 : petersenAdj m a0 b0 = true :=
    hadj_tri a0 b0 (hsub_tri a0 (by simp)) (hsub_tri b0 (by simp)) (by omega)
  have hb0c0 : petersenAdj m b0 c0 = true :=
    hadj_tri b0 c0 (hsub_tri b0 (by simp)) (hsub_tri c0 (by simp)) (by omega)
  have hc0a0 : petersenAdj m c0 a0 = true :=
    hadj_tri c0 a0 (hsub_tri c0 (by simp)) (hsub_tri a0 (by simp)) (by omega)
  have ha0 : a0 ∈ List.range (petersenOrder m) := (petersenAdj_supported m ha0b0).1
  have hb0 : b0 ∈ List.range (petersenOrder m) := (petersenAdj_supported m ha0b0).2
  have hc0 : c0 ∈ List.range (petersenOrder m) := (petersenAdj_supported m hb0c0).2
  have hm := List.all_eq_true.mp checkDeltaWyeAll_eq_true m (mem_allPetersenMembers m)
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hm a0 ha0) b0 hb0) c0 hc0
  have hcond : (decide (a0 < b0) && decide (b0 < c0) &&
      petersenAdj m a0 b0 && petersenAdj m b0 c0 && petersenAdj m c0 a0) = true := by
    simp [hord.1, hord.2, ha0b0, hb0c0, hc0a0]
  rw [hcond] at hcheck
  dsimp only [ite_true] at hcheck
  refine ⟨(deltaWyeWitness m a0 b0 c0).1, ⟨checkIso_sound ?_ ?_ hcheck⟩⟩
  · intro x y _ _
    dsimp only [GraphIso.deltaWyeGraph, petersenGraph, deltaWyeAdj]
    have hinTri : ∀ u, ((u == a0 || u == b0 || u == c0) = true) ↔ u ∈ [a, b, c] := by
      intro u
      rw [hmem' u]
      simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false]
      grind
    have hnotTri : ∀ u, ((u == a0 || u == b0 || u == c0) = false) ↔ u ∉ [a, b, c] := by
      intro u
      rw [← hinTri u]
      cases (u == a0 || u == b0 || u == c0) <;> simp
    constructor
    · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩ | ⟨hadj, hnt⟩)
      · rw [Bool.or_eq_true, Bool.or_eq_true]
        exact Or.inl (Or.inl (Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, (hinTri y).mpr hy⟩))
      · rw [Bool.or_eq_true, Bool.or_eq_true]
        exact Or.inl (Or.inr (Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, (hinTri x).mpr hx⟩))
      · rw [Bool.or_eq_true]
        refine Or.inr (Bool.and_eq_true_iff.mpr ⟨hadj, ?_⟩)
        rw [Bool.not_eq_true', Bool.and_eq_false_iff, hnotTri x, hnotTri y]
        by_cases hx : x ∈ [a, b, c]
        · exact Or.inr (fun hy => hnt ⟨hx, hy⟩)
        · exact Or.inl hx
    · intro h
      rw [Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h with (h1 | h2) | h3
      · rw [Bool.and_eq_true_iff, beq_iff_eq] at h1
        exact Or.inl ⟨h1.1, (hinTri y).mp h1.2⟩
      · rw [Bool.and_eq_true_iff, beq_iff_eq] at h2
        exact Or.inr (Or.inl ⟨h2.1, (hinTri x).mp h2.2⟩)
      · rw [Bool.and_eq_true_iff, Bool.not_eq_true', Bool.and_eq_false_iff,
          hnotTri x, hnotTri y] at h3
        refine Or.inr (Or.inr ⟨h3.1, fun ⟨hx, hy⟩ => ?_⟩)
        rcases h3.2 with hnx | hny
        · exact hnx hx
        · exact hny hy
  · intro _ _ _ _
    exact Iff.rfl

/-! ### Main Closure and Non-Reducibility Theorems -/

/-- **Petersen Family Closure Theorem**: Every atomic `YDeltaStep` from a graph in the Petersen
family produces another graph in the Petersen family. -/
theorem inPetersenFamily_closed {V : Type u} [DecidableEq V] {G G' : ActiveGraph V}
    (hG : InPetersenFamily G) (hstep : YDeltaStep G G') : InPetersenFamily G' := by
  rcases hG with ⟨m, ⟨e⟩⟩
  cases hstep with
  | isolated v hv hN =>
    have hN' := e.map_hasExactNeighbors hv hN
    exact False.elim (petersenGraph_no_small_neighborhood m (e.map_mem hv) (by simp) hN')
  | deadEnd v a hv hN =>
    have hN' := e.map_hasExactNeighbors hv hN
    exact False.elim (petersenGraph_no_small_neighborhood m (e.map_mem hv) (by simp) hN')
  | series v a b hv _ hN =>
    have hN' := e.map_hasExactNeighbors hv hN
    exact False.elim (petersenGraph_no_small_neighborhood m (e.map_mem hv) (by simp) hN')
  | wyeDelta v a b c hv hab hbc hca hN =>
    have ha : a ∈ G.verts := (G.supported ((hN a).mpr (by simp))).2
    have hb : b ∈ G.verts := (G.supported ((hN b).mpr (by simp))).2
    have hc : c ∈ G.verts := (G.supported ((hN c).mpr (by simp))).2
    have hab' : e.toFun a ≠ e.toFun b := fun h => hab (e.toFun_inj ha hb h)
    have hbc' : e.toFun b ≠ e.toFun c := fun h => hbc (e.toFun_inj hb hc h)
    have hca' : e.toFun c ≠ e.toFun a := fun h => hca (e.toFun_inj hc ha h)
    have hN' : (petersenGraph m).HasExactNeighbors (e.toFun v) [e.toFun a, e.toFun b, e.toFun c] :=
      e.map_hasExactNeighbors hv hN
    have e1 := e.transportDeleteVertexAndConnect v [a, b, c] hv hN
    rcases petersenGraph_wyeDelta_closed m (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c)
        (e.map_mem hv) hab' hbc' hca' hN' with ⟨m', ⟨e2⟩⟩
    exact ⟨m', ⟨e1.trans e2⟩⟩
  | deltaWye _ v a b c hv ha hb hc hab hbc hca hverts hadj =>
    have hw : petersenOrder m ∉ (petersenGraph m).verts := by simp [petersenGraph]
    have e1 := e.transportDeltaWye (petersenOrder m) hv ha hb hc hverts hadj hw
    rcases petersenGraph_deltaWye_closed m (e.toFun a) (e.toFun b) (e.toFun c)
        (e.map_mem ha) (e.map_mem hb) (e.map_mem hc)
        ((e.map_adj ha hb).mp hab) ((e.map_adj hb hc).mp hbc) ((e.map_adj hc ha).mp hca) with
      ⟨m', ⟨e2⟩⟩
    exact ⟨m', ⟨e1.trans e2⟩⟩

/-- Every graph reachable from a Petersen family member remains in the Petersen family. -/
theorem inPetersenFamily_reachable {V : Type u} [DecidableEq V] {G G' : ActiveGraph V}
    (hG : InPetersenFamily G) (hreach : YDeltaReachable G G') : InPetersenFamily G' := by
  induction hreach with
  | refl => exact hG
  | head hstep _ ih => exact ih (inPetersenFamily_closed hG hstep)

/-- No graph in the Petersen family is the empty graph (every member has ≥ 6 vertices). -/
theorem inPetersenFamily_ne_empty {V : Type u} [DecidableEq V] {G : ActiveGraph V}
    (hG : InPetersenFamily G) : G ≠ ActiveGraph.empty := by
  intro heq
  subst heq
  rcases hG with ⟨m, ⟨e⟩⟩
  have h0 : 0 ∈ (petersenGraph m).verts := by
    cases m <;> decide
  have : e.invFun 0 ∈ (ActiveGraph.empty : ActiveGraph V).verts := e.inv_mem h0
  cases this

/-- **Petersen Family Non-Reducibility Theorem**: No graph in the Petersen family is
Y-Δ-Y-reducible. -/
theorem inPetersenFamily_not_reducible {V : Type u} [DecidableEq V] {G : ActiveGraph V}
    (hG : InPetersenFamily G) : ¬ IsYDeltaReducible G := by
  intro hred
  exact inPetersenFamily_ne_empty (inPetersenFamily_reachable hG hred) rfl

/-- $K_6$ (`petersenGraph .k6`) is not Y-Δ-Y-reducible. -/
theorem k6_not_reducible : ¬ IsYDeltaReducible (petersenGraph .k6) :=
  inPetersenFamily_not_reducible ⟨.k6, ⟨GraphIso.refl _⟩⟩

/-- The Petersen graph (`petersenGraph .petersen`) is not Y-Δ-Y-reducible. -/
theorem petersen_not_reducible : ¬ IsYDeltaReducible (petersenGraph .petersen) :=
  inPetersenFamily_not_reducible ⟨.petersen, ⟨GraphIso.refl _⟩⟩

/-- The complete graph $K_6$ constructed via `ActiveGraph.completeGraph` is not Y-Δ-Y-reducible. -/
theorem completeGraph_six_not_reducible :
    ¬ IsYDeltaReducible (completeGraph [0, 1, 2, 3, 4, 5] (by decide)) := by
  refine inPetersenFamily_not_reducible ⟨.k6, ⟨?_⟩⟩
  exact
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mem := by decide
      inv_mem := by decide
      map_adj := by
        have h : ∀ u ∈ [0, 1, 2, 3, 4, 5], ∀ v ∈ [0, 1, 2, 3, 4, 5],
            (u ≠ v ∧ u ∈ [0, 1, 2, 3, 4, 5] ∧ v ∈ [0, 1, 2, 3, 4, 5]) ↔
              petersenAdj .k6 u v = true := by decide
        intro u v hu hv
        exact h u hu v hv }

end ReduceIt
