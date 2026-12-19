/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.PetersenFamily

/-!
# Graph Minors & Truemper's Minor-Closure Theorem for Y-Δ / Δ-Y Reducibility

This file defines atomic graph minor operations on `ActiveGraph V` (`iso`, `delVertex`,
`delEdge`, `contractEdge`), the minor relation `IsMinor H G`, and proves **Truemper's
Minor-Closure Theorem**:

> If $H$ is a minor of $G$ and $G$ is Y-Δ-Y-reducible, then $H$ is Y-Δ-Y-reducible.

Combined with `ReduceIt.PetersenFamily`, this immediately yields the full obstruction theorem:

> Any graph containing $K_6$, the Petersen graph, or any other member of the 7-graph
> Petersen family as a minor is **not** Y-Δ-Y-reducible.
-/

set_option autoImplicit false

universe u

namespace ReduceIt

open ActiveGraph

/-! ### Helper Lemmas for `List.erase` and `Nodup` -/

private theorem ne_of_mem_erase_of_nodup {V : Type u} [DecidableEq V] :
    ∀ {l : List V}, l.Nodup → ∀ {x v : V}, x ∈ l.erase v → x ≠ v
  | [], _, _, _, h => by cases h
  | a :: t, hnd, x, v, h => by
    have h1 := List.nodup_cons.mp hnd
    by_cases hav : a = v
    · subst hav
      simp only [List.erase_cons_head] at h
      intro heq; subst heq; exact h1.1 h
    · have hbeq : ¬ (a == v) = true := by simp [hav]
      simp only [List.erase_cons_tail hbeq] at h
      cases List.mem_cons.mp h with
      | inl hx => subst hx; exact hav
      | inr hx => exact ne_of_mem_erase_of_nodup h1.2 hx

private theorem mem_erase_iff_of_nodup {V : Type u} [DecidableEq V]
    {l : List V} (hnd : l.Nodup) {x v : V} :
    x ∈ l.erase v ↔ x ≠ v ∧ x ∈ l := by
  constructor
  · intro h; exact ⟨ne_of_mem_erase_of_nodup hnd h, List.mem_of_mem_erase h⟩
  · intro ⟨hne, hx⟩; exact (List.mem_erase_of_ne hne).mpr hx

/-! ### Auxiliary Minor Operations on `ActiveGraph V` -/

namespace ActiveGraph

variable {V : Type u}

/-- Delete the undirected edge `{a, b}` from `G` (leaving vertices unchanged). -/
def deleteEdge (G : ActiveGraph V) (a b : V) : ActiveGraph V where
  verts := G.verts
  nodup := G.nodup
  adj x y := G.adj x y ∧ ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a))
  symm h := ⟨G.symm h.1, fun h' => h.2 (by rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)⟩
  loopless x h := G.loopless x h.1
  supported h := G.supported h.1

/-- Delete a list of undirected edges from `G`. -/
def deleteEdges (G : ActiveGraph V) : List (V × V) → ActiveGraph V
  | [] => G
  | (a, b) :: rest => (G.deleteEdge a b).deleteEdges rest

theorem deleteEdges_verts (G : ActiveGraph V) (es : List (V × V)) :
    (G.deleteEdges es).verts = G.verts := by
  induction es generalizing G with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    exact ih (G.deleteEdge a b)

theorem deleteEdges_adj (G : ActiveGraph V) (es : List (V × V)) (x y : V) :
    (G.deleteEdges es).adj x y ↔
      G.adj x y ∧ ∀ p ∈ es, ¬((x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1)) := by
  induction es generalizing G with
  | nil => simp [deleteEdges]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rw [deleteEdges, ih (G.deleteEdge a b)]
    dsimp only [deleteEdge]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨⟨hG, hne⟩, hrest⟩
      refine ⟨hG, fun q hq => ?_⟩
      rcases hq with rfl | hq
      · exact hne
      · exact hrest q hq
    · rintro ⟨hG, hall⟩
      exact ⟨⟨hG, hall (a, b) (Or.inl rfl)⟩, fun q hq => hall q (Or.inr hq)⟩

variable [DecidableEq V]

/-- Contract the edge `{a, b}` in `G`, deleting `b` and connecting `a` to all neighbors of `b`
distinct from `a`. -/
def contractEdge (G : ActiveGraph V) (a b : V) (ha : a ∈ G.verts) (hab : a ≠ b) :
    ActiveGraph V where
  verts := G.verts.erase b
  nodup := G.nodup.erase b
  adj x y :=
    x ≠ b ∧ y ≠ b ∧ x ≠ y ∧
      (G.adj x y ∨ (x = a ∧ G.adj b y) ∨ (y = a ∧ G.adj b x))
  symm := fun ⟨hxb, hyb, hxy, h⟩ =>
    ⟨hyb, hxb, hxy.symm, by
      rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · exact Or.inl (G.symm h1)
      · exact Or.inr (Or.inr ⟨rfl, h2⟩)
      · exact Or.inr (Or.inl ⟨rfl, h3⟩)⟩
  loopless _ := fun ⟨_, _, hne, _⟩ => hne rfl
  supported := fun ⟨hxb, hyb, _, h⟩ => by
    have ha' : a ∈ G.verts.erase b := (List.mem_erase_of_ne hab).mpr ha
    rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
    · have ⟨hx, hy⟩ := G.supported h1
      exact ⟨(List.mem_erase_of_ne hxb).mpr hx, (List.mem_erase_of_ne hyb).mpr hy⟩
    · exact ⟨ha', (List.mem_erase_of_ne hyb).mpr (G.supported h2).2⟩
    · exact ⟨(List.mem_erase_of_ne hxb).mpr (G.supported h3).2, ha'⟩

end ActiveGraph

/-! ### Graph Isomorphism Transport Helpers -/

namespace GraphIso

variable {V : Type u} [DecidableEq V]

/-- Construct an identity isomorphism between two active graphs with the same vertex set
and identical adjacency on active vertices. -/
def ofSameVerts {G H : ActiveGraph V}
    (hverts : ∀ x, x ∈ G.verts ↔ x ∈ H.verts)
    (hadj : ∀ {x y}, x ∈ G.verts → y ∈ G.verts → (G.adj x y ↔ H.adj x y)) :
    GraphIso G H where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mem hx := (hverts _).mp hx
  inv_mem hx := (hverts _).mpr hx
  map_adj hx hy := hadj hx hy

/-- Transport `deleteVertex` across a graph isomorphism. -/
def transportDeleteVertex {G H : ActiveGraph V} (e : GraphIso G H)
    (v : V) (hv : v ∈ G.verts) :
    GraphIso (G.deleteVertex v) (H.deleteVertex (e.toFun v)) where
  toFun := e.toFun
  invFun := e.invFun
  left_inv hu := e.left_inv (List.mem_of_mem_erase hu)
  right_inv hw := e.right_inv (List.mem_of_mem_erase hw)
  map_mem {u} hu := by
    have huG : u ∈ G.verts := List.mem_of_mem_erase hu
    have hne : u ≠ v := ne_of_mem_erase_of_nodup G.nodup hu
    have hne' : e.toFun u ≠ e.toFun v := fun h => hne (e.toFun_inj huG hv h)
    exact (List.mem_erase_of_ne hne').mpr (e.map_mem huG)
  inv_mem {w} hw := by
    have hwH : w ∈ H.verts := List.mem_of_mem_erase hw
    have hne : w ≠ e.toFun v := ne_of_mem_erase_of_nodup H.nodup hw
    have hne' : e.invFun w ≠ v := fun h => hne (by rw [← h, e.right_inv hwH])
    exact (List.mem_erase_of_ne hne').mpr (e.inv_mem hwH)
  map_adj {x y} hx hy := by
    have hxG : x ∈ G.verts := List.mem_of_mem_erase hx
    have hyG : y ∈ G.verts := List.mem_of_mem_erase hy
    have hxv : x ≠ v := ne_of_mem_erase_of_nodup G.nodup hx
    have hyv : y ≠ v := ne_of_mem_erase_of_nodup G.nodup hy
    have hxv' : e.toFun x ≠ e.toFun v := fun h => hxv (e.toFun_inj hxG hv h)
    have hyv' : e.toFun y ≠ e.toFun v := fun h => hyv (e.toFun_inj hyG hv h)
    dsimp only [deleteVertex]
    constructor
    · intro ⟨_, _, h⟩; exact ⟨hxv', hyv', (e.map_adj hxG hyG).mp h⟩
    · intro ⟨_, _, h⟩; exact ⟨hxv, hyv, (e.map_adj hxG hyG).mpr h⟩

/-- Any `YDeltaStep` transports across a `GraphIso` (given a fresh vertex supply for `deltaWye`). -/
theorem transportYDeltaStep {G G' H : ActiveGraph V}
    (hfresh : ∀ l : List V, ∃ w, w ∉ l)
    (e : GraphIso G H) (hstep : YDeltaStep G G') :
    ∃ H', YDeltaStep H H' ∧ Nonempty (GraphIso G' H') := by
  cases hstep with
  | isolated v hv hN =>
    exact ⟨H.deleteVertex (e.toFun v),
      YDeltaStep.isolated H (e.toFun v) (e.map_mem hv) (e.map_hasExactNeighbors hv hN),
      ⟨e.transportDeleteVertex v hv⟩⟩
  | deadEnd v a hv hN =>
    exact ⟨H.deleteVertex (e.toFun v),
      YDeltaStep.deadEnd H (e.toFun v) (e.toFun a) (e.map_mem hv) (e.map_hasExactNeighbors hv hN),
      ⟨e.transportDeleteVertex v hv⟩⟩
  | series v a b hv hab hN =>
    have ha : a ∈ G.verts := (G.supported ((hN a).mpr (by simp))).2
    have hb : b ∈ G.verts := (G.supported ((hN b).mpr (by simp))).2
    have hab' : e.toFun a ≠ e.toFun b := fun h => hab (e.toFun_inj ha hb h)
    exact ⟨_,
      YDeltaStep.series H (e.toFun v) (e.toFun a) (e.toFun b) (e.map_mem hv) hab'
        (e.map_hasExactNeighbors hv hN),
      ⟨e.transportDeleteVertexAndConnect v [a, b] hv hN⟩⟩
  | wyeDelta v a b c hv hab hbc hca hN =>
    have ha : a ∈ G.verts := (G.supported ((hN a).mpr (by simp))).2
    have hb : b ∈ G.verts := (G.supported ((hN b).mpr (by simp))).2
    have hc : c ∈ G.verts := (G.supported ((hN c).mpr (by simp))).2
    have hab' : e.toFun a ≠ e.toFun b := fun h => hab (e.toFun_inj ha hb h)
    have hbc' : e.toFun b ≠ e.toFun c := fun h => hbc (e.toFun_inj hb hc h)
    have hca' : e.toFun c ≠ e.toFun a := fun h => hca (e.toFun_inj hc ha h)
    exact ⟨_,
      YDeltaStep.wyeDelta H (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c) (e.map_mem hv)
        hab' hbc' hca' (e.map_hasExactNeighbors hv hN),
      ⟨e.transportDeleteVertexAndConnect v [a, b, c] hv hN⟩⟩
  | deltaWye _ v a b c hv ha hb hc hab hbc hca hverts hadj =>
    rcases hfresh H.verts with ⟨w, hw⟩
    let H' := GraphIso.deltaWyeGraph H w (e.toFun a) (e.toFun b) (e.toFun c)
      hw (e.map_mem ha) (e.map_mem hb) (e.map_mem hc)
    refine ⟨H', ?_, ⟨e.transportDeltaWye w hv ha hb hc hverts hadj hw⟩⟩
    exact YDeltaStep.deltaWye H H' w (e.toFun a) (e.toFun b) (e.toFun c) hw
      (e.map_mem ha) (e.map_mem hb) (e.map_mem hc)
      ((e.map_adj ha hb).mp hab) ((e.map_adj hb hc).mp hbc) ((e.map_adj hc ha).mp hca)
      rfl (fun _ _ => Iff.rfl)

end GraphIso

/-! ### Graph Minor Relation -/

/-- One atomic minor step from `G` to `H`: graph isomorphism, vertex deletion, edge deletion,
or edge contraction. -/
inductive MinorStep {V : Type u} [DecidableEq V] : ActiveGraph V → ActiveGraph V → Prop where
  /-- Relabeling / graph isomorphism. -/
  | iso {G H : ActiveGraph V} (e : GraphIso G H) : MinorStep G H
  /-- Delete an active vertex `u`. -/
  | delVertex (G : ActiveGraph V) (u : V) (hu : u ∈ G.verts) : MinorStep G (G.deleteVertex u)
  /-- Delete an undirected edge `{p, q}`. -/
  | delEdge (G : ActiveGraph V) (p q : V) : MinorStep G (G.deleteEdge p q)
  /-- Contract an edge `{p, q}`, merging `q` into `p`. -/
  | contractEdge (G : ActiveGraph V) (p q : V) (hp : p ∈ G.verts) (hpq : p ≠ q)
      (hadj : G.adj p q) : MinorStep G (G.contractEdge p q hp hpq)

/-- `IsMinor H G` means `H` is a graph minor of `G` (reachable from `G` via atomic minor steps). -/
abbrev IsMinor {V : Type u} [DecidableEq V] (H G : ActiveGraph V) : Prop :=
  ReflTransGen MinorStep G H

private theorem isMinor_of_iso {V : Type u} [DecidableEq V] {G H : ActiveGraph V}
    (e : GraphIso G H) : IsMinor H G :=
  ReflTransGen.single (MinorStep.iso e)

private theorem isMinor_deleteEdges {V : Type u} [DecidableEq V]
    (G : ActiveGraph V) (es : List (V × V)) : IsMinor (G.deleteEdges es) G := by
  induction es generalizing G with
  | nil => exact .refl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    exact ReflTransGen.head (MinorStep.delEdge G a b) (ih (G.deleteEdge a b))

/-- If `H` is a spanning subgraph of `G` whose missing edges are all listed in `es`, then
`IsMinor H G`. -/
private theorem isMinor_of_subgraph_diff {V : Type u} [DecidableEq V]
    {G H : ActiveGraph V} (es : List (V × V))
    (hverts : ∀ x, x ∈ H.verts ↔ x ∈ G.verts)
    (hsub : ∀ {x y}, H.adj x y → G.adj x y)
    (hdiff : ∀ {x y}, G.adj x y → ¬ H.adj x y →
      ∃ p ∈ es, (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1)) :
    IsMinor H G := by
  classical
  let es' := es.filter (fun p => !decide (H.adj p.1 p.2))
  refine (isMinor_deleteEdges G es').trans (isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_))
  · intro x
    rw [deleteEdges_verts]
    exact (hverts x).symm
  · intro x y _ _
    rw [deleteEdges_adj]
    constructor
    · intro ⟨hG, hall⟩
      by_cases hH : H.adj x y
      · exact hH
      · rcases hdiff hG hH with ⟨p, hpes, hor⟩
        have hp' : p ∈ es' := by
          simp only [es', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
          refine ⟨hpes, fun hpH => hH ?_⟩
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hpH
          · exact H.symm hpH
        exact False.elim (hall p hp' hor)
    · intro hH
      refine ⟨hsub hH, fun p hp' hor => ?_⟩
      simp only [es', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hp'
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp'.2 hH
      · exact hp'.2 (H.symm hH)

/-! ### Step-by-Step Commutation: `MinorStep` × `YDeltaStep` -/

section Commutation

variable {V : Type u} [DecidableEq V]

/-- Case 1: Vertex deletion commutes with `YDeltaStep` in 0 or 1 step. -/
private theorem delVertex_ydeltaStep_commute
    {G G' : ActiveGraph V} (u : V) (hu : u ∈ G.verts) (hstep : YDeltaStep G G') :
    ∃ H', (G.deleteVertex u = H' ∨ YDeltaStep (G.deleteVertex u) H') ∧ IsMinor H' G' := by
  let H := G.deleteVertex u
  cases hstep with
  | isolated v hv hN =>
    by_cases huv : u = v
    · subst huv; exact ⟨H, Or.inl rfl, .refl⟩
    · have hvH : v ∈ H.verts := (List.mem_erase_of_ne (Ne.symm huv)).mpr hv
      have hNH : H.HasExactNeighbors v [] := by
        intro x
        simp only [H, deleteVertex, List.not_mem_nil, iff_false]
        intro ⟨_, _, hadj⟩
        exact ((hN x).mp hadj) |> List.not_mem_nil
      refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.isolated H v hvH hNH), ?_⟩
      refine ReflTransGen.head (MinorStep.delVertex (G.deleteVertex v) u
        ((List.mem_erase_of_ne huv).mpr hu)) ?_
      refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
      · intro x
        simp only [H, deleteVertex, mem_erase_iff_of_nodup G.nodup,
          mem_erase_iff_of_nodup (G.nodup.erase u), mem_erase_iff_of_nodup (G.nodup.erase v)]
        grind
      · intro x y _ _; simp only [H, deleteVertex]; grind
  | deadEnd v a hv hN =>
    by_cases huv : u = v
    · subst huv; exact ⟨H, Or.inl rfl, .refl⟩
    · have hvH : v ∈ H.verts := (List.mem_erase_of_ne (Ne.symm huv)).mpr hv
      by_cases hua : u = a
      · subst hua
        have hNH : H.HasExactNeighbors v [] := by
          intro x
          simp only [H, deleteVertex, List.not_mem_nil, iff_false]
          intro ⟨_, hxu, hadj⟩
          have := (hN x).mp hadj
          simp only [List.mem_singleton] at this
          exact hxu this
        refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.isolated H v hvH hNH), ?_⟩
        refine ReflTransGen.head (MinorStep.delVertex (G.deleteVertex v) u
          ((List.mem_erase_of_ne huv).mpr hu)) ?_
        refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
        · intro x
          simp only [H, deleteVertex, mem_erase_iff_of_nodup G.nodup,
            mem_erase_iff_of_nodup (G.nodup.erase u), mem_erase_iff_of_nodup (G.nodup.erase v)]
          grind
        · intro x y _ _; simp only [H, deleteVertex]; grind
      · have hNH : H.HasExactNeighbors v [a] := by
          intro x
          simp only [H, deleteVertex, List.mem_singleton]
          constructor
          · intro ⟨_, _, hadj⟩
            have := (hN x).mp hadj
            simp only [List.mem_singleton] at this
            exact this
          · rintro rfl
            exact ⟨Ne.symm huv, Ne.symm hua, (hN x).mpr (by simp)⟩
        refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.deadEnd H v a hvH hNH), ?_⟩
        refine ReflTransGen.head (MinorStep.delVertex (G.deleteVertex v) u
          ((List.mem_erase_of_ne huv).mpr hu)) ?_
        refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
        · intro x
          simp only [H, deleteVertex, mem_erase_iff_of_nodup G.nodup,
            mem_erase_iff_of_nodup (G.nodup.erase u), mem_erase_iff_of_nodup (G.nodup.erase v)]
          grind
        · intro x y _ _; simp only [H, deleteVertex]; grind
  | series v a b hv hab hN =>
    by_cases huv : u = v
    · subst huv
      refine ⟨H, Or.inl rfl, isMinor_of_subgraph_diff [(a, b)] (fun _ => Iff.rfl)
        (fun h => Or.inl h) ?_⟩
      intro x y hG' hnotH
      rcases hG' with h | ⟨hne, hxS, hyS⟩
      · exact False.elim (hnotH h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxS hyS
        refine ⟨(a, b), by simp, ?_⟩
        grind
    · have hvH : v ∈ H.verts := (List.mem_erase_of_ne (Ne.symm huv)).mpr hv
      by_cases hua : u = a
      · subst hua
        have hNH : H.HasExactNeighbors v [b] := by
          intro x
          simp only [H, deleteVertex, List.mem_singleton]
          constructor
          · intro ⟨_, hxu, hadj⟩
            have := (hN x).mp hadj
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with rfl | rfl
            · exact False.elim (hxu rfl)
            · rfl
          · rintro rfl
            exact ⟨Ne.symm huv, hab.symm, (hN x).mpr (by simp)⟩
        refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.deadEnd H v b hvH hNH), ?_⟩
        refine ReflTransGen.head (MinorStep.delVertex _ u ((List.mem_erase_of_ne huv).mpr hu)) ?_
        refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
        · intro x
          simp only [H, deleteVertex, deleteVertexAndConnect, mem_erase_iff_of_nodup G.nodup,
            mem_erase_iff_of_nodup (G.nodup.erase u), mem_erase_iff_of_nodup (G.nodup.erase v)]
          grind
        · intro x y _ _
          simp only [H, deleteVertex, deleteVertexAndConnect, List.mem_cons, List.not_mem_nil,
            or_false]
          grind
      · by_cases hub : u = b
        · subst hub
          have hNH : H.HasExactNeighbors v [a] := by
            intro x
            simp only [H, deleteVertex, List.mem_singleton]
            constructor
            · intro ⟨_, hxu, hadj⟩
              have := (hN x).mp hadj
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with rfl | rfl
              · rfl
              · exact False.elim (hxu rfl)
            · rintro rfl
              exact ⟨Ne.symm huv, hab, (hN x).mpr (by simp)⟩
          refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.deadEnd H v a hvH hNH), ?_⟩
          refine ReflTransGen.head (MinorStep.delVertex _ u ((List.mem_erase_of_ne huv).mpr hu)) ?_
          refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
          · intro x
            simp only [H, deleteVertex, deleteVertexAndConnect, mem_erase_iff_of_nodup G.nodup,
              mem_erase_iff_of_nodup (G.nodup.erase u), mem_erase_iff_of_nodup (G.nodup.erase v)]
            grind
          · intro x y _ _
            simp only [H, deleteVertex, deleteVertexAndConnect, List.mem_cons, List.not_mem_nil,
              or_false]
            grind
        · have hNH : H.HasExactNeighbors v [a, b] := by
            intro x
            simp only [H, deleteVertex, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · intro ⟨_, _, hadj⟩
              have := (hN x).mp hadj
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              exact this
            · rintro (rfl | rfl)
              · exact ⟨Ne.symm huv, Ne.symm hua, (hN x).mpr (by simp)⟩
              · exact ⟨Ne.symm huv, Ne.symm hub, (hN x).mpr (by simp)⟩
          refine ⟨_, Or.inr (YDeltaStep.series H v a b hvH hab hNH), ?_⟩
          refine ReflTransGen.head (MinorStep.delVertex _ u ((List.mem_erase_of_ne huv).mpr hu)) ?_
          refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
          · intro x
            simp only [H, deleteVertex, deleteVertexAndConnect, mem_erase_iff_of_nodup G.nodup,
              mem_erase_iff_of_nodup (G.nodup.erase u), mem_erase_iff_of_nodup (G.nodup.erase v)]
            grind
          · intro x y _ _
            simp only [H, deleteVertex, deleteVertexAndConnect, List.mem_cons, List.not_mem_nil,
              or_false]
            grind
  | wyeDelta v a b c hv hab hbc hca hN =>
    by_cases huv : u = v
    · subst huv
      refine ⟨H, Or.inl rfl, isMinor_of_subgraph_diff [(a, b), (b, c), (c, a)] (fun _ => Iff.rfl)
        (fun h => Or.inl h) ?_⟩
      intro x y hG' hnotH
      rcases hG' with h | ⟨hne, hxS, hyS⟩
      · exact False.elim (hnotH h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxS hyS
        rcases hxS with hx | hx | hx <;> rcases hyS with hy | hy | hy
        · exact False.elim (hne (hx.trans hy.symm))
        · exact ⟨(a, b), by simp, Or.inl ⟨hx, hy⟩⟩
        · exact ⟨(c, a), by simp, Or.inr ⟨hx, hy⟩⟩
        · exact ⟨(a, b), by simp, Or.inr ⟨hx, hy⟩⟩
        · exact False.elim (hne (hx.trans hy.symm))
        · exact ⟨(b, c), by simp, Or.inl ⟨hx, hy⟩⟩
        · exact ⟨(c, a), by simp, Or.inl ⟨hx, hy⟩⟩
        · exact ⟨(b, c), by simp, Or.inr ⟨hx, hy⟩⟩
        · exact False.elim (hne (hx.trans hy.symm))
    · have hvH : v ∈ H.verts := (List.mem_erase_of_ne (Ne.symm huv)).mpr hv
      by_cases hua : u = a
      · subst hua
        have hNH : H.HasExactNeighbors v [b, c] := by
          intro x
          simp only [H, deleteVertex, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · intro ⟨_, hxu, hadj⟩
            have := (hN x).mp hadj
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            grind
          · rintro (rfl | rfl)
            · exact ⟨Ne.symm huv, hab.symm, (hN x).mpr (by simp)⟩
            · exact ⟨Ne.symm huv, hca, (hN x).mpr (by simp)⟩
        refine ⟨_, Or.inr (YDeltaStep.series H v b c hvH hbc hNH), ?_⟩
        refine ReflTransGen.head (MinorStep.delVertex _ u ((List.mem_erase_of_ne huv).mpr hu)) ?_
        refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
        · intro x
          simp only [H, deleteVertex, deleteVertexAndConnect, mem_erase_iff_of_nodup G.nodup,
            mem_erase_iff_of_nodup (G.nodup.erase u), mem_erase_iff_of_nodup (G.nodup.erase v)]
          grind
        · intro x y _ _
          simp only [H, deleteVertex, deleteVertexAndConnect, List.mem_cons, List.not_mem_nil,
            or_false]
          grind
      · by_cases hub : u = b
        · subst hub
          have hNH : H.HasExactNeighbors v [a, c] := by
            intro x
            simp only [H, deleteVertex, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · intro ⟨_, hxu, hadj⟩
              have := (hN x).mp hadj
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              grind
            · rintro (rfl | rfl)
              · exact ⟨Ne.symm huv, hab, (hN x).mpr (by simp)⟩
              · exact ⟨Ne.symm huv, hbc.symm, (hN x).mpr (by simp)⟩
          refine ⟨_, Or.inr (YDeltaStep.series H v a c hvH hca.symm hNH), ?_⟩
          refine ReflTransGen.head (MinorStep.delVertex _ u ((List.mem_erase_of_ne huv).mpr hu)) ?_
          refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
          · intro x
            simp only [H, deleteVertex, deleteVertexAndConnect, mem_erase_iff_of_nodup G.nodup,
              mem_erase_iff_of_nodup (G.nodup.erase u), mem_erase_iff_of_nodup (G.nodup.erase v)]
            grind
          · intro x y _ _
            simp only [H, deleteVertex, deleteVertexAndConnect, List.mem_cons, List.not_mem_nil,
              or_false]
            grind
        · by_cases huc : u = c
          · subst huc
            have hNH : H.HasExactNeighbors v [a, b] := by
              intro x
              simp only [H, deleteVertex, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · intro ⟨_, hxu, hadj⟩
                have := (hN x).mp hadj
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                grind
              · rintro (rfl | rfl)
                · exact ⟨Ne.symm huv, hca.symm, (hN x).mpr (by simp)⟩
                · exact ⟨Ne.symm huv, hbc, (hN x).mpr (by simp)⟩
            refine ⟨_, Or.inr (YDeltaStep.series H v a b hvH hab hNH), ?_⟩
            refine ReflTransGen.head (MinorStep.delVertex _ u ((List.mem_erase_of_ne huv).mpr hu)) ?_
            refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
            · intro x
              simp only [H, deleteVertex, deleteVertexAndConnect, mem_erase_iff_of_nodup G.nodup,
                mem_erase_iff_of_nodup (G.nodup.erase u), mem_erase_iff_of_nodup (G.nodup.erase v)]
              grind
            · intro x y _ _
              simp only [H, deleteVertex, deleteVertexAndConnect, List.mem_cons, List.not_mem_nil,
                or_false]
              grind
          · have hNH : H.HasExactNeighbors v [a, b, c] := by
              intro x
              simp only [H, deleteVertex, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · intro ⟨_, _, hadj⟩
                have := (hN x).mp hadj
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                exact this
              · rintro (rfl | rfl | rfl)
                · exact ⟨Ne.symm huv, Ne.symm hua, (hN x).mpr (by simp)⟩
                · exact ⟨Ne.symm huv, Ne.symm hub, (hN x).mpr (by simp)⟩
                · exact ⟨Ne.symm huv, Ne.symm huc, (hN x).mpr (by simp)⟩
            refine ⟨_, Or.inr (YDeltaStep.wyeDelta H v a b c hvH hab hbc hca hNH), ?_⟩
            refine ReflTransGen.head (MinorStep.delVertex _ u ((List.mem_erase_of_ne huv).mpr hu)) ?_
            refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
            · intro x
              simp only [H, deleteVertex, deleteVertexAndConnect, mem_erase_iff_of_nodup G.nodup,
                mem_erase_iff_of_nodup (G.nodup.erase u), mem_erase_iff_of_nodup (G.nodup.erase v)]
              grind
            · intro x y _ _
              simp only [H, deleteVertex, deleteVertexAndConnect, List.mem_cons, List.not_mem_nil,
                or_false]
              grind
  | deltaWye _ v a b c hv ha hb hc hab hbc hca hverts hadj =>
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    have hvu : v ∉ H.verts := fun h => hv (List.mem_of_mem_erase h)
    have huG' : u ∈ G'.verts := by rw [hverts]; exact List.mem_cons_of_mem v hu
    by_cases hutri : u ∈ [a, b, c]
    · have hex : ∃ b0 c0, b0 ∈ G.verts ∧ c0 ∈ G.verts ∧ b0 ≠ u ∧ c0 ≠ u ∧ b0 ≠ c0 ∧
          (∀ x, x ∈ [a, b, c] ↔ x = u ∨ x = b0 ∨ x = c0) ∧ G.adj b0 c0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hutri
        have hab_ne : a ≠ b := fun h => G.loopless a (h ▸ hab)
        have hbc_ne : b ≠ c := fun h => G.loopless b (h ▸ hbc)
        have hca_ne : c ≠ a := fun h => G.loopless c (h ▸ hca)
        rcases hutri with rfl | rfl | rfl
        · exact ⟨b, c, hb, hc, hab_ne.symm, hca_ne, hbc_ne, by intro x; simp [or_comm], hbc⟩
        · exact ⟨a, c, ha, hc, hab_ne, hbc_ne.symm, hca_ne.symm, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind, G.symm hca⟩
        · exact ⟨a, b, ha, hb, hca_ne.symm, hbc_ne, hab_ne, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind, hab⟩
      rcases hex with ⟨b0, c0, hb0, hc0, hb0u, hc0u, hb0c0, htri_eq, hb0c0_adj⟩
      have hb0_ne_v : b0 ≠ v := fun h => hv (h ▸ hb0)
      have hb0_mem : b0 ∈ (G'.deleteVertex u).verts := by
        dsimp only [deleteVertex]
        rw [mem_erase_iff_of_nodup G'.nodup, hverts]
        exact ⟨hb0u, List.mem_cons_of_mem v hb0⟩
      have hadj_b0v : (G'.deleteVertex u).adj b0 v := by
        refine ⟨hb0u, Ne.symm huv, (hadj b0 v).mpr ?_⟩
        exact Or.inr (Or.inl ⟨rfl, (htri_eq b0).mpr (Or.inr (Or.inl rfl))⟩)
      refine ⟨H, Or.inl rfl, ?_⟩
      refine ReflTransGen.head (MinorStep.delVertex G' u huG') ?_
      refine ReflTransGen.head
        (MinorStep.contractEdge (G'.deleteVertex u) b0 v hb0_mem hb0_ne_v hadj_b0v) ?_
      refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
      · intro x
        dsimp only [H, contractEdge, deleteVertex]
        rw [mem_erase_iff_of_nodup (G'.nodup.erase u), mem_erase_iff_of_nodup G'.nodup,
          mem_erase_iff_of_nodup G.nodup, hverts, List.mem_cons]
        constructor
        · rintro ⟨hxv, hxu, rfl | hxG⟩
          · exact False.elim (hxv rfl)
          · exact ⟨hxu, hxG⟩
        · rintro ⟨hxu, hxG⟩
          exact ⟨fun h => hv (h ▸ hxG), hxu, Or.inr hxG⟩
      · intro x y hx hy
        dsimp only [contractEdge, deleteVertex] at hx hy
        rw [mem_erase_iff_of_nodup (G'.nodup.erase u), mem_erase_iff_of_nodup G'.nodup,
          hverts, List.mem_cons] at hx hy
        have hxv : x ≠ v := hx.1
        have hyv : y ≠ v := hy.1
        have hxu : x ≠ u := hx.2.1
        have hyu : y ≠ u := hy.2.1
        dsimp only [H, contractEdge, deleteVertex]
        simp only [hadj, htri_eq]
        constructor
        · rintro ⟨_, _, hxy, h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩⟩
          · rcases h1.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, _⟩
            · exact False.elim (hxv h)
            · exact False.elim (hyv h)
            · exact ⟨hxu, hyu, hG⟩
          · rcases h2.2.2 with ⟨_, hy'⟩ | ⟨h, _⟩ | ⟨hG, _⟩
            · rcases hy' with rfl | rfl | rfl
              · exact False.elim (hyu rfl)
              · exact False.elim (hxy rfl)
              · exact ⟨hxu, hyu, hb0c0_adj⟩
            · exact False.elim (hyv h)
            · exact False.elim (hv (G.supported hG).1)
          · rcases h3.2.2 with ⟨_, hx'⟩ | ⟨h, _⟩ | ⟨hG, _⟩
            · rcases hx' with rfl | rfl | rfl
              · exact False.elim (hxu rfl)
              · exact False.elim (hxy rfl)
              · exact ⟨hxu, hyu, G.symm hb0c0_adj⟩
            · exact False.elim (hxv h)
            · exact False.elim (hv (G.supported hG).1)
        · rintro ⟨_, _, hG⟩
          have hxy : x ≠ y := fun h => G.loopless x (h ▸ hG)
          refine ⟨hxv, hyv, hxy, ?_⟩
          by_cases hxb : x = b0 ∧ y = c0
          · rcases hxb with ⟨rfl, rfl⟩
            exact Or.inr (Or.inl ⟨rfl, Ne.symm huv, hyu, Or.inl ⟨trivial, Or.inr (Or.inr rfl)⟩⟩)
          · by_cases hyb : y = b0 ∧ x = c0
            · rcases hyb with ⟨rfl, rfl⟩
              exact Or.inr (Or.inr ⟨rfl, Ne.symm huv, hxu, Or.inl ⟨trivial, Or.inr (Or.inr rfl)⟩⟩)
            · refine Or.inl ⟨hxu, hyu, Or.inr (Or.inr ⟨hG, ?_⟩)⟩
              grind
    · have hua : u ≠ a := fun h => hutri (by simp [h])
      have hub : u ≠ b := fun h => hutri (by simp [h])
      have huc : u ≠ c := fun h => hutri (by simp [h])
      have haH : a ∈ H.verts := (List.mem_erase_of_ne (Ne.symm hua)).mpr ha
      have hbH : b ∈ H.verts := (List.mem_erase_of_ne (Ne.symm hub)).mpr hb
      have hcH : c ∈ H.verts := (List.mem_erase_of_ne (Ne.symm huc)).mpr hc
      have habH : H.adj a b := ⟨Ne.symm hua, Ne.symm hub, hab⟩
      have hbcH : H.adj b c := ⟨Ne.symm hub, Ne.symm huc, hbc⟩
      have hcaH : H.adj c a := ⟨Ne.symm huc, Ne.symm hua, hca⟩
      let H' := GraphIso.deltaWyeGraph H v a b c hvu haH hbH hcH
      refine ⟨H', Or.inr (YDeltaStep.deltaWye H H' v a b c hvu haH hbH hcH habH hbcH hcaH
        rfl (fun _ _ => Iff.rfl)), ?_⟩
      refine ReflTransGen.head (MinorStep.delVertex G' u huG') ?_
      refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
      · intro x
        dsimp only [H', H, GraphIso.deltaWyeGraph, deleteVertex]
        rw [mem_erase_iff_of_nodup G'.nodup, hverts, List.mem_cons, List.mem_cons,
          mem_erase_iff_of_nodup G.nodup]
        grind
      · intro x y hx hy
        dsimp only [deleteVertex] at hx hy
        rw [mem_erase_iff_of_nodup G'.nodup] at hx hy
        dsimp only [H', H, GraphIso.deltaWyeGraph, deleteVertex]
        rw [hadj]
        have hxu : x ≠ u := hx.1
        have hyu : y ≠ u := hy.1
        grind

/-- Case 2: Edge deletion commutes with `YDeltaStep` in 0 or 1 step. -/
private theorem delEdge_ydeltaStep_commute
    {G G' : ActiveGraph V} (p q : V) (hstep : YDeltaStep G G') :
    ∃ H', (G.deleteEdge p q = H' ∨ YDeltaStep (G.deleteEdge p q) H') ∧ IsMinor H' G' := by
  let H := G.deleteEdge p q
  -- Helper: if `v` is not an endpoint of `{p, q}`, `H` has the same neighborhood at `v`.
  have hsameN : ∀ {v S}, v ≠ p → v ≠ q → G.HasExactNeighbors v S → H.HasExactNeighbors v S := by
    intro v S hvp hvq hN x
    dsimp only [H, deleteEdge]
    rw [← hN x]
    grind
  cases hstep with
  | isolated v hv hN =>
    have hNH : H.HasExactNeighbors v [] := by
      intro x
      simp only [H, deleteEdge, List.not_mem_nil, iff_false]
      intro ⟨hadj, _⟩
      exact List.not_mem_nil ((hN x).mp hadj)
    refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.isolated H v hv hNH),
      isMinor_of_subgraph_diff [(p, q)] (fun _ => Iff.rfl) (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_⟩
    intro x y hG' hnotH
    refine ⟨(p, q), by simp, ?_⟩
    dsimp only [H, deleteVertex, deleteEdge] at hG' hnotH
    grind
  | deadEnd v a hv hN =>
    by_cases hhit : (v = p ∧ a = q) ∨ (v = q ∧ a = p)
    · have hNH : H.HasExactNeighbors v [] := by
        intro x
        simp only [H, deleteEdge, List.not_mem_nil, iff_false]
        intro ⟨hadj, hnot⟩
        have hx : x = a := by simpa using (hN x).mp hadj
        subst hx; exact hnot hhit
      refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.isolated H v hv hNH),
        isMinor_of_subgraph_diff [(p, q)] (fun _ => Iff.rfl) (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_⟩
      intro x y hG' hnotH
      refine ⟨(p, q), by simp, ?_⟩
      dsimp only [H, deleteVertex, deleteEdge] at hG' hnotH; grind
    · have hNH : H.HasExactNeighbors v [a] := by
        intro x
        dsimp only [H, deleteEdge]
        rw [← hN x]
        constructor
        · exact fun h => h.1
        · intro hadj
          have hx : x = a := by simpa using (hN x).mp hadj
          subst hx; exact ⟨hadj, hhit⟩
      refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.deadEnd H v a hv hNH),
        isMinor_of_subgraph_diff [(p, q)] (fun _ => Iff.rfl) (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_⟩
      intro x y hG' hnotH
      refine ⟨(p, q), by simp, ?_⟩
      dsimp only [H, deleteVertex, deleteEdge] at hG' hnotH; grind
  | series v a b hv hab hN =>
    by_cases hhitA : (v = p ∧ a = q) ∨ (v = q ∧ a = p)
    · have hNH : H.HasExactNeighbors v [b] := by
        intro x
        simp only [H, deleteEdge, List.mem_singleton]
        constructor
        · intro ⟨hadj, hnot⟩
          have hx := (hN x).mp hadj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact False.elim (hnot hhitA)
          · rfl
        · rintro rfl
          refine ⟨(hN x).mpr (by simp), ?_⟩
          grind
      refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.deadEnd H v b hv hNH),
        isMinor_of_subgraph_diff [(p, q), (a, b)] (fun _ => Iff.rfl)
          (fun h => Or.inl ⟨h.1, h.2.1, h.2.2.1⟩) ?_⟩
      intro x y hG' hnotH
      dsimp only [H, deleteVertex, deleteEdge, deleteVertexAndConnect] at hG' hnotH
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hG'
      rcases hG' with ⟨hxv, hyv, hG⟩ | ⟨hne, hxS, hyS⟩
      · refine ⟨(p, q), by simp, ?_⟩; grind
      · refine ⟨(a, b), by simp, ?_⟩; grind
    · by_cases hhitB : (v = p ∧ b = q) ∨ (v = q ∧ b = p)
      · have hNH : H.HasExactNeighbors v [a] := by
          intro x
          simp only [H, deleteEdge, List.mem_singleton]
          constructor
          · intro ⟨hadj, hnot⟩
            have hx := (hN x).mp hadj
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · rfl
            · exact False.elim (hnot hhitB)
          · rintro rfl
            refine ⟨(hN x).mpr (by simp), ?_⟩
            grind
        refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.deadEnd H v a hv hNH),
          isMinor_of_subgraph_diff [(p, q), (a, b)] (fun _ => Iff.rfl)
            (fun h => Or.inl ⟨h.1, h.2.1, h.2.2.1⟩) ?_⟩
        intro x y hG' hnotH
        dsimp only [H, deleteVertex, deleteEdge, deleteVertexAndConnect] at hG' hnotH
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hG'
        rcases hG' with ⟨hxv, hyv, hG⟩ | ⟨hne, hxS, hyS⟩
        · refine ⟨(p, q), by simp, ?_⟩; grind
        · refine ⟨(a, b), by simp, ?_⟩; grind
      · have hNH : H.HasExactNeighbors v [a, b] := by
          intro x
          dsimp only [H, deleteEdge]
          rw [← hN x]
          constructor
          · exact fun h => h.1
          · intro hadj
            have hx := (hN x).mp hadj
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact ⟨hadj, hhitA⟩
            · exact ⟨hadj, hhitB⟩
        refine ⟨_, Or.inr (YDeltaStep.series H v a b hv hab hNH),
          isMinor_of_subgraph_diff [(p, q)] (fun _ => Iff.rfl) ?_ ?_⟩
        · intro x y h
          rcases h with ⟨hxv, hyv, hG, _⟩ | h2
          · exact Or.inl ⟨hxv, hyv, hG⟩
          · exact Or.inr h2
        · intro x y hG' hnotH
          refine ⟨(p, q), by simp, ?_⟩
          dsimp only [H, deleteEdge, deleteVertexAndConnect] at hG' hnotH
          grind
  | wyeDelta v a b c hv hab hbc hca hN =>
    by_cases hhitA : (v = p ∧ a = q) ∨ (v = q ∧ a = p)
    · have hNH : H.HasExactNeighbors v [b, c] := by
        intro x
        simp only [H, deleteEdge, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · intro ⟨hadj, hnot⟩
          have hx := (hN x).mp hadj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          grind
        · rintro (rfl | rfl)
          · exact ⟨(hN x).mpr (by simp), by grind⟩
          · exact ⟨(hN x).mpr (by simp), by grind⟩
      refine ⟨_, Or.inr (YDeltaStep.series H v b c hv hbc hNH),
        isMinor_of_subgraph_diff [(p, q), (a, b), (c, a)] (fun _ => Iff.rfl) ?_ ?_⟩
      · intro x y h
        rcases h with ⟨hxv, hyv, hG, _⟩ | ⟨hne, hxS, hyS⟩
        · exact Or.inl ⟨hxv, hyv, hG⟩
        · exact Or.inr ⟨hne, List.mem_cons_of_mem a hxS, List.mem_cons_of_mem a hyS⟩
      · intro x y hG' hnotH
        dsimp only [H, deleteEdge, deleteVertexAndConnect] at hG' hnotH
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hG' hnotH
        rcases hG' with ⟨hxv, hyv, hG⟩ | ⟨hne, hxS, hyS⟩
        · refine ⟨(p, q), by simp, ?_⟩; grind
        · rcases hxS with hx | hx | hx <;> rcases hyS with hy | hy | hy
          · exact False.elim (hne (hx.trans hy.symm))
          · exact ⟨(a, b), by simp, Or.inl ⟨hx, hy⟩⟩
          · exact ⟨(c, a), by simp, Or.inr ⟨hx, hy⟩⟩
          · exact ⟨(a, b), by simp, Or.inr ⟨hx, hy⟩⟩
          · exact False.elim (hne (hx.trans hy.symm))
          · exact False.elim (hnotH (Or.inr ⟨hne, Or.inl hx, Or.inr hy⟩))
          · exact ⟨(c, a), by simp, Or.inl ⟨hx, hy⟩⟩
          · exact False.elim (hnotH (Or.inr ⟨hne, Or.inr hx, Or.inl hy⟩))
          · exact False.elim (hne (hx.trans hy.symm))
    · by_cases hhitB : (v = p ∧ b = q) ∨ (v = q ∧ b = p)
      · have hNH : H.HasExactNeighbors v [a, c] := by
          intro x
          simp only [H, deleteEdge, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · intro ⟨hadj, hnot⟩
            have hx := (hN x).mp hadj
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            grind
          · rintro (rfl | rfl)
            · exact ⟨(hN x).mpr (by simp), by grind⟩
            · exact ⟨(hN x).mpr (by simp), by grind⟩
        refine ⟨_, Or.inr (YDeltaStep.series H v a c hv hca.symm hNH),
          isMinor_of_subgraph_diff [(p, q), (a, b), (b, c)] (fun _ => Iff.rfl) ?_ ?_⟩
        · intro x y h
          rcases h with ⟨hxv, hyv, hG, _⟩ | ⟨hne, hxS, hyS⟩
          · exact Or.inl ⟨hxv, hyv, hG⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxS hyS
            exact Or.inr ⟨hne, by simp; grind, by simp; grind⟩
        · intro x y hG' hnotH
          dsimp only [H, deleteEdge, deleteVertexAndConnect] at hG' hnotH
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hG' hnotH
          rcases hG' with ⟨hxv, hyv, hG⟩ | ⟨hne, hxS, hyS⟩
          · refine ⟨(p, q), by simp, ?_⟩; grind
          · rcases hxS with hx | hx | hx <;> rcases hyS with hy | hy | hy
            · exact False.elim (hne (hx.trans hy.symm))
            · exact ⟨(a, b), by simp, Or.inl ⟨hx, hy⟩⟩
            · exact False.elim (hnotH (Or.inr ⟨hne, Or.inl hx, Or.inr hy⟩))
            · exact ⟨(a, b), by simp, Or.inr ⟨hx, hy⟩⟩
            · exact False.elim (hne (hx.trans hy.symm))
            · exact ⟨(b, c), by simp, Or.inl ⟨hx, hy⟩⟩
            · exact False.elim (hnotH (Or.inr ⟨hne, Or.inr hx, Or.inl hy⟩))
            · exact ⟨(b, c), by simp, Or.inr ⟨hx, hy⟩⟩
            · exact False.elim (hne (hx.trans hy.symm))
      · by_cases hhitC : (v = p ∧ c = q) ∨ (v = q ∧ c = p)
        · have hNH : H.HasExactNeighbors v [a, b] := by
            intro x
            simp only [H, deleteEdge, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · intro ⟨hadj, hnot⟩
              have hx := (hN x).mp hadj
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              grind
            · rintro (rfl | rfl)
              · exact ⟨(hN x).mpr (by simp), by grind⟩
              · exact ⟨(hN x).mpr (by simp), by grind⟩
          refine ⟨_, Or.inr (YDeltaStep.series H v a b hv hab hNH),
            isMinor_of_subgraph_diff [(p, q), (b, c), (c, a)] (fun _ => Iff.rfl) ?_ ?_⟩
          · intro x y h
            rcases h with ⟨hxv, hyv, hG, _⟩ | ⟨hne, hxS, hyS⟩
            · exact Or.inl ⟨hxv, hyv, hG⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxS hyS
              exact Or.inr ⟨hne, by simp; grind, by simp; grind⟩
          · intro x y hG' hnotH
            dsimp only [H, deleteEdge, deleteVertexAndConnect] at hG' hnotH
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hG' hnotH
            rcases hG' with ⟨hxv, hyv, hG⟩ | ⟨hne, hxS, hyS⟩
            · refine ⟨(p, q), by simp, ?_⟩; grind
            · rcases hxS with hx | hx | hx <;> rcases hyS with hy | hy | hy
              · exact False.elim (hne (hx.trans hy.symm))
              · exact False.elim (hnotH (Or.inr ⟨hne, Or.inl hx, Or.inr hy⟩))
              · exact ⟨(c, a), by simp, Or.inr ⟨hx, hy⟩⟩
              · exact False.elim (hnotH (Or.inr ⟨hne, Or.inr hx, Or.inl hy⟩))
              · exact False.elim (hne (hx.trans hy.symm))
              · exact ⟨(b, c), by simp, Or.inl ⟨hx, hy⟩⟩
              · exact ⟨(c, a), by simp, Or.inl ⟨hx, hy⟩⟩
              · exact ⟨(b, c), by simp, Or.inr ⟨hx, hy⟩⟩
              · exact False.elim (hne (hx.trans hy.symm))
        · have hNH : H.HasExactNeighbors v [a, b, c] := by
            intro x
            dsimp only [H, deleteEdge]
            rw [← hN x]
            constructor
            · exact fun h => h.1
            · intro hadj
              have hx := (hN x).mp hadj
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact ⟨hadj, hhitA⟩
              · exact ⟨hadj, hhitB⟩
              · exact ⟨hadj, hhitC⟩
          refine ⟨_, Or.inr (YDeltaStep.wyeDelta H v a b c hv hab hbc hca hNH),
            isMinor_of_subgraph_diff [(p, q)] (fun _ => Iff.rfl) ?_ ?_⟩
          · intro x y h
            rcases h with ⟨hxv, hyv, hG, _⟩ | h2
            · exact Or.inl ⟨hxv, hyv, hG⟩
            · exact Or.inr h2
          · intro x y hG' hnotH
            refine ⟨(p, q), by simp, ?_⟩
            dsimp only [H, deleteEdge, deleteVertexAndConnect] at hG' hnotH
            grind
  | deltaWye _ v a b c hv ha hb hc hab hbc hca hverts hadj =>
    by_cases htri : p ∈ [a, b, c] ∧ q ∈ [a, b, c] ∧ p ≠ q
    · -- Deleting an edge {p, q} of the triangle: contract v into the 3rd triangle vertex c0 in G'!
      rcases htri with ⟨hp, hq, hpq⟩
      have hex : ∃ c0, c0 ∈ G.verts ∧ c0 ≠ p ∧ c0 ≠ q ∧
          (∀ x, x ∈ [a, b, c] ↔ x = p ∨ x = q ∨ x = c0) ∧ G.adj c0 p ∧ G.adj c0 q := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
        have hab_ne : a ≠ b := fun h => G.loopless a (h ▸ hab)
        have hbc_ne : b ≠ c := fun h => G.loopless b (h ▸ hbc)
        have hca_ne : c ≠ a := fun h => G.loopless c (h ▸ hca)
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact False.elim (hpq rfl)
        · exact ⟨c, hc, hca_ne, hbc_ne.symm, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false], hca, G.symm hbc⟩
        · exact ⟨b, hb, hab_ne.symm, hbc_ne, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind, G.symm hab, hbc⟩
        · exact ⟨c, hc, hbc_ne.symm, hca_ne, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind, G.symm hbc, hca⟩
        · exact False.elim (hpq rfl)
        · exact ⟨a, ha, hab_ne, hca_ne.symm, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind, hab, G.symm hca⟩
        · exact ⟨b, hb, hbc_ne, hab_ne.symm, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind, hbc, G.symm hab⟩
        · exact ⟨a, ha, hca_ne.symm, hab_ne, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind, G.symm hca, hab⟩
        · exact False.elim (hpq rfl)
      rcases hex with ⟨c0, hc0, hc0p, hc0q, htri_eq, hc0p_adj, hc0q_adj⟩
      have hc0_mem : c0 ∈ G'.verts := by rw [hverts]; exact List.mem_cons_of_mem v hc0
      have hc0_ne_v : c0 ≠ v := fun h => hv (h ▸ hc0)
      have hadj_c0v : G'.adj c0 v :=
        (hadj c0 v).mpr (Or.inr (Or.inl ⟨rfl, (htri_eq c0).mpr (Or.inr (Or.inr rfl))⟩))
      refine ⟨H, Or.inl rfl, ReflTransGen.head
        (MinorStep.contractEdge G' c0 v hc0_mem hc0_ne_v hadj_c0v) ?_⟩
      refine isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)
      · intro x
        dsimp only [H, contractEdge, deleteEdge]
        rw [mem_erase_iff_of_nodup G'.nodup, hverts, List.mem_cons]
        constructor
        · rintro ⟨hxv, rfl | hxG⟩
          · exact False.elim (hxv rfl)
          · exact hxG
        · intro hxG; exact ⟨fun h => hv (h ▸ hxG), Or.inr hxG⟩
      · intro x y hx hy
        dsimp only [contractEdge] at hx hy
        rw [mem_erase_iff_of_nodup G'.nodup, hverts, List.mem_cons] at hx hy
        have hxv : x ≠ v := hx.1
        have hyv : y ≠ v := hy.1
        dsimp only [H, contractEdge, deleteEdge]
        simp only [hadj, htri_eq]
        constructor
        · rintro ⟨_, _, hxy, h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩⟩
          · rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, hnt⟩
            · exact False.elim (hxv h)
            · exact False.elim (hyv h)
            · exact ⟨hG, by grind⟩
          · rcases h2 with ⟨_, hy'⟩ | ⟨h, _⟩ | ⟨hG, _⟩
            · rcases hy' with rfl | rfl | rfl
              · exact ⟨hc0p_adj, by grind⟩
              · exact ⟨hc0q_adj, by grind⟩
              · exact False.elim (hxy rfl)
            · exact False.elim (hyv h)
            · exact False.elim (hv (G.supported hG).1)
          · rcases h3 with ⟨_, hx'⟩ | ⟨h, _⟩ | ⟨hG, _⟩
            · rcases hx' with rfl | rfl | rfl
              · exact ⟨G.symm hc0p_adj, by grind⟩
              · exact ⟨G.symm hc0q_adj, by grind⟩
              · exact False.elim (hxy rfl)
            · exact False.elim (hxv h)
            · exact False.elim (hv (G.supported hG).1)
        · rintro ⟨hG, hnotpq⟩
          have hxy : x ≠ y := fun h => G.loopless x (h ▸ hG)
          refine ⟨hxv, hyv, hxy, ?_⟩
          by_cases hxc : x = c0 ∧ (y = p ∨ y = q)
          · rcases hxc with ⟨rfl, rfl | rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨trivial, Or.inl rfl⟩⟩)
            · exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨trivial, Or.inr (Or.inl rfl)⟩⟩)
          · by_cases hyc : y = c0 ∧ (x = p ∨ x = q)
            · rcases hyc with ⟨rfl, rfl | rfl⟩
              · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨trivial, Or.inl rfl⟩⟩)
              · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨trivial, Or.inr (Or.inl rfl)⟩⟩)
            · exact Or.inl (Or.inr (Or.inr ⟨hG, by grind⟩))
    · -- {p, q} is not an edge of triangle [a, b, c]: apply deltaWye in H!
      have habH : H.adj a b := ⟨hab, fun h => htri (by
        have hab_ne : a ≠ b := fun he => G.loopless a (he ▸ hab)
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hab_ne, hab_ne.symm])⟩
      have hbcH : H.adj b c := ⟨hbc, fun h => htri (by
        have hbc_ne : b ≠ c := fun he => G.loopless b (he ▸ hbc)
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hbc_ne, hbc_ne.symm])⟩
      have hcaH : H.adj c a := ⟨hca, fun h => htri (by
        have hca_ne : c ≠ a := fun he => G.loopless c (he ▸ hca)
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hca_ne, hca_ne.symm])⟩
      let H' := GraphIso.deltaWyeGraph H v a b c hv ha hb hc
      refine ⟨H', Or.inr (YDeltaStep.deltaWye H H' v a b c hv ha hb hc habH hbcH hcaH
        rfl (fun _ _ => Iff.rfl)),
        isMinor_of_subgraph_diff [(p, q)] (fun x => by simp [H', H, GraphIso.deltaWyeGraph, deleteEdge, hverts]) ?_ ?_⟩
      · intro x y h
        rw [hadj]
        dsimp only [H', H, GraphIso.deltaWyeGraph, deleteEdge] at h
        rcases h with h1 | h2 | ⟨⟨hG, _⟩, hnt⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨hG, hnt⟩)
      · intro x y hG' hnotH
        rw [hadj] at hG'
        dsimp only [H', H, GraphIso.deltaWyeGraph, deleteEdge] at hnotH
        refine ⟨(p, q), by simp, ?_⟩
        grind

/-- Swap two vertices `p` and `q` in an active graph via a graph isomorphism (used when
contracting `{p, q}` removes `q` while a reduction removed `p`). -/
private def swapIso (G : ActiveGraph V) (p q : V) (hp : p ∉ G.verts) (hq : q ∈ G.verts)
    (G2 : ActiveGraph V)
    (hverts : ∀ x, x ∈ G2.verts ↔ (x = p ∨ (x ≠ q ∧ x ∈ G.verts)))
    (hadj : ∀ {x y}, x ∈ G.verts → y ∈ G.verts →
      (G.adj x y ↔ G2.adj (if x = q then p else x) (if y = q then p else y))) :
    GraphIso G G2 where
  toFun x := if x = q then p else x
  invFun y := if y = p then q else y
  left_inv {x} hx := by
    have hxp : x ≠ p := fun h => hp (h ▸ hx)
    by_cases hxq : x = q <;> simp [hxq, hxp]
  right_inv {y} hy := by
    have hy' := (hverts y).mp hy
    by_cases hyp : y = p
    · simp [hyp]
    · rcases hy' with rfl | ⟨hyq, _⟩
      · exact False.elim (hyp rfl)
      · simp [hyp, hyq]
  map_mem {x} hx := by
    rw [hverts]
    by_cases hxq : x = q <;> simp [hxq, hx]
  inv_mem {y} hy := by
    have hy' := (hverts y).mp hy
    by_cases hyp : y = p
    · simp [hyp, hq]
    · rcases hy' with rfl | ⟨_, hyG⟩
      · exact False.elim (hyp rfl)
      · simp [hyp, hyG]
  map_adj hx hy := hadj hx hy

/-- Case 3: Edge contraction commutes with `YDeltaStep` in 0 or 1 step. -/
private theorem contractEdge_ydeltaStep_commute
    {G G' : ActiveGraph V} (p q : V) (hp : p ∈ G.verts) (hpq : p ≠ q) (hadj_pq : G.adj p q)
    (hstep : YDeltaStep G G') :
    ∃ H', (G.contractEdge p q hp hpq = H' ∨ YDeltaStep (G.contractEdge p q hp hpq) H') ∧
      IsMinor H' G' := by
  let H := G.contractEdge p q hp hpq
  have hq : q ∈ G.verts := (G.supported hadj_pq).2
  -- Helper: contract `{p, q}` in `G'` when `p, q ∈ G'.verts` and `G'.adj p q`
  cases hstep with
  | isolated v hv hN =>
    have hvp : v ≠ p := fun h => by
      subst h; exact List.not_mem_nil ((hN q).mp hadj_pq)
    have hvq : v ≠ q := fun h => by
      subst h; exact List.not_mem_nil ((hN p).mp (G.symm hadj_pq))
    have hvH : v ∈ H.verts := (List.mem_erase_of_ne hvq).mpr hv
    have hNH : H.HasExactNeighbors v [] := by
      intro x
      simp only [H, contractEdge, List.not_mem_nil, iff_false]
      rintro ⟨_, _, _, h1 | ⟨hvp', _⟩ | ⟨_, h2⟩⟩
      · exact List.not_mem_nil ((hN x).mp h1)
      · exact hvp hvp'
      · exact List.not_mem_nil ((hN q).mp (G.symm h2))
    have hp' : p ∈ (G.deleteVertex v).verts := (List.mem_erase_of_ne (Ne.symm hvp)).mpr hp
    have hadj' : (G.deleteVertex v).adj p q := ⟨Ne.symm hvp, Ne.symm hvq, hadj_pq⟩
    refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.isolated H v hvH hNH),
      ReflTransGen.head (MinorStep.contractEdge (G.deleteVertex v) p q hp' hpq hadj')
        (isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_))⟩
    · intro x
      dsimp only [H, contractEdge, deleteVertex]
      rw [mem_erase_iff_of_nodup (G.nodup.erase v), mem_erase_iff_of_nodup G.nodup,
        mem_erase_iff_of_nodup (G.nodup.erase q), mem_erase_iff_of_nodup G.nodup]
      grind
    · intro x y _ _
      dsimp only [H, contractEdge, deleteVertex]; grind
  | deadEnd v a hv hN =>
    by_cases hvq : v = q
    · -- Contracting `{p, q}` when `v = q` (deg 1, neighbor `a = p`) gives `G - v = G'`!
      subst hvq
      have hap : a = p := (by simpa using (hN p).mp (G.symm hadj_pq) : p = a).symm
      subst a
      refine ⟨H, Or.inl rfl, isMinor_of_iso (GraphIso.ofSameVerts (fun _ => Iff.rfl) ?_)⟩
      intro x y hx hy
      have hxv : x ≠ v := ne_of_mem_erase_of_nodup G.nodup hx
      have hyv : y ≠ v := ne_of_mem_erase_of_nodup G.nodup hy
      dsimp only [H, contractEdge, deleteVertex]
      constructor
      · intro ⟨_, _, hG⟩
        exact ⟨hxv, hyv, fun h => G.loopless x (h ▸ hG), Or.inl hG⟩
      · rintro ⟨_, _, hxy, h1 | ⟨hxp, h2⟩ | ⟨hyp, h3⟩⟩
        · exact ⟨hxv, hyv, h1⟩
        · have : y = p := by simpa using (hN y).mp h2
          exact False.elim (hxy (hxp.trans this.symm))
        · have : x = p := by simpa using (hN x).mp h3
          exact False.elim (hxy (this.trans hyp.symm))
    · by_cases hvp : v = p
      · -- Contracting `{v, q}` when `v = p` (deg 1, neighbor `a = q`) gives `H ≅ G - v = G'` by swapping `p ↔ q`!
        subst hvp
        have haq : a = q := (by simpa using (hN q).mp hadj_pq : q = a).symm
        subst a
        refine ⟨H, Or.inl rfl, isMinor_of_iso (swapIso (G.deleteVertex v) v q
          (by rw [deleteVertex, mem_erase_iff_of_nodup G.nodup]; simp)
          ((List.mem_erase_of_ne (Ne.symm hvq)).mpr hq) H ?_ ?_)⟩
        · intro x
          dsimp only [H, contractEdge, deleteVertex]
          rw [mem_erase_iff_of_nodup G.nodup, mem_erase_iff_of_nodup G.nodup]
          grind
        · intro x y hx hy
          have hxv : x ≠ v := ne_of_mem_erase_of_nodup G.nodup hx
          have hyv : y ≠ v := ne_of_mem_erase_of_nodup G.nodup hy
          dsimp only [H, contractEdge, deleteVertex]
          by_cases hxq : x = q <;> by_cases hyq : y = q
          · subst hxq; subst hyq; simp [G.loopless]
          · subst hxq
            simp only [ite_true, hyq, ite_false]
            constructor
            · intro ⟨_, _, hG⟩
              exact ⟨hpq, hyq, fun h => hyv h.symm, Or.inr (Or.inl ⟨trivial, hG⟩)⟩
            · rintro ⟨_, _, _, h1 | ⟨_, h2⟩ | ⟨h, _⟩⟩
              · have : y = x := by simpa using (hN y).mp h1
                exact False.elim (hyq this)
              · exact ⟨hxv, hyv, h2⟩
              · exact False.elim (hyv h)
          · subst hyq
            simp only [hxq, ite_false, ite_true]
            constructor
            · intro ⟨_, _, hG⟩
              exact ⟨hxq, hpq, hxv, Or.inr (Or.inr ⟨trivial, G.symm hG⟩)⟩
            · rintro ⟨_, _, _, h1 | ⟨h, _⟩ | ⟨_, h3⟩⟩
              · have : x = y := by simpa using (hN x).mp (G.symm h1)
                exact False.elim (hxq this)
              · exact False.elim (hxv h)
              · exact ⟨hxv, hyv, G.symm h3⟩
          · simp only [hxq, hyq, ite_false]
            constructor
            · intro ⟨_, _, hG⟩
              exact ⟨hxq, hyq, fun h => G.loopless x (h ▸ hG), Or.inl hG⟩
            · rintro ⟨_, _, _, h1 | ⟨h, _⟩ | ⟨h, _⟩⟩
              · exact ⟨hxv, hyv, h1⟩
              · exact False.elim (hxv h)
              · exact False.elim (hyv h)
      · -- v ∉ {p, q}: v still has degree 1 in H!
        let a' := if a = q then p else a
        have hNH : H.HasExactNeighbors v [a'] := by
          intro x
          simp only [H, contractEdge, List.mem_singleton]
          constructor
          · rintro ⟨_, hxq, hvx, h1 | ⟨h, _⟩ | ⟨rfl, h3⟩⟩
            · have hxa : x = a := by simpa using (hN x).mp h1
              subst hxa; dsimp only [a']; simp [hxq]
            · exact False.elim (hvp h)
            · have hqa : q = a := by simpa using (hN q).mp (G.symm h3)
              dsimp only [a']; simp [hqa]
          · rintro rfl
            dsimp only [a']
            by_cases haq : a = q
            · subst haq; simp only [ite_true]
              exact ⟨hvq, hpq, hvp, Or.inr (Or.inr ⟨trivial, G.symm ((hN a).mpr (by simp))⟩)⟩
            · simp only [haq, ite_false]
              exact ⟨hvq, haq, fun h => G.loopless v (h ▸ (hN a).mpr (by simp)),
                Or.inl ((hN a).mpr (by simp))⟩
        have hvH : v ∈ H.verts := (List.mem_erase_of_ne hvq).mpr hv
        have hp' : p ∈ (G.deleteVertex v).verts := (List.mem_erase_of_ne (Ne.symm hvp)).mpr hp
        have hadj' : (G.deleteVertex v).adj p q := ⟨Ne.symm hvp, Ne.symm hvq, hadj_pq⟩
        refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.deadEnd H v a' hvH hNH),
          ReflTransGen.head (MinorStep.contractEdge (G.deleteVertex v) p q hp' hpq hadj')
            (isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_))⟩
        · intro x
          dsimp only [H, contractEdge, deleteVertex]
          rw [mem_erase_iff_of_nodup (G.nodup.erase v), mem_erase_iff_of_nodup G.nodup,
            mem_erase_iff_of_nodup (G.nodup.erase q), mem_erase_iff_of_nodup G.nodup]
          grind
        · intro x y _ _; dsimp only [H, contractEdge, deleteVertex]; grind
  | series v a b hv hab hN =>
    by_cases hvq : v = q
    · -- Contracting `{p, v}` deletes `v` and connects `p` to the other neighbor: literally `G'`!
      subst hvq
      have hpS : p ∈ [a, b] := (hN p).mp (G.symm hadj_pq)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpS
      refine ⟨H, Or.inl rfl, isMinor_of_iso (GraphIso.ofSameVerts (fun _ => Iff.rfl) ?_)⟩
      intro x y hx hy
      have hxv : x ≠ v := ne_of_mem_erase_of_nodup G.nodup hx
      have hyv : y ≠ v := ne_of_mem_erase_of_nodup G.nodup hy
      dsimp only [H, contractEdge, deleteVertexAndConnect]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨_, _, hG⟩ | ⟨hne, hxS, hyS⟩)
        · exact ⟨hxv, hyv, fun h => G.loopless x (h ▸ hG), Or.inl hG⟩
        · refine ⟨hxv, hyv, hne, ?_⟩
          rcases hpS with hp1 | hp2 <;> rcases hxS with hx1 | hx2 <;> rcases hyS with hy1 | hy2
          · exact False.elim (hne (hx1.trans hy1.symm))
          · exact Or.inr (Or.inl ⟨hx1.trans hp1.symm, hy2 ▸ (hN b).mpr (by simp)⟩)
          · exact Or.inr (Or.inr ⟨hy1.trans hp1.symm, hx2 ▸ (hN b).mpr (by simp)⟩)
          · exact False.elim (hne (hx2.trans hy2.symm))
          · exact False.elim (hne (hx1.trans hy1.symm))
          · exact Or.inr (Or.inr ⟨hy2.trans hp2.symm, hx1 ▸ (hN a).mpr (by simp)⟩)
          · exact Or.inr (Or.inl ⟨hx2.trans hp2.symm, hy1 ▸ (hN a).mpr (by simp)⟩)
          · exact False.elim (hne (hx2.trans hy2.symm))
      · rintro ⟨_, _, hxy, h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩⟩
        · exact Or.inl ⟨hxv, hyv, h1⟩
        · have hyS := (hN y).mp h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hyS
          exact Or.inr ⟨hxy, hpS, hyS⟩
        · have hxS := (hN x).mp h3
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxS
          exact Or.inr ⟨hxy, hxS, hpS⟩
    · by_cases hvp : v = p
      · -- Contracting `{v, q}` is isomorphic to `G'` by swapping `v ↔ q`!
        subst hvp
        have hqS : q ∈ [a, b] := (hN q).mp hadj_pq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqS
        refine ⟨H, Or.inl rfl, isMinor_of_iso (swapIso
          (G.deleteVertexAndConnect v [a, b] (hasExactNeighbors_subset_erase hN)) v q
          (by rw [deleteVertexAndConnect, mem_erase_iff_of_nodup G.nodup]; simp)
          ((List.mem_erase_of_ne (Ne.symm hvq)).mpr hq) H ?_ ?_)⟩
        · intro x
          dsimp only [H, contractEdge, deleteVertexAndConnect]
          rw [mem_erase_iff_of_nodup G.nodup, mem_erase_iff_of_nodup G.nodup]
          grind
        · intro x y hx hy
          have hxv : x ≠ v := ne_of_mem_erase_of_nodup G.nodup hx
          have hyv : y ≠ v := ne_of_mem_erase_of_nodup G.nodup hy
          dsimp only [H, contractEdge, deleteVertexAndConnect]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases hxq : x = q <;> by_cases hyq : y = q
          · subst hxq; subst hyq; simp [G.loopless]
          · subst hxq
            simp only [ite_true, hyq, ite_false]
            constructor
            · rintro (⟨_, _, hG⟩ | ⟨hne, _, hyS⟩)
              · exact ⟨hpq, hyq, fun h => hyv h.symm, Or.inr (Or.inl ⟨trivial, hG⟩)⟩
              · refine ⟨hpq, hyq, fun h => hyv h.symm, Or.inl ?_⟩
                exact (hN y).mpr (by simp [hyS])
            · rintro ⟨_, _, _, h1 | ⟨_, h2⟩ | ⟨h, _⟩⟩
              · have hyS := (hN y).mp h1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hyS
                exact Or.inr ⟨fun h => hyq h.symm, hqS, hyS⟩
              · exact Or.inl ⟨hxv, hyv, h2⟩
              · exact False.elim (hyv h)
          · subst hyq
            simp only [hxq, ite_false, ite_true]
            constructor
            · rintro (⟨_, _, hG⟩ | ⟨hne, hxS, _⟩)
              · exact ⟨hxq, hpq, hxv, Or.inr (Or.inr ⟨trivial, G.symm hG⟩)⟩
              · refine ⟨hxq, hpq, hxv, Or.inl ?_⟩
                exact G.symm ((hN x).mpr (by simp [hxS]))
            · rintro ⟨_, _, _, h1 | ⟨h, _⟩ | ⟨_, h3⟩⟩
              · have hxS := (hN x).mp (G.symm h1)
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hxS
                exact Or.inr ⟨hxq, hxS, hqS⟩
              · exact False.elim (hxv h)
              · exact Or.inl ⟨hxv, hyv, G.symm h3⟩
          · simp only [hxq, hyq, ite_false]
            constructor
            · rintro (⟨_, _, hG⟩ | ⟨hne, hxS, hyS⟩)
              · exact ⟨hxq, hyq, fun h => G.loopless x (h ▸ hG), Or.inl hG⟩
              · rcases hqS with rfl | rfl <;> grind
            · rintro ⟨_, _, _, h1 | ⟨h, _⟩ | ⟨h, _⟩⟩
              · exact Or.inl ⟨hxv, hyv, h1⟩
              · exact False.elim (hxv h)
              · exact False.elim (hyv h)
      · -- v ∉ {p, q}
        have hvH : v ∈ H.verts := (List.mem_erase_of_ne hvq).mpr hv
        have hp' : p ∈ (G.deleteVertexAndConnect v [a, b] (hasExactNeighbors_subset_erase hN)).verts :=
          (List.mem_erase_of_ne (Ne.symm hvp)).mpr hp
        have hadj' : (G.deleteVertexAndConnect v [a, b] (hasExactNeighbors_subset_erase hN)).adj p q :=
          Or.inl ⟨Ne.symm hvp, Ne.symm hvq, hadj_pq⟩
        by_cases hboth : (a = p ∧ b = q) ∨ (a = q ∧ b = p)
        · -- Both neighbors of v merge into p → v has degree 1 (neighbor p) in H!
          have hNH : H.HasExactNeighbors v [p] := by
            intro x
            simp only [H, contractEdge, List.mem_singleton]
            constructor
            · rintro ⟨_, hxq, _, h1 | ⟨h, _⟩ | ⟨rfl, _⟩⟩
              · have := (hN x).mp h1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                grind
              · exact False.elim (hvp h)
              · rfl
            · rintro rfl
              exact ⟨hvq, hpq, hvp, Or.inl ((hN x).mpr (by simp; grind))⟩
          refine ⟨H.deleteVertex v, Or.inr (YDeltaStep.deadEnd H v p hvH hNH),
            ReflTransGen.head (MinorStep.contractEdge _ p q hp' hpq hadj')
              (isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_))⟩
          · intro x
            dsimp only [H, contractEdge, deleteVertex, deleteVertexAndConnect]
            rw [mem_erase_iff_of_nodup (G.nodup.erase v), mem_erase_iff_of_nodup G.nodup,
              mem_erase_iff_of_nodup (G.nodup.erase q), mem_erase_iff_of_nodup G.nodup]
            grind
          · intro x y _ _
            dsimp only [H, contractEdge, deleteVertex, deleteVertexAndConnect]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            grind
        · -- a' ≠ b' in H: apply series in H!
          let a' := if a = q then p else a
          let b' := if b = q then p else b
          have ha'b' : a' ≠ b' := by dsimp only [a', b']; grind
          have hNH : H.HasExactNeighbors v [a', b'] := by
            intro x
            simp only [H, contractEdge, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨_, hxq, _, h1 | ⟨h, _⟩ | ⟨rfl, h3⟩⟩
              · have := (hN x).mp h1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                dsimp only [a', b']; grind
              · exact False.elim (hvp h)
              · have := (hN q).mp (G.symm h3)
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                dsimp only [a', b']; grind
            · rintro (rfl | rfl)
              · dsimp only [a']
                by_cases haq : a = q
                · subst haq; simp only [ite_true]
                  exact ⟨hvq, hpq, hvp, Or.inr (Or.inr ⟨trivial, G.symm ((hN a).mpr (by simp))⟩)⟩
                · simp only [haq, ite_false]
                  exact ⟨hvq, haq, fun h => G.loopless v (h ▸ (hN a).mpr (by simp)),
                    Or.inl ((hN a).mpr (by simp))⟩
              · dsimp only [b']
                by_cases hbq : b = q
                · subst hbq; simp only [ite_true]
                  exact ⟨hvq, hpq, hvp, Or.inr (Or.inr ⟨trivial, G.symm ((hN b).mpr (by simp))⟩)⟩
                · simp only [hbq, ite_false]
                  exact ⟨hvq, hbq, fun h => G.loopless v (h ▸ (hN b).mpr (by simp)),
                    Or.inl ((hN b).mpr (by simp))⟩
          refine ⟨_, Or.inr (YDeltaStep.series H v a' b' hvH ha'b' hNH),
            ReflTransGen.head (MinorStep.contractEdge _ p q hp' hpq hadj')
              (isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_))⟩
          · intro x
            dsimp only [H, contractEdge, deleteVertexAndConnect]
            rw [mem_erase_iff_of_nodup (G.nodup.erase v), mem_erase_iff_of_nodup G.nodup,
              mem_erase_iff_of_nodup (G.nodup.erase q), mem_erase_iff_of_nodup G.nodup]
            grind
          · intro x y _ _
            dsimp only [H, contractEdge, deleteVertexAndConnect, a', b']
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            have hpa : p ≠ q := hpq
            have ha_v : a ≠ v := fun h => G.loopless v (h ▸ (hN a).mpr (by simp))
            have hb_v : b ≠ v := fun h => G.loopless v (h ▸ (hN b).mpr (by simp))
            grind (splits := 25)
  | wyeDelta v a b c hv hab hbc hca hN =>
    by_cases hvq : v = q
    · -- Contracting `{p, v}` gives `(G - v) + {p, b} + {p, c}`, a spanning subgraph of `G'`!
      subst hvq
      have hpS : p ∈ [a, b, c] := (hN p).mp (G.symm hadj_pq)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpS
      refine ⟨H, Or.inl rfl, isMinor_of_subgraph_diff [(a, b), (b, c), (c, a)] (fun _ => Iff.rfl) ?_ ?_⟩
      · intro x y h
        rcases h with ⟨hxv, hyv, hxy, h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩⟩
        · exact Or.inl ⟨hxv, hyv, h1⟩
        · exact Or.inr ⟨hxy, by simp [hpS], (hN y).mp h2⟩
        · exact Or.inr ⟨hxy, (hN x).mp h3, by simp [hpS]⟩
      · intro x y hG' hnotH
        dsimp only [H, contractEdge, deleteVertexAndConnect] at hG' hnotH
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hG'
        rcases hG' with ⟨hxv, hyv, hG⟩ | ⟨hne, hxS, hyS⟩
        · exact False.elim (hnotH ⟨hxv, hyv, fun h => G.loopless x (h ▸ hG), Or.inl hG⟩)
        · rcases hxS with hx | hx | hx <;> rcases hyS with hy | hy | hy
          · exact False.elim (hne (hx.trans hy.symm))
          · exact ⟨(a, b), by simp, Or.inl ⟨hx, hy⟩⟩
          · exact ⟨(c, a), by simp, Or.inr ⟨hx, hy⟩⟩
          · exact ⟨(a, b), by simp, Or.inr ⟨hx, hy⟩⟩
          · exact False.elim (hne (hx.trans hy.symm))
          · exact ⟨(b, c), by simp, Or.inl ⟨hx, hy⟩⟩
          · exact ⟨(c, a), by simp, Or.inl ⟨hx, hy⟩⟩
          · exact ⟨(b, c), by simp, Or.inr ⟨hx, hy⟩⟩
          · exact False.elim (hne (hx.trans hy.symm))
    · by_cases hvp : v = p
      · -- Contracting `{v, q}` is isomorphic to a spanning subgraph of `G'` (swapping `v ↔ q`)!
        subst hvp
        have hqS : q ∈ [a, b, c] := (hN q).mp hadj_pq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqS
        -- First build `H_swapped` on `G'.verts = G.verts.erase v` isomorphic to `H`, then subgraph of `G'`!
        let Hswap : ActiveGraph V :=
          { verts := G.verts.erase v
            nodup := G.nodup.erase v
            adj x y := x ≠ v ∧ y ≠ v ∧ H.adj (if x = q then v else x) (if y = q then v else y)
            symm h := ⟨h.2.1, h.1, H.symm h.2.2⟩
            loopless x h := H.loopless _ h.2.2
            supported {x y} h := by
              have ⟨hx, hy⟩ := H.supported h.2.2
              dsimp only [H, contractEdge] at hx hy
              rw [mem_erase_iff_of_nodup G.nodup] at hx hy
              rw [mem_erase_iff_of_nodup G.nodup, mem_erase_iff_of_nodup G.nodup]
              constructor
              · refine ⟨h.1, ?_⟩; by_cases hxq : x = q <;> simp_all
              · refine ⟨h.2.1, ?_⟩; by_cases hyq : y = q <;> simp_all }
        have eSwap : GraphIso Hswap H :=
          swapIso Hswap v q
            (by rw [mem_erase_iff_of_nodup G.nodup]; simp)
            ((List.mem_erase_of_ne (Ne.symm hvq)).mpr hq) H
            (by intro x; dsimp only [H, contractEdge]
                rw [mem_erase_iff_of_nodup G.nodup, mem_erase_iff_of_nodup G.nodup]; grind)
            (fun {x y} hx hy => by
              have hxv : x ≠ v := ne_of_mem_erase_of_nodup G.nodup hx
              have hyv : y ≠ v := ne_of_mem_erase_of_nodup G.nodup hy
              dsimp only [Hswap]
              simp [hxv, hyv])
        refine ⟨H, Or.inl rfl,
          (isMinor_of_subgraph_diff
            (G := G.deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN))
            (H := Hswap) [(a, b), (b, c), (c, a)] (fun _ => Iff.rfl) ?_ ?_).trans
            (isMinor_of_iso eSwap)⟩
        · intro x y h
          have hxv : x ≠ v := h.1
          have hyv : y ≠ v := h.2.1
          have hH := h.2.2
          dsimp only [H, contractEdge, deleteVertexAndConnect] at hH ⊢
          by_cases hxq : x = q <;> by_cases hyq : y = q
          · subst hxq; subst hyq; simp at hH
          · subst hxq; simp only [ite_true, hyq, ite_false] at hH
            rcases hH with ⟨_, _, _, h1 | ⟨_, h2⟩ | ⟨h3, _⟩⟩
            · exact Or.inr ⟨fun h => hyq h.symm, by simp [hqS], (hN y).mp h1⟩
            · exact Or.inl ⟨hxv, hyv, h2⟩
            · exact False.elim (hyv h3)
          · subst hyq; simp only [hxq, ite_false, ite_true] at hH
            rcases hH with ⟨_, _, _, h1 | ⟨h2, _⟩ | ⟨_, h3⟩⟩
            · exact Or.inr ⟨hxq, (hN x).mp (G.symm h1), by simp [hqS]⟩
            · exact False.elim (hxv h2)
            · exact Or.inl ⟨hxv, hyv, G.symm h3⟩
          · simp only [hxq, hyq, ite_false] at hH
            rcases hH with ⟨_, _, _, h1 | ⟨h2, _⟩ | ⟨h3, _⟩⟩
            · exact Or.inl ⟨hxv, hyv, h1⟩
            · exact False.elim (hxv h2)
            · exact False.elim (hyv h3)
        · intro x y hG' hnotH
          dsimp only [deleteVertexAndConnect] at hG'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hG'
          rcases hG' with ⟨hxv, hyv, hG⟩ | ⟨hne, hxS, hyS⟩
          · exfalso; apply hnotH
            dsimp only [Hswap, H, contractEdge]
            have hxy : x ≠ y := fun h => G.loopless x (h ▸ hG)
            refine ⟨hxv, hyv, ?_⟩
            by_cases hxq : x = q <;> by_cases hyq : y = q
            · subst hxq; subst hyq; exact False.elim (hxy rfl)
            · subst hxq; simp only [ite_true, hyq, ite_false]
              exact ⟨hpq, hyq, fun h => hyv h.symm, Or.inr (Or.inl ⟨trivial, hG⟩)⟩
            · subst hyq; simp only [hxq, ite_false, ite_true]
              exact ⟨hxq, hpq, hxv, Or.inr (Or.inr ⟨trivial, G.symm hG⟩)⟩
            · simp only [hxq, hyq, ite_false]
              exact ⟨hxq, hyq, hxy, Or.inl hG⟩
          · rcases hxS with hx | hx | hx <;> rcases hyS with hy | hy | hy
            · exact False.elim (hne (hx.trans hy.symm))
            · exact ⟨(a, b), by simp, Or.inl ⟨hx, hy⟩⟩
            · exact ⟨(c, a), by simp, Or.inr ⟨hx, hy⟩⟩
            · exact ⟨(a, b), by simp, Or.inr ⟨hx, hy⟩⟩
            · exact False.elim (hne (hx.trans hy.symm))
            · exact ⟨(b, c), by simp, Or.inl ⟨hx, hy⟩⟩
            · exact ⟨(c, a), by simp, Or.inl ⟨hx, hy⟩⟩
            · exact ⟨(b, c), by simp, Or.inr ⟨hx, hy⟩⟩
            · exact False.elim (hne (hx.trans hy.symm))
      · -- v ∉ {p, q}
        have hvH : v ∈ H.verts := (List.mem_erase_of_ne hvq).mpr hv
        have hp' : p ∈ (G.deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN)).verts :=
          (List.mem_erase_of_ne (Ne.symm hvp)).mpr hp
        have hadj' : (G.deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN)).adj p q :=
          Or.inl ⟨Ne.symm hvp, Ne.symm hvq, hadj_pq⟩
        have ha_v : a ≠ v := fun h => G.loopless v (h ▸ (hN a).mpr (by simp))
        have hb_v : b ≠ v := fun h => G.loopless v (h ▸ (hN b).mpr (by simp))
        have hc_v : c ≠ v := fun h => G.loopless v (h ▸ (hN c).mpr (by simp))
        by_cases hboth : p ∈ [a, b, c] ∧ q ∈ [a, b, c]
        · -- Both p and q are in [a, b, c]: let r be the third neighbor of v!
          have hex : ∃ r, r ≠ p ∧ r ≠ q ∧ r ≠ v ∧
              (∀ x, x ∈ [a, b, c] ↔ x = p ∨ x = q ∨ x = r) := by
            rcases hboth with ⟨hpS, hqS⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpS hqS
            rcases hpS with rfl | rfl | rfl <;> rcases hqS with rfl | rfl | rfl
            · exact False.elim (hpq rfl)
            · exact ⟨c, hca, hbc.symm, hc_v, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]⟩
            · exact ⟨b, hab.symm, hbc, hb_v, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind⟩
            · exact ⟨c, hbc.symm, hca, hc_v, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind⟩
            · exact False.elim (hpq rfl)
            · exact ⟨a, hab, hca.symm, ha_v, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind⟩
            · exact ⟨b, hbc, hab.symm, hb_v, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind⟩
            · exact ⟨a, hca.symm, hab, ha_v, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind⟩
            · exact False.elim (hpq rfl)
          rcases hex with ⟨r, hrp, hrq, hrv, hS_eq⟩
          have hNH : H.HasExactNeighbors v [p, r] := by
            intro x
            simp only [H, contractEdge, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨_, hxq, _, h1 | ⟨h, _⟩ | ⟨rfl, _⟩⟩
              · have := (hS_eq x).mp ((hN x).mp h1); grind
              · exact False.elim (hvp h)
              · exact Or.inl rfl
            · rintro (rfl | rfl)
              · exact ⟨hvq, hpq, hvp, Or.inl ((hN x).mpr ((hS_eq x).mpr (Or.inl rfl)))⟩
              · exact ⟨hvq, hrq, hrv.symm, Or.inl ((hN x).mpr ((hS_eq x).mpr (Or.inr (Or.inr rfl))))⟩
          refine ⟨_, Or.inr (YDeltaStep.series H v p r hvH hrp.symm hNH),
            ReflTransGen.head (MinorStep.contractEdge _ p q hp' hpq hadj')
              (isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_))⟩
          · intro x
            dsimp only [H, contractEdge, deleteVertexAndConnect]
            rw [mem_erase_iff_of_nodup (G.nodup.erase v), mem_erase_iff_of_nodup G.nodup,
              mem_erase_iff_of_nodup (G.nodup.erase q), mem_erase_iff_of_nodup G.nodup]
            grind
          · intro x y _ _
            dsimp only [H, contractEdge, deleteVertexAndConnect]
            simp only [hS_eq, List.mem_cons, List.not_mem_nil, or_false]
            grind
        · -- At most one of p, q is in [a, b, c]: v still has 3 distinct neighbors in H!
          let a' := if a = q then p else a
          let b' := if b = q then p else b
          let c' := if c = q then p else c
          have ha'b' : a' ≠ b' := by dsimp only [a', b']; simp at hboth; grind
          have hb'c' : b' ≠ c' := by dsimp only [b', c']; simp at hboth; grind
          have hc'a' : c' ≠ a' := by dsimp only [c', a']; simp at hboth; grind
          have hNH : H.HasExactNeighbors v [a', b', c'] := by
            intro x
            simp only [H, contractEdge, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨_, hxq, _, h1 | ⟨h, _⟩ | ⟨rfl, h3⟩⟩
              · have := (hN x).mp h1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                dsimp only [a', b', c']; grind
              · exact False.elim (hvp h)
              · have := (hN q).mp (G.symm h3)
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                dsimp only [a', b', c']; grind
            · rintro (rfl | rfl | rfl)
              · dsimp only [a']; by_cases haq : a = q
                · subst haq; simp only [ite_true]
                  exact ⟨hvq, hpq, hvp, Or.inr (Or.inr ⟨trivial, G.symm ((hN a).mpr (by simp))⟩)⟩
                · simp only [haq, ite_false]
                  exact ⟨hvq, haq, ha_v.symm, Or.inl ((hN a).mpr (by simp))⟩
              · dsimp only [b']; by_cases hbq : b = q
                · subst hbq; simp only [ite_true]
                  exact ⟨hvq, hpq, hvp, Or.inr (Or.inr ⟨trivial, G.symm ((hN b).mpr (by simp))⟩)⟩
                · simp only [hbq, ite_false]
                  exact ⟨hvq, hbq, hb_v.symm, Or.inl ((hN b).mpr (by simp))⟩
              · dsimp only [c']; by_cases hcq : c = q
                · subst hcq; simp only [ite_true]
                  exact ⟨hvq, hpq, hvp, Or.inr (Or.inr ⟨trivial, G.symm ((hN c).mpr (by simp))⟩)⟩
                · simp only [hcq, ite_false]
                  exact ⟨hvq, hcq, hc_v.symm, Or.inl ((hN c).mpr (by simp))⟩
          refine ⟨_, Or.inr (YDeltaStep.wyeDelta H v a' b' c' hvH ha'b' hb'c' hc'a' hNH),
            ReflTransGen.head (MinorStep.contractEdge _ p q hp' hpq hadj')
              (isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_))⟩
          · intro x
            dsimp only [H, contractEdge, deleteVertexAndConnect]
            rw [mem_erase_iff_of_nodup (G.nodup.erase v), mem_erase_iff_of_nodup G.nodup,
              mem_erase_iff_of_nodup (G.nodup.erase q), mem_erase_iff_of_nodup G.nodup]
            grind
          · intro x y _ _
            dsimp only [H, contractEdge, deleteVertexAndConnect, a', b', c']
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hboth
            grind (splits := 30)
  | deltaWye _ v a b c hv ha hb hc hab hbc hca hverts hadj =>
    have hpv : p ≠ v := fun h => hv (h ▸ hp)
    have hqv : q ≠ v := fun h => hv (h ▸ hq)
    have hvH : v ∉ H.verts := fun h => hv (List.mem_of_mem_erase h)
    by_cases hboth : p ∈ [a, b, c] ∧ q ∈ [a, b, c]
    · -- Contracting an edge {p, q} of the triangle: in G', contract {p, v} then {p, q}!
      rcases hboth with ⟨hpS, hqS⟩
      have hex : ∃ c0, c0 ∈ G.verts ∧ c0 ≠ p ∧ c0 ≠ q ∧
          (∀ x, x ∈ [a, b, c] ↔ x = p ∨ x = q ∨ x = c0) ∧ G.adj c0 p ∧ G.adj c0 q := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpS hqS
        have hab_ne : a ≠ b := fun h => G.loopless a (h ▸ hab)
        have hbc_ne : b ≠ c := fun h => G.loopless b (h ▸ hbc)
        have hca_ne : c ≠ a := fun h => G.loopless c (h ▸ hca)
        rcases hpS with rfl | rfl | rfl <;> rcases hqS with rfl | rfl | rfl
        · exact False.elim (hpq rfl)
        · exact ⟨c, hc, hca_ne, hbc_ne.symm, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false], hca, G.symm hbc⟩
        · exact ⟨b, hb, hab_ne.symm, hbc_ne, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind, G.symm hab, hbc⟩
        · exact ⟨c, hc, hbc_ne.symm, hca_ne, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind, G.symm hbc, hca⟩
        · exact False.elim (hpq rfl)
        · exact ⟨a, ha, hab_ne, hca_ne.symm, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind, hab, G.symm hca⟩
        · exact ⟨b, hb, hbc_ne, hab_ne.symm, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind, hbc, G.symm hab⟩
        · exact ⟨a, ha, hca_ne.symm, hab_ne, by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; grind, G.symm hca, hab⟩
        · exact False.elim (hpq rfl)
      rcases hex with ⟨c0, hc0, hc0p, hc0q, htri_eq, hc0p_adj, hc0q_adj⟩
      have hpG' : p ∈ G'.verts := by rw [hverts]; exact List.mem_cons_of_mem v hp
      have hadj_pv : G'.adj p v :=
        (hadj p v).mpr (Or.inr (Or.inl ⟨rfl, (htri_eq p).mpr (Or.inl rfl)⟩))
      let G1 := G'.contractEdge p v hpG' hpv
      have hpG1 : p ∈ G1.verts := by
        dsimp only [G1, contractEdge]
        rw [mem_erase_iff_of_nodup G'.nodup]; exact ⟨hpv, hpG'⟩
      have hadj_pq1 : G1.adj p q := by
        refine ⟨hpv, hqv, hpq, Or.inr (Or.inl ⟨rfl, (hadj v q).mpr ?_⟩)⟩
        exact Or.inl ⟨rfl, (htri_eq q).mpr (Or.inr (Or.inl rfl))⟩
      refine ⟨H, Or.inl rfl,
        ReflTransGen.head (MinorStep.contractEdge G' p v hpG' hpv hadj_pv)
          (ReflTransGen.head (MinorStep.contractEdge G1 p q hpG1 hpq hadj_pq1)
            (isMinor_of_iso (GraphIso.ofSameVerts ?_ ?_)))⟩
      · intro x
        dsimp only [H, G1, contractEdge]
        rw [mem_erase_iff_of_nodup (G'.nodup.erase v), mem_erase_iff_of_nodup G'.nodup,
          mem_erase_iff_of_nodup G.nodup, hverts, List.mem_cons]
        constructor
        · rintro ⟨hxq, hxv, rfl | hxG⟩
          · exact False.elim (hxv rfl)
          · exact ⟨hxq, hxG⟩
        · rintro ⟨hxq, hxG⟩
          exact ⟨hxq, fun h => hv (h ▸ hxG), Or.inr hxG⟩
      · intro x y hx hy
        dsimp only [G1, contractEdge] at hx hy
        rw [mem_erase_iff_of_nodup (G'.nodup.erase v), mem_erase_iff_of_nodup G'.nodup,
          hverts, List.mem_cons] at hx hy
        have hxq : x ≠ q := hx.1
        have hyq : y ≠ q := hy.1
        have hxv : x ≠ v := hx.2.1
        have hyv : y ≠ v := hy.2.1
        dsimp only [H, G1, contractEdge]
        simp only [hadj, htri_eq]
        constructor
        · rintro ⟨_, _, hxy, h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩⟩
          · rcases h1 with ⟨_, _, _, h1a | ⟨rfl, h1b⟩ | ⟨rfl, h1c⟩⟩
            · rcases h1a with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, _⟩
              · exact False.elim (hxv h)
              · exact False.elim (hyv h)
              · exact ⟨hxq, hyq, hxy, Or.inl hG⟩
            · rcases h1b with ⟨_, hy'⟩ | ⟨h, _⟩ | ⟨hG, _⟩
              · rcases hy' with rfl | rfl | rfl
                · exact False.elim (hxy rfl)
                · exact False.elim (hyq rfl)
                · exact ⟨hxq, hyq, hxy, Or.inl (G.symm hc0p_adj)⟩
              · exact False.elim (hyv h)
              · exact False.elim (hv (G.supported hG).1)
            · rcases h1c with ⟨_, hx'⟩ | ⟨h, _⟩ | ⟨hG, _⟩
              · rcases hx' with rfl | rfl | rfl
                · exact False.elim (hxy rfl)
                · exact False.elim (hxq rfl)
                · exact ⟨hxq, hyq, hxy, Or.inl hc0p_adj⟩
              · exact False.elim (hxv h)
              · exact False.elim (hv (G.supported hG).1)
          · rcases h2 with ⟨_, _, _, h2a | ⟨h, _⟩ | ⟨rfl, h2c⟩⟩
            · rcases h2a with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, _⟩
              · exact False.elim (hqv h)
              · exact False.elim (hyv h)
              · exact ⟨hxq, hyq, hxy, Or.inr (Or.inl ⟨rfl, hG⟩)⟩
            · exact False.elim (hpq h.symm)
            · exact False.elim (hxy rfl)
          · rcases h3 with ⟨_, _, _, h3a | ⟨h, _⟩ | ⟨rfl, h3c⟩⟩
            · rcases h3a with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hG, _⟩
              · exact False.elim (hqv h)
              · exact False.elim (hxv h)
              · exact ⟨hxq, hyq, hxy, Or.inr (Or.inr ⟨rfl, hG⟩)⟩
            · exact False.elim (hpq h.symm)
            · exact False.elim (hxy rfl)
        · rintro ⟨_, _, hxy, hG | ⟨rfl, hGq⟩ | ⟨rfl, hGq⟩⟩
          · refine ⟨hxq, hyq, hxy, ?_⟩
            by_cases hpc : x = p ∧ y = c0
            · rcases hpc with ⟨rfl, rfl⟩
              exact Or.inl ⟨hxv, hyv, hxy, Or.inr (Or.inl ⟨rfl, Or.inl ⟨trivial, Or.inr (Or.inr rfl)⟩⟩)⟩
            · by_cases hcp : y = p ∧ x = c0
              · rcases hcp with ⟨rfl, rfl⟩
                exact Or.inl ⟨hxv, hyv, hxy, Or.inr (Or.inr ⟨rfl, Or.inl ⟨trivial, Or.inr (Or.inr rfl)⟩⟩)⟩
              · exact Or.inl ⟨hxv, hyv, hxy, Or.inl (Or.inr (Or.inr ⟨hG, by grind⟩))⟩
          · refine ⟨hxq, hyq, hxy, ?_⟩
            by_cases hyc : y = c0
            · subst hyc
              exact Or.inl ⟨hxv, hyv, hxy, Or.inr (Or.inl ⟨rfl, Or.inl ⟨trivial, Or.inr (Or.inr rfl)⟩⟩)⟩
            · exact Or.inr (Or.inl ⟨rfl, hqv, hyv, hyq.symm, Or.inl (Or.inr (Or.inr ⟨hGq, by grind⟩))⟩)
          · refine ⟨hxq, hyq, hxy, ?_⟩
            by_cases hxc : x = c0
            · subst hxc
              exact Or.inl ⟨hxv, hyv, hxy, Or.inr (Or.inr ⟨rfl, Or.inl ⟨trivial, Or.inr (Or.inr rfl)⟩⟩)⟩
            · exact Or.inr (Or.inr ⟨rfl, hqv, hxv, hxq.symm, Or.inl (Or.inr (Or.inr ⟨hGq, by grind⟩))⟩)
    · -- At most one of p, q is in [a, b, c]: triangle [a', b', c'] is intact in H!
      let a' := if a = q then p else a
      let b' := if b = q then p else b
      let c' := if c = q then p else c
      have hab_ne : a ≠ b := fun h => G.loopless a (h ▸ hab)
      have hbc_ne : b ≠ c := fun h => G.loopless b (h ▸ hbc)
      have hca_ne : c ≠ a := fun h => G.loopless c (h ▸ hca)
      have ha' : a' ∈ H.verts := by
        dsimp only [H, contractEdge, a']; split
        · exact (List.mem_erase_of_ne hpq).mpr hp
        · exact (List.mem_erase_of_ne ‹_›).mpr ha
      have hb' : b' ∈ H.verts := by
        dsimp only [H, contractEdge, b']; split
        · exact (List.mem_erase_of_ne hpq).mpr hp
        · exact (List.mem_erase_of_ne ‹_›).mpr hb
      have hc' : c' ∈ H.verts := by
        dsimp only [H, contractEdge, c']; split
        · exact (List.mem_erase_of_ne hpq).mpr hp
        · exact (List.mem_erase_of_ne ‹_›).mpr hc
      have ha'b' : H.adj a' b' := by
        dsimp only [H, contractEdge, a', b']
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hboth
        by_cases haq : a = q <;> by_cases hbq : b = q
        · exact False.elim (hab_ne (haq.trans hbq.symm))
        · subst haq; simp only [ite_true, hbq, ite_false]
          exact ⟨hpq, hbq, by grind, Or.inr (Or.inl ⟨trivial, hab⟩)⟩
        · subst hbq; simp only [haq, ite_false, ite_true]
          exact ⟨haq, hpq, by grind, Or.inr (Or.inr ⟨trivial, G.symm hab⟩)⟩
        · simp only [haq, hbq, ite_false]
          exact ⟨haq, hbq, hab_ne, Or.inl hab⟩
      have hb'c' : H.adj b' c' := by
        dsimp only [H, contractEdge, b', c']
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hboth
        by_cases hbq : b = q <;> by_cases hcq : c = q
        · exact False.elim (hbc_ne (hbq.trans hcq.symm))
        · subst hbq; simp only [ite_true, hcq, ite_false]
          exact ⟨hpq, hcq, by grind, Or.inr (Or.inl ⟨trivial, hbc⟩)⟩
        · subst hcq; simp only [hbq, ite_false, ite_true]
          exact ⟨hbq, hpq, by grind, Or.inr (Or.inr ⟨trivial, G.symm hbc⟩)⟩
        · simp only [hbq, hcq, ite_false]
          exact ⟨hbq, hcq, hbc_ne, Or.inl hbc⟩
      have hc'a' : H.adj c' a' := by
        dsimp only [H, contractEdge, c', a']
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hboth
        by_cases hcq : c = q <;> by_cases haq : a = q
        · exact False.elim (hca_ne (hcq.trans haq.symm))
        · subst hcq; simp only [ite_true, haq, ite_false]
          exact ⟨hpq, haq, by grind, Or.inr (Or.inl ⟨trivial, hca⟩)⟩
        · subst haq; simp only [hcq, ite_false, ite_true]
          exact ⟨hcq, hpq, by grind, Or.inr (Or.inr ⟨trivial, G.symm hca⟩)⟩
        · simp only [hcq, haq, ite_false]
          exact ⟨hcq, haq, hca_ne, Or.inl hca⟩
      let H' := GraphIso.deltaWyeGraph H v a' b' c' hvH ha' hb' hc'
      have hpG' : p ∈ G'.verts := by rw [hverts]; exact List.mem_cons_of_mem v hp
      have hadj_pq' : G'.adj p q := (hadj p q).mpr (Or.inr (Or.inr ⟨hadj_pq, hboth⟩))
      refine ⟨H', Or.inr (YDeltaStep.deltaWye H H' v a' b' c' hvH ha' hb' hc' ha'b' hb'c' hc'a'
        rfl (fun _ _ => Iff.rfl)),
        ReflTransGen.head (MinorStep.contractEdge G' p q hpG' hpq hadj_pq')
          (isMinor_of_subgraph_diff [(a', b'), (b', c'), (c', a')] ?_ ?_ ?_)⟩
      · intro x
        dsimp only [H', H, GraphIso.deltaWyeGraph, contractEdge]
        rw [mem_erase_iff_of_nodup G'.nodup, hverts, List.mem_cons, List.mem_cons,
          mem_erase_iff_of_nodup G.nodup]
        grind
      · intro x y hH'
        have ⟨hx, hy⟩ := H'.supported hH'
        dsimp only [H', H, GraphIso.deltaWyeGraph, contractEdge, a', b', c'] at hH' hx hy ⊢
        simp only [hadj, List.mem_cons, List.not_mem_nil, or_false] at hH' ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hboth
        have hav : a ≠ v := fun h => hv (h ▸ ha)
        have hbv : b ≠ v := fun h => hv (h ▸ hb)
        have hcv : c ≠ v := fun h => hv (h ▸ hc)
        have hqx : ∀ u, G.adj q u → u ≠ v := fun u hu => fun h => hv (h ▸ (G.supported hu).2)
        have hxv_adj : ∀ u, G.adj x u → x ≠ v := fun u hu => fun h => hv (h ▸ (G.supported hu).1)
        have hyv_adj : G.adj x y → y ≠ v := fun hu h => hv (h ▸ (G.supported hu).2)
        have hne_adj : ∀ u w, G.adj u w → u ≠ w := fun u _ hu h => G.loopless u (h ▸ hu)
        grind (splits := 30)
      · intro x y hC hnotH'
        dsimp only [H', H, GraphIso.deltaWyeGraph, contractEdge] at hC hnotH'
        simp only [hadj, List.mem_cons, List.not_mem_nil, or_false] at hC hnotH'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hboth
        have hne : x ≠ y := hC.2.2.1
        have htri_xy : (x = a' ∨ x = b' ∨ x = c') ∧ (y = a' ∨ y = b' ∨ y = c') := by
          dsimp only [a', b', c'] at hnotH' ⊢
          have hav : a ≠ v := fun h => hv (h ▸ ha)
          have hbv : b ≠ v := fun h => hv (h ▸ hb)
          have hcv : c ≠ v := fun h => hv (h ▸ hc)
          grind (splits := 30)
        rcases htri_xy with ⟨hxS, hyS⟩
        rcases hxS with hx | hx | hx <;> rcases hyS with hy | hy | hy
        · exact False.elim (hne (hx.trans hy.symm))
        · exact ⟨(a', b'), by simp, Or.inl ⟨hx, hy⟩⟩
        · exact ⟨(c', a'), by simp, Or.inr ⟨hx, hy⟩⟩
        · exact ⟨(a', b'), by simp, Or.inr ⟨hx, hy⟩⟩
        · exact False.elim (hne (hx.trans hy.symm))
        · exact ⟨(b', c'), by simp, Or.inl ⟨hx, hy⟩⟩
        · exact ⟨(c', a'), by simp, Or.inl ⟨hx, hy⟩⟩
        · exact ⟨(b', c'), by simp, Or.inr ⟨hx, hy⟩⟩
        · exact False.elim (hne (hx.trans hy.symm))

/-- One `MinorStep` commutes with one `YDeltaStep` in 0 or 1 step. -/
private theorem minorStep_ydeltaStep_commute
    (hfresh : ∀ l : List V, ∃ w, w ∉ l)
    {G G' H : ActiveGraph V} (hm : MinorStep G H) (hs : YDeltaStep G G') :
    ∃ H', (H = H' ∨ YDeltaStep H H') ∧ IsMinor H' G' := by
  cases hm with
  | iso e =>
    rcases e.transportYDeltaStep hfresh hs with ⟨H', hs', ⟨e'⟩⟩
    exact ⟨H', Or.inr hs', isMinor_of_iso e'⟩
  | delVertex u hu =>
    exact delVertex_ydeltaStep_commute u hu hs
  | delEdge p q =>
    exact delEdge_ydeltaStep_commute p q hs
  | contractEdge p q hp hpq hadj =>
    exact contractEdge_ydeltaStep_commute p q hp hpq hadj hs

/-- `IsMinor` commutes with one `YDeltaStep` in 0 or 1 step. -/
private theorem isMinor_ydeltaStep_commute
    (hfresh : ∀ l : List V, ∃ w, w ∉ l)
    {G G' H : ActiveGraph V} (hm : IsMinor H G) (hs : YDeltaStep G G') :
    ∃ H', (H = H' ∨ YDeltaStep H H') ∧ IsMinor H' G' := by
  induction hm generalizing G' with
  | refl => exact ⟨G', Or.inr hs, .refl⟩
  | head hm1 hmrest ih =>
    rcases minorStep_ydeltaStep_commute hfresh hm1 hs with ⟨G1', rfl | hs1, hmG1'⟩
    · exact ⟨_, Or.inl rfl, hmG1'.trans hmrest⟩
    · rcases ih hs1 with ⟨H', hH', hmH'⟩
      exact ⟨H', hH', hmG1'.trans hmH'⟩

/-- `IsMinor` commutes with any `YDeltaReachable` chain. -/
theorem isMinor_ydeltaReachable_commute
    (hfresh : ∀ l : List V, ∃ w, w ∉ l)
    {G G' H : ActiveGraph V} (hm : IsMinor H G) (hr : YDeltaReachable G G') :
    ∃ H', YDeltaReachable H H' ∧ IsMinor H' G' := by
  induction hr generalizing H with
  | refl => exact ⟨H, .refl, hm⟩
  | head hstep _ ih =>
    rcases isMinor_ydeltaStep_commute hfresh hm hstep with ⟨H1, rfl | hs1, hm1⟩
    · exact ih hm1
    · rcases ih hm1 with ⟨H2, hr2, hm2⟩
      exact ⟨H2, .head hs1 hr2, hm2⟩

omit [DecidableEq V] in
private theorem activeGraph_eq_empty_of_verts_nil {G : ActiveGraph V}
    (hv : G.verts = []) : G = ActiveGraph.empty := by
  cases G with
  | mk verts nodup adj symm loopless supported =>
    dsimp only at hv
    subst hv
    have hadj : adj = (ActiveGraph.empty : ActiveGraph V).adj := by
      funext x y
      apply propext
      constructor
      · intro h; exact False.elim (List.not_mem_nil (supported h).1)
      · intro h; exact False.elim h
    subst hadj
    rfl

private theorem minorStep_empty {H : ActiveGraph V} (hm : MinorStep ActiveGraph.empty H) :
    H = ActiveGraph.empty := by
  cases hm with
  | iso e =>
    apply activeGraph_eq_empty_of_verts_nil
    cases h : H.verts with
    | nil => rfl
    | cons w _ =>
      have : w ∈ H.verts := by rw [h]; simp
      have := e.inv_mem this
      cases this
  | delVertex u hu => cases hu
  | delEdge p q => exact activeGraph_eq_empty_of_verts_nil rfl
  | contractEdge p _ hp _ _ => cases hp

theorem isMinor_empty {H : ActiveGraph V} (hm : IsMinor H ActiveGraph.empty) :
    H = ActiveGraph.empty := by
  have aux : ∀ {G H : ActiveGraph V}, IsMinor H G → G = ActiveGraph.empty → H = ActiveGraph.empty := by
    intro G H h
    induction h with
    | refl => intro hG; exact hG
    | head hm1 _ ih =>
      intro hG; subst hG
      exact ih (minorStep_empty hm1)
  exact aux hm rfl

end Commutation

/-! ### Truemper's Minor-Closure Theorem & Obstruction Corollaries -/

/-- **Truemper's Minor-Closure Theorem**: Y-Δ / Δ-Y reducibility is closed under taking graph
minors (for any infinite vertex type supplying fresh vertices for Δ → Y moves). -/
theorem isYDeltaReducible_of_isMinor {V : Type u} [DecidableEq V]
    (hfresh : ∀ l : List V, ∃ w, w ∉ l)
    {H G : ActiveGraph V} (hm : IsMinor H G) (hred : IsYDeltaReducible G) :
    IsYDeltaReducible H := by
  rcases isMinor_ydeltaReachable_commute hfresh hm hred with ⟨H', hr, hm'⟩
  have hempty : H' = ActiveGraph.empty := isMinor_empty hm'
  subst hempty
  exact hr

/-- Every finite list of natural numbers omits some natural number (namely `1 + max`). -/
theorem exists_fresh_nat (l : List Nat) : ∃ w : Nat, w ∉ l := by
  refine ⟨l.foldr max 0 + 1, ?_⟩
  have hle : ∀ x ∈ l, x ≤ l.foldr max 0 := by
    induction l with
    | nil => intro _ h; cases h
    | cons a t ih =>
      intro x hx
      cases List.mem_cons.mp hx with
      | inl hxa => subst hxa; exact Nat.le_max_left _ _
      | inr hxt => exact Nat.le_trans (ih x hxt) (Nat.le_max_right _ _)
  intro hmem
  have := hle _ hmem
  omega

/-- **Petersen Family Minor Obstruction Theorem**: No graph containing any member of the
7-graph Petersen family as a minor is Y-Δ-Y-reducible. -/
theorem not_reducible_of_petersenFamily_minor {H G : ActiveGraph Nat}
    (hm : IsMinor H G) (hP : InPetersenFamily H) : ¬ IsYDeltaReducible G :=
  fun hred => inPetersenFamily_not_reducible hP (isYDeltaReducible_of_isMinor exists_fresh_nat hm hred)

/-- Any graph with $K_6$ as a minor is not Y-Δ-Y-reducible. -/
theorem not_reducible_of_k6_minor {G : ActiveGraph Nat}
    (hm : IsMinor (petersenGraph .k6) G) : ¬ IsYDeltaReducible G :=
  not_reducible_of_petersenFamily_minor hm ⟨.k6, ⟨GraphIso.refl _⟩⟩

/-- Any graph with the Petersen graph as a minor is not Y-Δ-Y-reducible. -/
theorem not_reducible_of_petersen_minor {G : ActiveGraph Nat}
    (hm : IsMinor (petersenGraph .petersen) G) : ¬ IsYDeltaReducible G :=
  not_reducible_of_petersenFamily_minor hm ⟨.petersen, ⟨GraphIso.refl _⟩⟩

end ReduceIt
