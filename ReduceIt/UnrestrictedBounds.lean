/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ReduceIt.TreewidthLune
import ReduceIt.OptimalYDelta

/-!
# Unrestricted Y-Δ / Δ-Y / SP Reduction Lower Bounds (`OPEN-UNRESTRICTED-N32`)

Standalone Lean 4 (v4.23.0) formalization of **Theorems 1, 2, 3, and 4**:

1. **Theorem 2 (Embedding-Free Treewidth Lower Bound & Exact Pure-Y-Δ Characterization)**:
   - `pureYD_preserves_tw_ge_4`: No SP or `Y-Δ` move can lower treewidth below `4`.
   - `pureYD_reducible_iff_tw_le_3`: `IsPureYDReducible G ↔ HasTreewidthLe G.toSimpleGraph 3`.
   - `deltay_count_ge_tw_sub_3`: Any unrestricted reduction of `G` with `¬ HasTreewidthLe G k`
     (`k ≥ 3`) requires at least `k - 2` `Δ-Y` moves and at least `k - 1` total `Y-Δ`/`Δ-Y` moves.

2. **Theorem 3 (Exact Unrestricted Wheel Formula `L_unrest(W_k) = k - 2`)**:
   - `wheelGraph_L_le : ∀ k ≥ 3, CanReduceIn (wheelGraph k) (k - 2)`
   - `wheelGraph_L_ge : ∀ k ≥ 3, ¬ CanReduceIn (wheelGraph k) (k - 3)` (and `k - 2 ≤ m`)

3. **Theorem 1 (Unrestricted Disjoint-Union Superadditivity)**:
   - `disjointUnion_L_ge`: `CanReduceIn (disjointUnion A B) k → ∃ kA kB, kA + kB ≤ k ∧ CanReduceIn A kA ∧ CanReduceIn B kB`

4. **Theorem 4 (Embedding-Free `Ω(n)` Lower Bound on Disjoint `W₄`-Packings & `G_{k×k}`)**:
   - `disjoint_copies_W4_L_ge`: Any graph containing `m` vertex-disjoint copies of `W₄` as a minor
     requires at least `2 * m` unrestricted `Y-Δ`/`Δ-Y` moves.
   - `gridGraph_L_ge`: `L_unrest(G_{k×k}) ≥ 2 * (k / 3)^2`.
-/

set_option autoImplicit false

namespace ReduceIt.UnrestrictedBounds

/-! ## Section 1: Theorem 2 (Treewidth Lower Bound & Exact Pure-Y-Δ Characterization) -/

section TreewidthBounds

open Classical
open TreewidthLune

/-- Any `FinGraph` with `n ≤ 1` vertices has treewidth `≤ k` for every `k : Nat`. -/
theorem hasTreewidthLe_of_n_le_one (G : FinGraph) (hn : G.n ≤ 1) (k : Nat) :
    HasTreewidthLe G.toSimpleGraph k := by
  rcases G with ⟨n, adj, symm, loopless⟩
  simp only at hn
  cases n with
  | zero =>
      refine ⟨⟨.node [] [],
        (BagTree.allNodup_node [] []).mpr ⟨List.nodup_nil, fun _ hm => (by cases hm)⟩,
        (BagTree.rip_node [] []).mpr ⟨fun _ hm => (by cases hm), fun _ _ hm => (by cases hm), fun _ i => Fin.elim0 i⟩,
        fun v => Fin.elim0 v,
        fun u _ _ => Fin.elim0 u⟩,
        (BagTree.widthLe_node k [] []).mpr ⟨by simp, fun _ hm => (by cases hm)⟩⟩
  | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0
      let v0 : Fin 1 := ⟨0, by omega⟩
      have hv_eq : ∀ v : Fin 1, v = v0 := fun v => Fin.ext (by omega)
      refine ⟨⟨.node [v0] [],
        (BagTree.allNodup_node [v0] []).mpr ⟨by simp, fun _ hm => (by cases hm)⟩,
        (BagTree.rip_node [v0] []).mpr ⟨fun _ hm => (by cases hm), fun _ _ hm => (by cases hm), fun _ i => Fin.elim0 i⟩,
        fun v => (BagTree.inTree_node v [v0] []).mpr (Or.inl (by simp [hv_eq v])),
        fun u v huv => by
          have : u = v := by rw [hv_eq u, hv_eq v]
          subst this
          exact absurd huv loopless⟩,
        (BagTree.widthLe_node k [v0] []).mpr ⟨by simp, fun _ hm => (by cases hm)⟩⟩

/-- General helper: if `G0` on `Fin m` has treewidth `≤ k`, and `Gopt` on `Option (Fin m)`
    adds vertex `none` whose neighbors lie in a nodup clique `N'` of `G0` with
    `N'.length ≤ 3` and `N'.length ≤ k`, then `Gopt` has treewidth `≤ k`. -/
private theorem tw_le_add_vertex_on_clique_le_3 {m k : Nat}
    {G0 : SimpleGraph (Fin m)} {Gopt : SimpleGraph (Option (Fin m))}
    (hG0 : HasTreewidthLe G0 k)
    (hsub : ∀ i j : Fin m, Gopt.adj (some i) (some j) → G0.adj i j)
    (N' : List (Fin m)) (hN'_nd : N'.Nodup)
    (hN'_len3 : N'.length ≤ 3) (hN'_lenk : N'.length ≤ k)
    (hN'_nb : ∀ i : Fin m, Gopt.adj none (some i) → i ∈ N')
    (hN'_clique : ∀ i j : Fin m, i ∈ N' → j ∈ N' → i ≠ j → G0.adj i j) :
    HasTreewidthLe Gopt k := by
  have hinj : ∀ x y : Fin m, (some x : Option (Fin m)) = some y → x = y :=
    fun _ _ h => Option.some.inj h
  match hN'eq : N' with
  | [] =>
      rcases hG0 with ⟨td, hw⟩
      let t0 := td.tree.map Option.some
      cases ht0 : t0 with
      | node rb rcs =>
          let t1 : BagTree (Option (Fin m)) := .node rb (.node [none] [] :: rcs)
          have ht0_rip : (BagTree.node rb rcs).RIP := by
            rw [← ht0]; exact BagTree.rip_map Option.some hinj td.rip
          have ht0_rip' := (BagTree.rip_node rb rcs).mp ht0_rip
          have ht0_nd : (BagTree.node rb rcs).AllNodup := by
            rw [← ht0]; exact BagTree.allNodup_map Option.some hinj td.allNodup
          have ht0_nd' := (BagTree.allNodup_node rb rcs).mp ht0_nd
          have ht0_w : (BagTree.node rb rcs).WidthLe k := by
            rw [← ht0]; exact BagTree.widthLe_map Option.some hw
          have ht0_w' := (BagTree.widthLe_node k rb rcs).mp ht0_w
          have hno_none : ¬ (BagTree.node rb rcs).InTree none := by
            rw [← ht0]; intro h
            rcases (BagTree.inTree_map_iff Option.some).mp h with ⟨_, _, hne⟩
            exact Option.noConfusion hne
          refine ⟨⟨t1, ?_, ?_, ?_, ?_⟩, ?_⟩
          · rw [BagTree.allNodup_node]
            refine ⟨ht0_nd'.1, fun c hc => ?_⟩
            cases hc with
            | head => rw [BagTree.allNodup_node]; exact ⟨by simp, fun _ h => (by cases h)⟩
            | tail _ hm => exact ht0_nd'.2 c hm
          · rw [BagTree.rip_node]
            refine ⟨?_, ?_, ?_⟩
            · intro c hc
              cases hc with
              | head =>
                  rw [BagTree.rip_node]
                  exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ i => Fin.elim0 i⟩
              | tail _ hm => exact ht0_rip'.1 c hm
            · intro x c hc hx hxc
              cases hc with
              | head =>
                  rw [BagTree.inTree_node] at hxc
                  rcases hxc with h | ⟨_, hnil, _⟩
                  · exact h
                  · cases hnil
              | tail _ hm => exact ht0_rip'.2.1 x c hm hx hxc
            · intro x i j hij hi hj
              cases i using Fin.cases with
              | zero =>
                  cases j using Fin.cases with
                  | zero => exact absurd rfl hij
                  | succ j' =>
                      change BagTree.InTree x (.node [none] []) at hi
                      rw [BagTree.inTree_node] at hi
                      rcases hi with h | ⟨_, hnil, _⟩
                      · simp at h; subst h
                        exact absurd ((BagTree.inTree_node none rb rcs).mpr
                          (Or.inr ⟨rcs[j'], List.getElem_mem j'.isLt, hj⟩)) hno_none
                      · cases hnil
              | succ i' =>
                  cases j using Fin.cases with
                  | zero =>
                      change BagTree.InTree x (.node [none] []) at hj
                      rw [BagTree.inTree_node] at hj
                      rcases hj with h | ⟨_, hnil, _⟩
                      · simp at h; subst h
                        exact absurd ((BagTree.inTree_node none rb rcs).mpr
                          (Or.inr ⟨rcs[i'], List.getElem_mem i'.isLt, hi⟩)) hno_none
                      · cases hnil
                  | succ j' =>
                      exact ht0_rip'.2.2 x i' j' (fun h => hij (congrArg Fin.succ h)) hi hj
          · intro x
            rw [BagTree.inTree_node]
            cases x with
            | none =>
                exact Or.inr ⟨.node [none] [], List.Mem.head _,
                  (BagTree.inTree_node none [none] []).mpr (Or.inl (by simp))⟩
            | some i =>
                have hi := BagTree.inTree_map Option.some (td.coverVert i)
                change t0.InTree (some i) at hi
                rw [ht0, BagTree.inTree_node] at hi
                rcases hi with h | ⟨c, hc, hci⟩
                · exact Or.inl h
                · exact Or.inr ⟨c, List.Mem.tail _ hc, hci⟩
          · intro x y hxy
            rw [BagTree.hasPair_node]
            cases x with
            | none =>
                cases y with
                | none => exact absurd hxy Gopt.loopless
                | some j =>
                    have hj := hN'_nb j hxy
                    cases hj
            | some i =>
                cases y with
                | none =>
                    have hi := hN'_nb i (Gopt.symm hxy)
                    cases hi
                | some j =>
                    have hp := BagTree.hasPair_map Option.some (td.coverEdge i j (hsub i j hxy))
                    change t0.HasPair (some i) (some j) at hp
                    rw [ht0, BagTree.hasPair_node] at hp
                    rcases hp with h | ⟨c, hc, hpc⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨c, List.Mem.tail _ hc, hpc⟩
          · rw [BagTree.widthLe_node]
            refine ⟨ht0_w'.1, fun c hc => ?_⟩
            cases hc with
            | head => rw [BagTree.widthLe_node]; exact ⟨by simp, fun _ h => by cases h⟩
            | tail _ hm => exact ht0_w'.2 c hm
  | [a] =>
      rcases hG0 with ⟨td, hw⟩
      have hk1 : 1 ≤ k := by simpa using hN'_lenk
      let t0 := td.tree.map Option.some
      have ht0_no_none : ¬ t0.InTree none := by
        intro h; rcases (BagTree.inTree_map_iff Option.some).mp h with ⟨_, _, hne⟩
        exact Option.noConfusion hne
      let leaf : List (Option (Fin m)) := [some a, none]
      let P : List (Option (Fin m)) → Bool := fun bag => decide (some a ∈ bag)
      have hP_sub : ∀ bag x, P bag = true → x ∈ leaf → x ≠ none → x ∈ bag := by
        intro bag x hPb hxl hxne
        have ha : some a ∈ bag := of_decide_eq_true hPb
        simp only [leaf, List.mem_cons, List.not_mem_nil, or_false] at hxl
        rcases hxl with rfl | rfl
        · exact ha
        · exact absurd rfl hxne
      have hex : t0.ExistsBag (fun bag => P bag = true) := by
        have ha_in : t0.InTree (some a) := BagTree.inTree_map Option.some (td.coverVert a)
        have hconv : ∀ {t : BagTree (Option (Fin m))},
            t.InTree (some a) → t.ExistsBag (fun bag => P bag = true) := by
          intro t
          induction t using BagTree.ind with
          | node bg cs ih_t =>
              intro h
              rw [BagTree.inTree_node] at h
              rw [BagTree.existsBag_node]
              rcases h with h | ⟨c, hc, hca⟩
              · exact Or.inl (decide_eq_true h)
              · exact Or.inr ⟨c, hc, ih_t c hc hca⟩
        exact hconv ha_in
      have hdone := attachOnce_done_of_existsBag P leaf t0 hex
      have hspec := attachOnce_spec P leaf none hP_sub t0 ht0_no_none
      refine ⟨⟨(attachOnce P leaf t0).1,
        attachOnce_allNodup P leaf (by simp [leaf]) t0 (BagTree.allNodup_map Option.some hinj td.allNodup),
        attachOnce_rip P leaf none hP_sub t0 (BagTree.rip_map Option.some hinj td.rip) ht0_no_none,
        ?_, ?_⟩,
        attachOnce_widthLe P leaf (by simp [leaf]; omega) t0 (BagTree.widthLe_map Option.some hw)⟩
      · intro x
        cases x with
        | none => exact (hspec.2.1 hdone).mpr (by simp [leaf])
        | some i => exact (hspec.1 (some i) (by simp)).mpr (BagTree.inTree_map Option.some (td.coverVert i))
      · intro x y hxy
        cases x with
        | none =>
            cases y with
            | none => exact absurd hxy Gopt.loopless
            | some j =>
                have hj := hN'_nb j hxy
                simp at hj; subst hj
                exact attachOnce_hasPair_leaf P leaf (by simp [leaf]) (by simp [leaf]) t0 hdone
        | some i =>
            cases y with
            | none =>
                have hi := hN'_nb i (Gopt.symm hxy)
                simp at hi; subst hi
                exact attachOnce_hasPair_leaf P leaf (by simp [leaf]) (by simp [leaf]) t0 hdone
            | some j =>
                exact attachOnce_hasPair_old P leaf t0
                  (BagTree.hasPair_map Option.some (td.coverEdge i j (hsub i j hxy)))
  | [a, b] =>
      rcases hG0 with ⟨td, hw⟩
      have hk2 : 2 ≤ k := by simpa using hN'_lenk
      have hab_ne : a ≠ b := fun h => (List.nodup_cons.mp hN'_nd).1 (by simp [h])
      have hab_adj : G0.adj a b := hN'_clique a b (by simp) (by simp) hab_ne
      let t0 := td.tree.map Option.some
      have ht0_no_none : ¬ t0.InTree none := by
        intro h; rcases (BagTree.inTree_map_iff Option.some).mp h with ⟨_, _, hne⟩
        exact Option.noConfusion hne
      let leaf : List (Option (Fin m)) := [some a, some b, none]
      let P : List (Option (Fin m)) → Bool := fun bag => decide (some a ∈ bag ∧ some b ∈ bag)
      have hP_sub : ∀ bag x, P bag = true → x ∈ leaf → x ≠ none → x ∈ bag := by
        intro bag x hPb hxl hxne
        have hm : some a ∈ bag ∧ some b ∈ bag := of_decide_eq_true hPb
        simp only [leaf, List.mem_cons, List.not_mem_nil, or_false] at hxl
        rcases hxl with rfl | rfl | rfl
        · exact hm.1
        · exact hm.2
        · exact absurd rfl hxne
      have hex : t0.ExistsBag (fun bag => P bag = true) := by
        have hp0 : t0.HasPair (some a) (some b) :=
          BagTree.hasPair_map Option.some (td.coverEdge a b hab_adj)
        have hconv : ∀ {t : BagTree (Option (Fin m))},
            t.HasPair (some a) (some b) → t.ExistsBag (fun bag => P bag = true) := by
          intro t
          induction t using BagTree.ind with
          | node bg cs ih_t =>
              intro h
              rw [BagTree.hasPair_node] at h
              rw [BagTree.existsBag_node]
              rcases h with h | ⟨c, hc, hpc⟩
              · exact Or.inl (decide_eq_true h)
              · exact Or.inr ⟨c, hc, ih_t c hc hpc⟩
        exact hconv hp0
      have hdone := attachOnce_done_of_existsBag P leaf t0 hex
      have hspec := attachOnce_spec P leaf none hP_sub t0 ht0_no_none
      refine ⟨⟨(attachOnce P leaf t0).1,
        attachOnce_allNodup P leaf (by simp [leaf, hab_ne]) t0
          (BagTree.allNodup_map Option.some hinj td.allNodup),
        attachOnce_rip P leaf none hP_sub t0
          (BagTree.rip_map Option.some hinj td.rip) ht0_no_none,
        ?_, ?_⟩,
        attachOnce_widthLe P leaf (by simp [leaf]; omega) t0 (BagTree.widthLe_map Option.some hw)⟩
      · intro x
        cases x with
        | none => exact (hspec.2.1 hdone).mpr (by simp [leaf])
        | some i => exact (hspec.1 (some i) (by simp)).mpr (BagTree.inTree_map Option.some (td.coverVert i))
      · intro x y hxy
        cases x with
        | none =>
            cases y with
            | none => exact absurd hxy Gopt.loopless
            | some j =>
                have hj := hN'_nb j hxy
                simp at hj
                have hjl : some j ∈ leaf := by rcases hj with rfl | rfl <;> simp [leaf]
                exact attachOnce_hasPair_leaf P leaf (by simp [leaf]) hjl t0 hdone
        | some i =>
            cases y with
            | none =>
                have hi := hN'_nb i (Gopt.symm hxy)
                simp at hi
                have hil : some i ∈ leaf := by rcases hi with rfl | rfl <;> simp [leaf]
                exact attachOnce_hasPair_leaf P leaf hil (by simp [leaf]) t0 hdone
            | some j =>
                exact attachOnce_hasPair_old P leaf t0
                  (BagTree.hasPair_map Option.some (td.coverEdge i j (hsub i j hxy)))
  | [a, b, c] =>
      have hk3 : 3 ≤ k := by simpa using hN'_lenk
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hN'_nd).1 (by simp [h])
      have hac : a ≠ c := fun h => (List.nodup_cons.mp hN'_nd).1 (by simp [h])
      have hbc : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hN'_nd).2).1 (by simp [h])
      have htri : G0.IsTriangle a b c :=
        ⟨hN'_clique a b (by simp) (by simp) hab,
         hN'_clique b c (by simp) (by simp) hbc,
         hN'_clique c a (by simp) (by simp) hac.symm⟩
      exact tw_le_add_vertex_on_clique3 hk3 hG0 htri Gopt hsub
        (fun i hi => by
          have hmem := hN'_nb i hi
          simpa using hmem)
  | _ :: _ :: _ :: _ :: _ =>
      simp at hN'_len3

/-- Helper: deduplicate a list while preserving membership and not increasing length. -/
private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => if a ∈ dedupList t then dedupList t else a :: dedupList t

private theorem mem_dedupList {α : Type} [DecidableEq α] {a : α} {l : List α} :
    a ∈ dedupList l ↔ a ∈ l := by
  induction l generalizing a with
  | nil => simp [dedupList]
  | cons b t ih =>
      simp only [dedupList]
      split
      · rename_i hb
        rw [ih]
        have hbt : b ∈ t := ih.mp hb
        constructor
        · exact List.mem_cons_of_mem b
        · intro h; rcases List.mem_cons.mp h with rfl | ht; exact hbt; exact ht
      · simp [ih]

private theorem nodup_dedupList {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList]
  | cons b t ih =>
      simp only [dedupList]
      split
      · exact ih
      · rename_i hnot
        exact List.nodup_cons.mpr ⟨hnot, ih⟩

private theorem length_dedupList_le {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupList]
  | cons b t ih =>
      simp only [dedupList]
      split
      · exact Nat.le_trans ih (Nat.le_succ _)
      · exact Nat.succ_le_succ ih

/-- Core inverse treewidth lemma for `elimVertex`:
    If vertex `v` in `G` has neighbors contained in a list `L` of length `≤ 3` and `≤ k`,
    and `elimVertex G hn v` has treewidth `≤ k`, then `G` has treewidth `≤ k`. -/
theorem tw_le_of_elimVertex_inv {m k : Nat} (G : FinGraph) (hn : G.n = m + 1)
    (v : Fin (m + 1)) (L : List (Fin (m + 1)))
    (hL3 : L.length ≤ 3) (hLk : L.length ≤ k)
    (hnb : ∀ u : Fin (m + 1), G.adj (hn ▸ v) (hn ▸ u) → u ∈ L)
    (hG' : HasTreewidthLe (elimVertex G hn v).toSimpleGraph k) :
    HasTreewidthLe G.toSimpleGraph k := by
  rcases G with ⟨n, adj, symm, loopless⟩
  simp only at hn
  subst hn
  let G0 : SimpleGraph (Fin m) := (elimVertex (FinGraph.mk (m + 1) adj symm loopless) rfl v).toSimpleGraph
  let Gopt : SimpleGraph (Option (Fin m)) := {
    adj := fun x y =>
      match x, y with
      | none, none => False
      | none, some i => adj v (skipIdx v i)
      | some i, none => adj (skipIdx v i) v
      | some i, some j => adj (skipIdx v i) (skipIdx v j)
    symm := by
      intro x y h
      cases x <;> cases y
      · exact h
      · exact symm h
      · exact symm h
      · exact symm h
    loopless := by
      intro x h
      cases x with
      | none => exact h
      | some i => exact loopless h
  }
  have iso : GraphIso Gopt (FinGraph.mk (m + 1) adj symm loopless).toSimpleGraph := {
    toFun := fun o => match o with | none => v | some i => skipIdx v i
    invFun := fun x => if h : x = v then none else some (unskipIdx v x h)
    left_inv := fun o => by
      cases o with
      | none => simp
      | some i =>
          have hne : skipIdx v i ≠ v := skipIdx_ne v i
          simp [hne, unskipIdx_skipIdx]
    right_inv := fun x => by
      by_cases h : x = v
      · simp [h]
      · simp [h, skipIdx_unskipIdx]
    map_adj := fun x y => by
      cases x <;> cases y <;> simp [Gopt, FinGraph.toSimpleGraph]
      exact loopless
  }
  apply hasTreewidthLe_of_iso iso
  -- Filter `L` to actual neighbors of `v` and deduplicate
  let L_act : List (Fin (m + 1)) := dedupList (L.filter (fun u => decide (adj v u)))
  have hL_act_nd : L_act.Nodup := nodup_dedupList _
  have hL_act_len : L_act.length ≤ L.length :=
    Nat.le_trans (length_dedupList_le _) (List.length_filter_le _ _)
  have hL_act_adj : ∀ u ∈ L_act, adj v u := by
    intro u hu
    have hf := (mem_dedupList.mp hu)
    exact of_decide_eq_true (List.mem_filter.mp hf).2
  have hv_not : v ∉ L_act := fun hv => loopless (hL_act_adj v hv)
  let N' : List (Fin m) := L_act.attach.map (fun ⟨x, hx⟩ => unskipIdx v x (fun h => hv_not (h ▸ hx)))
  have hN'_len_eq : N'.length = L_act.length := by simp [N']
  have hN'_nd : N'.Nodup := by
    refine BagTree.nodup_map_inj _ ?_ (nodup_attach_of_nodup hL_act_nd)
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have := congrArg (skipIdx v) hxy
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx] at this
    exact Subtype.ext this
  refine tw_le_add_vertex_on_clique_le_3 hG' (fun _ _ h => Or.inl h) N' hN'_nd
    (by omega) (by omega) ?_ ?_
  · intro i hi
    have hmemL : skipIdx v i ∈ L := hnb (skipIdx v i) hi
    have hmemAct : skipIdx v i ∈ L_act :=
      mem_dedupList.mpr (List.mem_filter.mpr ⟨hmemL, decide_eq_true hi⟩)
    exact List.mem_map.mpr ⟨⟨skipIdx v i, hmemAct⟩, List.mem_attach _ _, unskipIdx_skipIdx v i⟩
  · intro i j hi hj hne
    rcases List.mem_map.mp hi with ⟨⟨x, hx⟩, _, rfl⟩
    rcases List.mem_map.mp hj with ⟨⟨y, hy⟩, _, rfl⟩
    refine Or.inr ⟨hne, ?_, ?_⟩
    · rw [skipIdx_unskipIdx]; exact hL_act_adj x hx
    · rw [skipIdx_unskipIdx]; exact hL_act_adj y hy

/-- Inverse treewidth preservation for `IsSPMove` (valid for all `k ≥ 2`). -/
theorem tw_le_of_spMove_inv {G G' : FinGraph} {k : Nat} (hk : 2 ≤ k)
    (hmove : IsSPMove G G') (hG' : HasTreewidthLe G'.toSimpleGraph k) :
    HasTreewidthLe G.toSimpleGraph k := by
  cases hmove with
  | deg0 G hn v hdeg =>
      exact tw_le_of_elimVertex_inv G hn v [] (by simp) (by simp)
        (fun u hu => absurd hu (hdeg u)) hG'
  | deg1 G hn v a hdeg =>
      exact tw_le_of_elimVertex_inv G hn v [a] (by simp) (by simp; omega)
        (fun u hu => by simp [hdeg u hu]) hG'
  | deg2 G hn v a b hdeg =>
      exact tw_le_of_elimVertex_inv G hn v [a, b] (by simp) (by simp; omega)
        (fun u hu => by simpa using hdeg u hu) hG'

/-- Inverse treewidth preservation for `IsYDeltaMove` (valid for all `k ≥ 3`). -/
theorem tw_le_of_yDeltaMove_inv {G G' : FinGraph} {k : Nat} (hk : 3 ≤ k)
    (hmove : IsYDeltaMove G G') (hG' : HasTreewidthLe G'.toSimpleGraph k) :
    HasTreewidthLe G.toSimpleGraph k := by
  cases hmove with
  | deg3 G hn v a b c hdeg =>
      exact tw_le_of_elimVertex_inv G hn v [a, b, c] (by simp) (by simp; omega)
        (fun u hu => by simpa using hdeg u hu) hG'

/-- `Δ-Y` transformation on a `FinGraph` at triangle `(a, b, c)`:
    vertex `0` is the new degree-3 vertex, and vertex `i + 1` corresponds to `i : Fin G.n`. -/
def deltaYFinGraph (G : FinGraph) (a b c : Fin G.n) : FinGraph where
  n := G.n + 1
  adj i j :=
    let toOpt : Fin (G.n + 1) → Option (Fin G.n) := fun x =>
      if h : x.val = 0 then none else some ⟨x.val - 1, by omega⟩
    (deltaYGraph G.toSimpleGraph a b c).adj (toOpt i) (toOpt j)
  symm h := (deltaYGraph G.toSimpleGraph a b c).symm h
  loopless h := (deltaYGraph G.toSimpleGraph a b c).loopless h

/-- `deltaYFinGraph G a b c` is isomorphic to `deltaYGraph G.toSimpleGraph a b c`. -/
def deltaYFinGraphIso (G : FinGraph) (a b c : Fin G.n) :
    GraphIso (deltaYFinGraph G a b c).toSimpleGraph (deltaYGraph G.toSimpleGraph a b c) where
  toFun x := if h : x.val = 0 then none else some ⟨x.val - 1, by have hlt : x.val < G.n + 1 := x.isLt; omega⟩
  invFun o := match o with | none => ⟨0, Nat.zero_lt_succ _⟩ | some i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  left_inv x := by
    by_cases h : x.val = 0
    · simp only [h, ↓reduceDIte]; exact Fin.ext h.symm
    · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega
  right_inv o := by
    cases o with
    | none => simp
    | some i => simp
  map_adj _ _ := Iff.rfl

/-- One-step `Δ-Y` move on `FinGraph`. -/
inductive IsDeltaYMove : FinGraph → FinGraph → Prop where
  | tri (G : FinGraph) (a b c : Fin G.n) (htri : G.toSimpleGraph.IsTriangle a b c) :
      IsDeltaYMove G (deltaYFinGraph G a b c)

/-- Inverse treewidth bound for `IsDeltaYMove`: a `Δ-Y` move can lower treewidth by at most `1`. -/
theorem tw_le_of_deltaYMove_inv {G G' : FinGraph} {k : Nat}
    (hmove : IsDeltaYMove G G') (hG' : HasTreewidthLe G'.toSimpleGraph k) :
    HasTreewidthLe G.toSimpleGraph (k + 1) := by
  cases hmove with
  | tri a b c _ =>
      have hdy : HasTreewidthLe (deltaYGraph G.toSimpleGraph a b c) k :=
        hasTreewidthLe_of_iso (deltaYFinGraphIso G a b c) hG'
      have hy : HasTreewidthLe (yDeltaGraph (deltaYGraph G.toSimpleGraph a b c) a b c) (k + 1) :=
        tw_le_of_yDelta (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hdy
      have hsub : G.toSimpleGraph.IsSubgraph (yDeltaGraph (deltaYGraph G.toSimpleGraph a b c) a b c) := by
        intro x y hxy
        by_cases htriEdge :
            (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
            (x = b ∧ y = c) ∨ (x = c ∧ y = b) ∨
            (x = c ∧ y = a) ∨ (x = a ∧ y = c)
        · have hne : x ≠ y := fun h => G.loopless (h ▸ hxy)
          right
          rcases htriEdge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hne, Or.inl rfl, Or.inr (Or.inl rfl)⟩
          · exact ⟨hne, Or.inr (Or.inl rfl), Or.inl rfl⟩
          · exact ⟨hne, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
          · exact ⟨hne, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
          · exact ⟨hne, Or.inr (Or.inr rfl), Or.inl rfl⟩
          · exact ⟨hne, Or.inl rfl, Or.inr (Or.inr rfl)⟩
        · exact Or.inl ⟨hxy, htriEdge⟩
      exact hasTreewidthLe_of_subgraph hsub hy

/-- Pure `Y-Δ` + SP reduction sequence on `FinGraph` (zero `Δ-Y` moves), counting `Y-Δ` moves. -/
inductive PureYDReduction : FinGraph → FinGraph → Nat → Prop where
  | refl (G : FinGraph) : PureYDReduction G G 0
  | step_sp {G G₁ G₂ : FinGraph} {yd : Nat}
      (hmove : IsSPMove G G₁) (hrest : PureYDReduction G₁ G₂ yd) :
      PureYDReduction G G₂ yd
  | step_yDelta {G G₁ G₂ : FinGraph} {yd : Nat}
      (hmove : IsYDeltaMove G G₁) (hrest : PureYDReduction G₁ G₂ yd) :
      PureYDReduction G G₂ (yd + 1)

/-- A `FinGraph` is pure-`Y-Δ`-reducible if SP + `Y-Δ` moves (zero `Δ-Y`) reduce it to `≤ 1` vertex. -/
def IsPureYDReducible (G : FinGraph) : Prop :=
  ∃ (G_end : FinGraph) (yd : Nat), G_end.n ≤ 1 ∧ PureYDReduction G G_end yd

/-- Unrestricted reduction sequence on `FinGraph` allowing SP, `Y-Δ`, and `Δ-Y` moves,
    tracking `yd` (`Y-Δ` count) and `dy` (`Δ-Y` count). -/
inductive UnrestrictedReduction : FinGraph → FinGraph → Nat → Nat → Prop where
  | refl (G : FinGraph) : UnrestrictedReduction G G 0 0
  | step_sp {G G₁ G₂ : FinGraph} {yd dy : Nat}
      (hmove : IsSPMove G G₁) (hrest : UnrestrictedReduction G₁ G₂ yd dy) :
      UnrestrictedReduction G G₂ yd dy
  | step_yDelta {G G₁ G₂ : FinGraph} {yd dy : Nat}
      (hmove : IsYDeltaMove G G₁) (hrest : UnrestrictedReduction G₁ G₂ yd dy) :
      UnrestrictedReduction G G₂ (yd + 1) dy
  | step_deltaY {G G₁ G₂ : FinGraph} {yd dy : Nat}
      (hmove : IsDeltaYMove G G₁) (hrest : UnrestrictedReduction G₁ G₂ yd dy) :
      UnrestrictedReduction G G₂ yd (dy + 1)

/-- **Theorem 2a (`pureYD_preserves_tw_ge_4`)**:
    No sequence of SP and `Y-Δ` moves can ever lower treewidth to `≤ k` (`k ≥ 3`)
    once `¬ HasTreewidthLe G k` (in particular, `tw ≥ 4` is preserved). -/
theorem pureYD_preserves_tw_ge_4 {G G' : FinGraph} {yd k : Nat}
    (hk : 3 ≤ k) (hred : PureYDReduction G G' yd)
    (hgt : ¬ HasTreewidthLe G.toSimpleGraph k) :
    ¬ HasTreewidthLe G'.toSimpleGraph k := by
  induction hred with
  | refl _ => exact hgt
  | step_sp hmove _ ih =>
      exact ih (fun h1 => hgt (tw_le_of_spMove_inv (by omega) hmove h1))
  | step_yDelta hmove _ ih =>
      exact ih (fun h1 => hgt (tw_le_of_yDeltaMove_inv hk hmove h1))

private theorem pureYDReduction_of_tw3Reduction {G G' : FinGraph} {s yd : Nat}
    (h : Tw3Reduction G G' s yd) : PureYDReduction G G' yd := by
  induction h with
  | refl G _ => exact PureYDReduction.refl G
  | step_sp _ hmove _ ih => exact PureYDReduction.step_sp hmove ih
  | step_yDelta _ hmove _ ih => exact PureYDReduction.step_yDelta hmove ih

/-- **Theorem 2b (Exact Pure-`Y-Δ` Characterization `pureYD_reducible_iff_tw_le_3`)**:
    A finite graph `G` is reducible by pure `Y-Δ` + SP (zero `Δ-Y` moves)
    **if and only if** `HasTreewidthLe G.toSimpleGraph 3`. -/
theorem pureYD_reducible_iff_tw_le_3 (G : FinGraph) :
    IsPureYDReducible G ↔ HasTreewidthLe G.toSimpleGraph 3 := by
  constructor
  · rintro ⟨G_end, yd, hend, hred⟩
    apply Classical.byContradiction
    intro hnot
    have hnot_end : ¬ HasTreewidthLe G_end.toSimpleGraph 3 :=
      pureYD_preserves_tw_ge_4 (Nat.le_refl 3) hred hnot
    exact hnot_end (hasTreewidthLe_of_n_le_one G_end hend 3)
  · intro htw
    rcases tw3_exact_reduction G.n G rfl htw with ⟨G_end, _, yd, hend, hred, _, _⟩
    exact ⟨G_end, yd, hend, pureYDReduction_of_tw3Reduction hred⟩

/-- Reverse treewidth propagation along any unrestricted reduction (from `m ≥ 3`). -/
theorem tw_le_of_unrestrictedReduction {G G' : FinGraph} {yd dy m : Nat}
    (hm : 3 ≤ m) (hred : UnrestrictedReduction G G' yd dy)
    (hG' : HasTreewidthLe G'.toSimpleGraph m) :
    HasTreewidthLe G.toSimpleGraph (m + dy) := by
  induction hred with
  | refl _ => simpa using hG'
  | step_sp hmove _ ih =>
      exact tw_le_of_spMove_inv (by omega) hmove (ih hG')
  | step_yDelta hmove _ ih =>
      exact tw_le_of_yDeltaMove_inv (by omega) hmove (ih hG')
  | step_deltaY hmove _ ih =>
      have h1 := tw_le_of_deltaYMove_inv hmove (ih hG')
      simpa [Nat.add_assoc] using h1

/-- Reverse treewidth propagation when `yd = 0` (no `Y-Δ` moves), valid from `m ≥ 2`. -/
private theorem tw_le_of_unrestrictedReduction_zero_yd {G G' : FinGraph} {yd dy m : Nat}
    (hm : 2 ≤ m) (hyd : yd = 0) (hred : UnrestrictedReduction G G' yd dy)
    (hG' : HasTreewidthLe G'.toSimpleGraph m) :
    HasTreewidthLe G.toSimpleGraph (m + dy) := by
  induction hred with
  | refl _ => simpa using hG'
  | step_sp hmove _ ih =>
      exact tw_le_of_spMove_inv (by omega) hmove (ih hyd hG')
  | step_yDelta _ _ _ => omega
  | step_deltaY hmove _ ih =>
      have h1 := tw_le_of_deltaYMove_inv hmove (ih hyd hG')
      simpa [Nat.add_assoc] using h1

/-- **Theorem 2c (`deltay_count_ge_tw_sub_3`)**:
    Any unrestricted reduction of `G` with `¬ HasTreewidthLe G k` (`k ≥ 3`) to `≤ 1` vertex
    requires at least `k - 2` `Δ-Y` moves and at least `k - 1` total `Y-Δ`/`Δ-Y` moves
    (i.e. `L_unrest(G) ≥ tw(G) - 2`). -/
theorem deltay_count_ge_tw_sub_3 {G G_end : FinGraph} {yd dy k : Nat}
    (hk : 3 ≤ k) (hend : G_end.n ≤ 1)
    (hred : UnrestrictedReduction G G_end yd dy)
    (hgt : ¬ HasTreewidthLe G.toSimpleGraph k) :
    k - 2 ≤ dy ∧ k - 1 ≤ yd + dy := by
  have hdy : k - 2 ≤ dy := by
    have htw : HasTreewidthLe G.toSimpleGraph (3 + dy) :=
      tw_le_of_unrestrictedReduction (Nat.le_refl 3) hred (hasTreewidthLe_of_n_le_one G_end hend 3)
    apply Classical.byContradiction
    intro hlt
    exact hgt (hasTreewidthLe_mono (by omega) htw)
  refine ⟨hdy, ?_⟩
  by_cases hyd : yd = 0
  · have htw2 : HasTreewidthLe G.toSimpleGraph (2 + dy) :=
      tw_le_of_unrestrictedReduction_zero_yd (Nat.le_refl 2) hyd hred
        (hasTreewidthLe_of_n_le_one G_end hend 2)
    apply Classical.byContradiction
    intro hlt
    exact hgt (hasTreewidthLe_mono (by omega) htw2)
  · omega

end TreewidthBounds

/-! ## Section 2: Theorem 3 (Exact Unrestricted Wheel Formula `L_unrest(W_k) = k - 2`) -/

section WheelFormula

open ReduceIt.OptimalYDelta

private theorem pairwise_range_lt (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hb
    omega

/-- Rim adjacency on the `k`-cycle `1, 2, ..., k` (`k ≥ 3`). -/
def isRimAdj (k x y : Nat) : Bool :=
  (1 ≤ x && x ≤ k && 1 ≤ y && y ≤ k) &&
  ((x + 1 == y) || (y + 1 == x) || (x == 1 && y == k) || (x == k && y == 1))

/-- Edge predicate for the wheel graph `W_k` on `{0, 1, ..., k}` (hub `0`, rim `1..k`). -/
def wheelEdge (k x y : Nat) : Bool :=
  (x == 0 && 1 ≤ y && y ≤ k) || (y == 0 && 1 ≤ x && x ≤ k) || isRimAdj k x y

private theorem isRimAdj_symm (k x y : Nat) : isRimAdj k x y = isRimAdj k y x := by
  have hiff : isRimAdj k x y = true ↔ isRimAdj k y x = true := by
    unfold isRimAdj
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  cases h1 : isRimAdj k x y <;> cases h2 : isRimAdj k y x
  · rfl
  · exact absurd (hiff.mpr h2) (by simp [h1])
  · exact absurd (hiff.mp h1) (by simp [h2])
  · rfl

private theorem wheelEdge_symm (k x y : Nat) : wheelEdge k x y = wheelEdge k y x := by
  unfold wheelEdge
  rw [isRimAdj_symm k x y]
  by_cases h1 : (x == 0 && 1 ≤ y && y ≤ k) = true <;>
  by_cases h2 : (y == 0 && 1 ≤ x && x ≤ k) = true <;>
  simp [h1, h2]

/-- The wheel graph `W_k` (`k ≥ 3`) on vertices `0, 1, ..., k` with hub `0` and rim `1..k`. -/
def wheelGraph (k : Nat) : Multigraph where
  verts := List.range (k + 1)
  sorted := pairwise_range_lt (k + 1)
  mult x y := if wheelEdge k x y then 1 else 0
  symm x y := by rw [wheelEdge_symm]
  supported x y hpos := by
    have he : wheelEdge k x y = true := by
      cases h : wheelEdge k x y
      · simp [h] at hpos
      · rfl
    simp only [List.mem_range]
    unfold wheelEdge isRimAdj at he
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
    rcases he with (⟨⟨rfl, _⟩, hy⟩ | ⟨⟨rfl, _⟩, hx⟩) | ⟨⟨⟨⟨_, hx⟩, _⟩, hy⟩, _⟩
    · omega
    · omega
    · omega

private theorem wheelEdge_iff {k x y : Nat} :
    wheelEdge k x y = true ↔
      (x = 0 ∧ 1 ≤ y ∧ y ≤ k) ∨
      (y = 0 ∧ 1 ≤ x ∧ x ≤ k) ∨
      ((1 ≤ x ∧ x ≤ k ∧ 1 ≤ y ∧ y ≤ k) ∧
        (x + 1 = y ∨ y + 1 = x ∨ (x = 1 ∧ y = k) ∨ (x = k ∧ y = 1))) := by
  unfold wheelEdge isRimAdj
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; omega
  · intro h; omega

private theorem wheelGraph_mult_eq_one_iff {k x y : Nat} :
    (wheelGraph k).mult x y = 1 ↔ wheelEdge k x y = true := by
  simp only [wheelGraph]
  cases wheelEdge k x y <;> simp

private theorem wheelGraph_mult_pos_iff {k x y : Nat} :
    0 < (wheelGraph k).mult x y ↔ wheelEdge k x y = true := by
  simp only [wheelGraph]
  cases wheelEdge k x y <;> simp

private theorem wheelGraph_mult_eq_zero_iff {k x y : Nat} :
    (wheelGraph k).mult x y = 0 ↔ wheelEdge k x y = false := by
  simp only [wheelGraph]
  cases wheelEdge k x y <;> simp

private theorem wheelGraph_three_eq_k4On : wheelGraph 3 = k4On 0 1 2 3 := by
  apply Multigraph.ext
  · intro x
    simp only [wheelGraph, k4On, List.mem_range, mem_insertSorted, List.mem_singleton]
    omega
  · intro x y
    simp only [wheelGraph, k4On]
    by_cases hx : x ≤ 3 <;> by_cases hy : y ≤ 3
    · have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
      rcases ‹x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3› with rfl | rfl | rfl | rfl <;>
      rcases ‹y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3› with rfl | rfl | rfl | rfl <;>
      decide
    · have hf : wheelEdge 3 x y = false := by
        cases h : wheelEdge 3 x y
        · rfl
        · rw [wheelEdge_iff] at h; omega
      simp [hf]; intro h; omega
    · have hf : wheelEdge 3 x y = false := by
        cases h : wheelEdge 3 x y
        · rfl
        · rw [wheelEdge_iff] at h; omega
      simp [hf]; intro h; omega
    · have hf : wheelEdge 3 x y = false := by
        cases h : wheelEdge 3 x y
        · rfl
        · rw [wheelEdge_iff] at h; omega
      simp [hf]; intro h; omega

/-- Helper: `wheelGraph (k + 1)` has `IsWye (k + 1) 0 1 k` for `k ≥ 3`. -/
private theorem wheelGraph_isWye_last {k : Nat} (hk : 3 ≤ k) :
    (wheelGraph (k + 1)).IsWye (k + 1) 0 1 k := by
  refine ⟨by simp [wheelGraph], by omega, by omega, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_⟩
  · rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; omega
  · rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; right; right; omega
  · rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; right; right; omega
  · intro z hz0 hz1 hzk
    rw [wheelGraph_mult_eq_zero_iff]
    cases h : wheelEdge (k + 1) (k + 1) z
    · rfl
    · rw [wheelEdge_iff] at h; omega

/-- Eliminating rim vertex `k + 1` via `Y-Δ` followed by two `parallelMerge`s turns `W_{k+1}`
    directly into `W_k` (for `k ≥ 3`). -/
private theorem wheelGraph_yDelta_last_spReach {k : Nat} (hk : 3 ≤ k) :
    SPReach ((wheelGraph (k + 1)).applyYDelta (k + 1) 0 1 k (wheelGraph_isWye_last hk))
      (wheelGraph k) := by
  let G0 := wheelGraph (k + 1)
  let hw := wheelGraph_isWye_last hk
  let G1 := G0.applyYDelta (k + 1) 0 1 k hw
  have h01 : 2 ≤ G1.mult 0 1 := by
    have hbase : G0.mult 0 1 = 1 := by
      rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; omega
    simp only [G1, Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
      Multigraph.deleteEdge]
    simp [hbase, show (0 : Nat) ≠ 1 by omega, show (1 : Nat) ≠ k by omega,
      show (0 : Nat) ≠ k by omega, show k ≠ 0 by omega]
  let G2 := G1.deleteEdge 0 1
  have h0k : 2 ≤ G2.mult 0 k := by
    have hbase : G0.mult 0 k = 1 := by
      rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; omega
    simp only [G2, G1, Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
      Multigraph.deleteEdge]
    simp [hbase, show (0 : Nat) ≠ 1 by omega, show k ≠ 1 by omega,
      show (0 : Nat) ≠ k by omega, show k ≠ 0 by omega]
  let G3 := G2.deleteEdge 0 k
  have hG3 : G3 = wheelGraph k := by
    apply Multigraph.ext
    · intro x
      simp only [G3, G2, G1, G0, Multigraph.applyYDelta, Multigraph.addEdge,
        Multigraph.deleteIsoVertex, Multigraph.deleteEdge, wheelGraph, mem_eraseSorted,
        List.mem_range]
      omega
    · intro x y
      simp only [G3, G2, G1, G0, Multigraph.applyYDelta, Multigraph.addEdge,
        Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
      by_cases hx : x = k + 1
      · rw [hx]
        have hf : wheelEdge k (k + 1) y = false := by
          cases h : wheelEdge k (k + 1) y
          · rfl
          · rw [wheelEdge_iff] at h; omega
        have hnot : k + 1 ∉ G3.verts := by
          simp [G3, G2, G1, G0, Multigraph.applyYDelta, Multigraph.addEdge,
            Multigraph.deleteIsoVertex, Multigraph.deleteEdge, mem_eraseSorted]
        have hz : G3.mult (k + 1) y = 0 := G3.mult_eq_zero_of_not_mem_left hnot
        simpa [G3, G2, G1, G0, Multigraph.applyYDelta, Multigraph.addEdge,
          Multigraph.deleteIsoVertex, Multigraph.deleteEdge, wheelGraph, hf] using hz
      · by_cases hy : y = k + 1
        · rw [hy]
          have hf : wheelEdge k x (k + 1) = false := by
            cases h : wheelEdge k x (k + 1)
            · rfl
            · rw [wheelEdge_iff] at h; omega
          have hnot : k + 1 ∉ G3.verts := by
            simp [G3, G2, G1, G0, Multigraph.applyYDelta, Multigraph.addEdge,
              Multigraph.deleteIsoVertex, Multigraph.deleteEdge, mem_eraseSorted]
          have hz : G3.mult x (k + 1) = 0 := G3.mult_eq_zero_of_not_mem_right hnot
          simpa [G3, G2, G1, G0, Multigraph.applyYDelta, Multigraph.addEdge,
            Multigraph.deleteIsoVertex, Multigraph.deleteEdge, wheelGraph, hf] using hz
        · by_cases h01' : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
          · rcases h01' with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
            · rw [hx0, hy1]
              have h1 : (wheelGraph (k + 1)).mult 0 1 = 1 := by
                rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; omega
              have h2 : (wheelGraph k).mult 0 1 = 1 := by
                rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; omega
              simp [h1, h2, show (0 : Nat) ≠ 1 by omega, show (1 : Nat) ≠ k by omega,
                show (0 : Nat) ≠ k by omega, show k ≠ 0 by omega]
            · rw [hx1, hy0]
              have h1 : (wheelGraph (k + 1)).mult 1 0 = 1 := by
                rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; omega
              have h2 : (wheelGraph k).mult 1 0 = 1 := by
                rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; omega
              simp [h1, h2, show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ k by omega,
                show (0 : Nat) ≠ k by omega, show k ≠ 0 by omega]
          · by_cases h0k' : (x = 0 ∧ y = k) ∨ (x = k ∧ y = 0)
            · rcases h0k' with ⟨hx0, hyk⟩ | ⟨hxk, hy0⟩
              · rw [hx0, hyk]
                have h1 : (wheelGraph (k + 1)).mult 0 k = 1 := by
                  rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; omega
                have h2 : (wheelGraph k).mult 0 k = 1 := by
                  rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; omega
                simp [h1, h2, show (0 : Nat) ≠ 1 by omega, show k ≠ 1 by omega,
                  show (0 : Nat) ≠ k by omega, show k ≠ 0 by omega]
              · rw [hxk, hy0]
                have h1 : (wheelGraph (k + 1)).mult k 0 = 1 := by
                  rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; omega
                have h2 : (wheelGraph k).mult k 0 = 1 := by
                  rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; omega
                simp [h1, h2, show (0 : Nat) ≠ 1 by omega, show k ≠ 1 by omega,
                  show k ≠ 0 by omega]
            · by_cases h1k' : (x = 1 ∧ y = k) ∨ (x = k ∧ y = 1)
              · rcases h1k' with ⟨hx1, hyk⟩ | ⟨hxk, hy1⟩
                · rw [hx1, hyk]
                  have h1 : (wheelGraph (k + 1)).mult 1 k = 0 := by
                    rw [wheelGraph_mult_eq_zero_iff]
                    cases h : wheelEdge (k + 1) 1 k
                    · rfl
                    · rw [wheelEdge_iff] at h; omega
                  have h2 : (wheelGraph k).mult 1 k = 1 := by
                    rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; right; right; omega
                  simp [h1, h2, show (1 : Nat) ≠ 0 by omega, show k ≠ 0 by omega,
                    show (1 : Nat) ≠ k by omega]
                · rw [hxk, hy1]
                  have h1 : (wheelGraph (k + 1)).mult k 1 = 0 := by
                    rw [wheelGraph_mult_eq_zero_iff]
                    cases h : wheelEdge (k + 1) k 1
                    · rfl
                    · rw [wheelEdge_iff] at h; omega
                  have h2 : (wheelGraph k).mult k 1 = 1 := by
                    rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; right; right; omega
                  simp [h1, h2, show (1 : Nat) ≠ 0 by omega, show k ≠ 0 by omega,
                    show k ≠ 1 by omega]
              · have hneq : (wheelGraph (k + 1)).mult x y = (wheelGraph k).mult x y := by
                  simp only [wheelGraph]
                  have he : wheelEdge (k + 1) x y = wheelEdge k x y := by
                    cases h1 : wheelEdge (k + 1) x y <;> cases h2 : wheelEdge k x y
                    · rfl
                    · rw [wheelEdge_iff] at h2
                      have : wheelEdge (k + 1) x y = true := by
                        rw [wheelEdge_iff]; omega
                      rw [this] at h1; cases h1
                    · rw [wheelEdge_iff] at h1
                      have : wheelEdge k x y = true := by
                        rw [wheelEdge_iff]; omega
                      rw [this] at h2; cases h2
                    · rfl
                  rw [he]
                simp [hx, hy, h01', h0k', h1k', hneq]
                omega
  refine SPReach.head (.parallelMerge G1 0 1 (by omega) h01) ?_
  refine SPReach.head (.parallelMerge G2 0 k (by omega) h0k) ?_
  change SPReach G3 (wheelGraph k)
  rw [hG3]
  exact SPReach.refl _

/-- Upper bound (pure `Y-Δ`): `W_k` reduces in `k - 2` pure `Y-Δ` moves for all `k ≥ 3`. -/
theorem wheelGraph_pureYD_le : ∀ (k : Nat), 3 ≤ k → CanReducePureYDIn (wheelGraph k) (k - 2)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, _ => by
      rw [wheelGraph_three_eq_k4On]
      exact k4On_canReducePureYDIn_1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | k + 4, _ => by
      have hk : 3 ≤ k + 3 := by omega
      have ih : CanReducePureYDIn (wheelGraph (k + 3)) ((k + 3) - 2) :=
        wheelGraph_pureYD_le (k + 3) hk
      have hsp := wheelGraph_yDelta_last_spReach hk
      have h1 : CanReducePureYDIn
          ((wheelGraph (k + 4)).applyYDelta (k + 4) 0 1 (k + 3) (wheelGraph_isWye_last hk))
          ((k + 3) - 2) :=
        canReducePureYDIn_of_spReach hsp ih
      have hstep : CanReducePureYDIn (wheelGraph (k + 4)) (((k + 3) - 2) + 1) :=
        CanReducePureYDIn.yd (.yDelta _ _ _ _ _ (wheelGraph_isWye_last hk)) h1
      simpa [show ((k + 3) - 2) + 1 = (k + 4) - 2 by omega] using hstep

/-- **Theorem 3 (Upper Bound)**: `L_unrest(W_k) ≤ k - 2` for all `k ≥ 3`. -/
theorem wheelGraph_L_le (k : Nat) (hk : 3 ≤ k) : CanReduceIn (wheelGraph k) (k - 2) :=
  canReduceIn_of_pureYD (wheelGraph_pureYD_le k hk)

/-- `W_k` (`k ≥ 3`) is SP-reduced (simple, `δ ≥ 3`, `numEdges > 0`). -/
theorem wheelGraph_isSPReduced (k : Nat) (hk : 3 ≤ k) : (wheelGraph k).IsSPReduced := by
  refine ⟨⟨fun u => ?_, fun u v => ?_⟩, ?_, ?_⟩
  · rw [wheelGraph_mult_eq_zero_iff]
    cases h : wheelEdge k u u
    · rfl
    · rw [wheelEdge_iff] at h; omega
  · simp only [wheelGraph]; split <;> omega
  · intro v hv
    simp only [wheelGraph, List.mem_range] at hv
    by_cases hv0 : v = 0
    · subst hv0
      exact deg_ge_3_of_nbrs (a := 1) (b := 2) (c := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; omega)
        (by rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; omega)
        (by rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; omega)
    · let p := if v = 1 then k else v - 1
      let q := if v = k then 1 else v + 1
      exact deg_ge_3_of_nbrs (a := 0) (b := p) (c := q)
        (by omega) (by simp only [p]; split <;> omega) (by simp only [q]; split <;> omega)
        (by simp only [p]; split <;> omega)
        (by simp only [p, q]; split <;> split <;> omega)
        (by simp only [q]; split <;> omega)
        (by rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; omega)
        (by rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; right; right; simp only [p]; split <;> omega)
        (by rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; right; right; simp only [q]; split <;> omega)
  · exact numEdges_pos_of_mult_pos (u := 0) (v := 1)
      (by rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; omega)

/-- Cyclic rotation of `W_k` (`k ≥ 3`) by `s` steps on the rim, fixing hub `0`. -/
private def rotRim (k s x : Nat) : Nat :=
  if x = 0 then 0 else ((x - 1 + s) % k) + 1

private theorem rotRim_mem {k s x : Nat} (hk : 1 ≤ k) (_hx : x < k + 1) :
    rotRim k s x < k + 1 := by
  unfold rotRim
  split
  · omega
  · have := Nat.mod_lt (x - 1 + s) (by omega : 0 < k)
    omega

private theorem rotRim_inv {k s x : Nat} (hk : 1 ≤ k) (hx : x < k + 1) :
    rotRim k (k - s % k) (rotRim k s x) = x := by
  unfold rotRim
  by_cases hx0 : x = 0
  · simp [hx0]
  · simp only [hx0, ↓reduceIte]
    have hne0 : ((x - 1 + s) % k) + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [hne0, ↓reduceIte, Nat.add_sub_cancel]
    have hmod : ((x - 1 + s) % k + (k - s % k)) % k = (x - 1) % k := by
      have h1 : ((x - 1 + s) % k + (k - s % k)) % k =
                ((x - 1 + s) + (k - s % k)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : x - 1 + s + (k - s % k) = (x - 1) + (s / k + 1) * k := by
        have hdiv := Nat.div_add_mod s k
        have hlt : s % k < k := Nat.mod_lt s (by omega)
        have hmul : (s / k + 1) * k = k * (s / k) + k := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      rw [h2, Nat.add_mul_mod_self_right]
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem rotRim_step_adj {k s x y : Nat} (hk : 3 ≤ k)
    (hx1 : 1 ≤ x) (_hxk : x ≤ k) (hy1 : 1 ≤ y) (_hyk : y ≤ k) :
    (x + 1 = y ∨ (x = k ∧ y = 1)) →
    (rotRim k s x + 1 = rotRim k s y ∨ (rotRim k s x = k ∧ rotRim k s y = 1)) := by
  intro h
  unfold rotRim
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  simp only [hx0, hy0, ↓reduceIte]
  have heq : (y - 1 + s) % k = ((x - 1 + s) + 1) % k := by
    rcases h with hxy | ⟨hxk', hy1'⟩
    · congr 1; omega
    · rw [hxk', hy1']
      have : k - 1 + s + 1 = s + 1 * k := by omega
      rw [this, Nat.add_mul_mod_self_right]
      congr 1; omega
  rw [heq]
  have hlt : (x - 1 + s) % k < k := Nat.mod_lt _ (by omega)
  by_cases hlast : (x - 1 + s) % k = k - 1
  · right
    have hsucc : (x - 1 + s + 1) % k = 0 := by
      rw [Nat.add_mod, hlast]
      have : k - 1 + 1 % k = k := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [this, Nat.mod_self]
    omega
  · left
    have hsucc : (x - 1 + s + 1) % k = (x - 1 + s) % k + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem rotRim_wheelEdge {k s x y : Nat} (hk : 3 ≤ k)
    (hx : x < k + 1) (hy : y < k + 1) :
    wheelEdge k x y = true → wheelEdge k (rotRim k s x) (rotRim k s y) = true := by
  intro h
  rw [wheelEdge_iff] at h ⊢
  rcases h with ⟨rfl, hy1, hyk⟩ | ⟨rfl, hx1, hxk⟩ | ⟨⟨hx1, hxk, hy1, hyk⟩, hadj⟩
  · left
    refine ⟨by simp [rotRim], ?_, ?_⟩
    · simp only [rotRim, show y ≠ 0 by omega, ↓reduceIte]; omega
    · have := rotRim_mem (s := s) (by omega : 1 ≤ k) hy; omega
  · right; left
    refine ⟨by simp [rotRim], ?_, ?_⟩
    · simp only [rotRim, show x ≠ 0 by omega, ↓reduceIte]; omega
    · have := rotRim_mem (s := s) (by omega : 1 ≤ k) hx; omega
  · right; right
    have hrx : 1 ≤ rotRim k s x ∧ rotRim k s x ≤ k := by
      have := rotRim_mem (s := s) (by omega : 1 ≤ k) hx
      simp only [rotRim, show x ≠ 0 by omega, ↓reduceIte] at this ⊢; omega
    have hry : 1 ≤ rotRim k s y ∧ rotRim k s y ≤ k := by
      have := rotRim_mem (s := s) (by omega : 1 ≤ k) hy
      simp only [rotRim, show y ≠ 0 by omega, ↓reduceIte] at this ⊢; omega
    refine ⟨⟨hrx.1, hrx.2, hry.1, hry.2⟩, ?_⟩
    rcases hadj with h1 | h2 | h3 | h4
    · have := rotRim_step_adj (s := s) hk hx1 hxk hy1 hyk (Or.inl h1)
      rcases this with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h))
    · have := rotRim_step_adj (s := s) hk hy1 hyk hx1 hxk (Or.inl h2)
      rcases this with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
    · have := rotRim_step_adj (s := s) hk hy1 hyk hx1 hxk (Or.inr ⟨h3.2, h3.1⟩)
      rcases this with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
    · have := rotRim_step_adj (s := s) hk hx1 hxk hy1 hyk (Or.inr h4)
      rcases this with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h))

/-- Automorphism of `W_k` (`k ≥ 3`) rotating the rim by `s` steps. -/
private def wheelGraph_rotIso (k : Nat) (hk : 3 ≤ k) (s : Nat) :
    GraphIso (wheelGraph k) (wheelGraph k) where
  toFun := rotRim k s
  invFun := rotRim k (k - s % k)
  map_mem x hx := by
    simp only [wheelGraph, List.mem_range] at hx ⊢
    exact rotRim_mem (by omega) hx
  inv_mem y hy := by
    simp only [wheelGraph, List.mem_range] at hy ⊢
    exact rotRim_mem (by omega) hy
  left_inv x hx := by
    simp only [wheelGraph, List.mem_range] at hx
    exact rotRim_inv (by omega) hx
  right_inv y hy := by
    simp only [wheelGraph, List.mem_range] at hy
    have h1 := rotRim_inv (k := k) (s := k - s % k) (x := y) (by omega) hy
    have h2 : rotRim k (k - (k - s % k) % k) = rotRim k s := by
      funext z
      unfold rotRim
      by_cases hz : z = 0
      · simp [hz]
      · simp only [hz, ↓reduceIte]
        congr 1
        by_cases hs0 : s % k = 0
        · rw [hs0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.add_mod, Nat.mod_self,
            Nat.add_zero, Nat.mod_mod]
          rw [Nat.add_mod, hs0, Nat.add_zero, Nat.mod_mod]
        · have hlt : s % k < k := Nat.mod_lt s (by omega)
          have hsub : k - s % k < k := by omega
          rw [Nat.mod_eq_of_lt hsub, show k - (k - s % k) = s % k by omega]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h2] at h1
    exact h1
  map_mult x hx y hy := by
    simp only [wheelGraph, List.mem_range] at hx hy
    simp only [wheelGraph]
    have hiff : wheelEdge k x y = true ↔ wheelEdge k (rotRim k s x) (rotRim k s y) = true := by
      constructor
      · exact rotRim_wheelEdge hk hx hy
      · intro h
        have hback := rotRim_wheelEdge (s := k - s % k) hk
          (rotRim_mem (by omega) hx) (rotRim_mem (by omega) hy) h
        rw [rotRim_inv (by omega) hx, rotRim_inv (by omega) hy] at hback
        exact hback
    cases h1 : wheelEdge k x y <;> cases h2 : wheelEdge k (rotRim k s x) (rotRim k s y)
    · rfl
    · exact absurd (hiff.mpr h2) (by simp [h1])
    · exact absurd (hiff.mp h1) (by simp [h2])
    · rfl

/-- Helper: transporting `applyYDelta` across a `GraphIso` preserves the image vertex and neighbors. -/
private theorem iso_applyYDelta_of_iso {G₁ G₂ : Multigraph} (e : GraphIso G₁ G₂)
    {v a b c : Nat} (hw : G₁.IsWye v a b c) :
    ∃ hw2 : G₂.IsWye (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c),
      GraphIso.Iso (G₁.applyYDelta v a b c hw)
        (G₂.applyYDelta (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c) hw2) := by
  have hv1 : v ∈ G₁.verts := hw.1
  have hva1 : G₁.mult v a = 1 := hw.2.2.2.2.2.2.2.1
  have hvb1 : G₁.mult v b = 1 := hw.2.2.2.2.2.2.2.2.1
  have hvc1 : G₁.mult v c = 1 := hw.2.2.2.2.2.2.2.2.2.1
  have ha1 : a ∈ G₁.verts := (G₁.supported v a (by omega)).2
  have hb1 : b ∈ G₁.verts := (G₁.supported v b (by omega)).2
  have hc1 : c ∈ G₁.verts := (G₁.supported v c (by omega)).2
  have hw2 : G₂.IsWye (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c) := by
    refine ⟨e.map_mem v hv1, e.ne_of_ne ha1 hv1 hw.2.1, e.ne_of_ne hb1 hv1 hw.2.2.1,
      e.ne_of_ne hc1 hv1 hw.2.2.2.1, e.ne_of_ne ha1 hb1 hw.2.2.2.2.1,
      e.ne_of_ne hb1 hc1 hw.2.2.2.2.2.1, e.ne_of_ne hc1 ha1 hw.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · rw [e.map_mult v hv1 a ha1]; exact hva1
    · rw [e.map_mult v hv1 b hb1]; exact hvb1
    · rw [e.map_mult v hv1 c hc1]; exact hvc1
    · intro z hza hzb hzc
      by_cases hz : z ∈ G₂.verts
      · have h1 := e.map_mult v hv1 (e.invFun z) (e.inv_mem z hz)
        rw [e.right_inv z hz] at h1
        rw [h1]
        apply hw.2.2.2.2.2.2.2.2.2.2
        · intro heq; apply hza; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
        · intro heq; apply hzb; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
        · intro heq; apply hzc; have := congrArg e.toFun heq; rw [e.right_inv z hz] at this; exact this
      · exact G₂.mult_eq_zero_of_not_mem_right hz
  refine ⟨hw2, ⟨?_⟩⟩
  apply e.restrictErase hv1 rfl rfl
  intro x hx y hy
  have ⟨hx1, hxv⟩ := mem_eraseSorted.mp hx
  have ⟨hy1, hyv⟩ := mem_eraseSorted.mp hy
  simp only [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
  rw [e.map_mult x hx1 y hy1]
  have hxv2 : e.toFun x ≠ e.toFun v := e.ne_of_ne hx1 hv1 hxv
  have hyv2 : e.toFun y ≠ e.toFun v := e.ne_of_ne hy1 hv1 hyv
  have hxa : e.toFun x = e.toFun a ↔ x = a := ⟨e.inj hx1 ha1, fun h => h ▸ rfl⟩
  have hxb : e.toFun x = e.toFun b ↔ x = b := ⟨e.inj hx1 hb1, fun h => h ▸ rfl⟩
  have hxc : e.toFun x = e.toFun c ↔ x = c := ⟨e.inj hx1 hc1, fun h => h ▸ rfl⟩
  have hya : e.toFun y = e.toFun a ↔ y = a := ⟨e.inj hy1 ha1, fun h => h ▸ rfl⟩
  have hyb : e.toFun y = e.toFun b ↔ y = b := ⟨e.inj hy1 hb1, fun h => h ▸ rfl⟩
  have hyc : e.toFun y = e.toFun c ↔ y = c := ⟨e.inj hy1 hc1, fun h => h ▸ rfl⟩
  simp [hxv, hyv, hxv2, hyv2, hxa, hxb, hxc, hya, hyb, hyc]

/-- Helper: transporting `applyDeltaY` across a `GraphIso` preserves the triangle image. -/
private theorem iso_applyDeltaY_of_iso {G₁ G₂ : Multigraph} (e : GraphIso G₁ G₂)
    {a b c w : Nat} (ht : G₁.IsTriangle a b c) (hw : w ∉ G₁.verts) :
    ∃ (w' : Nat) (_hw' : w' ∉ G₂.verts) (ht2 : G₂.IsTriangle (e.toFun a) (e.toFun b) (e.toFun c)),
      GraphIso.Iso (G₁.applyDeltaY a b c w ht)
        (G₂.applyDeltaY (e.toFun a) (e.toFun b) (e.toFun c) w' ht2) := by
  have ha1 : a ∈ G₁.verts := (G₁.supported a b ht.2.2.2.1).1
  have hb1 : b ∈ G₁.verts := (G₁.supported a b ht.2.2.2.1).2
  have hc1 : c ∈ G₁.verts := (G₁.supported b c ht.2.2.2.2.1).2
  have ht2 : G₂.IsTriangle (e.toFun a) (e.toFun b) (e.toFun c) := by
    refine ⟨e.ne_of_ne ha1 hb1 ht.1, e.ne_of_ne hb1 hc1 ht.2.1, e.ne_of_ne hc1 ha1 ht.2.2.1, ?_, ?_, ?_⟩
    · rw [e.map_mult a ha1 b hb1]; exact ht.2.2.2.1
    · rw [e.map_mult b hb1 c hc1]; exact ht.2.2.2.2.1
    · rw [e.map_mult c hc1 a ha1]; exact ht.2.2.2.2.2
  let w' := freshVert G₂.verts
  have hw' : w' ∉ G₂.verts := not_mem_freshVert G₂.verts
  refine ⟨w', hw', ht2, ⟨?_⟩⟩
  apply e.extendInsert hw hw' rfl rfl
  intro x hx y hy
  simp only [Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteEdge] at hx hy ⊢
  rw [mem_insertSorted] at hx hy
  have hwa : w ≠ a := fun h => hw (h ▸ ha1)
  have hwb : w ≠ b := fun h => hw (h ▸ hb1)
  have hwc : w ≠ c := fun h => hw (h ▸ hc1)
  have hw'a : w' ≠ e.toFun a := fun h => hw' (h ▸ e.map_mem a ha1)
  have hw'b : w' ≠ e.toFun b := fun h => hw' (h ▸ e.map_mem b hb1)
  have hw'c : w' ≠ e.toFun c := fun h => hw' (h ▸ e.map_mem c hc1)
  rcases hx with rfl | hx1 <;> rcases hy with rfl | hy1
  · simp [G₁.mult_eq_zero_of_not_mem_left hw, G₂.mult_eq_zero_of_not_mem_left hw',
      hwa, hwb, hwc, hw'a, hw'b, hw'c]
  · have hyx : y ≠ x := fun h => hw (h ▸ hy1)
    have hfw' : e.toFun y ≠ w' := fun h => hw' (h ▸ e.map_mem y hy1)
    have hya : e.toFun y = e.toFun a ↔ y = a := ⟨e.inj hy1 ha1, fun h => h ▸ rfl⟩
    have hyb : e.toFun y = e.toFun b ↔ y = b := ⟨e.inj hy1 hb1, fun h => h ▸ rfl⟩
    have hyc : e.toFun y = e.toFun c ↔ y = c := ⟨e.inj hy1 hc1, fun h => h ▸ rfl⟩
    simp [hyx, hfw', G₁.mult_eq_zero_of_not_mem_left hw, G₂.mult_eq_zero_of_not_mem_left hw',
      hwa, hwb, hwc, hw'a, hw'b, hw'c, hya, hyb, hyc]
  · have hxy : x ≠ y := fun h => hw (h ▸ hx1)
    have hfw' : e.toFun x ≠ w' := fun h => hw' (h ▸ e.map_mem x hx1)
    have hxa : e.toFun x = e.toFun a ↔ x = a := ⟨e.inj hx1 ha1, fun h => h ▸ rfl⟩
    have hxb : e.toFun x = e.toFun b ↔ x = b := ⟨e.inj hx1 hb1, fun h => h ▸ rfl⟩
    have hxc : e.toFun x = e.toFun c ↔ x = c := ⟨e.inj hx1 hc1, fun h => h ▸ rfl⟩
    simp [hxy, hfw', G₁.mult_eq_zero_of_not_mem_right hw, G₂.mult_eq_zero_of_not_mem_right hw',
      hwa, hwb, hwc, hw'a, hw'b, hw'c, hxa, hxb, hxc]
  · have hxw : x ≠ w := fun h => hw (h ▸ hx1)
    have hyw : y ≠ w := fun h => hw (h ▸ hy1)
    have hfxw' : e.toFun x ≠ w' := fun h => hw' (h ▸ e.map_mem x hx1)
    have hfyw' : e.toFun y ≠ w' := fun h => hw' (h ▸ e.map_mem y hy1)
    have hxa : e.toFun x = e.toFun a ↔ x = a := ⟨e.inj hx1 ha1, fun h => h ▸ rfl⟩
    have hxb : e.toFun x = e.toFun b ↔ x = b := ⟨e.inj hx1 hb1, fun h => h ▸ rfl⟩
    have hxc : e.toFun x = e.toFun c ↔ x = c := ⟨e.inj hx1 hc1, fun h => h ▸ rfl⟩
    have hya : e.toFun y = e.toFun a ↔ y = a := ⟨e.inj hy1 ha1, fun h => h ▸ rfl⟩
    have hyb : e.toFun y = e.toFun b ↔ y = b := ⟨e.inj hy1 hb1, fun h => h ▸ rfl⟩
    have hyc : e.toFun y = e.toFun c ↔ y = c := ⟨e.inj hy1 hc1, fun h => h ▸ rfl⟩
    simp [hxw, hyw, hfxw', hfyw', e.map_mult x hx1 y hy1,
      hxa, hxb, hxc, hya, hyb, hyc]

/-- `applyYDelta` depends only on the unordered triple `{a, b, c}`. -/
private theorem applyYDelta_eq_of_set_eq {G : Multigraph} {v a b c a' b' c' : Nat}
    (hw1 : G.IsWye v a b c) (hw2 : G.IsWye v a' b' c')
    (hset : ∀ x, (x = a ∨ x = b ∨ x = c) ↔ (x = a' ∨ x = b' ∨ x = c')) :
    G.applyYDelta v a b c hw1 = G.applyYDelta v a' b' c' hw2 := by
  have hpair : ∀ x y,
      (((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∨
       ((x = b ∧ y = c) ∨ (x = c ∧ y = b)) ∨
       ((x = c ∧ y = a) ∨ (x = a ∧ y = c))) ↔
      (((x = a' ∧ y = b') ∨ (x = b' ∧ y = a')) ∨
       ((x = b' ∧ y = c') ∨ (x = c' ∧ y = b')) ∨
       ((x = c' ∧ y = a') ∨ (x = a' ∧ y = c'))) := by
    intro x y
    have h1 : ∀ u w,
        (((u = a ∧ w = b) ∨ (u = b ∧ w = a)) ∨
         ((u = b ∧ w = c) ∨ (u = c ∧ w = b)) ∨
         ((u = c ∧ w = a) ∨ (u = a ∧ w = c))) ↔
        (u ≠ w ∧ (u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c)) := by
      intro u w
      have hab := hw1.2.2.2.2.1; have hbc := hw1.2.2.2.2.2.1; have hca := hw1.2.2.2.2.2.2.1
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        · exact ⟨hca, Or.inr (Or.inr rfl), Or.inl rfl⟩
        · exact ⟨hca.symm, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · rintro ⟨hne, hu, hw⟩
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact absurd rfl hne
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact absurd rfl hne
    have h2 : ∀ u w,
        (((u = a' ∧ w = b') ∨ (u = b' ∧ w = a')) ∨
         ((u = b' ∧ w = c') ∨ (u = c' ∧ w = b')) ∨
         ((u = c' ∧ w = a') ∨ (u = a' ∧ w = c'))) ↔
        (u ≠ w ∧ (u = a' ∨ u = b' ∨ u = c') ∧ (w = a' ∨ w = b' ∨ w = c')) := by
      intro u w
      have hab := hw2.2.2.2.2.1; have hbc := hw2.2.2.2.2.2.1; have hca := hw2.2.2.2.2.2.2.1
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        · exact ⟨hca, Or.inr (Or.inr rfl), Or.inl rfl⟩
        · exact ⟨hca.symm, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · rintro ⟨hne, hu, hw⟩
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact absurd rfl hne
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact absurd rfl hne
    rw [h1, h2, hset x, hset y]
  apply Multigraph.ext
  · intro x; rfl
  · intro x y
    by_cases hx : x = v
    · rw [hx]
      have h1 : v ∉ (G.applyYDelta v a b c hw1).verts := by
        simp [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex, mem_eraseSorted]
      have h2 : v ∉ (G.applyYDelta v a' b' c' hw2).verts := by
        simp [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex, mem_eraseSorted]
      rw [Multigraph.mult_eq_zero_of_not_mem_left _ h1, Multigraph.mult_eq_zero_of_not_mem_left _ h2]
    · by_cases hy : y = v
      · rw [hy]
        have h1 : v ∉ (G.applyYDelta v a b c hw1).verts := by
          simp [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex, mem_eraseSorted]
        have h2 : v ∉ (G.applyYDelta v a' b' c' hw2).verts := by
          simp [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex, mem_eraseSorted]
        rw [Multigraph.mult_eq_zero_of_not_mem_right _ h1, Multigraph.mult_eq_zero_of_not_mem_right _ h2]
      · simp only [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex, Multigraph.deleteEdge]
        have hab1 := hw1.2.2.2.2.1; have hbc1 := hw1.2.2.2.2.2.1; have hca1 := hw1.2.2.2.2.2.2.1
        have hab2 := hw2.2.2.2.2.1; have hbc2 := hw2.2.2.2.2.2.1; have hca2 := hw2.2.2.2.2.2.2.1
        have hp := hpair x y
        simp only [hx, hy, false_and, and_false, or_self, ↓reduceIte, Nat.sub_zero]
        have hadd3 : ∀ (m : Nat) (p1 p2 p3 : Prop) [Decidable p1] [Decidable p2] [Decidable p3],
            ¬(p1 ∧ p2) → ¬(p2 ∧ p3) → ¬(p3 ∧ p1) →
            (((m + if p1 then 1 else 0) + if p2 then 1 else 0) + if p3 then 1 else 0) =
            m + if p1 ∨ p2 ∨ p3 then 1 else 0 := by
          intro m p1 p2 p3 _ _ _ h12 h23 h31
          by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;>
          simp_all
        have hdisj : ∀ {p q r : Nat}, p ≠ q → q ≠ r → r ≠ p →
            ¬((x = p ∧ y = q ∨ x = q ∧ y = p) ∧ (x = q ∧ y = r ∨ x = r ∧ y = q)) := by
          intro p q r hpq hqr hrp ⟨h1, h2⟩
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact hpq h3
          · exact hrp h3.symm
          · exact hrp h4.symm
          · exact hpq h4
        have hL := hadd3 (G.mult x y)
          (x = a ∧ y = b ∨ x = b ∧ y = a)
          (x = b ∧ y = c ∨ x = c ∧ y = b)
          (x = c ∧ y = a ∨ x = a ∧ y = c)
          (hdisj hab1 hbc1 hca1) (hdisj hbc1 hca1 hab1) (hdisj hca1 hab1 hbc1)
        have hR := hadd3 (G.mult x y)
          (x = a' ∧ y = b' ∨ x = b' ∧ y = a')
          (x = b' ∧ y = c' ∨ x = c' ∧ y = b')
          (x = c' ∧ y = a' ∨ x = a' ∧ y = c')
          (hdisj hab2 hbc2 hca2) (hdisj hbc2 hca2 hab2) (hdisj hca2 hab2 hbc2)
        rw [hL, hR]
        simp only [hp]

/-- `applyDeltaY` depends only on the unordered triple `{a, b, c}`. -/
private theorem applyDeltaY_eq_of_set_eq {G : Multigraph} {a b c a' b' c' w : Nat}
    (ht1 : G.IsTriangle a b c) (ht2 : G.IsTriangle a' b' c')
    (hset : ∀ x, (x = a ∨ x = b ∨ x = c) ↔ (x = a' ∨ x = b' ∨ x = c')) :
    G.applyDeltaY a b c w ht1 = G.applyDeltaY a' b' c' w ht2 := by
  have hpair : ∀ x y,
      (((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∨
       ((x = b ∧ y = c) ∨ (x = c ∧ y = b)) ∨
       ((x = c ∧ y = a) ∨ (x = a ∧ y = c))) ↔
      (((x = a' ∧ y = b') ∨ (x = b' ∧ y = a')) ∨
       ((x = b' ∧ y = c') ∨ (x = c' ∧ y = b')) ∨
       ((x = c' ∧ y = a') ∨ (x = a' ∧ y = c'))) := by
    intro x y
    have h1 : ∀ u v,
        (((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∨
         ((u = b ∧ v = c) ∨ (u = c ∧ v = b)) ∨
         ((u = c ∧ v = a) ∨ (u = a ∧ v = c))) ↔
        (u ≠ v ∧ (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c)) := by
      intro u v
      have hab := ht1.1; have hbc := ht1.2.1; have hca := ht1.2.2.1
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        · exact ⟨hca, Or.inr (Or.inr rfl), Or.inl rfl⟩
        · exact ⟨hca.symm, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · rintro ⟨hne, hu, hv⟩
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact absurd rfl hne
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact absurd rfl hne
    have h2 : ∀ u v,
        (((u = a' ∧ v = b') ∨ (u = b' ∧ v = a')) ∨
         ((u = b' ∧ v = c') ∨ (u = c' ∧ v = b')) ∨
         ((u = c' ∧ v = a') ∨ (u = a' ∧ v = c'))) ↔
        (u ≠ v ∧ (u = a' ∨ u = b' ∨ u = c') ∧ (v = a' ∨ v = b' ∨ v = c')) := by
      intro u v
      have hab := ht2.1; have hbc := ht2.2.1; have hca := ht2.2.2.1
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        · exact ⟨hca, Or.inr (Or.inr rfl), Or.inl rfl⟩
        · exact ⟨hca.symm, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · rintro ⟨hne, hu, hv⟩
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact absurd rfl hne
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact absurd rfl hne
    rw [h1, h2, hset x, hset y]
  apply Multigraph.ext
  · intro x; rfl
  · intro x y
    simp only [Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteEdge]
    have hab1 := ht1.1; have hbc1 := ht1.2.1; have hca1 := ht1.2.2.1
    have hab2 := ht2.1; have hbc2 := ht2.2.1; have hca2 := ht2.2.2.1
    have hp := hpair x y
    -- Split into the deleted-triangle part and the added-star part
    have hdel3 : ∀ (m : Nat) (p1 p2 p3 : Prop) [Decidable p1] [Decidable p2] [Decidable p3],
        ¬(p1 ∧ p2) → ¬(p2 ∧ p3) → ¬(p3 ∧ p1) →
        (((m - if p1 then 1 else 0) - if p2 then 1 else 0) - if p3 then 1 else 0) =
        m - if p1 ∨ p2 ∨ p3 then 1 else 0 := by
      intro m p1 p2 p3 _ _ _ h12 h23 h31
      by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;>
      simp_all
    have hadd3 : ∀ (m : Nat) (p1 p2 p3 : Prop) [Decidable p1] [Decidable p2] [Decidable p3],
        ¬(p1 ∧ p2) → ¬(p2 ∧ p3) → ¬(p3 ∧ p1) →
        (((m + if p1 then 1 else 0) + if p2 then 1 else 0) + if p3 then 1 else 0) =
        m + if p1 ∨ p2 ∨ p3 then 1 else 0 := by
      intro m p1 p2 p3 _ _ _ h12 h23 h31
      by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;>
      simp_all
    have hstar_iff :
        ((x = w ∧ y = a ∨ x = a ∧ y = w) ∨ (x = w ∧ y = b ∨ x = b ∧ y = w) ∨ (x = w ∧ y = c ∨ x = c ∧ y = w)) ↔
        ((x = w ∧ y = a' ∨ x = a' ∧ y = w) ∨ (x = w ∧ y = b' ∨ x = b' ∧ y = w) ∨ (x = w ∧ y = c' ∨ x = c' ∧ y = w)) := by
      have hx := hset x; have hy := hset y
      constructor
      · rintro ((⟨rfl, h1⟩ | ⟨h1, rfl⟩) | (⟨rfl, h1⟩ | ⟨h1, rfl⟩) | (⟨rfl, h1⟩ | ⟨h1, rfl⟩))
        · rcases hy.mp (Or.inl h1) with h | h | h <;> simp [h]
        · rcases hx.mp (Or.inl h1) with h | h | h <;> simp [h]
        · rcases hy.mp (Or.inr (Or.inl h1)) with h | h | h <;> simp [h]
        · rcases hx.mp (Or.inr (Or.inl h1)) with h | h | h <;> simp [h]
        · rcases hy.mp (Or.inr (Or.inr h1)) with h | h | h <;> simp [h]
        · rcases hx.mp (Or.inr (Or.inr h1)) with h | h | h <;> simp [h]
      · rintro ((⟨rfl, h1⟩ | ⟨h1, rfl⟩) | (⟨rfl, h1⟩ | ⟨h1, rfl⟩) | (⟨rfl, h1⟩ | ⟨h1, rfl⟩))
        · rcases hy.mpr (Or.inl h1) with h | h | h <;> simp [h]
        · rcases hx.mpr (Or.inl h1) with h | h | h <;> simp [h]
        · rcases hy.mpr (Or.inr (Or.inl h1)) with h | h | h <;> simp [h]
        · rcases hx.mpr (Or.inr (Or.inl h1)) with h | h | h <;> simp [h]
        · rcases hy.mpr (Or.inr (Or.inr h1)) with h | h | h <;> simp [h]
        · rcases hx.mpr (Or.inr (Or.inr h1)) with h | h | h <;> simp [h]
    have hdisj : ∀ {p q r : Nat}, p ≠ q → q ≠ r → r ≠ p →
        ¬((x = p ∧ y = q ∨ x = q ∧ y = p) ∧ (x = q ∧ y = r ∨ x = r ∧ y = q)) := by
      intro p q r hpq hqr hrp ⟨h1, h2⟩
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hpq h3
      · exact hrp h3.symm
      · exact hrp h4.symm
      · exact hpq h4
    have hdisjW : ∀ {p q : Nat}, p ≠ q →
        ¬((x = w ∧ y = p ∨ x = p ∧ y = w) ∧ (x = w ∧ y = q ∨ x = q ∧ y = w)) := by
      intro p q hpq ⟨h1, h2⟩
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hpq h4
      · exact hpq (h4.trans h3)
      · exact hpq (h3.trans h4)
      · exact hpq h3
    have hdelL := hdel3 (G.mult x y)
      (x = a ∧ y = b ∨ x = b ∧ y = a)
      (x = b ∧ y = c ∨ x = c ∧ y = b)
      (x = c ∧ y = a ∨ x = a ∧ y = c)
      (hdisj hab1 hbc1 hca1) (hdisj hbc1 hca1 hab1) (hdisj hca1 hab1 hbc1)
    have hdelR := hdel3 (G.mult x y)
      (x = a' ∧ y = b' ∨ x = b' ∧ y = a')
      (x = b' ∧ y = c' ∨ x = c' ∧ y = b')
      (x = c' ∧ y = a' ∨ x = a' ∧ y = c')
      (hdisj hab2 hbc2 hca2) (hdisj hbc2 hca2 hab2) (hdisj hca2 hab2 hbc2)
    have haddL := hadd3
      (((G.mult x y - if x = a ∧ y = b ∨ x = b ∧ y = a then 1 else 0) -
          if x = b ∧ y = c ∨ x = c ∧ y = b then 1 else 0) -
        if x = c ∧ y = a ∨ x = a ∧ y = c then 1 else 0)
      (x = w ∧ y = a ∨ x = a ∧ y = w)
      (x = w ∧ y = b ∨ x = b ∧ y = w)
      (x = w ∧ y = c ∨ x = c ∧ y = w)
      (hdisjW hab1) (hdisjW hbc1) (hdisjW hca1)
    have haddR := hadd3
      (((G.mult x y - if x = a' ∧ y = b' ∨ x = b' ∧ y = a' then 1 else 0) -
          if x = b' ∧ y = c' ∨ x = c' ∧ y = b' then 1 else 0) -
        if x = c' ∧ y = a' ∨ x = a' ∧ y = c' then 1 else 0)
      (x = w ∧ y = a' ∨ x = a' ∧ y = w)
      (x = w ∧ y = b' ∨ x = b' ∧ y = w)
      (x = w ∧ y = c' ∨ x = c' ∧ y = w)
      (hdisjW hab2) (hdisjW hbc2) (hdisjW hca2)
    rw [haddL, haddR, hdelL, hdelR]
    simp only [hp, hstar_iff]

/-- Canonical `Δ-Y` on triangle `(0, k, k + 1)` of `W_{k+1}` (`k ≥ 3`) contains `W_k` as a minor
    (via contracting `{k, w}` and `{k, k + 1}`). -/
private theorem wheelGraph_deltaY_last_has_minor {k w : Nat} (hk : 3 ≤ k)
    (hw : w ∉ (wheelGraph (k + 1)).verts)
    (ht : (wheelGraph (k + 1)).IsTriangle 0 k (k + 1)) :
    IsMinor (wheelGraph k) ((wheelGraph (k + 1)).applyDeltaY 0 k (k + 1) w ht) := by
  let G0 := wheelGraph (k + 1)
  let G1 := G0.applyDeltaY 0 k (k + 1) w ht
  have hw_ge : k + 2 ≤ w := by
    simp only [wheelGraph, List.mem_range] at hw; omega
  have hkw : 0 < G1.mult k w := by
    simp only [G1, Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
      Multigraph.deleteEdge]
    simp [show k ≠ w by omega]
  let G2 := G1.contractEdge k w (by omega) hkw
  have hkk1 : 0 < G2.mult k (k + 1) := by
    have hwk1 : 0 < G1.mult w (k + 1) := by
      simp only [G1, Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
        Multigraph.deleteEdge]
      simp [show w ≠ k + 1 by omega]
    have hG2_eq : G2.mult k (k + 1) = G1.mult k (k + 1) + G1.mult w (k + 1) := by
      simp only [G2, Multigraph.contractEdge]
      simp [show k ≠ w by omega, show k + 1 ≠ w by omega]
    omega
  let G3 := G2.contractEdge k (k + 1) (by omega) hkk1
  have hsub : IsSubgraph (wheelGraph k) G3 := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [wheelGraph, List.mem_range] at hx
      simp only [G3, G2, G1, G0, Multigraph.contractEdge, Multigraph.applyDeltaY,
        Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteEdge,
        mem_eraseSorted, mem_insertSorted, wheelGraph, List.mem_range]
      omega
    · intro x y
      cases hwe : wheelEdge k x y
      · simp [wheelGraph, hwe]
      · simp only [wheelGraph, hwe, ↓reduceIte]
        rw [wheelEdge_iff] at hwe
        have hxlt : x ≤ k := by omega
        have hylt : y ≤ k := by omega
        have hxne : x ≠ w ∧ x ≠ k + 1 := by omega
        have hyne : y ≠ w ∧ y ≠ k + 1 := by omega
        -- Check `1 ≤ G3.mult x y` by cases on whether `x = k` or `y = k`
        by_cases hxk : x = k
        · rw [hxk] at hwe ⊢
          have hynek : y ≠ k := by omega
          have hG3_eq : G3.mult k y = G1.mult k y + G1.mult w y + G1.mult (k + 1) y := by
            simp only [G3, G2, Multigraph.contractEdge]
            simp [hyne.1, hyne.2, hynek, show k ≠ w by omega, show k + 1 ≠ w by omega]
          rw [hG3_eq]
          rcases hwe with ⟨h0, _, _⟩ | ⟨hy0, _, _⟩ | ⟨_, hrim⟩
          · omega
          · rw [hy0]
            have : 1 ≤ G1.mult w 0 := by
              simp only [G1, Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
                Multigraph.deleteEdge]
              simp [show w ≠ 0 by omega, show w ≠ k by omega, show w ≠ k + 1 by omega]
              omega
            omega
          · rcases hrim with h1 | h2 | h3 | h4
            · omega
            · have hyval : y = k - 1 := by omega
              rw [hyval]
              have hbase : G0.mult k (k - 1) = 1 := by
                rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; right; right; omega
              have : 1 ≤ G1.mult k (k - 1) := by
                simp only [G1, Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
                  Multigraph.deleteEdge]
                simp [hbase, show k ≠ w by omega, show k - 1 ≠ w by omega,
                  show k ≠ 0 by omega, show k - 1 ≠ 0 by omega, show k - 1 ≠ k + 1 by omega]
              omega
            · omega
            · rw [h4.2]
              have hbase : G0.mult (k + 1) 1 = 1 := by
                rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; right; right; omega
              have : 1 ≤ G1.mult (k + 1) 1 := by
                simp only [G1, Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
                  Multigraph.deleteEdge]
                simp [hbase, show k + 1 ≠ w by omega, show (1 : Nat) ≠ w by omega,
                  show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ k by omega]
              omega
        · by_cases hyk : y = k
          · rw [hyk] at hwe ⊢
            have hG3_eq : G3.mult x k = G1.mult x k + G1.mult x w + G1.mult x (k + 1) := by
              simp only [G3, G2, Multigraph.contractEdge]
              simp [hxne.1, hxne.2, hxk, show k ≠ w by omega, show k + 1 ≠ w by omega]
            rw [hG3_eq]
            rcases hwe with ⟨hx0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, hrim⟩
            · rw [hx0]
              have : 1 ≤ G1.mult 0 w := by
                simp only [G1, Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
                  Multigraph.deleteEdge]
                simp [show (0 : Nat) ≠ w by omega, show w ≠ k by omega, show w ≠ k + 1 by omega]
                omega
              omega
            · omega
            · rcases hrim with h1 | h2 | h3 | h4
              · have hxval : x = k - 1 := by omega
                rw [hxval]
                have hbase : G0.mult (k - 1) k = 1 := by
                  rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; right; right; omega
                have : 1 ≤ G1.mult (k - 1) k := by
                  simp only [G1, Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
                    Multigraph.deleteEdge]
                  simp [hbase, show k ≠ w by omega, show k - 1 ≠ w by omega,
                    show k ≠ 0 by omega, show k - 1 ≠ 0 by omega, show k - 1 ≠ k + 1 by omega]
                omega
              · omega
              · rw [h3.1]
                have hbase : G0.mult 1 (k + 1) = 1 := by
                  rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; right; right; omega
                have : 1 ≤ G1.mult 1 (k + 1) := by
                  simp only [G1, Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
                    Multigraph.deleteEdge]
                  simp [hbase, show k + 1 ≠ w by omega, show (1 : Nat) ≠ w by omega,
                    show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ k by omega]
                omega
              · omega
          · -- Neither `x` nor `y` is `k`, `k + 1`, or `w`, so `G3.mult x y = G0.mult x y = 1`!
            have hbase : G0.mult x y = 1 := by
              rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]; omega
            simp only [G3, G2, G1, Multigraph.contractEdge, Multigraph.applyDeltaY,
              Multigraph.addEdge, Multigraph.addIsoVertex, Multigraph.deleteEdge]
            simp [hxne.1, hxne.2, hyne.1, hyne.2, hxk, hyk, hbase]
  exact IsMinor.trans (isMinor_of_isSubgraph hsub)
    (IsMinor.trans (IsMinor.single (.edgeContract G2 k (k + 1) (by omega) hkk1))
      (IsMinor.single (.edgeContract G1 k w (by omega) hkw)))

/-- **Theorem 3 (Exact Lower Bound)**:
    Every unrestricted reduction of `W_k` (`k ≥ 3`) uses at least `k - 2` `Y-Δ`/`Δ-Y` moves. -/
theorem wheelGraph_L_ge_nat : ∀ (k : Nat), 3 ≤ k → ∀ (m : Nat), CanReduceIn (wheelGraph k) m → k - 2 ≤ m
  | 0, hk, _, _ => by omega
  | 1, hk, _, _ => by omega
  | 2, hk, _, _ => by omega
  | 3, _, m, hred => by
      cases m with
      | zero =>
          rw [wheelGraph_three_eq_k4On] at hred
          exact False.elim (not_canReduceIn_zero_of_spReduced
            (k4On_isSPReduced (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hred)
      | succ _ => omega
  | k + 4, _, m, hred => by
      have hk : 3 ≤ k + 3 := by omega
      have hsp : (wheelGraph (k + 4)).IsSPReduced := wheelGraph_isSPReduced (k + 4) (by omega)
      cases m with
      | zero => exact False.elim (not_canReduceIn_zero_of_spReduced hsp hred)
      | succ m' =>
          rcases ydStep_of_spReduced_canReduceIn_succ hsp hred with ⟨G', hyd, hred'⟩
          suffices hrec : CanReduceIn (wheelGraph (k + 3)) m' by
            have := wheelGraph_L_ge_nat (k + 3) hk m' hrec
            omega
          cases hyd with
          | yDelta hydStep =>
              cases hydStep with
              | yDelta v a b c hw =>
                  have hv_mem : v ∈ (wheelGraph (k + 4)).verts := hw.1
                  simp only [wheelGraph, List.mem_range] at hv_mem
                  have hv_ne0 : v ≠ 0 := by
                    intro hv0; subst hv0
                    have hdeg3 : (wheelGraph (k + 4)).deg 0 = 3 := deg_of_isWye hw
                    have hdeg4 : 4 ≤ (wheelGraph (k + 4)).deg 0 :=
                      deg_ge_4_of_nbrs (a := 1) (b := 2) (c := 3) (d := 4)
                        (by omega) (by omega) (by omega) (by omega)
                        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                        (by rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; omega)
                        (by rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; omega)
                        (by rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; omega)
                        (by rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; omega)
                    omega
                  -- Rotate rim vertex `v` to `k + 4`!
                  let s := (k + 4) - v
                  let e := wheelGraph_rotIso (k + 4) (by omega) s
                  have hev : e.toFun v = k + 4 := by
                    simp only [e, wheelGraph_rotIso, rotRim, hv_ne0, ↓reduceIte, s]
                    have : v - 1 + (k + 4 - v) = k + 3 := by omega
                    rw [this, Nat.mod_eq_of_lt (by omega)]
                  rcases iso_applyYDelta_of_iso e hw with ⟨hw2, hiso⟩
                  have hred2 : CanReduceIn
                      ((wheelGraph (k + 4)).applyYDelta (e.toFun v) (e.toFun a) (e.toFun b) (e.toFun c) hw2) m' :=
                    canReduceIn_of_iso hiso hred'
                  -- Since `e.toFun v = k + 4`, its 3 neighbors must be `{0, 1, k + 3}`!
                  have hred3 : ∃ hw3 : (wheelGraph (k + 4)).IsWye (k + 4) (e.toFun a) (e.toFun b) (e.toFun c),
                      CanReduceIn
                        ((wheelGraph (k + 4)).applyYDelta (k + 4) (e.toFun a) (e.toFun b) (e.toFun c) hw3) m' := by
                    generalize hv' : e.toFun v = v' at hw2 hred2 hev
                    subst hev
                    exact ⟨hw2, hred2⟩
                  rcases hred3 with ⟨hw3, hred3⟩
                  have hset : ∀ x, (x = e.toFun a ∨ x = e.toFun b ∨ x = e.toFun c) ↔
                      (x = 0 ∨ x = 1 ∨ x = k + 3) := by
                    intro x
                    have hnb1 : ∀ u, (wheelGraph (k + 4)).mult (k + 4) u = 1 ↔
                        (u = e.toFun a ∨ u = e.toFun b ∨ u = e.toFun c) := by
                      intro u
                      constructor
                      · intro hu
                        by_cases h1 : u = e.toFun a; · exact Or.inl h1
                        by_cases h2 : u = e.toFun b; · exact Or.inr (Or.inl h2)
                        by_cases h3 : u = e.toFun c; · exact Or.inr (Or.inr h3)
                        have := hw3.2.2.2.2.2.2.2.2.2.2 u h1 h2 h3
                        omega
                      · rintro (rfl | rfl | rfl)
                        · exact hw3.2.2.2.2.2.2.2.1
                        · exact hw3.2.2.2.2.2.2.2.2.1
                        · exact hw3.2.2.2.2.2.2.2.2.2.1
                    have hnb2 : ∀ u, (wheelGraph (k + 4)).mult (k + 4) u = 1 ↔
                        (u = 0 ∨ u = 1 ∨ u = k + 3) := by
                      intro u
                      rw [wheelGraph_mult_eq_one_iff, wheelEdge_iff]
                      omega
                    rw [← hnb1 x, hnb2 x]
                  rw [applyYDelta_eq_of_set_eq hw3 (wheelGraph_isWye_last hk) hset] at hred3
                  exact (sp_step_preserves_opt_reach (wheelGraph_yDelta_last_spReach hk)).mp hred3
          | deltaY hdyStep =>
              cases hdyStep with
              | deltaY a b c w ht hw =>
                  have hab : wheelEdge (k + 4) a b = true := wheelGraph_mult_pos_iff.mp ht.2.2.2.1
                  have hbc : wheelEdge (k + 4) b c = true := wheelGraph_mult_pos_iff.mp ht.2.2.2.2.1
                  have hca : wheelEdge (k + 4) c a = true := wheelGraph_mult_pos_iff.mp ht.2.2.2.2.2
                  rw [wheelEdge_iff] at hab hbc hca
                  -- Every triangle in `W_{k+4}` (`k + 4 ≥ 4`) contains hub `0` and two adjacent rim vertices!
                  have htri_form : ∃ i, 1 ≤ i ∧ i ≤ k + 4 ∧
                      ∀ x, (x = a ∨ x = b ∨ x = c) ↔
                        (x = 0 ∨ x = i ∨ x = (if i = k + 4 then 1 else i + 1)) := by
                    have h0 : a = 0 ∨ b = 0 ∨ c = 0 := by omega
                    rcases h0 with rfl | rfl | rfl
                    · rcases hbc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨⟨hb1, hbk, hc1, hck⟩, hrim⟩
                      · omega
                      · omega
                      · rcases hrim with h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · refine ⟨b, hb1, hbk, fun x => ?_⟩; simp only [show b ≠ k + 4 by omega, ↓reduceIte]; omega
                        · refine ⟨c, hc1, hck, fun x => ?_⟩; simp only [show c ≠ k + 4 by omega, ↓reduceIte]; omega
                        · refine ⟨k + 4, by omega, by omega, fun x => ?_⟩; simp only [↓reduceIte]; omega
                        · refine ⟨k + 4, by omega, by omega, fun x => ?_⟩; simp only [↓reduceIte]
                    · rcases hca with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨⟨hc1, hck, ha1, hak⟩, hrim⟩
                      · omega
                      · omega
                      · rcases hrim with h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · refine ⟨c, hc1, hck, fun x => ?_⟩; simp only [show c ≠ k + 4 by omega, ↓reduceIte]; omega
                        · refine ⟨a, ha1, hak, fun x => ?_⟩; simp only [show a ≠ k + 4 by omega, ↓reduceIte]; omega
                        · refine ⟨k + 4, by omega, by omega, fun x => ?_⟩; simp only [↓reduceIte]; omega
                        · refine ⟨k + 4, by omega, by omega, fun x => ?_⟩; simp only [↓reduceIte]; omega
                    · rcases hab with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨⟨ha1, hak, hb1, hbk⟩, hrim⟩
                      · omega
                      · omega
                      · rcases hrim with h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · refine ⟨a, ha1, hak, fun x => ?_⟩; simp only [show a ≠ k + 4 by omega, ↓reduceIte]; omega
                        · refine ⟨b, hb1, hbk, fun x => ?_⟩; simp only [show b ≠ k + 4 by omega, ↓reduceIte]; omega
                        · refine ⟨k + 4, by omega, by omega, fun x => ?_⟩; simp only [↓reduceIte]; omega
                        · refine ⟨k + 4, by omega, by omega, fun x => ?_⟩; simp only [↓reduceIte]; omega
                  rcases htri_form with ⟨i, hi1, hik, hset_orig⟩
                  -- Rotate `i ↦ k + 3` (so `j ↦ k + 4` and `0 ↦ 0`)!
                  let s := (k + 4) + (k + 3) - i
                  let e := wheelGraph_rotIso (k + 4) (by omega) s
                  have he0 : e.toFun 0 = 0 := by simp [e, wheelGraph_rotIso, rotRim]
                  have hei : e.toFun i = k + 3 := by
                    simp only [e, wheelGraph_rotIso, rotRim, show i ≠ 0 by omega, ↓reduceIte, s]
                    have : i - 1 + (k + 4 + (k + 3) - i) = (k + 2) + 1 * (k + 4) := by omega
                    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  let j := if i = k + 4 then 1 else i + 1
                  have hej : e.toFun j = k + 4 := by
                    simp only [e, wheelGraph_rotIso, rotRim, j]
                    split
                    · rename_i hi_eq
                      subst hi_eq
                      simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte, s]
                      have : 1 - 1 + (k + 4 + (k + 3) - (k + 4)) = k + 3 := by omega
                      rw [this, Nat.mod_eq_of_lt (by omega)]
                    · rename_i hi_ne
                      simp only [show i + 1 ≠ 0 by omega, ↓reduceIte, s]
                      have : i + 1 - 1 + (k + 4 + (k + 3) - i) = (k + 3) + 1 * (k + 4) := by omega
                      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  rcases iso_applyDeltaY_of_iso e ht hw with ⟨w', hw', ht2, hiso⟩
                  have hred2 : CanReduceIn
                      ((wheelGraph (k + 4)).applyDeltaY (e.toFun a) (e.toFun b) (e.toFun c) w' ht2) m' :=
                    canReduceIn_of_iso hiso hred'
                  have ht_canon : (wheelGraph (k + 4)).IsTriangle 0 (k + 3) (k + 4) := by
                    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
                    · rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; omega
                    · rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; right; right; omega
                    · rw [wheelGraph_mult_pos_iff, wheelEdge_iff]; omega
                  have hset_rot : ∀ x, (x = e.toFun a ∨ x = e.toFun b ∨ x = e.toFun c) ↔
                      (x = 0 ∨ x = k + 3 ∨ x = k + 4) := by
                    intro x
                    have ha_in : a ∈ (wheelGraph (k + 4)).verts := (wheelGraph (k + 4)).supported a b ht.2.2.2.1 |>.1
                    have hb_in : b ∈ (wheelGraph (k + 4)).verts := (wheelGraph (k + 4)).supported a b ht.2.2.2.1 |>.2
                    have hc_in : c ∈ (wheelGraph (k + 4)).verts := (wheelGraph (k + 4)).supported b c ht.2.2.2.2.1 |>.2
                    have h0_in : 0 ∈ (wheelGraph (k + 4)).verts := by simp [wheelGraph]
                    have hi_in : i ∈ (wheelGraph (k + 4)).verts := by simp [wheelGraph]; omega
                    have hj_in : j ∈ (wheelGraph (k + 4)).verts := by
                      simp only [wheelGraph, List.mem_range, j]; split <;> omega
                    constructor
                    · rintro (rfl | rfl | rfl)
                      · rcases (hset_orig a).mp (Or.inl rfl) with rfl | rfl | rfl
                        · exact Or.inl he0
                        · exact Or.inr (Or.inl hei)
                        · exact Or.inr (Or.inr hej)
                      · rcases (hset_orig b).mp (Or.inr (Or.inl rfl)) with rfl | rfl | rfl
                        · exact Or.inl he0
                        · exact Or.inr (Or.inl hei)
                        · exact Or.inr (Or.inr hej)
                      · rcases (hset_orig c).mp (Or.inr (Or.inr rfl)) with rfl | rfl | rfl
                        · exact Or.inl he0
                        · exact Or.inr (Or.inl hei)
                        · exact Or.inr (Or.inr hej)
                    · rintro (rfl | rfl | rfl)
                      · rcases (hset_orig 0).mpr (Or.inl rfl) with h | h | h
                        · exact Or.inl (by rw [← h, he0])
                        · exact Or.inr (Or.inl (by rw [← h, he0]))
                        · exact Or.inr (Or.inr (by rw [← h, he0]))
                      · rcases (hset_orig i).mpr (Or.inr (Or.inl rfl)) with h | h | h
                        · exact Or.inl (by rw [← h, hei])
                        · exact Or.inr (Or.inl (by rw [← h, hei]))
                        · exact Or.inr (Or.inr (by rw [← h, hei]))
                      · rcases (hset_orig j).mpr (Or.inr (Or.inr rfl)) with h | h | h
                        · exact Or.inl (by rw [← h, hej])
                        · exact Or.inr (Or.inl (by rw [← h, hej]))
                        · exact Or.inr (Or.inr (by rw [← h, hej]))
                  rw [applyDeltaY_eq_of_set_eq ht2 ht_canon hset_rot] at hred2
                  exact canReduceIn_of_isMinor (wheelGraph_deltaY_last_has_minor hk hw' ht_canon) hred2

where
  sp_step_preserves_opt_reach {G G' : Multigraph} {m : Nat} (h : SPReach G G') :
      CanReduceIn G m ↔ CanReduceIn G' m := by
    induction h with
    | refl _ => exact Iff.rfl
    | head hsp _ ih => exact (sp_step_preserves_opt hsp).trans ih

/-- **Theorem 3 (Exact Unrestricted Wheel Formula)**:
    For all `k ≥ 3`, `W_k` cannot be reduced in `k - 3` unrestricted `Y-Δ`/`Δ-Y` moves. -/
theorem wheelGraph_L_ge (k : Nat) (hk : 3 ≤ k) : ¬ CanReduceIn (wheelGraph k) (k - 3) := by
  intro h
  have := wheelGraph_L_ge_nat k hk (k - 3) h
  omega

end WheelFormula

/-! ## Section 3: Theorem 1 (Unrestricted Disjoint-Union Superadditivity) -/

section DisjointUnion

open ReduceIt.OptimalYDelta

/-- Two multigraphs have disjoint vertex sets. -/
def DisjointVerts (A B : Multigraph) : Prop :=
  ∀ v, v ∈ A.verts → v ∉ B.verts

theorem DisjointVerts.symm {A B : Multigraph} (h : DisjointVerts A B) : DisjointVerts B A :=
  fun v hvB hvA => h v hvA hvB

/-- Merge two vertex lists into a strictly sorted list (assuming `l₂` is strictly sorted). -/
def mergeVerts (l₁ l₂ : List Nat) : List Nat :=
  l₁.foldr insertSorted l₂

theorem mem_mergeVerts {x : Nat} {l₁ l₂ : List Nat} :
    x ∈ mergeVerts l₁ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by
  induction l₁ with
  | nil => simp [mergeVerts]
  | cons a t ih =>
      simp only [mergeVerts, List.foldr_cons, mem_insertSorted, List.mem_cons]
      rw [← mergeVerts, ih]
      constructor
      · rintro (rfl | ht | h2)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ht)
        · exact Or.inr h2
      · rintro ((rfl | ht) | h2)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr h2)

theorem pairwise_mergeVerts (l₁ : List Nat) {l₂ : List Nat} (h₂ : l₂.Pairwise (· < ·)) :
    (mergeVerts l₁ l₂).Pairwise (· < ·) := by
  induction l₁ with
  | nil => exact h₂
  | cons a t ih => exact pairwise_insertSorted ih

/-- Disjoint union of two multigraphs `A` and `B`. -/
def disjointUnion (A B : Multigraph) : Multigraph where
  verts := mergeVerts A.verts B.verts
  sorted := pairwise_mergeVerts A.verts B.sorted
  mult x y := A.mult x y + B.mult x y
  symm x y := by rw [A.symm, B.symm]
  supported x y hpos := by
    simp only [mem_mergeVerts]
    by_cases hA : 0 < A.mult x y
    · have ⟨hx, hy⟩ := A.supported x y hA
      exact ⟨Or.inl hx, Or.inl hy⟩
    · have hB : 0 < B.mult x y := by omega
      have ⟨hx, hy⟩ := B.supported x y hB
      exact ⟨Or.inr hx, Or.inr hy⟩

theorem disjointUnion_comm (A B : Multigraph) : disjointUnion A B = disjointUnion B A := by
  apply Multigraph.ext
  · intro x; simp only [disjointUnion, mem_mergeVerts]; exact Or.comm
  · intro x y; simp only [disjointUnion]; exact Nat.add_comm _ _

private theorem disjointUnion_mult_left {A B : Multigraph} (hd : DisjointVerts A B)
    {x y : Nat} (hx : x ∈ A.verts) : (disjointUnion A B).mult x y = A.mult x y := by
  simp only [disjointUnion, B.mult_eq_zero_of_not_mem_left (hd x hx), Nat.add_zero]

private theorem disjointUnion_mult_right {A B : Multigraph} (hd : DisjointVerts A B)
    {x y : Nat} (hx : x ∈ B.verts) : (disjointUnion A B).mult x y = B.mult x y := by
  simp only [disjointUnion, A.mult_eq_zero_of_not_mem_left (hd.symm x hx), Nat.zero_add]

private theorem disjointUnion_pos_side {A B : Multigraph} (_hd : DisjointVerts A B)
    {x y : Nat} (hpos : 0 < (disjointUnion A B).mult x y) :
    (x ∈ A.verts ∧ y ∈ A.verts ∧ 0 < A.mult x y) ∨
    (x ∈ B.verts ∧ y ∈ B.verts ∧ 0 < B.mult x y) := by
  simp only [disjointUnion] at hpos
  by_cases hA : 0 < A.mult x y
  · have ⟨hx, hy⟩ := A.supported x y hA
    exact Or.inl ⟨hx, hy, hA⟩
  · have hB : 0 < B.mult x y := by omega
    have ⟨hx, hy⟩ := B.supported x y hB
    exact Or.inr ⟨hx, hy, hB⟩

private theorem disjointUnion_deleteEdge_left {A B : Multigraph} (hd : DisjointVerts A B)
    {u v : Nat} (hu : u ∈ A.verts) (hv : v ∈ A.verts) :
    (disjointUnion A B).deleteEdge u v = disjointUnion (A.deleteEdge u v) B := by
  apply Multigraph.ext
  · intro x; rfl
  · intro x y
    simp only [disjointUnion, Multigraph.deleteEdge]
    split
    · rename_i h
      have hB : B.mult x y = 0 := by
        rcases h with ⟨hxu, _⟩ | ⟨hxv, _⟩
        · rw [hxu]; exact B.mult_eq_zero_of_not_mem_left (hd u hu)
        · rw [hxv]; exact B.mult_eq_zero_of_not_mem_left (hd v hv)
      omega
    · rfl

private theorem disjointUnion_addEdge_left {A B : Multigraph}
    {u v : Nat} (hu : u ∈ A.verts) (hv : v ∈ A.verts)
    (hu' : u ∈ (disjointUnion A B).verts) (hv' : v ∈ (disjointUnion A B).verts) :
    (disjointUnion A B).addEdge u v hu' hv' = disjointUnion (A.addEdge u v hu hv) B := by
  apply Multigraph.ext
  · intro x; rfl
  · intro x y
    simp only [disjointUnion, Multigraph.addEdge]
    omega

private theorem disjointUnion_deleteIsoVertex_left {A B : Multigraph} (hd : DisjointVerts A B)
    {v : Nat} (hv : v ∈ A.verts)
    (hisoU : ∀ x, (disjointUnion A B).mult v x = 0)
    (hisoA : ∀ x, A.mult v x = 0) :
    (disjointUnion A B).deleteIsoVertex v hisoU = disjointUnion (A.deleteIsoVertex v hisoA) B := by
  apply Multigraph.ext
  · intro x
    simp only [disjointUnion, Multigraph.deleteIsoVertex, mem_eraseSorted, mem_mergeVerts]
    have hvB : v ∉ B.verts := hd v hv
    constructor
    · rintro ⟨hxA | hxB, hxv⟩
      · exact Or.inl ⟨hxA, hxv⟩
      · exact Or.inr hxB
    · rintro (⟨hxA, hxv⟩ | hxB)
      · exact ⟨Or.inl hxA, hxv⟩
      · exact ⟨Or.inr hxB, fun h => hvB (h ▸ hxB)⟩
  · intro x y; rfl

private theorem disjointUnion_addIsoVertex_left {A B : Multigraph} {w : Nat} :
    (disjointUnion A B).addIsoVertex w = disjointUnion (A.addIsoVertex w) B := by
  apply Multigraph.ext
  · intro x
    simp only [disjointUnion, Multigraph.addIsoVertex, mem_insertSorted, mem_mergeVerts]
    constructor
    · rintro (rfl | hxA | hxB)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hxA)
      · exact Or.inr hxB
    · rintro ((rfl | hxA) | hxB)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxA)
      · exact Or.inr (Or.inr hxB)
  · intro x y; rfl

private theorem disjointUnion_spStep_split {A B G' : Multigraph} (hd : DisjointVerts A B)
    (hsp : SPStep (disjointUnion A B) G') :
    (∃ A', SPStep A A' ∧ DisjointVerts A' B ∧ G' = disjointUnion A' B) ∨
    (∃ B', SPStep B B' ∧ DisjointVerts A B' ∧ G' = disjointUnion A B') := by
  cases hsp with
  | loopDel v hloop =>
      rcases disjointUnion_pos_side hd (by omega : 0 < (disjointUnion A B).mult v v) with
        ⟨hvA, _, hA⟩ | ⟨hvB, _, hB⟩
      · left
        refine ⟨A.deleteEdge v v, .loopDel A v (by omega), hd,
          disjointUnion_deleteEdge_left hd hvA hvA⟩
      · right
        refine ⟨B.deleteEdge v v, .loopDel B v (by omega), hd, ?_⟩
        rw [disjointUnion_comm A B, disjointUnion_deleteEdge_left hd.symm hvB hvB, disjointUnion_comm]
  | parallelMerge u v hne hmult =>
      rcases disjointUnion_pos_side hd (by omega : 0 < (disjointUnion A B).mult u v) with
        ⟨huA, hvA, _⟩ | ⟨huB, hvB, _⟩
      · left
        have hA2 : 2 ≤ A.mult u v := by rw [← disjointUnion_mult_left hd huA]; exact hmult
        refine ⟨A.deleteEdge u v, .parallelMerge A u v hne hA2, hd,
          disjointUnion_deleteEdge_left hd huA hvA⟩
      · right
        have hB2 : 2 ≤ B.mult u v := by rw [← disjointUnion_mult_right hd huB]; exact hmult
        refine ⟨B.deleteEdge u v, .parallelMerge B u v hne hB2, hd, ?_⟩
        rw [disjointUnion_comm A B, disjointUnion_deleteEdge_left hd.symm huB hvB, disjointUnion_comm]
  | leafDel v a hl =>
      have hpos_va : 0 < (disjointUnion A B).mult v a := by rw [hl.2.2.1]; omega
      rcases disjointUnion_pos_side hd hpos_va with
        ⟨hvA, haA, _⟩ | ⟨hvB, haB, _⟩
      · left
        have hlA : A.IsLeaf v a := by
          refine ⟨hvA, hl.2.1, ?_, ?_⟩
          · rw [← disjointUnion_mult_left hd hvA]; exact hl.2.2.1
          · intro z hza; rw [← disjointUnion_mult_left hd hvA]; exact hl.2.2.2 z hza
        refine ⟨A.applyLeafDel v a hlA, .leafDel A v a hlA, ?_, ?_⟩
        · intro x hx
          simp only [Multigraph.applyLeafDel, Multigraph.deleteIsoVertex, Multigraph.deleteEdge,
            mem_eraseSorted] at hx
          exact hd x hx.1
        · have h1 := disjointUnion_deleteEdge_left hd hvA haA
          apply Multigraph.ext
          · intro x
            simp only [Multigraph.applyLeafDel, disjointUnion, Multigraph.deleteIsoVertex,
              Multigraph.deleteEdge, mem_eraseSorted, mem_mergeVerts]
            have hvB : v ∉ B.verts := hd v hvA
            constructor
            · rintro ⟨hxA | hxB, hxv⟩; exact Or.inl ⟨hxA, hxv⟩; exact Or.inr hxB
            · rintro (⟨hxA, hxv⟩ | hxB); exact ⟨Or.inl hxA, hxv⟩; exact ⟨Or.inr hxB, fun h => hvB (h ▸ hxB)⟩
          · intro x y
            have := congrArg (fun M => M.mult x y) h1
            simpa [Multigraph.applyLeafDel, Multigraph.deleteIsoVertex] using this
      · right
        have hlB : B.IsLeaf v a := by
          refine ⟨hvB, hl.2.1, ?_, ?_⟩
          · rw [← disjointUnion_mult_right hd hvB]; exact hl.2.2.1
          · intro z hza; rw [← disjointUnion_mult_right hd hvB]; exact hl.2.2.2 z hza
        refine ⟨B.applyLeafDel v a hlB, .leafDel B v a hlB, ?_, ?_⟩
        · intro x hxA hxB
          simp only [Multigraph.applyLeafDel, Multigraph.deleteIsoVertex, Multigraph.deleteEdge,
            mem_eraseSorted] at hxB
          exact hd x hxA hxB.1
        · apply Multigraph.ext
          · intro x
            simp only [Multigraph.applyLeafDel, disjointUnion, Multigraph.deleteIsoVertex,
              Multigraph.deleteEdge, mem_eraseSorted, mem_mergeVerts]
            have hvA : v ∉ A.verts := hd.symm v hvB
            constructor
            · rintro ⟨hxA | hxB, hxv⟩; exact Or.inl hxA; exact Or.inr ⟨hxB, hxv⟩
            · rintro (hxA | ⟨hxB, hxv⟩); exact ⟨Or.inl hxA, fun h => hvA (h ▸ hxA)⟩; exact ⟨Or.inr hxB, hxv⟩
          · intro x y
            have h1 : ((disjointUnion A B).deleteEdge v a).mult x y =
                (disjointUnion A (B.deleteEdge v a)).mult x y := by
              rw [disjointUnion_comm A B, disjointUnion_deleteEdge_left hd.symm hvB haB, disjointUnion_comm]
            simpa [Multigraph.applyLeafDel, Multigraph.deleteIsoVertex] using h1
  | series v a b hs =>
      have hpos_va : 0 < (disjointUnion A B).mult v a := by rw [hs.2.2.2.2.1]; omega
      rcases disjointUnion_pos_side hd hpos_va with
        ⟨hvA, haA, _⟩ | ⟨hvB, haB, _⟩
      · left
        have hbA : b ∈ A.verts := by
          have hpos : 0 < A.mult v b := by rw [← disjointUnion_mult_left hd hvA]; have := hs.2.2.2.2.2.1; omega
          exact (A.supported v b hpos).2
        have hsA : A.IsSeries v a b := by
          refine ⟨hvA, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_, ?_, ?_⟩
          · rw [← disjointUnion_mult_left hd hvA]; exact hs.2.2.2.2.1
          · rw [← disjointUnion_mult_left hd hvA]; exact hs.2.2.2.2.2.1
          · intro z hza hzb; rw [← disjointUnion_mult_left hd hvA]; exact hs.2.2.2.2.2.2 z hza hzb
        refine ⟨A.applySeries v a b hsA, .series A v a b hsA, ?_, ?_⟩
        · intro x hx
          simp only [Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
            Multigraph.deleteEdge, mem_eraseSorted] at hx
          exact hd x hx.1
        · apply Multigraph.ext
          · intro x
            simp only [Multigraph.applySeries, disjointUnion, Multigraph.addEdge,
              Multigraph.deleteIsoVertex, Multigraph.deleteEdge, mem_eraseSorted, mem_mergeVerts]
            have hvB : v ∉ B.verts := hd v hvA
            constructor
            · rintro ⟨hxA | hxB, hxv⟩; exact Or.inl ⟨hxA, hxv⟩; exact Or.inr hxB
            · rintro (⟨hxA, hxv⟩ | hxB); exact ⟨Or.inl hxA, hxv⟩; exact ⟨Or.inr hxB, fun h => hvB (h ▸ hxB)⟩
          · intro x y
            have h1 := congrArg (fun M => M.mult x y)
              (disjointUnion_deleteEdge_left hd hvA haA)
            have h2 := congrArg (fun M => M.mult x y)
              (disjointUnion_deleteEdge_left (A := A.deleteEdge v a) (B := B) hd hvA hbA)
            simp only [Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
              disjointUnion] at h1 h2 ⊢
            simp only [Multigraph.deleteEdge] at h1 h2 ⊢
            omega
      · right
        have hbB : b ∈ B.verts := by
          have hpos : 0 < B.mult v b := by rw [← disjointUnion_mult_right hd hvB]; have := hs.2.2.2.2.2.1; omega
          exact (B.supported v b hpos).2
        have hsB : B.IsSeries v a b := by
          refine ⟨hvB, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_, ?_, ?_⟩
          · rw [← disjointUnion_mult_right hd hvB]; exact hs.2.2.2.2.1
          · rw [← disjointUnion_mult_right hd hvB]; exact hs.2.2.2.2.2.1
          · intro z hza hzb; rw [← disjointUnion_mult_right hd hvB]; exact hs.2.2.2.2.2.2 z hza hzb
        refine ⟨B.applySeries v a b hsB, .series B v a b hsB, ?_, ?_⟩
        · intro x hxA hxB
          simp only [Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
            Multigraph.deleteEdge, mem_eraseSorted] at hxB
          exact hd x hxA hxB.1
        · apply Multigraph.ext
          · intro x
            simp only [Multigraph.applySeries, disjointUnion, Multigraph.addEdge,
              Multigraph.deleteIsoVertex, Multigraph.deleteEdge, mem_eraseSorted, mem_mergeVerts]
            have hvA : v ∉ A.verts := hd.symm v hvB
            constructor
            · rintro ⟨hxA | hxB, hxv⟩; exact Or.inl hxA; exact Or.inr ⟨hxB, hxv⟩
            · rintro (hxA | ⟨hxB, hxv⟩); exact ⟨Or.inl hxA, fun h => hvA (h ▸ hxA)⟩; exact ⟨Or.inr hxB, hxv⟩
          · intro x y
            have h1 : (((disjointUnion A B).deleteEdge v a).deleteEdge v b).mult x y =
                (disjointUnion A ((B.deleteEdge v a).deleteEdge v b)).mult x y := by
              rw [disjointUnion_comm A B, disjointUnion_deleteEdge_left hd.symm hvB haB,
                disjointUnion_deleteEdge_left (A := B.deleteEdge v a) (B := A) hd.symm hvB hbB,
                disjointUnion_comm]
            simp only [Multigraph.applySeries, Multigraph.addEdge, Multigraph.deleteIsoVertex,
              disjointUnion] at h1 ⊢
            simp only [Multigraph.deleteEdge] at h1 ⊢
            omega

private theorem disjointUnion_ydStep_split {A B G' : Multigraph} (hd : DisjointVerts A B)
    (hyd : YDStep (disjointUnion A B) G') :
    (∃ A', YDStep A A' ∧ DisjointVerts A' B ∧ G' = disjointUnion A' B) ∨
    (∃ B', YDStep B B' ∧ DisjointVerts A B' ∧ G' = disjointUnion A B') := by
  cases hyd with
  | yDelta hydStep =>
      cases hydStep with
      | yDelta v a b c hw =>
          have hpos_va : 0 < (disjointUnion A B).mult v a := by rw [hw.2.2.2.2.2.2.2.1]; omega
          rcases disjointUnion_pos_side hd hpos_va with
            ⟨hvA, haA, _⟩ | ⟨hvB, haB, _⟩
          · left
            have hbA : b ∈ A.verts := (A.supported v b (by rw [← disjointUnion_mult_left hd hvA]; have := hw.2.2.2.2.2.2.2.2.1; omega)).2
            have hcA : c ∈ A.verts := (A.supported v c (by rw [← disjointUnion_mult_left hd hvA]; have := hw.2.2.2.2.2.2.2.2.2.1; omega)).2
            have hwA : A.IsWye v a b c := by
              refine ⟨hvA, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
              · rw [← disjointUnion_mult_left hd hvA]; exact hw.2.2.2.2.2.2.2.1
              · rw [← disjointUnion_mult_left hd hvA]; exact hw.2.2.2.2.2.2.2.2.1
              · rw [← disjointUnion_mult_left hd hvA]; exact hw.2.2.2.2.2.2.2.2.2.1
              · intro z hza hzb hzc; rw [← disjointUnion_mult_left hd hvA]; exact hw.2.2.2.2.2.2.2.2.2.2 z hza hzb hzc
            refine ⟨A.applyYDelta v a b c hwA, .yDelta (.yDelta A v a b c hwA), ?_, ?_⟩
            · intro x hx
              simp only [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
                Multigraph.deleteEdge, mem_eraseSorted] at hx
              exact hd x hx.1
            · apply Multigraph.ext
              · intro x
                simp only [Multigraph.applyYDelta, disjointUnion, Multigraph.addEdge,
                  Multigraph.deleteIsoVertex, Multigraph.deleteEdge, mem_eraseSorted, mem_mergeVerts]
                have hvB : v ∉ B.verts := hd v hvA
                constructor
                · rintro ⟨hxA | hxB, hxv⟩; exact Or.inl ⟨hxA, hxv⟩; exact Or.inr hxB
                · rintro (⟨hxA, hxv⟩ | hxB); exact ⟨Or.inl hxA, hxv⟩; exact ⟨Or.inr hxB, fun h => hvB (h ▸ hxB)⟩
              · intro x y
                have hdel : ((((disjointUnion A B).deleteEdge v a).deleteEdge v b).deleteEdge v c).mult x y =
                    (disjointUnion (((A.deleteEdge v a).deleteEdge v b).deleteEdge v c) B).mult x y := by
                  rw [disjointUnion_deleteEdge_left hd hvA haA,
                    disjointUnion_deleteEdge_left (A := A.deleteEdge v a) (B := B) hd hvA hbA,
                    disjointUnion_deleteEdge_left (A := (A.deleteEdge v a).deleteEdge v b) (B := B) hd hvA hcA]
                simp only [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
                  disjointUnion] at hdel ⊢
                simp only [Multigraph.deleteEdge] at hdel ⊢
                omega
          · right
            have hbB : b ∈ B.verts := (B.supported v b (by rw [← disjointUnion_mult_right hd hvB]; have := hw.2.2.2.2.2.2.2.2.1; omega)).2
            have hcB : c ∈ B.verts := (B.supported v c (by rw [← disjointUnion_mult_right hd hvB]; have := hw.2.2.2.2.2.2.2.2.2.1; omega)).2
            have hwB : B.IsWye v a b c := by
              refine ⟨hvB, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
              · rw [← disjointUnion_mult_right hd hvB]; exact hw.2.2.2.2.2.2.2.1
              · rw [← disjointUnion_mult_right hd hvB]; exact hw.2.2.2.2.2.2.2.2.1
              · rw [← disjointUnion_mult_right hd hvB]; exact hw.2.2.2.2.2.2.2.2.2.1
              · intro z hza hzb hzc; rw [← disjointUnion_mult_right hd hvB]; exact hw.2.2.2.2.2.2.2.2.2.2 z hza hzb hzc
            refine ⟨B.applyYDelta v a b c hwB, .yDelta (.yDelta B v a b c hwB), ?_, ?_⟩
            · intro x hxA hxB
              simp only [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
                Multigraph.deleteEdge, mem_eraseSorted] at hxB
              exact hd x hxA hxB.1
            · apply Multigraph.ext
              · intro x
                simp only [Multigraph.applyYDelta, disjointUnion, Multigraph.addEdge,
                  Multigraph.deleteIsoVertex, Multigraph.deleteEdge, mem_eraseSorted, mem_mergeVerts]
                have hvA : v ∉ A.verts := hd.symm v hvB
                constructor
                · rintro ⟨hxA | hxB, hxv⟩; exact Or.inl hxA; exact Or.inr ⟨hxB, hxv⟩
                · rintro (hxA | ⟨hxB, hxv⟩); exact ⟨Or.inl hxA, fun h => hvA (h ▸ hxA)⟩; exact ⟨Or.inr hxB, hxv⟩
              · intro x y
                have hdel : ((((disjointUnion A B).deleteEdge v a).deleteEdge v b).deleteEdge v c).mult x y =
                    (disjointUnion A (((B.deleteEdge v a).deleteEdge v b).deleteEdge v c)).mult x y := by
                  rw [disjointUnion_comm A B, disjointUnion_deleteEdge_left hd.symm hvB haB,
                    disjointUnion_deleteEdge_left (A := B.deleteEdge v a) (B := A) hd.symm hvB hbB,
                    disjointUnion_deleteEdge_left (A := (B.deleteEdge v a).deleteEdge v b) (B := A) hd.symm hvB hcB,
                    disjointUnion_comm]
                simp only [Multigraph.applyYDelta, Multigraph.addEdge, Multigraph.deleteIsoVertex,
                  disjointUnion] at hdel ⊢
                simp only [Multigraph.deleteEdge] at hdel ⊢
                omega
  | deltaY hdyStep =>
      cases hdyStep with
      | deltaY a b c w ht hw =>
          have hwA : w ∉ A.verts := fun h => hw (mem_mergeVerts.mpr (Or.inl h))
          have hwB : w ∉ B.verts := fun h => hw (mem_mergeVerts.mpr (Or.inr h))
          rcases disjointUnion_pos_side hd ht.2.2.2.1 with
            ⟨haA, hbA, habA⟩ | ⟨haB, hbB, habB⟩
          · left
            have hbcA : 0 < A.mult b c := by rw [← disjointUnion_mult_left hd hbA]; exact ht.2.2.2.2.1
            have hcA : c ∈ A.verts := (A.supported b c hbcA).2
            have hcaA : 0 < A.mult c a := by rw [← disjointUnion_mult_left hd hcA]; exact ht.2.2.2.2.2
            have htA : A.IsTriangle a b c := ⟨ht.1, ht.2.1, ht.2.2.1, habA, hbcA, hcaA⟩
            refine ⟨A.applyDeltaY a b c w htA, .deltaY (.deltaY A a b c w htA hwA), ?_, ?_⟩
            · intro x hx
              simp only [Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
                Multigraph.deleteEdge, mem_insertSorted] at hx
              rcases hx with rfl | hxA
              · exact hwB
              · exact hd x hxA
            · apply Multigraph.ext
              · intro x
                simp only [Multigraph.applyDeltaY, disjointUnion, Multigraph.addEdge,
                  Multigraph.addIsoVertex, Multigraph.deleteEdge, mem_insertSorted, mem_mergeVerts]
                constructor
                · rintro (rfl | hxA | hxB); exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr hxA); exact Or.inr hxB
                · rintro ((rfl | hxA) | hxB); exact Or.inl rfl; exact Or.inr (Or.inl hxA); exact Or.inr (Or.inr hxB)
              · intro x y
                have hdel : ((((disjointUnion A B).deleteEdge a b).deleteEdge b c).deleteEdge c a).mult x y =
                    (disjointUnion (((A.deleteEdge a b).deleteEdge b c).deleteEdge c a) B).mult x y := by
                  rw [disjointUnion_deleteEdge_left hd haA hbA,
                    disjointUnion_deleteEdge_left (A := A.deleteEdge a b) (B := B) hd hbA hcA,
                    disjointUnion_deleteEdge_left (A := (A.deleteEdge a b).deleteEdge b c) (B := B) hd hcA haA]
                simp only [Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
                  disjointUnion] at hdel ⊢
                simp only [Multigraph.deleteEdge] at hdel ⊢
                omega
          · right
            have hbcB : 0 < B.mult b c := by rw [← disjointUnion_mult_right hd hbB]; exact ht.2.2.2.2.1
            have hcB : c ∈ B.verts := (B.supported b c hbcB).2
            have hcaB : 0 < B.mult c a := by rw [← disjointUnion_mult_right hd hcB]; exact ht.2.2.2.2.2
            have htB : B.IsTriangle a b c := ⟨ht.1, ht.2.1, ht.2.2.1, habB, hbcB, hcaB⟩
            refine ⟨B.applyDeltaY a b c w htB, .deltaY (.deltaY B a b c w htB hwB), ?_, ?_⟩
            · intro x hxA hxB
              simp only [Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
                Multigraph.deleteEdge, mem_insertSorted] at hxB
              rcases hxB with rfl | hxB'
              · exact hwA hxA
              · exact hd x hxA hxB'
            · apply Multigraph.ext
              · intro x
                simp only [Multigraph.applyDeltaY, disjointUnion, Multigraph.addEdge,
                  Multigraph.addIsoVertex, Multigraph.deleteEdge, mem_insertSorted, mem_mergeVerts]
                constructor
                · rintro (rfl | hxA | hxB); exact Or.inr (Or.inl rfl); exact Or.inl hxA; exact Or.inr (Or.inr hxB)
                · rintro (hxA | (rfl | hxB)); exact Or.inr (Or.inl hxA); exact Or.inl rfl; exact Or.inr (Or.inr hxB)
              · intro x y
                have hdel : ((((disjointUnion A B).deleteEdge a b).deleteEdge b c).deleteEdge c a).mult x y =
                    (disjointUnion A (((B.deleteEdge a b).deleteEdge b c).deleteEdge c a)).mult x y := by
                  rw [disjointUnion_comm A B, disjointUnion_deleteEdge_left hd.symm haB hbB,
                    disjointUnion_deleteEdge_left (A := B.deleteEdge a b) (B := A) hd.symm hbB hcB,
                    disjointUnion_deleteEdge_left (A := (B.deleteEdge a b).deleteEdge b c) (B := A) hd.symm hcB haB,
                    disjointUnion_comm]
                simp only [Multigraph.applyDeltaY, Multigraph.addEdge, Multigraph.addIsoVertex,
                  disjointUnion] at hdel ⊢
                simp only [Multigraph.deleteEdge] at hdel ⊢
                omega

/-- **Theorem 1 (`disjointUnion_L_ge`)**:
    Unrestricted `Y-Δ`/`Δ-Y`/SP reduction cost is superadditive across disjoint unions:
    if `A ⊔ B` reduces in `k` `Y-Δ`/`Δ-Y` moves, then there exist `kA, kB` with
    `kA + kB ≤ k` such that `A` reduces in `kA` moves and `B` reduces in `kB` moves. -/
theorem disjointUnion_L_ge {A B : Multigraph} {k : Nat}
    (hd : DisjointVerts A B) (h : CanReduceIn (disjointUnion A B) k) :
    ∃ kA kB, kA + kB ≤ k ∧ CanReduceIn A kA ∧ CanReduceIn B kB := by
  suffices hmain : ∀ G k, CanReduceIn G k →
      ∀ A B, DisjointVerts A B → G = disjointUnion A B →
      ∃ kA kB, kA + kB ≤ k ∧ CanReduceIn A kA ∧ CanReduceIn B kB by
    exact hmain (disjointUnion A B) k h A B hd rfl
  intro G k hred
  induction hred with
  | done h0 =>
      intro A B _ hEq
      subst hEq
      rw [Multigraph.numEdges_eq_zero_iff] at h0
      have hA0 : A.numEdges = 0 := by
        rw [Multigraph.numEdges_eq_zero_iff]; intro u v; have := h0 u v; simp [disjointUnion] at this; omega
      have hB0 : B.numEdges = 0 := by
        rw [Multigraph.numEdges_eq_zero_iff]; intro u v; have := h0 u v; simp [disjointUnion] at this; omega
      exact ⟨0, 0, Nat.zero_le _, .done hA0, .done hB0⟩
  | sp hsp _ ih =>
      intro A B hd hEq
      subst hEq
      rcases disjointUnion_spStep_split hd hsp with
        ⟨A', hspA, hd', hEq'⟩ | ⟨B', hspB, hd', hEq'⟩
      · rcases ih A' B hd' hEq' with ⟨kA, kB, hle, hA, hB⟩
        exact ⟨kA, kB, hle, .sp hspA hA, hB⟩
      · rcases ih A B' hd' hEq' with ⟨kA, kB, hle, hA, hB⟩
        exact ⟨kA, kB, hle, hA, .sp hspB hB⟩
  | yd hyd _ ih =>
      intro A B hd hEq
      subst hEq
      rcases disjointUnion_ydStep_split hd hyd with
        ⟨A', hydA, hd', hEq'⟩ | ⟨B', hydB, hd', hEq'⟩
      · rcases ih A' B hd' hEq' with ⟨kA, kB, hle, hA, hB⟩
        exact ⟨kA + 1, kB, by omega, .yd hydA hA, hB⟩
      · rcases ih A B' hd' hEq' with ⟨kA, kB, hle, hA, hB⟩
        exact ⟨kA, kB + 1, by omega, hA, .yd hydB hB⟩

end DisjointUnion

/-! ## Section 4: Theorem 4 (Embedding-Free `Ω(n)` Lower Bound on Disjoint `W₄`-Packings & `G_{k×k}`) -/

section LinearLowerBound

open ReduceIt.OptimalYDelta

/-- The empty multigraph (0 vertices, 0 edges). -/
def emptyMultigraph : Multigraph where
  verts := []
  sorted := List.Pairwise.nil
  mult _ _ := 0
  symm _ _ := rfl
  supported _ _ h := by omega

private theorem pairwise_map_add (d : Nat) {l : List Nat} (hl : l.Pairwise (· < ·)) :
    (l.map (· + d)).Pairwise (· < ·) := by
  induction hl with
  | nil => exact List.Pairwise.nil
  | cons h1 _ ih =>
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih⟩
      rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
      have := h1 x hx
      omega

/-- Shift all vertex labels of a multigraph by `+ d`. -/
def shiftVerts (d : Nat) (G : Multigraph) : Multigraph where
  verts := G.verts.map (· + d)
  sorted := pairwise_map_add d G.sorted
  mult x y := if d ≤ x ∧ d ≤ y then G.mult (x - d) (y - d) else 0
  symm x y := by
    by_cases hx : d ≤ x <;> by_cases hy : d ≤ y <;> simp [hx, hy, G.symm]
  supported x y hpos := by
    split at hpos
    · rename_i h
      have ⟨hx, hy⟩ := G.supported (x - d) (y - d) hpos
      refine ⟨List.mem_map.mpr ⟨x - d, hx, by omega⟩, List.mem_map.mpr ⟨y - d, hy, by omega⟩⟩
    · omega

/-- `G` is isomorphic to `shiftVerts d G`. -/
def shiftVertsIso (d : Nat) (G : Multigraph) : GraphIso G (shiftVerts d G) where
  toFun x := x + d
  invFun y := y - d
  map_mem x hx := List.mem_map.mpr ⟨x, hx, rfl⟩
  inv_mem y hy := by
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    simpa using hx
  left_inv x _ := Nat.add_sub_cancel x d
  right_inv y hy := by
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    omega
  map_mult x _ y _ := by
    simp [shiftVerts]

/-- `m` vertex-disjoint copies of `W₄` on vertices `0, ..., 5*m - 1`. -/
def disjointCopiesW4 : Nat → Multigraph
  | 0 => emptyMultigraph
  | m + 1 => disjointUnion (disjointCopiesW4 m) (shiftVerts (5 * m) (wheelGraph 4))

private theorem mem_disjointCopiesW4 {m v : Nat} :
    v ∈ (disjointCopiesW4 m).verts ↔ v < 5 * m := by
  induction m with
  | zero => simp [disjointCopiesW4, emptyMultigraph]
  | succ m ih =>
      simp only [disjointCopiesW4, disjointUnion, mem_mergeVerts, ih, shiftVerts,
        wheelGraph, List.mem_map, List.mem_range]
      constructor
      · rintro (h | ⟨x, hx, rfl⟩) <;> omega
      · intro h
        by_cases hlt : v < 5 * m
        · exact Or.inl hlt
        · exact Or.inr ⟨v - 5 * m, by omega, by omega⟩

/-- Lower bound on `m` vertex-disjoint copies of `W₄`: `L_unrest(m · W₄) ≥ 2 * m`. -/
theorem disjointCopiesW4_L_ge : ∀ (m k : Nat), CanReduceIn (disjointCopiesW4 m) k → 2 * m ≤ k
  | 0, _, _ => Nat.zero_le _
  | m + 1, k, hred => by
      have hd : DisjointVerts (disjointCopiesW4 m) (shiftVerts (5 * m) (wheelGraph 4)) := by
        intro v hv1 hv2
        rw [mem_disjointCopiesW4] at hv1
        simp only [shiftVerts, List.mem_map] at hv2
        rcases hv2 with ⟨x, _, rfl⟩
        omega
      rcases disjointUnion_L_ge hd hred with ⟨kA, kB, hle, hA, hB⟩
      have h1 : 2 * m ≤ kA := disjointCopiesW4_L_ge m kA hA
      have hW4 : CanReduceIn (wheelGraph 4) kB :=
        canReduceIn_of_iso ⟨(shiftVertsIso (5 * m) (wheelGraph 4)).symm⟩ hB
      have h2 : 2 ≤ kB := wheelGraph_L_ge_nat 4 (by omega) kB hW4
      omega

/-- **Theorem 4a (`disjoint_copies_W4_L_ge`)**:
    Any multigraph `G` containing `m` vertex-disjoint copies of `W₄` as a minor
    requires at least `2 * m` unrestricted `Y-Δ`/`Δ-Y` moves. -/
theorem disjoint_copies_W4_L_ge {G : Multigraph} {m k : Nat}
    (hmin : IsMinor (disjointCopiesW4 m) G) (hred : CanReduceIn G k) :
    2 * m ≤ k :=
  disjointCopiesW4_L_ge m k (canReduceIn_of_isMinor hmin hred)

/-- Edge predicate for the `k × k` grid graph `G_{k×k}` on `{0, ..., k*k - 1}`,
    where vertex `r * k + c` (`0 ≤ r < k, 0 ≤ c < k`) represents cell `(r, c)`. -/
def gridEdge (k x y : Nat) : Bool :=
  (x < k * k && y < k * k) &&
  let rx := x / k; let cx := x % k
  let ry := y / k; let cy := y % k
  ((rx == ry) && ((cx + 1 == cy) || (cy + 1 == cx))) ||
  ((cx == cy) && ((rx + 1 == ry) || (ry + 1 == rx)))

private theorem gridEdge_symm (k x y : Nat) : gridEdge k x y = gridEdge k y x := by
  have hiff : gridEdge k x y = true ↔ gridEdge k y x = true := by
    unfold gridEdge
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  cases h1 : gridEdge k x y <;> cases h2 : gridEdge k y x
  · rfl
  · exact absurd (hiff.mpr h2) (by simp [h1])
  · exact absurd (hiff.mp h1) (by simp [h2])
  · rfl

/-- The `k × k` grid graph `G_{k×k}` (`n = k²` vertices). -/
def gridGraph (k : Nat) : Multigraph where
  verts := List.range (k * k)
  sorted := pairwise_range_lt (k * k)
  mult x y := if gridEdge k x y then 1 else 0
  symm x y := by rw [gridEdge_symm]
  supported x y hpos := by
    have he : gridEdge k x y = true := by
      cases h : gridEdge k x y
      · simp [h] at hpos
      · rfl
    unfold gridEdge at he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    simp only [List.mem_range]
    exact he.1

/-- Directed half of the edge predicate for `grid3x3W4` (`W₄` on `{1, 3, 4, 5, 7}`). -/
private def grid3x3W4Half (x y : Nat) : Bool :=
  (x == 4 && (y == 1 || y == 3 || y == 5 || y == 7)) ||
  (x == 1 && y == 5) || (x == 5 && y == 7) || (x == 7 && y == 3) || (x == 3 && y == 1)

/-- Edge predicate for `grid3x3W4` (`W₄` on `{1, 3, 4, 5, 7}`). -/
private def grid3x3W4Edge (x y : Nat) : Bool :=
  grid3x3W4Half x y || grid3x3W4Half y x

private theorem grid3x3W4Edge_symm (x y : Nat) : grid3x3W4Edge x y = grid3x3W4Edge y x :=
  Bool.or_comm _ _

/-- `W₄` embedded on the 5 non-corner vertices `{1, 3, 4, 5, 7}` of `gridGraph 3`
    (hub `4`, rim `1 - 5 - 7 - 3 - 1`). -/
private def grid3x3W4 : Multigraph where
  verts := [1, 3, 4, 5, 7]
  sorted := by decide
  mult x y := if grid3x3W4Edge x y then 1 else 0
  symm x y := by rw [grid3x3W4Edge_symm]
  supported x y hpos := by
    have he : grid3x3W4Edge x y = true := by
      cases h : grid3x3W4Edge x y
      · simp [h] at hpos
      · rfl
    have hhalf : ∀ a b, grid3x3W4Half a b = true → a ∈ [1, 3, 4, 5, 7] ∧ b ∈ [1, 3, 4, 5, 7] := by
      intro a b h
      unfold grid3x3W4Half at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with (((⟨rfl, ((rfl | rfl) | rfl) | rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> simp
    unfold grid3x3W4Edge at he
    rw [Bool.or_eq_true] at he
    rcases he with h | h
    · exact hhalf x y h
    · exact (hhalf y x h).symm

private def grid3x3W4_iso : GraphIso (wheelGraph 4) grid3x3W4 where
  toFun x := match x with | 0 => 4 | 1 => 1 | 2 => 5 | 3 => 7 | 4 => 3 | _ => 0
  invFun y := match y with | 4 => 0 | 1 => 1 | 5 => 2 | 7 => 3 | 3 => 4 | _ => 0
  map_mem x hx := by
    simp only [wheelGraph, List.mem_range] at hx
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  inv_mem y hy := by
    simp only [grid3x3W4, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
  left_inv x hx := by
    simp only [wheelGraph, List.mem_range] at hx
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv y hy := by
    simp only [grid3x3W4, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl
  map_mult x hx y hy := by
    simp only [wheelGraph, List.mem_range] at hx hy
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    rcases ‹x = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl <;>
    rcases ‹y = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl <;>
    decide

private def g3Step1 : Multigraph := (gridGraph 3).contractEdge 1 0 (by omega) (by decide)
private def g3Step2 : Multigraph := g3Step1.contractEdge 5 2 (by omega) (by decide)
private def g3Step3 : Multigraph := g3Step2.contractEdge 7 8 (by omega) (by decide)
private def g3Step4 : Multigraph := g3Step3.contractEdge 3 6 (by omega) (by decide)

/-- `gridGraph 3` contains `grid3x3W4` (`≅ W₄`) as a minor (by contracting the 4 corners). -/
private theorem grid3x3W4_isMinor_gridGraph3 : IsMinor grid3x3W4 (gridGraph 3) := by
  have hsub : IsSubgraph grid3x3W4 g3Step4 := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [grid3x3W4, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro x y
      cases he : grid3x3W4Edge x y
      · simp [grid3x3W4, he]
      · simp only [grid3x3W4, he, ↓reduceIte]
        have hmem := grid3x3W4.supported x y (by simp [grid3x3W4, he])
        simp only [grid3x3W4, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨hx, hy⟩
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        first | decide | (exfalso; revert he; decide)
  exact IsMinor.trans (isMinor_of_isSubgraph hsub)
    (IsMinor.trans (IsMinor.single (.edgeContract g3Step3 3 6 (by omega) (by decide)))
      (IsMinor.trans (IsMinor.single (.edgeContract g3Step2 7 8 (by omega) (by decide)))
        (IsMinor.trans (IsMinor.single (.edgeContract g3Step1 5 2 (by omega) (by decide)))
          (IsMinor.single (.edgeContract (gridGraph 3) 1 0 (by omega) (by decide))))))

/-- `L_unrest(gridGraph 3) ≥ 2`. -/
theorem gridGraph3_L_ge {r : Nat} (hred : CanReduceIn (gridGraph 3) r) : 2 ≤ r := by
  have h1 : CanReduceIn grid3x3W4 r := canReduceIn_of_isMinor grid3x3W4_isMinor_gridGraph3 hred
  have h2 : CanReduceIn (wheelGraph 4) r := canReduceIn_of_iso ⟨grid3x3W4_iso.symm⟩ h1
  exact wheelGraph_L_ge_nat 4 (by omega) r h2

/-- Map a vertex `v ∈ 0..8` of `gridGraph 3` into the `(br, bc)` `3×3` block of `gridGraph k`. -/
private def blockMap (k br bc v : Nat) : Nat :=
  (3 * br + v / 3) * k + (3 * bc + v % 3)

/-- Inverse of `blockMap k br bc` on the `(br, bc)` block of `gridGraph k`. -/
private def blockUnmap (k br bc x : Nat) : Nat :=
  (x / k - 3 * br) * 3 + (x % k - 3 * bc)

private theorem blockMap_in_grid {k br bc v : Nat}
    (hbr : 3 * br + 2 < k) (hbc : 3 * bc + 2 < k) (hv : v < 9) :
    blockMap k br bc v < k * k := by
  unfold blockMap
  have hr : 3 * br + v / 3 < k := by omega
  have hc : 3 * bc + v % 3 < k := by omega
  have hle : (3 * br + v / 3) + 1 ≤ k := hr
  have hmul : (3 * br + v / 3 + 1) * k ≤ k * k := Nat.mul_le_mul_right k hle
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private theorem blockMap_div_mod {k : Nat} (br : Nat) {bc v : Nat}
    (hbc : 3 * bc + 2 < k) (_hv : v < 9) :
    blockMap k br bc v / k = 3 * br + v / 3 ∧
    blockMap k br bc v % k = 3 * bc + v % 3 := by
  unfold blockMap
  have hc : 3 * bc + v % 3 < k := by omega
  have hk0 : 0 < k := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk0, Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

private theorem blockUnmap_blockMap {k br bc v : Nat}
    (hbc : 3 * bc + 2 < k) (hv : v < 9) :
    blockUnmap k br bc (blockMap k br bc v) = v := by
  have ⟨hd, hm⟩ := blockMap_div_mod br hbc hv
  unfold blockUnmap
  rw [hd, hm]
  omega

/-- A single `3 × 3` subgrid block inside `gridGraph k` at block coordinates `(br, bc)`. -/
private def gridBlock (k br bc : Nat) : Multigraph where
  verts := mergeVerts ((List.range 9).map (blockMap k br bc)) []
  sorted := pairwise_mergeVerts _ List.Pairwise.nil
  mult x y :=
    if x / k / 3 = br ∧ y / k / 3 = br ∧ x % k / 3 = bc ∧ y % k / 3 = bc ∧
       gridEdge k x y
    then 1 else 0
  symm x y := by
    by_cases h : x / k / 3 = br ∧ y / k / 3 = br ∧ x % k / 3 = bc ∧ y % k / 3 = bc ∧ gridEdge k x y = true
    · have h' : y / k / 3 = br ∧ x / k / 3 = br ∧ y % k / 3 = bc ∧ x % k / 3 = bc ∧ gridEdge k y x = true :=
        ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, by rw [gridEdge_symm]; exact h.2.2.2.2⟩
      simp [h, h']
    · have h' : ¬(y / k / 3 = br ∧ x / k / 3 = br ∧ y % k / 3 = bc ∧ x % k / 3 = bc ∧ gridEdge k y x = true) := by
        intro h'; exact h ⟨h'.2.1, h'.1, h'.2.2.2.1, h'.2.2.1, by rw [gridEdge_symm]; exact h'.2.2.2.2⟩
      simp [h, h']
  supported x y hpos := by
    split at hpos
    · rename_i h
      rcases h with ⟨hxr, hyr, hxc, hyc, hedge⟩
      have hk0 : 0 < k := by
        unfold gridEdge at hedge
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hedge
        cases k with
        | zero => simp at hedge
        | succ _ => omega
      have hmem : ∀ z, z / k / 3 = br → z % k / 3 = bc →
          z ∈ mergeVerts ((List.range 9).map (blockMap k br bc)) [] := by
        intro z hzr hzc
        rw [mem_mergeVerts]
        left
        refine List.mem_map.mpr ⟨(z / k % 3) * 3 + z % k % 3, List.mem_range.mpr (by omega), ?_⟩
        unfold blockMap
        have hd1 : ((z / k % 3) * 3 + z % k % 3) / 3 = z / k % 3 := by omega
        have hm1 : ((z / k % 3) * 3 + z % k % 3) % 3 = z % k % 3 := by omega
        rw [hd1, hm1]
        have hr : 3 * br + z / k % 3 = z / k := by omega
        have hc : 3 * bc + z % k % 3 = z % k := by omega
        rw [hr, hc]
        have := Nat.div_add_mod z k
        rw [Nat.mul_comm]; omega
      exact ⟨hmem x hxr hxc, hmem y hyr hyc⟩
    · omega

private theorem mem_gridBlock_iff {k br bc x : Nat}
    (hbr : 3 * br + 2 < k) (hbc : 3 * bc + 2 < k) :
    x ∈ (gridBlock k br bc).verts ↔ x < k * k ∧ x / k / 3 = br ∧ x % k / 3 = bc := by
  simp only [gridBlock, mem_mergeVerts, List.not_mem_nil, or_false, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have ⟨hd, hm⟩ := blockMap_div_mod br hbc hv
    exact ⟨blockMap_in_grid hbr hbc hv, by omega, by omega⟩
  · rintro ⟨hxlt, hxr, hxc⟩
    refine ⟨(x / k % 3) * 3 + x % k % 3, by omega, ?_⟩
    unfold blockMap
    have hd1 : ((x / k % 3) * 3 + x % k % 3) / 3 = x / k % 3 := by omega
    have hm1 : ((x / k % 3) * 3 + x % k % 3) % 3 = x % k % 3 := by omega
    rw [hd1, hm1]
    have hr : 3 * br + x / k % 3 = x / k := by omega
    have hc : 3 * bc + x % k % 3 = x % k := by omega
    rw [hr, hc]
    have := Nat.div_add_mod x k
    rw [Nat.mul_comm]; omega

/-- Each `(br, bc)` `3×3` block in `gridGraph k` is isomorphic to `gridGraph 3`. -/
private def gridBlockIso (k br bc : Nat) (hbr : 3 * br + 2 < k) (hbc : 3 * bc + 2 < k) :
    GraphIso (gridGraph 3) (gridBlock k br bc) where
  toFun := blockMap k br bc
  invFun := blockUnmap k br bc
  map_mem v hv := by
    simp only [gridGraph, List.mem_range] at hv
    rw [mem_gridBlock_iff hbr hbc]
    have ⟨hd, hm⟩ := blockMap_div_mod br hbc hv
    exact ⟨blockMap_in_grid hbr hbc hv, by omega, by omega⟩
  inv_mem x hx := by
    rw [mem_gridBlock_iff hbr hbc] at hx
    simp only [gridGraph, List.mem_range]
    unfold blockUnmap
    omega
  left_inv v hv := by
    simp only [gridGraph, List.mem_range] at hv
    exact blockUnmap_blockMap hbc hv
  right_inv x hx := by
    rw [mem_gridBlock_iff hbr hbc] at hx
    unfold blockMap blockUnmap
    have hd1 : ((x / k - 3 * br) * 3 + (x % k - 3 * bc)) / 3 = x / k - 3 * br := by omega
    have hm1 : ((x / k - 3 * br) * 3 + (x % k - 3 * bc)) % 3 = x % k - 3 * bc := by omega
    rw [hd1, hm1]
    have hr : 3 * br + (x / k - 3 * br) = x / k := by omega
    have hc : 3 * bc + (x % k - 3 * bc) = x % k := by omega
    rw [hr, hc]
    have := Nat.div_add_mod x k
    rw [Nat.mul_comm]; omega
  map_mult u hu v hv := by
    simp only [gridGraph, List.mem_range] at hu hv
    have ⟨hdu, hmu⟩ := blockMap_div_mod br hbc hu
    have ⟨hdv, hmv⟩ := blockMap_div_mod br hbc hv
    have hlu := blockMap_in_grid hbr hbc hu
    have hlv := blockMap_in_grid hbr hbc hv
    simp only [gridGraph, gridBlock]
    have hiff : gridEdge 3 u v = true ↔
        blockMap k br bc u / k / 3 = br ∧ blockMap k br bc v / k / 3 = br ∧
        blockMap k br bc u % k / 3 = bc ∧ blockMap k br bc v % k / 3 = bc ∧
        gridEdge k (blockMap k br bc u) (blockMap k br bc v) = true := by
      unfold gridEdge
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hdu, hmu, hdv, hmv]
      constructor
      · intro h; refine ⟨by omega, by omega, by omega, by omega, ⟨hlu, hlv⟩, ?_⟩; omega
      · intro h; refine ⟨⟨by omega, by omega⟩, ?_⟩; omega
    by_cases h1 : gridEdge 3 u v = true
    · have h2 := hiff.mp h1
      simp [h1, h2]
    · have h2 : ¬(blockMap k br bc u / k / 3 = br ∧ blockMap k br bc v / k / 3 = br ∧
          blockMap k br bc u % k / 3 = bc ∧ blockMap k br bc v % k / 3 = bc ∧
          gridEdge k (blockMap k br bc u) (blockMap k br bc v) = true) :=
        fun h => h1 (hiff.mpr h)
      simp [h1, h2]

/-- Disjoint union of the first `m` `3×3` blocks inside `gridGraph k` (with `q = k / 3`). -/
private def gridBlocks (k : Nat) : Nat → Multigraph
  | 0 => emptyMultigraph
  | m + 1 =>
      let q := k / 3
      disjointUnion (gridBlocks k m) (gridBlock k (m / q) (m % q))

private theorem mem_gridBlocks_iff {k m x : Nat} (hm : m ≤ (k / 3) * (k / 3)) :
    x ∈ (gridBlocks k m).verts ↔
      x < k * k ∧ x / k / 3 < k / 3 ∧ x % k / 3 < k / 3 ∧
      (x / k / 3) * (k / 3) + (x % k / 3) < m := by
  induction m with
  | zero => simp [gridBlocks, emptyMultigraph]
  | succ m ih =>
      have hqpos : 0 < k / 3 := by
        cases hq : k / 3 with
        | zero => simp [hq] at hm
        | succ _ => omega
      have hbr : 3 * (m / (k / 3)) + 2 < k := by
        have h1 : m / (k / 3) < k / 3 := by
          have : m < (k / 3) * (k / 3) := by omega
          exact Nat.div_lt_of_lt_mul this
        omega
      have hbc : 3 * (m % (k / 3)) + 2 < k := by
        have h1 : m % (k / 3) < k / 3 := Nat.mod_lt m hqpos
        omega
      simp only [gridBlocks, disjointUnion, mem_mergeVerts, ih (by omega),
        mem_gridBlock_iff hbr hbc]
      constructor
      · rintro (⟨hxlt, hxr, hxc, hidx⟩ | ⟨hxlt, hxr, hxc⟩)
        · exact ⟨hxlt, hxr, hxc, by omega⟩
        · have h1 : m / (k / 3) < k / 3 := Nat.div_lt_of_lt_mul (by omega)
          have h2 : m % (k / 3) < k / 3 := Nat.mod_lt m hqpos
          have hdiv := Nat.div_add_mod m (k / 3)
          rw [Nat.mul_comm] at hdiv
          rw [hxr, hxc]
          exact ⟨hxlt, h1, h2, by omega⟩
      · rintro ⟨hxlt, hxr, hxc, hidx⟩
        by_cases hlt : x / k / 3 * (k / 3) + x % k / 3 < m
        · exact Or.inl ⟨hxlt, hxr, hxc, hlt⟩
        · right
          have heq : x / k / 3 * (k / 3) + x % k / 3 = m := by omega
          have h1 : m / (k / 3) = x / k / 3 := by
            rw [← heq, Nat.add_comm, Nat.add_mul_div_right _ _ hqpos, Nat.div_eq_of_lt hxc, Nat.zero_add]
          have h2 : m % (k / 3) = x % k / 3 := by
            rw [← heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxc]
          exact ⟨hxlt, h1.symm, h2.symm⟩

private theorem gridBlocks_L_ge (k : Nat) :
    ∀ (m r : Nat), m ≤ (k / 3) * (k / 3) → CanReduceIn (gridBlocks k m) r → 2 * m ≤ r
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, r, hm, hred => by
      have hqpos : 0 < k / 3 := by
        cases hq : k / 3 with
        | zero => simp [hq] at hm
        | succ _ => omega
      have hbr : 3 * (m / (k / 3)) + 2 < k := by
        have h1 : m / (k / 3) < k / 3 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hbc : 3 * (m % (k / 3)) + 2 < k := by
        have h1 : m % (k / 3) < k / 3 := Nat.mod_lt m hqpos
        omega
      have hd : DisjointVerts (gridBlocks k m) (gridBlock k (m / (k / 3)) (m % (k / 3))) := by
        intro v hv1 hv2
        rw [mem_gridBlocks_iff (by omega)] at hv1
        rw [mem_gridBlock_iff hbr hbc] at hv2
        have hdiv := Nat.div_add_mod m (k / 3)
        rw [Nat.mul_comm] at hdiv
        rw [hv2.2.1, hv2.2.2] at hv1
        omega
      rcases disjointUnion_L_ge hd hred with ⟨kA, kB, hle, hA, hB⟩
      have h1 : 2 * m ≤ kA := gridBlocks_L_ge k m kA (by omega) hA
      have hG3 : CanReduceIn (gridGraph 3) kB :=
        canReduceIn_of_iso ⟨(gridBlockIso k (m / (k / 3)) (m % (k / 3)) hbr hbc).symm⟩ hB
      have h2 : 2 ≤ kB := gridGraph3_L_ge hG3
      omega

private theorem gridBlocks_isSubgraph_gridGraph (k : Nat) :
    ∀ (m : Nat), m ≤ (k / 3) * (k / 3) → IsSubgraph (gridBlocks k m) (gridGraph k)
  | 0, _ => ⟨fun _ h => by simp [gridBlocks, emptyMultigraph] at h,
             fun _ _ => by simp [gridBlocks, emptyMultigraph]⟩
  | m + 1, hm => by
      have hqpos : 0 < k / 3 := by
        cases hq : k / 3 with
        | zero => simp [hq] at hm
        | succ _ => omega
      have hbr : 3 * (m / (k / 3)) + 2 < k := by
        have h1 : m / (k / 3) < k / 3 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hbc : 3 * (m % (k / 3)) + 2 < k := by
        have h1 : m % (k / 3) < k / 3 := Nat.mod_lt m hqpos
        omega
      have ih := gridBlocks_isSubgraph_gridGraph k m (by omega)
      have hd : DisjointVerts (gridBlocks k m) (gridBlock k (m / (k / 3)) (m % (k / 3))) := by
        intro v hv1 hv2
        rw [mem_gridBlocks_iff (by omega)] at hv1
        rw [mem_gridBlock_iff hbr hbc] at hv2
        have hdiv := Nat.div_add_mod m (k / 3)
        rw [Nat.mul_comm] at hdiv
        rw [hv2.2.1, hv2.2.2] at hv1
        omega
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [mem_gridBlocks_iff hm] at hx
        simp [gridGraph, hx.1]
      · intro x y
        simp only [gridBlocks, disjointUnion]
        by_cases hx1 : x ∈ (gridBlocks k m).verts
        · have hx2 : x ∉ (gridBlock k (m / (k / 3)) (m % (k / 3))).verts := hd x hx1
          rw [Multigraph.mult_eq_zero_of_not_mem_left _ hx2, Nat.add_zero]
          exact ih.2 x y
        · rw [Multigraph.mult_eq_zero_of_not_mem_left _ hx1, Nat.zero_add]
          simp only [gridBlock, gridGraph]
          split
          · rename_i h; simp [h.2.2.2.2]
          · omega

/-- **Theorem 4b (`gridGraph_L_ge`)**:
    Embedding-free `Ω(n)` lower bound on the `k × k` grid graph (`n = k²` vertices):
    every unrestricted `Y-Δ`/`Δ-Y`/SP reduction of `G_{k×k}` requires at least
    `2 * (k / 3)²` `Y-Δ`/`Δ-Y` moves. -/
theorem gridGraph_L_ge (k r : Nat) (hred : CanReduceIn (gridGraph k) r) :
    2 * ((k / 3) * (k / 3)) ≤ r := by
  have hsub := gridBlocks_isSubgraph_gridGraph k ((k / 3) * (k / 3)) (Nat.le_refl _)
  exact gridBlocks_L_ge k ((k / 3) * (k / 3)) r (Nat.le_refl _)
    (canReduceIn_of_isMinor (isMinor_of_isSubgraph hsub) hred)

end LinearLowerBound

end ReduceIt.UnrestrictedBounds
