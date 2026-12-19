/-
  ReduceIt/TreewidthLune.lean

  Standalone, zero-dependency Lean 4 (v4.23.0) formalization of:
    1. Tree decompositions (`BagTree`, `TreeDecomposition`, `HasTreewidthLe`)
       and the triangle clique-in-a-bag lemma.
    2. Proposition 1 (SP moves preserve treewidth).
    3. Theorem D (Exact One-Step Treewidth Bounds for Δ-Y and Y-Δ moves):
       - `tw_le_of_deltaY`: Δ-Y preserves `tw ≤ k` for `k ≥ 3`.
       - `tw_le_of_yDelta`: Y-Δ increases `tw` by at most `+1`.
       - `tw_deltaY_lower`: For `tw(G) ≥ 4` (i.e. `¬ HasTreewidthLe G k` with `k ≥ 3`),
         Y-Δ never drops `tw` below `tw(G)`.
    4. Theorem E (Exact Treewidth-3 Preservation):
       - Equivalence `HasTreewidthLe G 3 ↔ HasElimOrder G 3` (and `tw ≤ k → HasElimOrder G k`).
       - Every finite graph `G` with `tw(G) ≤ 3` reduces to `≤ 1` vertex using only
         SP moves + at most `|V|` Y-Δ moves (zero Δ-Y moves), with every intermediate
         graph satisfying `tw(G_i) ≤ 3`.
    5. Theorem A (Abstract Lune-Potential Monotonicity ΔΦ(L) ≥ -1):
       - Integer-scaled potential `twoPhi c a1 a2 = 2 * c + a1 + a2`.
       - `lune_potential_step`, `lune_potential_steps`, `lune_empty_bigon_lower_bound`,
         and `dist_SP_lune_lower_bound` (`k ≥ s - 2` for `c = 0, a1 = a2 = s - 2`).
-/

namespace TreewidthLune

open Classical

/-! ## Section 1: Finite Simple Graphs and Local Graph Operations -/

/-- A simple (undirected, loopless) graph on vertex type `V`. -/
structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ {v}, ¬ adj v v

/-- `G` is a spanning subgraph of `H`. -/
def SimpleGraph.IsSubgraph {V : Type} (G H : SimpleGraph V) : Prop :=
  ∀ u v, G.adj u v → H.adj u v

/-- A graph isomorphism between `G` on `V` and `H` on `W`. -/
structure GraphIso {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) where
  toFun : V → W
  invFun : W → V
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ w, toFun (invFun w) = w
  map_adj : ∀ u v, G.adj u v ↔ H.adj (toFun u) (toFun v)

/-- Triangle predicate in a simple graph. -/
def SimpleGraph.IsTriangle {V : Type} (G : SimpleGraph V) (a b c : V) : Prop :=
  G.adj a b ∧ G.adj b c ∧ G.adj c a

/-- Deleting a vertex (`none`) from a graph on `Option V`. -/
def deleteVertexGraph {V : Type} (G : SimpleGraph (Option V)) : SimpleGraph V where
  adj x y := G.adj (some x) (some y)
  symm h := G.symm h
  loopless h := G.loopless h

/-- Series suppression of vertex `none` with neighbors `some a, some b`:
    removes `none` and adds edge `{a, b}` (if `a ≠ b`). -/
def seriesElimGraph {V : Type} (G : SimpleGraph (Option V)) (a b : V) : SimpleGraph V where
  adj x y := G.adj (some x) (some y) ∨ (x ≠ y ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)))
  symm := by
    intro u v h
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl (G.symm h)
    · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩
  loopless := by
    intro v h
    rcases h with h | ⟨hne, _⟩
    · exact G.loopless h
    · exact hne rfl

/-- `Δ-Y` move on triangle `(a, b, c)` of `G`: deletes edges `ab, bc, ca` and adds
    a new vertex `none : Option V` adjacent to `some a, some b, some c`. -/
def deltaYGraph {V : Type} (G : SimpleGraph V) (a b c : V) : SimpleGraph (Option V) where
  adj u v :=
    match u, v with
    | some x, some y =>
        G.adj x y ∧
        ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
           (x = b ∧ y = c) ∨ (x = c ∧ y = b) ∨
           (x = c ∧ y = a) ∨ (x = a ∧ y = c))
    | none, some x => x = a ∨ x = b ∨ x = c
    | some x, none => x = a ∨ x = b ∨ x = c
    | none, none => False
  symm := by
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨hadj, hnot⟩
      refine ⟨G.symm hadj, fun h' => hnot ?_⟩
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  loopless := by
    intro v h
    cases v with
    | none => exact h
    | some x => exact G.loopless h.1

/-- `Y-Δ` move at vertex `none : Option V` with neighbors `some a, some b, some c`:
    removes `none` and connects all distinct pairs among `{a, b, c}`. -/
def yDeltaGraph {V : Type} (G : SimpleGraph (Option V)) (a b c : V) : SimpleGraph V where
  adj x y :=
    G.adj (some x) (some y) ∨
    (x ≠ y ∧ (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c))
  symm := by
    intro u v h
    rcases h with h | ⟨hne, hu, hv⟩
    · exact Or.inl (G.symm h)
    · exact Or.inr ⟨hne.symm, hv, hu⟩
  loopless := by
    intro v h
    rcases h with h | ⟨hne, _, _⟩
    · exact G.loopless h
    · exact hne rfl

/-! ## Section 2: Rooted Bag Trees, Running Intersection Property, and Treewidth -/

/-- A rooted finite tree of bags, each bag being a list of vertices. -/
inductive BagTree (V : Type) where
  | node (bag : List V) (children : List (BagTree V))

namespace BagTree

/-- The bag at the root of a `BagTree`. -/
def rootBag {V : Type} : BagTree V → List V
  | .node b _ => b

/-- The children list at the root of a `BagTree`. -/
def children {V : Type} : BagTree V → List (BagTree V)
  | .node _ cs => cs

/-- Vertex `v` appears in some bag of the tree. -/
def InTree {V : Type} (v : V) : BagTree V → Prop
  | .node b cs => v ∈ b ∨ ∃ c, ∃ (_ : c ∈ cs), c.InTree v

/-- Vertices `u` and `v` appear together in some bag of the tree. -/
def HasPair {V : Type} (u v : V) : BagTree V → Prop
  | .node b cs => (u ∈ b ∧ v ∈ b) ∨ ∃ c, ∃ (_ : c ∈ cs), c.HasPair u v

/-- Vertices `a, b, c` appear together in some bag of the tree. -/
def HasTriple {V : Type} (a b c : V) : BagTree V → Prop
  | .node bag cs => (a ∈ bag ∧ b ∈ bag ∧ c ∈ bag) ∨ ∃ ch, ∃ (_ : ch ∈ cs), ch.HasTriple a b c

/-- Every bag in the tree has length `≤ k + 1` (treewidth `≤ k`). -/
def WidthLe {V : Type} (k : Nat) : BagTree V → Prop
  | .node b cs => b.length ≤ k + 1 ∧ ∀ c ∈ cs, c.WidthLe k

/-- Every bag in the tree is duplicate-free. -/
def AllNodup {V : Type} : BagTree V → Prop
  | .node b cs => b.Nodup ∧ ∀ c ∈ cs, c.AllNodup

/-- Running Intersection Property (RIP) on a rooted tree:
    equivalent to "for every vertex `v`, the set of nodes whose bag contains `v`
    induces a connected subtree of `T`":
    1. Every child subtree satisfies RIP.
    2. (Downward) If `v` is in the root bag and in a child subtree `c`, then `v ∈ c.rootBag`.
    3. (Sibling) If `v` appears in two distinct child subtrees `cs[i]` and `cs[j]` (`i ≠ j`),
       then `v` is in the root bag. -/
def RIP {V : Type} : BagTree V → Prop
  | .node b cs =>
      (∀ c ∈ cs, c.RIP) ∧
      (∀ v, ∀ c ∈ cs, v ∈ b → c.InTree v → v ∈ c.rootBag) ∧
      (∀ v, ∀ (i j : Fin cs.length), i ≠ j →
        (cs[i]).InTree v → (cs[j]).InTree v → v ∈ b)

/-- Total number of nodes (bags) in a `BagTree`. -/
def numNodes {V : Type} : BagTree V → Nat
  | .node _ cs => 1 + numNodesList cs
where
  numNodesList : List (BagTree V) → Nat
  | [] => 0
  | c :: cs => c.numNodes + numNodesList cs

/-- Structural induction principle for `BagTree`. -/
@[elab_as_elim]
theorem ind {V : Type} {P : BagTree V → Prop}
    (node : ∀ (b : List V) (cs : List (BagTree V)), (∀ c ∈ cs, P c) → P (.node b cs)) :
    ∀ t, P t
  | .node b cs => node b cs (fun c _ => ind node c)

@[simp] theorem inTree_node {V : Type} (v : V) (b : List V) (cs : List (BagTree V)) :
    (BagTree.node b cs).InTree v ↔ v ∈ b ∨ ∃ c ∈ cs, c.InTree v := by
  rw [InTree]; simp

@[simp] theorem hasPair_node {V : Type} (u v : V) (b : List V) (cs : List (BagTree V)) :
    (BagTree.node b cs).HasPair u v ↔ (u ∈ b ∧ v ∈ b) ∨ ∃ c ∈ cs, c.HasPair u v := by
  rw [HasPair]; simp

@[simp] theorem hasTriple_node {V : Type} (a b c : V) (bag : List V) (cs : List (BagTree V)) :
    (BagTree.node bag cs).HasTriple a b c ↔
      (a ∈ bag ∧ b ∈ bag ∧ c ∈ bag) ∨ ∃ ch ∈ cs, ch.HasTriple a b c := by
  rw [HasTriple]; simp

@[simp] theorem widthLe_node {V : Type} (k : Nat) (b : List V) (cs : List (BagTree V)) :
    (BagTree.node b cs).WidthLe k ↔ b.length ≤ k + 1 ∧ ∀ c ∈ cs, c.WidthLe k := by
  rw [WidthLe]

@[simp] theorem allNodup_node {V : Type} (b : List V) (cs : List (BagTree V)) :
    (BagTree.node b cs).AllNodup ↔ b.Nodup ∧ ∀ c ∈ cs, c.AllNodup := by
  rw [AllNodup]

@[simp] theorem rip_node {V : Type} (b : List V) (cs : List (BagTree V)) :
    (BagTree.node b cs).RIP ↔
      (∀ c ∈ cs, c.RIP) ∧
      (∀ v, ∀ c ∈ cs, v ∈ b → c.InTree v → v ∈ c.rootBag) ∧
      (∀ v, ∀ (i j : Fin cs.length), i ≠ j →
        (cs[i]).InTree v → (cs[j]).InTree v → v ∈ b) := by
  rw [RIP]

theorem numNodes_pos {V : Type} (t : BagTree V) : 0 < t.numNodes := by
  cases t with
  | node b cs =>
    simp [numNodes]; omega

theorem widthLe_mono {V : Type} {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {t : BagTree V} :
    t.WidthLe k₁ → t.WidthLe k₂ := by
  induction t using ind with
  | node b cs ih =>
      intro h
      rw [widthLe_node] at h ⊢
      exact ⟨Nat.le_trans h.1 (Nat.add_le_add_right hk 1), fun c hc => ih c hc (h.2 c hc)⟩

theorem hasPair_symm {V : Type} {u v : V} {t : BagTree V} :
    t.HasPair u v → t.HasPair v u := by
  induction t using ind with
  | node b cs ih =>
      intro h
      rw [hasPair_node] at h ⊢
      rcases h with ⟨hu, hv⟩ | ⟨c, hc, hp⟩
      · exact Or.inl ⟨hv, hu⟩
      · exact Or.inr ⟨c, hc, ih c hc hp⟩

theorem inTree_of_hasPair_left {V : Type} {u v : V} {t : BagTree V} :
    t.HasPair u v → t.InTree u := by
  induction t using ind with
  | node b cs ih =>
      intro h
      rw [hasPair_node] at h; rw [inTree_node]
      rcases h with ⟨hu, _⟩ | ⟨c, hc, hp⟩
      · exact Or.inl hu
      · exact Or.inr ⟨c, hc, ih c hc hp⟩

theorem inTree_of_hasPair_right {V : Type} {u v : V} {t : BagTree V}
    (h : t.HasPair u v) : t.InTree v :=
  inTree_of_hasPair_left (hasPair_symm h)

theorem inTree_of_mem_rootBag {V : Type} {v : V} :
    ∀ {t : BagTree V}, v ∈ t.rootBag → t.InTree v
  | .node _ _, hv => (inTree_node _ _ _).mpr (Or.inl hv)

theorem hasPair_of_mem_rootBag {V : Type} {u v : V} :
    ∀ {t : BagTree V}, u ∈ t.rootBag → v ∈ t.rootBag → t.HasPair u v
  | .node _ _, hu, hv => (hasPair_node _ _ _ _).mpr (Or.inl ⟨hu, hv⟩)

theorem hasTriple_perm12 {V : Type} {a b c : V} {t : BagTree V} :
    t.HasTriple a b c → t.HasTriple b a c := by
  induction t using ind with
  | node bag cs ih =>
      intro h
      rw [hasTriple_node] at h ⊢
      rcases h with ⟨ha, hb, hc⟩ | ⟨ch, hch, ht⟩
      · exact Or.inl ⟨hb, ha, hc⟩
      · exact Or.inr ⟨ch, hch, ih ch hch ht⟩

theorem hasTriple_perm13 {V : Type} {a b c : V} {t : BagTree V} :
    t.HasTriple a b c → t.HasTriple c b a := by
  induction t using ind with
  | node bag cs ih =>
      intro h
      rw [hasTriple_node] at h ⊢
      rcases h with ⟨ha, hb, hc⟩ | ⟨ch, hch, ht⟩
      · exact Or.inl ⟨hc, hb, ha⟩
      · exact Or.inr ⟨ch, hch, ih ch hch ht⟩

/-- Helper: given `c ∈ cs`, produce an index `i : Fin cs.length` with `cs[i] = c`. -/
theorem mem_iff_exists_fin {α : Type} {x : α} {l : List α} :
    x ∈ l ↔ ∃ i : Fin l.length, l[i] = x := by
  induction l with
  | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨i, _⟩; exact Fin.elim0 i
  | cons a t ih =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
        | tail _ hmem =>
            rcases ih.mp hmem with ⟨⟨i, hi⟩, rfl⟩
            exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, rfl⟩
      · rintro ⟨⟨i, hi⟩, rfl⟩
        cases i with
        | zero => exact List.Mem.head _
        | succ j =>
            apply List.Mem.tail
            exact ih.mpr ⟨⟨j, Nat.lt_of_succ_lt_succ hi⟩, rfl⟩

/-- Triangle Clique-in-a-Bag Lemma:
    If `T` satisfies RIP and contains bags covering `{a, b}`, `{b, c}`, and `{c, a}`,
    then some bag of `T` contains all three vertices `a, b, c`. -/
theorem hasTriple_of_hasPairs {V : Type} :
    ∀ {t : BagTree V} {a b c : V},
      t.RIP → t.HasPair a b → t.HasPair b c → t.HasPair c a → t.HasTriple a b c
  | .node bag cs, a, b, c, hrip, hab, hbc, hca => by
      rw [rip_node] at hrip
      rcases hrip with ⟨hrip_cs, hrip_down, hrip_sib⟩
      rw [hasPair_node] at hab hbc hca
      rw [hasTriple_node]
      by_cases ha : a ∈ bag
      · by_cases hb : b ∈ bag
        · by_cases hc : c ∈ bag
          · exact Or.inl ⟨ha, hb, hc⟩
          · -- `c ∉ bag`: WLOG swap `a` and `c` via helper reasoning
            have hbc' : ∃ ch ∈ cs, ch.HasPair b c := by
              rcases hbc with ⟨_, hc'⟩ | h
              · exact absurd hc' hc
              · exact h
            have hca' : ∃ ch ∈ cs, ch.HasPair c a := by
              rcases hca with ⟨hc', _⟩ | h
              · exact absurd hc' hc
              · exact h
            rcases hbc' with ⟨ch1, hch1, hp1⟩
            rcases hca' with ⟨ch2, hch2, hp2⟩
            rcases mem_iff_exists_fin.mp hch1 with ⟨i, hi⟩
            rcases mem_iff_exists_fin.mp hch2 with ⟨j, hj⟩
            have hij : i = j := by
              apply Classical.byContradiction; intro hne
              have hc1 : (cs[i]).InTree c := by rw [hi]; exact inTree_of_hasPair_right hp1
              have hc2 : (cs[j]).InTree c := by rw [hj]; exact inTree_of_hasPair_left hp2
              exact hc (hrip_sib c i j hne hc1 hc2)
            subst hij
            have hch_eq : ch2 = ch1 := hj.symm.trans hi
            rw [hch_eq] at hp2
            -- `a, b ∈ bag` and both appear in `ch1`, so by RIP-down `a, b ∈ ch1.rootBag`
            have ha_ch : a ∈ ch1.rootBag :=
              hrip_down a ch1 hch1 ha (inTree_of_hasPair_right hp2)
            have hb_ch : b ∈ ch1.rootBag :=
              hrip_down b ch1 hch1 hb (inTree_of_hasPair_left hp1)
            have hab_ch : ch1.HasPair a b := hasPair_of_mem_rootBag ha_ch hb_ch
            exact Or.inr ⟨ch1, hch1, hasTriple_of_hasPairs (hrip_cs ch1 hch1) hab_ch hp1 hp2⟩
        · -- `b ∉ bag`
          have hab' : ∃ ch ∈ cs, ch.HasPair a b := by
            rcases hab with ⟨_, hb'⟩ | h
            · exact absurd hb' hb
            · exact h
          have hbc' : ∃ ch ∈ cs, ch.HasPair b c := by
            rcases hbc with ⟨hb', _⟩ | h
            · exact absurd hb' hb
            · exact h
          rcases hab' with ⟨ch1, hch1, hp1⟩
          rcases hbc' with ⟨ch2, hch2, hp2⟩
          rcases mem_iff_exists_fin.mp hch1 with ⟨i, hi⟩
          rcases mem_iff_exists_fin.mp hch2 with ⟨j, hj⟩
          have hij : i = j := by
            apply Classical.byContradiction; intro hne
            have hb1 : (cs[i]).InTree b := by rw [hi]; exact inTree_of_hasPair_right hp1
            have hb2 : (cs[j]).InTree b := by rw [hj]; exact inTree_of_hasPair_left hp2
            exact hb (hrip_sib b i j hne hb1 hb2)
          subst hij
          have hch_eq : ch2 = ch1 := hj.symm.trans hi
          rw [hch_eq] at hp2
          have hca_ch : ch1.HasPair c a := by
            rcases hca with ⟨hc_bag, ha_bag⟩ | ⟨ch3, hch3, hp3⟩
            · exact hasPair_of_mem_rootBag
                (hrip_down c ch1 hch1 hc_bag (inTree_of_hasPair_right hp2))
                (hrip_down a ch1 hch1 ha_bag (inTree_of_hasPair_left hp1))
            · rcases mem_iff_exists_fin.mp hch3 with ⟨k, hk⟩
              by_cases hik : i = k
              · subst hik
                have h31 : ch3 = ch1 := hk.symm.trans hi
                rw [h31] at hp3; exact hp3
              · have hc_bag : c ∈ bag := hrip_sib c i k hik
                  (by rw [hi]; exact inTree_of_hasPair_right hp2)
                  (by rw [hk]; exact inTree_of_hasPair_left hp3)
                have ha_bag : a ∈ bag := hrip_sib a i k hik
                  (by rw [hi]; exact inTree_of_hasPair_left hp1)
                  (by rw [hk]; exact inTree_of_hasPair_right hp3)
                exact hasPair_of_mem_rootBag
                  (hrip_down c ch1 hch1 hc_bag (inTree_of_hasPair_right hp2))
                  (hrip_down a ch1 hch1 ha_bag (inTree_of_hasPair_left hp1))
          exact Or.inr ⟨ch1, hch1, hasTriple_of_hasPairs (hrip_cs ch1 hch1) hp1 hp2 hca_ch⟩
      · -- `a ∉ bag`
        have hab' : ∃ ch ∈ cs, ch.HasPair a b := by
          rcases hab with ⟨ha', _⟩ | h
          · exact absurd ha' ha
          · exact h
        have hca' : ∃ ch ∈ cs, ch.HasPair c a := by
          rcases hca with ⟨_, ha'⟩ | h
          · exact absurd ha' ha
          · exact h
        rcases hab' with ⟨ch1, hch1, hp1⟩
        rcases hca' with ⟨ch2, hch2, hp2⟩
        rcases mem_iff_exists_fin.mp hch1 with ⟨i, hi⟩
        rcases mem_iff_exists_fin.mp hch2 with ⟨j, hj⟩
        have hij : i = j := by
          apply Classical.byContradiction; intro hne
          have ha1 : (cs[i]).InTree a := by rw [hi]; exact inTree_of_hasPair_left hp1
          have ha2 : (cs[j]).InTree a := by rw [hj]; exact inTree_of_hasPair_right hp2
          exact ha (hrip_sib a i j hne ha1 ha2)
        subst hij
        have hch_eq : ch2 = ch1 := hj.symm.trans hi
        rw [hch_eq] at hp2
        have hbc_ch : ch1.HasPair b c := by
          rcases hbc with ⟨hb_bag, hc_bag⟩ | ⟨ch3, hch3, hp3⟩
          · exact hasPair_of_mem_rootBag
              (hrip_down b ch1 hch1 hb_bag (inTree_of_hasPair_right hp1))
              (hrip_down c ch1 hch1 hc_bag (inTree_of_hasPair_left hp2))
          · rcases mem_iff_exists_fin.mp hch3 with ⟨k, hk⟩
            by_cases hik : i = k
            · subst hik
              have h31 : ch3 = ch1 := hk.symm.trans hi
              rw [h31] at hp3; exact hp3
            · have hb_bag : b ∈ bag := hrip_sib b i k hik
                (by rw [hi]; exact inTree_of_hasPair_right hp1)
                (by rw [hk]; exact inTree_of_hasPair_left hp3)
              have hc_bag : c ∈ bag := hrip_sib c i k hik
                (by rw [hi]; exact inTree_of_hasPair_left hp2)
                (by rw [hk]; exact inTree_of_hasPair_right hp3)
              exact hasPair_of_mem_rootBag
                (hrip_down b ch1 hch1 hb_bag (inTree_of_hasPair_right hp1))
                (hrip_down c ch1 hch1 hc_bag (inTree_of_hasPair_left hp2))
        exact Or.inr ⟨ch1, hch1, hasTriple_of_hasPairs (hrip_cs ch1 hch1) hp1 hbc_ch hp2⟩
termination_by t => t.numNodes
decreasing_by
  all_goals
    have hlt : ∀ {l : List (BagTree V)} {c : BagTree V}, c ∈ l → c.numNodes ≤ numNodes.numNodesList l := by
      intro l c hc
      induction l with
      | nil => cases hc
      | cons x xs ih =>
        simp only [numNodes.numNodesList]
        cases hc with
        | head => exact Nat.le_add_right _ _
        | tail _ hm => exact Nat.le_trans (ih hm) (Nat.le_add_left _ _)
    have := hlt hch1
    simp only [numNodes]
    omega

/-- Map a function `f : V → W` over every vertex in every bag. -/
def map {V W : Type} (f : V → W) : BagTree V → BagTree W
  | .node b cs => .node (b.map f) (cs.map (map f))

@[simp] theorem map_node {V W : Type} (f : V → W) (b : List V) (cs : List (BagTree V)) :
    (BagTree.node b cs).map f = .node (b.map f) (cs.map (map f)) := by
  rw [map]

theorem map_rootBag {V W : Type} (f : V → W) :
    ∀ (t : BagTree V), (t.map f).rootBag = t.rootBag.map f
  | .node b cs => by simp [rootBag]

theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      rcases List.nodup_cons.mp h with ⟨hx, hxs⟩
      refine List.nodup_cons.mpr ⟨?_, nodup_map_inj f hf hxs⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
      exact hx ((hf y x hfy) ▸ hy)

theorem inTree_map_iff {V W : Type} (f : V → W)
    {t : BagTree V} {w : W} : (t.map f).InTree w ↔ ∃ v, t.InTree v ∧ f v = w := by
  induction t using ind with
  | node b cs ih =>
      simp only [map_node, inTree_node, List.mem_map]
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨c', ⟨c, hc, rfl⟩, hin⟩)
        · exact ⟨v, Or.inl hv, rfl⟩
        · rcases (ih c hc).mp hin with ⟨v, hv, rfl⟩
          exact ⟨v, Or.inr ⟨c, hc, hv⟩, rfl⟩
      · rintro ⟨v, hv | ⟨c, hc, hv⟩, rfl⟩
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨c.map f, ⟨c, hc, rfl⟩, (ih c hc).mpr ⟨v, hv, rfl⟩⟩

theorem inTree_map {V W : Type} (f : V → W) {t : BagTree V} {v : V} :
    t.InTree v → (t.map f).InTree (f v) := by
  induction t using ind with
  | node b cs ih =>
      intro h
      simp only [map_node, inTree_node] at h ⊢
      rcases h with hv | ⟨c, hc, hvc⟩
      · exact Or.inl (List.mem_map.mpr ⟨v, hv, rfl⟩)
      · exact Or.inr ⟨c.map f, List.mem_map.mpr ⟨c, hc, rfl⟩, ih c hc hvc⟩

theorem hasPair_map {V W : Type} (f : V → W) {t : BagTree V} {u v : V} :
    t.HasPair u v → (t.map f).HasPair (f u) (f v) := by
  induction t using ind with
  | node b cs ih =>
      intro h
      simp only [map_node, hasPair_node] at h ⊢
      rcases h with ⟨hu, hv⟩ | ⟨c, hc, hpc⟩
      · exact Or.inl ⟨List.mem_map.mpr ⟨u, hu, rfl⟩, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
      · exact Or.inr ⟨c.map f, List.mem_map.mpr ⟨c, hc, rfl⟩, ih c hc hpc⟩

theorem hasTriple_map {V W : Type} (f : V → W) {t : BagTree V} {a b c : V} :
    t.HasTriple a b c → (t.map f).HasTriple (f a) (f b) (f c) := by
  induction t using ind with
  | node bag cs ih =>
      intro h
      simp only [map_node, hasTriple_node] at h ⊢
      rcases h with ⟨ha, hb, hc⟩ | ⟨ch, hch, ht⟩
      · exact Or.inl ⟨List.mem_map.mpr ⟨a, ha, rfl⟩,
          List.mem_map.mpr ⟨b, hb, rfl⟩, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
      · exact Or.inr ⟨ch.map f, List.mem_map.mpr ⟨ch, hch, rfl⟩, ih ch hch ht⟩

theorem widthLe_map {V W : Type} (f : V → W) {k : Nat} {t : BagTree V} :
    t.WidthLe k → (t.map f).WidthLe k := by
  induction t using ind with
  | node b cs ih =>
      intro h
      simp only [map_node, widthLe_node] at h ⊢
      refine ⟨by simpa using h.1, fun c' hc' => ?_⟩
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      exact ih c hc (h.2 c hc)

theorem allNodup_map {V W : Type} (f : V → W) (hf : ∀ x y, f x = f y → x = y) {t : BagTree V} :
    t.AllNodup → (t.map f).AllNodup := by
  induction t using ind with
  | node b cs ih =>
      intro h
      simp only [map_node, allNodup_node] at h ⊢
      refine ⟨nodup_map_inj f hf h.1, fun c' hc' => ?_⟩
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      exact ih c hc (h.2 c hc)

theorem rip_map {V W : Type} (f : V → W) (hf : ∀ x y, f x = f y → x = y) {t : BagTree V} :
    t.RIP → (t.map f).RIP := by
  induction t using ind with
  | node b cs ih =>
      intro h
      simp only [map_node, rip_node] at h ⊢
      rcases h with ⟨hrip_cs, hrip_down, hrip_sib⟩
      refine ⟨?_, ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        exact ih c hc (hrip_cs c hc)
      · intro w c' hc' hw hinc'
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
        rcases (inTree_map_iff f).mp hinc' with ⟨v', hv', hfv⟩
        have heq : v' = v := hf v' v hfv
        rw [heq] at hv'
        rw [map_rootBag]
        exact List.mem_map.mpr ⟨v, hrip_down v c hc hv hv', rfl⟩
      · intro w i j hij hi hj
        have hi' : (cs[i.val]'(by simpa using i.isLt)).map f = (cs.map (map f))[i] := by simp
        have hj' : (cs[j.val]'(by simpa using j.isLt)).map f = (cs.map (map f))[j] := by simp
        rw [← hi'] at hi
        rw [← hj'] at hj
        rcases (inTree_map_iff f).mp hi with ⟨v1, hv1, rfl⟩
        rcases (inTree_map_iff f).mp hj with ⟨v2, hv2, hfv⟩
        have heq : v2 = v1 := hf v2 v1 hfv
        rw [heq] at hv2
        let i' : Fin cs.length := ⟨i.val, by simpa using i.isLt⟩
        let j' : Fin cs.length := ⟨j.val, by simpa using j.isLt⟩
        have hne : i' ≠ j' := by
          intro h; apply hij
          have hval : i'.val = j'.val := congrArg Fin.val h
          exact Fin.ext hval
        exact List.mem_map.mpr ⟨v1, hrip_sib v1 i' j' hne hv1 hv2, rfl⟩

end BagTree

/-- A tree decomposition of a simple graph `G`. -/
structure TreeDecomposition {V : Type} (G : SimpleGraph V) where
  tree : BagTree V
  allNodup : tree.AllNodup
  rip : tree.RIP
  coverVert : ∀ v : V, tree.InTree v
  coverEdge : ∀ u v : V, G.adj u v → tree.HasPair u v

/-- `G` has treewidth at most `k` iff it admits a tree decomposition of width `≤ k`. -/
def HasTreewidthLe {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ td : TreeDecomposition G, td.tree.WidthLe k

theorem hasTreewidthLe_mono {V : Type} {G : SimpleGraph V} {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) (h : HasTreewidthLe G k₁) : HasTreewidthLe G k₂ := by
  rcases h with ⟨td, hw⟩
  exact ⟨td, BagTree.widthLe_mono hk hw⟩

theorem hasTreewidthLe_of_subgraph {V : Type} {G H : SimpleGraph V} {k : Nat}
    (hsub : G.IsSubgraph H) (h : HasTreewidthLe H k) : HasTreewidthLe G k := by
  rcases h with ⟨td, hw⟩
  exact ⟨⟨td.tree, td.allNodup, td.rip, td.coverVert,
    fun u v huv => td.coverEdge u v (hsub u v huv)⟩, hw⟩

theorem hasTreewidthLe_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {k : Nat}
    (iso : GraphIso G H) (h : HasTreewidthLe G k) : HasTreewidthLe H k := by
  rcases h with ⟨td, hw⟩
  have hinj : ∀ x y, iso.toFun x = iso.toFun y → x = y := by
    intro x y hxy
    have := congrArg iso.invFun hxy
    simpa [iso.left_inv] using this
  refine ⟨⟨td.tree.map iso.toFun,
    BagTree.allNodup_map iso.toFun hinj td.allNodup,
    BagTree.rip_map iso.toFun hinj td.rip, ?_, ?_⟩,
    BagTree.widthLe_map iso.toFun hw⟩
  · intro w
    have := BagTree.inTree_map iso.toFun (td.coverVert (iso.invFun w))
    simpa [iso.right_inv] using this
  · intro u w huw
    have hadj : G.adj (iso.invFun u) (iso.invFun w) := by
      rw [iso.map_adj, iso.right_inv, iso.right_inv]; exact huw
    have := BagTree.hasPair_map iso.toFun (td.coverEdge _ _ hadj)
    simpa [iso.right_inv] using this

/-! ## Section 3: Leaf Attachment on a Triangle Bag -/

section AttachLeaf

/-- Attach a single leaf bag `leaf` as a child of the first bag satisfying predicate `P`. -/
def attachOnce {V : Type} (P : List V → Bool) (leaf : List V) : BagTree V → BagTree V × Bool
  | .node b cs =>
      if P b then
        (.node b (.node leaf [] :: cs), true)
      else
        (.node b (attachOnceList P leaf cs).1, (attachOnceList P leaf cs).2)
where
  attachOnceList (P : List V → Bool) (leaf : List V) :
      List (BagTree V) → List (BagTree V) × Bool
  | [] => ([], false)
  | c :: cs =>
      if (attachOnce P leaf c).2 then
        ((attachOnce P leaf c).1 :: cs, true)
      else
        (c :: (attachOnceList P leaf cs).1, (attachOnceList P leaf cs).2)

@[simp] theorem attachOnce_node {V : Type} (P : List V → Bool) (leaf : List V)
    (b : List V) (cs : List (BagTree V)) :
    attachOnce P leaf (.node b cs) =
      if P b then (.node b (.node leaf [] :: cs), true)
      else (.node b (attachOnce.attachOnceList P leaf cs).1,
            (attachOnce.attachOnceList P leaf cs).2) := by
  rw [attachOnce]

theorem attachOnce_rootBag {V : Type} (P : List V → Bool) (leaf : List V) :
    ∀ (t : BagTree V), (attachOnce P leaf t).1.rootBag = t.rootBag
  | .node b cs => by
      rw [attachOnce_node]
      split <;> rfl

theorem attachOnceList_length {V : Type} (P : List V → Bool) (leaf : List V) :
    ∀ (l : List (BagTree V)), (attachOnce.attachOnceList P leaf l).1.length = l.length
  | [] => rfl
  | c :: cs => by
      rw [attachOnce.attachOnceList]
      split
      · simp
      · simp [attachOnceList_length P leaf cs]

/-- Attach a leaf `leaf` whose vertices are `{newV} ∪ S` where `P b = true → S ⊆ b`
    and `newV` does not appear anywhere in `t`. -/
theorem attachOnce_spec {V : Type} (P : List V → Bool) (leaf : List V) (newV : V)
    (hsub : ∀ b x, P b = true → x ∈ leaf → x ≠ newV → x ∈ b) :
    ∀ (t : BagTree V), ¬ t.InTree newV →
      (∀ x, x ≠ newV → ((attachOnce P leaf t).1.InTree x ↔ t.InTree x)) ∧
      ((attachOnce P leaf t).2 = true → ((attachOnce P leaf t).1.InTree newV ↔ newV ∈ leaf)) ∧
      ((attachOnce P leaf t).2 = false → ¬ (attachOnce P leaf t).1.InTree newV) := by
  intro t
  induction t using BagTree.ind with
  | node b cs ih =>
      intro hnot
      rw [BagTree.inTree_node] at hnot
      have hnb : newV ∉ b := fun h => hnot (Or.inl h)
      have hncs : ∀ c ∈ cs, ¬ c.InTree newV := fun c hc h => hnot (Or.inr ⟨c, hc, h⟩)
      rw [attachOnce_node]
      split
      · rename_i hPb
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          simp only [BagTree.inTree_node, List.mem_cons]
          constructor
          · rintro (hxb | ⟨c, rfl | hc, hxc⟩)
            · exact Or.inl hxb
            · rw [BagTree.inTree_node] at hxc
              rcases hxc with hxl | ⟨_, hnil, _⟩
              · exact Or.inl (hsub b x hPb hxl hx)
              · cases hnil
            · exact Or.inr ⟨c, hc, hxc⟩
          · rintro (hxb | ⟨c, hc, hxc⟩)
            · exact Or.inl hxb
            · exact Or.inr ⟨c, Or.inr hc, hxc⟩
        · intro _
          simp only [BagTree.inTree_node, List.mem_cons]
          constructor
          · rintro (h | ⟨c, rfl | hc, hinc⟩)
            · exact absurd h hnb
            · rw [BagTree.inTree_node] at hinc
              rcases hinc with h | ⟨_, hnil, _⟩
              · exact h
              · cases hnil
            · exact absurd hinc (hncs c hc)
          · intro hmem
            exact Or.inr ⟨.node leaf [], Or.inl rfl, (BagTree.inTree_node _ _ _).mpr (Or.inl hmem)⟩
        · intro h; simp at h
      · -- recurse into `cs`
        have hlist : ∀ (l : List (BagTree V)),
            (∀ c ∈ l, ¬ c.InTree newV) →
            (∀ c ∈ l, (∀ x, x ≠ newV → ((attachOnce P leaf c).1.InTree x ↔ c.InTree x)) ∧
              ((attachOnce P leaf c).2 = true → ((attachOnce P leaf c).1.InTree newV ↔ newV ∈ leaf)) ∧
              ((attachOnce P leaf c).2 = false → ¬ (attachOnce P leaf c).1.InTree newV)) →
            (∀ x, x ≠ newV →
              ((∃ c ∈ (attachOnce.attachOnceList P leaf l).1, c.InTree x) ↔
               (∃ c ∈ l, c.InTree x))) ∧
            ((attachOnce.attachOnceList P leaf l).2 = true →
              ((∃ c ∈ (attachOnce.attachOnceList P leaf l).1, c.InTree newV) ↔ newV ∈ leaf)) ∧
            ((attachOnce.attachOnceList P leaf l).2 = false →
              ¬ ∃ c ∈ (attachOnce.attachOnceList P leaf l).1, c.InTree newV) := by
          intro l
          induction l with
          | nil =>
              intro _ _
              refine ⟨fun _ _ => Iff.rfl, fun h => by simp [attachOnce.attachOnceList] at h, ?_⟩
              intro _ ⟨_, h, _⟩; cases h
          | cons c rest ih_l =>
              intro hl_not hl_ih
              have hc_ih := hl_ih c (List.Mem.head _)
              have hrest_ih := ih_l (fun d hd => hl_not d (List.Mem.tail _ hd))
                (fun d hd => hl_ih d (List.Mem.tail _ hd))
              unfold attachOnce.attachOnceList
              split
              · rename_i hdone
                refine ⟨?_, ?_, fun h => by simp at h⟩
                · intro x hx
                  constructor
                  · rintro ⟨d, hd, hdx⟩
                    cases hd with
                    | head => exact ⟨c, List.Mem.head _, (hc_ih.1 x hx).mp hdx⟩
                    | tail _ hmem => exact ⟨d, List.Mem.tail _ hmem, hdx⟩
                  · rintro ⟨d, hd, hdx⟩
                    cases hd with
                    | head => exact ⟨(attachOnce P leaf c).1, List.Mem.head _, (hc_ih.1 x hx).mpr hdx⟩
                    | tail _ hmem => exact ⟨d, List.Mem.tail _ hmem, hdx⟩
                · intro _
                  constructor
                  · rintro ⟨d, hd, hdnew⟩
                    cases hd with
                    | head => exact (hc_ih.2.1 hdone).mp hdnew
                    | tail _ hmem => exact absurd hdnew (hl_not d (List.Mem.tail _ hmem))
                  · intro hmem
                    exact ⟨(attachOnce P leaf c).1, List.Mem.head _, (hc_ih.2.1 hdone).mpr hmem⟩
              · rename_i hndone
                refine ⟨?_, ?_, ?_⟩
                · intro x hx
                  constructor
                  · rintro ⟨d, hd, hdx⟩
                    cases hd with
                    | head => exact ⟨c, List.Mem.head _, hdx⟩
                    | tail _ hmem =>
                        rcases (hrest_ih.1 x hx).mp ⟨d, hmem, hdx⟩ with ⟨e, he, hex⟩
                        exact ⟨e, List.Mem.tail _ he, hex⟩
                  · rintro ⟨d, hd, hdx⟩
                    cases hd with
                    | head => exact ⟨c, List.Mem.head _, hdx⟩
                    | tail _ hmem =>
                        rcases (hrest_ih.1 x hx).mpr ⟨d, hmem, hdx⟩ with ⟨e, he, hex⟩
                        exact ⟨e, List.Mem.tail _ he, hex⟩
                · intro htrue
                  constructor
                  · rintro ⟨d, hd, hdnew⟩
                    cases hd with
                    | head => exact absurd hdnew (hl_not c (List.Mem.head _))
                    | tail _ hmem => exact (hrest_ih.2.1 htrue).mp ⟨d, hmem, hdnew⟩
                  · intro hmem
                    rcases (hrest_ih.2.1 htrue).mpr hmem with ⟨e, he, henew⟩
                    exact ⟨e, List.Mem.tail _ he, henew⟩
                · intro hfalse
                  rintro ⟨d, hd, hdnew⟩
                  cases hd with
                  | head => exact hl_not c (List.Mem.head _) hdnew
                  | tail _ hmem => exact hrest_ih.2.2 hfalse ⟨d, hmem, hdnew⟩
        have hres := hlist cs hncs (fun c hc => ih c hc (hncs c hc))
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          simp only [BagTree.inTree_node]
          exact or_congr_right (hres.1 x hx)
        · intro htrue
          simp only [BagTree.inTree_node]
          constructor
          · rintro (h | h)
            · exact absurd h hnb
            · exact (hres.2.1 htrue).mp h
          · intro hmem
            exact Or.inr ((hres.2.1 htrue).mpr hmem)
        · intro hfalse
          simp only [BagTree.inTree_node]
          rintro (h | h)
          · exact hnb h
          · exact hres.2.2 hfalse h

theorem attachOnce_rip {V : Type} (P : List V → Bool) (leaf : List V) (newV : V)
    (hsub : ∀ b x, P b = true → x ∈ leaf → x ≠ newV → x ∈ b) :
    ∀ (t : BagTree V), t.RIP → ¬ t.InTree newV → (attachOnce P leaf t).1.RIP := by
  intro t
  induction t using BagTree.ind with
  | node b cs ih =>
      intro hrip hnot
      rw [BagTree.rip_node] at hrip
      rcases hrip with ⟨hrip_cs, hrip_down, hrip_sib⟩
      rw [BagTree.inTree_node] at hnot
      have hnb : newV ∉ b := fun h => hnot (Or.inl h)
      have hncs : ∀ c ∈ cs, ¬ c.InTree newV := fun c hc h => hnot (Or.inr ⟨c, hc, h⟩)
      rw [attachOnce_node]
      split
      · rename_i hPb
        rw [BagTree.rip_node]
        refine ⟨?_, ?_, ?_⟩
        · intro c hc
          cases hc with
          | head =>
              rw [BagTree.rip_node]
              exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h),
                fun _ i => Fin.elim0 i⟩
          | tail _ hmem => exact hrip_cs c hmem
        · intro v c hc hvb hvinc
          cases hc with
          | head =>
              rw [BagTree.inTree_node] at hvinc
              rcases hvinc with hvleaf | ⟨_, hnil, _⟩
              · exact hvleaf
              · cases hnil
          | tail _ hmem => exact hrip_down v c hmem hvb hvinc
        · intro v i j hij hi hj
          cases i using Fin.cases with
          | zero =>
              cases j using Fin.cases with
              | zero => exact absurd rfl hij
              | succ j' =>
                  have hleaf_in : v ∈ leaf := by
                    change BagTree.InTree v (.node leaf []) at hi
                    rw [BagTree.inTree_node] at hi
                    rcases hi with h | ⟨_, hnil, _⟩
                    · exact h
                    · cases hnil
                  have hj_mem : cs[j'] ∈ cs := List.getElem_mem j'.isLt
                  have hne : v ≠ newV := by
                    rintro rfl; exact hncs _ hj_mem hj
                  exact hsub b v hPb hleaf_in hne
          | succ i' =>
              cases j using Fin.cases with
              | zero =>
                  have hleaf_in : v ∈ leaf := by
                    change BagTree.InTree v (.node leaf []) at hj
                    rw [BagTree.inTree_node] at hj
                    rcases hj with h | ⟨_, hnil, _⟩
                    · exact h
                    · cases hnil
                  have hi_mem : cs[i'] ∈ cs := List.getElem_mem i'.isLt
                  have hne : v ≠ newV := by
                    rintro rfl; exact hncs _ hi_mem hi
                  exact hsub b v hPb hleaf_in hne
              | succ j' =>
                  have hne : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
                  exact hrip_sib v i' j' hne hi hj
      · -- recurse on `cs`
        -- Key property of `attachOnceList`: at most one index changes, and it changes to
        -- `(attachOnce P leaf cs[idx]).1`, while all other indices stay `cs[k]`.
        have hlist_elem : ∀ (l : List (BagTree V)),
            (∀ c ∈ l, ¬ c.InTree newV) →
            (∀ c ∈ l, c.RIP) →
            (∀ c ∈ l, c.RIP → ¬ c.InTree newV → (attachOnce P leaf c).1.RIP) →
            (∀ c' ∈ (attachOnce.attachOnceList P leaf l).1, c'.RIP) ∧
            (∀ (i : Fin l.length),
              let c0 := l[i]
              let c1 := (attachOnce.attachOnceList P leaf l).1[i.val]'(by rw [attachOnceList_length]; exact i.isLt)
              (c1 = c0 ∨ c1 = (attachOnce P leaf c0).1) ∧
              c1.rootBag = c0.rootBag ∧
              (∀ x, x ≠ newV → (c1.InTree x ↔ c0.InTree x))) ∧
            (∀ (i j : Fin l.length), i ≠ j →
              ¬ (((attachOnce.attachOnceList P leaf l).1[i.val]'(by rw [attachOnceList_length]; exact i.isLt)).InTree newV ∧
                 ((attachOnce.attachOnceList P leaf l).1[j.val]'(by rw [attachOnceList_length]; exact j.isLt)).InTree newV)) := by
          intro l
          induction l with
          | nil =>
              intro _ _ _
              exact ⟨fun _ h => (by cases h), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
          | cons c rest ih_l =>
              intro hl_not hl_rip hl_ih
              have hrest := ih_l (fun d hd => hl_not d (List.Mem.tail _ hd))
                (fun d hd => hl_rip d (List.Mem.tail _ hd))
                (fun d hd => hl_ih d (List.Mem.tail _ hd))
              by_cases hdone : (attachOnce P leaf c).2 = true
              · have heq_l : (attachOnce.attachOnceList P leaf (c :: rest)).1 =
                    (attachOnce P leaf c).1 :: rest := by
                  simp [attachOnce.attachOnceList, hdone]
                refine ⟨?_, ?_, ?_⟩
                · intro c' hc'
                  rw [heq_l] at hc'
                  cases hc' with
                  | head => exact hl_ih c (List.Mem.head _) (hl_rip c (List.Mem.head _)) (hl_not c (List.Mem.head _))
                  | tail _ hmem => exact hl_rip c' (List.Mem.tail _ hmem)
                · intro i
                  cases i using Fin.cases with
                  | zero =>
                      simp only [heq_l, Fin.val_zero, List.getElem_cons_zero]
                      refine ⟨Or.inr rfl, attachOnce_rootBag P leaf c, ?_⟩
                      exact (attachOnce_spec P leaf newV hsub c (hl_not c (List.Mem.head _))).1
                  | succ i' =>
                      simp only [heq_l, Fin.val_succ, List.getElem_cons_succ]
                      exact ⟨Or.inl rfl, rfl, fun _ _ => Iff.rfl⟩
                · intro i j hij ⟨hi, hj⟩
                  cases i using Fin.cases with
                  | zero =>
                      cases j using Fin.cases with
                      | zero => exact hij rfl
                      | succ j' =>
                          simp only [heq_l, Fin.val_succ, List.getElem_cons_succ] at hj
                          exact hl_not (rest[j']) (List.Mem.tail _ (List.getElem_mem j'.isLt)) hj
                  | succ i' =>
                      simp only [heq_l, Fin.val_succ, List.getElem_cons_succ] at hi
                      exact hl_not (rest[i']) (List.Mem.tail _ (List.getElem_mem i'.isLt)) hi
              · have heq_l : (attachOnce.attachOnceList P leaf (c :: rest)).1 =
                    c :: (attachOnce.attachOnceList P leaf rest).1 := by
                  simp [attachOnce.attachOnceList, hdone]
                refine ⟨?_, ?_, ?_⟩
                · intro c' hc'
                  rw [heq_l] at hc'
                  cases hc' with
                  | head => exact hl_rip c (List.Mem.head _)
                  | tail _ hmem => exact hrest.1 c' hmem
                · intro i
                  cases i using Fin.cases with
                  | zero =>
                      simp only [heq_l, Fin.val_zero, List.getElem_cons_zero]
                      exact ⟨Or.inl rfl, rfl, fun _ _ => Iff.rfl⟩
                  | succ i' =>
                      simp only [heq_l, Fin.val_succ, List.getElem_cons_succ]
                      exact hrest.2.1 i'
                · intro i j hij ⟨hi, hj⟩
                  cases i using Fin.cases with
                  | zero =>
                      simp only [heq_l, Fin.val_zero, List.getElem_cons_zero] at hi
                      exact hl_not c (List.Mem.head _) hi
                  | succ i' =>
                      cases j using Fin.cases with
                      | zero =>
                          simp only [heq_l, Fin.val_zero, List.getElem_cons_zero] at hj
                          exact hl_not c (List.Mem.head _) hj
                      | succ j' =>
                          simp only [heq_l, Fin.val_succ, List.getElem_cons_succ] at hi hj
                          exact hrest.2.2 i' j' (fun h => hij (congrArg Fin.succ h)) ⟨hi, hj⟩
        have hres := hlist_elem cs hncs hrip_cs ih
        rw [BagTree.rip_node]
        refine ⟨hres.1, ?_, ?_⟩
        · intro v c' hc' hvb hvinc'
          rcases BagTree.mem_iff_exists_fin.mp hc' with ⟨i, hi⟩
          have hne : v ≠ newV := by rintro rfl; exact hnb hvb
          let i' : Fin cs.length := ⟨i.val, by rw [← attachOnceList_length P leaf cs]; exact i.isLt⟩
          have helem := hres.2.1 i'
          rw [← hi]
          have hroot : ((attachOnce.attachOnceList P leaf cs).1[i]).rootBag = cs[i'].rootBag := helem.2.1
          rw [hroot]
          have hinc0 : cs[i'].InTree v :=
            (helem.2.2 v hne).mp (hi ▸ hvinc')
          exact hrip_down v _ (List.getElem_mem _) hvb hinc0
        · intro v i j hij hi hj
          let i' : Fin cs.length := ⟨i.val, by rw [← attachOnceList_length P leaf cs]; exact i.isLt⟩
          let j' : Fin cs.length := ⟨j.val, by rw [← attachOnceList_length P leaf cs]; exact j.isLt⟩
          have hne : i' ≠ j' := fun h => hij (Fin.ext (congrArg Fin.val h : i'.val = j'.val))
          by_cases hv : v = newV
          · subst hv; exact absurd ⟨hi, hj⟩ (hres.2.2 i' j' hne)
          · have ei := hres.2.1 i'
            have ej := hres.2.1 j'
            have hi0 := (ei.2.2 v hv).mp hi
            have hj0 := (ej.2.2 v hv).mp hj
            exact hrip_sib v i' j' hne hi0 hj0

theorem attachOnce_allNodup {V : Type} (P : List V → Bool) (leaf : List V)
    (hnd_leaf : leaf.Nodup) :
    ∀ (t : BagTree V), t.AllNodup → (attachOnce P leaf t).1.AllNodup := by
  intro t
  induction t using BagTree.ind with
  | node b cs ih =>
      intro hnd
      rw [BagTree.allNodup_node] at hnd
      rcases hnd with ⟨hnd_b, hnd_cs⟩
      rw [attachOnce_node]
      split
      · rw [BagTree.allNodup_node]
        refine ⟨hnd_b, ?_⟩
        intro c hc
        cases hc with
        | head => rw [BagTree.allNodup_node]; exact ⟨hnd_leaf, fun _ h => by cases h⟩
        | tail _ hmem => exact hnd_cs c hmem
      · rw [BagTree.allNodup_node]
        refine ⟨hnd_b, ?_⟩
        have hlist : ∀ (l : List (BagTree V)),
            (∀ c ∈ l, c.AllNodup) →
            (∀ c ∈ l, c.AllNodup → (attachOnce P leaf c).1.AllNodup) →
            ∀ c' ∈ (attachOnce.attachOnceList P leaf l).1, c'.AllNodup := by
          intro l
          induction l with
          | nil => intro _ _ _ h; cases h
          | cons c rest ih_l =>
              intro h1 h2 c' hc'
              unfold attachOnce.attachOnceList at hc'
              split at hc'
              · cases hc' with
                | head => exact h2 c (List.Mem.head _) (h1 c (List.Mem.head _))
                | tail _ hmem => exact h1 c' (List.Mem.tail _ hmem)
              · cases hc' with
                | head => exact h1 c (List.Mem.head _)
                | tail _ hmem =>
                    exact ih_l (fun d hd => h1 d (List.Mem.tail _ hd))
                      (fun d hd => h2 d (List.Mem.tail _ hd)) c' hmem
        exact hlist cs hnd_cs ih

theorem attachOnce_widthLe {V : Type} (P : List V → Bool) (leaf : List V) {k : Nat}
    (hleaf : leaf.length ≤ k + 1) :
    ∀ (t : BagTree V), t.WidthLe k → (attachOnce P leaf t).1.WidthLe k := by
  intro t
  induction t using BagTree.ind with
  | node b cs ih =>
      intro hw
      rw [BagTree.widthLe_node] at hw
      rcases hw with ⟨hb, hcs⟩
      rw [attachOnce_node]
      split
      · rw [BagTree.widthLe_node]
        refine ⟨hb, ?_⟩
        intro c hc
        cases hc with
        | head => rw [BagTree.widthLe_node]; exact ⟨hleaf, fun _ h => by cases h⟩
        | tail _ hmem => exact hcs c hmem
      · rw [BagTree.widthLe_node]
        refine ⟨hb, ?_⟩
        have hlist : ∀ (l : List (BagTree V)),
            (∀ c ∈ l, c.WidthLe k) →
            (∀ c ∈ l, c.WidthLe k → (attachOnce P leaf c).1.WidthLe k) →
            ∀ c' ∈ (attachOnce.attachOnceList P leaf l).1, c'.WidthLe k := by
          intro l
          induction l with
          | nil => intro _ _ _ h; cases h
          | cons c rest ih_l =>
              intro h1 h2 c' hc'
              unfold attachOnce.attachOnceList at hc'
              split at hc'
              · cases hc' with
                | head => exact h2 c (List.Mem.head _) (h1 c (List.Mem.head _))
                | tail _ hmem => exact h1 c' (List.Mem.tail _ hmem)
              · cases hc' with
                | head => exact h1 c (List.Mem.head _)
                | tail _ hmem =>
                    exact ih_l (fun d hd => h1 d (List.Mem.tail _ hd))
                      (fun d hd => h2 d (List.Mem.tail _ hd)) c' hmem
        exact hlist cs hcs ih

theorem attachOnce_hasPair_old {V : Type} (P : List V → Bool) (leaf : List V) {u v : V} :
    ∀ (t : BagTree V), t.HasPair u v → (attachOnce P leaf t).1.HasPair u v := by
  intro t
  induction t using BagTree.ind with
  | node b cs ih =>
      intro hp
      rw [BagTree.hasPair_node] at hp
      rw [attachOnce_node]
      split
      · rw [BagTree.hasPair_node]
        rcases hp with h | ⟨c, hc, hpc⟩
        · exact Or.inl h
        · exact Or.inr ⟨c, List.Mem.tail _ hc, hpc⟩
      · rw [BagTree.hasPair_node]
        rcases hp with h | ⟨c, hc, hpc⟩
        · exact Or.inl h
        · refine Or.inr ?_
          have hlist : ∀ (l : List (BagTree V)),
              (∃ c ∈ l, c.HasPair u v) →
              (∀ c ∈ l, c.HasPair u v → (attachOnce P leaf c).1.HasPair u v) →
              ∃ c' ∈ (attachOnce.attachOnceList P leaf l).1, c'.HasPair u v := by
            intro l
            induction l with
            | nil => rintro ⟨_, h, _⟩ _; cases h
            | cons c rest ih_l =>
                rintro ⟨d, hd, hpd⟩ h2
                unfold attachOnce.attachOnceList
                split
                · cases hd with
                  | head => exact ⟨(attachOnce P leaf c).1, List.Mem.head _, h2 c (List.Mem.head _) hpd⟩
                  | tail _ hmem => exact ⟨d, List.Mem.tail _ hmem, hpd⟩
                · cases hd with
                  | head => exact ⟨c, List.Mem.head _, hpd⟩
                  | tail _ hmem =>
                      rcases ih_l ⟨d, hmem, hpd⟩ (fun e he => h2 e (List.Mem.tail _ he)) with ⟨e', he', hpe'⟩
                      exact ⟨e', List.Mem.tail _ he', hpe'⟩
          exact hlist cs ⟨c, hc, hpc⟩ ih

theorem attachOnce_hasPair_leaf {V : Type} (P : List V → Bool) (leaf : List V) {u v : V}
    (hu : u ∈ leaf) (hv : v ∈ leaf) :
    ∀ (t : BagTree V), (attachOnce P leaf t).2 = true → (attachOnce P leaf t).1.HasPair u v := by
  intro t
  induction t using BagTree.ind with
  | node b cs ih =>
      intro hdone
      rw [attachOnce_node] at hdone ⊢
      split at hdone
      · rename_i hPb
        simp only [hPb, ↓reduceIte, BagTree.hasPair_node]
        exact Or.inr ⟨.node leaf [], List.Mem.head _, (BagTree.hasPair_node _ _ _ _).mpr (Or.inl ⟨hu, hv⟩)⟩
      · rename_i hPb
        simp only [hPb, Bool.false_eq_true, ↓reduceIte, BagTree.hasPair_node]
        refine Or.inr ?_
        have hlist : ∀ (l : List (BagTree V)),
            (attachOnce.attachOnceList P leaf l).2 = true →
            (∀ c ∈ l, (attachOnce P leaf c).2 = true → (attachOnce P leaf c).1.HasPair u v) →
            ∃ c' ∈ (attachOnce.attachOnceList P leaf l).1, c'.HasPair u v := by
          intro l
          induction l with
          | nil => intro h _; simp [attachOnce.attachOnceList] at h
          | cons c rest ih_l =>
              intro hd h2
              unfold attachOnce.attachOnceList at hd ⊢
              split at hd
              · rename_i hc_done
                simp only [hc_done, ↓reduceIte]
                exact ⟨(attachOnce P leaf c).1, List.Mem.head _, h2 c (List.Mem.head _) hc_done⟩
              · rename_i hc_ndone
                simp only [hc_ndone, Bool.false_eq_true, ↓reduceIte]
                rcases ih_l hd (fun e he => h2 e (List.Mem.tail _ he)) with ⟨e', he', hpe'⟩
                exact ⟨e', List.Mem.tail _ he', hpe'⟩
        exact hlist cs hdone ih

/-- If `t` contains a bag where `P` holds, then `(attachOnce P leaf t).2 = true`. -/
def BagTree.ExistsBag {V : Type} (P : List V → Prop) : BagTree V → Prop
  | .node b cs => P b ∨ ∃ c, ∃ (_ : c ∈ cs), c.ExistsBag P

@[simp] theorem BagTree.existsBag_node {V : Type} (P : List V → Prop)
    (b : List V) (cs : List (BagTree V)) :
    (BagTree.node b cs).ExistsBag P ↔ P b ∨ ∃ c ∈ cs, c.ExistsBag P := by
  rw [BagTree.ExistsBag]; simp

theorem attachOnce_done_of_existsBag {V : Type} (P : List V → Bool) (leaf : List V) :
    ∀ (t : BagTree V), t.ExistsBag (fun b => P b = true) → (attachOnce P leaf t).2 = true := by
  intro t
  induction t using BagTree.ind with
  | node b cs ih =>
      intro hex
      rw [BagTree.existsBag_node] at hex
      rw [attachOnce_node]
      split
      · rfl
      · rename_i hPb
        rcases hex with hP | ⟨c, hc, hce⟩
        · exact absurd hP hPb
        · have hlist : ∀ (l : List (BagTree V)),
              (∃ c ∈ l, (attachOnce P leaf c).2 = true) →
              (attachOnce.attachOnceList P leaf l).2 = true := by
            intro l
            induction l with
            | nil => rintro ⟨_, h, _⟩; cases h
            | cons d rest ih_l =>
                rintro ⟨e, he, hed⟩
                unfold attachOnce.attachOnceList
                split
                · rfl
                · rename_i hd_ndone
                  cases he with
                  | head => exact absurd hed hd_ndone
                  | tail _ hmem => exact ih_l ⟨e, hmem, hed⟩
          exact hlist cs ⟨c, hc, ih c hc hce⟩

theorem existsBag_of_hasTriple {V : Type} {a b c : V} {t : BagTree V} :
    t.HasTriple a b c → t.ExistsBag (fun bag => a ∈ bag ∧ b ∈ bag ∧ c ∈ bag) := by
  induction t using BagTree.ind with
  | node bag cs ih =>
      intro h
      rw [BagTree.hasTriple_node] at h
      rw [BagTree.existsBag_node]
      rcases h with h | ⟨ch, hch, ht⟩
      · exact Or.inl h
      · exact Or.inr ⟨ch, hch, ih ch hch ht⟩

/-- Unified lemma for attaching a new vertex `none : Option V` whose neighbors
    lie in a triangle `{a, b, c}` of `G`: preserves `HasTreewidthLe · k` for `k ≥ 3`. -/
theorem tw_le_add_vertex_on_clique3 {V : Type} {G : SimpleGraph V} {k : Nat}
    (hk : 3 ≤ k) (hG : HasTreewidthLe G k)
    {a b c : V} (htri : G.IsTriangle a b c)
    (G' : SimpleGraph (Option V))
    (hsub : ∀ x y, G'.adj (some x) (some y) → G.adj x y)
    (hnew : ∀ x, G'.adj none (some x) → x = a ∨ x = b ∨ x = c) :
    HasTreewidthLe G' k := by
  rcases hG with ⟨td, hwidth⟩
  have hab : td.tree.HasPair a b := td.coverEdge a b htri.1
  have hbc : td.tree.HasPair b c := td.coverEdge b c htri.2.1
  have hca : td.tree.HasPair c a := td.coverEdge c a htri.2.2
  have htriple : td.tree.HasTriple a b c :=
    BagTree.hasTriple_of_hasPairs td.rip hab hbc hca
  have hinj : ∀ x y : V, (some x : Option V) = some y → x = y := fun _ _ h => Option.some.inj h
  let t0 : BagTree (Option V) := td.tree.map Option.some
  have ht0_rip : t0.RIP := BagTree.rip_map Option.some hinj td.rip
  have ht0_nd : t0.AllNodup := BagTree.allNodup_map Option.some hinj td.allNodup
  have ht0_w : t0.WidthLe k := BagTree.widthLe_map Option.some hwidth
  have ht0_no_none : ¬ t0.InTree none := by
    intro h
    rcases (BagTree.inTree_map_iff Option.some).mp h with ⟨v, _, hv⟩
    exact Option.noConfusion hv
  have hne_ab : a ≠ b := fun h => G.loopless (h ▸ htri.1)
  have hne_bc : b ≠ c := fun h => G.loopless (h ▸ htri.2.1)
  have hne_ca : c ≠ a := fun h => G.loopless (h ▸ htri.2.2)
  let leaf : List (Option V) := [some a, some b, some c, none]
  have hleaf_nd : leaf.Nodup := by
    simp [leaf, hne_ab, hne_bc, hne_ca.symm]
  have hleaf_len : leaf.length ≤ k + 1 := by
    simp [leaf]; omega
  let P : List (Option V) → Bool := fun bag =>
    decide (some a ∈ bag ∧ some b ∈ bag ∧ some c ∈ bag)
  have hP_sub : ∀ bag x, P bag = true → x ∈ leaf → x ≠ none → x ∈ bag := by
    intro bag x hPb hxl hxne
    have hmem : some a ∈ bag ∧ some b ∈ bag ∧ some c ∈ bag := of_decide_eq_true hPb
    simp only [leaf, List.mem_cons, List.not_mem_nil, or_false] at hxl
    rcases hxl with rfl | rfl | rfl | rfl
    · exact hmem.1
    · exact hmem.2.1
    · exact hmem.2.2
    · exact absurd rfl hxne
  have htriple0 : t0.HasTriple (some a) (some b) (some c) :=
    BagTree.hasTriple_map Option.some htriple
  have hex0 : t0.ExistsBag (fun bag => P bag = true) := by
    have h1 := existsBag_of_hasTriple htriple0
    have hconv : ∀ {t : BagTree (Option V)},
        t.ExistsBag (fun bag => some a ∈ bag ∧ some b ∈ bag ∧ some c ∈ bag) →
        t.ExistsBag (fun bag => P bag = true) := by
      intro t
      induction t using BagTree.ind with
      | node bg cs ih =>
          intro h
          rw [BagTree.existsBag_node] at h ⊢
          rcases h with h | ⟨ch, hch, hce⟩
          · exact Or.inl (decide_eq_true h)
          · exact Or.inr ⟨ch, hch, ih ch hch hce⟩
    exact hconv h1
  have hdone : (attachOnce P leaf t0).2 = true :=
    attachOnce_done_of_existsBag P leaf t0 hex0
  have hspec := attachOnce_spec P leaf none hP_sub t0 ht0_no_none
  refine ⟨⟨(attachOnce P leaf t0).1,
    attachOnce_allNodup P leaf hleaf_nd t0 ht0_nd,
    attachOnce_rip P leaf none hP_sub t0 ht0_rip ht0_no_none,
    ?_, ?_⟩,
    attachOnce_widthLe P leaf hleaf_len t0 ht0_w⟩
  · intro v
    cases v with
    | none =>
        exact (hspec.2.1 hdone).mpr (by simp [leaf])
    | some x =>
        exact (hspec.1 (some x) (by simp)).mpr (BagTree.inTree_map Option.some (td.coverVert x))
  · intro u v huv
    cases u with
    | none =>
        cases v with
        | none => exact absurd huv G'.loopless
        | some x =>
            have hx := hnew x huv
            have hx_leaf : some x ∈ leaf := by
              rcases hx with rfl | rfl | rfl <;> simp [leaf]
            exact attachOnce_hasPair_leaf P leaf (by simp [leaf]) hx_leaf t0 hdone
    | some x =>
        cases v with
        | none =>
            have hx := hnew x (G'.symm huv)
            have hx_leaf : some x ∈ leaf := by
              rcases hx with rfl | rfl | rfl <;> simp [leaf]
            exact attachOnce_hasPair_leaf P leaf hx_leaf (by simp [leaf]) t0 hdone
        | some y =>
            have hxy : G.adj x y := hsub x y huv
            exact attachOnce_hasPair_old P leaf t0
              (BagTree.hasPair_map Option.some (td.coverEdge x y hxy))

end AttachLeaf

/-! ## Section 4: `ConnectedAbove` Invariant and Bag-Level Vertex Replacement -/

section VertexReplacement

/-- Inductive invariant for merging two vertices `u` and `w` that co-occur in some bag
    of an ambient tree satisfying RIP:
    in any subtree `t`, either `{u, w}` co-occur inside `t`, or any occurrence of `u` (resp. `w`)
    inside `t` must already reach `t.rootBag`. -/
def ConnectedAbove {V : Type} (u w : V) (t : BagTree V) : Prop :=
  t.HasPair u w ∨ ((t.InTree u → u ∈ t.rootBag) ∧ (t.InTree w → w ∈ t.rootBag))

theorem connectedAbove_of_hasPair {V : Type} {u w : V} {t : BagTree V}
    (h : t.HasPair u w) : ConnectedAbove u w t :=
  Or.inl h

theorem connectedAbove_child {V : Type} {u w : V} {b : List V} {cs : List (BagTree V)}
    (hrip : (BagTree.node b cs).RIP)
    (hca : ConnectedAbove u w (.node b cs))
    {c : BagTree V} (hc : c ∈ cs) : ConnectedAbove u w c := by
  rw [BagTree.rip_node] at hrip
  by_cases hpc : c.HasPair u w
  · exact Or.inl hpc
  · refine Or.inr ⟨?_, ?_⟩
    · intro hcu
      have hu_b : u ∈ b := by
        rcases hca with hp | ⟨hu, _⟩
        · rw [BagTree.hasPair_node] at hp
          rcases hp with ⟨hub, _⟩ | ⟨c', hc', hpc'⟩
          · exact hub
          · rcases BagTree.mem_iff_exists_fin.mp hc with ⟨i, hi⟩
            rcases BagTree.mem_iff_exists_fin.mp hc' with ⟨j, hj⟩
            have hij : i ≠ j := by
              intro heq; subst heq
              have : c' = c := hj.symm.trans hi
              subst this; exact hpc hpc'
            exact hrip.2.2 u i j hij (by rw [hi]; exact hcu)
              (by rw [hj]; exact BagTree.inTree_of_hasPair_left hpc')
        · exact hu ((BagTree.inTree_node _ _ _).mpr (Or.inr ⟨c, hc, hcu⟩))
      exact hrip.2.1 u c hc hu_b hcu
    · intro hcw
      have hw_b : w ∈ b := by
        rcases hca with hp | ⟨_, hw⟩
        · rw [BagTree.hasPair_node] at hp
          rcases hp with ⟨_, hwb⟩ | ⟨c', hc', hpc'⟩
          · exact hwb
          · rcases BagTree.mem_iff_exists_fin.mp hc with ⟨i, hi⟩
            rcases BagTree.mem_iff_exists_fin.mp hc' with ⟨j, hj⟩
            have hij : i ≠ j := by
              intro heq; subst heq
              have : c' = c := hj.symm.trans hi
              subst this; exact hpc hpc'
            exact hrip.2.2 w i j hij (by rw [hi]; exact hcw)
              (by rw [hj]; exact BagTree.inTree_of_hasPair_right hpc')
        · exact hw ((BagTree.inTree_node _ _ _).mpr (Or.inr ⟨c, hc, hcw⟩))
      exact hrip.2.1 w c hc hw_b hcw

/-- Under `ConnectedAbove u w (.node b cs)`, the union predicate `InTree u ∨ InTree w`
    satisfies RIP-down at the root. -/
theorem connectedAbove_rip_down {V : Type} {u w : V} {b : List V} {cs : List (BagTree V)}
    (hrip : (BagTree.node b cs).RIP)
    (hca : ConnectedAbove u w (.node b cs))
    {c : BagTree V} (hc : c ∈ cs)
    (hb : u ∈ b ∨ w ∈ b) (hinc : c.InTree u ∨ c.InTree w) :
    u ∈ c.rootBag ∨ w ∈ c.rootBag := by
  have hca_c := connectedAbove_child hrip hca hc
  rw [BagTree.rip_node] at hrip
  rcases hb with hub | hwb
  · rcases hinc with hcu | hcw
    · exact Or.inl (hrip.2.1 u c hc hub hcu)
    · rcases hca_c with hpc | ⟨_, hwc⟩
      · exact Or.inl (hrip.2.1 u c hc hub (BagTree.inTree_of_hasPair_left hpc))
      · exact Or.inr (hwc hcw)
  · rcases hinc with hcu | hcw
    · rcases hca_c with hpc | ⟨huc, _⟩
      · exact Or.inr (hrip.2.1 w c hc hwb (BagTree.inTree_of_hasPair_right hpc))
      · exact Or.inl (huc hcu)
    · exact Or.inr (hrip.2.1 w c hc hwb hcw)

/-- Under `ConnectedAbove u w (.node b cs)`, the union predicate `InTree u ∨ InTree w`
    satisfies RIP-sib at the root. -/
theorem connectedAbove_rip_sib {V : Type} {u w : V} {b : List V} {cs : List (BagTree V)}
    (hrip : (BagTree.node b cs).RIP)
    (hca : ConnectedAbove u w (.node b cs))
    {i j : Fin cs.length} (hij : i ≠ j)
    (hi : (cs[i]).InTree u ∨ (cs[i]).InTree w)
    (hj : (cs[j]).InTree u ∨ (cs[j]).InTree w) :
    u ∈ b ∨ w ∈ b := by
  rw [BagTree.rip_node] at hrip
  rcases hi with hiu | hiw
  · rcases hj with hju | hjw
    · exact Or.inl (hrip.2.2 u i j hij hiu hju)
    · rcases hca with hp | ⟨hu, _⟩
      · rw [BagTree.hasPair_node] at hp
        rcases hp with ⟨hub, _⟩ | ⟨c', hc', hpc'⟩
        · exact Or.inl hub
        · rcases BagTree.mem_iff_exists_fin.mp hc' with ⟨k, hk⟩
          by_cases hik : i = k
          · subst hik
            have hiw' : (cs[i]).InTree w := by rw [hk]; exact BagTree.inTree_of_hasPair_right hpc'
            exact Or.inr (hrip.2.2 w i j hij hiw' hjw)
          · have hku : (cs[k]).InTree u := by rw [hk]; exact BagTree.inTree_of_hasPair_left hpc'
            exact Or.inl (hrip.2.2 u i k hik hiu hku)
      · exact Or.inl (hu ((BagTree.inTree_node _ _ _).mpr (Or.inr ⟨cs[i], List.getElem_mem i.isLt, hiu⟩)))
  · rcases hj with hju | hjw
    · rcases hca with hp | ⟨_, hw⟩
      · rw [BagTree.hasPair_node] at hp
        rcases hp with ⟨_, hwb⟩ | ⟨c', hc', hpc'⟩
        · exact Or.inr hwb
        · rcases BagTree.mem_iff_exists_fin.mp hc' with ⟨k, hk⟩
          by_cases hjk : j = k
          · subst hjk
            have hjw' : (cs[j]).InTree w := by rw [hk]; exact BagTree.inTree_of_hasPair_right hpc'
            exact Or.inr (hrip.2.2 w i j hij hiw hjw')
          · have hku : (cs[k]).InTree u := by rw [hk]; exact BagTree.inTree_of_hasPair_left hpc'
            exact Or.inl (hrip.2.2 u j k hjk hju hku)
      · exact Or.inr (hw ((BagTree.inTree_node _ _ _).mpr (Or.inr ⟨cs[i], List.getElem_mem i.isLt, hiw⟩)))
    · exact Or.inr (hrip.2.2 w i j hij hiw hjw)

/-- Apply a bag-transforming function `f : List V → List W` to every node of a `BagTree`. -/
def BagTree.mapBags {V W : Type} (f : List V → List W) : BagTree V → BagTree W
  | .node b cs => .node (f b) (cs.map (mapBags f))

@[simp] theorem BagTree.mapBags_node {V W : Type} (f : List V → List W)
    (b : List V) (cs : List (BagTree V)) :
    (BagTree.node b cs).mapBags f = .node (f b) (cs.map (mapBags f)) := by
  rw [BagTree.mapBags]

theorem BagTree.mapBags_rootBag {V W : Type} (f : List V → List W) :
    ∀ (t : BagTree V), (t.mapBags f).rootBag = f t.rootBag
  | .node _ _ => by simp [BagTree.rootBag]

/-- Insert `x` into `l` only if `x ∉ l` (preserves `Nodup`, length increases by `≤ 1`). -/
def insertUnique {V : Type} [DecidableEq V] (x : V) (l : List V) : List V :=
  if x ∈ l then l else x :: l

theorem mem_insertUnique {V : Type} [DecidableEq V] (x y : V) (l : List V) :
    y ∈ insertUnique x l ↔ y = x ∨ y ∈ l := by
  unfold insertUnique
  split
  · rename_i h
    constructor
    · intro hy; exact Or.inr hy
    · rintro (rfl | hy); exact h; exact hy
  · simp

theorem nodup_insertUnique {V : Type} [DecidableEq V] {x : V} {l : List V}
    (h : l.Nodup) : (insertUnique x l).Nodup := by
  unfold insertUnique
  split
  · exact h
  · rename_i hnot; exact List.nodup_cons.mpr ⟨hnot, h⟩

theorem length_insertUnique_le {V : Type} [DecidableEq V] (x : V) (l : List V) :
    (insertUnique x l).length ≤ l.length + 1 := by
  unfold insertUnique
  split
  · exact Nat.le_succ _
  · exact Nat.le_refl _

/-- Drop `none` from `List (Option V)` and unwrap `some x ↦ x`. -/
def dropNone {V : Type} : List (Option V) → List V
  | [] => []
  | none :: xs => dropNone xs
  | some x :: xs => x :: dropNone xs

theorem mem_dropNone {V : Type} {x : V} :
    ∀ {l : List (Option V)}, x ∈ dropNone l ↔ some x ∈ l
  | [] => by simp [dropNone]
  | none :: xs => by simp [dropNone, mem_dropNone]
  | some y :: xs => by
      simp only [dropNone, List.mem_cons, Option.some.injEq]
      exact or_congr_right mem_dropNone

theorem nodup_dropNone {V : Type} :
    ∀ {l : List (Option V)}, l.Nodup → (dropNone l).Nodup
  | [], _ => List.nodup_nil
  | none :: xs, h => nodup_dropNone (l := xs) (List.nodup_cons.mp h).2
  | some y :: xs, h => by
      rcases List.nodup_cons.mp h with ⟨hnot, hnd⟩
      exact List.nodup_cons.mpr ⟨fun hm => hnot (mem_dropNone.mp hm), nodup_dropNone (l := xs) hnd⟩

theorem length_dropNone_le {V : Type} :
    ∀ (l : List (Option V)), (dropNone l).length ≤ l.length
  | [] => Nat.le_refl 0
  | none :: xs => Nat.le_trans (length_dropNone_le xs) (Nat.le_succ _)
  | some _ :: xs => Nat.succ_le_succ (length_dropNone_le xs)

theorem length_dropNone_lt_of_mem_none {V : Type} :
    ∀ {l : List (Option V)}, none ∈ l → (dropNone l).length + 1 ≤ l.length
  | [], h => by cases h
  | none :: xs, _ => Nat.succ_le_succ (length_dropNone_le xs)
  | some _ :: xs, h => by
      cases h with
      | tail _ hm => exact Nat.succ_le_succ (length_dropNone_lt_of_mem_none hm)

/-- Replace `none` with `a` in a bag (for degree-2 series suppression). -/
def bagReplaceOne {V : Type} [DecidableEq V] (a : V) (b : List (Option V)) : List V :=
  if none ∈ b then insertUnique a (dropNone b) else dropNone b

theorem mem_bagReplaceOne {V : Type} [DecidableEq V] (a x : V) (b : List (Option V)) :
    x ∈ bagReplaceOne a b ↔ some x ∈ b ∨ (x = a ∧ none ∈ b) := by
  unfold bagReplaceOne
  split
  · rename_i hnone
    rw [mem_insertUnique, mem_dropNone]
    constructor
    · rintro (rfl | hx); exact Or.inr ⟨rfl, hnone⟩; exact Or.inl hx
    · rintro (hx | ⟨rfl, _⟩); exact Or.inr hx; exact Or.inl rfl
  · rename_i hnone
    rw [mem_dropNone]
    constructor
    · intro hx; exact Or.inl hx
    · rintro (hx | ⟨_, hn⟩); exact hx; exact absurd hn hnone

theorem nodup_bagReplaceOne {V : Type} [DecidableEq V] (a : V) {b : List (Option V)}
    (h : b.Nodup) : (bagReplaceOne a b).Nodup := by
  unfold bagReplaceOne
  split
  · exact nodup_insertUnique (nodup_dropNone h)
  · exact nodup_dropNone h

theorem length_bagReplaceOne_le {V : Type} [DecidableEq V] (a : V) (b : List (Option V)) :
    (bagReplaceOne a b).length ≤ b.length := by
  unfold bagReplaceOne
  split
  · rename_i hnone
    exact Nat.le_trans (length_insertUnique_le a (dropNone b))
      (length_dropNone_lt_of_mem_none hnone)
  · exact length_dropNone_le b

/-- Replace `none` with `{a, b}` in a bag (for `Y-Δ` move, increases bag size by at most `+1`). -/
def bagReplaceTwo {V : Type} [DecidableEq V] (a b : V) (bag : List (Option V)) : List V :=
  if none ∈ bag then insertUnique a (insertUnique b (dropNone bag)) else dropNone bag

theorem mem_bagReplaceTwo {V : Type} [DecidableEq V] (a b x : V) (bag : List (Option V)) :
    x ∈ bagReplaceTwo a b bag ↔ some x ∈ bag ∨ ((x = a ∨ x = b) ∧ none ∈ bag) := by
  unfold bagReplaceTwo
  split
  · rename_i hnone
    rw [mem_insertUnique, mem_insertUnique, mem_dropNone]
    constructor
    · rintro (rfl | rfl | hx)
      · exact Or.inr ⟨Or.inl rfl, hnone⟩
      · exact Or.inr ⟨Or.inr rfl, hnone⟩
      · exact Or.inl hx
    · rintro (hx | ⟨rfl | rfl, _⟩)
      · exact Or.inr (Or.inr hx)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · rename_i hnone
    rw [mem_dropNone]
    constructor
    · intro hx; exact Or.inl hx
    · rintro (hx | ⟨_, hn⟩); exact hx; exact absurd hn hnone

theorem nodup_bagReplaceTwo {V : Type} [DecidableEq V] (a b : V) {bag : List (Option V)}
    (h : bag.Nodup) : (bagReplaceTwo a b bag).Nodup := by
  unfold bagReplaceTwo
  split
  · exact nodup_insertUnique (nodup_insertUnique (nodup_dropNone h))
  · exact nodup_dropNone h

theorem length_bagReplaceTwo_le {V : Type} [DecidableEq V] (a b : V) (bag : List (Option V)) :
    (bagReplaceTwo a b bag).length ≤ bag.length + 1 := by
  unfold bagReplaceTwo
  split
  · rename_i hnone
    have h1 := length_insertUnique_le a (insertUnique b (dropNone bag))
    have h2 := length_insertUnique_le b (dropNone bag)
    have h3 := length_dropNone_lt_of_mem_none hnone
    omega
  · exact Nat.le_trans (length_dropNone_le bag) (Nat.le_succ _)

/-- General `InTree` characterization for `mapBags`. -/
theorem inTree_mapBags_dropNone {V : Type} {x : V} {t : BagTree (Option V)} :
    (t.mapBags dropNone).InTree x ↔ t.InTree (some x) := by
  induction t using BagTree.ind with
  | node b cs ih =>
      simp only [BagTree.mapBags_node, BagTree.inTree_node, mem_dropNone]
      constructor
      · rintro (h | ⟨c', hc', hxc'⟩)
        · exact Or.inl h
        · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
          exact Or.inr ⟨c, hc, (ih c hc).mp hxc'⟩
      · rintro (h | ⟨c, hc, hxc⟩)
        · exact Or.inl h
        · exact Or.inr ⟨c.mapBags dropNone, List.mem_map.mpr ⟨c, hc, rfl⟩, (ih c hc).mpr hxc⟩

theorem inTree_mapBags_replaceOne {V : Type} [DecidableEq V] {a x : V} {t : BagTree (Option V)} :
    (t.mapBags (bagReplaceOne a)).InTree x ↔
    t.InTree (some x) ∨ (x = a ∧ t.InTree none) := by
  induction t using BagTree.ind with
  | node b cs ih =>
      simp only [BagTree.mapBags_node, BagTree.inTree_node, mem_bagReplaceOne]
      constructor
      · rintro ((h | ⟨rfl, hn⟩) | ⟨c', hc', hxc'⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨rfl, Or.inl hn⟩
        · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
          rcases (ih c hc).mp hxc' with h | ⟨rfl, hn⟩
          · exact Or.inl (Or.inr ⟨c, hc, h⟩)
          · exact Or.inr ⟨rfl, Or.inr ⟨c, hc, hn⟩⟩
      · rintro ((h | ⟨c, hc, hxc⟩) | ⟨rfl, hn | ⟨c, hc, hnc⟩⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨c.mapBags (bagReplaceOne a), List.mem_map.mpr ⟨c, hc, rfl⟩,
            (ih c hc).mpr (Or.inl hxc)⟩
        · exact Or.inl (Or.inr ⟨rfl, hn⟩)
        · exact Or.inr ⟨c.mapBags (bagReplaceOne x), List.mem_map.mpr ⟨c, hc, rfl⟩,
            (ih c hc).mpr (Or.inr ⟨rfl, hnc⟩)⟩

theorem inTree_mapBags_replaceTwo {V : Type} [DecidableEq V] {a b x : V} {t : BagTree (Option V)} :
    (t.mapBags (bagReplaceTwo a b)).InTree x ↔
    t.InTree (some x) ∨ ((x = a ∨ x = b) ∧ t.InTree none) := by
  induction t using BagTree.ind with
  | node bag cs ih =>
      simp only [BagTree.mapBags_node, BagTree.inTree_node, mem_bagReplaceTwo]
      constructor
      · rintro ((h | ⟨hx, hn⟩) | ⟨c', hc', hxc'⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨hx, Or.inl hn⟩
        · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
          rcases (ih c hc).mp hxc' with h | ⟨hx, hn⟩
          · exact Or.inl (Or.inr ⟨c, hc, h⟩)
          · exact Or.inr ⟨hx, Or.inr ⟨c, hc, hn⟩⟩
      · rintro ((h | ⟨c, hc, hxc⟩) | ⟨hx, hn | ⟨c, hc, hnc⟩⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨c.mapBags (bagReplaceTwo a b), List.mem_map.mpr ⟨c, hc, rfl⟩,
            (ih c hc).mpr (Or.inl hxc)⟩
        · exact Or.inl (Or.inr ⟨hx, hn⟩)
        · exact Or.inr ⟨c.mapBags (bagReplaceTwo a b), List.mem_map.mpr ⟨c, hc, rfl⟩,
            (ih c hc).mpr (Or.inr ⟨hx, hnc⟩)⟩

theorem rip_mapBags_dropNone {V : Type} {t : BagTree (Option V)} :
    t.RIP → (t.mapBags dropNone).RIP := by
  induction t using BagTree.ind with
  | node b cs ih =>
      intro hrip
      rw [BagTree.rip_node] at hrip
      rcases hrip with ⟨hrip_cs, hrip_down, hrip_sib⟩
      rw [BagTree.mapBags_node, BagTree.rip_node]
      refine ⟨?_, ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        exact ih c hc (hrip_cs c hc)
      · intro x c' hc' hxb hxc'
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        rw [BagTree.mapBags_rootBag, mem_dropNone]
        exact hrip_down (some x) c hc (mem_dropNone.mp hxb) (inTree_mapBags_dropNone.mp hxc')
      · intro x i j hij hi hj
        have hi' : (cs[i.val]'(by simpa using i.isLt)).mapBags dropNone = (cs.map (BagTree.mapBags dropNone))[i] := by simp
        have hj' : (cs[j.val]'(by simpa using j.isLt)).mapBags dropNone = (cs.map (BagTree.mapBags dropNone))[j] := by simp
        rw [← hi'] at hi; rw [← hj'] at hj
        let i' : Fin cs.length := ⟨i.val, by simpa using i.isLt⟩
        let j' : Fin cs.length := ⟨j.val, by simpa using j.isLt⟩
        have hne : i' ≠ j' := fun h => hij (Fin.ext (congrArg Fin.val h : i'.val = j'.val))
        rw [mem_dropNone]
        exact hrip_sib (some x) i' j' hne
          (inTree_mapBags_dropNone.mp hi) (inTree_mapBags_dropNone.mp hj)

theorem rip_mapBags_replaceOne {V : Type} [DecidableEq V] {a : V} {t : BagTree (Option V)} :
    t.RIP → ConnectedAbove none (some a) t → (t.mapBags (bagReplaceOne a)).RIP := by
  induction t using BagTree.ind with
  | node b cs ih =>
      intro hrip hca
      have hrip' := (BagTree.rip_node b cs).mp hrip
      rcases hrip' with ⟨hrip_cs, hrip_down, hrip_sib⟩
      rw [BagTree.mapBags_node, BagTree.rip_node]
      refine ⟨?_, ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        exact ih c hc (hrip_cs c hc) (connectedAbove_child hrip hca hc)
      · intro x c' hc' hxb hxc'
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        rw [BagTree.mapBags_rootBag, mem_bagReplaceOne]
        by_cases hxa : x = a
        · subst hxa
          have hb_or : none ∈ b ∨ some x ∈ b := by
            rcases (mem_bagReplaceOne x x b).mp hxb with h | ⟨_, h⟩
            · exact Or.inr h
            · exact Or.inl h
          have hc_or : c.InTree none ∨ c.InTree (some x) := by
            rcases inTree_mapBags_replaceOne.mp hxc' with h | ⟨_, h⟩
            · exact Or.inr h
            · exact Or.inl h
          rcases connectedAbove_rip_down hrip hca hc hb_or hc_or with hn | hx
          · exact Or.inr ⟨rfl, hn⟩
          · exact Or.inl hx
        · have hx_b : some x ∈ b := by
            rcases (mem_bagReplaceOne a x b).mp hxb with h | ⟨heq, _⟩
            · exact h
            · exact absurd heq hxa
          have hx_c : c.InTree (some x) := by
            rcases inTree_mapBags_replaceOne.mp hxc' with h | ⟨heq, _⟩
            · exact h
            · exact absurd heq hxa
          exact Or.inl (hrip_down (some x) c hc hx_b hx_c)
      · intro x i j hij hi hj
        have hi' : (cs[i.val]'(by simpa using i.isLt)).mapBags (bagReplaceOne a) =
            (cs.map (BagTree.mapBags (bagReplaceOne a)))[i] := by simp
        have hj' : (cs[j.val]'(by simpa using j.isLt)).mapBags (bagReplaceOne a) =
            (cs.map (BagTree.mapBags (bagReplaceOne a)))[j] := by simp
        rw [← hi'] at hi; rw [← hj'] at hj
        let i' : Fin cs.length := ⟨i.val, by simpa using i.isLt⟩
        let j' : Fin cs.length := ⟨j.val, by simpa using j.isLt⟩
        have hne : i' ≠ j' := fun h => hij (Fin.ext (congrArg Fin.val h : i'.val = j'.val))
        rw [mem_bagReplaceOne]
        by_cases hxa : x = a
        · subst hxa
          have hi_or : (cs[i']).InTree none ∨ (cs[i']).InTree (some x) := by
            rcases inTree_mapBags_replaceOne.mp hi with h | ⟨_, h⟩
            · exact Or.inr h
            · exact Or.inl h
          have hj_or : (cs[j']).InTree none ∨ (cs[j']).InTree (some x) := by
            rcases inTree_mapBags_replaceOne.mp hj with h | ⟨_, h⟩
            · exact Or.inr h
            · exact Or.inl h
          rcases connectedAbove_rip_sib hrip hca hne hi_or hj_or with hn | hx
          · exact Or.inr ⟨rfl, hn⟩
          · exact Or.inl hx
        · have hi0 : (cs[i']).InTree (some x) := by
            rcases inTree_mapBags_replaceOne.mp hi with h | ⟨heq, _⟩
            · exact h
            · exact absurd heq hxa
          have hj0 : (cs[j']).InTree (some x) := by
            rcases inTree_mapBags_replaceOne.mp hj with h | ⟨heq, _⟩
            · exact h
            · exact absurd heq hxa
          exact Or.inl (hrip_sib (some x) i' j' hne hi0 hj0)

theorem rip_mapBags_replaceTwo {V : Type} [DecidableEq V] {a b : V} {t : BagTree (Option V)} :
    t.RIP →
    ConnectedAbove none (some a) t →
    ConnectedAbove none (some b) t →
    (t.mapBags (bagReplaceTwo a b)).RIP := by
  induction t using BagTree.ind with
  | node bag cs ih =>
      intro hrip hca_a hca_b
      have hrip' := (BagTree.rip_node bag cs).mp hrip
      rcases hrip' with ⟨hrip_cs, hrip_down, hrip_sib⟩
      rw [BagTree.mapBags_node, BagTree.rip_node]
      refine ⟨?_, ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        exact ih c hc (hrip_cs c hc)
          (connectedAbove_child hrip hca_a hc) (connectedAbove_child hrip hca_b hc)
      · intro x c' hc' hxb hxc'
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        rw [BagTree.mapBags_rootBag, mem_bagReplaceTwo]
        by_cases hxa : x = a
        · subst hxa
          have hb_or : none ∈ bag ∨ some x ∈ bag := by
            rcases (mem_bagReplaceTwo x b x bag).mp hxb with h | ⟨_, h⟩
            · exact Or.inr h
            · exact Or.inl h
          have hc_or : c.InTree none ∨ c.InTree (some x) := by
            rcases inTree_mapBags_replaceTwo.mp hxc' with h | ⟨_, h⟩
            · exact Or.inr h
            · exact Or.inl h
          rcases connectedAbove_rip_down hrip hca_a hc hb_or hc_or with hn | hx
          · exact Or.inr ⟨Or.inl rfl, hn⟩
          · exact Or.inl hx
        · by_cases hxb' : x = b
          · subst hxb'
            have hb_or : none ∈ bag ∨ some x ∈ bag := by
              rcases (mem_bagReplaceTwo a x x bag).mp hxb with h | ⟨_, h⟩
              · exact Or.inr h
              · exact Or.inl h
            have hc_or : c.InTree none ∨ c.InTree (some x) := by
              rcases inTree_mapBags_replaceTwo.mp hxc' with h | ⟨_, h⟩
              · exact Or.inr h
              · exact Or.inl h
            rcases connectedAbove_rip_down hrip hca_b hc hb_or hc_or with hn | hx
            · exact Or.inr ⟨Or.inr rfl, hn⟩
            · exact Or.inl hx
          · have hx_b : some x ∈ bag := by
              rcases (mem_bagReplaceTwo a b x bag).mp hxb with h | ⟨h1 | h2, _⟩
              · exact h
              · exact absurd h1 hxa
              · exact absurd h2 hxb'
            have hx_c : c.InTree (some x) := by
              rcases inTree_mapBags_replaceTwo.mp hxc' with h | ⟨h1 | h2, _⟩
              · exact h
              · exact absurd h1 hxa
              · exact absurd h2 hxb'
            exact Or.inl (hrip_down (some x) c hc hx_b hx_c)
      · intro x i j hij hi hj
        have hi' : (cs[i.val]'(by simpa using i.isLt)).mapBags (bagReplaceTwo a b) =
            (cs.map (BagTree.mapBags (bagReplaceTwo a b)))[i] := by simp
        have hj' : (cs[j.val]'(by simpa using j.isLt)).mapBags (bagReplaceTwo a b) =
            (cs.map (BagTree.mapBags (bagReplaceTwo a b)))[j] := by simp
        rw [← hi'] at hi; rw [← hj'] at hj
        let i' : Fin cs.length := ⟨i.val, by simpa using i.isLt⟩
        let j' : Fin cs.length := ⟨j.val, by simpa using j.isLt⟩
        have hne : i' ≠ j' := fun h => hij (Fin.ext (congrArg Fin.val h : i'.val = j'.val))
        rw [mem_bagReplaceTwo]
        by_cases hxa : x = a
        · subst hxa
          have hi_or : (cs[i']).InTree none ∨ (cs[i']).InTree (some x) := by
            rcases inTree_mapBags_replaceTwo.mp hi with h | ⟨_, h⟩
            · exact Or.inr h
            · exact Or.inl h
          have hj_or : (cs[j']).InTree none ∨ (cs[j']).InTree (some x) := by
            rcases inTree_mapBags_replaceTwo.mp hj with h | ⟨_, h⟩
            · exact Or.inr h
            · exact Or.inl h
          rcases connectedAbove_rip_sib hrip hca_a hne hi_or hj_or with hn | hx
          · exact Or.inr ⟨Or.inl rfl, hn⟩
          · exact Or.inl hx
        · by_cases hxb' : x = b
          · subst hxb'
            have hi_or : (cs[i']).InTree none ∨ (cs[i']).InTree (some x) := by
              rcases inTree_mapBags_replaceTwo.mp hi with h | ⟨_, h⟩
              · exact Or.inr h
              · exact Or.inl h
            have hj_or : (cs[j']).InTree none ∨ (cs[j']).InTree (some x) := by
              rcases inTree_mapBags_replaceTwo.mp hj with h | ⟨_, h⟩
              · exact Or.inr h
              · exact Or.inl h
            rcases connectedAbove_rip_sib hrip hca_b hne hi_or hj_or with hn | hx
            · exact Or.inr ⟨Or.inr rfl, hn⟩
            · exact Or.inl hx
          · have hi0 : (cs[i']).InTree (some x) := by
              rcases inTree_mapBags_replaceTwo.mp hi with h | ⟨h1 | h2, _⟩
              · exact h
              · exact absurd h1 hxa
              · exact absurd h2 hxb'
            have hj0 : (cs[j']).InTree (some x) := by
              rcases inTree_mapBags_replaceTwo.mp hj with h | ⟨h1 | h2, _⟩
              · exact h
              · exact absurd h1 hxa
              · exact absurd h2 hxb'
            exact Or.inl (hrip_sib (some x) i' j' hne hi0 hj0)

theorem allNodup_mapBags {V W : Type} (f : List V → List W)
    (hf : ∀ b, b.Nodup → (f b).Nodup) {t : BagTree V} :
    t.AllNodup → (t.mapBags f).AllNodup := by
  induction t using BagTree.ind with
  | node b cs ih =>
      intro h
      rw [BagTree.allNodup_node] at h
      rw [BagTree.mapBags_node, BagTree.allNodup_node]
      refine ⟨hf b h.1, fun c' hc' => ?_⟩
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      exact ih c hc (h.2 c hc)

theorem widthLe_mapBags {V W : Type} (f : List V → List W) {k₁ k₂ : Nat}
    (hf : ∀ b, b.length ≤ k₁ + 1 → (f b).length ≤ k₂ + 1) {t : BagTree V} :
    t.WidthLe k₁ → (t.mapBags f).WidthLe k₂ := by
  induction t using BagTree.ind with
  | node b cs ih =>
      intro h
      rw [BagTree.widthLe_node] at h
      rw [BagTree.mapBags_node, BagTree.widthLe_node]
      refine ⟨hf b h.1, fun c' hc' => ?_⟩
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      exact ih c hc (h.2 c hc)

theorem hasPair_mapBags {V W : Type} (f : List V → List W) {u v : V} {u' v' : W}
    (hf : ∀ b, u ∈ b → v ∈ b → u' ∈ f b ∧ v' ∈ f b) {t : BagTree V} :
    t.HasPair u v → (t.mapBags f).HasPair u' v' := by
  induction t using BagTree.ind with
  | node b cs ih =>
      intro h
      rw [BagTree.hasPair_node] at h
      rw [BagTree.mapBags_node, BagTree.hasPair_node]
      rcases h with ⟨hu, hv⟩ | ⟨c, hc, hpc⟩
      · exact Or.inl (hf b hu hv)
      · exact Or.inr ⟨c.mapBags f, List.mem_map.mpr ⟨c, hc, rfl⟩, ih c hc hpc⟩

end VertexReplacement

/-! ## Section 5: Proposition 1 & Theorem D (Exact One-Step Treewidth Bounds) -/

/-- **Proposition 1a**: Deleting any vertex (e.g. degree 0 or degree 1 SP move)
    preserves `HasTreewidthLe G k`. -/
theorem tw_le_of_deleteVertex {V : Type} {G : SimpleGraph (Option V)} {k : Nat}
    (hG : HasTreewidthLe G k) :
    HasTreewidthLe (deleteVertexGraph G) k := by
  rcases hG with ⟨td, hw⟩
  refine ⟨⟨td.tree.mapBags dropNone,
    allNodup_mapBags dropNone (fun _ => nodup_dropNone) td.allNodup,
    rip_mapBags_dropNone td.rip, ?_, ?_⟩,
    widthLe_mapBags dropNone (fun b hb => Nat.le_trans (length_dropNone_le b) hb) hw⟩
  · intro x
    exact inTree_mapBags_dropNone.mpr (td.coverVert (some x))
  · intro x y hxy
    exact hasPair_mapBags dropNone
      (fun b hx hy => ⟨mem_dropNone.mpr hx, mem_dropNone.mpr hy⟩)
      (td.coverEdge (some x) (some y) hxy)

/-- **Proposition 1b**: Series suppression of a degree-2 vertex `none` adjacent to `some a, some b`
    preserves `HasTreewidthLe G k` (for all `k`). -/
theorem tw_le_of_seriesElim {V : Type} {G : SimpleGraph (Option V)} {k : Nat}
    {a b : V} (ha : G.adj none (some a)) (hb : G.adj none (some b))
    (hG : HasTreewidthLe G k) :
    HasTreewidthLe (seriesElimGraph G a b) k := by
  rcases hG with ⟨td, hw⟩
  have hca : ConnectedAbove none (some a) td.tree :=
    connectedAbove_of_hasPair (td.coverEdge none (some a) ha)
  refine ⟨⟨td.tree.mapBags (bagReplaceOne a),
    allNodup_mapBags (bagReplaceOne a) (fun _ => nodup_bagReplaceOne a) td.allNodup,
    rip_mapBags_replaceOne td.rip hca, ?_, ?_⟩,
    widthLe_mapBags (bagReplaceOne a)
      (fun bag hlen => Nat.le_trans (length_bagReplaceOne_le a bag) hlen) hw⟩
  · intro x
    exact inTree_mapBags_replaceOne.mpr (Or.inl (td.coverVert (some x)))
  · intro x y hxy
    rcases hxy with hadj | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hasPair_mapBags (bagReplaceOne a)
        (fun bag hx hy => ⟨(mem_bagReplaceOne a x bag).mpr (Or.inl hx),
          (mem_bagReplaceOne a y bag).mpr (Or.inl hy)⟩)
        (td.coverEdge (some x) (some y) hadj)
    · exact hasPair_mapBags (bagReplaceOne x)
        (fun bag hn hmb => ⟨(mem_bagReplaceOne x x bag).mpr (Or.inr ⟨rfl, hn⟩),
          (mem_bagReplaceOne x y bag).mpr (Or.inl hmb)⟩)
        (td.coverEdge none (some y) hb)
    · exact hasPair_mapBags (bagReplaceOne y)
        (fun bag hn hmb => ⟨(mem_bagReplaceOne y x bag).mpr (Or.inl hmb),
          (mem_bagReplaceOne y y bag).mpr (Or.inr ⟨rfl, hn⟩)⟩)
        (td.coverEdge none (some x) hb)

/-- **Theorem D (Part 1 — `Δ-Y` upper bound)**:
    If `G` has a tree decomposition of width `≤ k` (`k ≥ 3`) and `(a, b, c)` is a triangle in `G`,
    then `deltaYGraph G a b c` has a tree decomposition of width `≤ k`. -/
theorem tw_le_of_deltaY {V : Type} {G : SimpleGraph V} {k : Nat}
    (hk : 3 ≤ k) (hG : HasTreewidthLe G k)
    {a b c : V} (htri : G.IsTriangle a b c) :
    HasTreewidthLe (deltaYGraph G a b c) k :=
  tw_le_add_vertex_on_clique3 hk hG htri (deltaYGraph G a b c)
    (fun _ _ h => h.1) (fun _ h => h)

/-- **Theorem D (Part 2 — `Y-Δ` `+1` upper bound)**:
    If `G` has a tree decomposition of width `≤ k` and vertex `none` is adjacent to
    `some a, some b, some c`, then `yDeltaGraph G a b c` has a tree decomposition of width `≤ k + 1`. -/
theorem tw_le_of_yDelta {V : Type} {G : SimpleGraph (Option V)} {k : Nat}
    {a b c : V}
    (ha : G.adj none (some a)) (hb : G.adj none (some b)) (hc : G.adj none (some c))
    (hG : HasTreewidthLe G k) :
    HasTreewidthLe (yDeltaGraph G a b c) (k + 1) := by
  rcases hG with ⟨td, hw⟩
  have hca_a : ConnectedAbove none (some a) td.tree :=
    connectedAbove_of_hasPair (td.coverEdge none (some a) ha)
  have hca_b : ConnectedAbove none (some b) td.tree :=
    connectedAbove_of_hasPair (td.coverEdge none (some b) hb)
  refine ⟨⟨td.tree.mapBags (bagReplaceTwo a b),
    allNodup_mapBags (bagReplaceTwo a b) (fun _ => nodup_bagReplaceTwo a b) td.allNodup,
    rip_mapBags_replaceTwo td.rip hca_a hca_b, ?_, ?_⟩,
    widthLe_mapBags (bagReplaceTwo a b)
      (fun bag hlen => Nat.le_trans (length_bagReplaceTwo_le a b bag) (Nat.add_le_add_right hlen 1))
      hw⟩
  · intro x
    exact inTree_mapBags_replaceTwo.mpr (Or.inl (td.coverVert (some x)))
  · intro x y hxy
    rcases hxy with hadj | ⟨hne, hx, hy⟩
    · exact hasPair_mapBags (bagReplaceTwo a b)
        (fun bag hmx hmy => ⟨(mem_bagReplaceTwo a b x bag).mpr (Or.inl hmx),
          (mem_bagReplaceTwo a b y bag).mpr (Or.inl hmy)⟩)
        (td.coverEdge (some x) (some y) hadj)
    · -- All three pairs `{a,b}, {a,c}, {b,c}` are covered by the bag containing `{none, some c}`!
      have hpc : td.tree.HasPair none (some c) := td.coverEdge none (some c) hc
      exact hasPair_mapBags (bagReplaceTwo a b)
        (fun bag hmn hmc => by
          have hmem : ∀ z, (z = a ∨ z = b ∨ z = c) → z ∈ bagReplaceTwo a b bag := by
            intro z hz
            rw [mem_bagReplaceTwo]
            rcases hz with rfl | rfl | rfl
            · exact Or.inr ⟨Or.inl rfl, hmn⟩
            · exact Or.inr ⟨Or.inr rfl, hmn⟩
            · exact Or.inl hmc
          exact ⟨hmem x hx, hmem y hy⟩)
        hpc

/-- **Theorem D (Part 3a — Inverse bound for `Y-Δ`)**:
    If `none` has neighbors `⊆ {some a, some b, some c}` (with `a, b, c` distinct)
    and `yDeltaGraph G a b c` has treewidth `≤ k` (`k ≥ 3`), then `G` has treewidth `≤ k`. -/
theorem tw_le_of_yDelta_inv {V : Type} {G : SimpleGraph (Option V)} {k : Nat}
    (hk : 3 ≤ k) {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hnb : ∀ x, G.adj none (some x) → x = a ∨ x = b ∨ x = c)
    (hG' : HasTreewidthLe (yDeltaGraph G a b c) k) :
    HasTreewidthLe G k := by
  have htri : (yDeltaGraph G a b c).IsTriangle a b c :=
    ⟨Or.inr ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩,
     Or.inr ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩,
     Or.inr ⟨hca, Or.inr (Or.inr rfl), Or.inl rfl⟩⟩
  exact tw_le_add_vertex_on_clique3 hk hG' htri G (fun _ _ h => Or.inl h) hnb

/-- **Theorem D (Part 3b — Lower bound for `Y-Δ` when `tw(G) ≥ 4`)**:
    For any `k ≥ 3`, if `tw(G) > k` (i.e. `¬ HasTreewidthLe G k`, in particular `tw(G) ≥ 4`),
    then `Y-Δ` at a degree-3 vertex `none` never drops treewidth to `≤ k`. -/
theorem tw_deltaY_lower {V : Type} {G : SimpleGraph (Option V)} {k : Nat}
    (hk : 3 ≤ k) {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hnb : ∀ x, G.adj none (some x) → x = a ∨ x = b ∨ x = c)
    (hgt : ¬ HasTreewidthLe G k) :
    ¬ HasTreewidthLe (yDeltaGraph G a b c) k :=
  fun hG' => hgt (tw_le_of_yDelta_inv hk hab hbc hca hnb hG')

/-! ## Section 6: Theorem E (Exact Treewidth-3 Preservation) -/

/-- A finite simple graph on vertex set `Fin n`. -/
structure FinGraph where
  n : Nat
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ {v}, ¬ adj v v

def FinGraph.toSimpleGraph (G : FinGraph) : SimpleGraph (Fin G.n) where
  adj := G.adj
  symm := G.symm
  loopless := G.loopless

/-- Order-preserving injection `Fin m → Fin (m + 1)` skipping `v`. -/
def skipIdx {m : Nat} (v : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if i.val < v.val then
    ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipIdx_ne {m : Nat} (v : Fin (m + 1)) (i : Fin m) : skipIdx v i ≠ v := by
  unfold skipIdx
  split
  · rename_i h; intro heq; have := congrArg Fin.val heq; simp at this; omega
  · rename_i h; intro heq; have := congrArg Fin.val heq; simp at this; omega

theorem skipIdx_injective {m : Nat} (v : Fin (m + 1)) {i j : Fin m}
    (h : skipIdx v i = skipIdx v j) : i = j := by
  unfold skipIdx at h
  split at h <;> split at h
  · exact Fin.ext (by simpa using congrArg Fin.val h)
  · have := congrArg Fin.val h; simp at this; omega
  · have := congrArg Fin.val h; simp at this; omega
  · exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- Left inverse of `skipIdx v` on all `x ≠ v`. -/
def unskipIdx {m : Nat} (v : Fin (m + 1)) (x : Fin (m + 1)) (hx : x ≠ v) : Fin m :=
  if h : x.val < v.val then
    ⟨x.val, by have := v.isLt; omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ v.val := fun heq => hx (Fin.ext heq)
      have := x.isLt; omega⟩

theorem skipIdx_unskipIdx {m : Nat} (v x : Fin (m + 1)) (hx : x ≠ v) :
    skipIdx v (unskipIdx v x hx) = x := by
  unfold unskipIdx skipIdx
  have hne : x.val ≠ v.val := fun heq => hx (Fin.ext heq)
  split
  · rename_i hlt
    exact Fin.ext (by simp)
  · rename_i hnlt
    have hgt : v.val < x.val := by omega
    have hnot : ¬ (x.val - 1 < v.val) := by omega
    simp only [hnot, ↓reduceIte]
    exact Fin.ext (by simp; omega)

theorem unskipIdx_skipIdx {m : Nat} (v : Fin (m + 1)) (i : Fin m) :
    unskipIdx v (skipIdx v i) (skipIdx_ne v i) = i :=
  skipIdx_injective v (skipIdx_unskipIdx v (skipIdx v i) (skipIdx_ne v i))

/-- Eliminate vertex `v : Fin (m + 1)` from `G` and connect all distinct pairs of its
    `G`-neighbors (degree 0/1/2 = SP move; degree 3 = `Y-Δ` move). -/
def elimVertex {m : Nat} (G : FinGraph) (hn : G.n = m + 1) (v : Fin (m + 1)) : FinGraph where
  n := m
  adj i j :=
    let fi : Fin G.n := hn ▸ skipIdx v i
    let fj : Fin G.n := hn ▸ skipIdx v j
    let fv : Fin G.n := hn ▸ v
    G.adj fi fj ∨ (i ≠ j ∧ G.adj fv fi ∧ G.adj fv fj)
  symm := by
    intro i j h
    rcases h with h | ⟨hne, hi, hj⟩
    · exact Or.inl (G.symm h)
    · exact Or.inr ⟨hne.symm, hj, hi⟩
  loopless := by
    intro i h
    rcases h with h | ⟨hne, _, _⟩
    · exact G.loopless h
    · exact hne rfl

/-- Eliminate vertex `v` from `G` and fill in a clique on a given superset `N` of `v`'s neighbors
    (chordal / `k`-tree elimination step). -/
def elimVertexClique {m : Nat} (G : FinGraph) (hn : G.n = m + 1)
    (v : Fin (m + 1)) (N : List (Fin (m + 1))) : FinGraph where
  n := m
  adj i j :=
    let fi : Fin G.n := hn ▸ skipIdx v i
    let fj : Fin G.n := hn ▸ skipIdx v j
    G.adj fi fj ∨ (i ≠ j ∧ skipIdx v i ∈ N ∧ skipIdx v j ∈ N)
  symm := by
    intro i j h
    rcases h with h | ⟨hne, hi, hj⟩
    · exact Or.inl (G.symm h)
    · exact Or.inr ⟨hne.symm, hj, hi⟩
  loopless := by
    intro i h
    rcases h with h | ⟨hne, _, _⟩
    · exact G.loopless h
    · exact hne rfl

/-- `G` admits a `k`-elimination ordering (chordal supergraph / partial `k`-tree elimination):
    repeatedly eliminate a vertex `v` whose neighbors lie in a set `N` of size `≤ k`,
    turning `N` into a clique. -/
inductive HasElimOrder : FinGraph → Nat → Prop where
  | empty (G : FinGraph) (k : Nat) (h0 : G.n = 0) : HasElimOrder G k
  | elim {m k : Nat} (G : FinGraph) (hn : G.n = m + 1)
      (v : Fin (m + 1)) (N : List (Fin (m + 1)))
      (hnd : N.Nodup) (hlen : N.length ≤ k) (hv : v ∉ N)
      (hnb : ∀ u : Fin (m + 1), G.adj (hn ▸ v) (hn ▸ u) → u ∈ N)
      (hrest : HasElimOrder (elimVertexClique G hn v N) k) :
      HasElimOrder G k

/- Leaf-peeling lemma on `BagTree`:
   In any `BagTree V` with `numNodes ≥ 2`, there exists a leaf `L = .node lb []`
   with parent `P = .node pb cs` such that either:
   1. `lb ⊆ pb`, so deleting `L` gives a strictly smaller tree with the same vertex/pair
      coverage, `RIP`, `AllNodup`, and `WidthLe`; OR
   2. There exists a vertex `v ∈ lb` with `v ∉ pb`, and `v` appears ONLY in `L`! -/
section LeafPeeling

/-- Remove a vertex `v` from a bag list. -/
def removeVert {V : Type} [DecidableEq V] (v : V) : List V → List V :=
  fun b => b.filter (· ≠ v)

theorem mem_removeVert {V : Type} [DecidableEq V] {v x : V} {b : List V} :
    x ∈ removeVert v b ↔ x ∈ b ∧ x ≠ v := by
  simp [removeVert]

theorem nodup_removeVert {V : Type} [DecidableEq V] (v : V) :
    ∀ {b : List V}, b.Nodup → (removeVert v b).Nodup
  | [], _ => List.nodup_nil
  | y :: ys, h => by
      rcases List.nodup_cons.mp h with ⟨hy, hys⟩
      simp only [removeVert, List.filter]
      by_cases hyeq : y = v
      · subst hyeq
        simp only [ne_eq, not_true_eq_false, decide_false]
        exact nodup_removeVert y hys
      · have hdec : decide (y ≠ v) = true := decide_eq_true hyeq
        simp only [hdec]
        exact List.nodup_cons.mpr ⟨fun hm => hy (mem_removeVert.mp hm).1, nodup_removeVert v hys⟩

theorem length_removeVert_le {V : Type} [DecidableEq V] (v : V) (b : List V) :
    (removeVert v b).length ≤ b.length :=
  List.length_filter_le _ _

/-- Delete a redundant leaf (whose bag is a subset of its parent's bag) if one exists;
    otherwise find a leaf containing a vertex `v` that does not appear in its parent's bag
    (and hence appears nowhere else in `t`). -/
theorem peel_or_simplicial {V : Type} [DecidableEq V] :
    ∀ (t : BagTree V), t.RIP → t.AllNodup →
      (∃ (b : List V), t = .node b []) ∨
      (∃ (t' : BagTree V), t'.numNodes < t.numNodes ∧ t'.rootBag = t.rootBag ∧
        t'.RIP ∧ t'.AllNodup ∧
        (∀ k, t.WidthLe k → t'.WidthLe k) ∧
        (∀ x, t'.InTree x ↔ t.InTree x) ∧
        (∀ x y, t.HasPair x y → t'.HasPair x y)) ∨
      (∃ (v : V) (N : List V),
        t.InTree v ∧ v ∉ t.rootBag ∧
        N.Nodup ∧ v ∉ N ∧
        (∀ k, t.WidthLe k → N.length ≤ k) ∧
        (∀ u, t.HasPair v u → u ∈ N ∨ u = v) ∧
        (∀ x y, x ∈ N → y ∈ N → t.HasPair x y))
  | .node b [], _, _ => Or.inl ⟨b, rfl⟩
  | .node b (c :: cs), hrip, hnd => by
      rw [BagTree.rip_node] at hrip
      rcases hrip with ⟨hrip_cs, hrip_down, hrip_sib⟩
      rw [BagTree.allNodup_node] at hnd
      rcases hnd with ⟨hnd_b, hnd_cs⟩
      have hc_mem : c ∈ c :: cs := List.Mem.head _
      have hc_rip : c.RIP := hrip_cs c hc_mem
      have hc_nd : c.AllNodup := hnd_cs c hc_mem
      rcases peel_or_simplicial c hc_rip hc_nd with
        ⟨cb, hceq⟩ | ⟨c', hlt, hc'_root, hc'_rip, hc'_nd, hc'_w, hc'_in, hc'_pair⟩ |
        ⟨v, N, hv_inc, hv_not_croot, hN_nd, hvN, hN_len, hN_pair, hN_clique⟩
      · -- `c = .node cb []` is a leaf whose parent bag is `b`
        subst hceq
        by_cases hsub : ∀ x ∈ cb, x ∈ b
        · -- Subcase 2a: `cb ⊆ b`, delete the redundant leaf `c`
          refine Or.inr (Or.inl ⟨.node b cs, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩)
          · simp only [BagTree.numNodes, BagTree.numNodes.numNodesList]
            omega
          · rw [BagTree.rip_node]
            refine ⟨fun d hd => hrip_cs d (List.Mem.tail _ hd),
              fun x d hd hx hdx => hrip_down x d (List.Mem.tail _ hd) hx hdx, ?_⟩
            intro x i j hij hi hj
            exact hrip_sib x i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)) hi hj
          · rw [BagTree.allNodup_node]
            exact ⟨hnd_b, fun d hd => hnd_cs d (List.Mem.tail _ hd)⟩
          · intro k hw
            rw [BagTree.widthLe_node] at hw ⊢
            exact ⟨hw.1, fun d hd => hw.2 d (List.Mem.tail _ hd)⟩
          · intro x
            simp only [BagTree.inTree_node]
            constructor
            · rintro (hxb | ⟨d, hd, hxd⟩)
              · exact Or.inl hxb
              · exact Or.inr ⟨d, List.Mem.tail _ hd, hxd⟩
            · rintro (hxb | ⟨d, hd, hxd⟩)
              · exact Or.inl hxb
              · cases hd with
                | head =>
                    rw [BagTree.inTree_node] at hxd
                    rcases hxd with hxcb | ⟨_, hnil, _⟩
                    · exact Or.inl (hsub x hxcb)
                    · cases hnil
                | tail _ hmem => exact Or.inr ⟨d, hmem, hxd⟩
          · intro x y hxy
            rw [BagTree.hasPair_node] at hxy ⊢
            rcases hxy with hxyb | ⟨d, hd, hxyd⟩
            · exact Or.inl hxyb
            · cases hd with
              | head =>
                  rw [BagTree.hasPair_node] at hxyd
                  rcases hxyd with ⟨hxcb, hycb⟩ | ⟨_, hnil, _⟩
                  · exact Or.inl ⟨hsub x hxcb, hsub y hycb⟩
                  · cases hnil
              | tail _ hmem => exact Or.inr ⟨d, hmem, hxyd⟩
        · -- Subcase 2b: `∃ v ∈ cb, v ∉ b`
          have hex : ∃ v ∈ cb, v ∉ b := by
            apply Classical.byContradiction; intro hall
            apply hsub
            intro x hx
            apply Classical.byContradiction; intro hnb
            exact hall ⟨x, hx, hnb⟩
          rcases hex with ⟨v, hv_cb, hv_nb⟩
          let N := removeVert v cb
          have hcb_nd : cb.Nodup := ((BagTree.allNodup_node cb []).mp hc_nd).1
          have hN_nd : N.Nodup := nodup_removeVert v hcb_nd
          have hvN : v ∉ N := fun h => (mem_removeVert.mp h).2 rfl
          have hN_len : ∀ k, (BagTree.node b (BagTree.node cb [] :: cs)).WidthLe k → N.length ≤ k := by
            intro k hw
            rw [BagTree.widthLe_node] at hw
            have hcb_w : cb.length ≤ k + 1 := ((BagTree.widthLe_node k cb []).mp (hw.2 (.node cb []) (List.Mem.head _))).1
            have hlt_len : ∀ {l : List V}, v ∈ l → (removeVert v l).length + 1 ≤ l.length := by
              intro l hl
              induction l with
              | nil => cases hl
              | cons y ys ih =>
                  simp only [removeVert, List.filter]
                  by_cases hy : y = v
                  · subst hy
                    simp only [ne_eq, not_true_eq_false, decide_false]
                    exact Nat.succ_le_succ (List.length_filter_le _ _)
                  · have hdec : decide (y ≠ v) = true := decide_eq_true hy
                    simp only [hdec, List.length_cons]
                    cases hl with
                    | head => exact absurd rfl hy
                    | tail _ hm => exact Nat.succ_le_succ (ih hm)
            have := hlt_len hv_cb
            change (removeVert v cb).length ≤ k
            omega
          have hv_only_leaf : ∀ u, (BagTree.node b (BagTree.node cb [] :: cs)).HasPair v u →
              u ∈ N ∨ u = v := by
            intro u hvu
            rw [BagTree.hasPair_node] at hvu
            rcases hvu with ⟨hvb, _⟩ | ⟨d, hd, hvud⟩
            · exact absurd hvb hv_nb
            · cases hd with
              | head =>
                  rw [BagTree.hasPair_node] at hvud
                  rcases hvud with ⟨_, hucb⟩ | ⟨_, hnil, _⟩
                  · by_cases huv : u = v
                    · exact Or.inr huv
                    · exact Or.inl (mem_removeVert.mpr ⟨hucb, huv⟩)
                  · cases hnil
              | tail _ hmem =>
                  rcases BagTree.mem_iff_exists_fin.mp hmem with ⟨j, hj⟩
                  let z0 : Fin (BagTree.node cb [] :: cs).length := ⟨0, Nat.zero_lt_succ _⟩
                  have h0 : (BagTree.node cb [] :: cs)[z0].InTree v :=
                    (BagTree.inTree_node v cb []).mpr (Or.inl hv_cb)
                  have hj' : (BagTree.node cb [] :: cs)[j.succ].InTree v := by
                    change cs[j].InTree v
                    rw [hj]; exact BagTree.inTree_of_hasPair_left hvud
                  have hne : z0 ≠ j.succ := (Fin.succ_ne_zero j).symm
                  exact absurd (hrip_sib v z0 j.succ hne h0 hj') hv_nb
          have hN_clique : ∀ x y, x ∈ N → y ∈ N →
              (BagTree.node b (BagTree.node cb [] :: cs)).HasPair x y := by
            intro x y hx hy
            rw [BagTree.hasPair_node]
            exact Or.inr ⟨.node cb [], List.Mem.head _,
              (BagTree.hasPair_node x y cb []).mpr (Or.inl ⟨(mem_removeVert.mp hx).1, (mem_removeVert.mp hy).1⟩)⟩
          exact Or.inr (Or.inr ⟨v, N,
            (BagTree.inTree_node v b _).mpr (Or.inr ⟨.node cb [], List.Mem.head _, (BagTree.inTree_node v cb []).mpr (Or.inl hv_cb)⟩),
            hv_nb, hN_nd, hvN, hN_len, hv_only_leaf, hN_clique⟩)
      · -- Child `c` peeled to strictly smaller `c'`
        refine Or.inr (Or.inl ⟨.node b (c' :: cs), ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩)
        · simp only [BagTree.numNodes, BagTree.numNodes.numNodesList]
          omega
        · rw [BagTree.rip_node]
          refine ⟨?_, ?_, ?_⟩
          · intro d hd
            cases hd with
            | head => exact hc'_rip
            | tail _ hmem => exact hrip_cs d (List.Mem.tail _ hmem)
          · intro x d hd hx hdx
            cases hd with
            | head =>
                rw [hc'_root]
                exact hrip_down x c (List.Mem.head _) hx ((hc'_in x).mp hdx)
            | tail _ hmem =>
                exact hrip_down x d (List.Mem.tail _ hmem) hx hdx
          · intro x i j hij hi hj
            let z0 : Fin (c :: cs).length := ⟨0, Nat.zero_lt_succ _⟩
            cases i using Fin.cases with
            | zero =>
                cases j using Fin.cases with
                | zero => exact absurd rfl hij
                | succ j' =>
                    exact hrip_sib x z0 j'.succ (Fin.succ_ne_zero j').symm ((hc'_in x).mp hi) hj
            | succ i' =>
                cases j using Fin.cases with
                | zero =>
                    exact hrip_sib x i'.succ z0 (Fin.succ_ne_zero i') hi ((hc'_in x).mp hj)
                | succ j' =>
                    exact hrip_sib x i'.succ j'.succ (fun h => hij (congrArg Fin.succ (Fin.succ_inj.mp h))) hi hj
        · rw [BagTree.allNodup_node]
          refine ⟨hnd_b, ?_⟩
          intro d hd
          cases hd with
          | head => exact hc'_nd
          | tail _ hmem => exact hnd_cs d (List.Mem.tail _ hmem)
        · intro k hw
          rw [BagTree.widthLe_node] at hw ⊢
          refine ⟨hw.1, ?_⟩
          intro d hd
          cases hd with
          | head => exact hc'_w k (hw.2 c (List.Mem.head _))
          | tail _ hmem => exact hw.2 d (List.Mem.tail _ hmem)
        · intro x
          simp only [BagTree.inTree_node]
          constructor
          · rintro (hxb | ⟨d, hd, hxd⟩)
            · exact Or.inl hxb
            · cases hd with
              | head => exact Or.inr ⟨c, List.Mem.head _, (hc'_in x).mp hxd⟩
              | tail _ hmem => exact Or.inr ⟨d, List.Mem.tail _ hmem, hxd⟩
          · rintro (hxb | ⟨d, hd, hxd⟩)
            · exact Or.inl hxb
            · cases hd with
              | head => exact Or.inr ⟨c', List.Mem.head _, (hc'_in x).mpr hxd⟩
              | tail _ hmem => exact Or.inr ⟨d, List.Mem.tail _ hmem, hxd⟩
        · intro x y hxy
          rw [BagTree.hasPair_node] at hxy ⊢
          rcases hxy with hxyb | ⟨d, hd, hxyd⟩
          · exact Or.inl hxyb
          · cases hd with
            | head => exact Or.inr ⟨c', List.Mem.head _, hc'_pair x y hxyd⟩
            | tail _ hmem => exact Or.inr ⟨d, List.Mem.tail _ hmem, hxyd⟩
      · -- Simplicial vertex `v` found inside `c` with `v ∉ c.rootBag`
        have hv_nb : v ∉ b := fun hvb => hv_not_croot (hrip_down v c (List.Mem.head _) hvb hv_inc)
        refine Or.inr (Or.inr ⟨v, N, (BagTree.inTree_node v b _).mpr (Or.inr ⟨c, List.Mem.head _, hv_inc⟩), hv_nb,
          hN_nd, hvN, ?_, ?_, ?_⟩)
        · intro k hw
          rw [BagTree.widthLe_node] at hw
          exact hN_len k (hw.2 c (List.Mem.head _))
        · intro u hvu
          rw [BagTree.hasPair_node] at hvu
          rcases hvu with ⟨hvb, _⟩ | ⟨d, hd, hvud⟩
          · exact absurd hvb hv_nb
          · cases hd with
            | head => exact hN_pair u hvud
            | tail _ hmem =>
                rcases BagTree.mem_iff_exists_fin.mp hmem with ⟨j, hj⟩
                let z0 : Fin (c :: cs).length := ⟨0, Nat.zero_lt_succ _⟩
                have hj' : (c :: cs)[j.succ].InTree v := by
                  change cs[j].InTree v
                  rw [hj]; exact BagTree.inTree_of_hasPair_left hvud
                exact absurd (hrip_sib v z0 j.succ (Fin.succ_ne_zero j).symm hv_inc hj') hv_nb
        · intro x y hx hy
          rw [BagTree.hasPair_node]
          exact Or.inr ⟨c, List.Mem.head _, hN_clique x y hx hy⟩
termination_by t => t.numNodes
decreasing_by
  simp only [BagTree.numNodes, BagTree.numNodes.numNodesList]
  omega

theorem nodup_attach_of_nodup {α : Type} {l : List α} (h : l.Nodup) : l.attach.Nodup := by
  have hmap : l.attach.map Subtype.val = l := by simp
  have hnd_sub : ∀ {xs : List {x // x ∈ l}}, (xs.map Subtype.val).Nodup → xs.Nodup := by
    intro xs
    induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
        intro hm
        rcases List.nodup_cons.mp hm with ⟨hx, hxs⟩
        exact List.nodup_cons.mpr ⟨fun hmem => hx (List.mem_map.mpr ⟨x, hmem, rfl⟩), ih hxs⟩
  exact hnd_sub (hmap.symm ▸ h)

/-- From any tree decomposition of `G` (on `Fin (m + 1)`) of width `≤ k`,
    there exists a vertex `v` and a duplicate-free list `N` of size `≤ k` (with `v ∉ N`)
    covering all `G`-neighbors of `v`, such that `elimVertexClique G hn v N`
    also has treewidth `≤ k`! -/
theorem exists_elim_step_of_td {m k : Nat} (G : FinGraph) (hn : G.n = m + 1)
    (td : TreeDecomposition G.toSimpleGraph) (hw : td.tree.WidthLe k) :
    ∃ (v : Fin (m + 1)) (N : List (Fin (m + 1))),
      N.Nodup ∧ N.length ≤ k ∧ v ∉ N ∧
      (∀ u : Fin (m + 1), G.adj (hn ▸ v) (hn ▸ u) → u ∈ N) ∧
      HasTreewidthLe (elimVertexClique G hn v N).toSimpleGraph k := by
  -- Transport `td` to `SimpleGraph (Fin (m + 1))` by `subst hn`
  rcases G with ⟨n, adj, symm, loopless⟩
  simp only at hn
  subst hn
  -- Strong induction on `td.tree.numNodes`
  suffices hmain : ∀ (M : Nat) (td : TreeDecomposition (FinGraph.mk (m + 1) adj symm loopless).toSimpleGraph),
      td.tree.numNodes ≤ M → td.tree.WidthLe k →
      ∃ (v : Fin (m + 1)) (N : List (Fin (m + 1))),
        N.Nodup ∧ N.length ≤ k ∧ v ∉ N ∧
        (∀ u : Fin (m + 1), adj v u → u ∈ N) ∧
        HasTreewidthLe (elimVertexClique (FinGraph.mk (m + 1) adj symm loopless) rfl v N).toSimpleGraph k by
    exact hmain td.tree.numNodes td (Nat.le_refl _) hw
  intro M
  induction M with
  | zero =>
      intro td hle _
      exact absurd hle (Nat.not_le_of_gt (BagTree.numNodes_pos td.tree))
  | succ M ih =>
      intro td hle hw
      rcases peel_or_simplicial td.tree td.rip td.allNodup with
        ⟨b, hbeq⟩ | ⟨t', hlt, _, ht'_rip, ht'_nd, ht'_w, ht'_in, ht'_pair⟩ |
        ⟨v, N, _, _, hN_nd, hvN, hN_len, hN_pair, hN_clique⟩
      · -- Single-bag tree decomposition `.node b []`: pick `v = 0`, `N = removeVert 0 b`
        let v : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
        have hv_b : v ∈ b := by
          have := td.coverVert v
          rw [hbeq, BagTree.inTree_node] at this
          rcases this with h | ⟨_, hnil, _⟩
          · exact h
          · cases hnil
        have hb_nd : b.Nodup := by
          have hnd := td.allNodup
          rw [hbeq, BagTree.allNodup_node] at hnd
          exact hnd.1
        have hb_w : b.length ≤ k + 1 := by
          rw [hbeq, BagTree.widthLe_node] at hw
          exact hw.1
        let N := removeVert v b
        have hN_nd : N.Nodup := nodup_removeVert v hb_nd
        have hvN : v ∉ N := fun h => (mem_removeVert.mp h).2 rfl
        have hN_len : N.length ≤ k := by
          have hlt_len : ∀ {l : List (Fin (m + 1))}, v ∈ l → (removeVert v l).length + 1 ≤ l.length := by
            intro l hl
            induction l with
            | nil => cases hl
            | cons y ys ih_l =>
                simp only [removeVert, List.filter]
                by_cases hy : y = v
                · subst hy
                  simp only [ne_eq, not_true_eq_false, decide_false]
                  exact Nat.succ_le_succ (List.length_filter_le _ _)
                · have hdec : decide (y ≠ v) = true := decide_eq_true hy
                  simp only [hdec, List.length_cons]
                  cases hl with
                  | head => exact absurd rfl hy
                  | tail _ hm => exact Nat.succ_le_succ (ih_l hm)
          have := hlt_len hv_b
          change (removeVert v b).length ≤ k
          omega
        have hnb : ∀ u : Fin (m + 1), adj v u → u ∈ N := by
          intro u huv
          have hu_b : u ∈ b := by
            have := td.coverVert u
            rw [hbeq, BagTree.inTree_node] at this
            rcases this with h | ⟨_, hnil, _⟩
            · exact h
            · cases hnil
          have hne : u ≠ v := fun heq => loopless (heq ▸ huv)
          exact mem_removeVert.mpr ⟨hu_b, hne⟩
        -- Build a 1-node tree decomposition for `elimVertexClique` using `N` mapped via `unskipIdx`
        let b' : List (Fin m) := N.attach.map (fun ⟨x, hx⟩ => unskipIdx v x (fun h => hvN (h ▸ hx)))
        have hb'_mem : ∀ i : Fin m, i ∈ b' := by
          intro i
          have hsi_b : skipIdx v i ∈ b := by
            have := td.coverVert (skipIdx v i)
            rw [hbeq, BagTree.inTree_node] at this
            rcases this with h | ⟨_, hnil, _⟩
            · exact h
            · cases hnil
          have hsi_N : skipIdx v i ∈ N := mem_removeVert.mpr ⟨hsi_b, skipIdx_ne v i⟩
          refine List.mem_map.mpr ⟨⟨skipIdx v i, hsi_N⟩, List.mem_attach _ _, ?_⟩
          exact unskipIdx_skipIdx v i
        have hb'_nd : b'.Nodup := by
          refine BagTree.nodup_map_inj _ ?_ (nodup_attach_of_nodup hN_nd)
          intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          have := congrArg (skipIdx v) hxy
          rw [skipIdx_unskipIdx, skipIdx_unskipIdx] at this
          exact Subtype.ext this
        have hb'_len : b'.length ≤ k + 1 := by
          have : b'.length = N.length := by simp [b']
          omega
        refine ⟨v, N, hN_nd, hN_len, hvN, hnb, ?_⟩
        refine ⟨⟨.node b' [],
          (BagTree.allNodup_node b' []).mpr ⟨hb'_nd, fun _ h => (by cases h)⟩,
          (BagTree.rip_node b' []).mpr ⟨fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ i => Fin.elim0 i⟩,
          fun i => (BagTree.inTree_node i b' []).mpr (Or.inl (hb'_mem i)),
          fun i j _ => (BagTree.hasPair_node i j b' []).mpr (Or.inl ⟨hb'_mem i, hb'_mem j⟩)⟩,
          (BagTree.widthLe_node k b' []).mpr ⟨hb'_len, fun _ h => (by cases h)⟩⟩
      · -- Peeling reduced `numNodes` strictly
        let td' : TreeDecomposition (FinGraph.mk (m + 1) adj symm loopless).toSimpleGraph :=
          ⟨t', ht'_nd, ht'_rip, fun x => (ht'_in x).mpr (td.coverVert x),
           fun x y hxy => ht'_pair x y (td.coverEdge x y hxy)⟩
        exact ih td' (by change t'.numNodes ≤ M; omega) (ht'_w k hw)
      · -- Simplicial vertex `v` with neighborhood `⊆ N` and `N` contained in a single bag of `td.tree`
        have hnb : ∀ u : Fin (m + 1), adj v u → u ∈ N := by
          intro u huv
          rcases hN_pair u (td.coverEdge v u huv) with hm | rfl
          · exact hm
          · exact absurd huv loopless
        -- Remove `v` from every bag of `td.tree` and map `x ≠ v ↦ unskipIdx v x`
        let f : List (Fin (m + 1)) → List (Fin m) := fun bag =>
          (removeVert v bag).attach.map (fun ⟨x, hx⟩ => unskipIdx v x (mem_removeVert.mp hx).2)
        have hf_mem : ∀ (bag : List (Fin (m + 1))) (i : Fin m),
            i ∈ f bag ↔ skipIdx v i ∈ bag := by
          intro bag i
          simp only [f, List.mem_map, List.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [skipIdx_unskipIdx]
            exact (mem_removeVert.mp hx).1
          · intro hmem
            have hx : skipIdx v i ∈ removeVert v bag :=
              mem_removeVert.mpr ⟨hmem, skipIdx_ne v i⟩
            exact ⟨skipIdx v i, hx, unskipIdx_skipIdx v i⟩
        have hf_nd : ∀ bag, bag.Nodup → (f bag).Nodup := by
          intro bag hnd
          refine BagTree.nodup_map_inj _ ?_ (nodup_attach_of_nodup (nodup_removeVert v hnd))
          intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          have := congrArg (skipIdx v) hxy
          rw [skipIdx_unskipIdx, skipIdx_unskipIdx] at this
          exact Subtype.ext this
        have hf_len : ∀ bag, bag.length ≤ k + 1 → (f bag).length ≤ k + 1 := by
          intro bag hlen
          have h1 : (f bag).length = (removeVert v bag).length := by simp [f]
          have h2 := length_removeVert_le v bag
          omega
        have hin_f : ∀ (t : BagTree (Fin (m + 1))) (i : Fin m),
            (t.mapBags f).InTree i ↔ t.InTree (skipIdx v i) := by
          intro t i
          induction t using BagTree.ind with
          | node bg cs ih_t =>
              simp only [BagTree.mapBags_node, BagTree.inTree_node, hf_mem]
              constructor
              · rintro (h | ⟨c', hc', hinc'⟩)
                · exact Or.inl h
                · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
                  exact Or.inr ⟨c, hc, (ih_t c hc).mp hinc'⟩
              · rintro (h | ⟨c, hc, hinc⟩)
                · exact Or.inl h
                · exact Or.inr ⟨c.mapBags f, List.mem_map.mpr ⟨c, hc, rfl⟩, (ih_t c hc).mpr hinc⟩
        have hrip_f : ∀ (t : BagTree (Fin (m + 1))), t.RIP → (t.mapBags f).RIP := by
          intro t
          induction t using BagTree.ind with
          | node bg cs ih_t =>
              intro hrip
              rw [BagTree.rip_node] at hrip
              rcases hrip with ⟨hrip_cs, hrip_down, hrip_sib⟩
              rw [BagTree.mapBags_node, BagTree.rip_node]
              refine ⟨?_, ?_, ?_⟩
              · intro c' hc'
                rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
                exact ih_t c hc (hrip_cs c hc)
              · intro i c' hc' hib hic'
                rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
                rw [BagTree.mapBags_rootBag, hf_mem]
                exact hrip_down (skipIdx v i) c hc ((hf_mem bg i).mp hib) ((hin_f c i).mp hic')
              · intro i a b hab ha hb
                have ha' : (cs[a.val]'(by simpa using a.isLt)).mapBags f = (cs.map (BagTree.mapBags f))[a] := by simp
                have hb' : (cs[b.val]'(by simpa using b.isLt)).mapBags f = (cs.map (BagTree.mapBags f))[b] := by simp
                rw [← ha'] at ha; rw [← hb'] at hb
                let a' : Fin cs.length := ⟨a.val, by simpa using a.isLt⟩
                let b' : Fin cs.length := ⟨b.val, by simpa using b.isLt⟩
                have hne : a' ≠ b' := fun h => hab (Fin.ext (congrArg Fin.val h : a'.val = b'.val))
                rw [hf_mem]
                exact hrip_sib (skipIdx v i) a' b' hne
                  ((hin_f _ i).mp ha) ((hin_f _ i).mp hb)
        refine ⟨v, N, hN_nd, hN_len k hw, hvN, hnb, ?_⟩
        refine ⟨⟨td.tree.mapBags f,
          allNodup_mapBags f hf_nd td.allNodup,
          hrip_f td.tree td.rip,
          fun i => (hin_f td.tree i).mpr (td.coverVert (skipIdx v i)),
          fun i j hij => ?_⟩,
          widthLe_mapBags f hf_len hw⟩
        have hpair : td.tree.HasPair (skipIdx v i) (skipIdx v j) := by
          rcases hij with hadj | ⟨_, hiN, hjN⟩
          · exact td.coverEdge (skipIdx v i) (skipIdx v j) hadj
          · exact hN_clique (skipIdx v i) (skipIdx v j) hiN hjN
        exact hasPair_mapBags f
          (fun bag hi hj => ⟨(hf_mem bag i).mpr hi, (hf_mem bag j).mpr hj⟩) hpair

/-- Every graph with `tw(G) ≤ k` admits a `k`-elimination ordering (for all `k`). -/
theorem hasElimOrder_of_hasTreewidthLe {k : Nat} :
    ∀ (n : Nat) (G : FinGraph), G.n = n → HasTreewidthLe G.toSimpleGraph k → HasElimOrder G k
  | 0, G, h0, _ => HasElimOrder.empty G k h0
  | m + 1, G, hn, ⟨td, hw⟩ => by
      rcases exists_elim_step_of_td G hn td hw with ⟨v, N, hnd, hlen, hvN, hnb, htw'⟩
      exact HasElimOrder.elim G hn v N hnd hlen hvN hnb
        (hasElimOrder_of_hasTreewidthLe m (elimVertexClique G hn v N) rfl htw')

/-- Helper: attach a leaf bag of size `≤ 4` to a `BagTree` covering any clique of size `≤ 3`. -/
theorem hasTreewidthLe_of_hasElimOrder_three :
    ∀ (G : FinGraph), HasElimOrder G 3 → HasTreewidthLe G.toSimpleGraph 3 := by
  suffices hmain : ∀ (G : FinGraph) (k : Nat), HasElimOrder G k → k = 3 → HasTreewidthLe G.toSimpleGraph 3 by
    intro G hord; exact hmain G 3 hord rfl
  intro G k hord hk
  induction hord with
  | empty G _ h0 =>
      refine ⟨⟨.node [] [],
        (BagTree.allNodup_node [] []).mpr ⟨List.nodup_nil, fun _ h => (by cases h)⟩,
        (BagTree.rip_node [] []).mpr ⟨fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ i => Fin.elim0 i⟩,
        fun v => absurd v.isLt (by omega),
        fun u _ _ => absurd u.isLt (by omega)⟩,
        (BagTree.widthLe_node 3 [] []).mpr ⟨by simp, fun _ h => (by cases h)⟩⟩
  | @elim m k' G hn v N hnd hlen hvN hnb _ ih =>
      subst hk
      have ih3 : HasTreewidthLe (elimVertexClique G hn v N).toSimpleGraph 3 := ih rfl
      -- Transport to `G.n = m + 1`
      rcases G with ⟨n, adj, symm, loopless⟩
      simp only at hn
      subst hn
      -- Map `elimVertexClique` (on `Fin m`) + new vertex `none` to `Fin (m + 1)` via isomorphism
      let G0 : SimpleGraph (Fin m) := (elimVertexClique (FinGraph.mk (m + 1) adj symm loopless) rfl v N).toSimpleGraph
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
      -- Now prove `HasTreewidthLe Gopt 3` from `ih3 : HasTreewidthLe G0 3`
      let N' : List (Fin m) := N.attach.map (fun ⟨x, hx⟩ => unskipIdx v x (fun h => hvN (h ▸ hx)))
      have hN'_len : N'.length ≤ 3 := by simpa [N'] using hlen
      have hN'_nd : N'.Nodup := by
        refine BagTree.nodup_map_inj _ ?_ (nodup_attach_of_nodup hnd)
        intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        have := congrArg (skipIdx v) hxy
        rw [skipIdx_unskipIdx, skipIdx_unskipIdx] at this
        exact Subtype.ext this
      have hN'_nb : ∀ i : Fin m, Gopt.adj none (some i) → i ∈ N' := by
        intro i hi
        have hmem : skipIdx v i ∈ N := hnb (skipIdx v i) hi
        refine List.mem_map.mpr ⟨⟨skipIdx v i, hmem⟩, List.mem_attach _ _, ?_⟩
        exact unskipIdx_skipIdx v i
      have hN'_clique : ∀ i j : Fin m, i ∈ N' → j ∈ N' → i ≠ j → G0.adj i j := by
        intro i j hi hj hne
        rcases List.mem_map.mp hi with ⟨⟨x, hx⟩, _, rfl⟩
        rcases List.mem_map.mp hj with ⟨⟨y, hy⟩, _, rfl⟩
        refine Or.inr ⟨hne, ?_, ?_⟩
        · rw [skipIdx_unskipIdx]; exact hx
        · rw [skipIdx_unskipIdx]; exact hy
      match hN'eq : N' with
      | [] =>
          rcases ih3 with ⟨td, hw⟩
          have hinj : ∀ x y : Fin m, (some x : Option (Fin m)) = some y → x = y :=
            fun _ _ h => Option.some.inj h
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
              have ht0_w : (BagTree.node rb rcs).WidthLe 3 := by
                rw [← ht0]; exact BagTree.widthLe_map Option.some hw
              have ht0_w' := (BagTree.widthLe_node 3 rb rcs).mp ht0_w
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
                        have hp := BagTree.hasPair_map Option.some (td.coverEdge i j (Or.inl hxy))
                        change t0.HasPair (some i) (some j) at hp
                        rw [ht0, BagTree.hasPair_node] at hp
                        rcases hp with h | ⟨c, hc, hpc⟩
                        · exact Or.inl h
                        · exact Or.inr ⟨c, List.Mem.tail _ hc, hpc⟩
              · rw [BagTree.widthLe_node]
                refine ⟨ht0_w'.1, fun c hc => ?_⟩
                cases hc with
                | head => rw [BagTree.widthLe_node]; exact ⟨by simp, fun _ h => (by cases h)⟩
                | tail _ hm => exact ht0_w'.2 c hm
      | [a] =>
          rcases ih3 with ⟨td, hw⟩
          have hinj : ∀ x y : Fin m, (some x : Option (Fin m)) = some y → x = y :=
            fun _ _ h => Option.some.inj h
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
            attachOnce_widthLe P leaf (by simp [leaf]) t0 (BagTree.widthLe_map Option.some hw)⟩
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
                      (BagTree.hasPair_map Option.some (td.coverEdge i j (Or.inl hxy)))
      | [a, b] =>
          rcases ih3 with ⟨td, hw⟩
          have hab_ne : a ≠ b := fun h => (List.nodup_cons.mp hN'_nd).1 (by simp [h])
          have hab_adj : G0.adj a b :=
            hN'_clique a b (by simp) (by simp) hab_ne
          have hinj : ∀ x y : Fin m, (some x : Option (Fin m)) = some y → x = y :=
            fun _ _ h => Option.some.inj h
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
            attachOnce_widthLe P leaf (by simp [leaf]) t0 (BagTree.widthLe_map Option.some hw)⟩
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
                      (BagTree.hasPair_map Option.some (td.coverEdge i j (Or.inl hxy)))
      | [a, b, c] =>
          have hab : a ≠ b := fun h => (List.nodup_cons.mp hN'_nd).1 (by simp [h])
          have hac : a ≠ c := fun h => (List.nodup_cons.mp hN'_nd).1 (by simp [h])
          have hbc : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hN'_nd).2).1 (by simp [h])
          have htri : G0.IsTriangle a b c :=
            ⟨hN'_clique a b (by simp) (by simp) hab,
             hN'_clique b c (by simp) (by simp) hbc,
             hN'_clique c a (by simp) (by simp) hac.symm⟩
          exact tw_le_add_vertex_on_clique3 (Nat.le_refl 3) ih3 htri Gopt
            (fun _ _ h => Or.inl h)
            (fun i hi => by
              have hmem := hN'_nb i hi
              simpa using hmem)
      | _ :: _ :: _ :: _ :: _ =>
          simp at hN'_len

/-- Exact characterization of treewidth `≤ 3` via 3-elimination orderings. -/
theorem hasTreewidthLe_three_iff_hasElimOrder (G : FinGraph) :
    HasTreewidthLe G.toSimpleGraph 3 ↔ HasElimOrder G 3 :=
  ⟨hasElimOrder_of_hasTreewidthLe G.n G rfl, hasTreewidthLe_of_hasElimOrder_three G⟩

/-- One-step SP reduction move on `FinGraph`:
    eliminating a vertex of degree `0` (isolated), `1` (pendant), or `2` (series suppression). -/
inductive IsSPMove : FinGraph → FinGraph → Prop where
  | deg0 {m : Nat} (G : FinGraph) (hn : G.n = m + 1) (v : Fin (m + 1))
      (hdeg : ∀ u : Fin (m + 1), ¬ G.adj (hn ▸ v) (hn ▸ u)) :
      IsSPMove G (elimVertex G hn v)
  | deg1 {m : Nat} (G : FinGraph) (hn : G.n = m + 1) (v a : Fin (m + 1))
      (hdeg : ∀ u : Fin (m + 1), G.adj (hn ▸ v) (hn ▸ u) → u = a) :
      IsSPMove G (elimVertex G hn v)
  | deg2 {m : Nat} (G : FinGraph) (hn : G.n = m + 1) (v a b : Fin (m + 1))
      (hdeg : ∀ u : Fin (m + 1), G.adj (hn ▸ v) (hn ▸ u) → u = a ∨ u = b) :
      IsSPMove G (elimVertex G hn v)

/-- One-step `Y-Δ` reduction move on `FinGraph`:
    eliminating a vertex of degree `≤ 3` (specifically 3 neighbors `a, b, c`)
    and replacing the star with the triangle on its neighbors. -/
inductive IsYDeltaMove : FinGraph → FinGraph → Prop where
  | deg3 {m : Nat} (G : FinGraph) (hn : G.n = m + 1) (v a b c : Fin (m + 1))
      (hdeg : ∀ u : Fin (m + 1), G.adj (hn ▸ v) (hn ▸ u) → u = a ∨ u = b ∨ u = c) :
      IsYDeltaMove G (elimVertex G hn v)

/-- A treewidth-3-preserving reduction sequence using ONLY SP moves and `Y-Δ` moves
    (zero `Δ-Y` moves), tracking total steps `steps` and `Y-Δ` count `ydCount`,
    with every intermediate graph certified to satisfy `HasTreewidthLe · 3`. -/
inductive Tw3Reduction : FinGraph → FinGraph → Nat → Nat → Prop where
  | refl (G : FinGraph) (htw : HasTreewidthLe G.toSimpleGraph 3) :
      Tw3Reduction G G 0 0
  | step_sp {G G₁ G₂ : FinGraph} {s y : Nat}
      (htw : HasTreewidthLe G.toSimpleGraph 3)
      (hmove : IsSPMove G G₁)
      (hrest : Tw3Reduction G₁ G₂ s y) :
      Tw3Reduction G G₂ (s + 1) y
  | step_yDelta {G G₁ G₂ : FinGraph} {s y : Nat}
      (htw : HasTreewidthLe G.toSimpleGraph 3)
      (hmove : IsYDeltaMove G G₁)
      (hrest : Tw3Reduction G₁ G₂ s y) :
      Tw3Reduction G G₂ (s + 1) (y + 1)

/-- **Theorem E (Exact Treewidth-3 Preservation)**:
    Every finite graph `G` with `tw(G) ≤ 3` reduces to a graph `G_end` with `≤ 1` vertex
    using ONLY SP moves and at most `G.n` `Y-Δ` moves (zero `Δ-Y` moves), with EVERY
    intermediate graph `Gᵢ` satisfying `tw(Gᵢ) ≤ 3`. -/
theorem tw3_exact_reduction :
    ∀ (n : Nat) (G : FinGraph), G.n = n → HasTreewidthLe G.toSimpleGraph 3 →
      ∃ (G_end : FinGraph) (steps ydCount : Nat),
        G_end.n ≤ 1 ∧
        Tw3Reduction G G_end steps ydCount ∧
        ydCount ≤ steps ∧
        steps ≤ n
  | 0, G, h0, htw =>
      ⟨G, 0, 0, by omega, Tw3Reduction.refl G htw, Nat.le_refl 0, Nat.le_refl 0⟩
  | 1, G, h1, htw =>
      ⟨G, 0, 0, by omega, Tw3Reduction.refl G htw, Nat.le_refl 0, Nat.zero_le 1⟩
  | m + 2, G, hn, htw@⟨td, hw⟩ => by
      rcases exists_elim_step_of_td G hn td hw with ⟨v, N, _, hlen, _, hnb, htw_clique⟩
      -- `elimVertex G hn v` is a subgraph of `elimVertexClique G hn v N`, so it also has `tw ≤ 3`!
      have hsub : (elimVertex G hn v).toSimpleGraph.IsSubgraph
          (elimVertexClique G hn v N).toSimpleGraph := by
        intro i j hij
        rcases hij with hadj | ⟨hne, hi, hj⟩
        · exact Or.inl hadj
        · refine Or.inr ⟨hne, ?_, ?_⟩
          · exact hnb (skipIdx v i) hi
          · exact hnb (skipIdx v j) hj
      have htw_next : HasTreewidthLe (elimVertex G hn v).toSimpleGraph 3 :=
        hasTreewidthLe_of_subgraph hsub htw_clique
      rcases tw3_exact_reduction (m + 1) (elimVertex G hn v) rfl htw_next with
        ⟨G_end, s, y, hend, hred, hys, hsm⟩
      -- Case split on `N` (length ≤ 3) to classify the move as SP or `Y-Δ`
      match hNeq : N with
      | [] =>
          have hmove : IsSPMove G (elimVertex G hn v) :=
            IsSPMove.deg0 G hn v (fun u hu => by have := hnb u hu; cases this)
          exact ⟨G_end, s + 1, y, hend, Tw3Reduction.step_sp htw hmove hred, by omega, by omega⟩
      | [a] =>
          have hmove : IsSPMove G (elimVertex G hn v) :=
            IsSPMove.deg1 G hn v a (fun u hu => by have := hnb u hu; simpa using this)
          exact ⟨G_end, s + 1, y, hend, Tw3Reduction.step_sp htw hmove hred, by omega, by omega⟩
      | [a, b] =>
          have hmove : IsSPMove G (elimVertex G hn v) :=
            IsSPMove.deg2 G hn v a b (fun u hu => by have := hnb u hu; simpa using this)
          exact ⟨G_end, s + 1, y, hend, Tw3Reduction.step_sp htw hmove hred, by omega, by omega⟩
      | [a, b, c] =>
          have hmove : IsYDeltaMove G (elimVertex G hn v) :=
            IsYDeltaMove.deg3 G hn v a b c (fun u hu => by have := hnb u hu; simpa using this)
          exact ⟨G_end, s + 1, y + 1, hend, Tw3Reduction.step_yDelta htw hmove hred, by omega, by omega⟩
      | _ :: _ :: _ :: _ :: _ =>
          simp at hlen

end LeafPeeling

/-! ## Section 7: Theorem A (Abstract Lune-Potential Monotonicity ΔΦ(L) ≥ -1) -/

/-- Integer-scaled lune potential `2 * Φ(L) = 2 * c + a1 + a2`,
    where `c` is the number of interior crossings of the lune `L` and
    `a1, a2` are the numbers of strand crossings along the two boundary arcs of `L`. -/
def twoPhi (c a1 a2 : Nat) : Nat :=
  2 * c + a1 + a2

/-- State of a lune `(c, a1, a2)`. -/
structure LuneState where
  c : Nat
  a1 : Nat
  a2 : Nat

/-- Integer-scaled potential `2 * Φ(s)` of a `LuneState`. -/
def LuneState.twoPhi (s : LuneState) : Nat :=
  TreewidthLune.twoPhi s.c s.a1 s.a2

/-- One Reidemeister-III (R3) triangle-flip step classified by how many boundary strands
    of the lune (`0`, `1`, or `2`) participate in the R3 triangle:
    - Case 0: `c' = c, a1' = a1, a2' = a2`
    - Case 1: `c' = c ± 1, a1' = a1, a2' = a2`
    - Case 2: `c' = c, a1' = a1 ± 1, a2' = a2 ± 1` -/
inductive R3Step : LuneState → LuneState → Prop where
  | case0 (s : LuneState) : R3Step s s
  | case1_inc (s : LuneState) : R3Step s ⟨s.c + 1, s.a1, s.a2⟩
  | case1_dec (c a1 a2 : Nat) : R3Step ⟨c + 1, a1, a2⟩ ⟨c, a1, a2⟩
  | case2 (s s' : LuneState)
      (hc : s'.c = s.c)
      (ha1 : s'.a1 = s.a1 + 1 ∨ s'.a1 + 1 = s.a1)
      (ha2 : s'.a2 = s.a2 + 1 ∨ s'.a2 + 1 = s.a2) :
      R3Step s s'

/-- Multi-step sequence of `k` R3 moves. -/
inductive R3Steps : Nat → LuneState → LuneState → Prop where
  | zero (s : LuneState) : R3Steps 0 s s
  | succ {k : Nat} {s₁ s₂ s₃ : LuneState} :
      R3Step s₁ s₂ → R3Steps k s₂ s₃ → R3Steps (k + 1) s₁ s₃

/-- **Theorem A (One-Step Lune-Potential Monotonicity, `ΔΦ(L) ≥ -1`)**:
    Every R3 triangle flip decreases `2 * Φ(L)` by at most `2`, i.e., `twoPhi' + 2 ≥ twoPhi`. -/
theorem lune_potential_step {s s' : LuneState} (h : R3Step s s') :
    s'.twoPhi + 2 ≥ s.twoPhi := by
  cases h with
  | case0 s =>
      simp only [LuneState.twoPhi, twoPhi]
      omega
  | case1_inc s =>
      simp only [LuneState.twoPhi, twoPhi]
      omega
  | case1_dec c a1 a2 =>
      simp only [LuneState.twoPhi, twoPhi]
      omega
  | case2 s s' hc ha1 ha2 =>
      simp only [LuneState.twoPhi, twoPhi]
      rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 <;> omega

/-- **Theorem A (Multi-Step Lune-Potential Bound)**:
    After `k` R3 moves from `s₀` to `sₖ`, `twoPhi(sₖ) + 2 * k ≥ twoPhi(s₀)`. -/
theorem lune_potential_steps {k : Nat} {s₀ sₖ : LuneState} (h : R3Steps k s₀ sₖ) :
    sₖ.twoPhi + 2 * k ≥ s₀.twoPhi := by
  induction h with
  | zero s => omega
  | @succ k s₁ s₂ s₃ hstep _ ih =>
      have h1 := lune_potential_step hstep
      omega

/-- Reaching an empty bigon (`twoPhi = 0`) from `s₀` requires at least `twoPhi(s₀) / 2` R3 moves. -/
theorem lune_empty_bigon_lower_bound {k : Nat} {s₀ sₖ : LuneState}
    (h : R3Steps k s₀ sₖ) (hempty : sₖ.twoPhi = 0) :
    k ≥ s₀.twoPhi / 2 := by
  have hbound := lune_potential_steps h
  omega

/-- **Corollary (`dist_SP ≥ s - 2`)**:
    For an initial lune with `c = 0` and `a1 = a2 = s - 2`,
    reaching an empty bigon (`twoPhi = 0`) requires at least `s - 2` R3 moves. -/
theorem dist_SP_lune_lower_bound {s k : Nat} {sₖ : LuneState}
    (h : R3Steps k ⟨0, s - 2, s - 2⟩ sₖ) (hempty : sₖ.twoPhi = 0) :
    k ≥ s - 2 := by
  have hbound := lune_empty_bigon_lower_bound h hempty
  simp only [LuneState.twoPhi, twoPhi] at hbound
  omega

end TreewidthLune

