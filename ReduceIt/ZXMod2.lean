/-
  ReduceIt/ZXMod2.lean
  Mod-2 (ZX Pauli-Y) Y-Δ Reduction & Ancilla Unlocking Theorems.

  Zero external dependencies (pure Lean 4 core).
  Proves:
  1. Concrete separation & non-confluence:
     - `k6_not_mod2_reducible`
     - `k6_plus_ancilla_mod2_reducible` & `k6_ancilla_unlockable_1`
     - `k33_plus_e_non_confluent`
  2. Theorem 2 (`girth5_not_mod2_reducible`):
     Any non-empty finite graph with δ(G) ≥ 3 and girth ≥ 5 is not mod2-YD-reducible.
  3. Theorem 3 (`triangleFree_minDeg4_not_unlockable_1`):
     Any non-empty finite triangle-free graph with δ(G) ≥ 4 is not 1-ancilla unlockable (u(G) ≥ 2).
  4. Theorem 4 (`edge_potential_lower_bound`):
     If `AncillaUnlockable G k`, then `numEdges G ≤ 6 * n + 3 * k`.
  5. Theorem 5 (`maxcut_potential_lower_bound`):
     For any bipartition `L : Fin n → Bool`, if `AncillaUnlockable G k`,
     then `cutEdges G L ≤ 4 * n + 2 * k`.
-/

namespace ReduceIt.ZXMod2

/-! ## 1. Counting on `Fin n` -/

/-- Count elements `i : Fin n` satisfying `p i = true`. -/
def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  (List.finRange n).countP p

/-- Sum of `f i` over all `i : Fin n`. -/
def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).sum

theorem list_countP_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases q a <;> simp <;> omega
    · have hq : q a = true := h a (List.mem_cons_self ..) hp
      simp only [hq, ↓reduceIte]
      omega

theorem list_countP_congr {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) :
    l.countP p = l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    rw [h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_countP_le_length {α : Type} (l : List α) (p : α → Bool) :
    l.countP p ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem list_countP_eq_zero {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l, p x = false) :
    l.countP p = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    rw [h a (List.mem_cons_self ..)]
    simp [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_countP_or_le {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem list_countP_split {α : Type} (l : List α) (p q : α → Bool) :
    l.countP p = l.countP (fun x => p x && q x) + l.countP (fun x => p x && !(q x)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem list_countP_pos_iff {α : Type} (l : List α) (p : α → Bool) :
    0 < l.countP p ↔ ∃ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      constructor
      · intro h
        obtain ⟨x, hx, hpx⟩ := ih.mp h
        exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩
      · rintro ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hp] at hpx; cases hpx
        · exact ih.mpr ⟨x, hx', hpx⟩
    · simp only [↓reduceIte]
      constructor
      · intro _; exact ⟨a, List.mem_cons_self .., hp⟩
      · intro _; omega

theorem list_countP_eq_one_of_unique {α : Type} [DecidableEq α] (l : List α) (hnodup : l.Nodup)
    (a : α) (ha : a ∈ l) :
    l.countP (fun x => decide (x = a)) = 1 := by
  induction l with
  | nil => cases ha
  | cons h t ih =>
    simp only [List.nodup_cons] at hnodup
    simp only [List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · have hzero : t.countP (fun x => decide (x = a)) = 0 := by
        apply list_countP_eq_zero
        intro x hx
        have hne : x ≠ a := fun heq => hnodup.1 (heq ▸ hx)
        simp [hne]
      simp [hzero]
    · have hne : h ≠ a := fun heq => hnodup.1 (heq ▸ ht)
      simp [hne, ih hnodup.2 ht]

theorem list_countP_upd {α : Type} [DecidableEq α] (l : List α) (hnodup : l.Nodup)
    (p q : α → Bool) (a : α) (ha : a ∈ l)
    (hother : ∀ x ∈ l, x ≠ a → p x = q x) :
    l.countP p + (if q a then 1 else 0) = l.countP q + (if p a then 1 else 0) := by
  induction l with
  | nil => cases ha
  | cons h t ih =>
    simp only [List.nodup_cons] at hnodup
    simp only [List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · have hrest : t.countP p = t.countP q := by
        apply list_countP_congr
        intro x hx
        exact hother x (List.mem_cons_of_mem a hx) (fun heq => hnodup.1 (heq ▸ hx))
      rw [hrest]
      cases p a <;> cases q a <;> simp <;> omega
    · have hne : h ≠ a := fun heq => hnodup.1 (heq ▸ ht)
      have hhd : p h = q h := hother h (List.mem_cons_self ..) hne
      have hih := ih hnodup.2 ht (fun x hx hxa => hother x (List.mem_cons_of_mem h hx) hxa)
      rw [hhd]
      cases q h <;> simp <;> omega

theorem countFin_mono {n : Nat} (p q : Fin n → Bool) (h : ∀ i, p i = true → q i = true) :
    countFin p ≤ countFin q :=
  list_countP_mono _ _ _ (fun x _ hx => h x hx)

theorem countFin_congr {n : Nat} (p q : Fin n → Bool) (h : ∀ i, p i = q i) :
    countFin p = countFin q :=
  list_countP_congr _ _ _ (fun x _ => h x)

theorem countFin_eq_zero {n : Nat} (p : Fin n → Bool) (h : ∀ i, p i = false) :
    countFin p = 0 :=
  list_countP_eq_zero _ _ (fun x _ => h x)

theorem countFin_or_le {n : Nat} (p q : Fin n → Bool) :
    countFin (fun i => p i || q i) ≤ countFin p + countFin q :=
  list_countP_or_le _ _ _

theorem countFin_split {n : Nat} (p q : Fin n → Bool) :
    countFin p = countFin (fun i => p i && q i) + countFin (fun i => p i && !(q i)) :=
  list_countP_split _ _ _

theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  simp [List.finRange]

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  simp only [List.getElem_finRange] at heq
  have hval : i = j := congrArg Fin.val heq
  omega

theorem countFin_pos_iff {n : Nat} (p : Fin n → Bool) :
    0 < countFin p ↔ ∃ i : Fin n, p i = true := by
  unfold countFin
  rw [list_countP_pos_iff]
  constructor
  · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨i, mem_finRange i, hi⟩

theorem countFin_single {n : Nat} (a : Fin n) :
    countFin (fun i => decide (i = a)) = 1 :=
  list_countP_eq_one_of_unique (List.finRange n) (nodup_finRange n) a (mem_finRange a)

theorem countFin_upd {n : Nat} (p q : Fin n → Bool) (a : Fin n)
    (hother : ∀ i, i ≠ a → p i = q i) :
    countFin p + (if q a then 1 else 0) = countFin q + (if p a then 1 else 0) :=
  list_countP_upd (List.finRange n) (nodup_finRange n) p q a (mem_finRange a)
    (fun x _ hx => hother x hx)

theorem countFin_eq_zero_iff {n : Nat} (p : Fin n → Bool) :
    countFin p = 0 ↔ ∀ i, p i = false := by
  constructor
  · intro h i
    cases hi : p i
    · rfl
    · have hpos : 0 < countFin p := (countFin_pos_iff p).mpr ⟨i, hi⟩
      omega
  · exact countFin_eq_zero p

theorem countFin_ge_two_exists_other {n : Nat} (p : Fin n → Bool) (a : Fin n)
    (hge : 2 ≤ countFin p) :
    ∃ b : Fin n, b ≠ a ∧ p b = true := by
  have hsplit := countFin_split p (fun i => decide (i = a))
  have hle1 : countFin (fun i => p i && decide (i = a)) ≤ 1 := by
    calc countFin (fun i => p i && decide (i = a))
        ≤ countFin (fun i => decide (i = a)) :=
          countFin_mono _ _ (fun i h => (Bool.and_eq_true _ _ |>.mp h).2)
      _ = 1 := countFin_single a
  have hpos : 0 < countFin (fun i => p i && !decide (i = a)) := by omega
  obtain ⟨b, hb⟩ := (countFin_pos_iff _).mp hpos
  simp at hb
  exact ⟨b, hb.2, hb.1⟩

theorem countFin_ge_three_exists_third {n : Nat} (p : Fin n → Bool) (a b : Fin n)
    (hge : 3 ≤ countFin p) :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b ∧ p c = true := by
  have hsplit := countFin_split p (fun i => decide (i = a) || decide (i = b))
  have hle2 : countFin (fun i => p i && (decide (i = a) || decide (i = b))) ≤ 2 := by
    calc countFin (fun i => p i && (decide (i = a) || decide (i = b)))
        ≤ countFin (fun i => decide (i = a) || decide (i = b)) :=
          countFin_mono _ _ (fun i h => (Bool.and_eq_true _ _ |>.mp h).2)
      _ ≤ countFin (fun i => decide (i = a)) + countFin (fun i => decide (i = b)) :=
          countFin_or_le _ _
      _ = 1 + 1 := by rw [countFin_single a, countFin_single b]
      _ = 2 := rfl
  have hpos : 0 < countFin (fun i => p i && !(decide (i = a) || decide (i = b))) := by omega
  obtain ⟨c, hc⟩ := (countFin_pos_iff _).mp hpos
  simp at hc
  exact ⟨c, hc.2.1, hc.2.2, hc.1⟩

/-! ## 2. Graph Definitions & Mod-2 Y-Δ Reduction -/

/-- Simple finite undirected graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj      : Fin n → Fin n → Bool
  symm     : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

/-- Finite simple graph with an active vertex subset (for vertex-deletion reductions). -/
structure ActiveGraph (n : Nat) where
  active          : Fin n → Bool
  adj             : Fin n → Fin n → Bool
  symm            : ∀ u v, adj u v = adj v u
  loopless        : ∀ v, adj v v = false
  adj_active_left : ∀ u v, adj u v = true → active u = true

theorem ActiveGraph.adj_active_right {n : Nat} (H : ActiveGraph n) (u v : Fin n)
    (h : H.adj u v = true) : H.active v = true :=
  H.adj_active_left v u (H.symm u v ▸ h)

/-- Embed a `SimpleGraph n` as an `ActiveGraph n` with all vertices active. -/
def SimpleGraph.toActive {n : Nat} (G : SimpleGraph n) : ActiveGraph n where
  active := fun _ => true
  adj := G.adj
  symm := G.symm
  loopless := G.loopless
  adj_active_left := fun _ _ _ => rfl

@[simp] theorem SimpleGraph.toActive_active {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    G.toActive.active v = true := rfl

@[simp] theorem SimpleGraph.toActive_adj {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    G.toActive.adj u v = G.adj u v := rfl

/-- Degree of vertex `v` in an `ActiveGraph n`. -/
def deg {n : Nat} (H : ActiveGraph n) (v : Fin n) : Nat :=
  countFin (fun u => H.adj v u)

/-- Degree of vertex `v` in a `SimpleGraph n`. -/
def sdeg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  countFin (fun u => G.adj v u)

theorem deg_toActive {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    deg G.toActive v = sdeg G v := rfl

/-- Mod-2 Y-Δ reduction step at vertex `v`: delete `v` and XOR-toggle all distinct pairs in `N(v)`. -/
def reduceStep {n : Nat} (H : ActiveGraph n) (v : Fin n) : ActiveGraph n where
  active u := if u == v then false else H.active u
  adj u w :=
    if u == v || w == v then false
    else if u == w then false
    else if H.adj u v && H.adj w v then !(H.adj u w)
    else H.adj u w
  symm u w := by
    by_cases huv : u = v
    · simp [huv]
    · by_cases hwv : w = v
      · simp [hwv]
      · by_cases huw : u = w
        · simp [huw]
        · have hwu : w ≠ u := Ne.symm huw
          simp [huv, hwv, huw, hwu, Bool.and_comm, H.symm u w]
  loopless u := by
    by_cases huv : u = v <;> simp [huv]
  adj_active_left u w h := by
    by_cases huv : u = v
    · simp [huv] at h
    · by_cases hwv : w = v
      · simp [hwv] at h
      · by_cases huw : u = w
        · simp [huw] at h
        · simp [huv, hwv, huw] at h ⊢
          split at h
          · rename_i hnv
            exact H.adj_active_left u v hnv.1
          · exact H.adj_active_left u w h

/-- Inductive characterization of `mod2-YD`-reducible active graphs. -/
inductive Mod2Reducible {n : Nat} : ActiveGraph n → Prop
  | empty (H : ActiveGraph n) : (∀ v, H.active v = false) → Mod2Reducible H
  | step (H : ActiveGraph n) (v : Fin n) :
      H.active v = true →
      deg H v ≤ 3 →
      Mod2Reducible (reduceStep H v) →
      Mod2Reducible H

/-- `G` is the induced subgraph of `G'` on the first `n` vertices. -/
def IsInducedSubgraph {n k : Nat} (G : SimpleGraph n) (G' : SimpleGraph (n + k)) : Prop :=
  ∀ (u v : Fin n), G'.adj (Fin.castAdd k u) (Fin.castAdd k v) = G.adj u v

/-- `G` is `k`-ancilla unlockable if adding `k` ancilla vertices yields a `mod2-YD`-reducible graph. -/
def AncillaUnlockable {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ (G' : SimpleGraph (n + k)), IsInducedSubgraph G G' ∧ Mod2Reducible G'.toActive

/-! ## 3. Concrete Separation & Non-Confluence -/

/-- Helper: any non-empty active graph with minimum degree ≥ 4 is irreducible. -/
theorem minDeg4_not_mod2_reducible {n : Nat} (H : ActiveGraph n)
    (hne : ∃ v, H.active v = true)
    (hmin : ∀ v, H.active v = true → 4 ≤ deg H v) :
    ¬ Mod2Reducible H := by
  intro hred
  cases hred with
  | empty _ hemp =>
    obtain ⟨v, hv⟩ := hne
    rw [hemp v] at hv
    cases hv
  | step _ v hv hdeg _ =>
    have h4 := hmin v hv
    omega

/-- Complete graph `K_6`. -/
def K6 : SimpleGraph 6 where
  adj u v := u != v
  symm u v := by revert u v; decide
  loopless v := by simp

theorem k6_not_mod2_reducible : ¬ Mod2Reducible K6.toActive := by
  apply minDeg4_not_mod2_reducible
  · exact ⟨0, rfl⟩
  · decide

theorem k6_not_unlockable_0 : ¬ AncillaUnlockable K6 0 := by
  rintro ⟨G', hind, hred⟩
  have heq : G'.toActive = K6.toActive := by
    have hadj : G'.adj = K6.adj := by
      funext u v
      have h := hind u v
      simpa using h
    cases G'
    simp only [SimpleGraph.toActive, K6] at hadj ⊢
    congr
  rw [heq] at hred
  exact k6_not_mod2_reducible hred

/-- `K_6` on `{0..5}` plus one degree-3 ancilla `6` attached to the triangle `{0,1,2}`. -/
def K6PlusAncilla : SimpleGraph 7 where
  adj u v :=
    if u.val < 6 && v.val < 6 then u != v
    else if u.val == 6 && v.val < 3 then true
    else if v.val == 6 && u.val < 3 then true
    else false
  symm u v := by revert u v; decide
  loopless v := by revert v; decide

theorem k6_plus_ancilla_mod2_reducible : Mod2Reducible K6PlusAncilla.toActive := by
  apply Mod2Reducible.step _ 6 (by decide) (by decide)
  apply Mod2Reducible.step _ 0 (by decide) (by decide)
  apply Mod2Reducible.step _ 3 (by decide) (by decide)
  apply Mod2Reducible.step _ 4 (by decide) (by decide)
  apply Mod2Reducible.step _ 5 (by decide) (by decide)
  apply Mod2Reducible.step _ 1 (by decide) (by decide)
  apply Mod2Reducible.step _ 2 (by decide) (by decide)
  apply Mod2Reducible.empty
  decide

theorem k6_ancilla_unlockable_1 : AncillaUnlockable K6 1 := by
  refine ⟨K6PlusAncilla, ?_, k6_plus_ancilla_mod2_reducible⟩
  intro u v; revert u v; decide

/-- `K_{3,3} + e` on `{0,1,2}` vs `{3,4,5}` with extra edge `{0,1}`. -/
def K33PlusE : SimpleGraph 6 where
  adj u v :=
    ((u.val < 3) != (v.val < 3)) ||
    (u.val == 0 && v.val == 1) ||
    (u.val == 1 && v.val == 0)
  symm u v := by
    revert u v; decide
  loopless v := by
    revert v; decide

theorem k33_plus_e_bad_move : ¬ Mod2Reducible (reduceStep K33PlusE.toActive 2) := by
  apply minDeg4_not_mod2_reducible
  · exact ⟨0, by decide⟩
  · decide

theorem k33_plus_e_good_seq : Mod2Reducible K33PlusE.toActive := by
  apply Mod2Reducible.step _ 3 (by decide) (by decide)
  apply Mod2Reducible.step _ 4 (by decide) (by decide)
  apply Mod2Reducible.step _ 2 (by decide) (by decide)
  apply Mod2Reducible.step _ 5 (by decide) (by decide)
  apply Mod2Reducible.step _ 0 (by decide) (by decide)
  apply Mod2Reducible.step _ 1 (by decide) (by decide)
  apply Mod2Reducible.empty
  decide

theorem k33_plus_e_non_confluent :
    ∃ v : Fin 6,
      K33PlusE.toActive.active v = true ∧
      deg K33PlusE.toActive v ≤ 3 ∧
      ¬ Mod2Reducible (reduceStep K33PlusE.toActive v) ∧
      Mod2Reducible K33PlusE.toActive :=
  ⟨2, by decide, by decide, k33_plus_e_bad_move, k33_plus_e_good_seq⟩

/-! ## 4. Degree-Update Lemmas for `reduceStep` -/

/-- Number of common neighbors of `v` and `x` in `H`. -/
def commonNbrs {n : Nat} (H : ActiveGraph n) (v x : Fin n) : Nat :=
  countFin (fun y => H.adj x y && H.adj y v)

theorem deg_reduceStep_nonneighbor {n : Nat} (H : ActiveGraph n) (v x : Fin n)
    (hxv : x ≠ v) (hnadj : H.adj x v = false) :
    deg (reduceStep H v) x = deg H x := by
  unfold deg
  apply countFin_congr
  intro y
  by_cases hyv : y = v
  · subst hyv; simp [reduceStep, hnadj]
  · by_cases hxy : x = y
    · subst hxy; simp [reduceStep, H.loopless]
    · simp [reduceStep, hxv, hyv, hxy, hnadj]

theorem commonNbrs_le_deg_sub_one {n : Nat} (H : ActiveGraph n) (v x : Fin n)
    (hxv : H.adj x v = true) :
    commonNbrs H v x + 1 ≤ deg H v := by
  have hne : x ≠ v := fun h => by subst h; rw [H.loopless] at hxv; cases hxv
  have h1 : countFin (fun y => H.adj y v && !decide (y = x)) +
      countFin (fun y => H.adj y v && decide (y = x)) = deg H v := by
    have hs := countFin_split (fun y => H.adj y v) (fun y => decide (y = x))
    have hdeg : countFin (fun y => H.adj y v) = deg H v :=
      countFin_congr _ _ (fun y => H.symm y v)
    omega
  have h2 : countFin (fun y => H.adj y v && decide (y = x)) = 1 := by
    have heq : countFin (fun y => H.adj y v && decide (y = x)) =
        countFin (fun y => decide (y = x)) := by
      apply countFin_congr
      intro y
      by_cases hyx : y = x
      · subst hyx; simp [hxv]
      · simp [hyx]
    rw [heq, countFin_single]
  have h3 : commonNbrs H v x ≤ countFin (fun y => H.adj y v && !decide (y = x)) := by
    apply countFin_mono
    intro y hy
    simp only [Bool.and_eq_true] at hy ⊢
    refine ⟨hy.2, ?_⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro heq
    subst heq
    rw [H.loopless] at hy
    cases hy.1
  omega

/-- Exact degree change formula for a neighbor `x` of the reduced vertex `v`:
    `deg (reduceStep H v) x + 1 + 2 * commonNbrs H v x = deg H x + (deg H v - 1)`. -/
theorem deg_reduceStep_neighbor_eq {n : Nat} (H : ActiveGraph n) (v x : Fin n)
    (hxv : H.adj x v = true) :
    deg (reduceStep H v) x + 1 + 2 * commonNbrs H v x = deg H x + (deg H v - 1) := by
  have hne : x ≠ v := fun h => by subst h; rw [H.loopless] at hxv; cases hxv
  have hdeg_pos : 1 ≤ deg H v := by
    have : 0 < deg H v := (countFin_pos_iff _).mpr ⟨x, H.symm x v ▸ hxv⟩
    omega
  let H' := reduceStep H v
  -- Split deg H x and deg H' x by `H.adj y v`
  have hsH := countFin_split (fun y => H.adj x y) (fun y => H.adj y v)
  have hsH' := countFin_split (fun y => H'.adj x y) (fun y => H.adj y v)
  -- Non-neighbors of v: only y = v changes (from true to false)
  have hnon : countFin (fun y => H.adj x y && !H.adj y v) =
      countFin (fun y => H'.adj x y && !H.adj y v) + 1 := by
    have hupd := countFin_upd
      (fun y => H.adj x y && !H.adj y v)
      (fun y => H'.adj x y && !H.adj y v)
      v
      (fun y hyv => by
        by_cases hxy : x = y
        · subst hxy; simp [H', reduceStep, H.loopless]
        · cases hyv_adj : H.adj y v
          · simp [H', reduceStep, hne, hyv, hxy, hyv_adj]
          · simp [hyv_adj])
    have hfv : (H.adj x v && !H.adj v v) = true := by simp [hxv, H.loopless]
    have hfv' : (H'.adj x v && !H.adj v v) = false := by simp [H', reduceStep]
    dsimp only at hupd
    rw [hfv, hfv'] at hupd
    simpa using hupd
  -- Neighbors of v: for y ≠ x with H.adj y v = true, H'.adj x y = !(H.adj x y)
  have hnbr : countFin (fun y => H'.adj x y && H.adj y v) + commonNbrs H v x = deg H v - 1 := by
    have hsum : countFin (fun y => H.adj y v && !decide (y = x)) =
        countFin (fun y => (H.adj y v && !decide (y = x)) && H.adj x y) +
        countFin (fun y => (H.adj y v && !decide (y = x)) && !H.adj x y) :=
      countFin_split _ _
    have hleft : countFin (fun y => H.adj y v && !decide (y = x)) + 1 = deg H v := by
      have hs := countFin_split (fun y => H.adj y v) (fun y => decide (y = x))
      have hdeg : countFin (fun y => H.adj y v) = deg H v :=
        countFin_congr _ _ (fun y => H.symm y v)
      have h1 : countFin (fun y => H.adj y v && decide (y = x)) = 1 := by
        have heq : countFin (fun y => H.adj y v && decide (y = x)) =
            countFin (fun y => decide (y = x)) := by
          apply countFin_congr; intro y
          by_cases hyx : y = x
          · subst hyx; simp [hxv]
          · simp [hyx]
        rw [heq, countFin_single]
      omega
    have hpart1 : countFin (fun y => (H.adj y v && !decide (y = x)) && H.adj x y) =
        commonNbrs H v x := by
      apply countFin_congr; intro y
      by_cases hyx : y = x
      · subst hyx; simp [H.loopless]
      · simp [hyx, Bool.and_comm]
    have hpart2 : countFin (fun y => (H.adj y v && !decide (y = x)) && !H.adj x y) =
        countFin (fun y => H'.adj x y && H.adj y v) := by
      apply countFin_congr; intro y
      by_cases hyv : y = v
      · subst hyv; simp [H.loopless]
      · by_cases hyx : y = x
        · subst hyx; simp [H', reduceStep]
        · have hxy : x ≠ y := Ne.symm hyx
          cases hyv_adj : H.adj y v
          · simp
          · simp [H', reduceStep, hne, hyv, hxy, hyx, hxv, hyv_adj]
    omega
  change countFin (fun y => H'.adj x y) + 1 + 2 * commonNbrs H v x =
      countFin (fun y => H.adj x y) + (deg H v - 1)
  change countFin (fun y => H.adj x y) =
      commonNbrs H v x + countFin (fun y => H.adj x y && !H.adj y v) at hsH
  omega

/-- Corollary: when `N_H(v)` is an independent set, `deg H' x + 1 = deg H x + (deg H v - 1)`. -/
theorem deg_reduceStep_neighbor_indep {n : Nat} (H : ActiveGraph n) (v x : Fin n)
    (hxv : H.adj x v = true)
    (hindep : ∀ a b, H.adj a v = true → H.adj b v = true → H.adj a b = false) :
    deg (reduceStep H v) x + 1 = deg H x + (deg H v - 1) := by
  have hc : commonNbrs H v x = 0 := by
    apply countFin_eq_zero
    intro y
    cases hyv : H.adj y v
    · simp
    · simp [hindep x y hxv hyv]
  have heq := deg_reduceStep_neighbor_eq H v x hxv
  omega

/-! ## 5. Theorem 2 — Girth-5 Irreducibility -/

/-- A simple graph has no 3-cycles (triangles). -/
def TriangleFree {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ a b c : Fin n, G.adj a b = true → G.adj b c = true → G.adj a c = false

/-- A simple graph has no 4-cycles. -/
def FourCycleFree {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ a b c d : Fin n, a ≠ c → b ≠ d →
    G.adj a b = true → G.adj b c = true → G.adj c d = true → G.adj d a = false

/-- An active vertex `x` is "touched" if it has at least one inactive `G`-neighbor. -/
def Touched {n : Nat} (G : SimpleGraph n) (H : ActiveGraph n) (x : Fin n) : Prop :=
  ∃ w : Fin n, H.active w = false ∧ G.adj x w = true

/-- Inductive invariant preserved by all `mod2-YD` steps on a girth-5 graph with δ(G) ≥ 3. -/
structure Girth5Inv {n : Nat} (G : SimpleGraph n) (H : ActiveGraph n) : Prop where
  nonempty : ∃ v : Fin n, H.active v = true
  untouched_adj : ∀ x y : Fin n, H.active x = true → ¬ Touched G H x → H.adj x y = G.adj x y
  touched_deg : ∀ x : Fin n, H.active x = true → Touched G H x → 4 ≤ deg H x
  new_edge_witness : ∀ a b : Fin n, H.adj a b = true → G.adj a b = false →
    ∃ w : Fin n, H.active w = false ∧ G.adj w a = true ∧ G.adj w b = true

theorem girth5Inv_step {n : Nat} (G : SimpleGraph n) (H : ActiveGraph n) (v : Fin n)
    (hdegG : ∀ u, 3 ≤ sdeg G u)
    (h3 : TriangleFree G) (h4 : FourCycleFree G)
    (hinv : Girth5Inv G H)
    (hv_act : H.active v = true) (hv_deg : deg H v ≤ 3) :
    Girth5Inv G (reduceStep H v) := by
  let H' := reduceStep H v
  -- Step 1: v cannot be touched (otherwise deg H v ≥ 4)
  have hv_untouched : ¬ Touched G H v := by
    intro ht
    have h4v := hinv.touched_deg v hv_act ht
    omega
  -- Step 2: H.adj v y = G.adj v y for all y, so deg H v = sdeg G v = 3
  have hv_adj : ∀ y, H.adj v y = G.adj v y := fun y =>
    hinv.untouched_adj v y hv_act hv_untouched
  have hv_deg_eq : deg H v = 3 := by
    have hge : 3 ≤ deg H v := by
      have heq : deg H v = sdeg G v := countFin_congr _ _ hv_adj
      rw [heq]; exact hdegG v
    omega
  -- Step 3: N_H(v) is an independent set in H
  have hv_indep : ∀ a b, H.adj a v = true → H.adj b v = true → H.adj a b = false := by
    intro a b hav hbv
    by_cases hab : a = b
    · subst hab; exact H.loopless a
    · cases hHab : H.adj a b
      · rfl
      · exfalso
        have hGva : G.adj v a = true := by rw [← hv_adj a, H.symm]; exact hav
        have hGvb : G.adj v b = true := by rw [← hv_adj b, H.symm]; exact hbv
        cases hGab : G.adj a b
        · obtain ⟨w, hw_inact, hGwa, hGwb⟩ := hinv.new_edge_witness a b hHab hGab
          have hvw : v ≠ w := by
            intro heq; subst heq; rw [hv_act] at hw_inact; cases hw_inact
          have hbad := h4 v a w b hvw hab hGva (G.symm w a ▸ hGwa) hGwb
          rw [G.symm] at hbad
          rw [hGvb] at hbad
          cases hbad
        · have hbad := h3 a v b (G.symm v a ▸ hGva) hGvb
          rw [hGab] at hbad
          cases hbad
  -- Step 4: Verify all 4 fields of Girth5Inv for H'
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- nonempty: v has a neighbor a in H, which remains active in H'
    have hpos : 0 < deg H v := by omega
    obtain ⟨a, ha⟩ := (countFin_pos_iff _).mp hpos
    have hav : a ≠ v := fun heq => by subst heq; rw [H.loopless] at ha; cases ha
    refine ⟨a, ?_⟩
    simp [reduceStep, hav, H.adj_active_right v a ha]
  · -- untouched_adj
    intro x y hx_act' hx_unt'
    have hxv : x ≠ v := by
      intro heq; subst heq; simp [reduceStep] at hx_act'
    have hx_act : H.active x = true := by
      simpa [reduceStep, hxv] using hx_act'
    have hGxv : G.adj x v = false := by
      cases h : G.adj x v
      · rfl
      · exfalso; apply hx_unt'; exact ⟨v, by simp [reduceStep], h⟩
    have hHxv : H.adj x v = false := by
      rw [H.symm, hv_adj x, G.symm]; exact hGxv
    have hx_unt : ¬ Touched G H x := by
      rintro ⟨w, hw_inact, hGxw⟩
      apply hx_unt'
      refine ⟨w, ?_, hGxw⟩
      by_cases hwv : w = v
      · simp [reduceStep, hwv]
      · simp [reduceStep, hwv, hw_inact]
    by_cases hyv : y = v
    · subst hyv; simp [reduceStep, hGxv]
    · by_cases hxy : x = y
      · subst hxy; simp [reduceStep, G.loopless]
      · simp [reduceStep, hxv, hyv, hxy, hHxv]
        exact hinv.untouched_adj x y hx_act hx_unt
  · -- touched_deg
    intro x hx_act' hx_t'
    have hxv : x ≠ v := by
      intro heq; subst heq; simp [reduceStep] at hx_act'
    have hx_act : H.active x = true := by
      simpa [reduceStep, hxv] using hx_act'
    cases hHxv : H.adj x v
    · -- x not adjacent to v: degree unchanged, and x was already touched in H
      have hGxv : G.adj x v = false := by
        rw [G.symm, ← hv_adj x, H.symm]; exact hHxv
      have hx_t : Touched G H x := by
        obtain ⟨w, hw_inact', hGxw⟩ := hx_t'
        have hwv : w ≠ v := fun heq => by subst heq; rw [hGxv] at hGxw; cases hGxw
        have hw_inact : H.active w = false := by
          simpa [reduceStep, hwv] using hw_inact'
        exact ⟨w, hw_inact, hGxw⟩
      rw [deg_reduceStep_nonneighbor H v x hxv hHxv]
      exact hinv.touched_deg x hx_act hx_t
    · -- x adjacent to v: deg H' x = deg H x + 1 ≥ 4
      have hdeg_x : 3 ≤ deg H x := by
        by_cases ht : Touched G H x
        · have := hinv.touched_deg x hx_act ht; omega
        · have heq : deg H x = sdeg G x :=
            countFin_congr _ _ (fun y => hinv.untouched_adj x y hx_act ht)
          rw [heq]; exact hdegG x
      have hupd := deg_reduceStep_neighbor_indep H v x hHxv hv_indep
      omega
  · -- new_edge_witness
    intro a b hHab' hGab
    have hav : a ≠ v := by
      intro heq; subst heq; simp [reduceStep] at hHab'
    have hbv : b ≠ v := by
      intro heq; subst heq; simp [reduceStep] at hHab'
    have hab : a ≠ b := by
      intro heq; subst heq; simp [reduceStep] at hHab'
    simp [reduceStep, hav, hbv, hab] at hHab'
    split at hHab'
    · rename_i hnv
      refine ⟨v, by simp [reduceStep], ?_, ?_⟩
      · rw [← hv_adj a, H.symm]; exact hnv.1
      · rw [← hv_adj b, H.symm]; exact hnv.2
    · obtain ⟨w, hw_inact, hGwa, hGwb⟩ := hinv.new_edge_witness a b hHab' hGab
      refine ⟨w, ?_, hGwa, hGwb⟩
      by_cases hwv : w = v
      · simp [reduceStep, hwv]
      · simp [reduceStep, hwv, hw_inact]

theorem girth5Inv_not_mod2_reducible {n : Nat} (G : SimpleGraph n) (H : ActiveGraph n)
    (hdegG : ∀ u, 3 ≤ sdeg G u) (h3 : TriangleFree G) (h4 : FourCycleFree G)
    (hred : Mod2Reducible H) :
    ¬ Girth5Inv G H := by
  induction hred with
  | empty H hemp =>
    intro hinv
    obtain ⟨v, hv⟩ := hinv.nonempty
    rw [hemp v] at hv
    cases hv
  | step H v hv hdeg _ ih =>
    intro hinv
    exact ih (girth5Inv_step G H v hdegG h3 h4 hinv hv hdeg)

/-- **Theorem 2 (Girth-5 Irreducibility)**:
    Any non-empty finite simple graph with minimum degree ≥ 3 and girth ≥ 5
    (no 3-cycles and no 4-cycles) is NOT `mod2-YD`-reducible. -/
theorem girth5_not_mod2_reducible {n : Nat} (G : SimpleGraph n)
    (hne : 0 < n) (hdeg : ∀ v, 3 ≤ sdeg G v)
    (h3 : TriangleFree G) (h4 : FourCycleFree G) :
    ¬ Mod2Reducible G.toActive := by
  intro hred
  apply girth5Inv_not_mod2_reducible G G.toActive hdeg h3 h4 hred
  refine ⟨⟨⟨0, hne⟩, rfl⟩, ?_, ?_, ?_⟩
  · intro x y _ _; rfl
  · intro x _ ⟨w, hw, _⟩; cases hw
  · intro a b hab hnab; simp only [SimpleGraph.toActive] at hab; rw [hnab] at hab; cases hab

/-! ## 6. Theorem 3 — Triangle-Free δ(G) ≥ 4 Ancilla Lower Bound -/

/-- Helper: if at most one active vertex `w` has degree < 4, and `deg H w ≥ 2` with
    `N_H(w)` an independent set in `H`, then `H` is NOT `mod2-YD`-reducible. -/
theorem one_low_indep_not_reducible {n : Nat} (H : ActiveGraph n) (w : Fin n)
    (hw_act : H.active w = true)
    (hw_deg : 2 ≤ deg H w)
    (hw_indep : ∀ a b, H.adj a w = true → H.adj b w = true → H.adj a b = false)
    (hothers : ∀ x, x ≠ w → H.active x = true → 4 ≤ deg H x) :
    ¬ Mod2Reducible H := by
  intro hred
  cases hred with
  | empty _ hemp =>
    rw [hemp w] at hw_act; cases hw_act
  | step _ v hv_act hv_deg hred' =>
    have hvw : v = w := by
      by_cases h : v = w
      · exact h
      · have h4 := hothers v h hv_act
        omega
    subst hvw
    apply minDeg4_not_mod2_reducible (reduceStep H v)
    · have hpos : 0 < deg H v := by omega
      obtain ⟨a, ha⟩ := (countFin_pos_iff _).mp hpos
      have hav : a ≠ v := fun heq => by subst heq; rw [H.loopless] at ha; cases ha
      exact ⟨a, by simp [reduceStep, hav, H.adj_active_right v a ha]⟩
    · intro x hx_act'
      have hxv : x ≠ v := fun heq => by subst heq; simp [reduceStep] at hx_act'
      have hx_act : H.active x = true := by simpa [reduceStep, hxv] using hx_act'
      have hx4 : 4 ≤ deg H x := hothers x hxv hx_act
      cases hHxv : H.adj x v
      · rw [deg_reduceStep_nonneighbor H v x hxv hHxv]; exact hx4
      · have hupd := deg_reduceStep_neighbor_indep H v x hHxv hw_indep
        omega
    · exact hred'

/-- Helper: if at most two non-adjacent active vertices `u, w` have degree < 4,
    with `deg ≥ 2` and disjoint independent neighborhoods `N_H(u)` and `N_H(w)`,
    then `H` is NOT `mod2-YD`-reducible. -/
theorem two_low_disjoint_indep_not_reducible {n : Nat} (H : ActiveGraph n) (u w : Fin n)
    (huw : u ≠ w)
    (hu_act : H.active u = true) (hw_act : H.active w = true)
    (hnadj : H.adj u w = false)
    (hu_deg : 2 ≤ deg H u) (hw_deg : 2 ≤ deg H w)
    (hu_indep : ∀ a b, H.adj a u = true → H.adj b u = true → H.adj a b = false)
    (hw_indep : ∀ a b, H.adj a w = true → H.adj b w = true → H.adj a b = false)
    (hdisj : ∀ x, H.adj x u = true → H.adj x w = false)
    (hothers : ∀ x, x ≠ u → x ≠ w → H.active x = true → 4 ≤ deg H x) :
    ¬ Mod2Reducible H := by
  -- Symmetric step helper when reducing `u`
  have step_case : ∀ (p q : Fin n),
      p ≠ q → H.active p = true → H.active q = true →
      H.adj p q = false → 2 ≤ deg H p → 2 ≤ deg H q →
      (∀ a b, H.adj a p = true → H.adj b p = true → H.adj a b = false) →
      (∀ a b, H.adj a q = true → H.adj b q = true → H.adj a b = false) →
      (∀ x, H.adj x p = true → H.adj x q = false) →
      (∀ x, x ≠ p → x ≠ q → H.active x = true → 4 ≤ deg H x) →
      ¬ Mod2Reducible (reduceStep H p) := by
    intro p q hpq _ hq_act hnpq hp_deg hq_deg hp_indep hq_indep hdisj_pq hoth
    have hqp : q ≠ p := Ne.symm hpq
    have hnqp : H.adj q p = false := H.symm p q ▸ hnpq
    apply one_low_indep_not_reducible (reduceStep H p) q
    · simp [reduceStep, hqp, hq_act]
    · rw [deg_reduceStep_nonneighbor H p q hqp hnqp]; exact hq_deg
    · intro a b haq hbq
      have hap_ne : a ≠ p := fun heq => by subst heq; simp [reduceStep] at haq
      have hbp_ne : b ≠ p := fun heq => by subst heq; simp [reduceStep] at hbq
      have ha_q : H.adj a q = true := by
        by_cases haq_eq : a = q
        · subst haq_eq; simp [reduceStep] at haq
        · simpa [reduceStep, hap_ne, hqp, haq_eq, hnqp] using haq
      have hb_q : H.adj b q = true := by
        by_cases hbq_eq : b = q
        · subst hbq_eq; simp [reduceStep] at hbq
        · simpa [reduceStep, hbp_ne, hqp, hbq_eq, hnqp] using hbq
      have hap_f : H.adj a p = false := by
        cases h : H.adj a p
        · rfl
        · have := hdisj_pq a h; rw [ha_q] at this; cases this
      by_cases hab : a = b
      · subst hab; simp [reduceStep]
      · simp [reduceStep, hap_ne, hbp_ne, hab, hap_f]
        exact hq_indep a b ha_q hb_q
    · intro x hxq hx_act'
      have hxp : x ≠ p := fun heq => by subst heq; simp [reduceStep] at hx_act'
      have hx_act : H.active x = true := by simpa [reduceStep, hxp] using hx_act'
      have hx4 : 4 ≤ deg H x := hoth x hxp hxq hx_act
      cases hHxp : H.adj x p
      · rw [deg_reduceStep_nonneighbor H p x hxp hHxp]; exact hx4
      · have hupd := deg_reduceStep_neighbor_indep H p x hHxp hp_indep
        omega
  intro hred
  cases hred with
  | empty _ hemp =>
    rw [hemp u] at hu_act; cases hu_act
  | step _ v hv_act hv_deg hred' =>
    by_cases hvu : v = u
    · subst hvu
      exact step_case v w huw hu_act hw_act hnadj hu_deg hw_deg hu_indep hw_indep hdisj hothers hred'
    · by_cases hvw : v = w
      · subst hvw
        have hdisj' : ∀ x, H.adj x v = true → H.adj x u = false := by
          intro x hxv
          cases hxu : H.adj x u
          · rfl
          · have := hdisj x hxu; rw [hxv] at this; cases this
        exact step_case v u (Ne.symm huw) hw_act hu_act (H.symm u v ▸ hnadj) hw_deg hu_deg
          hw_indep hu_indep hdisj' (fun x h1 h2 => hothers x h2 h1) hred'
      · have h4 := hothers v hvu hvw hv_act
        omega

/-- Helper: relating `sdeg G v` and `sdeg G' (castAdd 1 v)` for a 1-ancilla extension `G'`. -/
theorem sdeg_ext1 {n : Nat} (G : SimpleGraph n) (G' : SimpleGraph (n + 1))
    (hind : IsInducedSubgraph G G') (v : Fin n) :
    sdeg G' (Fin.castAdd 1 v) =
      sdeg G v + (if G'.adj (Fin.castAdd 1 v) (Fin.last n) then 1 else 0) := by
  unfold sdeg countFin
  -- Split `Fin (n + 1)` into `castAdd 1` (Fin n) and `last n`
  have hfin : List.finRange (n + 1) =
      (List.finRange n).map (Fin.castAdd 1) ++ [Fin.last n] := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_finRange] at h1
      by_cases hi : i < n
      · rw [List.getElem_append_left (by simp [hi])]
        simp [Fin.castAdd]
      · have hin : i = n := by omega
        subst hin
        rw [List.getElem_append_right (by simp)]
        simp [Fin.last]
  rw [hfin, List.countP_append, List.countP_map, List.countP_cons, List.countP_nil]
  have hmap : (List.finRange n).countP ((fun u => G'.adj (Fin.castAdd 1 v) u) ∘ Fin.castAdd 1) =
      (List.finRange n).countP (fun u => G.adj v u) := by
    apply list_countP_congr
    intro u _
    exact hind v u
  rw [hmap]
  cases G'.adj (Fin.castAdd 1 v) (Fin.last n) <;> simp

/-- Helper: every `x : Fin (n + 1)` with `x ≠ Fin.last n` is `Fin.castAdd 1 y` for some `y : Fin n`. -/
theorem exists_castAdd1_of_ne_last {n : Nat} (x : Fin (n + 1)) (hx : x ≠ Fin.last n) :
    ∃ y : Fin n, Fin.castAdd 1 y = x := by
  have hlt : x.val < n := by
    have h1 := x.isLt
    have h2 : x.val ≠ n := fun heq => hx (Fin.ext heq)
    omega
  exact ⟨⟨x.val, hlt⟩, Fin.ext rfl⟩

/-- **Theorem 3 (Triangle-Free δ(G) ≥ 4 Ancilla Lower Bound)**:
    Any non-empty finite triangle-free simple graph with minimum degree ≥ 4
    is NOT 1-ancilla unlockable (`u(G) ≥ 2`). -/
theorem triangleFree_minDeg4_not_unlockable_1 {n : Nat} (G : SimpleGraph n)
    (hne : 0 < n) (hdeg : ∀ v, 4 ≤ sdeg G v) (h3 : TriangleFree G) :
    ¬ AncillaUnlockable G 1 := by
  rintro ⟨G', hind, hred⟩
  let a : Fin (n + 1) := Fin.last n
  -- Helper: any x ≠ a in G' has sdeg G' x ≥ 4
  have hdeg_nonanc : ∀ x : Fin (n + 1), x ≠ a → 4 ≤ deg G'.toActive x := by
    intro x hxa
    obtain ⟨y, rfl⟩ := exists_castAdd1_of_ne_last x hxa
    rw [deg_toActive, sdeg_ext1 G G' hind y]
    have := hdeg y
    omega
  -- Helper: triangle-free on non-ancilla vertices of G'
  have h3' : ∀ x y z : Fin (n + 1), x ≠ a → y ≠ a → z ≠ a →
      G'.adj x y = true → G'.adj y z = true → G'.adj x z = false := by
    intro x y z hxa hya hza hxy hyz
    obtain ⟨x0, rfl⟩ := exists_castAdd1_of_ne_last x hxa
    obtain ⟨y0, rfl⟩ := exists_castAdd1_of_ne_last y hya
    obtain ⟨z0, rfl⟩ := exists_castAdd1_of_ne_last z hza
    rw [hind] at hxy hyz ⊢
    exact h3 x0 y0 z0 hxy hyz
  -- First move MUST be reducing the ancilla `a`
  cases hred with
  | empty _ hemp =>
    have h0 := hemp a
    cases h0
  | step _ v hv_act hv_deg hred1 =>
    have hva : v = a := by
      by_cases h : v = a
      · exact h
      · have h4 := hdeg_nonanc v h
        omega
    subst hva
    let H := reduceStep G'.toActive a
    -- For any x ≠ a, relate deg H x to sdeg G y
    have hdegH_adj : ∀ x : Fin (n + 1), G'.adj x a = true →
        deg H x + 2 * commonNbrs G'.toActive a x =
          (deg G'.toActive x - 1) + (deg G'.toActive a - 1) := by
      intro x hxa
      have hne_a : x ≠ a := fun heq => by subst heq; rw [G'.loopless] at hxa; cases hxa
      have hx4 := hdeg_nonanc x hne_a
      have heq : deg H x + 1 + 2 * commonNbrs G'.toActive a x =
          deg G'.toActive x + (deg G'.toActive a - 1) :=
        deg_reduceStep_neighbor_eq G'.toActive a x hxa
      omega
    have hdegG_ge4 : ∀ x : Fin (n + 1), G'.adj x a = true → 4 ≤ deg G'.toActive x - 1 := by
      intro x hxa
      have hne_a : x ≠ a := fun heq => by subst heq; rw [G'.loopless] at hxa; cases hxa
      obtain ⟨y, rfl⟩ := exists_castAdd1_of_ne_last x hne_a
      rw [deg_toActive, sdeg_ext1 G G' hind y, hxa]
      simp only [↓reduceIte]
      have := hdeg y
      omega
    have hdegH_nonadj : ∀ x : Fin (n + 1), x ≠ a → G'.adj x a = false → 4 ≤ deg H x := by
      intro x hne_a hna
      rw [deg_reduceStep_nonneighbor G'.toActive a x hne_a hna]
      exact hdeg_nonanc x hne_a
    -- Case split on deg G'.toActive a ≤ 3
    have hda_cases : deg G'.toActive a ≤ 1 ∨ deg G'.toActive a = 2 ∨ deg G'.toActive a = 3 := by
      omega
    rcases hda_cases with hda1 | hda2 | hda3
    · -- deg(a) ≤ 1: every active vertex in H has deg ≥ 4
      apply minDeg4_not_mod2_reducible H
      · refine ⟨Fin.castAdd 1 ⟨0, hne⟩, ?_⟩
        have hne_a : Fin.castAdd 1 ⟨0, hne⟩ ≠ a := by
          intro heq
          have hv : (0 : Nat) = n := congrArg Fin.val heq
          omega
        simp only [H, reduceStep, SimpleGraph.toActive, beq_iff_eq, hne_a, ↓reduceIte]
      · intro x hx_act
        have hne_a : x ≠ a := fun heq => by subst heq; simp [H, reduceStep] at hx_act
        cases hxa : G'.adj x a
        · exact hdegH_nonadj x hne_a hxa
        · have h1 := hdegH_adj x hxa
          have h2 := hdegG_ge4 x hxa
          have hc := commonNbrs_le_deg_sub_one G'.toActive a x hxa
          omega
      · exact hred1
    · -- deg(a) = 2: let u, w be the two neighbors of a
      have hpos : 0 < countFin (fun y => G'.adj a y) := by
        change 0 < deg G'.toActive a; omega
      obtain ⟨u, hu⟩ := (countFin_pos_iff _).mp hpos
      obtain ⟨w, hwu, hw⟩ := countFin_ge_two_exists_other (fun y => G'.adj a y) u
        (by change 2 ≤ deg G'.toActive a; omega)
      have hua : u ≠ a := fun heq => by subst heq; rw [G'.loopless] at hu; cases hu
      have hwa : w ≠ a := fun heq => by subst heq; rw [G'.loopless] at hw; cases hw
      have h_only_uw : ∀ x, G'.adj a x = true → x = u ∨ x = w := by
        intro x hx
        by_cases hxu : x = u
        · exact Or.inl hxu
        · by_cases hxw : x = w
          · exact Or.inr hxw
          · exfalso
            have hge3 : 3 ≤ deg G'.toActive a := by
              have hsub : countFin (fun y => decide (y = u) || decide (y = w) || decide (y = x)) ≤
                  deg G'.toActive a := by
                apply countFin_mono
                intro y hy
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hy
                rcases hy with (rfl | rfl) | rfl
                · exact hu
                · exact hw
                · exact hx
              have h3eq : countFin (fun y => decide (y = u) || decide (y = w) || decide (y = x)) = 3 := by
                have hs1 := countFin_split (fun y => decide (y = u) || decide (y = w) || decide (y = x))
                  (fun y => decide (y = x))
                have h1 : countFin (fun y => (decide (y = u) || decide (y = w) || decide (y = x)) && decide (y = x)) = 1 := by
                  rw [countFin_congr _ (fun y => decide (y = x)) (fun y => by by_cases h : y = x <;> simp [h])]
                  exact countFin_single x
                have h2 : countFin (fun y => (decide (y = u) || decide (y = w) || decide (y = x)) && !decide (y = x)) =
                    countFin (fun y => decide (y = u) || decide (y = w)) := by
                  apply countFin_congr; intro y
                  by_cases hyx : y = x
                  · subst hyx; simp [hxu, hxw]
                  · simp [hyx]
                have hs2 := countFin_split (fun y => decide (y = u) || decide (y = w)) (fun y => decide (y = w))
                have h3a : countFin (fun y => (decide (y = u) || decide (y = w)) && decide (y = w)) = 1 := by
                  rw [countFin_congr _ (fun y => decide (y = w)) (fun y => by by_cases h : y = w <;> simp [h])]
                  exact countFin_single w
                have h3b : countFin (fun y => (decide (y = u) || decide (y = w)) && !decide (y = w)) = 1 := by
                  rw [countFin_congr _ (fun y => decide (y = u)) (fun y => by
                    by_cases hyw : y = w
                    · subst hyw; simp [hwu]
                    · simp [hyw])]
                  exact countFin_single u
                omega
              omega
            omega
      cases huw_adj : G'.adj u w
      · -- u and w not adjacent: every active vertex in H has deg ≥ 4
        apply minDeg4_not_mod2_reducible H
        · exact ⟨u, by simp [H, reduceStep, hua, SimpleGraph.toActive]⟩
        · intro x hx_act
          have hne_a : x ≠ a := fun heq => by subst heq; simp [H, reduceStep] at hx_act
          cases hxa : G'.adj x a
          · exact hdegH_nonadj x hne_a hxa
          · have h1 := hdegH_adj x hxa
            have h2 := hdegG_ge4 x hxa
            have hc0 : commonNbrs G'.toActive a x = 0 := by
              apply countFin_eq_zero; intro y
              cases hya : G'.adj y a
              · simp [hya]
              · have hax : G'.adj a x = true := G'.symm x a ▸ hxa
                have hay : G'.adj a y = true := G'.symm y a ▸ hya
                rcases h_only_uw x hax with rfl | rfl <;>
                rcases h_only_uw y hay with rfl | rfl
                · simp [G'.loopless]
                · simp [huw_adj]
                · simp [G'.symm x y, huw_adj]
                · simp [G'.loopless]
            omega
        · exact hred1
      · -- u and w ARE adjacent: H deletes {u, w}, apply two_low_disjoint_indep_not_reducible
        have hHu_adj : ∀ y, H.adj u y = (G'.adj u y && !decide (y = a) && !decide (y = w)) := by
          intro y
          by_cases hya : y = a
          · subst y; simp [H, reduceStep]
          · by_cases hyu : y = u
            · subst y; simp [H, reduceStep, G'.loopless]
            · by_cases hyw : y = w
              · subst y
                have huw_ne : u ≠ w := Ne.symm hwu
                simp [H, reduceStep, hua, hwa, huw_ne, G'.symm a u ▸ hu, G'.symm a w ▸ hw, huw_adj]
              · have hya_f : G'.adj y a = false := by
                  cases h : G'.adj y a
                  · rfl
                  · rcases h_only_uw y (G'.symm y a ▸ h) with rfl | rfl
                    · exact absurd rfl hyu
                    · exact absurd rfl hyw
                have huy : u ≠ y := Ne.symm hyu
                simp [H, reduceStep, hua, hya, huy, hyw, hya_f]
        have hHw_adj : ∀ y, H.adj w y = (G'.adj w y && !decide (y = a) && !decide (y = u)) := by
          intro y
          by_cases hya : y = a
          · subst y; simp [H, reduceStep]
          · by_cases hyw : y = w
            · subst y; simp [H, reduceStep, G'.loopless]
            · by_cases hyu : y = u
              · subst y
                simp [H, reduceStep, hwa, hua, hwu, G'.symm a w ▸ hw, G'.symm a u ▸ hu,
                  G'.symm u w ▸ huw_adj]
              · have hya_f : G'.adj y a = false := by
                  cases h : G'.adj y a
                  · rfl
                  · rcases h_only_uw y (G'.symm y a ▸ h) with rfl | rfl
                    · exact absurd rfl hyu
                    · exact absurd rfl hyw
                have hwy : w ≠ y := Ne.symm hyw
                simp [H, reduceStep, hwa, hya, hwy, hyu, hya_f]
        -- Helper: edges outside {u, w} are unchanged
        have hH_orig_adj : ∀ x y, x ≠ a → y ≠ a → (x ≠ u ∧ x ≠ w) → H.adj x y = G'.adj x y := by
          intro x y hxa hya ⟨hxu, hxw⟩
          have hxa_f : G'.adj x a = false := by
            cases h : G'.adj x a
            · rfl
            · rcases h_only_uw x (G'.symm x a ▸ h) with rfl | rfl
              · exact absurd rfl hxu
              · exact absurd rfl hxw
          by_cases hxy : x = y
          · subst hxy; simp [H, reduceStep, G'.loopless]
          · simp [H, reduceStep, hxa, hya, hxy, hxa_f]
        apply two_low_disjoint_indep_not_reducible H u w (Ne.symm hwu)
        · simp [H, reduceStep, hua, SimpleGraph.toActive]
        · simp [H, reduceStep, hwa, SimpleGraph.toActive]
        · simp [hHu_adj]
        · have h1 := hdegH_adj u (G'.symm a u ▸ hu)
          have h2 := hdegG_ge4 u (G'.symm a u ▸ hu)
          have hc := commonNbrs_le_deg_sub_one G'.toActive a u (G'.toActive.symm a u ▸ hu)
          omega
        · have h1 := hdegH_adj w (G'.symm a w ▸ hw)
          have h2 := hdegG_ge4 w (G'.symm a w ▸ hw)
          have hc := commonNbrs_le_deg_sub_one G'.toActive a w (G'.toActive.symm a w ▸ hw)
          omega
        · -- N_H(u) is independent
          intro p q hpu hqu
          rw [H.symm, hHu_adj] at hpu hqu
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpu hqu
          have hpu_ne : p ≠ u := fun heq => by subst heq; rw [G'.loopless] at hpu; cases hpu.1.1
          rw [hH_orig_adj p q hpu.1.2 hqu.1.2 ⟨hpu_ne, hpu.2⟩]
          exact h3' p u q hpu.1.2 hua hqu.1.2 (G'.symm u p ▸ hpu.1.1) hqu.1.1
        · -- N_H(w) is independent
          intro p q hpw hqw
          rw [H.symm, hHw_adj] at hpw hqw
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpw hqw
          have hpw_ne : p ≠ w := fun heq => by subst heq; rw [G'.loopless] at hpw; cases hpw.1.1
          rw [hH_orig_adj p q hpw.1.2 hqw.1.2 ⟨hpw.2, hpw_ne⟩]
          exact h3' p w q hpw.1.2 hwa hqw.1.2 (G'.symm w p ▸ hpw.1.1) hqw.1.1
        · -- N_H(u) and N_H(w) are disjoint
          intro x hxu
          rw [H.symm, hHu_adj] at hxu
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hxu
          rw [H.symm, hHw_adj]
          have hbad : G'.adj w x = false :=
            G'.symm x w ▸ h3' x u w hxu.1.2 hua hwa (G'.symm u x ▸ hxu.1.1) huw_adj
          simp [hbad]
        · -- All other active vertices have deg ≥ 4
          intro x hxu hxw hx_act
          have hne_a : x ≠ a := fun heq => by subst heq; simp [H, reduceStep] at hx_act
          have hxa_f : G'.adj x a = false := by
            cases h : G'.adj x a
            · rfl
            · rcases h_only_uw x (G'.symm x a ▸ h) with rfl | rfl
              · exact absurd rfl hxu
              · exact absurd rfl hxw
          exact hdegH_nonadj x hne_a hxa_f
        · exact hred1
    · -- deg(a) = 3: check if any neighbor x of a has commonNbrs ≥ 2
      by_cases hex : ∃ w : Fin (n + 1), G'.adj w a = true ∧ 2 ≤ commonNbrs G'.toActive a w
      · obtain ⟨w, hwa_adj, hw_c2⟩ := hex
        have hwa : w ≠ a := fun heq => by subst heq; rw [G'.loopless] at hwa_adj; cases hwa_adj
        have hw_c_eq : commonNbrs G'.toActive a w = 2 := by
          have hc := commonNbrs_le_deg_sub_one G'.toActive a w hwa_adj
          omega
        -- Every OTHER neighbor y ≠ w of a MUST be adjacent to w in G'
        have h_all_nbrs_adj_w : ∀ y, G'.adj y a = true → y ≠ w → G'.adj w y = true := by
          intro y hya hyw
          cases hwy_f : G'.adj w y
          · exfalso
            -- Then commonNbrs ≤ deg(a) - 2 = 1 (neither w nor y is counted), contradiction!
            have hle1 : commonNbrs G'.toActive a w + 2 ≤ deg G'.toActive a := by
              have hsplit := countFin_split (fun z => G'.adj z a)
                (fun z => decide (z = w) || decide (z = y))
              have hdeg_eq : countFin (fun z => G'.adj z a) = deg G'.toActive a :=
                countFin_congr _ _ (fun z => G'.symm z a)
              have h2 : countFin (fun z => G'.adj z a && (decide (z = w) || decide (z = y))) = 2 := by
                have hs := countFin_split
                  (fun z => G'.adj z a && (decide (z = w) || decide (z = y)))
                  (fun z => decide (z = w))
                have ha1 : countFin (fun z => (G'.adj z a && (decide (z = w) || decide (z = y))) && decide (z = w)) = 1 := by
                  rw [countFin_congr _ (fun z => decide (z = w)) (fun z => by
                    by_cases h : z = w
                    · subst h; simp [hwa_adj]
                    · simp [h])]
                  exact countFin_single w
                have ha2 : countFin (fun z => (G'.adj z a && (decide (z = w) || decide (z = y))) && !decide (z = w)) = 1 := by
                  rw [countFin_congr _ (fun z => decide (z = y)) (fun z => by
                    by_cases hzw : z = w
                    · subst hzw; simp [Ne.symm hyw]
                    · by_cases hzy : z = y
                      · subst hzy; simp [hya, hyw]
                      · simp [hzw, hzy])]
                  exact countFin_single y
                omega
              have hmono : commonNbrs G'.toActive a w ≤
                  countFin (fun z => G'.adj z a && !(decide (z = w) || decide (z = y))) := by
                apply countFin_mono; intro z hz
                simp only [SimpleGraph.toActive_adj, Bool.and_eq_true] at hz ⊢
                refine ⟨hz.2, ?_⟩
                simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
                constructor
                · intro heq; subst heq; rw [G'.loopless] at hz; cases hz.1
                · intro heq; subst heq; rw [hwy_f] at hz; cases hz.1
              omega
            omega
          · rfl
        -- Apply one_low_indep_not_reducible to w!
        apply one_low_indep_not_reducible H w
        · simp [H, reduceStep, hwa, SimpleGraph.toActive]
        · have h1 := hdegH_adj w hwa_adj
          have h2 := hdegG_ge4 w hwa_adj
          omega
        · -- N_H(w) is an independent set in H
          intro p q hpw hqw
          have hpa : p ≠ a := fun heq => by subst heq; simp [H, reduceStep] at hpw
          have hqa : q ≠ a := fun heq => by subst heq; simp [H, reduceStep] at hqw
          have hpw_ne : p ≠ w := fun heq => by subst heq; simp [H, reduceStep] at hpw
          have hqw_ne : q ≠ w := fun heq => by subst heq; simp [H, reduceStep] at hqw
          have hpa_f : G'.adj p a = false := by
            cases h : G'.adj p a
            · rfl
            · have hGwp := h_all_nbrs_adj_w p h hpw_ne
              have hGpw : G'.adj p w = true := G'.symm w p ▸ hGwp
              simp [H, reduceStep, hpa, hwa, hpw_ne, h, hwa_adj, hGpw] at hpw
          have hqa_f : G'.adj q a = false := by
            cases h : G'.adj q a
            · rfl
            · have hGwq := h_all_nbrs_adj_w q h hqw_ne
              have hGqw : G'.adj q w = true := G'.symm w q ▸ hGwq
              simp [H, reduceStep, hqa, hwa, hqw_ne, h, hwa_adj, hGqw] at hqw
          have hGpw : G'.adj p w = true := by
            simpa [H, reduceStep, hpa, hwa, hpw_ne, hpa_f] using hpw
          have hGqw : G'.adj q w = true := by
            simpa [H, reduceStep, hqa, hwa, hqw_ne, hqa_f] using hqw
          by_cases hpq : p = q
          · subst hpq; simp [H, reduceStep]
          · simp [H, reduceStep, hpa, hqa, hpq, hpa_f]
            exact h3' p w q hpa hwa hqa hGpw (G'.symm q w ▸ hGqw)
        · -- Every other active vertex x ≠ w has deg H x ≥ 4
          intro x hxw hx_act
          have hxa : x ≠ a := fun heq => by subst heq; simp [H, reduceStep] at hx_act
          cases hxa_adj : G'.adj x a
          · exact hdegH_nonadj x hxa hxa_adj
          · have h1 := hdegH_adj x hxa_adj
            have h2 := hdegG_ge4 x hxa_adj
            -- x can only be adjacent to w inside N(a) (no triangles!), so commonNbrs a x ≤ 1
            have hcx : commonNbrs G'.toActive a x ≤ 1 := by
              calc commonNbrs G'.toActive a x
                  ≤ countFin (fun y => decide (y = w)) := by
                    apply countFin_mono; intro y hy
                    simp only [SimpleGraph.toActive_adj, Bool.and_eq_true] at hy
                    simp only [decide_eq_true_eq]
                    by_cases hyw : y = w
                    · exact hyw
                    · exfalso
                      have hya : y ≠ a := fun heq => by
                        subst heq; rw [G'.loopless] at hy; cases hy.2
                      have hGwx := h_all_nbrs_adj_w x hxa_adj hxw
                      have hGwy := h_all_nbrs_adj_w y hy.2 hyw
                      have hbad := h3' x w y hxa hwa hya (G'.symm w x ▸ hGwx) hGwy
                      rw [hy.1] at hbad; cases hbad
                _ = 1 := countFin_single w
            omega
        · exact hred1
      · -- No neighbor of a has commonNbrs ≥ 2: every active vertex in H has deg ≥ 4!
        apply minDeg4_not_mod2_reducible H
        · refine ⟨Fin.castAdd 1 ⟨0, hne⟩, ?_⟩
          have hne_a : Fin.castAdd 1 ⟨0, hne⟩ ≠ a := by
            intro heq
            have hv : (0 : Nat) = n := congrArg Fin.val heq
            omega
          simp only [H, reduceStep, SimpleGraph.toActive, beq_iff_eq, hne_a, ↓reduceIte]
        · intro x hx_act
          have hxa : x ≠ a := fun heq => by subst heq; simp [H, reduceStep] at hx_act
          cases hxa_adj : G'.adj x a
          · exact hdegH_nonadj x hxa hxa_adj
          · have h1 := hdegH_adj x hxa_adj
            have h2 := hdegG_ge4 x hxa_adj
            have hcx : commonNbrs G'.toActive a x ≤ 1 := by
              by_cases hge : 2 ≤ commonNbrs G'.toActive a x
              · exact absurd ⟨x, hxa_adj, hge⟩ hex
              · omega
            omega
        · exact hred1

/-! ## 7. Double-Sum Helpers & Edge / Cut-Edge Definitions -/

theorem list_sum_map_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_sum_map_mono {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem list_sum_map_zero {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_sum_map_if_const {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    (l.map (fun x => if p x then c else 0)).sum = l.countP p * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases p a
    · simp
    · simp [Nat.add_mul, Nat.add_comm]

theorem list_sum_map_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum =
    (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    apply list_sum_map_zero
    intro b _; rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_map_add]

theorem sumFin_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g :=
  list_sum_map_congr _ _ _ (fun x _ => h x)

theorem sumFin_mono {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g :=
  list_sum_map_mono _ _ _ (fun x _ => h x)

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g :=
  list_sum_map_add _ _ _

theorem sumFin_zero {n : Nat} (f : Fin n → Nat) (h : ∀ i, f i = 0) :
    sumFin f = 0 :=
  list_sum_map_zero _ _ (fun x _ => h x)

theorem sumFin_if_const {n : Nat} (p : Fin n → Bool) (c : Nat) :
    sumFin (fun i => if p i then c else 0) = countFin p * c :=
  list_sum_map_if_const _ _ _

theorem sumFin_swap {n m : Nat} (f : Fin n → Fin m → Nat) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) :=
  list_sum_map_swap _ _ _

theorem sumFin_count_indicator {n : Nat} (p : Fin n → Bool) :
    sumFin (fun i => if p i then 1 else 0) = countFin p := by
  rw [sumFin_if_const, Nat.mul_one]

theorem sumFin_pair_count {n : Nat} (p q : Fin n → Bool) :
    sumFin (fun u => countFin (fun w => p u && q w)) = countFin p * countFin q := by
  have h : sumFin (fun u => countFin (fun w => p u && q w)) =
      sumFin (fun u => if p u then countFin q else 0) := by
    apply sumFin_congr; intro u
    cases hpu : p u
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact countFin_eq_zero _ (fun _ => rfl)
    · simp only [Bool.true_and, ↓reduceIte]
  rw [h, sumFin_if_const]

theorem sumFin_pair_distinct_count {n : Nat} (p : Fin n → Bool) :
    sumFin (fun u => countFin (fun w => p u && p w && !decide (u = w))) =
      countFin p * (countFin p - 1) := by
  have h : sumFin (fun u => countFin (fun w => p u && p w && !decide (u = w))) =
      sumFin (fun u => if p u then countFin p - 1 else 0) := by
    apply sumFin_congr; intro u
    cases hpu : p u
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact countFin_eq_zero _ (fun _ => rfl)
    · simp only [Bool.true_and, ↓reduceIte]
      have hs := countFin_split p (fun w => decide (w = u))
      have h1 : countFin (fun w => p w && decide (w = u)) = 1 := by
        rw [countFin_congr _ (fun w => decide (w = u)) (fun w => by
          by_cases hwu : w = u
          · subst hwu; simp [hpu]
          · simp [hwu])]
        exact countFin_single u
      have h2 : countFin (fun w => p w && !decide (u = w)) =
          countFin (fun w => p w && !decide (w = u)) := by
        apply countFin_congr; intro w
        by_cases hwu : w = u
        · subst hwu; simp
        · simp [hwu, Ne.symm hwu]
      omega
  rw [h, sumFin_if_const]

theorem sumFin_diff_le {n : Nat} (P Q : Fin n → Fin n → Bool) :
    sumFin (fun u => countFin (fun w => P u w)) ≤
      sumFin (fun u => countFin (fun w => Q u w)) +
      sumFin (fun u => countFin (fun w => P u w && !Q u w)) := by
  rw [← sumFin_add]
  apply sumFin_mono; intro u
  have hs := countFin_split (fun w => P u w) (fun w => Q u w)
  have hm : countFin (fun w => P u w && Q u w) ≤ countFin (fun w => Q u w) :=
    countFin_mono _ _ (fun w hw => (Bool.and_eq_true _ _ |>.mp hw).2)
  omega

/-- Helper: `countFin` on `Fin n` embedded via `Fin.castAdd k` is ≤ `countFin` on `Fin (n + k)`. -/
theorem countFin_castAdd_le {n k : Nat} (p : Fin (n + k) → Bool) :
    countFin (fun u : Fin n => p (Fin.castAdd k u)) ≤ countFin p := by
  unfold countFin
  have hfin : List.finRange (n + k) =
      (List.finRange n).map (Fin.castAdd k) ++ (List.finRange k).map (Fin.natAdd n) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_finRange] at h1
      by_cases hi : i < n
      · rw [List.getElem_append_left (by simp [hi])]
        simp [Fin.castAdd]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [Fin.natAdd]
        omega
  rw [hfin, List.countP_append, List.countP_map]
  exact Nat.le_add_right _ _

theorem countFin_all_true (n : Nat) : countFin (fun _ : Fin n => true) = n := by
  unfold countFin
  have h : ∀ l : List (Fin n), l.countP (fun _ => true) = l.length := by
    intro l; induction l with
    | nil => simp
    | cons _ t ih => simp [ih]
  rw [h, List.length_finRange]

/-- Number of undirected edges of `G : SimpleGraph n`. -/
def numEdges {n : Nat} (G : SimpleGraph n) : Nat :=
  sumFin (fun u => countFin (fun w => G.adj u w && decide (u.val < w.val)))

/-- Number of directed edges of `G : SimpleGraph n`. -/
def dirEdges {n : Nat} (G : SimpleGraph n) : Nat :=
  sumFin (fun u => countFin (fun w => G.adj u w))

/-- Number of undirected cut edges of `G : SimpleGraph n` across bipartition `L`. -/
def cutEdges {n : Nat} (G : SimpleGraph n) (L : Fin n → Bool) : Nat :=
  sumFin (fun u => countFin (fun w => G.adj u w && (L u != L w) && decide (u.val < w.val)))

/-- Number of directed cut edges of `G : SimpleGraph n` across bipartition `L`. -/
def dirCutEdges {n : Nat} (G : SimpleGraph n) (L : Fin n → Bool) : Nat :=
  sumFin (fun u => countFin (fun w => G.adj u w && (L u != L w)))

/-- Generic handshaking lemma: for any symmetric loopless boolean relation `R`,
    `2 * (pairs with u < w) = (all ordered pairs)`. -/
theorem two_mul_upper_pairs {n : Nat} (R : Fin n → Fin n → Bool)
    (hsymm : ∀ u w, R u w = R w u) (hloop : ∀ u, R u u = false) :
    2 * sumFin (fun u => countFin (fun w => R u w && decide (u.val < w.val))) =
      sumFin (fun u => countFin (fun w => R u w)) := by
  have hsplit : sumFin (fun u => countFin (fun w => R u w)) =
      sumFin (fun u => countFin (fun w => R u w && decide (u.val < w.val))) +
      sumFin (fun u => countFin (fun w => R u w && !decide (u.val < w.val))) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    exact countFin_split (fun w => R u w) (fun w => decide (u.val < w.val))
  have hlower_eq : sumFin (fun u => countFin (fun w => R u w && !decide (u.val < w.val))) =
      sumFin (fun u => countFin (fun w => R u w && decide (u.val < w.val))) := by
    have h1 : sumFin (fun u => countFin (fun w => R u w && !decide (u.val < w.val))) =
        sumFin (fun u => sumFin (fun w => if R u w && decide (w.val < u.val) then 1 else 0)) := by
      apply sumFin_congr; intro u
      rw [sumFin_count_indicator]
      apply countFin_congr; intro w
      by_cases huw : u = w
      · subst huw; simp [hloop]
      · have hne : u.val ≠ w.val := fun h => huw (Fin.ext h)
        by_cases hlt : u.val < w.val
        · have hgt : ¬ w.val < u.val := by omega
          simp [hlt, hgt]
        · have hgt : w.val < u.val := by omega
          simp [hlt, hgt]
    rw [h1, sumFin_swap]
    apply sumFin_congr; intro u
    rw [sumFin_count_indicator]
    apply countFin_congr; intro w
    rw [hsymm w u]
  omega

theorem two_mul_numEdges {n : Nat} (G : SimpleGraph n) :
    2 * numEdges G = dirEdges G :=
  two_mul_upper_pairs G.adj G.symm G.loopless

theorem two_mul_cutEdges {n : Nat} (G : SimpleGraph n) (L : Fin n → Bool) :
    2 * cutEdges G L = dirCutEdges G L := by
  apply two_mul_upper_pairs (fun u w => G.adj u w && (L u != L w))
  · intro u w
    rw [G.symm u w]
    cases L u <;> cases L w <;> rfl
  · intro u; simp [G.loopless]

/-! ## 8. Theorem 4 — Universal Edge-Potential Lower Bound -/

/-- Number of active original vertices (`Fin n`) in `H : ActiveGraph (n + k)`. -/
def activeOrig {n k : Nat} (H : ActiveGraph (n + k)) : Nat :=
  countFin (fun u : Fin n => H.active (Fin.castAdd k u))

/-- Number of active ancilla vertices (`Fin k`) in `H : ActiveGraph (n + k)`. -/
def activeAnc {n k : Nat} (H : ActiveGraph (n + k)) : Nat :=
  countFin (fun a : Fin k => H.active (Fin.natAdd n a))

/-- Number of directed edges of `H` with both endpoints in `Fin n`. -/
def dirOrigEdges {n k : Nat} (H : ActiveGraph (n + k)) : Nat :=
  sumFin (fun u : Fin n => countFin (fun w : Fin n => H.adj (Fin.castAdd k u) (Fin.castAdd k w)))

theorem castAdd_inj {n k : Nat} {u w : Fin n} (h : Fin.castAdd k u = Fin.castAdd k w) :
    u = w := by
  apply Fin.ext
  have hv : (Fin.castAdd k u).val = (Fin.castAdd k w).val := congrArg Fin.val h
  simpa [Fin.castAdd] using hv

theorem activeOrig_step_orig {n k : Nat} (H : ActiveGraph (n + k)) (v0 : Fin n)
    (hact : H.active (Fin.castAdd k v0) = true) :
    activeOrig H = activeOrig (reduceStep H (Fin.castAdd k v0)) + 1 := by
  have hupd := countFin_upd
    (fun u : Fin n => H.active (Fin.castAdd k u))
    (fun u : Fin n => (reduceStep H (Fin.castAdd k v0)).active (Fin.castAdd k u))
    v0
    (fun u huv => by
      have hne : Fin.castAdd k u ≠ Fin.castAdd k v0 := fun h => huv (castAdd_inj h)
      simp [reduceStep, hne])
  dsimp only at hupd
  simp only [reduceStep, beq_self_eq_true, ↓reduceIte, hact, Bool.false_eq_true] at hupd
  unfold activeOrig
  dsimp only [reduceStep] at hupd ⊢
  omega

theorem activeAnc_step_orig {n k : Nat} (H : ActiveGraph (n + k)) (v0 : Fin n) :
    activeAnc H = activeAnc (reduceStep H (Fin.castAdd k v0)) := by
  apply countFin_congr; intro a
  have hne : Fin.natAdd n a ≠ Fin.castAdd k v0 := by
    intro h
    have hv : n + a.val = v0.val := congrArg Fin.val h
    omega
  simp [reduceStep, hne]

theorem activeOrig_step_anc {n k : Nat} (H : ActiveGraph (n + k)) (a0 : Fin k) :
    activeOrig H = activeOrig (reduceStep H (Fin.natAdd n a0)) := by
  apply countFin_congr; intro u
  have hne : Fin.castAdd k u ≠ Fin.natAdd n a0 := by
    intro h
    have hv : u.val = n + a0.val := congrArg Fin.val h
    omega
  simp [reduceStep, hne]

theorem activeAnc_step_anc {n k : Nat} (H : ActiveGraph (n + k)) (a0 : Fin k)
    (hact : H.active (Fin.natAdd n a0) = true) :
    activeAnc H = activeAnc (reduceStep H (Fin.natAdd n a0)) + 1 := by
  have hupd := countFin_upd
    (fun a : Fin k => H.active (Fin.natAdd n a))
    (fun a : Fin k => (reduceStep H (Fin.natAdd n a0)).active (Fin.natAdd n a))
    a0
    (fun a ha => by
      have hne : Fin.natAdd n a ≠ Fin.natAdd n a0 := by
        intro h
        have hv : n + a.val = n + a0.val := congrArg Fin.val h
        exact ha (Fin.ext (by omega))
      simp [reduceStep, hne])
  dsimp only at hupd
  simp only [reduceStep, beq_self_eq_true, ↓reduceIte, hact, Bool.false_eq_true] at hupd
  unfold activeAnc
  dsimp only [reduceStep] at hupd ⊢
  omega

/-- Helper: split any `v : Fin (n + k)` into either `Fin.castAdd k v0` or `Fin.natAdd n a0`. -/
theorem fin_add_cases {n k : Nat} (v : Fin (n + k)) :
    (∃ v0 : Fin n, Fin.castAdd k v0 = v) ∨ (∃ a0 : Fin k, Fin.natAdd n a0 = v) := by
  by_cases h : v.val < n
  · exact Or.inl ⟨⟨v.val, h⟩, Fin.ext rfl⟩
  · have ha : v.val - n < k := by omega
    refine Or.inr ⟨⟨v.val - n, ha⟩, Fin.ext ?_⟩
    simp only [Fin.natAdd]; omega

theorem dirOrigEdges_step_anc {n k : Nat} (H : ActiveGraph (n + k)) (a0 : Fin k)
    (hdeg : deg H (Fin.natAdd n a0) ≤ 3) :
    dirOrigEdges H ≤ dirOrigEdges (reduceStep H (Fin.natAdd n a0)) + 6 := by
  let v := Fin.natAdd n a0
  let H' := reduceStep H v
  have hdiff : dirOrigEdges H ≤ dirOrigEdges H' +
      sumFin (fun u : Fin n => countFin (fun w : Fin n =>
        H.adj (Fin.castAdd k u) (Fin.castAdd k w) && !H'.adj (Fin.castAdd k u) (Fin.castAdd k w))) :=
    sumFin_diff_le
      (fun u w : Fin n => H.adj (Fin.castAdd k u) (Fin.castAdd k w))
      (fun u w : Fin n => H'.adj (Fin.castAdd k u) (Fin.castAdd k w))
  let p : Fin n → Bool := fun u => H.adj (Fin.castAdd k u) v
  have hbound : sumFin (fun u : Fin n => countFin (fun w : Fin n =>
      H.adj (Fin.castAdd k u) (Fin.castAdd k w) && !H'.adj (Fin.castAdd k u) (Fin.castAdd k w))) ≤
      countFin p * (countFin p - 1) := by
    rw [← sumFin_pair_distinct_count p]
    apply sumFin_mono; intro u
    apply countFin_mono; intro w hw
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
    have hu_ne_v : Fin.castAdd k u ≠ v := by
      intro h; have hv : u.val = n + a0.val := congrArg Fin.val h; omega
    have hw_ne_v : Fin.castAdd k w ≠ v := by
      intro h; have hv : w.val = n + a0.val := congrArg Fin.val h; omega
    have huw : u ≠ w := by
      intro heq; subst heq; rw [H.loopless] at hw; cases hw.1
    have huw' : Fin.castAdd k u ≠ Fin.castAdd k w := fun h => huw (castAdd_inj h)
    have h2 := hw.2
    simp [H', reduceStep, hu_ne_v, hw_ne_v, huw'] at h2
    split at h2
    · rename_i hnv
      simp only [p, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨⟨hnv.1, hnv.2⟩, huw⟩
    · rw [hw.1] at h2; cases h2
  have hp_le : countFin p ≤ 3 := by
    have hle : countFin p ≤ deg H (Fin.natAdd n a0) := by
      calc countFin p
          ≤ countFin (fun x => H.adj x v) := countFin_castAdd_le (fun x => H.adj x v)
        _ = deg H (Fin.natAdd n a0) := countFin_congr _ _ (fun x => H.symm x v)
    omega
  have hmul : countFin p * (countFin p - 1) ≤ 6 := by
    have : countFin p = 0 ∨ countFin p = 1 ∨ countFin p = 2 ∨ countFin p = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  change dirOrigEdges H ≤ dirOrigEdges H' + 6
  omega

theorem dirOrigEdges_step_orig {n k : Nat} (H : ActiveGraph (n + k)) (v0 : Fin n)
    (hdeg : deg H (Fin.castAdd k v0) ≤ 3) :
    dirOrigEdges H ≤ dirOrigEdges (reduceStep H (Fin.castAdd k v0)) + 12 := by
  let v := Fin.castAdd k v0
  let H' := reduceStep H v
  have hdiff : dirOrigEdges H ≤ dirOrigEdges H' +
      sumFin (fun u : Fin n => countFin (fun w : Fin n =>
        H.adj (Fin.castAdd k u) (Fin.castAdd k w) && !H'.adj (Fin.castAdd k u) (Fin.castAdd k w))) :=
    sumFin_diff_le
      (fun u w : Fin n => H.adj (Fin.castAdd k u) (Fin.castAdd k w))
      (fun u w : Fin n => H'.adj (Fin.castAdd k u) (Fin.castAdd k w))
  let p : Fin n → Bool := fun u => H.adj (Fin.castAdd k u) v
  have hbound : sumFin (fun u : Fin n => countFin (fun w : Fin n =>
      H.adj (Fin.castAdd k u) (Fin.castAdd k w) && !H'.adj (Fin.castAdd k u) (Fin.castAdd k w))) ≤
      countFin p + countFin p + countFin p * (countFin p - 1) := by
    have hstep1 : sumFin (fun u : Fin n => countFin (fun w : Fin n =>
        H.adj (Fin.castAdd k u) (Fin.castAdd k w) && !H'.adj (Fin.castAdd k u) (Fin.castAdd k w))) ≤
      sumFin (fun u : Fin n => countFin (fun w : Fin n =>
        (decide (u = v0) && p w) || (decide (w = v0) && p u) || (p u && p w && !decide (u = w)))) := by
      apply sumFin_mono; intro u
      apply countFin_mono; intro w hw
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
      by_cases huv : u = v0
      · subst huv
        have hpw : p w = true := by
          change H.adj (Fin.castAdd k w) v = true
          rw [H.symm]; exact hw.1
        simp [hpw]
      · by_cases hwv : w = v0
        · subst hwv
          have hpu : p u = true := hw.1
          simp [hpu]
        · have hu_ne_v : Fin.castAdd k u ≠ v := fun h => huv (castAdd_inj h)
          have hw_ne_v : Fin.castAdd k w ≠ v := fun h => hwv (castAdd_inj h)
          have huw : u ≠ w := fun heq => by subst heq; rw [H.loopless] at hw; cases hw.1
          have huw' : Fin.castAdd k u ≠ Fin.castAdd k w := fun h => huw (castAdd_inj h)
          have h2 := hw.2
          simp [H', reduceStep, hu_ne_v, hw_ne_v, huw'] at h2
          split at h2
          · rename_i hnv
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
            right; exact ⟨⟨hnv.1, hnv.2⟩, huw⟩
          · rw [hw.1] at h2; cases h2
    have hstep2 : sumFin (fun u : Fin n => countFin (fun w : Fin n =>
        (decide (u = v0) && p w) || (decide (w = v0) && p u) || (p u && p w && !decide (u = w)))) ≤
      sumFin (fun u : Fin n => countFin (fun w : Fin n => decide (u = v0) && p w)) +
      sumFin (fun u : Fin n => countFin (fun w : Fin n => decide (w = v0) && p u)) +
      sumFin (fun u : Fin n => countFin (fun w : Fin n => p u && p w && !decide (u = w))) := by
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_mono; intro u
      have h1 := countFin_or_le (fun w => (decide (u = v0) && p w) || (decide (w = v0) && p u))
        (fun w => p u && p w && !decide (u = w))
      have h2 := countFin_or_le (fun w => decide (u = v0) && p w) (fun w => decide (w = v0) && p u)
      omega
    have ht1 : sumFin (fun u : Fin n => countFin (fun w : Fin n => decide (u = v0) && p w)) =
        countFin p := by
      rw [sumFin_pair_count (fun u => decide (u = v0)) p, countFin_single, Nat.one_mul]
    have ht2 : sumFin (fun u : Fin n => countFin (fun w : Fin n => decide (w = v0) && p u)) =
        countFin p := by
      have heq : sumFin (fun u : Fin n => countFin (fun w : Fin n => decide (w = v0) && p u)) =
          sumFin (fun u : Fin n => countFin (fun w : Fin n => p u && decide (w = v0))) := by
        apply sumFin_congr; intro u; apply countFin_congr; intro w; exact Bool.and_comm _ _
      rw [heq, sumFin_pair_count p (fun w => decide (w = v0)), countFin_single, Nat.mul_one]
    have ht3 := sumFin_pair_distinct_count p
    omega
  have hp_le : countFin p ≤ 3 := by
    have hle : countFin p ≤ deg H (Fin.castAdd k v0) := by
      calc countFin p
          ≤ countFin (fun x => H.adj x v) := countFin_castAdd_le (fun x => H.adj x v)
        _ = deg H (Fin.castAdd k v0) := countFin_congr _ _ (fun x => H.symm x v)
    omega
  have hmul : countFin p + countFin p + countFin p * (countFin p - 1) ≤ 12 := by
    have : countFin p = 0 ∨ countFin p = 1 ∨ countFin p = 2 ∨ countFin p = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  change dirOrigEdges H ≤ dirOrigEdges H' + 12
  omega

theorem dirOrigEdges_le_of_reducible {n k : Nat} (H : ActiveGraph (n + k))
    (hred : Mod2Reducible H) :
    dirOrigEdges H ≤ 12 * activeOrig H + 6 * activeAnc H := by
  induction hred with
  | empty H hemp =>
    have hzero : dirOrigEdges H = 0 := by
      apply sumFin_zero; intro u
      apply countFin_eq_zero; intro w
      cases h : H.adj (Fin.castAdd k u) (Fin.castAdd k w)
      · rfl
      · have hact := H.adj_active_left _ _ h
        rw [hemp] at hact; cases hact
    omega
  | step H v hv_act hv_deg _ ih =>
    rcases fin_add_cases v with ⟨v0, rfl⟩ | ⟨a0, rfl⟩
    · have h1 := dirOrigEdges_step_orig H v0 hv_deg
      have h2 := activeOrig_step_orig H v0 hv_act
      have h3 := activeAnc_step_orig H v0
      omega
    · have h1 := dirOrigEdges_step_anc H a0 hv_deg
      have h2 := activeOrig_step_anc H a0
      have h3 := activeAnc_step_anc H a0 hv_act
      omega

/-- **Theorem 4 (Universal Edge-Potential Lower Bound)**:
    If `G` on `n` vertices is `k`-ancilla unlockable, then `numEdges G ≤ 6 * n + 3 * k`. -/
theorem edge_potential_lower_bound {n k : Nat} (G : SimpleGraph n)
    (h : AncillaUnlockable G k) :
    numEdges G ≤ 6 * n + 3 * k := by
  obtain ⟨G', hind, hred⟩ := h
  have hbound := dirOrigEdges_le_of_reducible G'.toActive hred
  have hdir : dirOrigEdges G'.toActive = dirEdges G := by
    apply sumFin_congr; intro u
    apply countFin_congr; intro w
    exact hind u w
  have horig : activeOrig G'.toActive = n := countFin_all_true n
  have hanc : activeAnc G'.toActive = k := countFin_all_true k
  have htwo := two_mul_numEdges G
  omega

/-! ## 9. Theorem 5 — Universal Max-Cut Potential Lower Bound -/

/-- Number of directed cut edges of `H` with both endpoints in `Fin n` across bipartition `L`. -/
def dirOrigCutEdges {n k : Nat} (H : ActiveGraph (n + k)) (L : Fin n → Bool) : Nat :=
  sumFin (fun u : Fin n => countFin (fun w : Fin n =>
    H.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)))

theorem dirOrigCutEdges_step_anc {n k : Nat} (H : ActiveGraph (n + k)) (L : Fin n → Bool)
    (a0 : Fin k) (hdeg : deg H (Fin.natAdd n a0) ≤ 3) :
    dirOrigCutEdges H L ≤ dirOrigCutEdges (reduceStep H (Fin.natAdd n a0)) L + 4 := by
  let v := Fin.natAdd n a0
  let H' := reduceStep H v
  have hdiff : dirOrigCutEdges H L ≤ dirOrigCutEdges H' L +
      sumFin (fun u : Fin n => countFin (fun w : Fin n =>
        (H.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)) &&
        !(H'.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)))) :=
    sumFin_diff_le
      (fun u w : Fin n => H.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w))
      (fun u w : Fin n => H'.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w))
  let pT : Fin n → Bool := fun u => H.adj (Fin.castAdd k u) v && L u
  let pF : Fin n → Bool := fun u => H.adj (Fin.castAdd k u) v && !(L u)
  have hbound : sumFin (fun u : Fin n => countFin (fun w : Fin n =>
      (H.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)) &&
      !(H'.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)))) ≤
      countFin pT * countFin pF + countFin pF * countFin pT := by
    rw [← sumFin_pair_count pT pF, ← sumFin_pair_count pF pT, ← sumFin_add]
    apply sumFin_mono; intro u
    calc countFin (fun w : Fin n =>
          (H.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)) &&
          !(H'.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)))
        ≤ countFin (fun w : Fin n => (pT u && pF w) || (pF u && pT w)) := by
          apply countFin_mono; intro w hw
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
          have hcut : (L u != L w) = true := hw.1.2
          have hH'f : H'.adj (Fin.castAdd k u) (Fin.castAdd k w) = false := by
            cases h : H'.adj (Fin.castAdd k u) (Fin.castAdd k w)
            · rfl
            · rw [h, hcut] at hw; cases hw.2
          have hu_ne_v : Fin.castAdd k u ≠ v := by
            intro h; have hv : u.val = n + a0.val := congrArg Fin.val h; omega
          have hw_ne_v : Fin.castAdd k w ≠ v := by
            intro h; have hv : w.val = n + a0.val := congrArg Fin.val h; omega
          have huw : u ≠ w := fun heq => by subst heq; rw [H.loopless] at hw; cases hw.1.1
          have huw' : Fin.castAdd k u ≠ Fin.castAdd k w := fun h => huw (castAdd_inj h)
          simp [H', reduceStep, hu_ne_v, hw_ne_v, huw'] at hH'f
          split at hH'f
          · rename_i hnv
            cases hLu : L u <;> cases hLw : L w
            · rw [hLu, hLw] at hcut; cases hcut
            · simp [pT, pF, hLu, hLw, hnv.1, hnv.2]
            · simp [pT, pF, hLu, hLw, hnv.1, hnv.2]
            · rw [hLu, hLw] at hcut; cases hcut
          · rw [hw.1.1] at hH'f; cases hH'f
      _ ≤ countFin (fun w => pT u && pF w) + countFin (fun w => pF u && pT w) :=
          countFin_or_le _ _
  have hab : countFin pT + countFin pF ≤ 3 := by
    have hsp : countFin (fun u : Fin n => H.adj (Fin.castAdd k u) v) =
        countFin pT + countFin pF :=
      countFin_split (fun u : Fin n => H.adj (Fin.castAdd k u) v) L
    have hle : countFin (fun u : Fin n => H.adj (Fin.castAdd k u) v) ≤ deg H (Fin.natAdd n a0) := by
      calc countFin (fun u : Fin n => H.adj (Fin.castAdd k u) v)
          ≤ countFin (fun x => H.adj x v) := countFin_castAdd_le (fun x => H.adj x v)
        _ = deg H (Fin.natAdd n a0) := countFin_congr _ _ (fun x => H.symm x v)
    omega
  have hprod : countFin pT * countFin pF + countFin pF * countFin pT ≤ 4 := by
    have ha : countFin pT = 0 ∨ countFin pT = 1 ∨ countFin pT = 2 ∨ countFin pT = 3 := by omega
    rcases ha with ha | ha | ha | ha <;>
    (have hb : countFin pF = 0 ∨ countFin pF = 1 ∨ countFin pF = 2 ∨ countFin pF = 3 := by omega;
     rcases hb with hb | hb | hb | hb <;> rw [ha, hb] at hab ⊢ <;> omega)
  change dirOrigCutEdges H L ≤ dirOrigCutEdges H' L + 4
  omega

theorem dirOrigCutEdges_step_orig {n k : Nat} (H : ActiveGraph (n + k)) (L : Fin n → Bool)
    (v0 : Fin n) (hdeg : deg H (Fin.castAdd k v0) ≤ 3) :
    dirOrigCutEdges H L ≤ dirOrigCutEdges (reduceStep H (Fin.castAdd k v0)) L + 8 := by
  let v := Fin.castAdd k v0
  let H' := reduceStep H v
  have hdiff : dirOrigCutEdges H L ≤ dirOrigCutEdges H' L +
      sumFin (fun u : Fin n => countFin (fun w : Fin n =>
        (H.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)) &&
        !(H'.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)))) :=
    sumFin_diff_le
      (fun u w : Fin n => H.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w))
      (fun u w : Fin n => H'.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w))
  let pT : Fin n → Bool := fun u => H.adj (Fin.castAdd k u) v && L u
  let pF : Fin n → Bool := fun u => H.adj (Fin.castAdd k u) v && !(L u)
  let pOpp : Fin n → Bool := fun u => H.adj (Fin.castAdd k u) v && (L u != L v0)
  have hbound : sumFin (fun u : Fin n => countFin (fun w : Fin n =>
      (H.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)) &&
      !(H'.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)))) ≤
      countFin pOpp + countFin pOpp + (countFin pT * countFin pF + countFin pF * countFin pT) := by
    have hstep1 : sumFin (fun u : Fin n => countFin (fun w : Fin n =>
        (H.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)) &&
        !(H'.adj (Fin.castAdd k u) (Fin.castAdd k w) && (L u != L w)))) ≤
      sumFin (fun u : Fin n => countFin (fun w : Fin n =>
        ((decide (u = v0) && pOpp w) || (decide (w = v0) && pOpp u)) ||
        ((pT u && pF w) || (pF u && pT w)))) := by
      apply sumFin_mono; intro u
      apply countFin_mono; intro w hw
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
      have hcut : (L u != L w) = true := hw.1.2
      by_cases huv : u = v0
      · subst huv
        have hcut' : (L w != L u) = true := by
          cases h1 : L u <;> cases h2 : L w <;> simp [h1, h2] at hcut ⊢
        have hwv : H.adj (Fin.castAdd k w) v = true := by
          rw [H.symm]; exact hw.1.1
        simp [pOpp, hwv, hcut']
      · by_cases hwv : w = v0
        · subst hwv
          have huv' : H.adj (Fin.castAdd k u) v = true := hw.1.1
          simp [pOpp, huv', hcut]
        · have hH'f : H'.adj (Fin.castAdd k u) (Fin.castAdd k w) = false := by
            cases h : H'.adj (Fin.castAdd k u) (Fin.castAdd k w)
            · rfl
            · rw [h, hcut] at hw; cases hw.2
          have hu_ne_v : Fin.castAdd k u ≠ v := fun h => huv (castAdd_inj h)
          have hw_ne_v : Fin.castAdd k w ≠ v := fun h => hwv (castAdd_inj h)
          have huw : u ≠ w := fun heq => by subst heq; rw [H.loopless] at hw; cases hw.1.1
          have huw' : Fin.castAdd k u ≠ Fin.castAdd k w := fun h => huw (castAdd_inj h)
          simp [H', reduceStep, hu_ne_v, hw_ne_v, huw'] at hH'f
          split at hH'f
          · rename_i hnv
            cases hLu : L u <;> cases hLw : L w
            · rw [hLu, hLw] at hcut; cases hcut
            · simp [pT, pF, hLu, hLw, hnv.1, hnv.2]
            · simp [pT, pF, hLu, hLw, hnv.1, hnv.2]
            · rw [hLu, hLw] at hcut; cases hcut
          · rw [hw.1.1] at hH'f; cases hH'f
    have hstep2 : sumFin (fun u : Fin n => countFin (fun w : Fin n =>
        ((decide (u = v0) && pOpp w) || (decide (w = v0) && pOpp u)) ||
        ((pT u && pF w) || (pF u && pT w)))) ≤
      sumFin (fun u : Fin n => countFin (fun w : Fin n => decide (u = v0) && pOpp w)) +
      sumFin (fun u : Fin n => countFin (fun w : Fin n => decide (w = v0) && pOpp u)) +
      (sumFin (fun u : Fin n => countFin (fun w : Fin n => pT u && pF w)) +
       sumFin (fun u : Fin n => countFin (fun w : Fin n => pF u && pT w))) := by
      rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
      apply sumFin_mono; intro u
      have h1 := countFin_or_le
        (fun w => (decide (u = v0) && pOpp w) || (decide (w = v0) && pOpp u))
        (fun w => (pT u && pF w) || (pF u && pT w))
      have h2 := countFin_or_le (fun w => decide (u = v0) && pOpp w)
        (fun w => decide (w = v0) && pOpp u)
      have h3 := countFin_or_le (fun w => pT u && pF w) (fun w => pF u && pT w)
      omega
    have ht1 : sumFin (fun u : Fin n => countFin (fun w : Fin n => decide (u = v0) && pOpp w)) =
        countFin pOpp := by
      rw [sumFin_pair_count (fun u => decide (u = v0)) pOpp, countFin_single, Nat.one_mul]
    have ht2 : sumFin (fun u : Fin n => countFin (fun w : Fin n => decide (w = v0) && pOpp u)) =
        countFin pOpp := by
      have heq : sumFin (fun u : Fin n => countFin (fun w : Fin n => decide (w = v0) && pOpp u)) =
          sumFin (fun u : Fin n => countFin (fun w : Fin n => pOpp u && decide (w = v0))) := by
        apply sumFin_congr; intro u; apply countFin_congr; intro w; exact Bool.and_comm _ _
      rw [heq, sumFin_pair_count pOpp (fun w => decide (w = v0)), countFin_single, Nat.mul_one]
    have ht3 := sumFin_pair_count pT pF
    have ht4 := sumFin_pair_count pF pT
    omega
  have hab : countFin pT + countFin pF ≤ 3 := by
    have hsp : countFin (fun u : Fin n => H.adj (Fin.castAdd k u) v) =
        countFin pT + countFin pF :=
      countFin_split (fun u : Fin n => H.adj (Fin.castAdd k u) v) L
    have hle : countFin (fun u : Fin n => H.adj (Fin.castAdd k u) v) ≤ deg H (Fin.castAdd k v0) := by
      calc countFin (fun u : Fin n => H.adj (Fin.castAdd k u) v)
          ≤ countFin (fun x => H.adj x v) := countFin_castAdd_le (fun x => H.adj x v)
        _ = deg H (Fin.castAdd k v0) := countFin_congr _ _ (fun x => H.symm x v)
    omega
  have hopp_eq : countFin pOpp = countFin pF ∨ countFin pOpp = countFin pT := by
    cases hLv : L v0
    · right
      apply countFin_congr; intro u
      cases L u <;> simp [pOpp, pT, hLv]
    · left
      apply countFin_congr; intro u
      cases L u <;> simp [pOpp, pF, hLv]
  have hprod : countFin pOpp + countFin pOpp +
      (countFin pT * countFin pF + countFin pF * countFin pT) ≤ 8 := by
    have ha : countFin pT = 0 ∨ countFin pT = 1 ∨ countFin pT = 2 ∨ countFin pT = 3 := by omega
    rcases hopp_eq with hopp | hopp <;> rw [hopp] <;>
    rcases ha with ha | ha | ha | ha <;>
    (have hb : countFin pF = 0 ∨ countFin pF = 1 ∨ countFin pF = 2 ∨ countFin pF = 3 := by omega;
     rcases hb with hb | hb | hb | hb <;> rw [ha, hb] at hab ⊢ <;> omega)
  change dirOrigCutEdges H L ≤ dirOrigCutEdges H' L + 8
  omega

theorem dirOrigCutEdges_le_of_reducible {n k : Nat} (H : ActiveGraph (n + k))
    (L : Fin n → Bool) (hred : Mod2Reducible H) :
    dirOrigCutEdges H L ≤ 8 * activeOrig H + 4 * activeAnc H := by
  induction hred with
  | empty H hemp =>
    have hzero : dirOrigCutEdges H L = 0 := by
      apply sumFin_zero; intro u
      apply countFin_eq_zero; intro w
      cases h : H.adj (Fin.castAdd k u) (Fin.castAdd k w)
      · simp
      · have hact := H.adj_active_left _ _ h
        rw [hemp] at hact; cases hact
    omega
  | step H v hv_act hv_deg _ ih =>
    rcases fin_add_cases v with ⟨v0, rfl⟩ | ⟨a0, rfl⟩
    · have h1 := dirOrigCutEdges_step_orig H L v0 hv_deg
      have h2 := activeOrig_step_orig H v0 hv_act
      have h3 := activeAnc_step_orig H v0
      omega
    · have h1 := dirOrigCutEdges_step_anc H L a0 hv_deg
      have h2 := activeOrig_step_anc H a0
      have h3 := activeAnc_step_anc H a0 hv_act
      omega

/-- **Theorem 5 (Universal Max-Cut Potential Lower Bound)**:
    For ANY bipartition `L : Fin n → Bool`, if `G` is `k`-ancilla unlockable,
    then `cutEdges G L ≤ 4 * n + 2 * k`. -/
theorem maxcut_potential_lower_bound {n k : Nat} (G : SimpleGraph n)
    (L : Fin n → Bool) (h : AncillaUnlockable G k) :
    cutEdges G L ≤ 4 * n + 2 * k := by
  obtain ⟨G', hind, hred⟩ := h
  have hbound := dirOrigCutEdges_le_of_reducible G'.toActive L hred
  have hdir : dirOrigCutEdges G'.toActive L = dirCutEdges G L := by
    apply sumFin_congr; intro u
    apply countFin_congr; intro w
    simp only [SimpleGraph.toActive_adj, hind u w]
  have horig : activeOrig G'.toActive = n := countFin_all_true n
  have hanc : activeAnc G'.toActive = k := countFin_all_true k
  have htwo := two_mul_cutEdges G L
  omega

end ReduceIt.ZXMod2
