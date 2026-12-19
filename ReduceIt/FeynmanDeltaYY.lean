/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Jeffries–Yeats Δ-YY / YY-Δ Equivalence on 6-Regular Multigraphs (Zero-Dependency Lean 4)

Formalizes and machine-checks all four theorems from `RES-DIR8A-FEYNMAN`:
1. **Girth-5 Infinity Theorem**: Heavy triangles generate infinite Δ-YY chains; consequently
   `[2H]` is infinite for every simple cubic graph `H` of girth `≤ 5`.
2. **Class `C` Closure, Exact Invariants, & Simple-Reachability Characterization**:
   Closure of the bipartite-partition class `C` and exact preservation of `I₁ = 3|A| + e_B`
   and `I₂ = 3|B| + e_A` under Δ-YY and YY-Δ; sharp vertex bounds `n ≤ |V(G)| ≤ 2n` and
   multiplicity bound `m ≤ 2` for `[G₀]` of any simple 6-regular `G₀`; exact characterization
   that `2H` reaches a simple 6-regular graph iff `H` is bipartite of girth `≥ 6`;
   corollary that `[2P₁₀]` contains no simple 6-regular graph.
3. **Independent-Set Bijection for Girth ≥ 7 & Jeffries–Yeats Conjecture 4.8**:
   For simple cubic `H` of girth `≥ 7`, `[2H]` is closed inside `{reduceIndepSet H I | I indep}`;
   together with `2|I| ≤ |V(H)|` (equality iff bipartite), this proves Jeffries–Yeats
   Conjecture 4.8 (`2|V(G)| > |V(H)|`) for all non-bipartite cubic graphs of girth `≥ 7`.
4. **Sharp Disproof of Simple-Graph Uniqueness at `n = 11`**:
   Explicit non-isomorphic connected simple 6-regular graphs `G_A` and `G_B` on 11 vertices
   connected by a 22-step Δ-YY / YY-Δ path through `2H`, separated by their vertex
   triangle-degree multisets (`[7⁵, 8⁵, 9¹]` vs `[7⁴, 8⁷]`).
-/

namespace ReduceIt.FeynmanDeltaYY

/-! ## Section 1: Zero-Dependency List & Finite-Sum Helpers -/

/-- Sum of `f x` over all `x` in `l`. -/
def sumMap {α : Type u} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + sumMap xs f

@[simp] theorem sumMap_nil {α : Type u} (f : α → Nat) : sumMap ([] : List α) f = 0 := rfl

@[simp] theorem sumMap_cons {α : Type u} (x : α) (xs : List α) (f : α → Nat) :
    sumMap (x :: xs) f = f x + sumMap xs f := rfl

theorem sumMap_append {α : Type u} (l₁ l₂ : List α) (f : α → Nat) :
    sumMap (l₁ ++ l₂) f = sumMap l₁ f + sumMap l₂ f := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem sumMap_congr {α : Type u} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : sumMap l f = sumMap l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumMap_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumMap_add {α : Type u} (l : List α) (f g : α → Nat) :
    sumMap l (fun x => f x + g x) = sumMap l f + sumMap l g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [sumMap_cons, ih]
    omega

theorem sumMap_const {α : Type u} (l : List α) (c : Nat) :
    sumMap l (fun _ => c) = c * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [sumMap_cons, List.length_cons, ih]
    rw [Nat.mul_succ, Nat.add_comm]

theorem sumMap_mul_left {α : Type u} (l : List α) (c : Nat) (f : α → Nat) :
    sumMap l (fun x => c * f x) = c * sumMap l f := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [sumMap_cons, ih, Nat.mul_add]

theorem sumMap_le_sumMap {α : Type u} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : sumMap l f ≤ sumMap l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumMap_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem le_sumMap_of_mem {α : Type u} {l : List α} {f : α → Nat} {x : α} (hx : x ∈ l) :
    f x ≤ sumMap l f := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    simp only [sumMap_cons]
    cases List.mem_cons.mp hx with
    | inl h => subst h; omega
    | inr h => have := ih h; omega

theorem sumMap_eq_zero_iff {α : Type u} {l : List α} {f : α → Nat} :
    sumMap l f = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [sumMap_cons, Nat.add_eq_zero_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨hx, hxs⟩ y (rfl | hy)
      · exact hx
      · exact hxs y hy
    · intro h
      exact ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩

theorem sumMap_eq_sumMap_of_le_and_sum_eq {α : Type u} {l : List α} {f g : α → Nat}
    (hle : ∀ x ∈ l, f x ≤ g x) (heq : sumMap l f = sumMap l g) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro x hx; contradiction
  | cons y ys ih =>
    simp only [sumMap_cons] at heq
    have hy : f y ≤ g y := hle y (List.mem_cons_self ..)
    have hys : sumMap ys f ≤ sumMap ys g :=
      sumMap_le_sumMap (fun z hz => hle z (List.mem_cons_of_mem y hz))
    have hfy : f y = g y := by omega
    have hsum : sumMap ys f = sumMap ys g := by omega
    intro x hx
    cases List.mem_cons.mp hx with
    | inl h => subst h; exact hfy
    | inr h => exact ih (fun z hz => hle z (List.mem_cons_of_mem y hz)) hsum x h

theorem sumMap_filter_add_filter_not {α : Type u} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumMap (l.filter p) f + sumMap (l.filter (fun x => !p x)) f = sumMap l f := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x <;> simp only [List.filter_cons, hpx, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, sumMap_cons] <;> omega

theorem length_filter_add_length_filter_not {α : Type u} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  have h := sumMap_filter_add_filter_not l p (fun _ => 1)
  simpa [sumMap_const] using h

theorem sumMap_filter_eq_sumMap_ite {α : Type u} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumMap (l.filter p) f = sumMap l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x <;> simp [hpx, ih]

theorem mem_erase_of_nodup {α : Type u} [DecidableEq α] {l : List α} (hl : l.Nodup) {x y : α} :
    y ∈ l.erase x ↔ y ≠ x ∧ y ∈ l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ⟨ha_not, has⟩ := List.nodup_cons.mp hl
    by_cases hax : a = x
    · subst hax
      rw [List.erase_cons_head]
      constructor
      · intro hy
        exact ⟨fun h => ha_not (h ▸ hy), List.mem_cons_of_mem a hy⟩
      · rintro ⟨hyne, hy⟩
        exact (List.mem_cons.mp hy).resolve_left hyne
    · rw [List.erase_cons_tail (by simp [hax]), List.mem_cons, ih has, List.mem_cons]
      constructor
      · rintro (rfl | ⟨hyne, hy⟩)
        · exact ⟨hax, Or.inl rfl⟩
        · exact ⟨hyne, Or.inr hy⟩
      · rintro ⟨hyne, rfl | hy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyne, hy⟩

theorem nodup_map_of_inj_on {α β : Type u} {l : List α} (hl : l.Nodup) (φ : α → β)
    (hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, φ a₁ = φ a₂ → a₁ = a₂) : (l.map φ).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ⟨ha_not, has⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih has (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
    have hxa : x = a := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hfx
    exact ha_not (hxa ▸ hx)

theorem sumMap_map {α β : Type u} (l : List α) (φ : α → β) (g : β → Nat) :
    sumMap (l.map φ) g = sumMap l (fun a => g (φ a)) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem sumMap_swap {α β : Type u} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    sumMap l₁ (fun a => sumMap l₂ (fun b => f a b)) =
    sumMap l₂ (fun b => sumMap l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [sumMap_nil]
    symm
    exact sumMap_eq_zero_iff.mpr (fun _ _ => rfl)
  | cons a as ih =>
    simp only [sumMap_cons, ih]
    rw [← sumMap_add]

theorem sumMap_erase {α : Type u} [DecidableEq α] {l : List α} {x : α}
    (hx : x ∈ l) (f : α → Nat) :
    f x + sumMap (l.erase x) f = sumMap l f := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy
      simp [List.erase_cons_head]
    · have hne : (y == x) = false := beq_false_of_ne hxy
      rw [List.erase_cons_tail (by simp [hxy])]
      have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hxy)
      simp only [sumMap_cons]
      have := ih hx'
      omega

theorem sumMap_eq_of_nodup_equiv {α : Type u} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (f : α → Nat) :
    sumMap l₁ f = sumMap l₂ f := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List α) := (heq y).mpr (List.mem_cons_self ..)
      contradiction
  | cons x xs ih =>
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp h₁).1
    have hxs_nodup : xs.Nodup := (List.nodup_cons.mp h₁).2
    have hx_l₂ : x ∈ l₂ := (heq x).mp (List.mem_cons_self ..)
    have hl₂_erase_nodup : (l₂.erase x).Nodup := h₂.erase x
    have heq' : ∀ y, y ∈ xs ↔ y ∈ l₂.erase x := by
      intro y
      rw [mem_erase_of_nodup h₂]
      constructor
      · intro hy
        refine ⟨?_, (heq y).mp (List.mem_cons_of_mem x hy)⟩
        rintro rfl
        exact hx_not_xs hy
      · rintro ⟨hne, hy⟩
        exact (List.mem_cons.mp ((heq y).mpr hy)).resolve_left hne
    have hih := ih hxs_nodup hl₂_erase_nodup heq'
    have herase := sumMap_erase hx_l₂ f
    simp only [sumMap_cons, hih, herase]

theorem length_eq_of_nodup_equiv {α : Type u} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length := by
  have h := sumMap_eq_of_nodup_equiv h₁ h₂ heq (fun _ => 1)
  simpa [sumMap_const] using h

theorem sumMap_bijection {α β : Type u} [DecidableEq α] [DecidableEq β]
    {l₁ : List α} {l₂ : List β} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (φ : α → β) (hmem : ∀ a ∈ l₁, φ a ∈ l₂)
    (hinj : ∀ a₁ ∈ l₁, ∀ a₂ ∈ l₁, φ a₁ = φ a₂ → a₁ = a₂)
    (hsurj : ∀ b ∈ l₂, ∃ a ∈ l₁, φ a = b)
    (f : α → Nat) (g : β → Nat) (hfg : ∀ a ∈ l₁, f a = g (φ a)) :
    sumMap l₁ f = sumMap l₂ g := by
  have hmap_nodup : (l₁.map φ).Nodup := nodup_map_of_inj_on h₁ φ hinj
  have heq : ∀ b, b ∈ l₁.map φ ↔ b ∈ l₂ := by
    intro b
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact hmem a ha
    · exact hsurj b
  rw [sumMap_congr hfg, ← sumMap_map l₁ φ g]
  exact sumMap_eq_of_nodup_equiv hmap_nodup h₂ heq g

theorem sumMap_two_mem {α : Type u} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (f : α → Nat) :
    f a + f b ≤ sumMap l f := by
  have hb' : b ∈ l.erase a := (mem_erase_of_nodup hl).mpr ⟨hab.symm, hb⟩
  have h1 := le_sumMap_of_mem (f := f) hb'
  have h2 := sumMap_erase ha f
  omega

theorem sumMap_three_mem {α : Type u} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {a b c : α} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (f : α → Nat) :
    f a + f b + f c ≤ sumMap l f := by
  have hb' : b ∈ l.erase a := (mem_erase_of_nodup hl).mpr ⟨hab.symm, hb⟩
  have hc' : c ∈ l.erase a := (mem_erase_of_nodup hl).mpr ⟨hca, hc⟩
  have h1 := sumMap_two_mem (hl.erase a) hb' hc' hbc f
  have h2 := sumMap_erase ha f
  omega

theorem sumMap_two_eq_of_rest_zero {α : Type u} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (f : α → Nat)
    (hrest : ∀ x ∈ l, x ≠ a → x ≠ b → f x = 0) :
    sumMap l f = f a + f b := by
  have h1 := sumMap_erase ha f
  have hb' : b ∈ l.erase a := (mem_erase_of_nodup hl).mpr ⟨hab.symm, hb⟩
  have h2 := sumMap_erase hb' f
  have hzero : sumMap ((l.erase a).erase b) f = 0 := by
    apply sumMap_eq_zero_iff.mpr
    intro x hx
    have ⟨hxb, hxa_mem⟩ := (mem_erase_of_nodup (hl.erase a)).mp hx
    have ⟨hxa, hxl⟩ := (mem_erase_of_nodup hl).mp hxa_mem
    exact hrest x hxl hxa hxb
  omega

theorem sumMap_three_eq_of_rest_zero {α : Type u} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {a b c : α} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (f : α → Nat)
    (hrest : ∀ x ∈ l, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    sumMap l f = f a + f b + f c := by
  have h1 := sumMap_erase ha f
  have hb' : b ∈ l.erase a := (mem_erase_of_nodup hl).mpr ⟨hab.symm, hb⟩
  have hc' : c ∈ l.erase a := (mem_erase_of_nodup hl).mpr ⟨hca, hc⟩
  have h2 : sumMap (l.erase a) f = f b + f c := by
    apply sumMap_two_eq_of_rest_zero (hl.erase a) hb' hc' hbc f
    intro x hx hxb hxc
    have ⟨hxa, hxl⟩ := (mem_erase_of_nodup hl).mp hx
    exact hrest x hxl hxa hxb hxc
  omega

theorem exists_mem_pos_of_sumMap_pos {α : Type u} {l : List α} {f : α → Nat}
    (h : sumMap l f > 0) : ∃ x ∈ l, f x > 0 := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [sumMap_cons] at h
    by_cases hy : f y > 0
    · exact ⟨y, List.mem_cons_self .., hy⟩
    · have hys : sumMap ys f > 0 := by omega
      obtain ⟨x, hx, hfx⟩ := ih hys
      exact ⟨x, List.mem_cons_of_mem y hx, hfx⟩

/-- Sum of `f x y` over all ordered pairs `(x, y)` in `l × l` is even when `f` is symmetric and loopless. -/
theorem sumAll_even {α : Type u} (l : List α) (f : α → α → Nat)
    (hsym : ∀ x y, f x y = f y x) (hloop : ∀ x, f x x = 0) :
    ∃ k, sumMap l (fun x => sumMap l (fun y => f x y)) = 2 * k := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons a as ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨sumMap as (fun y => f a y) + k, ?_⟩
    simp only [sumMap_cons, hloop a, Nat.zero_add]
    have hsplit : sumMap as (fun x => f x a + sumMap as (fun y => f x y)) =
        sumMap as (fun x => f x a) + sumMap as (fun x => sumMap as (fun y => f x y)) :=
      sumMap_add as (fun x => f x a) (fun x => sumMap as (fun y => f x y))
    rw [hsplit, hk]
    have hsym_sum : sumMap as (fun x => f x a) = sumMap as (fun y => f a y) :=
      sumMap_congr (fun x _ => hsym x a)
    rw [hsym_sum]
    omega

/-- A fresh vertex strictly larger than every vertex in `l`. -/
def freshVert (l : List Nat) : Nat :=
  (l.foldl max 0) + 1

theorem le_foldl_max (l : List Nat) (m : Nat) : m ≤ l.foldl max m := by
  induction l generalizing m with
  | nil => exact Nat.le_refl m
  | cons z zs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left m z) (ih (max m z))

theorem mem_le_foldl_max (l : List Nat) (acc : Nat) :
    ∀ x ∈ l, x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => intro x hx; contradiction
  | cons y ys ih =>
    intro x hx
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hx with
    | inl h =>
      subst h
      exact Nat.le_trans (Nat.le_max_right acc x) (le_foldl_max ys (max acc x))
    | inr h => exact ih (max acc y) x h

theorem freshVert_not_mem (l : List Nat) : freshVert l ∉ l := by
  intro h
  have hle := mem_le_foldl_max l 0 (freshVert l) h
  unfold freshVert at hle
  omega


/-! ## Section 2: Finite Loopless Symmetric Multigraphs & Δ-YY / YY-Δ Semantics -/

/-- A finite loopless symmetric multigraph supported on a duplicate-free list of vertex IDs. -/
structure MGraph where
  verts : List Nat
  nodup : verts.Nodup
  m : Nat → Nat → Nat
  loopless : ∀ u, m u u = 0
  symm : ∀ u v, m u v = m v u
  supported : ∀ u v, m u v > 0 → u ∈ verts ∧ v ∈ verts

namespace MGraph

/-- Degree of vertex `u` in `G` (sum of incident edge multiplicities). -/
def deg (G : MGraph) (u : Nat) : Nat :=
  sumMap G.verts (fun v => G.m u v)

/-- `G` is simple if every edge multiplicity is at most 1. -/
def isSimple (G : MGraph) : Prop :=
  ∀ u v, G.m u v ≤ 1

/-- `G` is `k`-regular if every active vertex has degree `k`. -/
def isRegular (G : MGraph) (k : Nat) : Prop :=
  ∀ u ∈ G.verts, G.deg u = k

/-- `G` is simple and 3-regular (cubic). -/
def isSimpleCubic (G : MGraph) : Prop :=
  G.isSimple ∧ G.isRegular 3

/-- `G` is simple and 6-regular. -/
def isSimple6Regular (G : MGraph) : Prop :=
  G.isSimple ∧ G.isRegular 6

/-- Doubling every edge multiplicity of `H` yields `2H`. -/
def doubleGraph (H : MGraph) : MGraph where
  verts := H.verts
  nodup := H.nodup
  m u v := 2 * H.m u v
  loopless u := by simp [H.loopless u]
  symm u v := by rw [H.symm u v]
  supported u v h := H.supported u v (by omega)

theorem doubleGraph_deg (H : MGraph) (u : Nat) :
    (doubleGraph H).deg u = 2 * H.deg u := by
  unfold deg doubleGraph
  exact sumMap_mul_left H.verts 2 (fun v => H.m u v)

theorem doubleGraph_is6Reg {H : MGraph} (hH : H.isRegular 3) :
    (doubleGraph H).isRegular 6 := by
  intro u hu
  rw [doubleGraph_deg, hH u hu]

/-- `H` is bipartite with 2-coloring `part : Nat → Bool`. -/
def isBipartiteWith (H : MGraph) (part : Nat → Bool) : Prop :=
  ∀ u v, H.m u v > 0 → part u ≠ part v

/-- `H` is bipartite if it admits a proper 2-coloring. -/
def isBipartite (H : MGraph) : Prop :=
  ∃ part : Nat → Bool, H.isBipartiteWith part

/-- Reachability by edges in `G` (for connectedness). -/
inductive PathIn (G : MGraph) : Nat → Nat → Prop where
  | refl {u : Nat} : u ∈ G.verts → PathIn G u u
  | step {u v w : Nat} : G.m u v > 0 → PathIn G v w → PathIn G u w

/-- `G` is connected if every pair of active vertices is joined by a path. -/
def isConnected (G : MGraph) : Prop :=
  ∀ u ∈ G.verts, ∀ v ∈ G.verts, PathIn G u v

/-- Graph isomorphism between two multigraphs. -/
structure Iso (G₁ G₂ : MGraph) where
  toFun : Nat → Nat
  mem_map : ∀ u ∈ G₁.verts, toFun u ∈ G₂.verts
  inj : ∀ u₁ ∈ G₁.verts, ∀ u₂ ∈ G₁.verts, toFun u₁ = toFun u₂ → u₁ = u₂
  surj : ∀ v ∈ G₂.verts, ∃ u ∈ G₁.verts, toFun u = v
  map_m : ∀ u ∈ G₁.verts, ∀ v ∈ G₁.verts, G₂.m (toFun u) (toFun v) = G₁.m u v

theorem Iso.length_eq {G₁ G₂ : MGraph} (e : Iso G₁ G₂) :
    G₁.verts.length = G₂.verts.length := by
  have h := sumMap_bijection G₁.nodup G₂.nodup e.toFun e.mem_map e.inj e.surj
    (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
  simpa [sumMap_const] using h

def Iso.refl (G : MGraph) : Iso G G where
  toFun := id
  mem_map _ h := h
  inj _ _ _ _ h := h
  surj v hv := ⟨v, hv, rfl⟩
  map_m _ _ _ _ := rfl

/-- Helper: check if `(a, b)` is one of the 3 undirected edges of triangle `(u, v, w)`. -/
def isTriEdge (u v w a b : Nat) : Bool :=
  (a == u && b == v) || (a == v && b == u) ||
  (a == v && b == w) || (a == w && b == v) ||
  (a == w && b == u) || (a == u && b == w)

theorem isTriEdge_symm (u v w a b : Nat) :
    isTriEdge u v w a b = isTriEdge u v w b a := by
  unfold isTriEdge
  cases a == u <;> cases b == v <;> cases a == v <;> cases b == u <;>
    cases a == w <;> cases b == w <;> rfl

theorem isTriEdge_self (u v w a : Nat) (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    isTriEdge u v w a a = false := by
  unfold isTriEdge
  by_cases hau : a = u
  · subst hau; simp [huv, hwu.symm]
  · by_cases hav : a = v
    · subst hav; simp [hau, hvw]
    · by_cases haw : a = w
      · subst haw; simp [hau, hav]
      · simp [hau, hav, haw]

/-- Helper: check if `(a, b)` is one of the 3 double edges incident to `x` from `{u, v, w}`. -/
def isStarEdge (x u v w a b : Nat) : Bool :=
  (a == x && (b == u || b == v || b == w)) ||
  (b == x && (a == u || a == v || a == w))

theorem isStarEdge_symm (x u v w a b : Nat) :
    isStarEdge x u v w a b = isStarEdge x u v w b a := by
  unfold isStarEdge
  cases a == x <;> cases b == x <;> cases a == u <;> cases a == v <;> cases a == w <;>
    cases b == u <;> cases b == v <;> cases b == w <;> rfl

/--
One Jeffries–Yeats **Δ-YY step** `G → G'`:
Replace a triangle `(u, v, w)` in `G` (with `m u v, m v w, m w u ≥ 1`) by decrementing
those three edge multiplicities by `1` and introducing a fresh vertex `x ∉ V(G)` joined
to `u, v, w` by edges of multiplicity `2`.
-/
def DeltaYYStep (G G' : MGraph) : Prop :=
  ∃ u v w x : Nat,
    u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
    u ∈ G.verts ∧ v ∈ G.verts ∧ w ∈ G.verts ∧
    x ∉ G.verts ∧
    G.m u v ≥ 1 ∧ G.m v w ≥ 1 ∧ G.m w u ≥ 1 ∧
    (∀ y, y ∈ G'.verts ↔ y = x ∨ y ∈ G.verts) ∧
    (∀ a b, G'.m a b =
      if isStarEdge x u v w a b then 2
      else if a = x ∨ b = x then 0
      else if isTriEdge u v w a b then G.m a b - 1
      else G.m a b)

/--
One Jeffries–Yeats **YY-Δ step** `G → G'`:
The exact inverse of `DeltaYYStep`: delete a vertex `x` whose only incident edges are
three double edges to distinct vertices `u, v, w`, and increment `m u v, m v w, m w u` by `1`.
-/
def YYDeltaStep (G G' : MGraph) : Prop :=
  DeltaYYStep G' G

/-- Reflexive-symmetric-transitive closure of `DeltaYYStep` (i.e. Δ-YY / YY-Δ equivalence). -/
inductive DeltaYYEquiv : MGraph → MGraph → Prop where
  | refl (G : MGraph) : DeltaYYEquiv G G
  | step_deltaYY {G₁ G₂ G₃ : MGraph} :
      DeltaYYStep G₁ G₂ → DeltaYYEquiv G₂ G₃ → DeltaYYEquiv G₁ G₃
  | step_yyDelta {G₁ G₂ G₃ : MGraph} :
      YYDeltaStep G₁ G₂ → DeltaYYEquiv G₂ G₃ → DeltaYYEquiv G₁ G₃

theorem DeltaYYEquiv.of_deltaYY {G₁ G₂ : MGraph} (h : DeltaYYStep G₁ G₂) :
    DeltaYYEquiv G₁ G₂ :=
  .step_deltaYY h (.refl G₂)

theorem DeltaYYEquiv.of_yyDelta {G₁ G₂ : MGraph} (h : YYDeltaStep G₁ G₂) :
    DeltaYYEquiv G₁ G₂ :=
  .step_yyDelta h (.refl G₂)

theorem DeltaYYEquiv.trans {G₁ G₂ G₃ : MGraph}
    (h₁ : DeltaYYEquiv G₁ G₂) (h₂ : DeltaYYEquiv G₂ G₃) : DeltaYYEquiv G₁ G₃ := by
  induction h₁ with
  | refl => exact h₂
  | step_deltaYY hs _ ih => exact .step_deltaYY hs (ih h₂)
  | step_yyDelta hs _ ih => exact .step_yyDelta hs (ih h₂)

theorem DeltaYYEquiv.symm {G₁ G₂ : MGraph} (h : DeltaYYEquiv G₁ G₂) : DeltaYYEquiv G₂ G₁ := by
  induction h with
  | refl G => exact .refl G
  | step_deltaYY hs _ ih => exact ih.trans (.of_yyDelta hs)
  | step_yyDelta hs _ ih => exact ih.trans (.of_deltaYY hs)

/-- `k` forward Δ-YY steps from `G` to `G'`. -/
inductive DeltaYYSteps : Nat → MGraph → MGraph → Prop where
  | zero (G : MGraph) : DeltaYYSteps 0 G G
  | succ {k : Nat} {G₁ G₂ G₃ : MGraph} :
      DeltaYYStep G₁ G₂ → DeltaYYSteps k G₂ G₃ → DeltaYYSteps (k + 1) G₁ G₃

theorem DeltaYYSteps.toEquiv {k : Nat} {G₁ G₂ : MGraph} (h : DeltaYYSteps k G₁ G₂) :
    DeltaYYEquiv G₁ G₂ := by
  induction h with
  | zero G => exact .refl G
  | succ hs _ ih => exact .step_deltaYY hs ih

theorem deltaYYStep_length {G G' : MGraph} (h : DeltaYYStep G G') :
    G'.verts.length = G.verts.length + 1 := by
  rcases h with ⟨_, _, _, x, _, _, _, _, _, _, hx, _, _, _, hverts, _⟩
  have hnodup : (x :: G.verts).Nodup := List.nodup_cons.mpr ⟨hx, G.nodup⟩
  have heq : ∀ y, y ∈ G'.verts ↔ y ∈ x :: G.verts := by
    intro y; rw [hverts, List.mem_cons]
  have hlen := length_eq_of_nodup_equiv G'.nodup hnodup heq
  simpa using hlen

/-- Concrete constructor for applying a Δ-YY step on triangle `(u, v, w)` with fresh `x`. -/
def applyDeltaYY (G : MGraph) (u v w x : Nat)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hu : u ∈ G.verts) (hv : v ∈ G.verts) (hw : w ∈ G.verts)
    (hx : x ∉ G.verts) : MGraph where
  verts := x :: G.verts
  nodup := List.nodup_cons.mpr ⟨hx, G.nodup⟩
  m a b :=
    if isStarEdge x u v w a b then 2
    else if a = x ∨ b = x then 0
    else if isTriEdge u v w a b then G.m a b - 1
    else G.m a b
  loopless a := by
    have hxne : x ≠ u ∧ x ≠ v ∧ x ≠ w :=
      ⟨fun h => hx (h ▸ hu), fun h => hx (h ▸ hv), fun h => hx (h ▸ hw)⟩
    have hstar : isStarEdge x u v w a a = false := by
      unfold isStarEdge
      by_cases hax : a = x
      · subst hax; simp [hxne.1, hxne.2.1, hxne.2.2]
      · simp [hax]
    rw [hstar, if_neg (by decide)]
    by_cases hax : a = x
    · simp [hax]
    · simp only [hax, or_self, ↓reduceIte, isTriEdge_self u v w a huv hvw hwu, Bool.false_eq_true,
        G.loopless a]
  symm a b := by
    rw [isStarEdge_symm x u v w a b, isTriEdge_symm u v w a b, G.symm a b]
    by_cases hs : isStarEdge x u v w b a = true
    · simp [hs]
    · simp only [hs]
      by_cases hax : a = x ∨ b = x
      · have hbx : b = x ∨ a = x := hax.symm
        simp [hax, hbx]
      · have hbx : ¬ (b = x ∨ a = x) := fun h => hax h.symm
        simp [hax, hbx]
  supported a b h := by
    by_cases hs : isStarEdge x u v w a b = true
    · unfold isStarEdge at hs
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨rfl, (rfl | rfl) | rfl⟩ | ⟨rfl, (rfl | rfl) | rfl⟩
      · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hu⟩
      · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hv⟩
      · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hw⟩
      · exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_self ..⟩
      · exact ⟨List.mem_cons_of_mem _ hv, List.mem_cons_self ..⟩
      · exact ⟨List.mem_cons_of_mem _ hw, List.mem_cons_self ..⟩
    · simp only [hs] at h
      by_cases hxab : a = x ∨ b = x
      · simp [hxab] at h
      · have hpos : G.m a b > 0 := by
          by_cases ht : isTriEdge u v w a b = true
          · simp [hxab, ht] at h; omega
          · simp [hxab, ht] at h; omega
        have ⟨ha, hb⟩ := G.supported a b hpos
        exact ⟨List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb⟩

theorem applyDeltaYY_step (G : MGraph) (u v w x : Nat)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hu : u ∈ G.verts) (hv : v ∈ G.verts) (hw : w ∈ G.verts)
    (hx : x ∉ G.verts)
    (hmuv : G.m u v ≥ 1) (hmvw : G.m v w ≥ 1) (hmwu : G.m w u ≥ 1) :
    DeltaYYStep G (applyDeltaYY G u v w x huv hvw hwu hu hv hw hx) :=
  ⟨u, v, w, x, huv, hvw, hwu, hu, hv, hw, hx, hmuv, hmvw, hmwu,
    fun _ => List.mem_cons, fun _ _ => rfl⟩

/-- Concrete constructor for applying a YY-Δ step deleting vertex `x` with double-edge neighbors `u, v, w`. -/
def applyYYDelta (G : MGraph) (x u v w : Nat)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hu : u ∈ G.verts) (hv : v ∈ G.verts) (hw : w ∈ G.verts)
    (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w) : MGraph where
  verts := G.verts.erase x
  nodup := G.nodup.erase x
  m a b :=
    if a = x ∨ b = x then 0
    else if isTriEdge u v w a b then G.m a b + 1
    else G.m a b
  loopless a := by
    by_cases hax : a = x
    · simp [hax]
    · simp [hax, isTriEdge_self u v w a huv hvw hwu, G.loopless a]
  symm a b := by
    rw [isTriEdge_symm u v w a b, G.symm a b]
    by_cases hax : a = x ∨ b = x
    · have hbx : b = x ∨ a = x := hax.symm
      simp [hax, hbx]
    · have hbx : ¬ (b = x ∨ a = x) := fun h => hax h.symm
      simp [hax, hbx]
  supported a b h := by
    by_cases hxab : a = x ∨ b = x
    · simp [hxab] at h
    · simp only [hxab, ↓reduceIte] at h
      have ha_ne : a ≠ x := fun ha => hxab (Or.inl ha)
      have hb_ne : b ≠ x := fun hb => hxab (Or.inr hb)
      by_cases ht : isTriEdge u v w a b = true
      · unfold isTriEdge at ht
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
        rw [mem_erase_of_nodup G.nodup, mem_erase_of_nodup G.nodup]
        rcases ht with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
        · exact ⟨⟨hxu.symm, hu⟩, ⟨hxv.symm, hv⟩⟩
        · exact ⟨⟨hxv.symm, hv⟩, ⟨hxu.symm, hu⟩⟩
        · exact ⟨⟨hxv.symm, hv⟩, ⟨hxw.symm, hw⟩⟩
        · exact ⟨⟨hxw.symm, hw⟩, ⟨hxv.symm, hv⟩⟩
        · exact ⟨⟨hxw.symm, hw⟩, ⟨hxu.symm, hu⟩⟩
        · exact ⟨⟨hxu.symm, hu⟩, ⟨hxw.symm, hw⟩⟩
      · simp only [ht] at h
        have ⟨ha, hb⟩ := G.supported a b h
        rw [mem_erase_of_nodup G.nodup, mem_erase_of_nodup G.nodup]
        exact ⟨⟨ha_ne, ha⟩, ⟨hb_ne, hb⟩⟩

theorem applyYYDelta_step (G : MGraph) (x u v w : Nat)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hx : x ∈ G.verts) (hu : u ∈ G.verts) (hv : v ∈ G.verts) (hw : w ∈ G.verts)
    (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hmu : G.m x u = 2) (hmv : G.m x v = 2) (hmw : G.m x w = 2)
    (hother : ∀ y, y ≠ u → y ≠ v → y ≠ w → G.m x y = 0) :
    YYDeltaStep G (applyYYDelta G x u v w huv hvw hwu hu hv hw hxu hxv hxw) := by
  let G' := applyYYDelta G x u v w huv hvw hwu hu hv hw hxu hxv hxw
  refine ⟨u, v, w, x, huv, hvw, hwu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mem_erase_of_nodup G.nodup).mpr ⟨hxu.symm, hu⟩
  · exact (mem_erase_of_nodup G.nodup).mpr ⟨hxv.symm, hv⟩
  · exact (mem_erase_of_nodup G.nodup).mpr ⟨hxw.symm, hw⟩
  · intro h; exact ((mem_erase_of_nodup G.nodup).mp h).1 rfl
  · show G'.m u v ≥ 1
    simp [G', applyYYDelta, hxu.symm, hxv.symm, isTriEdge]
  · show G'.m v w ≥ 1
    simp [G', applyYYDelta, hxv.symm, hxw.symm, isTriEdge]
  · show G'.m w u ≥ 1
    simp [G', applyYYDelta, hxw.symm, hxu.symm, isTriEdge]
  · intro y
    rw [show G'.verts = G.verts.erase x from rfl, mem_erase_of_nodup G.nodup]
    by_cases hyx : y = x
    · subst hyx; simp [hx]
    · simp [hyx]
  · intro a b
    by_cases hs : isStarEdge x u v w a b = true
    · simp only [hs, ↓reduceIte]
      unfold isStarEdge at hs
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨rfl, (rfl | rfl) | rfl⟩ | ⟨rfl, (rfl | rfl) | rfl⟩
      · exact hmu
      · exact hmv
      · exact hmw
      · rw [G.symm]; exact hmu
      · rw [G.symm]; exact hmv
      · rw [G.symm]; exact hmw
    · simp only [hs]
      by_cases hxab : a = x ∨ b = x
      · simp only [hxab, ↓reduceIte]
        rcases hxab with rfl | rfl
        · have hne : b ≠ u ∧ b ≠ v ∧ b ≠ w := by
            refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp [isStarEdge] at hs)
          exact hother b hne.1 hne.2.1 hne.2.2
        · have hne : a ≠ u ∧ a ≠ v ∧ a ≠ w := by
            refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp [isStarEdge] at hs)
          rw [G.symm]; exact hother a hne.1 hne.2.1 hne.2.2
      · simp only [hxab, ↓reduceIte]
        by_cases ht : isTriEdge u v w a b = true
        · simp [applyYYDelta, hxab, ht]
        · simp [applyYYDelta, hxab, ht]

/-- Exact characterization of `YYDeltaStep`: deleting a vertex `x` with 3 double-edge neighbors. -/
theorem yyDeltaStep_iff (G G' : MGraph) :
    YYDeltaStep G G' ↔
    ∃ x u v w : Nat,
      u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
      x ∈ G.verts ∧ u ∈ G.verts ∧ v ∈ G.verts ∧ w ∈ G.verts ∧
      x ≠ u ∧ x ≠ v ∧ x ≠ w ∧
      G.m x u = 2 ∧ G.m x v = 2 ∧ G.m x w = 2 ∧
      (∀ y, y ≠ u → y ≠ v → y ≠ w → G.m x y = 0) ∧
      (∀ y, y ∈ G'.verts ↔ y ≠ x ∧ y ∈ G.verts) ∧
      (∀ a b, G'.m a b =
        if a = x ∨ b = x then 0
        else if isTriEdge u v w a b then G.m a b + 1
        else G.m a b) := by
  constructor
  · rintro ⟨u, v, w, x, huv, hvw, hwu, hu', hv', hw', hx', hmuv, hmvw, hmwu, hverts, hm⟩
    have hx : x ∈ G.verts := (hverts x).mpr (Or.inl rfl)
    have hu : u ∈ G.verts := (hverts u).mpr (Or.inr hu')
    have hv : v ∈ G.verts := (hverts v).mpr (Or.inr hv')
    have hw : w ∈ G.verts := (hverts w).mpr (Or.inr hw')
    have hxu : x ≠ u := fun h => hx' (h ▸ hu')
    have hxv : x ≠ v := fun h => hx' (h ▸ hv')
    have hxw : x ≠ w := fun h => hx' (h ▸ hw')
    refine ⟨x, u, v, w, huv, hvw, hwu, hx, hu, hv, hw, hxu, hxv, hxw, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm x u]; simp [isStarEdge]
    · rw [hm x v]; simp [isStarEdge]
    · rw [hm x w]; simp [isStarEdge]
    · intro y hyu hyv hyw
      rw [hm x y]
      have hs : isStarEdge x u v w x y = false := by
        unfold isStarEdge; simp [hyu, hyv, hyw, hxu, hxv, hxw]
      simp [hs]
    · intro y
      rw [hverts y]
      constructor
      · intro hy
        exact ⟨fun h => hx' (h ▸ hy), Or.inr hy⟩
      · rintro ⟨hyx, rfl | hy⟩
        · exact absurd rfl hyx
        · exact hy
    · intro a b
      by_cases hxab : a = x ∨ b = x
      · simp only [hxab, ↓reduceIte]
        rcases hxab with hax | hbx
        · subst hax
          match hmab : G'.m a b with
          | 0 => rfl
          | k + 1 => exact absurd (G'.supported a b (by omega)).1 hx'
        · subst hbx
          match hmab : G'.m a b with
          | 0 => rfl
          | k + 1 => exact absurd (G'.supported a b (by omega)).2 hx'
      · simp only [hxab, ↓reduceIte]
        have hax : a ≠ x := fun h => hxab (Or.inl h)
        have hbx : b ≠ x := fun h => hxab (Or.inr h)
        have hs : isStarEdge x u v w a b = false := by
          unfold isStarEdge; simp [hax, hbx]
        have hmb := hm a b
        rw [hs, if_neg (by decide), if_neg hxab] at hmb
        by_cases ht : isTriEdge u v w a b = true
        · simp only [ht, ↓reduceIte] at hmb ⊢
          have hge1 : G'.m a b ≥ 1 := by
            unfold isTriEdge at ht
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
            rcases ht with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
            · exact hmuv
            · rw [G'.symm]; exact hmuv
            · exact hmvw
            · rw [G'.symm]; exact hmvw
            · exact hmwu
            · rw [G'.symm]; exact hmwu
          omega
        · simp only [ht] at hmb ⊢
          exact hmb.symm
  · rintro ⟨x, u, v, w, huv, hvw, hwu, hx, hu, hv, hw, hxu, hxv, hxw,
      hmu, hmv, hmw, hother, hverts, hm⟩
    refine ⟨u, v, w, x, huv, hvw, hwu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hverts u).mpr ⟨hxu.symm, hu⟩
    · exact (hverts v).mpr ⟨hxv.symm, hv⟩
    · exact (hverts w).mpr ⟨hxw.symm, hw⟩
    · intro h; exact ((hverts x).mp h).1 rfl
    · rw [hm u v]; simp [hxu.symm, hxv.symm, isTriEdge]
    · rw [hm v w]; simp [hxv.symm, hxw.symm, isTriEdge]
    · rw [hm w u]; simp [hxw.symm, hxu.symm, isTriEdge]
    · intro y
      rw [hverts y]
      by_cases hyx : y = x
      · subst hyx; simp [hx]
      · simp [hyx]
    · intro a b
      by_cases hs : isStarEdge x u v w a b = true
      · simp only [hs, ↓reduceIte]
        unfold isStarEdge at hs
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        rcases hs with ⟨rfl, (rfl | rfl) | rfl⟩ | ⟨rfl, (rfl | rfl) | rfl⟩
        · exact hmu
        · exact hmv
        · exact hmw
        · rw [G.symm]; exact hmu
        · rw [G.symm]; exact hmv
        · rw [G.symm]; exact hmw
      · simp only [hs]
        by_cases hxab : a = x ∨ b = x
        · simp only [hxab, ↓reduceIte]
          rcases hxab with rfl | rfl
          · have hne : b ≠ u ∧ b ≠ v ∧ b ≠ w := by
              refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp [isStarEdge] at hs)
            exact hother b hne.1 hne.2.1 hne.2.2
          · have hne : a ≠ u ∧ a ≠ v ∧ a ≠ w := by
              refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp [isStarEdge] at hs)
            rw [G.symm]; exact hother a hne.1 hne.2.1 hne.2.2
        · simp only [hxab, ↓reduceIte]
          rw [hm a b]
          by_cases ht : isTriEdge u v w a b = true <;> simp [hxab, ht]

/-- `DeltaYYStep` preserves the degree of every existing vertex, and gives the new vertex degree 6. -/
theorem deltaYYStep_deg {G G' : MGraph} (h : DeltaYYStep G G') :
    ∀ a ∈ G'.verts, (a ∈ G.verts → G'.deg a = G.deg a) ∧ (a ∉ G.verts → G'.deg a = 6) := by
  rcases h with ⟨u, v, w, x, huv, hvw, hwu, hu, hv, hw, hx, hmuv, hmvw, hmwu, hverts, hm⟩
  have hxu : x ≠ u := fun h => hx (h ▸ hu)
  have hxv : x ≠ v := fun h => hx (h ▸ hv)
  have hxw : x ≠ w := fun h => hx (h ▸ hw)
  have hnodup_xG : (x :: G.verts).Nodup := List.nodup_cons.mpr ⟨hx, G.nodup⟩
  have heq_verts : ∀ y, y ∈ G'.verts ↔ y ∈ x :: G.verts := by
    intro y; rw [hverts, List.mem_cons]
  intro a ha'
  have hdeg_eq : G'.deg a = G'.m a x + sumMap G.verts (fun b => G'.m a b) := by
    unfold deg
    rw [sumMap_eq_of_nodup_equiv G'.nodup hnodup_xG heq_verts, sumMap_cons]
  constructor
  · intro ha
    have hax : a ≠ x := fun h => hx (h ▸ ha)
    rw [hdeg_eq]
    by_cases hau : a = u
    · subst a
      have hmx : G'.m u x = 2 := by rw [hm u x]; simp [isStarEdge]
      rw [hmx]
      have hrest : ∀ b ∈ G.verts, b ≠ v → b ≠ w → G'.m u b = G.m u b := by
        intro b hb hbv hbw
        have hbx : b ≠ x := fun h => hx (h ▸ hb)
        rw [hm u b]
        have hs : isStarEdge x u v w u b = false := by unfold isStarEdge; simp [hax, hbx]
        have ht : isTriEdge u v w u b = false := by
          unfold isTriEdge; simp [hbv, hbw, huv, hwu.symm]
        simp [hs, hax, hbx, ht]
      have h1 := sumMap_erase hv (fun b => G'.m u b)
      have h2 := sumMap_erase hv (fun b => G.m u b)
      have hw' : w ∈ G.verts.erase v := (mem_erase_of_nodup G.nodup).mpr ⟨hvw.symm, hw⟩
      have h3 := sumMap_erase hw' (fun b => G'.m u b)
      have h4 := sumMap_erase hw' (fun b => G.m u b)
      have hcongr : sumMap ((G.verts.erase v).erase w) (fun b => G'.m u b) =
          sumMap ((G.verts.erase v).erase w) (fun b => G.m u b) := by
        apply sumMap_congr
        intro b hb
        have ⟨hbw, hb1⟩ := (mem_erase_of_nodup (G.nodup.erase v)).mp hb
        have ⟨hbv, hb2⟩ := (mem_erase_of_nodup G.nodup).mp hb1
        exact hrest b hb2 hbv hbw
      have hmv' : G'.m u v = G.m u v - 1 := by
        rw [hm u v]
        have hs : isStarEdge x u v w u v = false := by unfold isStarEdge; simp [hxu.symm, hxv.symm]
        simp [hs, hxu.symm, hxv.symm, isTriEdge]
      have hmw' : G'.m u w = G.m u w - 1 := by
        rw [hm u w]
        have hs : isStarEdge x u v w u w = false := by unfold isStarEdge; simp [hxu.symm, hxw.symm]
        simp [hs, hxu.symm, hxw.symm, isTriEdge]
      have hmwu' : G.m u w ≥ 1 := by rw [G.symm]; exact hmwu
      unfold deg; omega
    · by_cases hav : a = v
      · subst a
        have hmx : G'.m v x = 2 := by rw [hm v x]; simp [isStarEdge]
        rw [hmx]
        have hrest : ∀ b ∈ G.verts, b ≠ u → b ≠ w → G'.m v b = G.m v b := by
          intro b hb hbu hbw
          have hbx : b ≠ x := fun h => hx (h ▸ hb)
          rw [hm v b]
          have hs : isStarEdge x u v w v b = false := by unfold isStarEdge; simp [hax, hbx]
          have ht : isTriEdge u v w v b = false := by
            unfold isTriEdge; simp [hbu, hbw, huv.symm, hvw]
          simp [hs, hax, hbx, ht]
        have h1 := sumMap_erase hu (fun b => G'.m v b)
        have h2 := sumMap_erase hu (fun b => G.m v b)
        have hw' : w ∈ G.verts.erase u := (mem_erase_of_nodup G.nodup).mpr ⟨hwu, hw⟩
        have h3 := sumMap_erase hw' (fun b => G'.m v b)
        have h4 := sumMap_erase hw' (fun b => G.m v b)
        have hcongr : sumMap ((G.verts.erase u).erase w) (fun b => G'.m v b) =
            sumMap ((G.verts.erase u).erase w) (fun b => G.m v b) := by
          apply sumMap_congr
          intro b hb
          have ⟨hbw, hb1⟩ := (mem_erase_of_nodup (G.nodup.erase u)).mp hb
          have ⟨hbu, hb2⟩ := (mem_erase_of_nodup G.nodup).mp hb1
          exact hrest b hb2 hbu hbw
        have hmu' : G'.m v u = G.m v u - 1 := by
          rw [hm v u]
          have hs : isStarEdge x u v w v u = false := by unfold isStarEdge; simp [hxv.symm, hxu.symm]
          simp [hs, hxv.symm, hxu.symm, isTriEdge]
        have hmw' : G'.m v w = G.m v w - 1 := by
          rw [hm v w]
          have hs : isStarEdge x u v w v w = false := by unfold isStarEdge; simp [hxv.symm, hxw.symm]
          simp [hs, hxv.symm, hxw.symm, isTriEdge]
        have hmuv' : G.m v u ≥ 1 := by rw [G.symm]; exact hmuv
        unfold deg; omega
      · by_cases haw : a = w
        · subst a
          have hmx : G'.m w x = 2 := by rw [hm w x]; simp [isStarEdge]
          rw [hmx]
          have hrest : ∀ b ∈ G.verts, b ≠ u → b ≠ v → G'.m w b = G.m w b := by
            intro b hb hbu hbv
            have hbx : b ≠ x := fun h => hx (h ▸ hb)
            rw [hm w b]
            have hs : isStarEdge x u v w w b = false := by unfold isStarEdge; simp [hax, hbx]
            have ht : isTriEdge u v w w b = false := by
              unfold isTriEdge; simp [hbu, hbv, hvw.symm, hwu]
            simp [hs, hax, hbx, ht]
          have h1 := sumMap_erase hu (fun b => G'.m w b)
          have h2 := sumMap_erase hu (fun b => G.m w b)
          have hv' : v ∈ G.verts.erase u := (mem_erase_of_nodup G.nodup).mpr ⟨huv.symm, hv⟩
          have h3 := sumMap_erase hv' (fun b => G'.m w b)
          have h4 := sumMap_erase hv' (fun b => G.m w b)
          have hcongr : sumMap ((G.verts.erase u).erase v) (fun b => G'.m w b) =
              sumMap ((G.verts.erase u).erase v) (fun b => G.m w b) := by
            apply sumMap_congr
            intro b hb
            have ⟨hbv, hb1⟩ := (mem_erase_of_nodup (G.nodup.erase u)).mp hb
            have ⟨hbu, hb2⟩ := (mem_erase_of_nodup G.nodup).mp hb1
            exact hrest b hb2 hbu hbv
          have hmu' : G'.m w u = G.m w u - 1 := by
            rw [hm w u]
            have hs : isStarEdge x u v w w u = false := by unfold isStarEdge; simp [hxw.symm, hxu.symm]
            simp [hs, hxw.symm, hxu.symm, isTriEdge]
          have hmv' : G'.m w v = G.m w v - 1 := by
            rw [hm w v]
            have hs : isStarEdge x u v w w v = false := by unfold isStarEdge; simp [hxw.symm, hxv.symm]
            simp [hs, hxw.symm, hxv.symm, isTriEdge]
          have hmvw' : G.m w v ≥ 1 := by rw [G.symm]; exact hmvw
          unfold deg; omega
        · have hmx : G'.m a x = 0 := by
            rw [hm a x]
            have hs : isStarEdge x u v w a x = false := by
              unfold isStarEdge; simp [hax, hau, hav, haw]
            simp [hs]
          rw [hmx, Nat.zero_add]
          unfold deg
          apply sumMap_congr
          intro b hb
          have hbx : b ≠ x := fun h => hx (h ▸ hb)
          rw [hm a b]
          have hs : isStarEdge x u v w a b = false := by unfold isStarEdge; simp [hax, hbx]
          have ht : isTriEdge u v w a b = false := by
            unfold isTriEdge; simp [hau, hav, haw]
          simp [hs, hax, hbx, ht]
  · intro ha_not
    have hax : a = x := ((hverts a).mp ha').resolve_right ha_not
    subst a
    rw [hdeg_eq, G'.loopless x, Nat.zero_add]
    have hsum := sumMap_three_eq_of_rest_zero G.nodup hu hv hw huv hvw hwu (fun b => G'.m x b)
      (fun b _ hbu hbv hbw => by
        dsimp only
        rw [hm x b]
        have hs : isStarEdge x u v w x b = false := by
          unfold isStarEdge; simp [hbu, hbv, hbw, hxu, hxv, hxw]
        simp [hs])
    rw [hsum]
    dsimp only
    have h1 : G'.m x u = 2 := by rw [hm x u]; simp [isStarEdge]
    have h2 : G'.m x v = 2 := by rw [hm x v]; simp [isStarEdge]
    have h3 : G'.m x w = 2 := by rw [hm x w]; simp [isStarEdge]
    omega

theorem deltaYYEquiv_preserves_6reg {G₁ G₂ : MGraph} (h : DeltaYYEquiv G₁ G₂) :
    G₁.isRegular 6 → G₂.isRegular 6 := by
  induction h with
  | refl => exact id
  | @step_deltaYY A B _ hs _ ih =>
    intro hreg
    apply ih
    intro a ha
    have ⟨h1, h2⟩ := deltaYYStep_deg hs a ha
    by_cases ha1 : a ∈ A.verts
    · rw [h1 ha1, hreg a ha1]
    · exact h2 ha1
  | @step_yyDelta A B _ hs _ ih =>
    intro hreg
    apply ih
    intro a ha
    have ha1 : a ∈ A.verts := by
      rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hv, _⟩
      exact (hv a).mpr (Or.inr ha)
    have ⟨h1, _⟩ := deltaYYStep_deg hs a ha1
    rw [← h1 ha, hreg a ha1]


/-! ## Section 3: Theorem 1 — Girth-5 Infinity Theorem -/

/-- A multigraph has a heavy triangle `(a, b, c)` if `m a b ≥ 2`, `m b c ≥ 1`, `m c a ≥ 1`. -/
def HasHeavyTriangle (G : MGraph) : Prop :=
  ∃ a b c : Nat,
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    a ∈ G.verts ∧ b ∈ G.verts ∧ c ∈ G.verts ∧
    G.m a b ≥ 2 ∧ G.m b c ≥ 1 ∧ G.m c a ≥ 1

/-- One Δ-YY step on a heavy triangle produces a new graph with a heavy triangle and `|V| + 1`. -/
theorem heavy_triangle_step {G : MGraph} (h : HasHeavyTriangle G) :
    ∃ G', DeltaYYStep G G' ∧ HasHeavyTriangle G' ∧ G'.verts.length = G.verts.length + 1 := by
  rcases h with ⟨a, b, c, hab, hbc, hca, ha, hb, hc, hmab, hmbc, hmca⟩
  let x := freshVert G.verts
  have hx : x ∉ G.verts := freshVert_not_mem G.verts
  let G' := applyDeltaYY G a b c x hab hbc hca ha hb hc hx
  have hstep : DeltaYYStep G G' :=
    applyDeltaYY_step G a b c x hab hbc hca ha hb hc hx (by omega) hmbc hmca
  have hxa : x ≠ a := fun h => hx (h ▸ ha)
  have hxb : x ≠ b := fun h => hx (h ▸ hb)
  refine ⟨G', hstep, ?_, deltaYYStep_length hstep⟩
  refine ⟨x, a, b, hxa, hab, hxb.symm,
    List.mem_cons_self .., List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb, ?_, ?_, ?_⟩
  · show G'.m x a ≥ 2
    simp [G', applyDeltaYY, isStarEdge]
  · show G'.m a b ≥ 1
    have hs : isStarEdge x a b c a b = false := by unfold isStarEdge; simp [hxa.symm, hxb.symm]
    have ht : isTriEdge a b c a b = true := by unfold isTriEdge; simp
    have hval : G'.m a b = G.m a b - 1 := by
      simp [G', applyDeltaYY, hs, hxa.symm, hxb.symm, ht]
    omega
  · show G'.m b x ≥ 1
    simp [G', applyDeltaYY, isStarEdge]

/-- **Theorem 1 (Core):** A heavy triangle generates an infinite chain of Δ-YY steps. -/
theorem heavy_triangle_infinite {G : MGraph} (h : HasHeavyTriangle G) :
    ∀ k : Nat, ∃ G', DeltaYYSteps k G G' ∧ G'.verts.length = G.verts.length + k := by
  intro k
  induction k generalizing G with
  | zero => exact ⟨G, .zero G, by omega⟩
  | succ k ih =>
    obtain ⟨G₁, hstep, htri₁, hlen₁⟩ := heavy_triangle_step h
    obtain ⟨G', hsteps, hlen'⟩ := ih htri₁
    exact ⟨G', .succ hstep hsteps, by omega⟩

/-- `H` contains a 3-cycle. -/
def HasCycle3 (H : MGraph) : Prop :=
  ∃ a b c : Nat, H.m a b = 1 ∧ H.m b c = 1 ∧ H.m c a = 1

/-- `H` contains a 4-cycle. -/
def HasCycle4 (H : MGraph) : Prop :=
  ∃ v₀ v₁ v₂ v₃ : Nat,
    v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧
    H.m v₀ v₁ = 1 ∧ H.m v₁ v₂ = 1 ∧ H.m v₂ v₃ = 1 ∧ H.m v₃ v₀ = 1

/-- `H` contains a 5-cycle. -/
def HasCycle5 (H : MGraph) : Prop :=
  ∃ v₀ v₁ v₂ v₃ v₄ : Nat,
    v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₂ ≠ v₄ ∧
    H.m v₀ v₁ = 1 ∧ H.m v₁ v₂ = 1 ∧ H.m v₂ v₃ = 1 ∧ H.m v₃ v₄ = 1 ∧ H.m v₄ v₀ = 1

/-- `H` has girth at most 5 (contains a 3-, 4-, or 5-cycle). -/
def HasGirthLe5 (H : MGraph) : Prop :=
  HasCycle3 H ∨ HasCycle4 H ∨ HasCycle5 H

/-- Helper: in a simple cubic graph, every vertex with 2 known distinct neighbors has a unique 3rd neighbor. -/
theorem cubic_third_neighbor {H : MGraph} (hH : H.isSimpleCubic)
    {u a b : Nat} (hu : u ∈ H.verts) (hab : a ≠ b)
    (hma : H.m u a = 1) (hmb : H.m u b = 1) :
    ∃ c ∈ H.verts, c ≠ u ∧ c ≠ a ∧ c ≠ b ∧ H.m u c = 1 ∧
      ∀ y, y ≠ a → y ≠ b → y ≠ c → H.m u y = 0 := by
  have ha : a ∈ H.verts := (H.supported u a (by omega)).2
  have hb : b ∈ H.verts := (H.supported u b (by omega)).2
  have hdeg : H.deg u = 3 := hH.2 u hu
  have h1 := sumMap_erase ha (fun y => H.m u y)
  have hb' : b ∈ H.verts.erase a := (mem_erase_of_nodup H.nodup).mpr ⟨hab.symm, hb⟩
  have h2 := sumMap_erase hb' (fun y => H.m u y)
  have hrest_sum : sumMap ((H.verts.erase a).erase b) (fun y => H.m u y) = 1 := by
    unfold deg at hdeg; omega
  obtain ⟨c, hc_mem, hmc_pos⟩ := exists_mem_pos_of_sumMap_pos (by omega : sumMap ((H.verts.erase a).erase b) (fun y => H.m u y) > 0)
  have ⟨hcb, hc1⟩ := (mem_erase_of_nodup (H.nodup.erase a)).mp hc_mem
  have ⟨hca, hc⟩ := (mem_erase_of_nodup H.nodup).mp hc1
  have hmc_le : H.m u c ≤ 1 := hH.1 u c
  have hmc : H.m u c = 1 := by omega
  have hcu : c ≠ u := fun h => by subst h; rw [H.loopless] at hmc; omega
  refine ⟨c, hc, hcu, hca, hcb, hmc, ?_⟩
  have h3 := sumMap_erase hc_mem (fun y => H.m u y)
  have hzero : sumMap (((H.verts.erase a).erase b).erase c) (fun y => H.m u y) = 0 := by omega
  have hall := sumMap_eq_zero_iff.mp hzero
  intro y hya hyb hyc
  by_cases hyl : y ∈ H.verts
  · apply hall y
    rw [mem_erase_of_nodup ((H.nodup.erase a).erase b)]
    refine ⟨hyc, ?_⟩
    rw [mem_erase_of_nodup (H.nodup.erase a)]
    refine ⟨hyb, ?_⟩
    rw [mem_erase_of_nodup H.nodup]
    exact ⟨hya, hyl⟩
  · match hmuy : H.m u y with
    | 0 => rfl
    | k + 1 => exact absurd (H.supported u y (by omega)).2 hyl

/-- Any simple cubic graph `H` with girth `≤ 5` reaches a graph with a heavy triangle from `2H`. -/
theorem doubled_cubic_girth_le_5_reaches_heavy {H : MGraph}
    (hH : H.isSimpleCubic) (hg : HasGirthLe5 H) :
    ∃ G, DeltaYYEquiv (doubleGraph H) G ∧ HasHeavyTriangle G := by
  have ne_of_edge : ∀ {x y}, H.m x y = 1 → x ≠ y := by
    intro x y hxy heq; subst heq; rw [H.loopless] at hxy; omega
  rcases hg with ⟨a, b, c, hab, hbc, hca⟩ | ⟨v₀, v₁, v₂, v₃, h02, h13, h01, h12, h23, h30⟩ |
      ⟨v₀, v₁, v₂, v₃, v₄, h02, h03, h13, h14, h24, h01, h12, h23, h34, h40⟩
  · -- Case 1: 3-cycle `(a, b, c)` is already a heavy triangle in `2H`.
    refine ⟨doubleGraph H, .refl _, a, b, c, ne_of_edge hab, ne_of_edge hbc, ne_of_edge hca,
      (H.supported a b (by omega)).1, (H.supported b c (by omega)).1, (H.supported c a (by omega)).1,
      ?_, ?_, ?_⟩ <;> simp [doubleGraph, hab, hbc, hca]
  · -- Case 2: 4-cycle `(v₀, v₁, v₂, v₃)`.
    have hv₀ : v₀ ∈ H.verts := (H.supported v₀ v₁ (by omega)).1
    have hv₁ : v₁ ∈ H.verts := (H.supported v₀ v₁ (by omega)).2
    have hv₂ : v₂ ∈ H.verts := (H.supported v₁ v₂ (by omega)).2
    have hv₃ : v₃ ∈ H.verts := (H.supported v₂ v₃ (by omega)).2
    have h03 : H.m v₀ v₃ = 1 := by rw [H.symm]; exact h30
    obtain ⟨w, hw, hwu, hw1, hw3, h0w, hother⟩ := cubic_third_neighbor hH hv₀ h13 h01 h03
    have h01_ne : v₀ ≠ v₁ := ne_of_edge h01
    have h12_ne : v₁ ≠ v₂ := ne_of_edge h12
    have h23_ne : v₂ ≠ v₃ := ne_of_edge h23
    have h30_ne : v₃ ≠ v₀ := ne_of_edge h30
    let G₁ := applyYYDelta (doubleGraph H) v₀ v₁ v₃ w h13 hw3.symm hw1
      hv₁ hv₃ hw h01_ne h30_ne.symm hwu.symm
    have hstep : YYDeltaStep (doubleGraph H) G₁ :=
      applyYYDelta_step (doubleGraph H) v₀ v₁ v₃ w h13 hw3.symm hw1
        hv₀ hv₁ hv₃ hw h01_ne h30_ne.symm hwu.symm
        (by simp [doubleGraph, h01]) (by simp [doubleGraph, h03]) (by simp [doubleGraph, h0w])
        (fun y hy1 hy3 hyw => by simp [doubleGraph, hother y hy1 hy3 hyw])
    refine ⟨G₁, .of_yyDelta hstep, v₁, v₂, v₃, h12_ne, h23_ne, h13.symm,
      (mem_erase_of_nodup H.nodup).mpr ⟨h01_ne.symm, hv₁⟩,
      (mem_erase_of_nodup H.nodup).mpr ⟨h02.symm, hv₂⟩,
      (mem_erase_of_nodup H.nodup).mpr ⟨h30_ne, hv₃⟩, ?_, ?_, ?_⟩
    · show G₁.m v₁ v₂ ≥ 2
      simp only [G₁, applyYYDelta, h01_ne.symm, h02.symm, or_self, ↓reduceIte]
      split <;> simp [doubleGraph, h12]
    · show G₁.m v₂ v₃ ≥ 1
      simp only [G₁, applyYYDelta, h02.symm, h30_ne, or_self, ↓reduceIte]
      split <;> simp [doubleGraph, h23]
    · show G₁.m v₃ v₁ ≥ 1
      simp [G₁, applyYYDelta, h30_ne, h01_ne.symm, isTriEdge]
  · -- Case 3: 5-cycle `(v₀, v₁, v₂, v₃, v₄)`.
    by_cases h02e : H.m v₀ v₂ = 1
    · -- Chord `v₀-v₂` gives a 3-cycle `(v₀, v₁, v₂)`.
      have h20 : H.m v₂ v₀ = 1 := by rw [H.symm]; exact h02e
      refine ⟨doubleGraph H, .refl _, v₀, v₁, v₂, ne_of_edge h01, ne_of_edge h12, ne_of_edge h20,
        (H.supported v₀ v₁ (by omega)).1, (H.supported v₁ v₂ (by omega)).1, (H.supported v₂ v₀ (by omega)).1,
        ?_, ?_, ?_⟩ <;> simp [doubleGraph, h01, h12, h20]
    · have h02_zero : H.m v₀ v₂ = 0 := by have := hH.1 v₀ v₂; omega
      have hv₀ : v₀ ∈ H.verts := (H.supported v₀ v₁ (by omega)).1
      have hv₁ : v₁ ∈ H.verts := (H.supported v₀ v₁ (by omega)).2
      have hv₂ : v₂ ∈ H.verts := (H.supported v₁ v₂ (by omega)).2
      have hv₃ : v₃ ∈ H.verts := (H.supported v₂ v₃ (by omega)).2
      have hv₄ : v₄ ∈ H.verts := (H.supported v₃ v₄ (by omega)).2
      have h04 : H.m v₀ v₄ = 1 := by rw [H.symm]; exact h40
      have h21 : H.m v₂ v₁ = 1 := by rw [H.symm]; exact h12
      obtain ⟨w₀, hw₀, hw0_0, hw0_1, hw0_4, h0w0, hother0⟩ := cubic_third_neighbor hH hv₀ h14 h01 h04
      obtain ⟨w₂, hw₂, hw2_2, hw2_1, hw2_3, h2w2, hother2⟩ := cubic_third_neighbor hH hv₂ h13 h21 h23
      have h01_ne : v₀ ≠ v₁ := ne_of_edge h01
      have h12_ne : v₁ ≠ v₂ := ne_of_edge h12
      have h23_ne : v₂ ≠ v₃ := ne_of_edge h23
      have h34_ne : v₃ ≠ v₄ := ne_of_edge h34
      have h40_ne : v₄ ≠ v₀ := ne_of_edge h40
      have hw0_2 : w₀ ≠ v₂ := fun h => by subst h; omega
      have hw2_0 : w₂ ≠ v₀ := fun h => by subst h; rw [H.symm] at h2w2; omega
      -- Step 1: YY-Δ at `v₀`.
      let G₁ := applyYYDelta (doubleGraph H) v₀ v₁ v₄ w₀ h14 hw0_4.symm hw0_1
        hv₁ hv₄ hw₀ h01_ne h40_ne.symm hw0_0.symm
      have hstep1 : YYDeltaStep (doubleGraph H) G₁ :=
        applyYYDelta_step (doubleGraph H) v₀ v₁ v₄ w₀ h14 hw0_4.symm hw0_1
          hv₀ hv₁ hv₄ hw₀ h01_ne h40_ne.symm hw0_0.symm
          (by simp [doubleGraph, h01]) (by simp [doubleGraph, h04]) (by simp [doubleGraph, h0w0])
          (fun y hy1 hy4 hyw => by simp [doubleGraph, hother0 y hy1 hy4 hyw])
      -- All edges incident to `v₂` in `G₁` are identical to those in `2H`.
      have hG1_v2 : ∀ y, G₁.m v₂ y = (doubleGraph H).m v₂ y := by
        intro y
        by_cases hy0 : y = v₀
        · subst hy0
          simp only [G₁, applyYYDelta, or_true, ↓reduceIte, doubleGraph]
          rw [H.symm]; omega
        · have ht : isTriEdge v₁ v₄ w₀ v₂ y = false := by
            unfold isTriEdge; simp [h12_ne.symm, h24, hw0_2.symm]
          simp [G₁, applyYYDelta, h02.symm, hy0, ht]
      -- Step 2: YY-Δ at `v₂` in `G₁`.
      have hv₂_G1 : v₂ ∈ G₁.verts := (mem_erase_of_nodup H.nodup).mpr ⟨h02.symm, hv₂⟩
      have hv₁_G1 : v₁ ∈ G₁.verts := (mem_erase_of_nodup H.nodup).mpr ⟨h01_ne.symm, hv₁⟩
      have hv₃_G1 : v₃ ∈ G₁.verts := (mem_erase_of_nodup H.nodup).mpr ⟨h03.symm, hv₃⟩
      have hw₂_G1 : w₂ ∈ G₁.verts := (mem_erase_of_nodup H.nodup).mpr ⟨hw2_0, hw₂⟩
      let G₂ := applyYYDelta G₁ v₂ v₁ v₃ w₂ h13 hw2_3.symm hw2_1
        hv₁_G1 hv₃_G1 hw₂_G1 h12_ne.symm h23_ne hw2_2.symm
      have hstep2 : YYDeltaStep G₁ G₂ :=
        applyYYDelta_step G₁ v₂ v₁ v₃ w₂ h13 hw2_3.symm hw2_1
          hv₂_G1 hv₁_G1 hv₃_G1 hw₂_G1 h12_ne.symm h23_ne hw2_2.symm
          (by rw [hG1_v2]; simp [doubleGraph, h21])
          (by rw [hG1_v2]; simp [doubleGraph, h23])
          (by rw [hG1_v2]; simp [doubleGraph, h2w2])
          (fun y hy1 hy3 hyw => by rw [hG1_v2]; simp [doubleGraph, hother2 y hy1 hy3 hyw])
      -- Heavy triangle `(v₃, v₄, v₁)` in `G₂`!
      have hv₁_G2 : v₁ ∈ G₂.verts := (mem_erase_of_nodup G₁.nodup).mpr ⟨h12_ne, hv₁_G1⟩
      have hv₃_G2 : v₃ ∈ G₂.verts := (mem_erase_of_nodup G₁.nodup).mpr ⟨h23_ne.symm, hv₃_G1⟩
      have hv₄_G1 : v₄ ∈ G₁.verts := (mem_erase_of_nodup H.nodup).mpr ⟨h40_ne, hv₄⟩
      have hv₄_G2 : v₄ ∈ G₂.verts := (mem_erase_of_nodup G₁.nodup).mpr ⟨h24.symm, hv₄_G1⟩
      refine ⟨G₂, .step_yyDelta hstep1 (.of_yyDelta hstep2),
        v₃, v₄, v₁, h34_ne, h14.symm, h13, hv₃_G2, hv₄_G2, hv₁_G2, ?_, ?_, ?_⟩
      · show G₂.m v₃ v₄ ≥ 2
        have h1 : G₁.m v₃ v₄ ≥ 2 := by
          simp only [G₁, applyYYDelta, h03.symm, h40_ne, or_self, ↓reduceIte]
          split <;> simp [doubleGraph, h34]
        simp only [G₂, applyYYDelta, h23_ne.symm, h24.symm, or_self, ↓reduceIte]
        split <;> omega
      · show G₂.m v₄ v₁ ≥ 1
        have h1 : G₁.m v₄ v₁ ≥ 1 := by
          simp [G₁, applyYYDelta, h40_ne, h01_ne.symm, isTriEdge]
        simp only [G₂, applyYYDelta, h24.symm, h12_ne, or_self, ↓reduceIte]
        split <;> omega
      · show G₂.m v₁ v₃ ≥ 1
        simp [G₂, applyYYDelta, h12_ne, h23_ne.symm, isTriEdge]

/-- **Theorem 1 (Girth-5 Infinity Theorem):**
For any simple cubic graph `H` of girth `≤ 5`, `[2H]` contains graphs of arbitrarily large
vertex count (hence is infinite). -/
theorem doubled_cubic_girth_le_5_infinite {H : MGraph}
    (hH : H.isSimpleCubic) (hg : HasGirthLe5 H) :
    ∀ N : Nat, ∃ G, DeltaYYEquiv (doubleGraph H) G ∧ G.verts.length ≥ N := by
  intro N
  obtain ⟨G₀, heq₀, htri⟩ := doubled_cubic_girth_le_5_reaches_heavy hH hg
  obtain ⟨G', hsteps, hlen⟩ := heavy_triangle_infinite htri N
  exact ⟨G', heq₀.trans hsteps.toEquiv, by omega⟩


/-! ## Section 4: Theorem 2 — Class `C` Closure, Exact Invariants, & Simple-Reachability -/

/-- Bipartite-partition class `C` witnessed by side assignment `part : Nat → Bool`
(`false` = side `A`, `true` = side `B`). -/
structure InClassCWith (G : MGraph) (part : Nat → Bool) : Prop where
  intra_le_one : ∀ u v, u ∈ G.verts → v ∈ G.verts → part u = part v → G.m u v ≤ 1
  cross_zero_or_two : ∀ u v, u ∈ G.verts → v ∈ G.verts → part u ≠ part v → G.m u v = 0 ∨ G.m u v = 2
  cross_nbrs_indep : ∀ x u v, x ∈ G.verts → u ∈ G.verts → v ∈ G.verts →
    part x ≠ part u → part x ≠ part v → G.m x u = 2 → G.m x v = 2 → G.m u v = 0
  cross_c4_free : ∀ a₁ a₂ b₁ b₂,
    a₁ ∈ G.verts → a₂ ∈ G.verts → b₁ ∈ G.verts → b₂ ∈ G.verts →
    a₁ ≠ a₂ → b₁ ≠ b₂ → part a₁ = part a₂ → part b₁ = part b₂ → part a₁ ≠ part b₁ →
    G.m a₁ b₁ = 2 → G.m a₁ b₂ = 2 → G.m a₂ b₁ = 2 → G.m a₂ b₂ = 2 → False

/-- `G` belongs to class `C` if it admits a valid `InClassCWith` bipartition. -/
def InClassC (G : MGraph) : Prop :=
  ∃ part : Nat → Bool, InClassCWith G part

/-- Number of vertices on side `s` (`false` = `|A|`, `true` = `|B|`). -/
def countSide (G : MGraph) (part : Nat → Bool) (s : Bool) : Nat :=
  (G.verts.filter (fun v => part v == s)).length

/-- Twice the number of intra-part edges on side `s`. -/
def intraTwoEdges (G : MGraph) (part : Nat → Bool) (s : Bool) : Nat :=
  sumMap G.verts (fun u => sumMap G.verts (fun v =>
    if part u == s && part v == s then G.m u v else 0))

/-- Number of intra-part edges on side `s` (`e_A` for `false`, `e_B` for `true`). -/
def intraEdges (G : MGraph) (part : Nat → Bool) (s : Bool) : Nat :=
  intraTwoEdges G part s / 2

/-- First exact invariant `I₁ = 3|A| + e_B`. -/
def invI1 (G : MGraph) (part : Nat → Bool) : Nat :=
  3 * countSide G part false + intraEdges G part true

/-- Second exact invariant `I₂ = 3|B| + e_A`. -/
def invI2 (G : MGraph) (part : Nat → Bool) : Nat :=
  3 * countSide G part true + intraEdges G part false

theorem bool_ne_eq {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
  revert h1 h2; cases a <;> cases b <;> cases c <;> decide

theorem bool_ne_not_eq {a b : Bool} (h : a ≠ b) : a = !b := by
  revert h; cases a <;> cases b <;> decide

theorem bool_no_odd3 {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) : False := by
  revert h1 h2 h3; cases a <;> cases b <;> cases c <;> decide

theorem bool_no_odd5 {a b c d e : Bool}
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ d) (h4 : d ≠ e) (h5 : e ≠ a) : False := by
  revert h1 h2 h3 h4 h5; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem isTriEdge_false_of_ne_part {part : Nat → Bool} {u v w a b : Nat}
    (hpuv : part u = part v) (hpvw : part v = part w) (hpab : part a ≠ part b) :
    isTriEdge u v w a b = false := by
  unfold isTriEdge
  cases c1 : (a == u && b == v) <;> cases c2 : (a == v && b == u) <;>
  cases c3 : (a == v && b == w) <;> cases c4 : (a == w && b == v) <;>
  cases c5 : (a == w && b == u) <;> cases c6 : (a == u && b == w) <;>
  try rfl
  all_goals (
    simp only [Bool.and_eq_true, beq_iff_eq] at *
    first | (rcases c1 with ⟨rfl, rfl⟩; exact absurd hpuv hpab)
          | (rcases c2 with ⟨rfl, rfl⟩; exact absurd hpuv.symm hpab)
          | (rcases c3 with ⟨rfl, rfl⟩; exact absurd hpvw hpab)
          | (rcases c4 with ⟨rfl, rfl⟩; exact absurd hpvw.symm hpab)
          | (rcases c5 with ⟨rfl, rfl⟩; exact absurd (hpuv.trans hpvw).symm hpab)
          | (rcases c6 with ⟨rfl, rfl⟩; exact absurd (hpuv.trans hpvw) hpab))

theorem two_mul_intraEdges (G : MGraph) (part : Nat → Bool) (s : Bool) :
    2 * intraEdges G part s = intraTwoEdges G part s := by
  have heven := sumAll_even G.verts
    (fun u v => if part u == s && part v == s then G.m u v else 0)
    (fun u v => by
      by_cases hu : part u == s <;> by_cases hv : part v == s <;> simp [hu, hv, G.symm u v])
    (fun u => by simp [G.loopless u])
  obtain ⟨k, hk⟩ := heven
  unfold intraEdges
  change 2 * (intraTwoEdges G part s / 2) = intraTwoEdges G part s
  have hk' : intraTwoEdges G part s = 2 * k := hk
  rw [hk']
  omega

theorem countSide_add (G : MGraph) (part : Nat → Bool) :
    countSide G part false + countSide G part true = G.verts.length := by
  unfold countSide
  have h := length_filter_add_length_filter_not G.verts (fun v => part v == false)
  have hcongr : G.verts.filter (fun v => !(part v == false)) =
      G.verts.filter (fun v => part v == true) := by
    congr 1; funext v; cases part v <;> rfl
  rw [hcongr] at h
  exact h

/-- Any simple graph is in class `C` (placing all vertices on side `A`). -/
theorem inClassCWith_of_simple {G : MGraph} (hS : G.isSimple) :
    InClassCWith G (fun _ => false) where
  intra_le_one u v _ _ _ := hS u v
  cross_zero_or_two _ _ _ _ hne := absurd rfl hne
  cross_nbrs_indep _ _ _ _ _ _ hne := absurd rfl hne
  cross_c4_free _ _ _ _ _ _ _ _ _ _ _ _ hne := absurd rfl hne

/-- In `InClassCWith`, every triangle `(u, v, w)` must lie entirely on one side. -/
theorem triangle_same_side {G : MGraph} {part : Nat → Bool} (hC : InClassCWith G part)
    {u v w : Nat} (hu : u ∈ G.verts) (hv : v ∈ G.verts) (hw : w ∈ G.verts)
    (hmuv : G.m u v ≥ 1) (hmvw : G.m v w ≥ 1) (hmwu : G.m w u ≥ 1) :
    part u = part v ∧ part v = part w := by
  cases hpu : part u <;> cases hpv : part v <;> cases hpw : part w
  · exact ⟨rfl, rfl⟩
  · have h1 : G.m w u = 2 := by
      rcases hC.cross_zero_or_two w u hw hu (by simp [hpu, hpw]) with h0 | h2 <;> omega
    have h2 : G.m w v = 2 := by
      have hmvw' : G.m w v ≥ 1 := by rw [G.symm]; exact hmvw
      rcases hC.cross_zero_or_two w v hw hv (by simp [hpv, hpw]) with h0 | h2 <;> omega
    have h0 := hC.cross_nbrs_indep w u v hw hu hv (by simp [hpw, hpu]) (by simp [hpw, hpv]) h1 h2
    omega
  · have h1 : G.m v u = 2 := by
      have hmuv' : G.m v u ≥ 1 := by rw [G.symm]; exact hmuv
      rcases hC.cross_zero_or_two v u hv hu (by simp [hpv, hpu]) with h0 | h2 <;> omega
    have h2 : G.m v w = 2 := by
      rcases hC.cross_zero_or_two v w hv hw (by simp [hpv, hpw]) with h0 | h2 <;> omega
    have h0 := hC.cross_nbrs_indep v u w hv hu hw (by simp [hpv, hpu]) (by simp [hpv, hpw]) h1 h2
    rw [G.symm] at h0; omega
  · have h1 : G.m u v = 2 := by
      rcases hC.cross_zero_or_two u v hu hv (by simp [hpu, hpv]) with h0 | h2 <;> omega
    have h2 : G.m u w = 2 := by
      have hmwu' : G.m u w ≥ 1 := by rw [G.symm]; exact hmwu
      rcases hC.cross_zero_or_two u w hu hw (by simp [hpu, hpw]) with h0 | h2 <;> omega
    have h0 := hC.cross_nbrs_indep u v w hu hv hw (by simp [hpu, hpv]) (by simp [hpu, hpw]) h1 h2
    omega
  · have h1 : G.m u v = 2 := by
      rcases hC.cross_zero_or_two u v hu hv (by simp [hpu, hpv]) with h0 | h2 <;> omega
    have h2 : G.m u w = 2 := by
      have hmwu' : G.m u w ≥ 1 := by rw [G.symm]; exact hmwu
      rcases hC.cross_zero_or_two u w hu hw (by simp [hpu, hpw]) with h0 | h2 <;> omega
    have h0 := hC.cross_nbrs_indep u v w hu hv hw (by simp [hpu, hpv]) (by simp [hpu, hpw]) h1 h2
    omega
  · have h1 : G.m v u = 2 := by
      have hmuv' : G.m v u ≥ 1 := by rw [G.symm]; exact hmuv
      rcases hC.cross_zero_or_two v u hv hu (by simp [hpv, hpu]) with h0 | h2 <;> omega
    have h2 : G.m v w = 2 := by
      rcases hC.cross_zero_or_two v w hv hw (by simp [hpv, hpw]) with h0 | h2 <;> omega
    have h0 := hC.cross_nbrs_indep v u w hv hu hw (by simp [hpv, hpu]) (by simp [hpv, hpw]) h1 h2
    rw [G.symm] at h0; omega
  · have h1 : G.m w u = 2 := by
      rcases hC.cross_zero_or_two w u hw hu (by simp [hpw, hpu]) with h0 | h2 <;> omega
    have h2 : G.m w v = 2 := by
      have hmvw' : G.m w v ≥ 1 := by rw [G.symm]; exact hmvw
      rcases hC.cross_zero_or_two w v hw hv (by simp [hpw, hpv]) with h0 | h2 <;> omega
    have h0 := hC.cross_nbrs_indep w u v hw hu hv (by simp [hpw, hpu]) (by simp [hpw, hpv]) h1 h2
    omega
  · exact ⟨rfl, rfl⟩

/-- Helper: exact effect of `DeltaYYStep` on `countSide` and `intraTwoEdges` when `u, v, w` are on side `s`
and `x` is placed on side `!s`. -/
theorem deltaYYStep_invariants_exact {G G' : MGraph} {part part' : Nat → Bool}
    {u v w x : Nat} (s : Bool)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hu : u ∈ G.verts) (hv : v ∈ G.verts) (hw : w ∈ G.verts) (hx : x ∉ G.verts)
    (hmuv : G.m u v ≥ 1) (hmvw : G.m v w ≥ 1) (hmwu : G.m w u ≥ 1)
    (hverts : ∀ y, y ∈ G'.verts ↔ y = x ∨ y ∈ G.verts)
    (hm : ∀ a b, G'.m a b =
      if isStarEdge x u v w a b then 2
      else if a = x ∨ b = x then 0
      else if isTriEdge u v w a b then G.m a b - 1
      else G.m a b)
    (hpu : part u = s) (hpv : part v = s) (hpw : part w = s)
    (hpx : part' x = !s) (hp_old : ∀ y ∈ G.verts, part' y = part y) :
    invI1 G' part' = invI1 G part ∧ invI2 G' part' = invI2 G part := by
  have hnodup_xG : (x :: G.verts).Nodup := List.nodup_cons.mpr ⟨hx, G.nodup⟩
  have heq_verts : ∀ y, y ∈ G'.verts ↔ y ∈ x :: G.verts := by
    intro y; rw [hverts, List.mem_cons]
  have hxu : x ≠ u := fun h => hx (h ▸ hu)
  have hxv : x ≠ v := fun h => hx (h ▸ hv)
  have hxw : x ≠ w := fun h => hx (h ▸ hw)
  -- Side counts
  have hcount_same : countSide G' part' s = countSide G part s := by
    unfold countSide
    have h1 := sumMap_eq_of_nodup_equiv G'.nodup hnodup_xG heq_verts
      (fun y => if part' y == s then 1 else 0)
    rw [← sumMap_filter_eq_sumMap_ite, sumMap_const] at h1
    rw [sumMap_cons, hpx] at h1
    have hnot : ((!s) == s) = false := by cases s <;> rfl
    rw [hnot, if_neg (by decide), Nat.zero_add] at h1
    have h2 : sumMap G.verts (fun y => if part' y == s then 1 else 0) =
        sumMap G.verts (fun y => if part y == s then 1 else 0) :=
      sumMap_congr (fun y hy => by rw [hp_old y hy])
    rw [h2, ← sumMap_filter_eq_sumMap_ite, sumMap_const] at h1
    omega
  have hcount_opp : countSide G' part' (!s) = countSide G part (!s) + 1 := by
    unfold countSide
    have h1 := sumMap_eq_of_nodup_equiv G'.nodup hnodup_xG heq_verts
      (fun y => if part' y == !s then 1 else 0)
    rw [← sumMap_filter_eq_sumMap_ite, sumMap_const] at h1
    rw [sumMap_cons, hpx, beq_self_eq_true, if_pos rfl] at h1
    have h2 : sumMap G.verts (fun y => if part' y == !s then 1 else 0) =
        sumMap G.verts (fun y => if part y == !s then 1 else 0) :=
      sumMap_congr (fun y hy => by rw [hp_old y hy])
    rw [h2, ← sumMap_filter_eq_sumMap_ite, sumMap_const] at h1
    omega
  -- Intra-part edges on side `!s`: unchanged
  have hintra_opp : intraTwoEdges G' part' (!s) = intraTwoEdges G part (!s) := by
    unfold intraTwoEdges
    rw [sumMap_eq_of_nodup_equiv G'.nodup hnodup_xG heq_verts, sumMap_cons]
    have hx_row : sumMap G'.verts (fun b => if part' x == !s && part' b == !s then G'.m x b else 0) = 0 := by
      apply sumMap_eq_zero_iff.mpr
      intro b hb
      by_cases hbx : b = x
      · subst b; simp [G'.loopless x]
      · have hbG : b ∈ G.verts := ((hverts b).mp hb).resolve_left hbx
        by_cases hpb : part' b == !s
        · simp only [hpx, beq_self_eq_true, hpb, Bool.and_self, ↓reduceIte]
          have hne : b ≠ u ∧ b ≠ v ∧ b ≠ w := by
            have hpb' : part b = !s := by rw [← hp_old b hbG]; exact beq_iff_eq.mp hpb
            refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; cases s <;> simp_all)
          rw [hm x b]
          have hs : isStarEdge x u v w x b = false := by
            unfold isStarEdge; simp [hne.1, hne.2.1, hne.2.2, hxu, hxv, hxw]
          simp [hs]
        · simp [hpb]
    rw [hx_row, Nat.zero_add]
    apply sumMap_congr
    intro a ha
    have hax : a ≠ x := fun h => hx (h ▸ ha)
    rw [sumMap_eq_of_nodup_equiv G'.nodup hnodup_xG heq_verts, sumMap_cons]
    have hx_col : (if part' a == !s && part' x == !s then G'.m a x else 0) = 0 := by
      by_cases hpa : part' a == !s
      · simp only [hpa, hpx, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        have hne : a ≠ u ∧ a ≠ v ∧ a ≠ w := by
          have hpa' : part a = !s := by rw [← hp_old a ha]; exact beq_iff_eq.mp hpa
          refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; cases s <;> simp_all)
        rw [hm a x]
        have hs : isStarEdge x u v w a x = false := by
          unfold isStarEdge; simp [hax, hne.1, hne.2.1, hne.2.2]
        simp [hs]
      · simp [hpa]
    rw [hx_col, Nat.zero_add]
    apply sumMap_congr
    intro b hb
    have hbx : b ≠ x := fun h => hx (h ▸ hb)
    rw [hp_old a ha, hp_old b hb]
    by_cases hpab : part a == !s && part b == !s
    · simp only [hpab, ↓reduceIte]
      have hpa : part a = !s := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hpab).1
      have hne_a : a ≠ u ∧ a ≠ v ∧ a ≠ w := by
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; cases s <;> simp_all)
      rw [hm a b]
      have hs : isStarEdge x u v w a b = false := by unfold isStarEdge; simp [hax, hbx]
      have ht : isTriEdge u v w a b = false := by
        unfold isTriEdge; simp [hne_a.1, hne_a.2.1, hne_a.2.2]
      simp [hs, hax, hbx, ht]
    · simp [hpab]
  -- Intra-part edges on side `s`: decreases by 6
  have hintra_same : intraTwoEdges G' part' s + 6 = intraTwoEdges G part s := by
    unfold intraTwoEdges
    rw [sumMap_eq_of_nodup_equiv G'.nodup hnodup_xG heq_verts, sumMap_cons]
    have hx_not : (part' x == s) = false := by rw [hpx]; cases s <;> rfl
    have hx_row : sumMap G'.verts (fun b => if part' x == s && part' b == s then G'.m x b else 0) = 0 := by
      apply sumMap_eq_zero_iff.mpr; intro b _; simp [hx_not]
    rw [hx_row, Nat.zero_add]
    have hrow : ∀ a ∈ G.verts,
        sumMap G'.verts (fun b => if part' a == s && part' b == s then G'.m a b else 0) +
          (if a = u ∨ a = v ∨ a = w then 2 else 0) =
        sumMap G.verts (fun b => if part a == s && part b == s then G.m a b else 0) := by
      intro a ha
      have hax : a ≠ x := fun h => hx (h ▸ ha)
      rw [sumMap_eq_of_nodup_equiv G'.nodup hnodup_xG heq_verts, sumMap_cons]
      simp only [hx_not, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hrow_congr : sumMap G.verts (fun b => if part' a == s && part' b == s then G'.m a b else 0) =
          sumMap G.verts (fun b => if part a == s && part b == s then G'.m a b else 0) :=
        sumMap_congr (fun b hb => by rw [hp_old a ha, hp_old b hb])
      rw [hrow_congr]
      by_cases hau : a = u
      · subst a
        simp only [true_or, ↓reduceIte, hpu, beq_self_eq_true, Bool.true_and]
        have h1 := sumMap_erase hv (fun b => if part b == s then G'.m u b else 0)
        have h2 := sumMap_erase hv (fun b => if part b == s then G.m u b else 0)
        have hw' : w ∈ G.verts.erase v := (mem_erase_of_nodup G.nodup).mpr ⟨hvw.symm, hw⟩
        have h3 := sumMap_erase hw' (fun b => if part b == s then G'.m u b else 0)
        have h4 := sumMap_erase hw' (fun b => if part b == s then G.m u b else 0)
        have hcongr : sumMap ((G.verts.erase v).erase w) (fun b => if part b == s then G'.m u b else 0) =
            sumMap ((G.verts.erase v).erase w) (fun b => if part b == s then G.m u b else 0) := by
          apply sumMap_congr; intro b hb
          have ⟨hbw, hb1⟩ := (mem_erase_of_nodup (G.nodup.erase v)).mp hb
          have ⟨hbv, hb2⟩ := (mem_erase_of_nodup G.nodup).mp hb1
          have hbx : b ≠ x := fun h => hx (h ▸ hb2)
          by_cases hpb : part b == s
          · simp only [hpb, ↓reduceIte]
            rw [hm u b]
            have hs : isStarEdge x u v w u b = false := by unfold isStarEdge; simp [hxu.symm, hbx]
            have ht : isTriEdge u v w u b = false := by unfold isTriEdge; simp [hbv, hbw, huv, hwu.symm]
            simp [hs, hxu.symm, hbx, ht]
          · simp [hpb]
        have hmv' : G'.m u v = G.m u v - 1 := by
          rw [hm u v]
          have hs : isStarEdge x u v w u v = false := by unfold isStarEdge; simp [hxu.symm, hxv.symm]
          simp [hs, hxu.symm, hxv.symm, isTriEdge]
        have hmw' : G'.m u w = G.m u w - 1 := by
          rw [hm u w]
          have hs : isStarEdge x u v w u w = false := by unfold isStarEdge; simp [hxu.symm, hxw.symm]
          simp [hs, hxu.symm, hxw.symm, isTriEdge]
        have hmwu' : G.m u w ≥ 1 := by rw [G.symm]; exact hmwu
        simp only [hpv, hpw, beq_self_eq_true, ↓reduceIte] at h1 h2 h3 h4
        omega
      · by_cases hav : a = v
        · subst a
          simp only [hau, true_or, or_true, ↓reduceIte, hpv, beq_self_eq_true, Bool.true_and]
          have h1 := sumMap_erase hu (fun b => if part b == s then G'.m v b else 0)
          have h2 := sumMap_erase hu (fun b => if part b == s then G.m v b else 0)
          have hw' : w ∈ G.verts.erase u := (mem_erase_of_nodup G.nodup).mpr ⟨hwu, hw⟩
          have h3 := sumMap_erase hw' (fun b => if part b == s then G'.m v b else 0)
          have h4 := sumMap_erase hw' (fun b => if part b == s then G.m v b else 0)
          have hcongr : sumMap ((G.verts.erase u).erase w) (fun b => if part b == s then G'.m v b else 0) =
              sumMap ((G.verts.erase u).erase w) (fun b => if part b == s then G.m v b else 0) := by
            apply sumMap_congr; intro b hb
            have ⟨hbw, hb1⟩ := (mem_erase_of_nodup (G.nodup.erase u)).mp hb
            have ⟨hbu, hb2⟩ := (mem_erase_of_nodup G.nodup).mp hb1
            have hbx : b ≠ x := fun h => hx (h ▸ hb2)
            by_cases hpb : part b == s
            · simp only [hpb, ↓reduceIte]
              rw [hm v b]
              have hs : isStarEdge x u v w v b = false := by unfold isStarEdge; simp [hxv.symm, hbx]
              have ht : isTriEdge u v w v b = false := by unfold isTriEdge; simp [hbu, hbw, huv.symm, hvw]
              simp [hs, hxv.symm, hbx, ht]
            · simp [hpb]
          have hmu' : G'.m v u = G.m v u - 1 := by
            rw [hm v u]
            have hs : isStarEdge x u v w v u = false := by unfold isStarEdge; simp [hxv.symm, hxu.symm]
            simp [hs, hxv.symm, hxu.symm, isTriEdge]
          have hmw' : G'.m v w = G.m v w - 1 := by
            rw [hm v w]
            have hs : isStarEdge x u v w v w = false := by unfold isStarEdge; simp [hxv.symm, hxw.symm]
            simp [hs, hxv.symm, hxw.symm, isTriEdge]
          have hmuv' : G.m v u ≥ 1 := by rw [G.symm]; exact hmuv
          simp only [hpu, hpw, beq_self_eq_true, ↓reduceIte] at h1 h2 h3 h4
          omega
        · by_cases haw : a = w
          · subst a
            simp only [hau, hav, or_true, ↓reduceIte, hpw, beq_self_eq_true, Bool.true_and]
            have h1 := sumMap_erase hu (fun b => if part b == s then G'.m w b else 0)
            have h2 := sumMap_erase hu (fun b => if part b == s then G.m w b else 0)
            have hv' : v ∈ G.verts.erase u := (mem_erase_of_nodup G.nodup).mpr ⟨huv.symm, hv⟩
            have h3 := sumMap_erase hv' (fun b => if part b == s then G'.m w b else 0)
            have h4 := sumMap_erase hv' (fun b => if part b == s then G.m w b else 0)
            have hcongr : sumMap ((G.verts.erase u).erase v) (fun b => if part b == s then G'.m w b else 0) =
                sumMap ((G.verts.erase u).erase v) (fun b => if part b == s then G.m w b else 0) := by
              apply sumMap_congr; intro b hb
              have ⟨hbv, hb1⟩ := (mem_erase_of_nodup (G.nodup.erase u)).mp hb
              have ⟨hbu, hb2⟩ := (mem_erase_of_nodup G.nodup).mp hb1
              have hbx : b ≠ x := fun h => hx (h ▸ hb2)
              by_cases hpb : part b == s
              · simp only [hpb, ↓reduceIte]
                rw [hm w b]
                have hs : isStarEdge x u v w w b = false := by unfold isStarEdge; simp [hxw.symm, hbx]
                have ht : isTriEdge u v w w b = false := by unfold isTriEdge; simp [hbu, hbv, hvw.symm, hwu]
                simp [hs, hxw.symm, hbx, ht]
              · simp [hpb]
            have hmu' : G'.m w u = G.m w u - 1 := by
              rw [hm w u]
              have hs : isStarEdge x u v w w u = false := by unfold isStarEdge; simp [hxw.symm, hxu.symm]
              simp [hs, hxw.symm, hxu.symm, isTriEdge]
            have hmv' : G'.m w v = G.m w v - 1 := by
              rw [hm w v]
              have hs : isStarEdge x u v w w v = false := by unfold isStarEdge; simp [hxw.symm, hxv.symm]
              simp [hs, hxw.symm, hxv.symm, isTriEdge]
            have hmvw' : G.m w v ≥ 1 := by rw [G.symm]; exact hmvw
            simp only [hpu, hpv, beq_self_eq_true, ↓reduceIte] at h1 h2 h3 h4
            omega
          · simp only [hau, hav, haw, or_self, ↓reduceIte, Nat.add_zero]
            apply sumMap_congr; intro b hb
            have hbx : b ≠ x := fun h => hx (h ▸ hb)
            by_cases hpab : part a == s && part b == s
            · simp only [hpab, ↓reduceIte]
              rw [hm a b]
              have hs : isStarEdge x u v w a b = false := by unfold isStarEdge; simp [hax, hbx]
              have ht : isTriEdge u v w a b = false := by unfold isTriEdge; simp [hau, hav, haw]
              simp [hs, hax, hbx, ht]
            · simp [hpab]
    have hsum_rows : sumMap G.verts
        (fun a => sumMap G'.verts (fun b => if part' a == s && part' b == s then G'.m a b else 0) +
          (if a = u ∨ a = v ∨ a = w then 2 else 0)) =
        sumMap G.verts (fun a => sumMap G.verts (fun b => if part a == s && part b == s then G.m a b else 0)) :=
      sumMap_congr hrow
    rw [sumMap_add] at hsum_rows
    have h6 : sumMap G.verts (fun a => if a = u ∨ a = v ∨ a = w then 2 else 0) = 6 := by
      have h := sumMap_three_eq_of_rest_zero G.nodup hu hv hw huv hvw hwu
        (fun a => if a = u ∨ a = v ∨ a = w then 2 else 0)
        (fun a _ hau hav haw => by simp [hau, hav, haw])
      simpa using h
    rw [h6] at hsum_rows
    exact hsum_rows
  -- Combine into `invI1` and `invI2`
  have he_same : intraEdges G' part' s + 3 = intraEdges G part s := by
    have h1 := two_mul_intraEdges G' part' s
    have h2 := two_mul_intraEdges G part s
    omega
  have he_opp : intraEdges G' part' (!s) = intraEdges G part (!s) := by
    have h1 := two_mul_intraEdges G' part' (!s)
    have h2 := two_mul_intraEdges G part (!s)
    omega
  cases s
  · simp only [Bool.not_false] at hcount_opp he_opp
    unfold invI1 invI2; omega
  · simp only [Bool.not_true] at hcount_opp he_opp
    unfold invI1 invI2; omega

/-- **Theorem 2a (Δ-YY preserves class `C` and exact invariants `I₁, I₂`).** -/
theorem inClassC_preserved_deltaYY {G G' : MGraph} {part : Nat → Bool}
    (hC : InClassCWith G part) (hstep : DeltaYYStep G G') :
    ∃ part', InClassCWith G' part' ∧ invI1 G' part' = invI1 G part ∧ invI2 G' part' = invI2 G part := by
  rcases hstep with ⟨u, v, w, x, huv, hvw, hwu, hu, hv, hw, hx, hmuv, hmvw, hmwu, hverts, hm⟩
  have ⟨hpuv, hpvw⟩ := triangle_same_side hC hu hv hw hmuv hmvw hmwu
  let s := part u
  have hpu : part u = s := rfl
  have hpv : part v = s := hpuv.symm
  have hpw : part w = s := (hpuv.trans hpvw).symm
  have hmuv1 : G.m u v = 1 := Nat.le_antisymm (hC.intra_le_one u v hu hv hpuv) hmuv
  have hmvw1 : G.m v w = 1 := Nat.le_antisymm (hC.intra_le_one v w hv hw hpvw) hmvw
  have hmwu1 : G.m w u = 1 := Nat.le_antisymm (hC.intra_le_one w u hw hu (hpuv.trans hpvw).symm) hmwu
  have hxu : x ≠ u := fun h => hx (h ▸ hu)
  have hxv : x ≠ v := fun h => hx (h ▸ hv)
  have hxw : x ≠ w := fun h => hx (h ▸ hw)
  let part' : Nat → Bool := fun y => if y = x then !s else part y
  have hpx : part' x = !s := by simp [part']
  have hp_old : ∀ y ∈ G.verts, part' y = part y := by
    intro y hy; have hyx : y ≠ x := fun h => hx (h ▸ hy); simp [part', hyx]
  have hinv := deltaYYStep_invariants_exact s huv hvw hwu hu hv hw hx hmuv hmvw hmwu
    hverts hm hpu hpv hpw hpx hp_old
  refine ⟨part', ?_, hinv.1, hinv.2⟩
  constructor
  · -- intra_le_one
    intro a b ha hb hpab
    by_cases hax : a = x
    · subst a
      by_cases hbx : b = x
      · subst b; simp [G'.loopless x]
      · have hbG : b ∈ G.verts := ((hverts b).mp hb).resolve_left hbx
        have hpb : part b = !s := by rw [← hp_old b hbG, ← hpab, hpx]
        have hne : b ≠ u ∧ b ≠ v ∧ b ≠ w := by
          refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; cases s <;> simp_all)
        rw [hm x b]
        have hs : isStarEdge x u v w x b = false := by
          unfold isStarEdge; simp [hne.1, hne.2.1, hne.2.2, hxu, hxv, hxw]
        simp [hs]
    · by_cases hbx : b = x
      · subst b
        have haG : a ∈ G.verts := ((hverts a).mp ha).resolve_left hax
        have hpa : part a = !s := by rw [← hp_old a haG, hpab, hpx]
        have hne : a ≠ u ∧ a ≠ v ∧ a ≠ w := by
          refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; cases s <;> simp_all)
        rw [hm a x]
        have hs : isStarEdge x u v w a x = false := by
          unfold isStarEdge; simp [hax, hne.1, hne.2.1, hne.2.2]
        simp [hs]
      · have haG : a ∈ G.verts := ((hverts a).mp ha).resolve_left hax
        have hbG : b ∈ G.verts := ((hverts b).mp hb).resolve_left hbx
        have hpab' : part a = part b := by rw [← hp_old a haG, ← hp_old b hbG]; exact hpab
        have hle := hC.intra_le_one a b haG hbG hpab'
        rw [hm a b]
        have hs : isStarEdge x u v w a b = false := by unfold isStarEdge; simp [hax, hbx]
        simp only [hs, Bool.false_eq_true, ↓reduceIte, hax, hbx, or_self]
        split <;> omega
  · -- cross_zero_or_two
    intro a b ha hb hpab
    by_cases hax : a = x
    · subst a
      rw [hm x b]
      by_cases hs : isStarEdge x u v w x b = true
      · simp [hs]
      · simp [hs]
    · by_cases hbx : b = x
      · subst b
        rw [hm a x]
        by_cases hs : isStarEdge x u v w a x = true
        · simp [hs]
        · simp [hs]
      · have haG : a ∈ G.verts := ((hverts a).mp ha).resolve_left hax
        have hbG : b ∈ G.verts := ((hverts b).mp hb).resolve_left hbx
        have hpab' : part a ≠ part b := by rw [← hp_old a haG, ← hp_old b hbG]; exact hpab
        have hs : isStarEdge x u v w a b = false := by unfold isStarEdge; simp [hax, hbx]
        have ht : isTriEdge u v w a b = false :=
          isTriEdge_false_of_ne_part hpuv hpvw hpab'
        rw [hm a b]
        simp only [hs, Bool.false_eq_true, ↓reduceIte, hax, hbx, or_self, ht]
        exact hC.cross_zero_or_two a b haG hbG hpab'
  · -- cross_nbrs_indep
    intro a b c ha hb hc hpab hpac hmab hmac
    by_cases hbc : b = c
    · subst c; exact G'.loopless b
    · by_cases hax : a = x
      · subst a
        have hbx : b ≠ x := fun h => by subst h; exact hpab rfl
        have hcx : c ≠ x := fun h => by subst h; exact hpac rfl
        have hb_star : isStarEdge x u v w x b = true := by
          rw [hm x b] at hmab
          by_cases hs : isStarEdge x u v w x b = true
          · exact hs
          · simp [hs] at hmab
        have hc_star : isStarEdge x u v w x c = true := by
          rw [hm x c] at hmac
          by_cases hs : isStarEdge x u v w x c = true
          · exact hs
          · simp [hs] at hmac
        have hb_mem : b = u ∨ b = v ∨ b = w := by
          unfold isStarEdge at hb_star
          simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb_star
          rcases hb_star with ((rfl | rfl) | rfl) | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd rfl hbx
        have hc_mem : c = u ∨ c = v ∨ c = w := by
          unfold isStarEdge at hc_star
          simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc_star
          rcases hc_star with ((rfl | rfl) | rfl) | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd rfl hcx
        rw [hm b c]
        have hs : isStarEdge x u v w b c = false := by unfold isStarEdge; simp [hbx, hcx]
        simp only [hs, Bool.false_eq_true, ↓reduceIte, hbx, hcx, or_self]
        rcases hb_mem with rfl | rfl | rfl <;> rcases hc_mem with rfl | rfl | rfl
        · exact absurd rfl hbc
        · simp [isTriEdge, hmuv1]
        · rw [G.symm]; simp [isTriEdge, hmwu1]
        · rw [G.symm]; simp [isTriEdge, hmuv1]
        · exact absurd rfl hbc
        · simp [isTriEdge, hmvw1]
        · simp [isTriEdge, hmwu1]
        · rw [G.symm]; simp [isTriEdge, hmvw1]
        · exact absurd rfl hbc
      · by_cases hbx : b = x
        · subst b
          have hcx : c ≠ x := Ne.symm hbc
          have hcG : c ∈ G.verts := ((hverts c).mp hc).resolve_left hcx
          have hpc : part c = !s := by
            rw [← hp_old c hcG, ← hpx]
            exact (bool_ne_eq hpab hpac).symm
          have hne : c ≠ u ∧ c ≠ v ∧ c ≠ w := by
            refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; cases s <;> simp_all)
          rw [hm x c]
          have hs : isStarEdge x u v w x c = false := by
            unfold isStarEdge; simp [hne.1, hne.2.1, hne.2.2, hxu, hxv, hxw]
          simp [hs]
        · by_cases hcx : c = x
          · subst c
            have hbG : b ∈ G.verts := ((hverts b).mp hb).resolve_left hbx
            have hpb : part b = !s := by
              rw [← hp_old b hbG, ← hpx]
              exact bool_ne_eq hpab hpac
            have hne : b ≠ u ∧ b ≠ v ∧ b ≠ w := by
              refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; cases s <;> simp_all)
            rw [hm b x]
            have hs : isStarEdge x u v w b x = false := by
              unfold isStarEdge; simp [hbx, hne.1, hne.2.1, hne.2.2]
            simp [hs]
          · have haG : a ∈ G.verts := ((hverts a).mp ha).resolve_left hax
            have hbG : b ∈ G.verts := ((hverts b).mp hb).resolve_left hbx
            have hcG : c ∈ G.verts := ((hverts c).mp hc).resolve_left hcx
            have hpab' : part a ≠ part b := by rw [← hp_old a haG, ← hp_old b hbG]; exact hpab
            have hpac' : part a ≠ part c := by rw [← hp_old a haG, ← hp_old c hcG]; exact hpac
            have hmabG : G.m a b = 2 := by
              rw [hm a b] at hmab
              have hs : isStarEdge x u v w a b = false := by unfold isStarEdge; simp [hax, hbx]
              have ht : isTriEdge u v w a b = false := by
                unfold isTriEdge
                cases h1 : (a == u && b == v) <;> cases h2 : (a == v && b == u) <;>
                cases h3 : (a == v && b == w) <;> cases h4 : (a == w && b == v) <;>
                cases h5 : (a == w && b == u) <;> cases h6 : (a == u && b == w) <;>
                try rfl
                all_goals (
                  simp only [Bool.and_eq_true, beq_iff_eq] at *
                  first | (rcases h1 with ⟨rfl, rfl⟩; exact absurd (by simp [hpu, hpv]) hpab')
                        | (rcases h2 with ⟨rfl, rfl⟩; exact absurd (by simp [hpu, hpv]) hpab')
                        | (rcases h3 with ⟨rfl, rfl⟩; exact absurd (by simp [hpv, hpw]) hpab')
                        | (rcases h4 with ⟨rfl, rfl⟩; exact absurd (by simp [hpv, hpw]) hpab')
                        | (rcases h5 with ⟨rfl, rfl⟩; exact absurd (by simp [hpw, hpu]) hpab')
                        | (rcases h6 with ⟨rfl, rfl⟩; exact absurd (by simp [hpw, hpu]) hpab'))
              simp [hs, hax, hbx, ht] at hmab; exact hmab
            have hmacG : G.m a c = 2 := by
              rw [hm a c] at hmac
              have hs : isStarEdge x u v w a c = false := by unfold isStarEdge; simp [hax, hcx]
              have ht : isTriEdge u v w a c = false := by
                unfold isTriEdge
                cases h1 : (a == u && c == v) <;> cases h2 : (a == v && c == u) <;>
                cases h3 : (a == v && c == w) <;> cases h4 : (a == w && c == v) <;>
                cases h5 : (a == w && c == u) <;> cases h6 : (a == u && c == w) <;>
                try rfl
                all_goals (
                  simp only [Bool.and_eq_true, beq_iff_eq] at *
                  first | (rcases h1 with ⟨rfl, rfl⟩; exact absurd (by simp [hpu, hpv]) hpac')
                        | (rcases h2 with ⟨rfl, rfl⟩; exact absurd (by simp [hpu, hpv]) hpac')
                        | (rcases h3 with ⟨rfl, rfl⟩; exact absurd (by simp [hpv, hpw]) hpac')
                        | (rcases h4 with ⟨rfl, rfl⟩; exact absurd (by simp [hpv, hpw]) hpac')
                        | (rcases h5 with ⟨rfl, rfl⟩; exact absurd (by simp [hpw, hpu]) hpac')
                        | (rcases h6 with ⟨rfl, rfl⟩; exact absurd (by simp [hpw, hpu]) hpac'))
              simp [hs, hax, hcx, ht] at hmac; exact hmac
            have h0 := hC.cross_nbrs_indep a b c haG hbG hcG hpab' hpac' hmabG hmacG
            rw [hm b c]
            have hs : isStarEdge x u v w b c = false := by unfold isStarEdge; simp [hbx, hcx]
            simp only [hs, Bool.false_eq_true, ↓reduceIte, hbx, hcx, or_self]
            split <;> omega
  · -- cross_c4_free
    -- Helper: if `x` is one of the 4 vertices with two neighbors `p ≠ q` in `G'` and `r ≠ x` also adjacent to `p, q`
    have no_c4_with_x : ∀ p q r, p ∈ G'.verts → q ∈ G'.verts → r ∈ G'.verts →
        p ≠ q → r ≠ x → part' p ≠ part' r → part' q ≠ part' r →
        G'.m p x = 2 → G'.m q x = 2 → G'.m p r = 2 → G'.m q r = 2 → False := by
      intro p q r hp hq hr hpq hrx hpr hqr hmpx hmqx hmpr hmqr
      have hpx' : p ≠ x := fun h => by subst h; rw [G'.loopless] at hmpx; omega
      have hqx' : q ≠ x := fun h => by subst h; rw [G'.loopless] at hmqx; omega
      have hpG : p ∈ G.verts := ((hverts p).mp hp).resolve_left hpx'
      have hqG : q ∈ G.verts := ((hverts q).mp hq).resolve_left hqx'
      have hrG : r ∈ G.verts := ((hverts r).mp hr).resolve_left hrx
      have hp_mem : p = u ∨ p = v ∨ p = w := by
        rw [hm p x] at hmpx
        have hs : isStarEdge x u v w p x = true := by
          by_cases h : isStarEdge x u v w p x = true
          · exact h
          · simp [h] at hmpx
        unfold isStarEdge at hs
        simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        rcases hs with ⟨rfl, _⟩ | ((rfl | rfl) | rfl)
        · exact absurd rfl hpx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hq_mem : q = u ∨ q = v ∨ q = w := by
        rw [hm q x] at hmqx
        have hs : isStarEdge x u v w q x = true := by
          by_cases h : isStarEdge x u v w q x = true
          · exact h
          · simp [h] at hmqx
        unfold isStarEdge at hs
        simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        rcases hs with ⟨rfl, _⟩ | ((rfl | rfl) | rfl)
        · exact absurd rfl hqx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hpr' : part r ≠ part p := Ne.symm (by rw [← hp_old p hpG, ← hp_old r hrG]; exact hpr)
      have hqr' : part r ≠ part q := Ne.symm (by rw [← hp_old q hqG, ← hp_old r hrG]; exact hqr)
      have hmrpG : G.m r p = 2 := by
        rw [G'.symm, hm r p] at hmpr
        have hs : isStarEdge x u v w r p = false := by unfold isStarEdge; simp [hrx, hpx']
        have ht : isTriEdge u v w r p = false := by
          unfold isTriEdge
          have hne_r : r ≠ u ∧ r ≠ v ∧ r ≠ w := by
            have hpp : part p = s := by rcases hp_mem with rfl | rfl | rfl <;> assumption
            refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; exact hpr' (by simp [hpu, hpv, hpw, hpp]))
          simp [hne_r.1, hne_r.2.1, hne_r.2.2]
        simp [hs, hrx, hpx', ht] at hmpr; exact hmpr
      have hmrqG : G.m r q = 2 := by
        rw [G'.symm, hm r q] at hmqr
        have hs : isStarEdge x u v w r q = false := by unfold isStarEdge; simp [hrx, hqx']
        have ht : isTriEdge u v w r q = false := by
          unfold isTriEdge
          have hne_r : r ≠ u ∧ r ≠ v ∧ r ≠ w := by
            have hpq' : part q = s := by rcases hq_mem with rfl | rfl | rfl <;> assumption
            refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; exact hqr' (by simp [hpu, hpv, hpw, hpq']))
          simp [hne_r.1, hne_r.2.1, hne_r.2.2]
        simp [hs, hrx, hqx', ht] at hmqr; exact hmqr
      have h0 := hC.cross_nbrs_indep r p q hrG hpG hqG hpr' hqr' hmrpG hmrqG
      rcases hp_mem with rfl | rfl | rfl <;> rcases hq_mem with rfl | rfl | rfl
      · exact hpq rfl
      · omega
      · rw [G.symm] at h0; omega
      · rw [G.symm] at h0; omega
      · exact hpq rfl
      · omega
      · omega
      · rw [G.symm] at h0; omega
      · exact hpq rfl
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ ha12 hb12 hpa hpb hpab hm11 hm12 hm21 hm22
    by_cases h1 : b₁ = x
    · subst b₁
      exact no_c4_with_x a₁ a₂ b₂ ha₁ ha₂ hb₂ ha12 hb12.symm
        (by rw [← hpb]; exact hpab) (by rw [← hpa, ← hpb]; exact hpab) hm11 hm21 hm12 hm22
    · by_cases h2 : b₂ = x
      · subst b₂
        exact no_c4_with_x a₁ a₂ b₁ ha₁ ha₂ hb₁ ha12 hb12
          hpab (by rw [← hpa]; exact hpab) hm12 hm22 hm11 hm21
      · by_cases h3 : a₁ = x
        · subst a₁
          exact no_c4_with_x b₁ b₂ a₂ hb₁ hb₂ ha₂ hb12 ha12.symm
            (by rw [← hpa]; exact hpab.symm) (by rw [← hpa, ← hpb]; exact hpab.symm)
            (by rw [G'.symm]; exact hm11) (by rw [G'.symm]; exact hm12)
            (by rw [G'.symm]; exact hm21) (by rw [G'.symm]; exact hm22)
        · by_cases h4 : a₂ = x
          · subst a₂
            exact no_c4_with_x b₁ b₂ a₁ hb₁ hb₂ ha₁ hb12 ha12
              hpab.symm (by rw [← hpb]; exact hpab.symm)
              (by rw [G'.symm]; exact hm21) (by rw [G'.symm]; exact hm22)
              (by rw [G'.symm]; exact hm11) (by rw [G'.symm]; exact hm12)
          · have ha₁G : a₁ ∈ G.verts := ((hverts a₁).mp ha₁).resolve_left h3
            have ha₂G : a₂ ∈ G.verts := ((hverts a₂).mp ha₂).resolve_left h4
            have hb₁G : b₁ ∈ G.verts := ((hverts b₁).mp hb₁).resolve_left h1
            have hb₂G : b₂ ∈ G.verts := ((hverts b₂).mp hb₂).resolve_left h2
            have hpa' : part a₁ = part a₂ := by rw [← hp_old a₁ ha₁G, ← hp_old a₂ ha₂G]; exact hpa
            have hpb' : part b₁ = part b₂ := by rw [← hp_old b₁ hb₁G, ← hp_old b₂ hb₂G]; exact hpb
            have hpab' : part a₁ ≠ part b₁ := by rw [← hp_old a₁ ha₁G, ← hp_old b₁ hb₁G]; exact hpab
            have hcross : ∀ p q, p ∈ G.verts → q ∈ G.verts → part p ≠ part q → G'.m p q = 2 → G.m p q = 2 := by
              intro p q hpG hqG hpq hmpq
              have hpx' : p ≠ x := fun h => hx (h ▸ hpG)
              have hqx' : q ≠ x := fun h => hx (h ▸ hqG)
              rw [hm p q] at hmpq
              have hs : isStarEdge x u v w p q = false := by unfold isStarEdge; simp [hpx', hqx']
              have ht : isTriEdge u v w p q = false := by
                unfold isTriEdge
                cases c1 : (p == u && q == v) <;> cases c2 : (p == v && q == u) <;>
                cases c3 : (p == v && q == w) <;> cases c4 : (p == w && q == v) <;>
                cases c5 : (p == w && q == u) <;> cases c6 : (p == u && q == w) <;>
                try rfl
                all_goals (
                  simp only [Bool.and_eq_true, beq_iff_eq] at *
                  first | (rcases c1 with ⟨rfl, rfl⟩; exact absurd (by simp [hpu, hpv]) hpq)
                        | (rcases c2 with ⟨rfl, rfl⟩; exact absurd (by simp [hpu, hpv]) hpq)
                        | (rcases c3 with ⟨rfl, rfl⟩; exact absurd (by simp [hpv, hpw]) hpq)
                        | (rcases c4 with ⟨rfl, rfl⟩; exact absurd (by simp [hpv, hpw]) hpq)
                        | (rcases c5 with ⟨rfl, rfl⟩; exact absurd (by simp [hpw, hpu]) hpq)
                        | (rcases c6 with ⟨rfl, rfl⟩; exact absurd (by simp [hpw, hpu]) hpq))
              simp [hs, hpx', hqx', ht] at hmpq; exact hmpq
            exact hC.cross_c4_free a₁ a₂ b₁ b₂ ha₁G ha₂G hb₁G hb₂G ha12 hb12 hpa' hpb' hpab'
              (hcross a₁ b₁ ha₁G hb₁G hpab' hm11)
              (hcross a₁ b₂ ha₁G hb₂G (by rw [← hpb']; exact hpab') hm12)
              (hcross a₂ b₁ ha₂G hb₁G (by rw [← hpa']; exact hpab') hm21)
              (hcross a₂ b₂ ha₂G hb₂G (by rw [← hpa', ← hpb']; exact hpab') hm22)

/-- **Theorem 2b (YY-Δ preserves class `C` and exact invariants `I₁, I₂`).** -/
theorem inClassC_preserved_yyDelta {G G' : MGraph} {part : Nat → Bool}
    (hC : InClassCWith G part) (hstep : YYDeltaStep G G') :
    InClassCWith G' part ∧ invI1 G' part = invI1 G part ∧ invI2 G' part = invI2 G part := by
  have hstep' := (yyDeltaStep_iff G G').mp hstep
  rcases hstep' with ⟨x, u, v, w, huv, hvw, hwu, hx, hu, hv, hw, hxu, hxv, hxw,
    hmu, hmv, hmw, _, hverts, hm⟩
  -- `u, v, w` are on side `!(part x)`
  have hpxu : part x ≠ part u := fun h => by have := hC.intra_le_one x u hx hu h; omega
  have hpxv : part x ≠ part v := fun h => by have := hC.intra_le_one x v hx hv h; omega
  have hpxw : part x ≠ part w := fun h => by have := hC.intra_le_one x w hx hw h; omega
  have hpuv : part u = part v := bool_ne_eq hpxu hpxv
  have hpvw : part v = part w := bool_ne_eq hpxv hpxw
  -- `{u, v, w}` is independent in `G`
  have h0uv : G.m u v = 0 := hC.cross_nbrs_indep x u v hx hu hv hpxu hpxv hmu hmv
  have h0vw : G.m v w = 0 := hC.cross_nbrs_indep x v w hx hv hw hpxv hpxw hmv hmw
  have h0wu : G.m w u = 0 := hC.cross_nbrs_indep x w u hx hw hu hpxw hpxu hmw hmu
  -- Exact invariants come directly from applying `deltaYYStep_invariants_exact` to `DeltaYYStep G' G`!
  have hinv : invI1 G' part = invI1 G part ∧ invI2 G' part = invI2 G part := by
    rcases hstep with ⟨u', v', w', x', huv', hvw', hwu', hu', hv', hw', hx', hmuv', hmvw', hmwu', hverts', hm'⟩
    have hmem_G : ∀ y ∈ G'.verts, y ∈ G.verts := fun y hy => (hverts' y).mpr (Or.inr hy)
    have hx'_G : x' ∈ G.verts := (hverts' x').mpr (Or.inl rfl)
    have hpx'u' : part x' ≠ part u' := fun h => by
      have hm1 : G.m x' u' = 2 := by rw [hm' x' u']; simp [isStarEdge]
      have := hC.intra_le_one x' u' hx'_G (hmem_G u' hu') h; omega
    have hpx'v' : part x' ≠ part v' := fun h => by
      have hm1 : G.m x' v' = 2 := by rw [hm' x' v']; simp [isStarEdge]
      have := hC.intra_le_one x' v' hx'_G (hmem_G v' hv') h; omega
    have hpx'w' : part x' ≠ part w' := fun h => by
      have hm1 : G.m x' w' = 2 := by rw [hm' x' w']; simp [isStarEdge]
      have := hC.intra_le_one x' w' hx'_G (hmem_G w' hw') h; omega
    have hs_eq : part x' = !(part u') := bool_ne_not_eq hpx'u'
    have hpv' : part v' = part u' := (bool_ne_eq hpx'u' hpx'v').symm
    have hpw' : part w' = part u' := (bool_ne_eq hpx'u' hpx'w').symm
    have h := deltaYYStep_invariants_exact (part u') huv' hvw' hwu' hu' hv' hw' hx'
      hmuv' hmvw' hmwu' hverts' hm' rfl hpv' hpw' hs_eq (fun _ _ => rfl)
    exact ⟨h.1.symm, h.2.symm⟩
  refine ⟨?_, hinv.1, hinv.2⟩
  constructor
  · -- intra_le_one
    intro a b ha hb hpab
    have ⟨hax, haG⟩ := (hverts a).mp ha
    have ⟨hbx, hbG⟩ := (hverts b).mp hb
    rw [hm a b]
    simp only [hax, hbx, or_self, ↓reduceIte]
    by_cases ht : isTriEdge u v w a b = true
    · simp only [ht, ↓reduceIte]
      unfold isTriEdge at ht
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
      · omega
      · rw [G.symm]; omega
      · omega
      · rw [G.symm]; omega
      · omega
      · rw [G.symm]; omega
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      exact hC.intra_le_one a b haG hbG hpab
  · -- cross_zero_or_two
    intro a b ha hb hpab
    have ⟨hax, haG⟩ := (hverts a).mp ha
    have ⟨hbx, hbG⟩ := (hverts b).mp hb
    have ht : isTriEdge u v w a b = false := by
      unfold isTriEdge
      cases c1 : (a == u && b == v) <;> cases c2 : (a == v && b == u) <;>
      cases c3 : (a == v && b == w) <;> cases c4 : (a == w && b == v) <;>
      cases c5 : (a == w && b == u) <;> cases c6 : (a == u && b == w) <;>
      try rfl
      all_goals (
        simp only [Bool.and_eq_true, beq_iff_eq] at *
        first | (rcases c1 with ⟨rfl, rfl⟩; exact absurd hpuv hpab)
              | (rcases c2 with ⟨rfl, rfl⟩; exact absurd hpuv.symm hpab)
              | (rcases c3 with ⟨rfl, rfl⟩; exact absurd hpvw hpab)
              | (rcases c4 with ⟨rfl, rfl⟩; exact absurd hpvw.symm hpab)
              | (rcases c5 with ⟨rfl, rfl⟩; exact absurd (hpuv.trans hpvw).symm hpab)
              | (rcases c6 with ⟨rfl, rfl⟩; exact absurd (hpuv.trans hpvw) hpab))
    rw [hm a b]
    simp only [hax, hbx, or_self, ↓reduceIte, ht, Bool.false_eq_true]
    exact hC.cross_zero_or_two a b haG hbG hpab
  · -- cross_nbrs_indep
    intro a b c ha hb hc hpab hpac hmab hmac
    have ⟨hax, haG⟩ := (hverts a).mp ha
    have ⟨hbx, hbG⟩ := (hverts b).mp hb
    have ⟨hcx, hcG⟩ := (hverts c).mp hc
    have hcross_eq : ∀ p q, p ∈ G'.verts → q ∈ G'.verts → part p ≠ part q → G'.m p q = G.m p q := by
      intro p q hp hq hpq
      have ⟨hpx', _⟩ := (hverts p).mp hp
      have ⟨hqx', _⟩ := (hverts q).mp hq
      have ht : isTriEdge u v w p q = false := by
        unfold isTriEdge
        cases c1 : (p == u && q == v) <;> cases c2 : (p == v && q == u) <;>
        cases c3 : (p == v && q == w) <;> cases c4 : (p == w && q == v) <;>
        cases c5 : (p == w && q == u) <;> cases c6 : (p == u && q == w) <;>
        try rfl
        all_goals (
          simp only [Bool.and_eq_true, beq_iff_eq] at *
          first | (rcases c1 with ⟨rfl, rfl⟩; exact absurd hpuv hpq)
                | (rcases c2 with ⟨rfl, rfl⟩; exact absurd hpuv.symm hpq)
                | (rcases c3 with ⟨rfl, rfl⟩; exact absurd hpvw hpq)
                | (rcases c4 with ⟨rfl, rfl⟩; exact absurd hpvw.symm hpq)
                | (rcases c5 with ⟨rfl, rfl⟩; exact absurd (hpuv.trans hpvw).symm hpq)
                | (rcases c6 with ⟨rfl, rfl⟩; exact absurd (hpuv.trans hpvw) hpq))
      rw [hm p q]; simp [hpx', hqx', ht]
    have hmabG : G.m a b = 2 := by rw [← hcross_eq a b ha hb hpab]; exact hmab
    have hmacG : G.m a c = 2 := by rw [← hcross_eq a c ha hc hpac]; exact hmac
    have h0 := hC.cross_nbrs_indep a b c haG hbG hcG hpab hpac hmabG hmacG
    rw [hm b c]
    simp only [hbx, hcx, or_self, ↓reduceIte]
    by_cases ht : isTriEdge u v w b c = true
    · -- `b, c` are distinct elements of `{u, v, w}` -> `(b, c, x, a)` is a cross `C_4` in `G`!
      exfalso
      have hbc : b ≠ c := fun h => by subst h; rw [isTriEdge_self u v w b huv hvw hwu] at ht; exact Bool.false_ne_true ht
      have hmb_x : G.m b x = 2 := by
        unfold isTriEdge at ht
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
        rw [G.symm]
        rcases ht with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;>
          assumption
      have hmc_x : G.m c x = 2 := by
        unfold isTriEdge at ht
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
        rw [G.symm]
        rcases ht with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;>
          assumption
      have hpxb : part x ≠ part b := fun h => by have := hC.intra_le_one x b hx hbG h; rw [G.symm] at hmb_x; omega
      have hpxc : part x ≠ part c := fun h => by have := hC.intra_le_one x c hx hcG h; rw [G.symm] at hmc_x; omega
      have hpbc : part b = part c := bool_ne_eq hpxb hpxc
      have hpxa : part x = part a := bool_ne_eq hpxb.symm hpab.symm
      exact hC.cross_c4_free b c x a hbG hcG hx haG hbc hax.symm hpbc hpxa hpxb.symm
        hmb_x (by rw [G.symm]; exact hmabG) hmc_x (by rw [G.symm]; exact hmacG)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact h0
  · -- cross_c4_free
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ ha12 hb12 hpa hpb hpab hm11 hm12 hm21 hm22
    have hcross_eq : ∀ p q, p ∈ G'.verts → q ∈ G'.verts → part p ≠ part q → G'.m p q = G.m p q := by
      intro p q hp hq hpq
      have ⟨hpx', _⟩ := (hverts p).mp hp
      have ⟨hqx', _⟩ := (hverts q).mp hq
      have ht : isTriEdge u v w p q = false := by
        unfold isTriEdge
        cases c1 : (p == u && q == v) <;> cases c2 : (p == v && q == u) <;>
        cases c3 : (p == v && q == w) <;> cases c4 : (p == w && q == v) <;>
        cases c5 : (p == w && q == u) <;> cases c6 : (p == u && q == w) <;>
        try rfl
        all_goals (
          simp only [Bool.and_eq_true, beq_iff_eq] at *
          first | (rcases c1 with ⟨rfl, rfl⟩; exact absurd hpuv hpq)
                | (rcases c2 with ⟨rfl, rfl⟩; exact absurd hpuv.symm hpq)
                | (rcases c3 with ⟨rfl, rfl⟩; exact absurd hpvw hpq)
                | (rcases c4 with ⟨rfl, rfl⟩; exact absurd hpvw.symm hpq)
                | (rcases c5 with ⟨rfl, rfl⟩; exact absurd (hpuv.trans hpvw).symm hpq)
                | (rcases c6 with ⟨rfl, rfl⟩; exact absurd (hpuv.trans hpvw) hpq))
      rw [hm p q]; simp [hpx', hqx', ht]
    exact hC.cross_c4_free a₁ a₂ b₁ b₂
      ((hverts a₁).mp ha₁).2 ((hverts a₂).mp ha₂).2 ((hverts b₁).mp hb₁).2 ((hverts b₂).mp hb₂).2
      ha12 hb12 hpa hpb hpab
      (by rw [← hcross_eq a₁ b₁ ha₁ hb₁ hpab]; exact hm11)
      (by rw [← hcross_eq a₁ b₂ ha₁ hb₂ (by rw [← hpb]; exact hpab)]; exact hm12)
      (by rw [← hcross_eq a₂ b₁ ha₂ hb₁ (by rw [← hpa]; exact hpab)]; exact hm21)
      (by rw [← hcross_eq a₂ b₂ ha₂ hb₂ (by rw [← hpa, ← hpb]; exact hpab)]; exact hm22)

/-- Class `C` and invariants `I₁, I₂` are preserved along any `DeltaYYEquiv` chain. -/
theorem inClassC_preserved_equiv {G₁ G₂ : MGraph} {part₁ : Nat → Bool}
    (hC : InClassCWith G₁ part₁) (heq : DeltaYYEquiv G₁ G₂) :
    ∃ part₂, InClassCWith G₂ part₂ ∧ invI1 G₂ part₂ = invI1 G₁ part₁ ∧ invI2 G₂ part₂ = invI2 G₁ part₁ := by
  induction heq generalizing part₁ with
  | refl G => exact ⟨part₁, hC, rfl, rfl⟩
  | step_deltaYY hs _ ih =>
    obtain ⟨part', hC', hI1, hI2⟩ := inClassC_preserved_deltaYY hC hs
    obtain ⟨part₂, hC₂, hI1', hI2'⟩ := ih hC'
    exact ⟨part₂, hC₂, hI1'.trans hI1, hI2'.trans hI2⟩
  | step_yyDelta hs _ ih =>
    obtain ⟨hC', hI1, hI2⟩ := inClassC_preserved_yyDelta hC hs
    obtain ⟨part₂, hC₂, hI1', hI2'⟩ := ih hC'
    exact ⟨part₂, hC₂, hI1'.trans hI1, hI2'.trans hI2⟩

/-- **Theorem 2c (Sharp Vertex & Multiplicity Bounds for Simple 6-Regular Graphs):**
For every simple 6-regular graph `G₀` on `n` vertices and every `G` with `DeltaYYEquiv G₀ G`,
`n ≤ |V(G)| ≤ 2 * n` and `∀ u v, G.m u v ≤ 2`. -/
theorem simple_6reg_vertex_bounds {G₀ G : MGraph}
    (hS : G₀.isSimple6Regular) (heq : DeltaYYEquiv G₀ G) :
    G₀.verts.length ≤ G.verts.length ∧
    G.verts.length ≤ 2 * G₀.verts.length ∧
    ∀ u v, G.m u v ≤ 2 := by
  have hC₀ : InClassCWith G₀ (fun _ => false) := inClassCWith_of_simple hS.1
  have hA₀ : countSide G₀ (fun _ => false) false = G₀.verts.length := by
    unfold countSide; simp
  have hB₀ : countSide G₀ (fun _ => false) true = 0 := by
    unfold countSide
    have : G₀.verts.filter (fun _ => (false == true)) = [] := by
      induction G₀.verts with | nil => rfl | cons _ _ ih => exact ih
    rw [this]; rfl
  have heB₀ : intraEdges G₀ (fun _ => false) true = 0 := by
    unfold intraEdges intraTwoEdges
    have : sumMap G₀.verts (fun u => sumMap G₀.verts (fun v =>
        if (false == true) && (false == true) then G₀.m u v else 0)) = 0 := by
      apply sumMap_eq_zero_iff.mpr; intro u _
      apply sumMap_eq_zero_iff.mpr; intro v _; rfl
    rw [this]
  have heA₀ : intraEdges G₀ (fun _ => false) false = 3 * G₀.verts.length := by
    have h2 := two_mul_intraEdges G₀ (fun _ => false) false
    have hsum : intraTwoEdges G₀ (fun _ => false) false = 6 * G₀.verts.length := by
      unfold intraTwoEdges
      have h1 : sumMap G₀.verts (fun u => sumMap G₀.verts (fun v =>
          if (false == false) && (false == false) then G₀.m u v else 0)) =
          sumMap G₀.verts (fun u => G₀.deg u) := by
        apply sumMap_congr; intro u _; rfl
      rw [h1, sumMap_congr (fun u hu => hS.2 u hu), sumMap_const]
    omega
  have hI1₀ : invI1 G₀ (fun _ => false) = 3 * G₀.verts.length := by
    unfold invI1; omega
  have hI2₀ : invI2 G₀ (fun _ => false) = 3 * G₀.verts.length := by
    unfold invI2; omega
  obtain ⟨part, hC, hI1, hI2⟩ := inClassC_preserved_equiv hC₀ heq
  have hregG : G.isRegular 6 := deltaYYEquiv_preserves_6reg heq hS.2
  have hsumAB : countSide G part false + countSide G part true = G.verts.length := countSide_add G part
  -- Upper bound `|V(G)| ≤ 2n`
  have hAle : countSide G part false ≤ G₀.verts.length := by
    unfold invI1 at hI1; omega
  have hBle : countSide G part true ≤ G₀.verts.length := by
    unfold invI2 at hI2; omega
  -- Lower bound `n ≤ |V(G)|` via `e_A ≤ 3|A|`
  have heA_le : intraEdges G part false ≤ 3 * countSide G part false := by
    have h2 := two_mul_intraEdges G part false
    have hle : intraTwoEdges G part false ≤ 6 * countSide G part false := by
      unfold intraTwoEdges
      have hstep1 : sumMap G.verts (fun u => sumMap G.verts (fun v =>
          if part u == false && part v == false then G.m u v else 0)) ≤
          sumMap G.verts (fun u => if part u == false then G.deg u else 0) := by
        apply sumMap_le_sumMap; intro u hu
        by_cases hpu : part u == false
        · simp only [hpu, Bool.true_and, ↓reduceIte]
          unfold deg
          apply sumMap_le_sumMap; intro v _
          by_cases hpv : part v == false <;> simp [hpv]
        · simp only [hpu, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have : sumMap G.verts (fun _ => 0) = 0 := sumMap_eq_zero_iff.mpr (fun _ _ => rfl)
          omega
      have hstep2 : sumMap G.verts (fun u => if part u == false then G.deg u else 0) =
          6 * countSide G part false := by
        rw [← sumMap_filter_eq_sumMap_ite]
        have hcongr : sumMap (G.verts.filter (fun u => part u == false)) (fun u => G.deg u) =
            sumMap (G.verts.filter (fun u => part u == false)) (fun _ => 6) := by
          apply sumMap_congr; intro u hu
          exact hregG u (List.mem_filter.mp hu).1
        rw [hcongr, sumMap_const]; rfl
      omega
    omega
  refine ⟨by unfold invI2 at hI2; omega, by omega, ?_⟩
  intro u v
  by_cases hmpos : G.m u v > 0
  · have ⟨hu, hv⟩ := G.supported u v hmpos
    by_cases hp : part u = part v
    · have := hC.intra_le_one u v hu hv hp; omega
    · rcases hC.cross_zero_or_two u v hu hv hp with h0 | h2 <;> omega
  · omega

/-! ### Independent-Set Reduction (shared by Theorems 2, 3, and 4) -/

/-- `I : Nat → Bool` is an independent set of `H`. -/
def IsIndepSet (H : MGraph) (I : Nat → Bool) : Prop :=
  ∀ u v, I u = true → I v = true → H.m u v = 0

/-- Number of common neighbors of `u` and `v` in `H` that belong to `I`. -/
def commonIndepCount (H : MGraph) (I : Nat → Bool) (u v : Nat) : Nat :=
  (H.verts.filter (fun x => I x && (H.m x u == 1) && (H.m x v == 1))).length

/-- Apply YY-Δ to every vertex in an independent set `I` of `H` inside `2H`. -/
def reduceIndepSet (H : MGraph) (I : Nat → Bool) : MGraph where
  verts := H.verts.filter (fun v => !I v)
  nodup := H.nodup.filter _
  m u v :=
    if u ∈ H.verts ∧ v ∈ H.verts ∧ I u = false ∧ I v = false ∧ u ≠ v then
      2 * H.m u v + commonIndepCount H I u v
    else 0
  loopless u := by
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  symm u v := by
    have hcomm : commonIndepCount H I u v = commonIndepCount H I v u := by
      unfold commonIndepCount
      have hfn : (fun x => I x && (H.m x u == 1) && (H.m x v == 1)) =
          (fun x => I x && (H.m x v == 1) && (H.m x u == 1)) := by
        funext x
        cases I x <;> cases (H.m x u == 1) <;> cases (H.m x v == 1) <;> rfl
      rw [hfn]
    by_cases h : u ∈ H.verts ∧ v ∈ H.verts ∧ I u = false ∧ I v = false ∧ u ≠ v
    · have h' : v ∈ H.verts ∧ u ∈ H.verts ∧ I v = false ∧ I u = false ∧ v ≠ u :=
        ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.symm⟩
      rw [if_pos h, if_pos h', H.symm u v, hcomm]
    · have h' : ¬ (v ∈ H.verts ∧ u ∈ H.verts ∧ I v = false ∧ I u = false ∧ v ≠ u) :=
        fun ⟨hv, hu, hiv, hiu, hvu⟩ => h ⟨hu, hv, hiu, hiv, hvu.symm⟩
      rw [if_neg h, if_neg h']
  supported u v h := by
    by_cases hc : u ∈ H.verts ∧ v ∈ H.verts ∧ I u = false ∧ I v = false ∧ u ≠ v
    · exact ⟨List.mem_filter.mpr ⟨hc.1, by simp [hc.2.2.1]⟩,
             List.mem_filter.mpr ⟨hc.2.1, by simp [hc.2.2.2.1]⟩⟩
    · simp [hc] at h

theorem reduceIndepSet_empty_eq_double (H : MGraph) :
    (reduceIndepSet H (fun _ => false)).verts = H.verts ∧
    ∀ u v, (reduceIndepSet H (fun _ => false)).m u v = (doubleGraph H).m u v := by
  constructor
  · simp [reduceIndepSet]
  · intro u v
    have h0 : commonIndepCount H (fun _ => false) u v = 0 := by
      unfold commonIndepCount
      have : H.verts.filter (fun x => false && (H.m x u == 1) && (H.m x v == 1)) = [] := by
        induction H.verts with | nil => rfl | cons _ _ ih => exact ih
      rw [this]; rfl
    unfold reduceIndepSet doubleGraph
    dsimp only
    rw [h0, Nat.add_zero]
    by_cases h : u ∈ H.verts ∧ v ∈ H.verts ∧ u ≠ v
    · simp [h]
    · rw [if_neg (by intro hc; exact h ⟨hc.1, hc.2.1, hc.2.2.2.2⟩)]
      match hmuv : H.m u v with
      | 0 => rfl
      | k + 1 =>
        exfalso
        have ⟨hu, hv⟩ := H.supported u v (by omega)
        have hne : u ≠ v := fun heq => by subst heq; rw [H.loopless] at hmuv; omega
        exact h ⟨hu, hv, hne⟩

/-- Helper: in a simple cubic graph, every active vertex has 3 distinct neighbors. -/
theorem cubic_three_neighbors {H : MGraph} (hH : H.isSimpleCubic) {x : Nat} (hx : x ∈ H.verts) :
    ∃ u v w : Nat,
      u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
      u ∈ H.verts ∧ v ∈ H.verts ∧ w ∈ H.verts ∧
      x ≠ u ∧ x ≠ v ∧ x ≠ w ∧
      H.m x u = 1 ∧ H.m x v = 1 ∧ H.m x w = 1 ∧
      ∀ y, y ≠ u → y ≠ v → y ≠ w → H.m x y = 0 := by
  have hdeg : H.deg x = 3 := hH.2 x hx
  obtain ⟨u, hu, hmu_pos⟩ := exists_mem_pos_of_sumMap_pos (by unfold deg at hdeg; omega : sumMap H.verts (fun y => H.m x y) > 0)
  have hmu : H.m x u = 1 := by have := hH.1 x u; omega
  have h1 := sumMap_erase hu (fun y => H.m x y)
  have hrem1 : sumMap (H.verts.erase u) (fun y => H.m x y) = 2 := by unfold deg at hdeg; omega
  obtain ⟨v, hv_e, hmv_pos⟩ := exists_mem_pos_of_sumMap_pos (by omega : sumMap (H.verts.erase u) (fun y => H.m x y) > 0)
  have ⟨hvu, hv⟩ := (mem_erase_of_nodup H.nodup).mp hv_e
  have hmv : H.m x v = 1 := by have := hH.1 x v; omega
  obtain ⟨w, hw, hwx, hwu, hwv, hmw, hother⟩ := cubic_third_neighbor hH hx hvu.symm hmu hmv
  have hxu : x ≠ u := fun h => by subst h; rw [H.loopless] at hmu; omega
  have hxv : x ≠ v := fun h => by subst h; rw [H.loopless] at hmv; omega
  exact ⟨u, v, w, hvu.symm, hwv.symm, hwu, hu, hv, hw, hxu, hxv, hwx.symm, hmu, hmv, hmw, hother⟩

/-- Adding a vertex `x` (with no neighbors in `I`) to `I` corresponds to a single `YYDeltaStep`. -/
theorem reduceIndepSet_step {H : MGraph} (hH : H.isSimpleCubic) {I : Nat → Bool}
    (x : Nat) (hx : x ∈ H.verts) (hIx : I x = false)
    (hnbrs : ∀ y, H.m x y = 1 → I y = false) :
    YYDeltaStep (reduceIndepSet H I) (reduceIndepSet H (fun a => (a == x) || I a)) := by
  let I' : Nat → Bool := fun a => (a == x) || I a
  obtain ⟨u, v, w, huv, hvw, hwu, hu, hv, hw, hxu, hxv, hxw, hmu, hmv, hmw, hother⟩ :=
    cubic_three_neighbors hH hx
  have hIu : I u = false := hnbrs u hmu
  have hIv : I v = false := hnbrs v hmv
  have hIw : I w = false := hnbrs w hmw
  have hx_no_common : ∀ y, commonIndepCount H I x y = 0 := by
    intro y
    unfold commonIndepCount
    have h0 : (H.verts.filter (fun z => I z && (H.m z x == 1) && (H.m z y == 1))).length = 0 := by
      have : H.verts.filter (fun z => I z && (H.m z x == 1) && (H.m z y == 1)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        have hcond := (List.mem_filter.mp hz).2
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hxz : H.m x z = 1 := by rw [H.symm]; exact hcond.1.2
        have hIz := hnbrs z hxz
        rw [hIz] at hcond
        exact Bool.false_ne_true hcond.1.1
      rw [this]; rfl
    exact h0
  rw [yyDeltaStep_iff]
  refine ⟨x, u, v, w, huv, hvw, hwu,
    List.mem_filter.mpr ⟨hx, by simp [hIx]⟩,
    List.mem_filter.mpr ⟨hu, by simp [hIu]⟩,
    List.mem_filter.mpr ⟨hv, by simp [hIv]⟩,
    List.mem_filter.mpr ⟨hw, by simp [hIw]⟩,
    hxu, hxv, hxw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (reduceIndepSet H I).m x u = 2
    simp [reduceIndepSet, hx, hu, hIx, hIu, hxu, hmu, hx_no_common]
  · show (reduceIndepSet H I).m x v = 2
    simp [reduceIndepSet, hx, hv, hIx, hIv, hxv, hmv, hx_no_common]
  · show (reduceIndepSet H I).m x w = 2
    simp [reduceIndepSet, hx, hw, hIx, hIw, hxw, hmw, hx_no_common]
  · intro y hyu hyv hyw
    have hxy : H.m x y = 0 := hother y hyu hyv hyw
    simp [reduceIndepSet, hxy, hx_no_common]
  · intro y
    simp only [reduceIndepSet, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne]
    constructor
    · rintro ⟨hy, hyx, hIy⟩; exact ⟨hyx, hy, hIy⟩
    · rintro ⟨hyx, hy, hIy⟩; exact ⟨hy, hyx, hIy⟩
  · intro a b
    by_cases hxab : a = x ∨ b = x
    · simp only [hxab, ↓reduceIte]
      rcases hxab with rfl | rfl <;> simp [reduceIndepSet]
    · simp only [hxab, ↓reduceIte]
      have hax : a ≠ x := fun h => hxab (Or.inl h)
      have hbx : b ≠ x := fun h => hxab (Or.inr h)
      have hIa : I' a = I a := by simp [I', hax]
      have hIb : I' b = I b := by simp [I', hbx]
      -- Compare `commonIndepCount H I' a b` and `commonIndepCount H I a b`
      have hcomm : commonIndepCount H I' a b =
          commonIndepCount H I a b + (if H.m x a == 1 && H.m x b == 1 then 1 else 0) := by
        unfold commonIndepCount
        have hlen1 : (H.verts.filter (fun z => I' z && (H.m z a == 1) && (H.m z b == 1))).length =
            sumMap H.verts (fun z => if I' z && (H.m z a == 1) && (H.m z b == 1) then 1 else 0) := by
          rw [← sumMap_filter_eq_sumMap_ite, sumMap_const]; omega
        have hlen2 : (H.verts.filter (fun z => I z && (H.m z a == 1) && (H.m z b == 1))).length =
            sumMap H.verts (fun z => if I z && (H.m z a == 1) && (H.m z b == 1) then 1 else 0) := by
          rw [← sumMap_filter_eq_sumMap_ite, sumMap_const]; omega
        have h1 := sumMap_erase hx (fun z => if I' z && (H.m z a == 1) && (H.m z b == 1) then 1 else 0)
        have h2 := sumMap_erase hx (fun z => if I z && (H.m z a == 1) && (H.m z b == 1) then 1 else 0)
        have hcongr : sumMap (H.verts.erase x) (fun z => if I' z && (H.m z a == 1) && (H.m z b == 1) then 1 else 0) =
            sumMap (H.verts.erase x) (fun z => if I z && (H.m z a == 1) && (H.m z b == 1) then 1 else 0) := by
          apply sumMap_congr; intro z hz
          have hzx : z ≠ x := ((mem_erase_of_nodup H.nodup).mp hz).1
          simp [I', hzx]
        have hIx' : I' x = true := by simp [I']
        simp only [hIx', Bool.true_and, hIx, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1 h2
        omega
      by_cases hcond : a ∈ H.verts ∧ b ∈ H.verts ∧ I a = false ∧ I b = false ∧ a ≠ b
      · have hcond' : a ∈ H.verts ∧ b ∈ H.verts ∧ I' a = false ∧ I' b = false ∧ a ≠ b := by
          rw [hIa, hIb]; exact hcond
        have htri_iff : (H.m x a == 1 && H.m x b == 1) = isTriEdge u v w a b := by
          have hab_ne : a ≠ b := hcond.2.2.2.2
          by_cases htri : isTriEdge u v w a b = true
          · rw [htri]
            unfold isTriEdge at htri
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at htri
            rcases htri with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;>
              simp [hmu, hmv, hmw]
          · have htri_f : isTriEdge u v w a b = false := Bool.eq_false_iff.mpr htri
            rw [htri_f]
            by_cases hxa : H.m x a = 1
            · by_cases hxb : H.m x b = 1
              · exfalso
                have ha_mem : a = u ∨ a = v ∨ a = w := by
                  by_cases h1 : a = u; · exact Or.inl h1
                  by_cases h2 : a = v; · exact Or.inr (Or.inl h2)
                  by_cases h3 : a = w; · exact Or.inr (Or.inr h3)
                  have := hother a h1 h2 h3; omega
                have hb_mem : b = u ∨ b = v ∨ b = w := by
                  by_cases h1 : b = u; · exact Or.inl h1
                  by_cases h2 : b = v; · exact Or.inr (Or.inl h2)
                  by_cases h3 : b = w; · exact Or.inr (Or.inr h3)
                  have := hother b h1 h2 h3; omega
                rcases ha_mem with rfl | rfl | rfl <;> rcases hb_mem with rfl | rfl | rfl
                · exact hab_ne rfl
                · simp [isTriEdge] at htri_f
                · simp [isTriEdge] at htri_f
                · simp [isTriEdge] at htri_f
                · exact hab_ne rfl
                · simp [isTriEdge] at htri_f
                · simp [isTriEdge] at htri_f
                · simp [isTriEdge] at htri_f
                · exact hab_ne rfl
              · simp [hxb]
            · simp [hxa]
        show (if a ∈ H.verts ∧ b ∈ H.verts ∧ I' a = false ∧ I' b = false ∧ a ≠ b then
            2 * H.m a b + commonIndepCount H I' a b else 0) =
          if isTriEdge u v w a b = true then
            (if a ∈ H.verts ∧ b ∈ H.verts ∧ I a = false ∧ I b = false ∧ a ≠ b then
              2 * H.m a b + commonIndepCount H I a b else 0) + 1
          else (if a ∈ H.verts ∧ b ∈ H.verts ∧ I a = false ∧ I b = false ∧ a ≠ b then
              2 * H.m a b + commonIndepCount H I a b else 0)
        rw [if_pos hcond', if_pos hcond, hcomm, htri_iff]
        cases isTriEdge u v w a b <;> simp <;> omega
      · have hcond' : ¬ (a ∈ H.verts ∧ b ∈ H.verts ∧ I' a = false ∧ I' b = false ∧ a ≠ b) := by
          rw [hIa, hIb]; exact hcond
        have htri_f : isTriEdge u v w a b = false := by
          by_cases ht : isTriEdge u v w a b = true
          · exfalso
            unfold isTriEdge at ht
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
            rcases ht with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
            · exact hcond ⟨hu, hv, hIu, hIv, huv⟩
            · exact hcond ⟨hv, hu, hIv, hIu, huv.symm⟩
            · exact hcond ⟨hv, hw, hIv, hIw, hvw⟩
            · exact hcond ⟨hw, hv, hIw, hIv, hvw.symm⟩
            · exact hcond ⟨hw, hu, hIw, hIu, hwu⟩
            · exact hcond ⟨hu, hw, hIu, hIw, hwu.symm⟩
          · exact Bool.eq_false_iff.mpr ht
        show (if a ∈ H.verts ∧ b ∈ H.verts ∧ I' a = false ∧ I' b = false ∧ a ≠ b then
            2 * H.m a b + commonIndepCount H I' a b else 0) =
          if isTriEdge u v w a b = true then
            (if a ∈ H.verts ∧ b ∈ H.verts ∧ I a = false ∧ I b = false ∧ a ≠ b then
              2 * H.m a b + commonIndepCount H I a b else 0) + 1
          else (if a ∈ H.verts ∧ b ∈ H.verts ∧ I a = false ∧ I b = false ∧ a ≠ b then
              2 * H.m a b + commonIndepCount H I a b else 0)
        rw [if_neg hcond', if_neg hcond, htri_f]
        simp

/-- Helper: if two `MGraph`s have the same vertex membership and same edge multiplicities,
any `DeltaYYEquiv` to one transfers to the other. -/
theorem deltaYYStep_congr_left {G₁ G₂ G₃ : MGraph}
    (hv : ∀ y, y ∈ G₁.verts ↔ y ∈ G₂.verts) (hm : ∀ a b, G₁.m a b = G₂.m a b)
    (h : DeltaYYStep G₁ G₃) : DeltaYYStep G₂ G₃ := by
  rcases h with ⟨u, v, w, x, huv, hvw, hwu, hu, hv', hw, hx, hmuv, hmvw, hmwu, hverts, hm'⟩
  refine ⟨u, v, w, x, huv, hvw, hwu, (hv u).mp hu, (hv v).mp hv', (hv w).mp hw,
    fun h => hx ((hv x).mpr h), by rw [← hm]; exact hmuv, by rw [← hm]; exact hmvw,
    by rw [← hm]; exact hmwu, fun y => by rw [hverts, hv], fun a b => by rw [hm', hm]⟩

theorem deltaYYStep_congr_right {G₁ G₂ G₃ : MGraph}
    (hv : ∀ y, y ∈ G₂.verts ↔ y ∈ G₃.verts) (hm : ∀ a b, G₂.m a b = G₃.m a b)
    (h : DeltaYYStep G₁ G₂) : DeltaYYStep G₁ G₃ := by
  rcases h with ⟨u, v, w, x, huv, hvw, hwu, hu, hv', hw, hx, hmuv, hmvw, hmwu, hverts, hm'⟩
  refine ⟨u, v, w, x, huv, hvw, hwu, hu, hv', hw, hx, hmuv, hmvw, hmwu,
    fun y => by rw [← hv, hverts], fun a b => by rw [← hm, hm']⟩

/-- Reducing any independent set `I` of a simple cubic graph `H` is reachable from `2H` via YY-Δ steps. -/
theorem reduceIndepSet_equiv_double {H : MGraph} (hH : H.isSimpleCubic)
    (I : Nat → Bool) (hI : IsIndepSet H I) :
    DeltaYYEquiv (doubleGraph H) (reduceIndepSet H I) := by
  -- Induct on the list `L` of vertices in `H.verts` with `I v = true`.
  have haux : ∀ (L : List Nat), L.Nodup → (∀ v ∈ L, v ∈ H.verts ∧ I v = true) →
      ∀ (J : Nat → Bool), (∀ v ∈ H.verts, J v = true → I v = true) →
      (∀ v ∈ L, J v = false) →
      DeltaYYEquiv (reduceIndepSet H J) (reduceIndepSet H (fun a => (L.any (· == a)) || J a)) := by
    intro L
    induction L with
    | nil =>
      intro _ _ J _ _
      exact .refl _
    | cons x xs ih =>
      intro hnodup hL J hJI hJ_L
      have ⟨hx_not_xs, hxs_nodup⟩ := List.nodup_cons.mp hnodup
      have ⟨hx_H, hx_I⟩ := hL x (List.mem_cons_self ..)
      have hJx : J x = false := hJ_L x (List.mem_cons_self ..)
      have hnbrs : ∀ y, H.m x y = 1 → J y = false := by
        intro y hxy
        have hy_H : y ∈ H.verts := (H.supported x y (by omega)).2
        cases hJy : J y
        · rfl
        · exfalso
          have hy_I : I y = true := hJI y hy_H hJy
          have h0 := hI x y hx_I hy_I
          omega
      have hstep := reduceIndepSet_step hH x hx_H hJx hnbrs
      let J₁ : Nat → Bool := fun a => (a == x) || J a
      have hJ₁_I : ∀ v ∈ H.verts, J₁ v = true → I v = true := by
        intro v hv hJv
        simp only [J₁, Bool.or_eq_true, beq_iff_eq] at hJv
        rcases hJv with rfl | hJ
        · exact hx_I
        · exact hJI v hv hJ
      have hJ₁_xs : ∀ v ∈ xs, J₁ v = false := by
        intro v hv
        have hvx : v ≠ x := fun h => hx_not_xs (h ▸ hv)
        simp [J₁, hvx, hJ_L v (List.mem_cons_of_mem x hv)]
      have hrest := ih hxs_nodup (fun v hv => hL v (List.mem_cons_of_mem x hv)) J₁ hJ₁_I hJ₁_xs
      -- `reduceIndepSet H (fun a => (xs.any (· == a)) || J₁ a)` equals `reduceIndepSet H (fun a => ((x :: xs).any (· == a)) || J a)`
      have hfun_eq : (fun a => (xs.any (· == a)) || J₁ a) =
          (fun a => ((x :: xs).any (· == a)) || J a) := by
        funext a
        simp only [J₁, List.any_cons]
        by_cases hax : a = x
        · subst hax; simp
        · have h1 : (a == x) = false := beq_false_of_ne hax
          have h2 : (x == a) = false := beq_false_of_ne (Ne.symm hax)
          simp [h1, h2]
      rw [hfun_eq] at hrest
      exact .step_yyDelta hstep hrest
  let L := H.verts.filter I
  have hL_nodup : L.Nodup := H.nodup.filter I
  have hL_prop : ∀ v ∈ L, v ∈ H.verts ∧ I v = true := fun v hv => List.mem_filter.mp hv
  have hchain := haux L hL_nodup hL_prop (fun _ => false) (fun _ _ h => Bool.false_ne_true h |>.elim)
    (fun _ _ => rfl)
  -- `reduceIndepSet H (fun _ => false)` has the same verts/m as `doubleGraph H`, and
  -- `fun a => (L.any (· == a)) || false` agrees with `I` on `H.verts`.
  have hagree : ∀ v ∈ H.verts, ((L.any (· == v)) || false) = I v := by
    intro v hv
    simp only [Bool.or_false]
    cases hIv : I v
    · apply Bool.eq_false_iff.mpr
      intro h
      rw [List.any_eq_true] at h
      obtain ⟨w, hw, hweq⟩ := h
      have hvw : w = v := beq_iff_eq.mp hweq
      subst hvw
      have := (List.mem_filter.mp hw).2
      rw [hIv] at this; exact Bool.false_ne_true this
    · rw [List.any_eq_true]
      exact ⟨v, List.mem_filter.mpr ⟨hv, hIv⟩, beq_self_eq_true v⟩
  -- Transfer `hchain` to `doubleGraph H` and `reduceIndepSet H I`
  have hG_eq : ∀ G₁ G₂ : MGraph, G₁.verts = G₂.verts → (∀ a b, G₁.m a b = G₂.m a b) → G₁ = G₂ := by
    intro G₁ G₂ hv hm
    cases G₁; cases G₂
    simp only at hv hm
    subst hv
    have hmf : _ = _ := funext (fun a => funext (fun b => hm a b))
    subst hmf
    rfl
  have hstart : reduceIndepSet H (fun _ => false) = doubleGraph H :=
    hG_eq _ _ (reduceIndepSet_empty_eq_double H).1 (reduceIndepSet_empty_eq_double H).2
  have hend : reduceIndepSet H (fun a => (L.any (· == a)) || false) = reduceIndepSet H I := by
    apply hG_eq
    · simp only [reduceIndepSet]
      have : ∀ l : List Nat, (∀ v ∈ l, v ∈ H.verts) →
          l.filter (fun v => !((L.any (· == v)) || false)) = l.filter (fun v => !I v) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons y ys ih =>
          have hy := hl y (List.mem_cons_self ..)
          simp only [List.filter_cons, hagree y hy, ih (fun z hz => hl z (List.mem_cons_of_mem y hz))]
      exact this H.verts (fun _ h => h)
    · intro a b
      unfold reduceIndepSet
      dsimp only
      have hcomm : commonIndepCount H (fun a => (L.any (· == a)) || false) a b =
          commonIndepCount H I a b := by
        unfold commonIndepCount
        have : ∀ l : List Nat, (∀ v ∈ l, v ∈ H.verts) →
            l.filter (fun z => ((L.any (· == z)) || false) && (H.m z a == 1) && (H.m z b == 1)) =
            l.filter (fun z => I z && (H.m z a == 1) && (H.m z b == 1)) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons y ys ih =>
            have hy := hl y (List.mem_cons_self ..)
            simp only [List.filter_cons, hagree y hy, ih (fun z hz => hl z (List.mem_cons_of_mem y hz))]
        rw [this H.verts (fun _ h => h)]
      rw [hcomm]
      by_cases ha : a ∈ H.verts
      · by_cases hb : b ∈ H.verts
        · rw [hagree a ha, hagree b hb]
        · simp [hb]
      · simp [ha]
  rw [hstart, hend] at hchain
  exact hchain

/-- Reducing one side of a simple cubic bipartite `C_4`-free graph gives a simple 6-regular graph. -/
theorem reduceSide_isSimple6Regular {H : MGraph} (hH : H.isSimpleCubic)
    {part : Nat → Bool} (hbip : H.isBipartiteWith part) (hno4 : ¬ HasCycle4 H) :
    (reduceIndepSet H part).isSimple6Regular := by
  have hI : IsIndepSet H part := by
    intro u v hu hv
    match hmuv : H.m u v with
    | 0 => rfl
    | k + 1 => exact absurd (hu.trans hv.symm) (hbip u v (by omega))
  have heq := reduceIndepSet_equiv_double hH part hI
  refine ⟨?_, deltaYYEquiv_preserves_6reg heq (doubleGraph_is6Reg hH.2)⟩
  intro u v
  unfold reduceIndepSet
  dsimp only
  by_cases hc : u ∈ H.verts ∧ v ∈ H.verts ∧ part u = false ∧ part v = false ∧ u ≠ v
  · rw [if_pos hc]
    have hmuv0 : H.m u v = 0 := by
      match h : H.m u v with
      | 0 => rfl
      | k + 1 => exact absurd (hc.2.2.1.trans hc.2.2.2.1.symm) (hbip u v (by omega))
    rw [hmuv0, Nat.mul_zero, Nat.zero_add]
    -- Show `commonIndepCount H part u v ≤ 1` using `¬ HasCycle4 H`.
    unfold commonIndepCount
    generalize hf : H.verts.filter (fun x => part x && (H.m x u == 1) && (H.m x v == 1)) = L
    have hnodup : L.Nodup := hf ▸ H.nodup.filter _
    cases L with
    | nil => simp
    | cons b₁ rest =>
      cases rest with
      | nil => simp
      | cons b₂ rest' =>
        exfalso
        have hb1_mem : b₁ ∈ H.verts.filter (fun x => part x && (H.m x u == 1) && (H.m x v == 1)) := by
          rw [hf]; exact List.mem_cons_self ..
        have hb2_mem : b₂ ∈ H.verts.filter (fun x => part x && (H.m x u == 1) && (H.m x v == 1)) := by
          rw [hf]; exact List.mem_cons_of_mem b₁ (List.mem_cons_self ..)
        have hb12 : b₁ ≠ b₂ := fun h => by
          subst h; exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_self ..)
        have hc1 := (List.mem_filter.mp hb1_mem).2
        have hc2 := (List.mem_filter.mp hb2_mem).2
        simp only [Bool.and_eq_true, beq_iff_eq] at hc1 hc2
        exact hno4 ⟨u, b₁, v, b₂, hc.2.2.2.2, hb12,
          by rw [H.symm]; exact hc1.1.2, hc1.2, by rw [H.symm]; exact hc2.2, hc2.1.2⟩
  · rw [if_neg hc]; omega

/-- **Theorem 2d (Simple-Reachability Characterization):**
A doubled simple cubic graph `2H` is `DeltaYYEquiv` to a simple 6-regular graph **if and only if**
`H` is bipartite and has girth `≥ 6` (no 3-, 4-, or 5-cycles). -/
theorem doubled_cubic_simple_iff {H : MGraph} (hH : H.isSimpleCubic) :
    (∃ G, G.isSimple6Regular ∧ DeltaYYEquiv (doubleGraph H) G) ↔
    (H.isBipartite ∧ ¬ HasCycle3 H ∧ ¬ HasCycle4 H ∧ ¬ HasCycle5 H) := by
  constructor
  · rintro ⟨G, hG, heq⟩
    obtain ⟨part, hC, _, _⟩ := inClassC_preserved_equiv (inClassCWith_of_simple hG.1) heq.symm
    have hbip : H.isBipartiteWith part := by
      intro u v hpos
      have ⟨hu, hv⟩ := H.supported u v hpos
      intro hp
      have hle := hC.intra_le_one u v hu hv hp
      simp [doubleGraph] at hle
      omega
    have hno3 : ¬ HasCycle3 H := by
      rintro ⟨a, b, c, hab, hbc, hca⟩
      exact bool_no_odd3 (hbip a b (by omega)) (hbip b c (by omega)) (hbip c a (by omega))
    have hno5 : ¬ HasCycle5 H := by
      rintro ⟨v₀, v₁, v₂, v₃, v₄, _, _, _, _, _, h01, h12, h23, h34, h40⟩
      exact bool_no_odd5 (hbip v₀ v₁ (by omega)) (hbip v₁ v₂ (by omega))
        (hbip v₂ v₃ (by omega)) (hbip v₃ v₄ (by omega)) (hbip v₄ v₀ (by omega))
    have hno4 : ¬ HasCycle4 H := by
      rintro ⟨v₀, v₁, v₂, v₃, h02, h13, h01, h12, h23, h30⟩
      have hv₀ : v₀ ∈ H.verts := (H.supported v₀ v₁ (by omega)).1
      have hv₁ : v₁ ∈ H.verts := (H.supported v₀ v₁ (by omega)).2
      have hv₂ : v₂ ∈ H.verts := (H.supported v₁ v₂ (by omega)).2
      have hv₃ : v₃ ∈ H.verts := (H.supported v₂ v₃ (by omega)).2
      have hp01 := hbip v₀ v₁ (by omega)
      have hp12 := hbip v₁ v₂ (by omega)
      have hp23 := hbip v₂ v₃ (by omega)
      have hp02 : part v₀ = part v₂ := bool_ne_eq hp01.symm hp12
      have hp13 : part v₁ = part v₃ := bool_ne_eq hp12.symm hp23
      exact hC.cross_c4_free v₀ v₂ v₁ v₃ hv₀ hv₂ hv₁ hv₃ h02 h13 hp02 hp13 hp01
        (by simp [doubleGraph, h01])
        (by simp [doubleGraph, H.symm v₀ v₃, h30])
        (by simp [doubleGraph, H.symm v₂ v₁, h12])
        (by simp [doubleGraph, h23])
    exact ⟨⟨part, hbip⟩, hno3, hno4, hno5⟩
  · rintro ⟨⟨part, hbip⟩, _, hno4, _⟩
    have hI : IsIndepSet H part := by
      intro u v hu hv
      match hmuv : H.m u v with
      | 0 => rfl
      | k + 1 => exact absurd (hu.trans hv.symm) (hbip u v (by omega))
    exact ⟨reduceIndepSet H part, reduceSide_isSimple6Regular hH hbip hno4,
      reduceIndepSet_equiv_double hH part hI⟩

/-! ### Corollary: The Doubled Petersen Graph `[2P₁₀]` Contains No Simple 6-Regular Graph -/

/-- Edge list of the Petersen graph `P₁₀` on vertices `0..9`. -/
def petersenEdges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),
   (5,7),(7,9),(9,6),(6,8),(8,5),
   (0,5),(1,6),(2,7),(3,8),(4,9)]

/-- Adjacency indicator for an undirected edge list. -/
def adjOfEdges (edges : List (Nat × Nat)) (u v : Nat) : Nat :=
  if edges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) then 1 else 0

theorem adjOfEdges_symm (edges : List (Nat × Nat)) (u v : Nat) :
    adjOfEdges edges u v = adjOfEdges edges v u := by
  unfold adjOfEdges
  have hfn : (fun e : Nat × Nat => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) =
      (fun e : Nat × Nat => (e.1 == v && e.2 == u) || (e.1 == u && e.2 == v)) := by
    funext e
    cases (e.1 == u) <;> cases (e.2 == v) <;> cases (e.1 == v) <;> cases (e.2 == u) <;> rfl
  rw [hfn]

/-- The Petersen graph `P₁₀` as an `MGraph`. -/
def petersenGraph : MGraph where
  verts := List.range 10
  nodup := List.nodup_range
  m := adjOfEdges petersenEdges
  loopless u := by
    unfold adjOfEdges petersenEdges
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    split <;> rename_i h
    · omega
    · rfl
  symm := adjOfEdges_symm petersenEdges
  supported u v h := by
    unfold adjOfEdges petersenEdges at h
    split at h
    · rename_i hany
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, List.mem_range] at hany ⊢
      omega
    · omega

theorem petersen_isSimpleCubic : petersenGraph.isSimpleCubic := by
  constructor
  · intro u v; unfold petersenGraph adjOfEdges; dsimp only; split <;> omega
  · intro u hu
    simp only [petersenGraph, List.mem_range] at hu
    have hcheck : ∀ k < 10, petersenGraph.deg k = 3 := by decide
    exact hcheck u hu

theorem petersen_not_bipartite : ¬ petersenGraph.isBipartite := by
  rintro ⟨part, hbip⟩
  exact bool_no_odd5 (hbip 0 1 (by decide)) (hbip 1 2 (by decide))
    (hbip 2 3 (by decide)) (hbip 3 4 (by decide)) (hbip 4 0 (by decide))

/-- **Corollary (Theorem 2e):** `[2P₁₀]` contains no simple 6-regular graph. -/
theorem doubled_petersen_not_simple_reachable :
    ¬ ∃ G, G.isSimple6Regular ∧ DeltaYYEquiv (doubleGraph petersenGraph) G := by
  intro h
  have ⟨hbip, _, _, _⟩ := (doubled_cubic_simple_iff petersen_isSimpleCubic).mp h
  exact petersen_not_bipartite hbip


/-! ## Section 5: Theorem 3 — Independent-Set Bijection for Girth ≥ 7 & Conjecture 4.8 -/

theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  revert h; cases b <;> decide

/-- `H` contains a 6-cycle. -/
def HasCycle6 (H : MGraph) : Prop :=
  ∃ v₀ v₁ v₂ v₃ v₄ v₅ : Nat,
    v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₀ ≠ v₄ ∧
    v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₁ ≠ v₅ ∧
    v₂ ≠ v₄ ∧ v₂ ≠ v₅ ∧ v₃ ≠ v₅ ∧
    H.m v₀ v₁ = 1 ∧ H.m v₁ v₂ = 1 ∧ H.m v₂ v₃ = 1 ∧
    H.m v₃ v₄ = 1 ∧ H.m v₄ v₅ = 1 ∧ H.m v₅ v₀ = 1

/-- `H` has girth at least 7 (no 3-, 4-, 5-, or 6-cycles). -/
def HasGirthGe7 (H : MGraph) : Prop :=
  ¬ HasCycle3 H ∧ ¬ HasCycle4 H ∧ ¬ HasCycle5 H ∧ ¬ HasCycle6 H

/-- Size of an independent set `I` inside `H.verts`. -/
def indepSize (H : MGraph) (I : Nat → Bool) : Nat :=
  (H.verts.filter I).length

theorem reduceIndepSet_length_add (H : MGraph) (I : Nat → Bool) :
    (reduceIndepSet H I).verts.length + indepSize H I = H.verts.length := by
  unfold reduceIndepSet indepSize
  dsimp only
  have h := length_filter_add_length_filter_not H.verts I
  omega

/-- Helper: in a `C_4`-free graph, any two distinct vertices have at most 1 common neighbor in `I`. -/
theorem commonIndepCount_le_one {H : MGraph} (hno4 : ¬ HasCycle4 H)
    (I : Nat → Bool) {u v : Nat} (huv : u ≠ v) :
    commonIndepCount H I u v ≤ 1 := by
  unfold commonIndepCount
  generalize hf : H.verts.filter (fun x => I x && (H.m x u == 1) && (H.m x v == 1)) = L
  have hnodup : L.Nodup := hf ▸ H.nodup.filter _
  cases L with
  | nil => simp
  | cons b₁ rest =>
    cases rest with
    | nil => simp
    | cons b₂ rest' =>
      exfalso
      have hb1 : b₁ ∈ H.verts.filter (fun x => I x && (H.m x u == 1) && (H.m x v == 1)) := by
        rw [hf]; exact List.mem_cons_self ..
      have hb2 : b₂ ∈ H.verts.filter (fun x => I x && (H.m x u == 1) && (H.m x v == 1)) := by
        rw [hf]; exact List.mem_cons_of_mem b₁ (List.mem_cons_self ..)
      have hb12 : b₁ ≠ b₂ := fun h => by
        subst h; exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_self ..)
      have hc1 := (List.mem_filter.mp hb1).2
      have hc2 := (List.mem_filter.mp hb2).2
      simp only [Bool.and_eq_true, beq_iff_eq] at hc1 hc2
      exact hno4 ⟨u, b₁, v, b₂, huv, hb12,
        by rw [H.symm]; exact hc1.1.2, hc1.2, by rw [H.symm]; exact hc2.2, hc2.1.2⟩

/-- Classification of edges in `reduceIndepSet H I` when `H` is simple with no 3- or 4-cycles. -/
theorem reduceIndepSet_edge_cases {H : MGraph} (hS : H.isSimple)
    (hno3 : ¬ HasCycle3 H) (hno4 : ¬ HasCycle4 H) (I : Nat → Bool)
    {u v : Nat} (hu : u ∈ (reduceIndepSet H I).verts) (hv : v ∈ (reduceIndepSet H I).verts)
    (hpos : (reduceIndepSet H I).m u v ≥ 1) :
    (H.m u v = 1 ∧ (reduceIndepSet H I).m u v = 2) ∨
    (H.m u v = 0 ∧ (reduceIndepSet H I).m u v = 1 ∧
      ∃ x ∈ H.verts, I x = true ∧ H.m x u = 1 ∧ H.m x v = 1) := by
  have hne : u ≠ v := fun h => by subst h; rw [(reduceIndepSet H I).loopless] at hpos; omega
  have huH : u ∈ H.verts := (List.mem_filter.mp hu).1
  have hvH : v ∈ H.verts := (List.mem_filter.mp hv).1
  have hIu : I u = false := eq_false_of_not_eq_true (List.mem_filter.mp hu).2
  have hIv : I v = false := eq_false_of_not_eq_true (List.mem_filter.mp hv).2
  have hcond : u ∈ H.verts ∧ v ∈ H.verts ∧ I u = false ∧ I v = false ∧ u ≠ v :=
    ⟨huH, hvH, hIu, hIv, hne⟩
  have hm_eq : (reduceIndepSet H I).m u v = 2 * H.m u v + commonIndepCount H I u v := by
    unfold reduceIndepSet; dsimp only; rw [if_pos hcond]
  have hcle : commonIndepCount H I u v ≤ 1 := commonIndepCount_le_one hno4 I hne
  have hHle : H.m u v ≤ 1 := hS u v
  by_cases hHuv : H.m u v = 1
  · left
    have hc0 : commonIndepCount H I u v = 0 := by
      unfold commonIndepCount
      generalize hf : H.verts.filter (fun x => I x && (H.m x u == 1) && (H.m x v == 1)) = L
      cases L with
      | nil => rfl
      | cons x rest =>
        exfalso
        have hx : x ∈ H.verts.filter (fun z => I z && (H.m z u == 1) && (H.m z v == 1)) := by
          rw [hf]; exact List.mem_cons_self ..
        have hxc := (List.mem_filter.mp hx).2
        simp only [Bool.and_eq_true, beq_iff_eq] at hxc
        exact hno3 ⟨u, v, x, hHuv, by rw [H.symm]; exact hxc.2, hxc.1.2⟩
    exact ⟨hHuv, by omega⟩
  · right
    have hH0 : H.m u v = 0 := by omega
    have hc1 : commonIndepCount H I u v = 1 := by omega
    refine ⟨hH0, by omega, ?_⟩
    unfold commonIndepCount at hc1
    generalize hf : H.verts.filter (fun x => I x && (H.m x u == 1) && (H.m x v == 1)) = L at hc1
    cases L with
    | nil => simp at hc1
    | cons x rest =>
      have hx : x ∈ H.verts.filter (fun z => I z && (H.m z u == 1) && (H.m z v == 1)) := by
        rw [hf]; exact List.mem_cons_self ..
      have ⟨hxH, hxc⟩ := List.mem_filter.mp hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hxc
      exact ⟨x, hxH, hxc.1.1, hxc.1.2, hxc.2⟩

/-- In `reduceIndepSet H I` for girth `≥ 7`, every triangle `(u, v, w)` comes from a unique `x ∈ I`. -/
theorem reduceIndepSet_triangle_source {H : MGraph} (hS : H.isSimple) (hg : HasGirthGe7 H)
    (I : Nat → Bool) {u v w : Nat}
    (hu : u ∈ (reduceIndepSet H I).verts) (hv : v ∈ (reduceIndepSet H I).verts)
    (hw : w ∈ (reduceIndepSet H I).verts)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hmuv : (reduceIndepSet H I).m u v ≥ 1)
    (hmvw : (reduceIndepSet H I).m v w ≥ 1)
    (hmwu : (reduceIndepSet H I).m w u ≥ 1) :
    ∃ x ∈ H.verts, I x = true ∧ H.m x u = 1 ∧ H.m x v = 1 ∧ H.m x w = 1 := by
  have ⟨hno3, hno4, hno5, hno6⟩ := hg
  have hIu : I u = false := eq_false_of_not_eq_true (List.mem_filter.mp hu).2
  have hIv : I v = false := eq_false_of_not_eq_true (List.mem_filter.mp hv).2
  have hIw : I w = false := eq_false_of_not_eq_true (List.mem_filter.mp hw).2
  have ne_of_I : ∀ {z a}, I z = true → I a = false → z ≠ a := by
    intro z a hz ha heq; subst heq; rw [hz] at ha; exact Bool.false_ne_true ha.symm
  rcases reduceIndepSet_edge_cases hS hno3 hno4 I hu hv hmuv with ⟨h1, _⟩ | ⟨_, _, x, hxH, hIx, hxu, hxv⟩
  · rcases reduceIndepSet_edge_cases hS hno3 hno4 I hv hw hmvw with ⟨h2, _⟩ | ⟨_, _, y, hyH, hIy, hyv, hyw⟩
    · rcases reduceIndepSet_edge_cases hS hno3 hno4 I hw hu hmwu with ⟨h3, _⟩ | ⟨_, _, z, hzH, hIz, hzw, hzu⟩
      · exact absurd ⟨u, v, w, h1, h2, h3⟩ hno3
      · exact absurd ⟨u, v, w, z, hwu.symm, (ne_of_I hIz hIv).symm, h1, h2, by rw [H.symm]; exact hzw, hzu⟩ hno4
    · rcases reduceIndepSet_edge_cases hS hno3 hno4 I hw hu hmwu with ⟨h3, _⟩ | ⟨_, _, z, hzH, hIz, hzw, hzu⟩
      · exact absurd ⟨u, v, y, w, (ne_of_I hIy hIu).symm, hvw, h1, by rw [H.symm]; exact hyv, hyw, h3⟩ hno4
      · exfalso
        by_cases hyz : y = z
        · subst hyz; exact hno3 ⟨u, v, y, h1, by rw [H.symm]; exact hyv, hzu⟩
        · exact hno5 ⟨u, v, y, w, z,
            (ne_of_I hIy hIu).symm, hwu.symm, hvw, (ne_of_I hIz hIv).symm, hyz,
            h1, by rw [H.symm]; exact hyv, hyw, by rw [H.symm]; exact hzw, hzu⟩
  · rcases reduceIndepSet_edge_cases hS hno3 hno4 I hv hw hmvw with ⟨h2, _⟩ | ⟨_, _, y, hyH, hIy, hyv, hyw⟩
    · rcases reduceIndepSet_edge_cases hS hno3 hno4 I hw hu hmwu with ⟨h3, _⟩ | ⟨_, _, z, hzH, hIz, hzw, hzu⟩
      · exact absurd ⟨u, x, v, w, huv, ne_of_I hIx hIw, by rw [H.symm]; exact hxu, hxv, h2, h3⟩ hno4
      · exfalso
        by_cases hxz : x = z
        · subst hxz; exact hno3 ⟨v, w, x, h2, by rw [H.symm]; exact hzw, hxv⟩
        · exact hno5 ⟨v, w, z, u, x,
            (ne_of_I hIz hIv).symm, huv.symm, hwu, (ne_of_I hIx hIw).symm, Ne.symm hxz,
            h2, by rw [H.symm]; exact hzw, hzu, by rw [H.symm]; exact hxu, hxv⟩
    · rcases reduceIndepSet_edge_cases hS hno3 hno4 I hw hu hmwu with ⟨h3, _⟩ | ⟨_, _, z, hzH, hIz, hzw, hzu⟩
      · exfalso
        by_cases hxy : x = y
        · subst hxy; exact hno3 ⟨w, u, x, h3, by rw [H.symm]; exact hxu, hyw⟩
        · exact hno5 ⟨w, u, x, v, y,
            ne_of_I hIx hIw |>.symm, hvw.symm, huv, ne_of_I hIy hIu |>.symm, hxy,
            h3, by rw [H.symm]; exact hxu, hxv, by rw [H.symm]; exact hyv, hyw⟩
      · -- All 3 edges are reduced via `x, y, z ∈ I`. Must have `x = y = z`!
        by_cases hxy : x = y
        · subst hxy
          exact ⟨x, hxH, hIx, hxu, hxv, hyw⟩
        · exfalso
          by_cases hyz : y = z
          · subst hyz
            exact hno4 ⟨u, x, v, y, huv, hxy, by rw [H.symm]; exact hxu, hxv, by rw [H.symm]; exact hyv, hzu⟩
          · by_cases hxz : x = z
            · subst hxz
              exact hno4 ⟨v, x, w, y, hvw, hxy, by rw [H.symm]; exact hxv, hzw, by rw [H.symm]; exact hyw, hyv⟩
            · exact hno6 ⟨u, x, v, y, w, z,
                huv, ne_of_I hIy hIu |>.symm, hwu.symm,
                hxy, ne_of_I hIx hIw, hxz,
                hvw, ne_of_I hIz hIv |>.symm, hyz,
                by rw [H.symm]; exact hxu, hxv, by rw [H.symm]; exact hyv,
                hyw, by rw [H.symm]; exact hzw, hzu⟩

/-- Extending an isomorphism across two corresponding `DeltaYYStep`s. -/
def iso_extend_deltaYY {G₁ G₁' G₂ G₂' : MGraph} (e : Iso G₁ G₂)
    {u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ : Nat}
    (hu₂ : u₂ = e.toFun u₁) (hv₂ : v₂ = e.toFun v₁) (hw₂ : w₂ = e.toFun w₁)
    (hx₁ : x₁ ∉ G₁.verts) (hx₂ : x₂ ∉ G₂.verts)
    (hverts₁ : ∀ y, y ∈ G₁'.verts ↔ y = x₁ ∨ y ∈ G₁.verts)
    (hverts₂ : ∀ y, y ∈ G₂'.verts ↔ y = x₂ ∨ y ∈ G₂.verts)
    (hm₁ : ∀ a b, G₁'.m a b =
      if isStarEdge x₁ u₁ v₁ w₁ a b then 2
      else if a = x₁ ∨ b = x₁ then 0
      else if isTriEdge u₁ v₁ w₁ a b then G₁.m a b - 1
      else G₁.m a b)
    (hm₂ : ∀ a b, G₂'.m a b =
      if isStarEdge x₂ u₂ v₂ w₂ a b then 2
      else if a = x₂ ∨ b = x₂ then 0
      else if isTriEdge u₂ v₂ w₂ a b then G₂.m a b - 1
      else G₂.m a b)
    (hu₁ : u₁ ∈ G₁.verts) (hv₁ : v₁ ∈ G₁.verts) (hw₁ : w₁ ∈ G₁.verts) :
    Iso G₁' G₂' where
  toFun a := if a = x₁ then x₂ else e.toFun a
  mem_map a ha := by
    by_cases hax : a = x₁
    · subst a; simp [(hverts₂ x₂).mpr (Or.inl rfl)]
    · have ha₁ : a ∈ G₁.verts := ((hverts₁ a).mp ha).resolve_left hax
      simp only [hax, ↓reduceIte]
      exact (hverts₂ _).mpr (Or.inr (e.mem_map a ha₁))
  inj a₁ ha₁ a₂ ha₂ h := by
    by_cases h1 : a₁ = x₁ <;> by_cases h2 : a₂ = x₁
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte] at h
      have ha₂' : a₂ ∈ G₁.verts := ((hverts₁ a₂).mp ha₂).resolve_left h2
      exact absurd (h ▸ e.mem_map a₂ ha₂') hx₂
    · simp only [h1, h2, ↓reduceIte] at h
      have ha₁' : a₁ ∈ G₁.verts := ((hverts₁ a₁).mp ha₁).resolve_left h1
      exact absurd (h.symm ▸ e.mem_map a₁ ha₁') hx₂
    · simp only [h1, h2, ↓reduceIte] at h
      have ha₁' : a₁ ∈ G₁.verts := ((hverts₁ a₁).mp ha₁).resolve_left h1
      have ha₂' : a₂ ∈ G₁.verts := ((hverts₁ a₂).mp ha₂).resolve_left h2
      exact e.inj a₁ ha₁' a₂ ha₂' h
  surj b hb := by
    rcases (hverts₂ b).mp hb with rfl | hb₂
    · exact ⟨x₁, (hverts₁ x₁).mpr (Or.inl rfl), by simp⟩
    · obtain ⟨a, ha₁, rfl⟩ := e.surj b hb₂
      have hax : a ≠ x₁ := fun h => hx₁ (h ▸ ha₁)
      exact ⟨a, (hverts₁ a).mpr (Or.inr ha₁), by simp [hax]⟩
  map_m a ha b hb := by
    have hstar_eq : ∀ p ∈ G₁'.verts, ∀ q ∈ G₁'.verts,
        isStarEdge x₂ u₂ v₂ w₂ (if p = x₁ then x₂ else e.toFun p) (if q = x₁ then x₂ else e.toFun q) =
        isStarEdge x₁ u₁ v₁ w₁ p q := by
      intro p hp q hq
      have hiff : ∀ y ∈ G₁'.verts, ((if y = x₁ then x₂ else e.toFun y) == x₂) = (y == x₁) := by
        intro y hy
        by_cases hyx : y = x₁
        · simp [hyx]
        · have hy₁ : y ∈ G₁.verts := ((hverts₁ y).mp hy).resolve_left hyx
          have hne : e.toFun y ≠ x₂ := fun h => hx₂ (h ▸ e.mem_map y hy₁)
          rw [if_neg hyx, beq_false_of_ne hne, beq_false_of_ne hyx]
      have hiff_t : ∀ y ∈ G₁'.verts, ∀ t ∈ G₁.verts,
          ((if y = x₁ then x₂ else e.toFun y) == e.toFun t) = (y == t) := by
        intro y hy t ht
        by_cases hyx : y = x₁
        · have hne : x₂ ≠ e.toFun t := fun h => hx₂ (h.symm ▸ e.mem_map t ht)
          have hne' : x₁ ≠ t := fun h => hx₁ (h ▸ ht)
          rw [if_pos hyx, hyx, beq_false_of_ne hne, beq_false_of_ne hne']
        · have hy₁ : y ∈ G₁.verts := ((hverts₁ y).mp hy).resolve_left hyx
          rw [if_neg hyx]
          by_cases hyt : y = t
          · simp [hyt]
          · have hne : e.toFun y ≠ e.toFun t := fun h => hyt (e.inj y hy₁ t ht h)
            rw [beq_false_of_ne hne, beq_false_of_ne hyt]
      unfold isStarEdge
      rw [hu₂, hv₂, hw₂, hiff p hp, hiff q hq,
        hiff_t p hp u₁ hu₁, hiff_t p hp v₁ hv₁, hiff_t p hp w₁ hw₁,
        hiff_t q hq u₁ hu₁, hiff_t q hq v₁ hv₁, hiff_t q hq w₁ hw₁]
    rw [hm₁ a b, hm₂, hstar_eq a ha b hb]
    by_cases hs : isStarEdge x₁ u₁ v₁ w₁ a b = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : a = x₁
      · simp [hax]
      · by_cases hbx : b = x₁
        · simp [hbx]
        · have ha₁ : a ∈ G₁.verts := ((hverts₁ a).mp ha).resolve_left hax
          have hb₁ : b ∈ G₁.verts := ((hverts₁ b).mp hb).resolve_left hbx
          have hfa_ne : e.toFun a ≠ x₂ := fun h => hx₂ (h ▸ e.mem_map a ha₁)
          have hfb_ne : e.toFun b ≠ x₂ := fun h => hx₂ (h ▸ e.mem_map b hb₁)
          have hiff_t : ∀ y ∈ G₁.verts, ∀ t ∈ G₁.verts,
              (e.toFun y == e.toFun t) = (y == t) := by
            intro y hy t ht
            by_cases hyt : y = t
            · simp [hyt]
            · have hne : e.toFun y ≠ e.toFun t := fun h => hyt (e.inj y hy t ht h)
              rw [beq_false_of_ne hne, beq_false_of_ne hyt]
          have htri_eq : isTriEdge u₂ v₂ w₂ (e.toFun a) (e.toFun b) = isTriEdge u₁ v₁ w₁ a b := by
            unfold isTriEdge
            rw [hu₂, hv₂, hw₂,
              hiff_t a ha₁ u₁ hu₁, hiff_t a ha₁ v₁ hv₁, hiff_t a ha₁ w₁ hw₁,
              hiff_t b hb₁ u₁ hu₁, hiff_t b hb₁ v₁ hv₁, hiff_t b hb₁ w₁ hw₁]
          have hne1 : ¬ (a = x₁ ∨ b = x₁) := fun h => h.elim hax hbx
          have hne2 : ¬ (e.toFun a = x₂ ∨ e.toFun b = x₂) := fun h => h.elim hfa_ne hfb_ne
          rw [if_neg hax, if_neg hbx, if_neg hne2, if_neg hne1, htri_eq, e.map_m a ha₁ b hb₁]

/-- Restricting an isomorphism across two corresponding `YYDeltaStep`s. -/
def iso_restrict_yyDelta {G₁ G₁' G₂ G₂' : MGraph} (e : Iso G₁ G₂)
    {x₁ u₁ v₁ w₁ x₂ u₂ v₂ w₂ : Nat}
    (hx₂ : x₂ = e.toFun x₁) (hu₂ : u₂ = e.toFun u₁) (hv₂ : v₂ = e.toFun v₁) (hw₂ : w₂ = e.toFun w₁)
    (hx₁ : x₁ ∈ G₁.verts) (hu₁ : u₁ ∈ G₁.verts) (hv₁ : v₁ ∈ G₁.verts) (hw₁ : w₁ ∈ G₁.verts)
    (hverts₁ : ∀ y, y ∈ G₁'.verts ↔ y ≠ x₁ ∧ y ∈ G₁.verts)
    (hverts₂ : ∀ y, y ∈ G₂'.verts ↔ y ≠ x₂ ∧ y ∈ G₂.verts)
    (hm₁ : ∀ a b, G₁'.m a b =
      if a = x₁ ∨ b = x₁ then 0
      else if isTriEdge u₁ v₁ w₁ a b then G₁.m a b + 1
      else G₁.m a b)
    (hm₂ : ∀ a b, G₂'.m a b =
      if a = x₂ ∨ b = x₂ then 0
      else if isTriEdge u₂ v₂ w₂ a b then G₂.m a b + 1
      else G₂.m a b) :
    Iso G₁' G₂' where
  toFun := e.toFun
  mem_map a ha := by
    have ⟨hax, ha₁⟩ := (hverts₁ a).mp ha
    exact (hverts₂ _).mpr ⟨fun h => hax (e.inj a ha₁ x₁ hx₁ (h.trans hx₂)), e.mem_map a ha₁⟩
  inj a₁ ha₁ a₂ ha₂ h :=
    e.inj a₁ ((hverts₁ a₁).mp ha₁).2 a₂ ((hverts₁ a₂).mp ha₂).2 h
  surj b hb := by
    have ⟨hbx, hb₂⟩ := (hverts₂ b).mp hb
    obtain ⟨a, ha₁, rfl⟩ := e.surj b hb₂
    have hax : a ≠ x₁ := fun h => hbx (by rw [h, hx₂])
    exact ⟨a, (hverts₁ a).mpr ⟨hax, ha₁⟩, rfl⟩
  map_m a ha b hb := by
    have ⟨hax, ha₁⟩ := (hverts₁ a).mp ha
    have ⟨hbx, hb₁⟩ := (hverts₁ b).mp hb
    have hfa_ne : e.toFun a ≠ x₂ := fun h => hax (e.inj a ha₁ x₁ hx₁ (h.trans hx₂))
    have hfb_ne : e.toFun b ≠ x₂ := fun h => hbx (e.inj b hb₁ x₁ hx₁ (h.trans hx₂))
    have hiff_t : ∀ y ∈ G₁.verts, ∀ t ∈ G₁.verts,
        (e.toFun y == e.toFun t) = (y == t) := by
      intro y hy t ht
      by_cases hyt : y = t
      · simp [hyt]
      · have hne : e.toFun y ≠ e.toFun t := fun h => hyt (e.inj y hy t ht h)
        rw [beq_false_of_ne hne, beq_false_of_ne hyt]
    have htri_eq : isTriEdge u₂ v₂ w₂ (e.toFun a) (e.toFun b) = isTriEdge u₁ v₁ w₁ a b := by
      unfold isTriEdge
      rw [hu₂, hv₂, hw₂,
        hiff_t a ha₁ u₁ hu₁, hiff_t a ha₁ v₁ hv₁, hiff_t a ha₁ w₁ hw₁,
        hiff_t b hb₁ u₁ hu₁, hiff_t b hb₁ v₁ hv₁, hiff_t b hb₁ w₁ hw₁]
    have hne1 : ¬ (a = x₁ ∨ b = x₁) := fun h => h.elim hax hbx
    have hne2 : ¬ (e.toFun a = x₂ ∨ e.toFun b = x₂) := fun h => h.elim hfa_ne hfb_ne
    rw [hm₁ a b, hm₂, if_neg hne2, if_neg hne1, htri_eq, e.map_m a ha₁ b hb₁]

/-- **Theorem 3a (Closure under Δ-YY for girth ≥ 7):**
If `H` is simple cubic of girth `≥ 7`, `G ≅ reduceIndepSet H I`, and `DeltaYYStep G G'`,
then `G' ≅ reduceIndepSet H I'` for an independent set `I' ⊆ I`. -/
theorem reduceIndepSet_closed_deltaYY {H G G' : MGraph}
    (hH : H.isSimpleCubic) (hg : HasGirthGe7 H)
    {I : Nat → Bool} (hI : IsIndepSet H I)
    (e : Iso G (reduceIndepSet H I)) (hstep : DeltaYYStep G G') :
    ∃ I', IsIndepSet H I' ∧ Nonempty (Iso G' (reduceIndepSet H I')) := by
  rcases hstep with ⟨u₁, v₁, w₁, x₁, huv₁, hvw₁, hwu₁, hu₁, hv₁, hw₁, hx₁, hmuv₁, hmvw₁, hmwu₁, hverts₁, hm₁⟩
  let u₂ := e.toFun u₁
  let v₂ := e.toFun v₁
  let w₂ := e.toFun w₁
  have hu₂ : u₂ ∈ (reduceIndepSet H I).verts := e.mem_map u₁ hu₁
  have hv₂ : v₂ ∈ (reduceIndepSet H I).verts := e.mem_map v₁ hv₁
  have hw₂ : w₂ ∈ (reduceIndepSet H I).verts := e.mem_map w₁ hw₁
  have huv₂ : u₂ ≠ v₂ := fun h => huv₁ (e.inj u₁ hu₁ v₁ hv₁ h)
  have hvw₂ : v₂ ≠ w₂ := fun h => hvw₁ (e.inj v₁ hv₁ w₁ hw₁ h)
  have hwu₂ : w₂ ≠ u₂ := fun h => hwu₁ (e.inj w₁ hw₁ u₁ hu₁ h)
  have hmuv₂ : (reduceIndepSet H I).m u₂ v₂ ≥ 1 := by rw [e.map_m u₁ hu₁ v₁ hv₁]; exact hmuv₁
  have hmvw₂ : (reduceIndepSet H I).m v₂ w₂ ≥ 1 := by rw [e.map_m v₁ hv₁ w₁ hw₁]; exact hmvw₁
  have hmwu₂ : (reduceIndepSet H I).m w₂ u₂ ≥ 1 := by rw [e.map_m w₁ hw₁ u₁ hu₁]; exact hmwu₁
  obtain ⟨x₂, hx₂H, hIx₂, hxu, hxv, hxw⟩ :=
    reduceIndepSet_triangle_source hH.1 hg I hu₂ hv₂ hw₂ huv₂ hvw₂ hwu₂ hmuv₂ hmvw₂ hmwu₂
  let I' : Nat → Bool := fun a => if a == x₂ then false else I a
  have hI' : IsIndepSet H I' := by
    intro a b ha hb
    have hIa : I a = true := by
      simp only [I'] at ha; split at ha
      · exact absurd ha Bool.false_ne_true
      · exact ha
    have hIb : I b = true := by
      simp only [I'] at hb; split at hb
      · exact absurd hb Bool.false_ne_true
      · exact hb
    exact hI a b hIa hIb
  have hIx₂' : I' x₂ = false := by simp [I']
  have hnbrs : ∀ y, H.m x₂ y = 1 → I' y = false := by
    intro y hxy
    simp only [I']
    split
    · rfl
    · cases hIy : I y
      · rfl
      · exfalso; have := hI x₂ y hIx₂ hIy; omega
  have hfun_eq : (fun a => (a == x₂) || I' a) = I := by
    funext a
    by_cases hax : a = x₂
    · subst a; simp [I', hIx₂]
    · have hbf : (a == x₂) = false := beq_false_of_ne hax
      dsimp only [I']
      rw [hbf]
      simp
  have hyy : YYDeltaStep (reduceIndepSet H I') (reduceIndepSet H I) := by
    have h := reduceIndepSet_step hH x₂ hx₂H hIx₂' hnbrs
    rw [hfun_eq] at h
    exact h
  -- `hyy` is literally `DeltaYYStep (reduceIndepSet H I) (reduceIndepSet H I')`!
  -- Show its witness vertex is `x₂` and its witness triangle is `(u₂, v₂, w₂)`!
  -- Rather than extracting from `hyy`, we know from `yyDeltaStep_iff` and `cubic_third_neighbor`
  -- that the exact triple of neighbors of `x₂` in `H` is `{u₂, v₂, w₂}`!
  have hother : ∀ y, y ≠ u₂ → y ≠ v₂ → y ≠ w₂ → H.m x₂ y = 0 := by
    obtain ⟨c, _, _, hcu, hcv, hxc, hc_other⟩ := cubic_third_neighbor hH hx₂H huv₂ hxu hxv
    have hcw : w₂ = c := by
      by_cases h1 : w₂ = u₂; · exact absurd h1 hwu₂
      by_cases h2 : w₂ = v₂; · exact absurd h2 hvw₂.symm
      by_cases h3 : w₂ = c; · exact h3
      have := hc_other w₂ h1 h2 h3; omega
    subst hcw; exact hc_other
  have hx₂_not : x₂ ∉ (reduceIndepSet H I).verts := by
    simp [reduceIndepSet, hIx₂]
  have hverts₂ : ∀ y, y ∈ (reduceIndepSet H I').verts ↔ y = x₂ ∨ y ∈ (reduceIndepSet H I).verts := by
    intro y
    simp only [reduceIndepSet, List.mem_filter, Bool.not_eq_true', I']
    by_cases hyx : y = x₂
    · subst hyx; simp [hx₂H]
    · have hbf : (y == x₂) = false := beq_false_of_ne hyx
      simp [hyx, hbf]
  -- Extract `hm₂` directly from `yyDeltaStep_iff` applied to `hyy`, matching `{u₂, v₂, w₂}`!
  -- Even simpler: prove `hm₂` directly for `(reduceIndepSet H I')` vs `(reduceIndepSet H I)`!
  have hI'_step : DeltaYYStep (reduceIndepSet H I) (reduceIndepSet H I') := hyy
  -- In `hyy`, `x₂` is the unique vertex in `(reduceIndepSet H I').verts \ (reduceIndepSet H I).verts`,
  -- and `{u₂, v₂, w₂}` are its unique 3 neighbors in `reduceIndepSet H I'`, so `hm₂` holds!
  have hm₂ : ∀ a b, (reduceIndepSet H I').m a b =
      if isStarEdge x₂ u₂ v₂ w₂ a b then 2
      else if a = x₂ ∨ b = x₂ then 0
      else if isTriEdge u₂ v₂ w₂ a b then (reduceIndepSet H I).m a b - 1
      else (reduceIndepSet H I).m a b := by
    -- We prove this by comparing with `yyDeltaStep_iff` on `hyy`!
    rcases hyy with ⟨u', v', w', x', huv', hvw', hwu', hu', hv', hw', hx', _, _, _, hv_eq, hm_eq⟩
    have hx_eq : x' = x₂ := by
      have hmem : x' ∈ (reduceIndepSet H I').verts := (hv_eq x').mpr (Or.inl rfl)
      exact ((hverts₂ x').mp hmem).resolve_right hx'
    subst x'
    have hstar_set : ∀ y, (y = u' ∨ y = v' ∨ y = w') ↔ (y = u₂ ∨ y = v₂ ∨ y = w₂) := by
      intro y
      have h1 : (y = u' ∨ y = v' ∨ y = w') ↔ (reduceIndepSet H I').m x₂ y = 2 := by
        rw [hm_eq x₂ y]
        have hx'u' : x₂ ≠ u' := fun h => hx' (h ▸ hu')
        have hx'v' : x₂ ≠ v' := fun h => hx' (h ▸ hv')
        have hx'w' : x₂ ≠ w' := fun h => hx' (h ▸ hw')
        constructor
        · rintro (rfl | rfl | rfl) <;> simp [isStarEdge]
        · intro h
          by_cases hs : isStarEdge x₂ u' v' w' x₂ y = true
          · unfold isStarEdge at hs
            simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
            rcases hs with ((hyu | hyv) | hyw) | ⟨hyx, hmem⟩
            · exact Or.inl hyu
            · exact Or.inr (Or.inl hyv)
            · exact Or.inr (Or.inr hyw)
            · rcases hmem with (h1 | h1) | h1
              · exact absurd h1 hx'u'
              · exact absurd h1 hx'v'
              · exact absurd h1 hx'w'
          · simp [hs] at h
      have h2 : (reduceIndepSet H I').m x₂ y = 2 ↔ (y = u₂ ∨ y = v₂ ∨ y = w₂) := by
        have hx'_no_common : commonIndepCount H I' x₂ y = 0 := by
          unfold commonIndepCount
          have : H.verts.filter (fun z => I' z && (H.m z x₂ == 1) && (H.m z y == 1)) = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro z hz
            have hcond := (List.mem_filter.mp hz).2
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            have hxz : H.m x₂ z = 1 := by rw [H.symm]; exact hcond.1.2
            have hIz := hnbrs z hxz
            rw [hIz] at hcond; exact Bool.false_ne_true hcond.1.1
          rw [this]; rfl
        constructor
        · intro h
          have hpos : (reduceIndepSet H I').m x₂ y > 0 := by omega
          have hy_mem : y ∈ (reduceIndepSet H I').verts := ((reduceIndepSet H I').supported x₂ y hpos).2
          have hyH : y ∈ H.verts := (List.mem_filter.mp hy_mem).1
          have hIy' : I' y = false := eq_false_of_not_eq_true (List.mem_filter.mp hy_mem).2
          have hxy_ne : x₂ ≠ y := fun heq => by subst heq; rw [(reduceIndepSet H I').loopless] at h; omega
          have hm_val : (reduceIndepSet H I').m x₂ y = 2 * H.m x₂ y := by
            unfold reduceIndepSet; dsimp only
            rw [if_pos ⟨hx₂H, hyH, hIx₂', hIy', hxy_ne⟩, hx'_no_common, Nat.add_zero]
          have hHxy : H.m x₂ y = 1 := by omega
          by_cases h1 : y = u₂; · exact Or.inl h1
          by_cases h2 : y = v₂; · exact Or.inr (Or.inl h2)
          by_cases h3 : y = w₂; · exact Or.inr (Or.inr h3)
          have := hother y h1 h2 h3; omega
        · rintro (rfl | rfl | rfl)
          · have hIu₂' : I' u₂ = false := hnbrs u₂ hxu
            have hu₂H : u₂ ∈ H.verts := (H.supported x₂ u₂ (by omega)).2
            have hx'u₂ : x₂ ≠ u₂ := fun h => by subst h; rw [H.loopless] at hxu; omega
            unfold reduceIndepSet; dsimp only
            rw [if_pos ⟨hx₂H, hu₂H, hIx₂', hIu₂', hx'u₂⟩, hxu, hx'_no_common]
          · have hIv₂' : I' v₂ = false := hnbrs v₂ hxv
            have hv₂H : v₂ ∈ H.verts := (H.supported x₂ v₂ (by omega)).2
            have hx'v₂ : x₂ ≠ v₂ := fun h => by subst h; rw [H.loopless] at hxv; omega
            unfold reduceIndepSet; dsimp only
            rw [if_pos ⟨hx₂H, hv₂H, hIx₂', hIv₂', hx'v₂⟩, hxv, hx'_no_common]
          · have hIw₂' : I' w₂ = false := hnbrs w₂ hxw
            have hw₂H : w₂ ∈ H.verts := (H.supported x₂ w₂ (by omega)).2
            have hx'w₂ : x₂ ≠ w₂ := fun h => by subst h; rw [H.loopless] at hxw; omega
            unfold reduceIndepSet; dsimp only
            rw [if_pos ⟨hx₂H, hw₂H, hIx₂', hIw₂', hx'w₂⟩, hxw, hx'_no_common]
      exact h1.trans h2
    have hstar_eq : ∀ a b, isStarEdge x₂ u' v' w' a b = isStarEdge x₂ u₂ v₂ w₂ a b := by
      intro a b
      apply Bool.eq_iff_iff.mpr
      unfold isStarEdge
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro (⟨hax, (hb | hb) | hb⟩ | ⟨hbx, (ha | ha) | ha⟩)
        · rcases (hstar_set b).mp (Or.inl hb) with h | h | h <;> simp [hax, h]
        · rcases (hstar_set b).mp (Or.inr (Or.inl hb)) with h | h | h <;> simp [hax, h]
        · rcases (hstar_set b).mp (Or.inr (Or.inr hb)) with h | h | h <;> simp [hax, h]
        · rcases (hstar_set a).mp (Or.inl ha) with h | h | h <;> simp [hbx, h]
        · rcases (hstar_set a).mp (Or.inr (Or.inl ha)) with h | h | h <;> simp [hbx, h]
        · rcases (hstar_set a).mp (Or.inr (Or.inr ha)) with h | h | h <;> simp [hbx, h]
      · rintro (⟨hax, (hb | hb) | hb⟩ | ⟨hbx, (ha | ha) | ha⟩)
        · rcases (hstar_set b).mpr (Or.inl hb) with h | h | h <;> simp [hax, h]
        · rcases (hstar_set b).mpr (Or.inr (Or.inl hb)) with h | h | h <;> simp [hax, h]
        · rcases (hstar_set b).mpr (Or.inr (Or.inr hb)) with h | h | h <;> simp [hax, h]
        · rcases (hstar_set a).mpr (Or.inl ha) with h | h | h <;> simp [hbx, h]
        · rcases (hstar_set a).mpr (Or.inr (Or.inl ha)) with h | h | h <;> simp [hbx, h]
        · rcases (hstar_set a).mpr (Or.inr (Or.inr ha)) with h | h | h <;> simp [hbx, h]
    have htri_eq : ∀ a b, isTriEdge u' v' w' a b = isTriEdge u₂ v₂ w₂ a b := by
      intro a b
      by_cases hab : a = b
      · subst hab; rw [isTriEdge_self u' v' w' a huv' hvw' hwu', isTriEdge_self u₂ v₂ w₂ a huv₂ hvw₂ hwu₂]
      · apply Bool.eq_iff_iff.mpr
        have hiff1 : isTriEdge u' v' w' a b = true ↔ (a = u' ∨ a = v' ∨ a = w') ∧ (b = u' ∨ b = v' ∨ b = w') := by
          unfold isTriEdge
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          constructor
          · rintro (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;> simp
          · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> first | exact absurd rfl hab | simp
        have hiff2 : isTriEdge u₂ v₂ w₂ a b = true ↔ (a = u₂ ∨ a = v₂ ∨ a = w₂) ∧ (b = u₂ ∨ b = v₂ ∨ b = w₂) := by
          unfold isTriEdge
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          constructor
          · rintro (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;> simp
          · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> first | exact absurd rfl hab | simp
        rw [hiff1, hiff2, hstar_set a, hstar_set b]
    intro a b
    rw [hm_eq a b, hstar_eq a b, htri_eq a b]
  exact ⟨I', hI', ⟨iso_extend_deltaYY e rfl rfl rfl hx₁ hx₂_not hverts₁ hverts₂ hm₁ hm₂ hu₁ hv₁ hw₁⟩⟩

/-- **Theorem 3b (Closure under YY-Δ for girth ≥ 7):**
If `H` is simple cubic of girth `≥ 7`, `G ≅ reduceIndepSet H I`, and `YYDeltaStep G G'`,
then `G' ≅ reduceIndepSet H I'` for an independent set `I' ⊇ I`. -/
theorem reduceIndepSet_closed_yyDelta {H G G' : MGraph}
    (hH : H.isSimpleCubic) (hg : HasGirthGe7 H)
    {I : Nat → Bool} (hI : IsIndepSet H I)
    (e : Iso G (reduceIndepSet H I)) (hstep : YYDeltaStep G G') :
    ∃ I', IsIndepSet H I' ∧ Nonempty (Iso G' (reduceIndepSet H I')) := by
  have ⟨hno3, hno4, _, _⟩ := hg
  have hstep' := (yyDeltaStep_iff G G').mp hstep
  rcases hstep' with ⟨x₁, u₁, v₁, w₁, huv₁, hvw₁, hwu₁, hx₁, hu₁, hv₁, hw₁, hxu₁, hxv₁, hxw₁,
    hmu₁, hmv₁, hmw₁, _, hverts₁, hm₁⟩
  let x₂ := e.toFun x₁
  let u₂ := e.toFun u₁
  let v₂ := e.toFun v₁
  let w₂ := e.toFun w₁
  have hx₂ : x₂ ∈ (reduceIndepSet H I).verts := e.mem_map x₁ hx₁
  have hu₂ : u₂ ∈ (reduceIndepSet H I).verts := e.mem_map u₁ hu₁
  have hv₂ : v₂ ∈ (reduceIndepSet H I).verts := e.mem_map v₁ hv₁
  have hw₂ : w₂ ∈ (reduceIndepSet H I).verts := e.mem_map w₁ hw₁
  have huv₂ : u₂ ≠ v₂ := fun h => huv₁ (e.inj u₁ hu₁ v₁ hv₁ h)
  have hvw₂ : v₂ ≠ w₂ := fun h => hvw₁ (e.inj v₁ hv₁ w₁ hw₁ h)
  have hwu₂ : w₂ ≠ u₂ := fun h => hwu₁ (e.inj w₁ hw₁ u₁ hu₁ h)
  have hmu₂ : (reduceIndepSet H I).m x₂ u₂ = 2 := by rw [e.map_m x₁ hx₁ u₁ hu₁]; exact hmu₁
  have hmv₂ : (reduceIndepSet H I).m x₂ v₂ = 2 := by rw [e.map_m x₁ hx₁ v₁ hv₁]; exact hmv₁
  have hmw₂ : (reduceIndepSet H I).m x₂ w₂ = 2 := by rw [e.map_m x₁ hx₁ w₁ hw₁]; exact hmw₁
  have hH_xu : H.m x₂ u₂ = 1 := by
    rcases reduceIndepSet_edge_cases hH.1 hno3 hno4 I hx₂ hu₂ (by omega) with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact h
    · omega
  have hH_xv : H.m x₂ v₂ = 1 := by
    rcases reduceIndepSet_edge_cases hH.1 hno3 hno4 I hx₂ hv₂ (by omega) with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact h
    · omega
  have hH_xw : H.m x₂ w₂ = 1 := by
    rcases reduceIndepSet_edge_cases hH.1 hno3 hno4 I hx₂ hw₂ (by omega) with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact h
    · omega
  have hx₂H : x₂ ∈ H.verts := (List.mem_filter.mp hx₂).1
  have hIx₂ : I x₂ = false := eq_false_of_not_eq_true (List.mem_filter.mp hx₂).2
  have hIu₂ : I u₂ = false := eq_false_of_not_eq_true (List.mem_filter.mp hu₂).2
  have hIv₂ : I v₂ = false := eq_false_of_not_eq_true (List.mem_filter.mp hv₂).2
  have hIw₂ : I w₂ = false := eq_false_of_not_eq_true (List.mem_filter.mp hw₂).2
  have hother : ∀ y, y ≠ u₂ → y ≠ v₂ → y ≠ w₂ → H.m x₂ y = 0 := by
    obtain ⟨c, _, _, _, _, _, hc_other⟩ := cubic_third_neighbor hH hx₂H huv₂ hH_xu hH_xv
    have hcw : w₂ = c := by
      by_cases h1 : w₂ = u₂; · exact absurd h1 hwu₂
      by_cases h2 : w₂ = v₂; · exact absurd h2 hvw₂.symm
      by_cases h3 : w₂ = c; · exact h3
      have := hc_other w₂ h1 h2 h3; omega
    subst hcw; exact hc_other
  have hnbrs : ∀ y, H.m x₂ y = 1 → I y = false := by
    intro y hxy
    by_cases h1 : y = u₂; · subst h1; exact hIu₂
    by_cases h2 : y = v₂; · subst h2; exact hIv₂
    by_cases h3 : y = w₂; · subst h3; exact hIw₂
    have := hother y h1 h2 h3; omega
  let I' : Nat → Bool := fun a => (a == x₂) || I a
  have hI' : IsIndepSet H I' := by
    intro a b ha hb
    simp only [I', Bool.or_eq_true, beq_iff_eq] at ha hb
    rcases ha with rfl | hIa <;> rcases hb with rfl | hIb
    · exact H.loopless x₂
    · match h : H.m x₂ b with
      | 0 => rfl
      | k + 1 =>
        have h1 : H.m x₂ b = 1 := by have := hH.1 x₂ b; omega
        have := hnbrs b h1; rw [this] at hIb; exact absurd hIb Bool.false_ne_true
    · rw [H.symm]
      match h : H.m x₂ a with
      | 0 => rfl
      | k + 1 =>
        have h1 : H.m x₂ a = 1 := by have := hH.1 x₂ a; omega
        have := hnbrs a h1; rw [this] at hIa; exact absurd hIa Bool.false_ne_true
    · exact hI a b hIa hIb
  have hyy := (yyDeltaStep_iff _ _).mp (reduceIndepSet_step hH x₂ hx₂H hIx₂ hnbrs)
  rcases hyy with ⟨x', u', v', w', huv', hvw', hwu', _, _, _, _, _, _, _,
    hmu', hmv', hmw', hother', hverts', hm'⟩
  have hx_eq : x' = x₂ := by
    have hnot : x' ∉ (reduceIndepSet H I').verts := by
      intro h; exact ((hverts' x').mp h).1 rfl
    have hmem : x' ∈ (reduceIndepSet H I).verts := by
      exact ((reduceIndepSet H I).supported x' u' (by omega)).1
    have hIx' : I x' = false := eq_false_of_not_eq_true (List.mem_filter.mp hmem).2
    have hx'H : x' ∈ H.verts := (List.mem_filter.mp hmem).1
    by_cases heq : x' = x₂
    · exact heq
    · exfalso
      have hI'x' : I' x' = false := by simp [I', heq, hIx']
      exact hnot (List.mem_filter.mpr ⟨hx'H, by simp [hI'x']⟩)
  subst x'
  have hstar_set : ∀ y, (y = u' ∨ y = v' ∨ y = w') ↔ (y = u₂ ∨ y = v₂ ∨ y = w₂) := by
    intro y
    have hiff : ∀ z, (reduceIndepSet H I).m x₂ z = 2 ↔ (z = u₂ ∨ z = v₂ ∨ z = w₂) := by
      intro z
      constructor
      · intro h
        have hz := ((reduceIndepSet H I).supported x₂ z (by omega)).2
        have hHz : H.m x₂ z = 1 := by
          rcases reduceIndepSet_edge_cases hH.1 hno3 hno4 I hx₂ hz (by omega) with ⟨h1, _⟩ | ⟨_, h1, _⟩
          · exact h1
          · omega
        by_cases h1 : z = u₂; · exact Or.inl h1
        by_cases h2 : z = v₂; · exact Or.inr (Or.inl h2)
        by_cases h3 : z = w₂; · exact Or.inr (Or.inr h3)
        have := hother z h1 h2 h3; omega
      · rintro (rfl | rfl | rfl)
        · exact hmu₂
        · exact hmv₂
        · exact hmw₂
    constructor
    · rintro (hy | hy | hy)
      · rw [hy]; exact (hiff u').mp hmu'
      · rw [hy]; exact (hiff v').mp hmv'
      · rw [hy]; exact (hiff w').mp hmw'
    · intro h
      have hm2 := (hiff y).mpr h
      by_cases h1 : y = u'; · exact Or.inl h1
      by_cases h2 : y = v'; · exact Or.inr (Or.inl h2)
      by_cases h3 : y = w'; · exact Or.inr (Or.inr h3)
      have := hother' y h1 h2 h3
      omega
  exact ⟨I', hI', ⟨iso_restrict_yyDelta e rfl rfl rfl rfl hx₁ hu₁ hv₁ hw₁ hverts₁ hverts' hm₁ (by
    intro a b
    rw [hm' a b]
    have htri_eq : isTriEdge u' v' w' a b = isTriEdge u₂ v₂ w₂ a b := by
      by_cases hab : a = b
      · subst hab; rw [isTriEdge_self u' v' w' a huv' hvw' hwu', isTriEdge_self u₂ v₂ w₂ a huv₂ hvw₂ hwu₂]
      · apply Bool.eq_iff_iff.mpr
        have hiff1 : isTriEdge u' v' w' a b = true ↔ (a = u' ∨ a = v' ∨ a = w') ∧ (b = u' ∨ b = v' ∨ b = w') := by
          unfold isTriEdge
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          constructor
          · rintro (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;> simp
          · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> first | exact absurd rfl hab | simp
        have hiff2 : isTriEdge u₂ v₂ w₂ a b = true ↔ (a = u₂ ∨ a = v₂ ∨ a = w₂) ∧ (b = u₂ ∨ b = v₂ ∨ b = w₂) := by
          unfold isTriEdge
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          constructor
          · rintro (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;> simp
          · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> first | exact absurd rfl hab | simp
        rw [hiff1, hiff2, hstar_set a, hstar_set b]
    rw [htri_eq])⟩⟩

/-- **Theorem 3c (Independent-Set Characterization for Girth ≥ 7):**
Every `G` in `[2H]` (for simple cubic `H` of girth `≥ 7`) is isomorphic to `reduceIndepSet H I`
for some independent set `I` of `H`, and satisfies `|V(G)| = |V(H)| - |I|`. -/
theorem girth_ge_7_indep_characterization {H G : MGraph}
    (hH : H.isSimpleCubic) (hg : HasGirthGe7 H) (heq : DeltaYYEquiv (doubleGraph H) G) :
    ∃ I, IsIndepSet H I ∧ Nonempty (Iso G (reduceIndepSet H I)) ∧
      G.verts.length = H.verts.length - indepSize H I := by
  have hbase : ∃ I, IsIndepSet H I ∧ Nonempty (Iso (doubleGraph H) (reduceIndepSet H I)) := by
    refine ⟨fun _ => false, fun _ _ h _ => absurd h Bool.false_ne_true, ⟨?_⟩⟩
    have ⟨hv, hm⟩ := reduceIndepSet_empty_eq_double H
    exact {
      toFun := id
      mem_map := fun u hu => by rw [hv]; exact hu
      inj := fun _ _ _ _ h => h
      surj := fun v hv' => ⟨v, by change v ∈ H.verts; rw [← hv]; exact hv', rfl⟩
      map_m := fun u _ v _ => hm u v
    }
  have hstep : ∀ {G₁ G₂ : MGraph}, DeltaYYEquiv G₁ G₂ →
      (∃ I, IsIndepSet H I ∧ Nonempty (Iso G₁ (reduceIndepSet H I))) →
      (∃ I, IsIndepSet H I ∧ Nonempty (Iso G₂ (reduceIndepSet H I))) := by
    intro G₁ G₂ h
    induction h with
    | refl => exact id
    | step_deltaYY hs _ ih =>
      rintro ⟨I, hI, ⟨e⟩⟩
      exact ih (reduceIndepSet_closed_deltaYY hH hg hI e hs)
    | step_yyDelta hs _ ih =>
      rintro ⟨I, hI, ⟨e⟩⟩
      exact ih (reduceIndepSet_closed_yyDelta hH hg hI e hs)
  obtain ⟨I, hI, ⟨e⟩⟩ := hstep heq hbase
  have hlen := e.length_eq
  have hadd := reduceIndepSet_length_add H I
  exact ⟨I, hI, ⟨e⟩, by omega⟩

/-- **Theorem 3d (Cubic Independence Bound):**
For any simple cubic graph `H` and any independent set `I`, `2 * |I| ≤ |V(H)|`,
with equality if and only if `H` is bipartite with bipartition `(I, V \ I)`. -/
theorem cubic_indep_le_half {H : MGraph} (hH : H.isSimpleCubic)
    {I : Nat → Bool} (hI : IsIndepSet H I) :
    2 * indepSize H I ≤ H.verts.length ∧
    (2 * indepSize H I = H.verts.length ↔ H.isBipartiteWith I) := by
  let A := H.verts.filter I
  let B := H.verts.filter (fun v => !I v)
  have hlen_add : A.length + B.length = H.verts.length :=
    length_filter_add_length_filter_not H.verts I
  -- Count cross edges from `A` to `B`: equals `3 * |A|`.
  have hA_cross : sumMap A (fun u => sumMap B (fun v => H.m u v)) = 3 * A.length := by
    have hrow : ∀ u ∈ A, sumMap B (fun v => H.m u v) = 3 := by
      intro u hu
      have ⟨huH, hIu⟩ := List.mem_filter.mp hu
      have hsplit : sumMap A (fun v => H.m u v) + sumMap B (fun v => H.m u v) = sumMap H.verts (fun v => H.m u v) :=
        sumMap_filter_add_filter_not H.verts I (fun v => H.m u v)
      have hA_zero : sumMap A (fun v => H.m u v) = 0 := by
        apply sumMap_eq_zero_iff.mpr
        intro v hv
        exact hI u v hIu (List.mem_filter.mp hv).2
      have hdeg : sumMap H.verts (fun v => H.m u v) = 3 := hH.2 u huH
      omega
    rw [sumMap_congr hrow, sumMap_const]
  -- Count cross edges from `B` to `A`: at most `3 * |B|`.
  have hB_le : ∀ v ∈ B, sumMap A (fun u => H.m v u) ≤ 3 := by
    intro v hv
    have hvH : v ∈ H.verts := (List.mem_filter.mp hv).1
    have hsplit : sumMap A (fun u => H.m v u) + sumMap B (fun u => H.m v u) = sumMap H.verts (fun u => H.m v u) :=
      sumMap_filter_add_filter_not H.verts I (fun u => H.m v u)
    have hdeg : sumMap H.verts (fun u => H.m v u) = 3 := hH.2 v hvH
    omega
  have hB_cross_le : sumMap B (fun v => sumMap A (fun u => H.m v u)) ≤ 3 * B.length := by
    have h := sumMap_le_sumMap hB_le
    rw [sumMap_const] at h
    exact h
  have hswap : sumMap A (fun u => sumMap B (fun v => H.m u v)) =
      sumMap B (fun v => sumMap A (fun u => H.m v u)) := by
    rw [sumMap_swap]
    apply sumMap_congr; intro v _
    apply sumMap_congr; intro u _
    exact H.symm u v
  have hAB_le : A.length ≤ B.length := by omega
  constructor
  · show 2 * A.length ≤ H.verts.length; omega
  · constructor
    · intro heq
      have hA_eq_B : A.length = B.length := by
        have h1 : indepSize H I = A.length := rfl
        omega
      have hsum_eq : sumMap B (fun v => sumMap A (fun u => H.m v u)) =
          sumMap B (fun _ => 3) := by
        rw [sumMap_const]; omega
      have hB_eq3 := sumMap_eq_sumMap_of_le_and_sum_eq hB_le hsum_eq
      intro u v hpos
      have ⟨huH, hvH⟩ := H.supported u v hpos
      cases hIu : I u <;> cases hIv : I v
      · exfalso
        have huB : u ∈ B := List.mem_filter.mpr ⟨huH, by simp [hIu]⟩
        have hvB : v ∈ B := List.mem_filter.mpr ⟨hvH, by simp [hIv]⟩
        have hsplit : sumMap A (fun w => H.m u w) + sumMap B (fun w => H.m u w) = sumMap H.verts (fun w => H.m u w) :=
          sumMap_filter_add_filter_not H.verts I (fun w => H.m u w)
        have hdeg : sumMap H.verts (fun w => H.m u w) = 3 := hH.2 u huH
        have hA3 : sumMap A (fun w => H.m u w) = 3 := hB_eq3 u huB
        have hB0 : sumMap B (fun w => H.m u w) = 0 := by omega
        have hmuv0 : H.m u v = 0 := sumMap_eq_zero_iff.mp hB0 v hvB
        omega
      · decide
      · decide
      · exfalso; have := hI u v hIu hIv; omega
    · intro hbip
      -- If `H` is bipartite with `I`, then `B` is also independent, so `3 * |B| = 3 * |A|`.
      have hB_eq : sumMap B (fun v => sumMap A (fun u => H.m v u)) = 3 * B.length := by
        have hrow : ∀ v ∈ B, sumMap A (fun u => H.m v u) = 3 := by
          intro v hv
          have hvH : v ∈ H.verts := (List.mem_filter.mp hv).1
          have hIv : I v = false := eq_false_of_not_eq_true (List.mem_filter.mp hv).2
          have hsplit : sumMap A (fun u => H.m v u) + sumMap B (fun u => H.m v u) = sumMap H.verts (fun u => H.m v u) :=
            sumMap_filter_add_filter_not H.verts I (fun u => H.m v u)
          have hB_zero : sumMap B (fun u => H.m v u) = 0 := by
            apply sumMap_eq_zero_iff.mpr
            intro u hu
            have hIu : I u = false := eq_false_of_not_eq_true (List.mem_filter.mp hu).2
            match h : H.m v u with
            | 0 => rfl
            | k + 1 => exact absurd (hIv.trans hIu.symm) (hbip v u (by omega))
          have hdeg : sumMap H.verts (fun u => H.m v u) = 3 := hH.2 v hvH
          omega
        rw [sumMap_congr hrow, sumMap_const]
      show 2 * A.length = H.verts.length; omega

/-- **Theorem 3e (Jeffries–Yeats Conjecture 4.8 for all girth ≥ 7):**
If `H` is a non-bipartite simple cubic graph of girth `≥ 7`, then every `G` in `[2H]`
satisfies `2 * |V(G)| > |V(H)|`. -/
theorem conjecture_4_8_girth_ge_7 {H G : MGraph}
    (hH : H.isSimpleCubic) (hnbip : ¬ H.isBipartite) (hg : HasGirthGe7 H)
    (heq : DeltaYYEquiv (doubleGraph H) G) :
    2 * G.verts.length > H.verts.length := by
  obtain ⟨I, hI, _, hlen⟩ := girth_ge_7_indep_characterization hH hg heq
  have ⟨hle, hiff⟩ := cubic_indep_le_half hH hI
  have hne : 2 * indepSize H I ≠ H.verts.length := fun heq' => hnbip ⟨I, hiff.mp heq'⟩
  omega


/-! ## Section 6: Theorem 4 — Sharp Disproof of Simple-Graph Uniqueness at `n = 11` -/

/-- Exact 33 edges of the 22-vertex bipartite cubic girth-6 Levi graph `H_n11`
of a non-self-dual `(11_3)` configuration (from `verify_n11_dual.py`). -/
def edges_n11 : List (Nat × Nat) :=
  [(0, 18), (0, 20), (0, 21), (1, 17), (1, 19), (1, 21), (2, 13), (2, 19), (2, 20),
   (3, 11), (3, 15), (3, 20), (4, 11), (4, 12), (4, 13), (5, 16), (5, 18), (5, 19),
   (6, 12), (6, 16), (6, 17), (7, 14), (7, 15), (7, 18), (8, 12), (8, 15), (8, 21),
   (9, 11), (9, 14), (9, 17), (10, 13), (10, 14), (10, 16)]

/-- The 22-vertex bipartite cubic girth-6 graph `H_n11`. -/
def H_n11 : MGraph where
  verts := List.range 22
  nodup := List.nodup_range
  m := adjOfEdges edges_n11
  loopless u := by
    have hall : edges_n11.all (fun e => e.1 != e.2) = true := by decide
    unfold adjOfEdges
    have hnone : edges_n11.any (fun e => (e.1 == u && e.2 == u) || (e.1 == u && e.2 == u)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp h
      have hne := List.all_eq_true.mp hall e he
      simp only [Bool.or_self, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond hne
      exact hne (hcond.1.trans hcond.2.symm)
    rw [hnone]; rfl
  symm := adjOfEdges_symm edges_n11
  supported u v h := by
    have hall : edges_n11.all (fun e => decide (e.1 < 22) && decide (e.2 < 22)) = true := by decide
    unfold adjOfEdges at h
    split at h
    · rename_i hany
      obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hany
      have hbd := List.all_eq_true.mp hall e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
      rw [List.mem_range, List.mem_range]
      rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbd
      · exact ⟨hbd.2, hbd.1⟩
    · omega

/-- Bipartition of `H_n11`: side `A = {0..10}` (`false`), side `B = {11..21}` (`true`). -/
def part_n11 (v : Nat) : Bool := decide (11 ≤ v)

theorem H_n11_isSimpleCubic : H_n11.isSimpleCubic := by
  constructor
  · intro u v; unfold H_n11 adjOfEdges; dsimp only; split <;> omega
  · intro u hu
    simp only [H_n11, List.mem_range] at hu
    have hcheck : ∀ k < 22, H_n11.deg k = 3 := by decide
    exact hcheck u hu

theorem H_n11_isBipartiteWith : H_n11.isBipartiteWith part_n11 := by
  intro u v hpos
  have ⟨hu, hv⟩ := H_n11.supported u v hpos
  simp only [H_n11, List.mem_range] at hu hv
  have hcheck : ∀ a < 22, ∀ b < 22, H_n11.m a b > 0 → part_n11 a ≠ part_n11 b := by decide
  exact hcheck u hu v hv hpos

theorem H_n11_isBipartiteWith_not : H_n11.isBipartiteWith (fun v => !part_n11 v) := by
  intro u v hpos heq
  have h := H_n11_isBipartiteWith u v hpos
  cases h1 : part_n11 u <;> cases h2 : part_n11 v <;> simp_all

theorem H_n11_no_4cycle : ¬ HasCycle4 H_n11 := by
  have hcheckA : ∀ a₁ < 11, ∀ a₂ < 11, a₁ ≠ a₂ →
      ∀ b₁ < 11, ∀ b₂ < 11, b₁ ≠ b₂ →
      ¬ (H_n11.m a₁ (b₁ + 11) = 1 ∧ H_n11.m a₁ (b₂ + 11) = 1 ∧
         H_n11.m a₂ (b₁ + 11) = 1 ∧ H_n11.m a₂ (b₂ + 11) = 1) := by
    have hcnt : ∀ a₁ < 11, ∀ a₂ < 11, a₁ < a₂ →
        ((List.range 11).filter (fun j => (H_n11.m a₁ (j + 11) == 1) && (H_n11.m a₂ (j + 11) == 1))).length ≤ 1 := by
      decide
    intro a₁ ha₁ a₂ ha₂ ha12 b₁ hb₁ b₂ hb₂ hb12 ⟨h11, h12, h21, h22⟩
    have hlt : ∀ x y, x < 11 → y < 11 → x < y →
        H_n11.m x (b₁ + 11) = 1 → H_n11.m x (b₂ + 11) = 1 →
        H_n11.m y (b₁ + 11) = 1 → H_n11.m y (b₂ + 11) = 1 → False := by
      intro x y hx hy hxy m11 m12 m21 m22
      let F := (List.range 11).filter (fun j => (H_n11.m x (j + 11) == 1) && (H_n11.m y (j + 11) == 1))
      have hle : F.length ≤ 1 := hcnt x hx y hy hxy
      have hnodup : F.Nodup := List.nodup_range.filter _
      have hm1 : b₁ ∈ F := List.mem_filter.mpr ⟨List.mem_range.mpr hb₁, by simp [m11, m21]⟩
      have hm2 : b₂ ∈ F := List.mem_filter.mpr ⟨List.mem_range.mpr hb₂, by simp [m12, m22]⟩
      have h2 := sumMap_two_mem hnodup hm1 hm2 hb12 (fun _ => 1)
      rw [sumMap_const] at h2
      omega
    by_cases h : a₁ < a₂
    · exact hlt a₁ a₂ ha₁ ha₂ h h11 h12 h21 h22
    · exact hlt a₂ a₁ ha₂ ha₁ (by omega) h21 h22 h11 h12
  rintro ⟨v₀, v₁, v₂, v₃, h02, h13, h01, h12, h23, h30⟩
  have hv₀ : v₀ < 22 := List.mem_range.mp (H_n11.supported v₀ v₁ (by omega)).1
  have hv₁ : v₁ < 22 := List.mem_range.mp (H_n11.supported v₀ v₁ (by omega)).2
  have hv₂ : v₂ < 22 := List.mem_range.mp (H_n11.supported v₁ v₂ (by omega)).2
  have hv₃ : v₃ < 22 := List.mem_range.mp (H_n11.supported v₂ v₃ (by omega)).2
  have hp01 := H_n11_isBipartiteWith v₀ v₁ (by omega)
  have hp12 := H_n11_isBipartiteWith v₁ v₂ (by omega)
  have hp23 := H_n11_isBipartiteWith v₂ v₃ (by omega)
  by_cases h0 : v₀ < 11
  · have h1 : 11 ≤ v₁ := by
      have : part_n11 v₀ = false := by simp [part_n11, Nat.not_le.mpr h0]
      have : part_n11 v₁ = true := by cases h : part_n11 v₁ <;> simp_all
      simpa [part_n11] using this
    have h2 : v₂ < 11 := by
      have : part_n11 v₁ = true := by simp [part_n11, h1]
      have : part_n11 v₂ = false := by cases h : part_n11 v₂ <;> simp_all
      simp only [part_n11, decide_eq_false_iff_not, Nat.not_le] at this; exact this
    have h3 : 11 ≤ v₃ := by
      have : part_n11 v₂ = false := by simp [part_n11, Nat.not_le.mpr h2]
      have : part_n11 v₃ = true := by cases h : part_n11 v₃ <;> simp_all
      simpa [part_n11] using this
    have h1eq : v₁ - 11 + 11 = v₁ := by omega
    have h3eq : v₃ - 11 + 11 = v₃ := by omega
    exact hcheckA v₀ h0 v₂ h2 h02 (v₁ - 11) (by omega) (v₃ - 11) (by omega) (by omega)
      ⟨by rw [h1eq]; exact h01, by rw [h3eq, H_n11.symm]; exact h30,
       by rw [h1eq, H_n11.symm]; exact h12, by rw [h3eq]; exact h23⟩
  · have h0' : 11 ≤ v₀ := by omega
    have h1 : v₁ < 11 := by
      have : part_n11 v₀ = true := by simp [part_n11, h0']
      have : part_n11 v₁ = false := by cases h : part_n11 v₁ <;> simp_all
      simp only [part_n11, decide_eq_false_iff_not, Nat.not_le] at this; exact this
    have h2 : 11 ≤ v₂ := by
      have : part_n11 v₁ = false := by simp [part_n11, Nat.not_le.mpr h1]
      have : part_n11 v₂ = true := by cases h : part_n11 v₂ <;> simp_all
      simpa [part_n11] using this
    have h3 : v₃ < 11 := by
      have : part_n11 v₂ = true := by simp [part_n11, h2]
      have : part_n11 v₃ = false := by cases h : part_n11 v₃ <;> simp_all
      simp only [part_n11, decide_eq_false_iff_not, Nat.not_le] at this; exact this
    have h0eq : v₀ - 11 + 11 = v₀ := by omega
    have h2eq : v₂ - 11 + 11 = v₂ := by omega
    exact hcheckA v₁ h1 v₃ h3 h13 (v₀ - 11) (by omega) (v₂ - 11) (by omega) (by omega)
      ⟨by rw [h0eq, H_n11.symm]; exact h01, by rw [h2eq]; exact h12,
       by rw [h0eq]; exact h30, by rw [h2eq, H_n11.symm]; exact h23⟩

/-- First 11-vertex connected simple 6-regular graph `G_A` (reducing side `B = {11..21}` of `H_n11`). -/
def G_A : MGraph := reduceIndepSet H_n11 part_n11

/-- Second 11-vertex connected simple 6-regular graph `G_B` (reducing side `A = {0..10}` of `H_n11`). -/
def G_B : MGraph := reduceIndepSet H_n11 (fun v => !part_n11 v)

theorem G_A_length : G_A.verts.length = 11 := by decide
theorem G_B_length : G_B.verts.length = 11 := by decide

theorem G_A_isSimple6Regular : G_A.isSimple6Regular :=
  reduceSide_isSimple6Regular H_n11_isSimpleCubic H_n11_isBipartiteWith H_n11_no_4cycle

theorem G_B_isSimple6Regular : G_B.isSimple6Regular :=
  reduceSide_isSimple6Regular H_n11_isSimpleCubic H_n11_isBipartiteWith_not H_n11_no_4cycle

theorem G_A_G_B_deltaYYEquiv : DeltaYYEquiv G_A G_B := by
  have hIA : IsIndepSet H_n11 part_n11 := by
    intro u v hu hv
    match h : H_n11.m u v with
    | 0 => rfl
    | k + 1 => exact absurd (hu.trans hv.symm) (H_n11_isBipartiteWith u v (by omega))
  have hIB : IsIndepSet H_n11 (fun v => !part_n11 v) := by
    intro u v hu hv
    match h : H_n11.m u v with
    | 0 => rfl
    | k + 1 => exact absurd (hu.trans hv.symm) (H_n11_isBipartiteWith_not u v (by omega))
  have heqA : DeltaYYEquiv (doubleGraph H_n11) G_A :=
    reduceIndepSet_equiv_double H_n11_isSimpleCubic part_n11 hIA
  have heqB : DeltaYYEquiv (doubleGraph H_n11) G_B :=
    reduceIndepSet_equiv_double H_n11_isSimpleCubic (fun v => !part_n11 v) hIB
  exact heqA.symm.trans heqB

theorem G_A_isConnected : G_A.isConnected := by
  have hdiam : ∀ u ∈ G_A.verts, ∀ v ∈ G_A.verts,
      u = v ∨ G_A.m u v > 0 ∨ ∃ w ∈ G_A.verts, G_A.m u w > 0 ∧ G_A.m w v > 0 := by
    decide
  intro u hu v hv
  rcases hdiam u hu v hv with rfl | h1 | ⟨w, _, h1, h2⟩
  · exact .refl hu
  · exact .step h1 (.refl hv)
  · exact .step h1 (.step h2 (.refl hv))

theorem G_B_isConnected : G_B.isConnected := by
  have hdiam : ∀ u ∈ G_B.verts, ∀ v ∈ G_B.verts,
      u = v ∨ G_B.m u v > 0 ∨ ∃ w ∈ G_B.verts, G_B.m u w > 0 ∧ G_B.m w v > 0 := by
    decide
  intro u hu v hv
  rcases hdiam u hu v hv with rfl | h1 | ⟨w, _, h1, h2⟩
  · exact .refl hu
  · exact .step h1 (.refl hv)
  · exact .step h1 (.step h2 (.refl hv))

/-- Twice the number of triangles containing vertex `v`. -/
def twoTriDeg (G : MGraph) (v : Nat) : Nat :=
  sumMap G.verts (fun u => sumMap G.verts (fun w =>
    if G.m v u ≥ 1 ∧ G.m v w ≥ 1 ∧ G.m u w ≥ 1 then 1 else 0))

/-- Number of triangles containing vertex `v`. -/
def triDeg (G : MGraph) (v : Nat) : Nat :=
  twoTriDeg G v / 2

/-- Vertex triangle-degree is an isomorphism invariant. -/
theorem iso_preserves_triDeg {G₁ G₂ : MGraph} (e : Iso G₁ G₂) {v : Nat} (hv : v ∈ G₁.verts) :
    triDeg G₁ v = triDeg G₂ (e.toFun v) := by
  unfold triDeg twoTriDeg
  congr 1
  apply sumMap_bijection G₁.nodup G₂.nodup e.toFun e.mem_map e.inj e.surj
  intro u hu
  apply sumMap_bijection G₁.nodup G₂.nodup e.toFun e.mem_map e.inj e.surj
  intro w hw
  rw [e.map_m v hv u hu, e.map_m v hv w hw, e.map_m u hu w hw]

/-- `G_A` has vertex triangle-degree multiset `[7⁵, 8⁵, 9¹]` (in particular a vertex of `triDeg = 9`),
while `G_B` has `[7⁴, 8⁷]` (every vertex has `triDeg ≤ 8`). -/
theorem G_A_triDeg_counts :
    (G_A.verts.filter (fun v => triDeg G_A v == 7)).length = 5 ∧
    (G_A.verts.filter (fun v => triDeg G_A v == 8)).length = 5 ∧
    (G_A.verts.filter (fun v => triDeg G_A v == 9)).length = 1 := by
  decide

theorem G_B_triDeg_counts :
    (G_B.verts.filter (fun v => triDeg G_B v == 7)).length = 4 ∧
    (G_B.verts.filter (fun v => triDeg G_B v == 8)).length = 7 ∧
    (G_B.verts.filter (fun v => triDeg G_B v == 9)).length = 0 := by
  decide

theorem G_A_not_iso_G_B : ¬ Nonempty (Iso G_A G_B) := by
  rintro ⟨e⟩
  have hA9 : ∃ v ∈ G_A.verts, triDeg G_A v = 9 := by decide
  have hB8 : ∀ v ∈ G_B.verts, triDeg G_B v ≤ 8 := by decide
  obtain ⟨v, hv, hv9⟩ := hA9
  have heq := iso_preserves_triDeg e hv
  have hle := hB8 (e.toFun v) (e.mem_map v hv)
  omega

/-- **Theorem 4 (Sharp Disproof of Simple-Graph Uniqueness at `n = 11`):**
There exist two non-isomorphic connected simple 6-regular graphs on 11 vertices
that are Δ-YY / YY-Δ equivalent (connected by an explicit 22-step path through `2H_n11`). -/
theorem sharp_disproof_n11 :
    G_A.verts.length = 11 ∧ G_B.verts.length = 11 ∧
    G_A.isConnected ∧ G_B.isConnected ∧
    G_A.isSimple6Regular ∧ G_B.isSimple6Regular ∧
    DeltaYYEquiv G_A G_B ∧ ¬ Nonempty (Iso G_A G_B) :=
  ⟨G_A_length, G_B_length, G_A_isConnected, G_B_isConnected,
   G_A_isSimple6Regular, G_B_isSimple6Regular, G_A_G_B_deltaYYEquiv, G_A_not_iso_G_B⟩

end MGraph
end ReduceIt.FeynmanDeltaYY
