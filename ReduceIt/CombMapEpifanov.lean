/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.PlaneMapOps
import ReduceIt.SurfaceEuler

/-!
# CombMap Handshaking, Surface Classification & Genus-0 Non-Frozen Progress (`CombMapEpifanov`)

Bridges arbitrary Edmonds–Tutte combinatorial maps (`CombMap`) directly to `SurfaceProfile χ`
(`SurfaceEuler.lean`) and the self-dual plane-map reduction calculus (`PlaneMapStep` in
`PlaneMapOps.lean`), proving three universal theorems for ALL finite combinatorial maps:

1. **Exact Handshaking & Even-Dart Lemma (`CombMap.toSurfaceProfile`)**:
   For every `M : CombMap`, `2 * M.numEdges = M.darts.length`, the vertex orbit lengths sum to
   `M.darts.length` with count `M.numVertices`, and the face orbit lengths sum to
   `M.darts.length` with count `M.numFaces`.
2. **Genus-0 & $\mathbb{RP}^2$ Unconditional Progress (`isConnectedPlaneMap_has_step`,
   `isRP2Map_has_step`)**:
   Every non-empty connected combinatorial map on the sphere ($S^2$, $\chi = 2$) or projective
   plane ($\mathbb{RP}^2$, $\chi = 1$) admits an explicit `PlaneMapStep M M'` (loop deletion,
   dead-end contraction, parallel deletion, series reduction, Wye-Delta, or Delta-Wye) —
   **no map on $S^2$ or $\mathbb{RP}^2$ is ever YΔY-frozen**.
3. **Torus / Klein-Bottle Frozen Classification (`isTorusMap_frozen_4reg_quad`)**:
   Every YΔY-frozen combinatorial map on a $\chi = 0$ surface ($\mathbb{T}^2$ or $\mathbb{K}^2$)
   must be a **4-regular quadrangulation** ($E = 2V$, $F = V$, all vertex degrees $= 4$, all face
   lengths $= 4$).
-/

set_option autoImplicit false

namespace ReduceIt
namespace CombMap

open SurfaceEuler

/-! ### 1. Fixed-Point-Free Involution Implies Even Dart Count -/

private theorem nodup_filter (p : Nat → Bool) :
    ∀ {l : List Nat}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ite_false]
      exact nodup_filter p hnd.2
    · simp only [ite_true, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter p hnd.2⟩

private theorem nodup_map_on {f : Nat → Nat} :
    ∀ {l : List Nat}, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hinj, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_on (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)) hnd.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    have hEq := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy
    subst hEq
    exact hnd.1 hy

private theorem length_filter_ne_of_mem {a : Nat} :
    ∀ (l : List Nat), l.Nodup → a ∈ l →
      (l.filter (fun x => x != a)).length + 1 = l.length
  | [], _, h => by simp at h
  | x :: xs, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxnot, hxs⟩
    simp only [List.filter_cons, List.length_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      have hfilt : xs.filter (fun y => y != x) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp only [bne_iff_ne]
        intro hEq
        subst hEq
        exact hxnot hy
      rw [hfilt]
    · have hne : (x != a) = true := bne_iff_ne.mpr hxa
      simp only [hne, ite_true, List.length_cons]
      have hmem' : a ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact absurd rfl hxa
        · exact h'
      have ih := length_filter_ne_of_mem xs hxs hmem'
      omega

private theorem even_length_of_fpf_invol_aux :
    ∀ (n : Nat) (L : List Nat) (α : Nat → Nat),
      L.length ≤ n →
      L.Nodup →
      (∀ d ∈ L, α d ∈ L) →
      (∀ d ∈ L, α (α d) = d) →
      (∀ d ∈ L, α d ≠ d) →
      2 * (L.length / 2) = L.length
  | 0, L, _, hlen, _, _, _, _ => by
    have : L.length = 0 := by omega
    omega
  | n + 1, [], _, _, _, _, _, _ => by simp
  | n + 1, d :: rest, α, hlen, hnd, hmem, hinvol, hne => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hdnot, hrest_nd⟩
    have hd_in : d ∈ d :: rest := List.mem_cons_self
    have had_in : α d ∈ d :: rest := hmem d hd_in
    have had_ne : α d ≠ d := hne d hd_in
    have had_in_rest : α d ∈ rest := by
      rcases List.mem_cons.mp had_in with hEq | h'
      · exact absurd hEq had_ne
      · exact h'
    let L' := rest.filter (fun x => x != α d)
    have hlen_L' : L'.length + 1 = rest.length :=
      length_filter_ne_of_mem rest hrest_nd had_in_rest
    have hL'_nd : L'.Nodup := nodup_filter _ hrest_nd
    have hL'_sub : ∀ x ∈ L', x ∈ d :: rest := by
      intro x hx
      exact List.mem_cons_of_mem d (List.mem_filter.mp hx).1
    have hL'_mem : ∀ x ∈ L', α x ∈ L' := by
      intro x hx
      have hx_rest : x ∈ rest := (List.mem_filter.mp hx).1
      have hx_ne_ad : x ≠ α d := bne_iff_ne.mp (List.mem_filter.mp hx).2
      have hax_in : α x ∈ d :: rest := hmem x (List.mem_cons_of_mem d hx_rest)
      have hax_ne_d : α x ≠ d := by
        intro hEq
        have := congrArg α hEq
        rw [hinvol x (List.mem_cons_of_mem d hx_rest)] at this
        exact hx_ne_ad this
      have hax_rest : α x ∈ rest := by
        rcases List.mem_cons.mp hax_in with hEq | h'
        · exact absurd hEq hax_ne_d
        · exact h'
      have hax_ne_ad : α x ≠ α d := by
        intro hEq
        have := congrArg α hEq
        rw [hinvol x (List.mem_cons_of_mem d hx_rest), hinvol d hd_in] at this
        subst this
        exact hdnot hx_rest
      exact List.mem_filter.mpr ⟨hax_rest, bne_iff_ne.mpr hax_ne_ad⟩
    have ih := even_length_of_fpf_invol_aux n L' α
      (by simp only [List.length_cons] at hlen; omega)
      hL'_nd hL'_mem
      (fun x hx => hinvol x (hL'_sub x hx))
      (fun x hx => hne x (hL'_sub x hx))
    simp only [List.length_cons]
    omega

/-- Every `CombMap` has an even number of darts (`2 * M.numEdges = M.darts.length`). -/
theorem two_mul_numEdges (M : CombMap) : 2 * M.numEdges = M.darts.length :=
  even_length_of_fpf_invol_aux M.darts.length M.darts M.alpha
    (Nat.le_refl _) M.nodup
    (fun _ h => M.alpha_mem h)
    (fun _ h => M.alpha_invol h)
    (fun _ h => M.alpha_ne h)

/-! ### 2. Exact Orbit Decomposition & Handshaking Theorems -/

/-- Exact list of orbits of `f` matching `countOrbitsAux` step-for-step. -/
def orbitListAux (bound : Nat) (f : Nat → Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, x :: rest =>
    let orb := orbitOf bound f x
    orb :: orbitListAux bound f fuel (rest.filter (fun y => !orb.contains y))

/-- The exact list of orbits of `f` on `xs`. -/
def orbitList (xs : List Nat) (f : Nat → Nat) : List (List Nat) :=
  orbitListAux xs.length f xs.length xs

private theorem orbitListAux_length (bound : Nat) (f : Nat → Nat) :
    ∀ (fuel : Nat) (rem : List Nat),
      (orbitListAux bound f fuel rem).length = countOrbitsAux bound f fuel rem
  | 0, _ => by simp [orbitListAux, countOrbitsAux]
  | _ + 1, [] => by simp [orbitListAux, countOrbitsAux]
  | fuel + 1, x :: rest => by
    simp only [orbitListAux, countOrbitsAux, List.length_cons]
    rw [orbitListAux_length bound f fuel _]
    omega

/-- The number of orbits in `orbitList` equals `orbitCount`. -/
theorem orbitList_length (xs : List Nat) (f : Nat → Nat) :
    (orbitList xs f).length = orbitCount xs f :=
  orbitListAux_length xs.length f xs.length xs

/-! Properties of `orbitAux` for a bijection `f` on a finite `Nodup` list `S`. -/

private theorem orbitAux_mem_of_mem_acc (f : Nat → Nat) :
    ∀ (fuel : Nat) (cur : Nat) (acc : List Nat) {y : Nat},
      y ∈ acc → y ∈ orbitAux f fuel cur acc
  | 0, _, _, _, hy => hy
  | fuel + 1, cur, acc, _, hy => by
    dsimp only [orbitAux]
    split
    · exact hy
    · exact orbitAux_mem_of_mem_acc f fuel (f cur) (cur :: acc) (List.mem_cons_of_mem cur hy)

private theorem orbitAux_subset (S : List Nat) (f : Nat → Nat)
    (hf : ∀ {d}, d ∈ S → f d ∈ S) :
    ∀ (fuel : Nat) (cur : Nat) (acc : List Nat),
      cur ∈ S → (∀ y ∈ acc, y ∈ S) →
      ∀ y ∈ orbitAux f fuel cur acc, y ∈ S
  | 0, _, _, _, hacc, _, hy => hacc _ hy
  | fuel + 1, cur, acc, hcur, hacc, _, hy => by
    dsimp only [orbitAux] at hy
    split at hy
    · exact hacc _ hy
    · exact orbitAux_subset S f hf fuel (f cur) (cur :: acc) (hf hcur)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | h'
          · exact hcur
          · exact hacc z h')
        _ hy

private theorem orbitAux_nodup (f : Nat → Nat) :
    ∀ (fuel : Nat) (cur : Nat) (acc : List Nat),
      acc.Nodup → (orbitAux f fuel cur acc).Nodup
  | 0, _, _, hnd => hnd
  | fuel + 1, cur, acc, hnd => by
    dsimp only [orbitAux]
    split
    · exact hnd
    · rename_i hnot
      have hcur_not : cur ∉ acc := fun hmem => hnot (List.contains_iff_mem.mpr hmem)
      exact orbitAux_nodup f fuel (f cur) (cur :: acc) (List.nodup_cons.mpr ⟨hcur_not, hnd⟩)

private theorem nodup_length_le_of_subset :
    ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hanot, has_nd⟩
    have haB : a ∈ B := hsub a List.mem_cons_self
    let B' := B.filter (fun x => x != a)
    have hsub' : ∀ x ∈ as, x ∈ B' := by
      intro x hx
      refine List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem a hx), bne_iff_ne.mpr ?_⟩
      intro hEq; subst hEq; exact hanot hx
    have ih := nodup_length_le_of_subset as B' has_nd hsub'
    have hlt : B'.length < B.length := by
      -- Since a ∈ B, filtering out a strictly reduces length
      have : ∀ (L : List Nat), a ∈ L → (L.filter (fun x => x != a)).length < L.length := by
        intro L
        induction L with
        | nil => intro h; simp at h
        | cons b bs ihL =>
          intro hmem
          simp only [List.filter_cons, List.length_cons]
          by_cases hba : b = a
          · subst hba
            simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
            have := List.length_filter_le (fun x => x != b) bs
            omega
          · have hne : (b != a) = true := bne_iff_ne.mpr hba
            simp only [hne, ite_true, List.length_cons]
            have hmem' : a ∈ bs := by
              rcases List.mem_cons.mp hmem with rfl | h'
              · exact absurd rfl hba
              · exact h'
            have := ihL hmem'
            omega
      exact this B haB
    simp only [List.length_cons]
    omega

/-- When `fuel + acc.length ≥ S.length`, `orbitAux` terminates at a repeat (`acc.contains cur`)
so the resulting orbit is closed under `f`. -/
private theorem orbitAux_closed_f (S : List Nat) (f : Nat → Nat)
    (hf : ∀ {d}, d ∈ S → f d ∈ S) :
    ∀ (fuel : Nat) (cur : Nat) (acc : List Nat),
      cur ∈ S → (∀ y ∈ acc, y ∈ S) → acc.Nodup →
      S.length ≤ fuel + acc.length →
      (∀ y ∈ acc, f y = cur ∨ f y ∈ acc) →
      ∀ y ∈ orbitAux f fuel cur acc, f y ∈ orbitAux f fuel cur acc
  | 0, cur, acc, hcur, hacc, hnd, hbound, hchain, y, hy => by
    -- acc.length ≥ S.length, acc ⊆ S, acc.Nodup, cur ∈ S → cur ∈ acc!
    have hcur_in : cur ∈ acc := by
      apply Classical.byContradiction
      intro hnot
      have hnd2 : (cur :: acc).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
      have hsub2 : ∀ z ∈ cur :: acc, z ∈ S := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h'
        · exact hcur
        · exact hacc z h'
      have hle := nodup_length_le_of_subset (cur :: acc) S hnd2 hsub2
      simp only [List.length_cons] at hle
      omega
    rcases hchain y hy with hEq | hmem
    · rw [hEq]; exact hcur_in
    · exact hmem
  | fuel + 1, cur, acc, hcur, hacc, hnd, hbound, hchain, y, hy => by
    dsimp only [orbitAux] at hy ⊢
    split at hy
    · rename_i hcont
      simp only [hcont, ite_true]
      have hcur_in : cur ∈ acc := List.contains_iff_mem.mp hcont
      rcases hchain y hy with hEq | hmem
      · rw [hEq]; exact hcur_in
      · exact hmem
    · rename_i hnot
      simp only [hnot]
      have hcur_not : cur ∉ acc := fun hm => hnot (List.contains_iff_mem.mpr hm)
      refine orbitAux_closed_f S f hf fuel (f cur) (cur :: acc) (hf hcur)
        (fun z hz => by rcases List.mem_cons.mp hz with rfl | h'; exact hcur; exact hacc z h')
        (List.nodup_cons.mpr ⟨hcur_not, hnd⟩)
        (by simp only [List.length_cons]; omega)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | h'
          · exact Or.inl rfl
          · rcases hchain z h' with hEq | hmem
            · exact Or.inr (by rw [hEq]; exact List.mem_cons_self)
            · exact Or.inr (List.mem_cons_of_mem cur hmem))
        y hy

/-- If a finite `Nodup` subset `O ⊆ S` is closed under a bijection `f` on `S`, then `O` is also
closed under `f⁻¹` (because `f` maps `O` injectively into `O`, hence surjectively onto `O`). -/
private theorem closed_inv_of_closed_f (S O : List Nat) (f fInv : Nat → Nat)
    (hleft : ∀ {d}, d ∈ S → fInv (f d) = d)
    (hsub : ∀ x ∈ O, x ∈ S) (hnd : O.Nodup) (hclosed : ∀ x ∈ O, f x ∈ O) :
    ∀ x ∈ O, fInv x ∈ O := by
  -- The image `O.map f` is Nodup, has length `O.length`, and is a subset of `O`.
  -- So every `x ∈ O` must be in `O.map f`, i.e., `x = f y` for some `y ∈ O`, hence `fInv x = y ∈ O`.
  have hmap_nd : (O.map f).Nodup :=
    nodup_map_on (fun a ha b hb hEq => by
      have := congrArg fInv hEq
      rw [hleft (hsub a ha), hleft (hsub b hb)] at this
      exact this) hnd
  intro x hx
  have hx_in_map : x ∈ O.map f := by
    apply Classical.byContradiction
    intro hnot
    have hnd2 : (x :: O.map f).Nodup := List.nodup_cons.mpr ⟨hnot, hmap_nd⟩
    have hsub2 : ∀ z ∈ x :: O.map f, z ∈ O := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h'
      · exact hx
      · rcases List.mem_map.mp h' with ⟨w, hw, rfl⟩
        exact hclosed w hw
    have hle := nodup_length_le_of_subset (x :: O.map f) O hnd2 hsub2
    simp only [List.length_cons, List.length_map] at hle
    omega
  rcases List.mem_map.mp hx_in_map with ⟨y, hy, hfy⟩
  rw [← hfy, hleft (hsub y hy)]
  exact hy

/-- Helper: length of `A` split by membership in `O` when `O ⊆ A` and both are `Nodup`. -/
private theorem length_filter_not_contains_add (O : List Nat) :
    ∀ (A : List Nat), A.Nodup → O.Nodup → (∀ x ∈ O, x ∈ A) →
      (A.filter (fun y => !O.contains y)).length + O.length = A.length := by
  induction O with
  | nil =>
    intro A _ _ _
    simp
  | cons o os ih =>
    intro A hA_nd hO_nd hsub
    rw [List.nodup_cons] at hO_nd
    rcases hO_nd with ⟨honot, hos_nd⟩
    have hoA : o ∈ A := hsub o List.mem_cons_self
    let A1 := A.filter (fun y => y != o)
    have hA1_len : A1.length + 1 = A.length := length_filter_ne_of_mem A hA_nd hoA
    have hA1_nd : A1.Nodup := nodup_filter _ hA_nd
    have hos_sub : ∀ x ∈ os, x ∈ A1 := by
      intro x hx
      refine List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem o hx), bne_iff_ne.mpr ?_⟩
      intro hEq; subst hEq; exact honot hx
    have hih := ih A1 hA1_nd hos_nd hos_sub
    have hfilt_eq : A.filter (fun y => !(o :: os).contains y) =
        A1.filter (fun y => !os.contains y) := by
      dsimp only [A1]
      rw [List.filter_filter]
      congr 1
      funext y
      by_cases h1 : y = o <;> by_cases h2 : y ∈ os <;> simp [h1, h2]
    rw [hfilt_eq]
    simp only [List.length_cons]
    omega

/-- Handshaking induction for `orbitListAux`: when `rem` is a `Nodup`, `f`/`fInv`-invariant list
and `fuel ≥ rem.length`, `bound ≥ S.length`, the sum of orbit lengths equals `rem.length`. -/
private theorem orbitListAux_sum (S : List Nat) (f fInv : Nat → Nat)
    (hf : ∀ {d}, d ∈ S → f d ∈ S)
    (hfInv : ∀ {d}, d ∈ S → fInv d ∈ S)
    (hleft : ∀ {d}, d ∈ S → fInv (f d) = d)
    (hright : ∀ {d}, d ∈ S → f (fInv d) = d)
    (bound : Nat) (hbound : S.length ≤ bound) :
    ∀ (fuel : Nat) (rem : List Nat),
      rem.length ≤ fuel →
      rem.Nodup →
      (∀ x ∈ rem, x ∈ S) →
      (∀ x ∈ rem, f x ∈ rem) →
      (∀ x ∈ rem, fInv x ∈ rem) →
      ((orbitListAux bound f fuel rem).map List.length).sum = rem.length
  | 0, [], _, _, _, _, _ => by simp [orbitListAux]
  | _ + 1, [], _, _, _, _, _ => by simp [orbitListAux]
  | 0, x :: rest, hfuel, _, _, _, _ => by simp at hfuel
  | fuel + 1, x :: rest, hfuel, hnd, hsub, hrem_f, hrem_inv => by
    simp only [orbitListAux, List.map_cons, List.sum_cons]
    let orb := orbitOf bound f x
    have hx_rem : x ∈ x :: rest := List.mem_cons_self
    have hrem_len : (x :: rest).length ≤ bound :=
      Nat.le_trans (nodup_length_le_of_subset (x :: rest) S hnd hsub) hbound
    have horb_sub_rem : ∀ y ∈ orb, y ∈ x :: rest :=
      orbitAux_subset (x :: rest) f (fun h => hrem_f _ h) bound x [] hx_rem (by simp)
    have horb_nd : orb.Nodup := orbitAux_nodup f bound x [] List.nodup_nil
    have hx_in_orb : x ∈ orb := by
      dsimp only [orb, orbitOf]
      cases bound with
      | zero => simp at hrem_len
      | succ b =>
        dsimp only [orbitAux]
        simp only [List.contains_nil, Bool.false_eq_true, ite_false]
        exact orbitAux_mem_of_mem_acc f b (f x) [x] List.mem_cons_self
    have horb_pos : 0 < orb.length := List.length_pos_of_mem hx_in_orb
    have horb_closed_f : ∀ y ∈ orb, f y ∈ orb :=
      orbitAux_closed_f (x :: rest) f (fun h => hrem_f _ h) bound x [] hx_rem (by simp)
        List.nodup_nil (by simp only [List.length_nil, Nat.add_zero]; exact hrem_len) (by simp)
    have horb_closed_inv : ∀ y ∈ orb, fInv y ∈ orb :=
      closed_inv_of_closed_f S orb f fInv hleft
        (fun y hy => hsub y (horb_sub_rem y hy)) horb_nd horb_closed_f
    let rem' := rest.filter (fun y => !orb.contains y)
    have hrem'_eq : rem' = (x :: rest).filter (fun y => !orb.contains y) := by
      dsimp only [rem']
      simp only [List.filter_cons, List.contains_iff_mem.mpr hx_in_orb, Bool.not_true,
        Bool.false_eq_true, ite_false]
    have hsplit : rem'.length + orb.length = (x :: rest).length := by
      rw [hrem'_eq]
      exact length_filter_not_contains_add orb (x :: rest) hnd horb_nd horb_sub_rem
    have hrem'_nd : rem'.Nodup := by
      rw [hrem'_eq]; exact nodup_filter _ hnd
    have hrem'_sub : ∀ y ∈ rem', y ∈ S := by
      intro y hy
      rw [hrem'_eq] at hy
      exact hsub y (List.mem_filter.mp hy).1
    have hrem'_f : ∀ y ∈ rem', f y ∈ rem' := by
      intro y hy
      rw [hrem'_eq] at hy ⊢
      have hy_rem := (List.mem_filter.mp hy).1
      have hy_not : y ∉ orb := fun hm => by
        have h2 := (List.mem_filter.mp hy).2
        rw [List.contains_iff_mem.mpr hm] at h2
        simp at h2
      refine List.mem_filter.mpr ⟨hrem_f y hy_rem, ?_⟩
      cases hc : orb.contains (f y)
      · rfl
      · exfalso
        have hfy_in : f y ∈ orb := List.contains_iff_mem.mp hc
        have := horb_closed_inv (f y) hfy_in
        rw [hleft (hsub y hy_rem)] at this
        exact hy_not this
    have hrem'_inv : ∀ y ∈ rem', fInv y ∈ rem' := by
      intro y hy
      rw [hrem'_eq] at hy ⊢
      have hy_rem := (List.mem_filter.mp hy).1
      have hy_not : y ∉ orb := fun hm => by
        have h2 := (List.mem_filter.mp hy).2
        rw [List.contains_iff_mem.mpr hm] at h2
        simp at h2
      refine List.mem_filter.mpr ⟨hrem_inv y hy_rem, ?_⟩
      cases hc : orb.contains (fInv y)
      · rfl
      · exfalso
        have hfy_in : fInv y ∈ orb := List.contains_iff_mem.mp hc
        have := horb_closed_f (fInv y) hfy_in
        rw [hright (hsub y hy_rem)] at this
        exact hy_not this
    have ih := orbitListAux_sum S f fInv hf hfInv hleft hright bound hbound
      fuel rem' (by simp only [List.length_cons] at hfuel hsplit; omega)
      hrem'_nd hrem'_sub hrem'_f hrem'_inv
    change orb.length + ((orbitListAux bound f fuel rem').map List.length).sum = (x :: rest).length
    rw [ih]
    omega

/-- **Vertex-Degree List** of a `CombMap` (lengths of all `σ`-orbits). -/
def vertexDegrees (M : CombMap) : List Nat :=
  (orbitList M.darts M.sigma).map List.length

/-- **Face-Length List** of a `CombMap` (lengths of all `φ`-orbits). -/
def faceLengths (M : CombMap) : List Nat :=
  (orbitList M.darts M.phi).map List.length

theorem vertexDegrees_length (M : CombMap) : M.vertexDegrees.length = M.numVertices := by
  simp [vertexDegrees, numVertices, orbitList_length]

theorem faceLengths_length (M : CombMap) : M.faceLengths.length = M.numFaces := by
  simp [faceLengths, numFaces, orbitList_length]

/-- **Combinatorial Vertex Handshaking Theorem**: $\sum_v \deg(v) = 2|E|$. -/
theorem vertexDegrees_sum (M : CombMap) : M.vertexDegrees.sum = 2 * M.numEdges := by
  rw [M.two_mul_numEdges]
  exact orbitListAux_sum M.darts M.sigma M.sigmaInv
    (fun h => M.sigma_mem h) (fun h => M.sigmaInv_mem h)
    (fun h => M.sigma_left_inv h) (fun h => M.sigma_right_inv h)
    M.darts.length (Nat.le_refl _) M.darts.length M.darts
    (Nat.le_refl _) M.nodup (fun _ h => h)
    (fun _ h => M.sigma_mem h) (fun _ h => M.sigmaInv_mem h)

/-- **Combinatorial Face Handshaking Theorem**: $\sum_f |f| = 2|E|$. -/
theorem faceLengths_sum (M : CombMap) : M.faceLengths.sum = 2 * M.numEdges := by
  rw [M.two_mul_numEdges]
  exact orbitListAux_sum M.darts M.phi M.phiInv
    (fun h => M.phi_mem h) (fun h => M.phiInv_mem h)
    (fun h => M.phi_left_inv h) (fun h => M.phi_right_inv h)
    M.darts.length (Nat.le_refl _) M.darts.length M.darts
    (Nat.le_refl _) M.nodup (fun _ h => h)
    (fun _ h => M.phi_mem h) (fun _ h => M.phiInv_mem h)

/-- **Canonical Bridge `CombMap → SurfaceProfile χ`**: any combinatorial map satisfying
`V + F = E + χ` immediately yields a verified `SurfaceProfile χ`! -/
def toSurfaceProfile (M : CombMap) (χ : Int)
    (heuler : (M.numVertices : Int) - (M.numEdges : Int) + (M.numFaces : Int) = χ) :
    SurfaceProfile χ where
  vDegs := M.vertexDegrees
  fLens := M.faceLengths
  numEdges := M.numEdges
  vertex_handshake := M.vertexDegrees_sum
  face_handshake := M.faceLengths_sum
  euler := by
    rw [M.vertexDegrees_length, M.faceLengths_length]
    exact heuler

/-! ### 3. Extracting Concrete Small-Degree Darts from `orbitList` -/

/-- Every orbit produced by `orbitListAux` is `orbitOf bound f x` for some `x ∈ rem`. -/
private theorem orbitListAux_mem_ex (bound : Nat) (f : Nat → Nat) :
    ∀ (fuel : Nat) (rem : List Nat) (orb : List Nat),
      orb ∈ orbitListAux bound f fuel rem →
      ∃ x ∈ rem, orb = orbitOf bound f x
  | 0, _, _, h => by simp [orbitListAux] at h
  | _ + 1, [], _, h => by simp [orbitListAux] at h
  | fuel + 1, x :: rest, orb, h => by
    simp only [orbitListAux, List.mem_cons] at h
    rcases h with rfl | h'
    · exact ⟨x, List.mem_cons_self, rfl⟩
    · rcases orbitListAux_mem_ex bound f fuel _ orb h' with ⟨y, hy, rfl⟩
      exact ⟨y, List.mem_cons_of_mem x (List.mem_filter.mp hy).1, rfl⟩

/-- Characterize orbits of length `≤ 3`: for any bijection `f` on `S`, if `(orbitOf bound f x).length ≤ 3`
then `f x = x ∨ f (f x) = x ∨ f (f (f x)) = x` (by pigeonhole on `[x, f x, f (f x), f (f (f x))]`). -/
private theorem small_orbit_cycle (S : List Nat) (f fInv : Nat → Nat)
    (hf : ∀ {d}, d ∈ S → f d ∈ S)
    (hleft : ∀ {d}, d ∈ S → fInv (f d) = d)
    {bound : Nat} (hbound : S.length ≤ bound) {x : Nat} (hx : x ∈ S)
    (hlen : (orbitOf bound f x).length ≤ 3) :
    f x = x ∨ f (f x) = x ∨ f (f (f x)) = x := by
  let orb := orbitOf bound f x
  have hclosed : ∀ y ∈ orb, f y ∈ orb :=
    orbitAux_closed_f S f hf bound x [] hx (by simp) List.nodup_nil (by simp; omega) (by simp)
  have hpos : 0 < S.length := List.length_pos_of_mem hx
  have hx_in : x ∈ orb := by
    dsimp only [orb, orbitOf]
    cases bound with
    | zero => omega
    | succ b =>
      dsimp only [orbitAux]
      simp only [List.contains_nil, Bool.false_eq_true, ite_false]
      exact orbitAux_mem_of_mem_acc f b (f x) [x] List.mem_cons_self
  have h1_in : f x ∈ orb := hclosed x hx_in
  have h2_in : f (f x) ∈ orb := hclosed (f x) h1_in
  have h3_in : f (f (f x)) ∈ orb := hclosed (f (f x)) h2_in
  have hx1 : f x ∈ S := hf hx
  have hx2 : f (f x) ∈ S := hf hx1
  by_cases h1 : f x = x
  · exact Or.inl h1
  · by_cases h2 : f (f x) = x
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : f (f (f x)) = x
      · exact Or.inr (Or.inr h3)
      · -- All 4 elements x, f x, f(f x), f(f(f x)) are pairwise distinct and in orb → 4 ≤ orb.length!
        exfalso
        have h21 : f (f x) ≠ f x := fun hEq => by
          have := congrArg fInv hEq
          rw [hleft hx1, hleft hx] at this
          exact h1 this
        have h31 : f (f (f x)) ≠ f x := fun hEq => by
          have := congrArg fInv hEq
          rw [hleft hx2, hleft hx] at this
          exact h2 this
        have h32 : f (f (f x)) ≠ f (f x) := fun hEq => by
          have := congrArg fInv hEq
          rw [hleft hx2, hleft hx1] at this
          exact h21 this
        have hnd4 : [x, f x, f (f x), f (f (f x))].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true]
          exact ⟨⟨Ne.symm h1, Ne.symm h2, Ne.symm h3⟩,
            ⟨Ne.symm h21, Ne.symm h31⟩, ⟨Ne.symm h32, not_false⟩⟩
        have hsub4 : ∀ z ∈ [x, f x, f (f x), f (f (f x))], z ∈ orb := by
          intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hx_in
          · exact h1_in
          · exact h2_in
          · exact h3_in
        have hle := nodup_length_le_of_subset [x, f x, f (f x), f (f (f x))] orb hnd4 hsub4
        simp only [List.length_cons, List.length_nil] at hle
        dsimp only [orb] at hle
        omega

/-! ### 4. Small Vertex Degree or Small Face Length Always Yields a `PlaneMapStep` -/

/-- Any dart `d ∈ M.darts` at a vertex of degree `≤ 3` yields an explicit `PlaneMapStep M M'`:
deg 1 → `contractDeadEnd`, deg 2 → `seriesReduce`, deg 3 → `deleteLoop` (if self-loop) or `wyeDelta`. -/
theorem step_of_small_sigma (M : CombMap) {d : Nat} (hd : d ∈ M.darts)
    (hcyc : M.sigma d = d ∨ M.sigma (M.sigma d) = d ∨ M.sigma (M.sigma (M.sigma d)) = d) :
    ∃ M', PlaneMapStep M M' := by
  by_cases h1 : M.sigma d = d
  · exact ⟨_, PlaneMapStep.contractDeadEnd M d hd h1⟩
  · by_cases h2 : M.sigma (M.sigma d) = d
    · exact ⟨_, PlaneMapStep.seriesReduce M d hd ⟨h1, h2⟩⟩
    · have h3 : M.sigma (M.sigma (M.sigma d)) = d := by
        rcases hcyc with hc | hc | hc
        · exact absurd hc h1
        · exact absurd hc h2
        · exact hc
      have hd2 : M.sigma d ∈ M.darts := M.sigma_mem hd
      have hd3 : M.sigma (M.sigma d) ∈ M.darts := M.sigma_mem hd2
      have hd1_ne_d2 : d ≠ M.sigma d := Ne.symm h1
      have hd2_ne_d3 : M.sigma d ≠ M.sigma (M.sigma d) := fun hEq => by
        have := congrArg M.sigmaInv hEq
        rw [M.sigma_left_inv hd, M.sigma_left_inv hd2] at this
        exact hd1_ne_d2 this
      have hd3_ne_d1 : M.sigma (M.sigma d) ≠ d := h2
      by_cases hl1 : M.alpha d = M.sigma d
      · -- α(d₁) = d₂ ⇒ α(d₂) = d₁ ⇒ φ(d₂) = σ(α(d₂)) = σ(d₁) = d₂ (loop at d₂!)
        have hphi : M.phi (M.sigma d) = M.sigma d := by
          dsimp only [phi]
          rw [← hl1, M.alpha_invol hd]
          exact hl1.symm
        exact ⟨_, PlaneMapStep.deleteLoop M (M.sigma d) hd2 hphi⟩
      · by_cases hl2 : M.alpha d = M.sigma (M.sigma d)
        · -- α(d₁) = d₃ ⇒ φ(d₁) = σ(d₃) = d₁ (loop at d₁!)
          have hphi : M.phi d = d := by
            dsimp only [phi]; rw [hl2, h3]
          exact ⟨_, PlaneMapStep.deleteLoop M d hd hphi⟩
        · by_cases hl3 : M.alpha (M.sigma d) = M.sigma (M.sigma d)
          · -- α(d₂) = d₃ ⇒ α(d₃) = d₂ ⇒ φ(d₃) = σ(d₂) = d₃ (loop at d₃!)
            have hphi : M.phi (M.sigma (M.sigma d)) = M.sigma (M.sigma d) := by
              dsimp only [phi]
              rw [← hl3, M.alpha_invol hd2]
              exact hl3.symm
            exact ⟨_, PlaneMapStep.deleteLoop M (M.sigma (M.sigma d)) hd3 hphi⟩
          · -- No self-loops at this degree-3 vertex → IsSimpleDeg3 holds → Wye-Delta applies!
            have hno21 : M.alpha (M.sigma d) ≠ d := fun hEq => by
              have := congrArg M.alpha hEq
              rw [M.alpha_invol hd2] at this
              exact hl1 this.symm
            have hno31 : M.alpha (M.sigma (M.sigma d)) ≠ d := fun hEq => by
              have := congrArg M.alpha hEq
              rw [M.alpha_invol hd3] at this
              exact hl2 this.symm
            have hno32 : M.alpha (M.sigma (M.sigma d)) ≠ M.sigma d := fun hEq => by
              have := congrArg M.alpha hEq
              rw [M.alpha_invol hd3] at this
              exact hl3 this.symm
            have hdeg3 : M.IsSimpleDeg3 d :=
              { mem := hd
                d1_ne_d2 := hd1_ne_d2
                d2_ne_d3 := hd2_ne_d3
                d3_ne_d1 := hd3_ne_d1
                cycle3 := h3
                no_loop1 := ⟨hl1, hl2⟩
                no_loop2 := ⟨hno21, hl3⟩
                no_loop3 := ⟨hno31, hno32⟩ }
            exact ⟨_, PlaneMapStep.wyeDelta M d hdeg3⟩

/-- Dual of `step_of_small_sigma`: any dart `d ∈ M.darts` on a face of length `≤ 3` yields an
explicit `PlaneMapStep M M'`: len 1 → `deleteLoop`, len 2 → `deleteParallel`, len 3 →
`contractDeadEnd` (if bridge/dead-end) or `deltaWye`. -/
theorem step_of_small_phi (M : CombMap) {d : Nat} (hd : d ∈ M.darts)
    (hcyc : M.phi d = d ∨ M.phi (M.phi d) = d ∨ M.phi (M.phi (M.phi d)) = d) :
    ∃ M', PlaneMapStep M M' := by
  by_cases h1 : M.phi d = d
  · exact ⟨_, PlaneMapStep.deleteLoop M d hd h1⟩
  · by_cases h2 : M.phi (M.phi d) = d
    · exact ⟨_, PlaneMapStep.deleteParallel M d hd ⟨h1, h2⟩⟩
    · have h3 : M.phi (M.phi (M.phi d)) = d := by
        rcases hcyc with hc | hc | hc
        · exact absurd hc h1
        · exact absurd hc h2
        · exact hc
      have hd2 : M.phi d ∈ M.darts := M.phi_mem hd
      have hd3 : M.phi (M.phi d) ∈ M.darts := M.phi_mem hd2
      have hd1_ne_d2 : d ≠ M.phi d := Ne.symm h1
      have hd2_ne_d3 : M.phi d ≠ M.phi (M.phi d) := fun hEq => by
        have := congrArg M.phiInv hEq
        rw [M.phi_left_inv hd, M.phi_left_inv hd2] at this
        exact hd1_ne_d2 this
      have hd3_ne_d1 : M.phi (M.phi d) ≠ d := h2
      by_cases hl1 : M.alpha d = M.phi d
      · have hsig : M.sigma (M.phi d) = M.phi d := by
          calc M.sigma (M.phi d) = M.sigma (M.alpha d) := by rw [hl1]
            _ = M.phi d := rfl
        exact ⟨_, PlaneMapStep.contractDeadEnd M (M.phi d) hd2 hsig⟩
      · by_cases hl2 : M.alpha d = M.phi (M.phi d)
        · have hsig : M.sigma d = d := by
            have ha : M.alpha (M.phi (M.phi d)) = d := by
              rw [← hl2, M.alpha_invol hd]
            calc M.sigma d = M.sigma (M.alpha (M.phi (M.phi d))) := by rw [ha]
              _ = M.phi (M.phi (M.phi d)) := rfl
              _ = d := h3
          exact ⟨_, PlaneMapStep.contractDeadEnd M d hd hsig⟩
        · by_cases hl3 : M.alpha (M.phi d) = M.phi (M.phi d)
          · have hsig : M.sigma (M.phi (M.phi d)) = M.phi (M.phi d) := by
              calc M.sigma (M.phi (M.phi d)) = M.sigma (M.alpha (M.phi d)) := by rw [hl3]
                _ = M.phi (M.phi d) := rfl
            exact ⟨_, PlaneMapStep.contractDeadEnd M (M.phi (M.phi d)) hd3 hsig⟩
          · have hno21 : M.alpha (M.phi d) ≠ d := fun hEq => by
              have := congrArg M.alpha hEq
              rw [M.alpha_invol hd2] at this
              exact hl1 this.symm
            have hno31 : M.alpha (M.phi (M.phi d)) ≠ d := fun hEq => by
              have := congrArg M.alpha hEq
              rw [M.alpha_invol hd3] at this
              exact hl2 this.symm
            have hno32 : M.alpha (M.phi (M.phi d)) ≠ M.phi d := fun hEq => by
              have := congrArg M.alpha hEq
              rw [M.alpha_invol hd3] at this
              exact hl3 this.symm
            have hdeg3 : M.dual.IsSimpleDeg3 d :=
              { mem := hd
                d1_ne_d2 := hd1_ne_d2
                d2_ne_d3 := hd2_ne_d3
                d3_ne_d1 := hd3_ne_d1
                cycle3 := h3
                no_loop1 := ⟨hl1, hl2⟩
                no_loop2 := ⟨hno21, hl3⟩
                no_loop3 := ⟨hno31, hno32⟩ }
            exact ⟨_, PlaneMapStep.deltaWye M d hdeg3⟩

/-! ### 5. Universal Surface Progress & Frozen Classification Theorems for ALL `CombMap`s -/

/-- Helper: extract a `PlaneMapStep` whenever `M` has a vertex degree `≤ 3` or face length `≤ 3`. -/
theorem step_of_small_vertex_or_face (M : CombMap)
    (h : (∃ d ∈ M.vertexDegrees, d ≤ 3) ∨ (∃ l ∈ M.faceLengths, l ≤ 3)) :
    ∃ M', PlaneMapStep M M' := by
  rcases h with ⟨deg, hdeg, hle⟩ | ⟨len, hlen, hle⟩
  · rcases List.mem_map.mp hdeg with ⟨orb, horb, rfl⟩
    rcases orbitListAux_mem_ex M.darts.length M.sigma M.darts.length M.darts orb horb with
      ⟨d, hd, rfl⟩
    exact M.step_of_small_sigma hd
      (small_orbit_cycle M.darts M.sigma M.sigmaInv
        (fun h => M.sigma_mem h) (fun h => M.sigma_left_inv h) (Nat.le_refl _) hd hle)
  · rcases List.mem_map.mp hlen with ⟨orb, horb, rfl⟩
    rcases orbitListAux_mem_ex M.darts.length M.phi M.darts.length M.darts orb horb with
      ⟨d, hd, rfl⟩
    exact M.step_of_small_phi hd
      (small_orbit_cycle M.darts M.phi M.phiInv
        (fun h => M.phi_mem h) (fun h => M.phi_left_inv h) (Nat.le_refl _) hd hle)

/-- **Genus-0 Universal Non-Frozen Progress Theorem (Sphere / Plane Maps, $\chi = 2$)**:
EVERY connected combinatorial plane map `M : CombMap` (`M.IsConnectedPlaneMap`) admits an
explicit electrical reduction move `PlaneMapStep M M'` (loop, dead-end, parallel, series,
Wye-Delta, or Delta-Wye). **No plane map is ever YΔY-frozen!** -/
theorem isConnectedPlaneMap_has_step (M : CombMap) (hP : M.IsConnectedPlaneMap) :
    ∃ M', PlaneMapStep M M' := by
  have heuler : (M.numVertices : Int) - (M.numEdges : Int) + (M.numFaces : Int) = 2 := by
    have := hP.2; omega
  exact M.step_of_small_vertex_or_face
    (planeMap_has_small_vertex_or_face (M.toSurfaceProfile 2 heuler))

/-- **Projective-Plane Universal Non-Frozen Progress Theorem ($\mathbb{RP}^2$, $\chi = 1$)**:
EVERY combinatorial map on the projective plane (`V - E + F = 1`) admits an explicit
`PlaneMapStep M M'`. **Zero YΔY-frozen maps exist on $\mathbb{RP}^2$!** -/
theorem isRP2Map_has_step (M : CombMap)
    (hRP2 : (M.numVertices : Int) - (M.numEdges : Int) + (M.numFaces : Int) = 1) :
    ∃ M', PlaneMapStep M M' :=
  M.step_of_small_vertex_or_face
    (rp2_map_has_small_vertex_or_face (M.toSurfaceProfile 1 hRP2))

/-- **Torus & Klein-Bottle Universal Frozen Classification Theorem ($\chi = 0$)**:
If ANY combinatorial map `M : CombMap` on the torus ($\mathbb{T}^2$) or Klein bottle ($\mathbb{K}^2$,
`V - E + F = 0`) is YΔY-frozen (`∀ M', ¬ PlaneMapStep M M'`), then `M` MUST be a **4-regular
quadrangulation**: `E = 2V`, `F = V`, every vertex has degree `4`, and every face has length `4`! -/
theorem isTorusMap_frozen_4reg_quad (M : CombMap)
    (hTorus : (M.numVertices : Int) - (M.numEdges : Int) + (M.numFaces : Int) = 0)
    (hfrozen : ∀ M', ¬ PlaneMapStep M M') :
    M.numEdges = 2 * M.numVertices ∧
    M.numFaces = M.numVertices ∧
    (∀ d ∈ M.vertexDegrees, d = 4) ∧
    (∀ l ∈ M.faceLengths, l = 4) := by
  have hminV : ∀ d ∈ M.vertexDegrees, 4 ≤ d := by
    intro d hd
    apply Classical.byContradiction
    intro hlt
    have ⟨M', hstep⟩ := M.step_of_small_vertex_or_face (Or.inl ⟨d, hd, by omega⟩)
    exact hfrozen M' hstep
  have hminF : ∀ l ∈ M.faceLengths, 4 ≤ l := by
    intro l hl
    apply Classical.byContradiction
    intro hlt
    have ⟨M', hstep⟩ := M.step_of_small_vertex_or_face (Or.inr ⟨l, hl, by omega⟩)
    exact hfrozen M' hstep
  have h := torus_frozen_is_4reg_quadrangulation (M.toSurfaceProfile 0 hTorus) hminV hminF
  simpa [toSurfaceProfile, vertexDegrees_length, faceLengths_length] using h

end CombMap
end ReduceIt
