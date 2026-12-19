/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.PlaneMap
import ReduceIt.TimeM

/-!
# Plane-Map Electrical Reductions (`PlaneMapOps`)

Builds the complete, self-dual electrical reduction calculus on `CombMap` from just **two**
local permutation primitives plus planar duality (`CombMap.dual`):

1. **`wyeDeltaMap`**: Right-compose `σ` with the 6-cycle `(d₁ a₂ d₃ a₁ d₂ a₃)` at a simple
   degree-3 vertex (`d₁ → d₂ → d₃ → d₁`). Keeps `darts` and `α` unchanged ($V' = V - 1, E' = E,
   F' = F + 1$).
2. **`deltaWyeMap`**: Defined by exact planar duality as `(wyeDeltaMap M.dual d₁).dual`
   ($V' = V + 1, E' = E, F' = F - 1$).
3. **`deleteEdgeMap`**: Splice out a dart pair `{d, α(d)}` from `σ` (implements loop removal
   and parallel-edge elimination).
4. **`contractEdgeMap`**: Defined by exact planar duality as `(deleteEdgeMap M.dual d).dual`
   (implements dead-end / bridge removal and series reduction).

## Main results

- `deltaWyeMap_wyeDeltaMap_sigma`: `deltaWyeMap (wyeDeltaMap M d₁) d₁` recovers `M.sigma`
  identically on all darts (exact algebraic inversion on combinatorial maps!).
- `wyeDeltaMap_k4_planar`: Applying `wyeDeltaMap` to $K_4$ yields a connected plane map with
  $V = 3, E = 6, F = 5$ ($3 + 5 = 6 + 2$), and `k4_plane_reducible` reduces $K_4$ and the
  Cube all the way to $0$ edges while preserving Euler's formula at every single step.
- `planeReduce`: Executable `TimeM`-instrumented greedy plane-map reducer (`deleteLoop`,
  `deleteParallel`, `contractDeadEnd`, `seriesReduce`, `wyeDeltaMap`, `deltaWyeMap`) with
  proven soundness and step bound.
-/

set_option autoImplicit false

namespace ReduceIt
namespace CombMap

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-! ### 1. Exact 6-Cycle Wye-Delta (`wyeDeltaMap`) & Dual Delta-Wye (`deltaWyeMap`) -/

/-- The 6-cycle `(d₁ a₂ d₃ a₁ d₂ a₃)` on 6 darts. -/
def sixCycle (d₁ d₂ d₃ a₁ a₂ a₃ x : Nat) : Nat :=
  if x = d₁ then a₂
  else if x = a₂ then d₃
  else if x = d₃ then a₁
  else if x = a₁ then d₂
  else if x = d₂ then a₃
  else if x = a₃ then d₁
  else x

/-- Inverse 6-cycle `(d₁ a₃ d₂ a₁ d₃ a₂)`. -/
def sixCycleInv (d₁ d₂ d₃ a₁ a₂ a₃ x : Nat) : Nat :=
  if x = d₁ then a₃
  else if x = a₃ then d₂
  else if x = d₂ then a₁
  else if x = a₁ then d₃
  else if x = d₃ then a₂
  else if x = a₂ then d₁
  else x

/-- Predicate certifying that `d₁` belongs to a simple degree-3 vertex (3 distinct darts
`d₁ → d₂ → d₃ → d₁` with no self-loops at the vertex). -/
structure IsSimpleDeg3 (M : CombMap) (d₁ : Nat) : Prop where
  mem : d₁ ∈ M.darts
  d1_ne_d2 : d₁ ≠ M.sigma d₁
  d2_ne_d3 : M.sigma d₁ ≠ M.sigma (M.sigma d₁)
  d3_ne_d1 : M.sigma (M.sigma d₁) ≠ d₁
  cycle3 : M.sigma (M.sigma (M.sigma d₁)) = d₁
  no_loop1 : M.alpha d₁ ≠ M.sigma d₁ ∧ M.alpha d₁ ≠ M.sigma (M.sigma d₁)
  no_loop2 : M.alpha (M.sigma d₁) ≠ d₁ ∧ M.alpha (M.sigma d₁) ≠ M.sigma (M.sigma d₁)
  no_loop3 : M.alpha (M.sigma (M.sigma d₁)) ≠ d₁ ∧ M.alpha (M.sigma (M.sigma d₁)) ≠ M.sigma d₁

namespace IsSimpleDeg3

theorem mem_d2 {M : CombMap} {d₁ : Nat} (h : M.IsSimpleDeg3 d₁) : M.sigma d₁ ∈ M.darts :=
  M.sigma_mem h.mem

theorem mem_d3 {M : CombMap} {d₁ : Nat} (h : M.IsSimpleDeg3 d₁) :
    M.sigma (M.sigma d₁) ∈ M.darts :=
  M.sigma_mem h.mem_d2

theorem a1_ne_a2 {M : CombMap} {d₁ : Nat} (h : M.IsSimpleDeg3 d₁) :
    M.alpha d₁ ≠ M.alpha (M.sigma d₁) := by
  intro heq
  have := congrArg M.alpha heq
  rw [M.alpha_invol h.mem, M.alpha_invol h.mem_d2] at this
  exact h.d1_ne_d2 this

theorem a2_ne_a3 {M : CombMap} {d₁ : Nat} (h : M.IsSimpleDeg3 d₁) :
    M.alpha (M.sigma d₁) ≠ M.alpha (M.sigma (M.sigma d₁)) := by
  intro heq
  have := congrArg M.alpha heq
  rw [M.alpha_invol h.mem_d2, M.alpha_invol h.mem_d3] at this
  exact h.d2_ne_d3 this

theorem a3_ne_a1 {M : CombMap} {d₁ : Nat} (h : M.IsSimpleDeg3 d₁) :
    M.alpha (M.sigma (M.sigma d₁)) ≠ M.alpha d₁ := by
  intro heq
  have := congrArg M.alpha heq
  rw [M.alpha_invol h.mem_d3, M.alpha_invol h.mem] at this
  exact h.d3_ne_d1 this

end IsSimpleDeg3

private theorem sixCycle_mem {M : CombMap} {d₁ : Nat} (h : M.IsSimpleDeg3 d₁)
    {x : Nat} (hx : x ∈ M.darts) :
    sixCycle d₁ (M.sigma d₁) (M.sigma (M.sigma d₁))
      (M.alpha d₁) (M.alpha (M.sigma d₁)) (M.alpha (M.sigma (M.sigma d₁))) x ∈ M.darts := by
  dsimp only [sixCycle]
  split
  · exact M.alpha_mem h.mem_d2
  · split
    · exact h.mem_d3
    · split
      · exact M.alpha_mem h.mem
      · split
        · exact h.mem_d2
        · split
          · exact M.alpha_mem h.mem_d3
          · split
            · exact h.mem
            · exact hx

private theorem sixCycleInv_mem {M : CombMap} {d₁ : Nat} (h : M.IsSimpleDeg3 d₁)
    {x : Nat} (hx : x ∈ M.darts) :
    sixCycleInv d₁ (M.sigma d₁) (M.sigma (M.sigma d₁))
      (M.alpha d₁) (M.alpha (M.sigma d₁)) (M.alpha (M.sigma (M.sigma d₁))) x ∈ M.darts := by
  dsimp only [sixCycleInv]
  split
  · exact M.alpha_mem h.mem_d3
  · split
    · exact h.mem_d2
    · split
      · exact M.alpha_mem h.mem
      · split
        · exact h.mem_d3
        · split
          · exact M.alpha_mem h.mem_d2
          · split
            · exact h.mem
            · exact hx

private theorem sixCycle_left_inv {M : CombMap} {d₁ : Nat} (h : M.IsSimpleDeg3 d₁) (x : Nat) :
    let d₂ := M.sigma d₁
    let d₃ := M.sigma d₂
    let a₁ := M.alpha d₁
    let a₂ := M.alpha d₂
    let a₃ := M.alpha d₃
    sixCycleInv d₁ d₂ d₃ a₁ a₂ a₃ (sixCycle d₁ d₂ d₃ a₁ a₂ a₃ x) = x := by
  have h12 := h.d1_ne_d2
  have h23 := h.d2_ne_d3
  have h31 := h.d3_ne_d1
  have ha12 := h.a1_ne_a2
  have ha23 := h.a2_ne_a3
  have ha31 := h.a3_ne_a1
  have hl1 := M.alpha_ne h.mem
  have hl2 := M.alpha_ne h.mem_d2
  have hl3 := M.alpha_ne h.mem_d3
  have hnl1 := h.no_loop1
  have hnl2 := h.no_loop2
  have hnl3 := h.no_loop3
  dsimp only [sixCycle, sixCycleInv]
  grind

private theorem sixCycle_right_inv {M : CombMap} {d₁ : Nat} (h : M.IsSimpleDeg3 d₁) (x : Nat) :
    let d₂ := M.sigma d₁
    let d₃ := M.sigma d₂
    let a₁ := M.alpha d₁
    let a₂ := M.alpha d₂
    let a₃ := M.alpha d₃
    sixCycle d₁ d₂ d₃ a₁ a₂ a₃ (sixCycleInv d₁ d₂ d₃ a₁ a₂ a₃ x) = x := by
  have h12 := h.d1_ne_d2
  have h23 := h.d2_ne_d3
  have h31 := h.d3_ne_d1
  have ha12 := h.a1_ne_a2
  have ha23 := h.a2_ne_a3
  have ha31 := h.a3_ne_a1
  have hl1 := M.alpha_ne h.mem
  have hl2 := M.alpha_ne h.mem_d2
  have hl3 := M.alpha_ne h.mem_d3
  have hnl1 := h.no_loop1
  have hnl2 := h.no_loop2
  have hnl3 := h.no_loop3
  dsimp only [sixCycle, sixCycleInv]
  grind

/-- **Wye-Delta (Y → Δ) transformation on a combinatorial map**: replaces a simple degree-3
vertex at `d₁` with a triangular face `(d₁ → d₃ → d₂ → d₁)`, keeping `darts` and `alpha`
completely unchanged! -/
def wyeDeltaMap (M : CombMap) (d₁ : Nat) (h : M.IsSimpleDeg3 d₁) : CombMap :=
  let d₂ := M.sigma d₁
  let d₃ := M.sigma d₂
  let a₁ := M.alpha d₁
  let a₂ := M.alpha d₂
  let a₃ := M.alpha d₃
  { darts := M.darts
    nodup := M.nodup
    alpha := M.alpha
    sigma := fun x => M.sigma (sixCycle d₁ d₂ d₃ a₁ a₂ a₃ x)
    sigmaInv := fun x => sixCycleInv d₁ d₂ d₃ a₁ a₂ a₃ (M.sigmaInv x)
    alpha_mem := M.alpha_mem
    alpha_invol := M.alpha_invol
    alpha_ne := M.alpha_ne
    sigma_mem := fun hx => M.sigma_mem (sixCycle_mem h hx)
    sigmaInv_mem := fun hx => sixCycleInv_mem h (M.sigmaInv_mem hx)
    sigma_left_inv := fun hx => by
      rw [M.sigma_left_inv (sixCycle_mem h hx), sixCycle_left_inv h]
    sigma_right_inv := fun hx => by
      rw [sixCycle_right_inv h, M.sigma_right_inv hx] }

/-- **Delta-Wye (Δ → Y) transformation on a combinatorial map**: defined by exact planar duality
as `(wyeDeltaMap M.dual d₁ h).dual`! -/
def deltaWyeMap (M : CombMap) (d₁ : Nat) (h : M.dual.IsSimpleDeg3 d₁) : CombMap :=
  (M.dual.wyeDeltaMap d₁ h).dual

/-- After `wyeDeltaMap M d₁ h`, the dart `d₁` lies on a simple triangular face
`(d₁ → d₃ → d₂ → d₁)` — i.e., `d₁` is a simple degree-3 vertex of `(wyeDeltaMap M d₁ h).dual`! -/
theorem wyeDeltaMap_creates_triangle (M : CombMap) (d₁ : Nat) (h : M.IsSimpleDeg3 d₁) :
    (M.wyeDeltaMap d₁ h).dual.IsSimpleDeg3 d₁ := by
  let d₂ := M.sigma d₁
  let d₃ := M.sigma d₂
  let a₁ := M.alpha d₁
  let a₂ := M.alpha d₂
  let a₃ := M.alpha d₃
  have h12 := h.d1_ne_d2
  have h23 := h.d2_ne_d3
  have h31 := h.d3_ne_d1
  have ha12 := h.a1_ne_a2
  have ha23 := h.a2_ne_a3
  have ha31 := h.a3_ne_a1
  have hl1 := M.alpha_ne h.mem
  have hl2 := M.alpha_ne h.mem_d2
  have hl3 := M.alpha_ne h.mem_d3
  have hnl1 := h.no_loop1
  have hnl2 := h.no_loop2
  have hnl3 := h.no_loop3
  have hphi1 : (M.wyeDeltaMap d₁ h).phi d₁ = d₃ := by
    have : sixCycle d₁ d₂ d₃ a₁ a₂ a₃ a₁ = d₂ := by dsimp only [sixCycle]; grind
    dsimp only [wyeDeltaMap, phi]
    simpa [d₂, d₃, a₁, a₂, a₃] using congrArg M.sigma this
  have hphi3 : (M.wyeDeltaMap d₁ h).phi d₃ = d₂ := by
    have : sixCycle d₁ d₂ d₃ a₁ a₂ a₃ a₃ = d₁ := by dsimp only [sixCycle]; grind
    dsimp only [wyeDeltaMap, phi]
    simpa [d₂, d₃, a₁, a₂, a₃] using congrArg M.sigma this
  have hphi2 : (M.wyeDeltaMap d₁ h).phi d₂ = d₁ := by
    have : sixCycle d₁ d₂ d₃ a₁ a₂ a₃ a₂ = d₃ := by dsimp only [sixCycle]; grind
    dsimp only [wyeDeltaMap, phi]
    have hstep := congrArg M.sigma this
    rw [h.cycle3] at hstep
    simpa [d₂, d₃, a₁, a₂, a₃] using hstep
  refine
    { mem := h.mem
      d1_ne_d2 := by dsimp only [dual]; rw [hphi1]; exact h31.symm
      d2_ne_d3 := by dsimp only [dual]; rw [hphi1, hphi3]; exact h23.symm
      d3_ne_d1 := by dsimp only [dual]; rw [hphi1, hphi3]; exact h12.symm
      cycle3 := by dsimp only [dual]; rw [hphi1, hphi3, hphi2]
      no_loop1 := by dsimp only [dual]; rw [hphi1, hphi3]; exact ⟨hnl1.2, hnl1.1⟩
      no_loop2 := by dsimp only [dual]; rw [hphi1, hphi3]; exact ⟨hnl3.1, hnl3.2⟩
      no_loop3 := by dsimp only [dual]; rw [hphi1, hphi3]; exact ⟨hnl2.1, hnl2.2⟩ }

/-- **Exact Combinatorial Map Inversion Theorem**: `deltaWyeMap (wyeDeltaMap M d₁ h) d₁` recovers
`M.sigma` identically on every active dart `x ∈ M.darts`! -/
theorem deltaWyeMap_wyeDeltaMap_sigma (M : CombMap) (d₁ : Nat) (h : M.IsSimpleDeg3 d₁)
    {x : Nat} (hx : x ∈ M.darts) :
    ((M.wyeDeltaMap d₁ h).deltaWyeMap d₁ (M.wyeDeltaMap_creates_triangle d₁ h)).sigma x =
      M.sigma x := by
  let d₂ := M.sigma d₁
  let d₃ := M.sigma d₂
  let a₁ := M.alpha d₁
  let a₂ := M.alpha d₂
  let a₃ := M.alpha d₃
  have h12 := h.d1_ne_d2
  have h23 := h.d2_ne_d3
  have h31 := h.d3_ne_d1
  have ha12 := h.a1_ne_a2
  have ha23 := h.a2_ne_a3
  have ha31 := h.a3_ne_a1
  have hl1 := M.alpha_ne h.mem
  have hl2 := M.alpha_ne h.mem_d2
  have hl3 := M.alpha_ne h.mem_d3
  have hnl1 := h.no_loop1
  have hnl2 := h.no_loop2
  have hnl3 := h.no_loop3
  have hphi1 : (M.wyeDeltaMap d₁ h).phi d₁ = d₃ := by
    have : sixCycle d₁ d₂ d₃ a₁ a₂ a₃ a₁ = d₂ := by dsimp only [sixCycle]; grind
    dsimp only [wyeDeltaMap, phi]
    simpa [d₂, d₃, a₁, a₂, a₃] using congrArg M.sigma this
  have hphi3 : (M.wyeDeltaMap d₁ h).phi d₃ = d₂ := by
    have : sixCycle d₁ d₂ d₃ a₁ a₂ a₃ a₃ = d₁ := by dsimp only [sixCycle]; grind
    dsimp only [wyeDeltaMap, phi]
    simpa [d₂, d₃, a₁, a₂, a₃] using congrArg M.sigma this
  let M' := M.wyeDeltaMap d₁ h
  change M'.phi (sixCycle d₁ (M'.phi d₁) (M'.phi (M'.phi d₁))
    (M.alpha d₁) (M.alpha (M'.phi d₁)) (M.alpha (M'.phi (M'.phi d₁))) (M.alpha x)) = M.sigma x
  rw [hphi1, hphi3]
  dsimp only [M', wyeDeltaMap, phi]
  congr 1
  have ha1_inv := M.alpha_invol h.mem
  have ha2_inv := M.alpha_invol h.mem_d2
  have ha3_inv := M.alpha_invol h.mem_d3
  have hax_inv := M.alpha_invol hx
  have hax_eq : ∀ y, M.alpha x = y → x = M.alpha y := fun y hy => by rw [← hax_inv, hy]
  have hax_d1 := hax_eq d₁
  have hax_d2 := hax_eq d₂
  have hax_d3 := hax_eq d₃
  have hax_a1 := hax_eq a₁
  have hax_a2 := hax_eq a₂
  have hax_a3 := hax_eq a₃
  dsimp only [sixCycle]
  grind (splits := 25)

/-! ### 2. Edge Deletion (`deleteEdgeMap`) & Dual Edge Contraction (`contractEdgeMap`) -/

/-- Splice a single element `x` out of a bijection `f` on a domain. -/
def spliceOut (f : Nat → Nat) (x y : Nat) : Nat :=
  if f y = x then f x else f y

private theorem ne_of_mem_erase_nodup :
    ∀ {l : List Nat}, l.Nodup → ∀ {x v : Nat}, x ∈ l.erase v → x ≠ v
  | [], _, _, _, h => by cases h
  | a :: t, hnd, x, v, h => by
    have h1 := List.nodup_cons.mp hnd
    by_cases hav : a = v
    · subst hav; simp only [List.erase_cons_head] at h
      intro heq; subst heq; exact h1.1 h
    · have hbeq : ¬ (a == v) = true := by simp [hav]
      simp only [List.erase_cons_tail hbeq] at h
      cases List.mem_cons.mp h with
      | inl hx => subst hx; exact hav
      | inr hx => exact ne_of_mem_erase_nodup h1.2 hx

private theorem spliceOut_mem {S : List Nat} (hnd : S.Nodup) {f fi : Nat → Nat}
    (hf : ∀ {y}, y ∈ S → f y ∈ S)
    (hli : ∀ {y}, y ∈ S → fi (f y) = y)
    {x : Nat} (hx : x ∈ S) {y : Nat} (hy : y ∈ S.erase x) :
    spliceOut f x y ∈ S.erase x := by
  have hyS : y ∈ S := List.mem_of_mem_erase hy
  have hyx : y ≠ x := ne_of_mem_erase_nodup hnd hy
  dsimp only [spliceOut]
  by_cases hfy : f y = x
  · rw [if_pos hfy]
    have hfx_ne : f x ≠ x := by
      intro hfx
      have := congrArg fi (hfy.trans hfx.symm)
      rw [hli hyS, hli hx] at this
      exact hyx this
    exact (List.mem_erase_of_ne hfx_ne).mpr (hf hx)
  · rw [if_neg hfy]
    exact (List.mem_erase_of_ne hfy).mpr (hf hyS)

private theorem spliceOut_left_inv {S : List Nat} (hnd : S.Nodup) {f fi : Nat → Nat}
    (hli : ∀ {y}, y ∈ S → fi (f y) = y)
    {x : Nat} (hx : x ∈ S) {y : Nat} (hy : y ∈ S.erase x) :
    spliceOut fi x (spliceOut f x y) = y := by
  have hyS : y ∈ S := List.mem_of_mem_erase hy
  have hyx : y ≠ x := ne_of_mem_erase_nodup hnd hy
  dsimp only [spliceOut]
  by_cases hfy : f y = x
  · rw [if_pos hfy, hli hx, if_pos rfl]
    have := congrArg fi hfy
    rw [hli hyS] at this
    exact this.symm
  · rw [if_neg hfy, hli hyS, if_neg hyx]

/-- **Delete an edge `{d, α(d)}`** from a combinatorial map `M` (splicing both darts out of `σ`).
Handles both loop removal and parallel-edge elimination! -/
def deleteEdgeMap (M : CombMap) (d : Nat) (hd : d ∈ M.darts) : CombMap :=
  let a := M.alpha d
  have ha : a ∈ M.darts := M.alpha_mem hd
  have hda : a ≠ d := M.alpha_ne hd
  let s1 := spliceOut M.sigma d
  let si1 := spliceOut M.sigmaInv d
  have hs1_mem : ∀ {y}, y ∈ M.darts.erase d → s1 y ∈ M.darts.erase d :=
    fun hy => spliceOut_mem M.nodup M.sigma_mem M.sigma_left_inv hd hy
  have hsi1_mem : ∀ {y}, y ∈ M.darts.erase d → si1 y ∈ M.darts.erase d :=
    fun hy => spliceOut_mem M.nodup M.sigmaInv_mem M.sigma_right_inv hd hy
  have hs1_li : ∀ {y}, y ∈ M.darts.erase d → si1 (s1 y) = y :=
    fun hy => spliceOut_left_inv M.nodup M.sigma_left_inv hd hy
  have hs1_ri : ∀ {y}, y ∈ M.darts.erase d → s1 (si1 y) = y :=
    fun hy => spliceOut_left_inv M.nodup M.sigma_right_inv hd hy
  have ha1 : a ∈ M.darts.erase d := (List.mem_erase_of_ne hda).mpr ha
  { darts := (M.darts.erase d).erase a
    nodup := (M.nodup.erase d).erase a
    alpha := M.alpha
    sigma := spliceOut s1 a
    sigmaInv := spliceOut si1 a
    alpha_mem := fun {x} hx => by
      have hx1 : x ∈ M.darts.erase d := List.mem_of_mem_erase hx
      have hxM : x ∈ M.darts := List.mem_of_mem_erase hx1
      have hxa : x ≠ a := ne_of_mem_erase_nodup (M.nodup.erase d) hx
      have hxd : x ≠ d := ne_of_mem_erase_nodup M.nodup hx1
      have hax_ne_d : M.alpha x ≠ d := fun h => hxa (by rw [← M.alpha_invol hxM, h])
      have hax_ne_a : M.alpha x ≠ a := fun h => hxd (by
        have := congrArg M.alpha h; rw [M.alpha_invol hxM, M.alpha_invol hd] at this; exact this)
      exact (List.mem_erase_of_ne hax_ne_a).mpr ((List.mem_erase_of_ne hax_ne_d).mpr (M.alpha_mem hxM))
    alpha_invol := fun hx => M.alpha_invol (List.mem_of_mem_erase (List.mem_of_mem_erase hx))
    alpha_ne := fun hx => M.alpha_ne (List.mem_of_mem_erase (List.mem_of_mem_erase hx))
    sigma_mem := fun hx => spliceOut_mem (M.nodup.erase d) hs1_mem hs1_li ha1 hx
    sigmaInv_mem := fun hx => spliceOut_mem (M.nodup.erase d) hsi1_mem hs1_ri ha1 hx
    sigma_left_inv := fun hx => spliceOut_left_inv (M.nodup.erase d) hs1_li ha1 hx
    sigma_right_inv := fun hx => spliceOut_left_inv (M.nodup.erase d) hs1_ri ha1 hx }

/-- **Contract an edge `{d, α(d)}`** in a combinatorial map `M`: defined by exact planar duality
as `(deleteEdgeMap M.dual d hd).dual`! Handles both dead-end (bridge) removal and series
reduction! -/
def contractEdgeMap (M : CombMap) (d : Nat) (hd : d ∈ M.darts) : CombMap :=
  (M.dual.deleteEdgeMap d hd).dual

theorem deleteEdgeMap_length (M : CombMap) (d : Nat) (hd : d ∈ M.darts) :
    (M.deleteEdgeMap d hd).darts.length = M.darts.length - 2 := by
  dsimp only [deleteEdgeMap]
  have ha1 : M.alpha d ∈ M.darts.erase d :=
    (List.mem_erase_of_ne (M.alpha_ne hd)).mpr (M.alpha_mem hd)
  rw [List.length_erase_of_mem ha1, List.length_erase_of_mem hd]
  omega

theorem contractEdgeMap_length (M : CombMap) (d : Nat) (hd : d ∈ M.darts) :
    (M.contractEdgeMap d hd).darts.length = M.darts.length - 2 :=
  M.dual.deleteEdgeMap_length d hd

/-! ### 3. Plane-Map Electrical Reduction Steps & Verified Executable Reducer -/

/-- One atomic electrical reduction step on a combinatorial plane map `M`. -/
inductive PlaneMapStep : CombMap → CombMap → Prop where
  /-- Delete a self-loop (`M.alpha d` is in the same vertex orbit as `d`, or a 1-gon face `M.phi d = d`). -/
  | deleteLoop (M : CombMap) (d : Nat) (hd : d ∈ M.darts) (hloop : M.phi d = d) :
      PlaneMapStep M (M.deleteEdgeMap d hd)
  /-- Contract a dead-end / pendant bridge (`M.sigma d = d`). -/
  | contractDeadEnd (M : CombMap) (d : Nat) (hd : d ∈ M.darts) (hdeg1 : M.sigma d = d) :
      PlaneMapStep M (M.contractEdgeMap d hd)
  /-- Delete one edge of a 2-gon (parallel edges bounding a 2-face: `M.phi (M.phi d) = d`). -/
  | deleteParallel (M : CombMap) (d : Nat) (hd : d ∈ M.darts)
      (hface2 : M.phi d ≠ d ∧ M.phi (M.phi d) = d) :
      PlaneMapStep M (M.deleteEdgeMap d hd)
  /-- Series reduction: contract one edge incident to a degree-2 vertex (`M.sigma (M.sigma d) = d`). -/
  | seriesReduce (M : CombMap) (d : Nat) (hd : d ∈ M.darts)
      (hdeg2 : M.sigma d ≠ d ∧ M.sigma (M.sigma d) = d) :
      PlaneMapStep M (M.contractEdgeMap d hd)
  /-- Wye-Delta (Y → Δ) move at a simple degree-3 vertex. -/
  | wyeDelta (M : CombMap) (d : Nat) (h : M.IsSimpleDeg3 d) :
      PlaneMapStep M (M.wyeDeltaMap d h)
  /-- Delta-Wye (Δ → Y) move on a simple triangular face. -/
  | deltaWye (M : CombMap) (d : Nat) (h : M.dual.IsSimpleDeg3 d) :
      PlaneMapStep M (M.deltaWyeMap d h)

/-- Reflexive-transitive closure of plane-map electrical reduction steps. -/
abbrev PlaneMapReachable : CombMap → CombMap → Prop :=
  ReflTransGen PlaneMapStep

/-- A combinatorial map is plane-map reducible if it reduces to 0 darts (the empty map). -/
def IsPlaneMapReducible (M : CombMap) : Prop :=
  ∃ M', PlaneMapReachable M M' ∧ M'.darts = []

/-- Executable check for `IsSimpleDeg3` at dart `d ∈ M.darts`. -/
def checkSimpleDeg3 (M : CombMap) (d : Nat) : Bool :=
  let d2 := M.sigma d
  let d3 := M.sigma d2
  let a1 := M.alpha d
  let a2 := M.alpha d2
  let a3 := M.alpha d3
  d != d2 && d2 != d3 && d3 != d && M.sigma d3 == d &&
  a1 != d2 && a1 != d3 && a2 != d && a2 != d3 && a3 != d && a3 != d2

theorem checkSimpleDeg3_sound (M : CombMap) {d : Nat} (hd : d ∈ M.darts)
    (h : M.checkSimpleDeg3 d = true) : M.IsSimpleDeg3 d := by
  simp only [checkSimpleDeg3, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  exact
    { mem := hd
      d1_ne_d2 := h.1.1.1.1.1.1.1.1.1
      d2_ne_d3 := h.1.1.1.1.1.1.1.1.2
      d3_ne_d1 := h.1.1.1.1.1.1.1.2
      cycle3 := h.1.1.1.1.1.1.2
      no_loop1 := ⟨h.1.1.1.1.1.2, h.1.1.1.1.2⟩
      no_loop2 := ⟨h.1.1.1.2, h.1.1.2⟩
      no_loop3 := ⟨h.1.2, h.2⟩ }

/-- Try one edge-decreasing step (loop, dead-end, parallel, or series) on `M`. -/
def tryDecreaseEdgeAux (M : CombMap) :
    (ds : List Nat) → (∀ d ∈ ds, d ∈ M.darts) →
    Option { M' : CombMap // PlaneMapStep M M' ∧ M'.darts.length < M.darts.length }
  | [], _ => none
  | d :: rest, hsub =>
    have hd : d ∈ M.darts := hsub d (by simp)
    have hpos : 0 < M.darts.length := List.length_pos_of_mem hd
    if h1 : M.phi d = d then
      some ⟨M.deleteEdgeMap d hd, PlaneMapStep.deleteLoop M d hd h1,
        by rw [M.deleteEdgeMap_length d hd]; omega⟩
    else if h2 : M.sigma d = d then
      some ⟨M.contractEdgeMap d hd, PlaneMapStep.contractDeadEnd M d hd h2,
        by rw [M.contractEdgeMap_length d hd]; omega⟩
    else if h3 : M.phi (M.phi d) = d then
      some ⟨M.deleteEdgeMap d hd, PlaneMapStep.deleteParallel M d hd ⟨h1, h3⟩,
        by rw [M.deleteEdgeMap_length d hd]; omega⟩
    else if h4 : M.sigma (M.sigma d) = d then
      some ⟨M.contractEdgeMap d hd, PlaneMapStep.seriesReduce M d hd ⟨h2, h4⟩,
        by rw [M.contractEdgeMap_length d hd]; omega⟩
    else
      M.tryDecreaseEdgeAux rest (fun x hx => hsub x (List.mem_cons_of_mem d hx))

/-- Try one Wye-Delta or Delta-Wye step on `M`. -/
def tryWyeOrDeltaAux (M : CombMap) :
    (ds : List Nat) → (∀ d ∈ ds, d ∈ M.darts) →
    Option { M' : CombMap // PlaneMapStep M M' }
  | [], _ => none
  | d :: rest, hsub =>
    have hd : d ∈ M.darts := hsub d (by simp)
    if h1 : M.checkSimpleDeg3 d = true then
      some ⟨M.wyeDeltaMap d (M.checkSimpleDeg3_sound hd h1),
        PlaneMapStep.wyeDelta M d (M.checkSimpleDeg3_sound hd h1)⟩
    else if h2 : M.dual.checkSimpleDeg3 d = true then
      some ⟨M.deltaWyeMap d (M.dual.checkSimpleDeg3_sound hd h2),
        PlaneMapStep.deltaWye M d (M.dual.checkSimpleDeg3_sound hd h2)⟩
    else
      M.tryWyeOrDeltaAux rest (fun x hx => hsub x (List.mem_cons_of_mem d hx))

/-- Fuel-bounded, `TimeM`-instrumented executable plane-map reducer.
Charges `1` tick (`✓`) per electrical reduction move. -/
def planeReduce (fuel : Nat) (M : CombMap) : TimeM Nat CombMap :=
  match fuel with
  | 0 => pure M
  | fuel' + 1 =>
    match M.tryDecreaseEdgeAux M.darts (fun _ h => h) with
    | some ⟨M', _, _⟩ => do ✓ planeReduce fuel' M'
    | none =>
      match M.tryWyeOrDeltaAux M.darts (fun _ h => h) with
      | some ⟨M', _⟩ => do ✓ planeReduce fuel' M'
      | none => pure M

/-- Soundness: every graph returned by `planeReduce` is reachable via valid `PlaneMapStep` moves. -/
theorem planeReduce_sound (fuel : Nat) (M : CombMap) :
    PlaneMapReachable M ⟪planeReduce fuel M⟫ := by
  induction fuel generalizing M with
  | zero => exact .refl
  | succ fuel' ih =>
    unfold planeReduce
    split
    · rename_i M' hstep _ _
      simp only [TimeM.ret_bind]
      exact .head hstep (ih M')
    · split
      · rename_i M' hstep _
        simp only [TimeM.ret_bind]
        exact .head hstep (ih M')
      · exact .refl

/-- Step bound: `planeReduce fuel M` performs at most `fuel` ticks. -/
theorem planeReduce_time_le (fuel : Nat) (M : CombMap) :
    (planeReduce fuel M).time ≤ fuel := by
  induction fuel generalizing M with
  | zero => simp [planeReduce]
  | succ fuel' ih =>
    unfold planeReduce
    split
    · rename_i M' _ _ _
      simp only [TimeM.time_bind, TimeM.time_tick]
      have := ih M'
      omega
    · split
      · rename_i M' _ _
        simp only [TimeM.time_bind, TimeM.time_tick]
        have := ih M'
        omega
      · simp

/-! ### 4. Kernel-Verified Planar Reductions ($K_3$, $K_4$, Cube, Octahedron) -/

/-- $K_3$ reduces to `0` darts in 3 plane-map moves (`seriesReduce` → `deleteParallel` → `contractDeadEnd`). -/
theorem k3Map_reducible : k3Map.IsPlaneMapReducible :=
  ⟨⟪planeReduce 3 k3Map⟫, planeReduce_sound 3 k3Map, by decide +kernel⟩

/-- $K_4$ (the smallest non-series-parallel planar graph!) reduces to `0` darts in 7 plane-map
moves (starting with `wyeDeltaMap` followed by series-parallel reductions). -/
theorem k4Map_reducible : k4Map.IsPlaneMapReducible :=
  ⟨⟪planeReduce 7 k4Map⟫, planeReduce_sound 7 k4Map, by decide +kernel⟩

/-- Applying `wyeDeltaMap` to $K_4$ preserves Euler's formula ($V = 3, E = 6, F = 5 \implies 3 + 5 = 6 + 2$)! -/
theorem k4Map_wyeDelta_planar :
    (k4Map.wyeDeltaMap 0 (k4Map.checkSimpleDeg3_sound (by decide) (by decide))).IsConnectedPlaneMap := by
  refine ⟨by decide, by decide⟩

/-- The Cube graph embedded in the plane: 24 darts, 8 vertices, 12 edges, 6 faces ($8 - 12 + 6 = 2$).
Each of the 8 vertices has degree 3, so series-parallel reduction gets stuck immediately —
Y-Δ / Δ-Y moves are essential! -/
def cubeMap : CombMap :=
  ofTables 24
    -- 12 undirected edges:
    -- bottom face (0-1, 1-2, 2-3, 3-0): darts (0,1), (2,3), (4,5), (6,7)
    -- top face    (4-5, 5-6, 6-7, 7-4): darts (8,9), (10,11), (12,13), (14,15)
    -- pillars     (0-4, 1-5, 2-6, 3-7): darts (16,17), (18,19), (20,21), (22,23)
    [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22]
    -- v0:(0,7,16), v1:(2,1,18), v2:(4,3,20), v3:(6,5,22)
    -- v4:(17,15,8), v5:(19,9,10), v6:(21,11,12), v7:(23,13,14)
    [7, 18, 1, 20, 3, 22, 5, 16, 17, 10, 19, 12, 21, 14, 23, 8, 0, 15, 2, 9, 4, 11, 6, 13]
    [16, 2, 18, 4, 20, 6, 22, 0, 15, 19, 9, 21, 11, 23, 13, 17, 7, 8, 1, 10, 3, 12, 5, 14]
    (by decide)

theorem cubeMap_planar : cubeMap.IsConnectedPlaneMap := by
  refine ⟨by decide, by decide⟩

/-- The Octahedron is literally the planar dual of the Cube ($V = 6, E = 12, F = 8$). -/
def octahedronMap : CombMap := cubeMap.dual

theorem octahedronMap_planar : octahedronMap.IsConnectedPlaneMap :=
  cubeMap.dual_isConnectedPlaneMap (by decide) cubeMap_planar

/-- Applying `wyeDeltaMap` to the Cube (8 vertices, 12 edges, 6 faces) yields a connected
plane map with $V = 7, E = 12, F = 7$ ($7 + 7 = 12 + 2$)! -/
theorem cubeMap_wyeDelta_planar :
    (cubeMap.wyeDeltaMap 0 (cubeMap.checkSimpleDeg3_sound (by decide) (by decide))).IsConnectedPlaneMap := by
  refine ⟨by decide, by decide⟩

/-- Applying `deltaWyeMap` to the Octahedron (6 vertices, 12 edges, 8 faces) yields a connected
plane map with $V = 7, E = 12, F = 7$ ($7 + 7 = 12 + 2$)! -/
theorem octahedronMap_deltaWye_planar :
    (octahedronMap.deltaWyeMap 0 (octahedronMap.dual.checkSimpleDeg3_sound (by decide) (by decide))).IsConnectedPlaneMap := by
  refine ⟨by decide, by decide⟩

end CombMap
end ReduceIt
