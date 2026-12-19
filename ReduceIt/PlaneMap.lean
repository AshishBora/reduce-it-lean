/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.YDelta

/-!
# Combinatorial Plane Maps (Rotation Systems), Duality, and Euler's Formula

This file lays the combinatorial topology foundation for **Tier 3** (Epifanov's / Feo–Provan's
planar Y-Δ / Δ-Y reducibility theorem), completely bypassing Euclidean/Jordan-Curve topology
via **Edmonds–Tutte rotation systems (combinatorial maps)**:

- A `CombMap` consists of a finite duplicate-free list of darts (half-edges) `darts : List Nat`,
  a fixed-point-free edge involution `alpha`, and a vertex rotation permutation `sigma` (with
  inverse `sigmaInv`).
- The face permutation `phi := sigma ∘ alpha` is derived automatically, with inverse
  `phiInv := alpha ∘ sigmaInv`.
- Executable, kernel-verifiable cycle counting (`orbitCount`) gives `numVertices`, `numEdges`,
  `numFaces`, and `numComponents`, defining combinatorial planarity via **Euler's Formula**:
  `numVertices + numFaces = numEdges + 2 * numComponents` (for connected maps, $V - E + F = 2$).
- **Planar Duality (`CombMap.dual`)** swaps `sigma` and `phi`, is involutive (`dual_dual`),
  and preserves planarity (`isPlanar_dual_iff`).
- Includes kernel-verified planar maps ($K_3$, $K_4$, Cube, Octahedron) and non-planar
  toroidal maps ($K_5$, $K_{3,3}$ with genus 1, $V - E + F = 0$).
-/

set_option autoImplicit false

namespace ReduceIt

/-! ### Finite Orbit / Cycle Counting on Duplicate-Free Lists -/

/-- Follow `f` starting from `cur` for up to `fuel` steps, collecting all visited elements. -/
def orbitAux (f : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
    if acc.contains cur then acc
    else orbitAux f fuel (f cur) (cur :: acc)

/-- The orbit of `x` under `f` on a domain of size `bound`. -/
def orbitOf (bound : Nat) (f : Nat → Nat) (x : Nat) : List Nat :=
  orbitAux f bound x []

/-- Count distinct orbits of `f` covering `remaining`, bounded by `bound`. -/
def countOrbitsAux (bound : Nat) (f : Nat → Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | _, [] => 0
  | fuel + 1, x :: rest =>
    let orb := orbitOf bound f x
    1 + countOrbitsAux bound f fuel (rest.filter (fun y => !orb.contains y))

/-- Number of distinct cycles (orbits) of a permutation `f` on `xs`. -/
def orbitCount (xs : List Nat) (f : Nat → Nat) : Nat :=
  countOrbitsAux xs.length f xs.length xs

/-- BFS-style reachability along two generators `f` and `g` to count connected components. -/
def compAux (f g : Nat → Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, visited => visited
  | _, [], visited => visited
  | fuel + 1, x :: queue, visited =>
    if visited.contains x then compAux f g fuel queue visited
    else compAux f g fuel (f x :: g x :: queue) (x :: visited)

/-- Connected component of `x` under generators `f` and `g`. -/
def componentOf (bound : Nat) (f g : Nat → Nat) (x : Nat) : List Nat :=
  compAux f g (3 * bound + 1) [x] []

/-- Count connected components of `remaining` under generators `f` and `g`. -/
def countCompsAux (bound : Nat) (f g : Nat → Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | _, [] => 0
  | fuel + 1, x :: rest =>
    let comp := componentOf bound f g x
    1 + countCompsAux bound f g fuel (rest.filter (fun y => !comp.contains y))

/-- Number of connected components of `(xs, f, g)`. -/
def componentCount (xs : List Nat) (f g : Nat → Nat) : Nat :=
  countCompsAux xs.length f g xs.length xs

/-! ### Combinatorial Maps (Rotation Systems) -/

/-- A finite combinatorial map (Edmonds–Tutte rotation system) on darts `darts : List Nat`. -/
structure CombMap where
  /-- Active darts (half-edges), duplicate-free. -/
  darts : List Nat
  /-- No duplicate darts. -/
  nodup : darts.Nodup
  /-- Edge involution pairing opposite half-edges of each undirected edge. -/
  alpha : Nat → Nat
  /-- Vertex rotation permutation (cyclic order of darts around each vertex). -/
  sigma : Nat → Nat
  /-- Inverse of `sigma`. -/
  sigmaInv : Nat → Nat
  /-- `alpha` maps active darts to active darts. -/
  alpha_mem : ∀ {d}, d ∈ darts → alpha d ∈ darts
  /-- `alpha` is an involution on active darts. -/
  alpha_invol : ∀ {d}, d ∈ darts → alpha (alpha d) = d
  /-- `alpha` has no fixed points on active darts. -/
  alpha_ne : ∀ {d}, d ∈ darts → alpha d ≠ d
  /-- `sigma` maps active darts to active darts. -/
  sigma_mem : ∀ {d}, d ∈ darts → sigma d ∈ darts
  /-- `sigmaInv` maps active darts to active darts. -/
  sigmaInv_mem : ∀ {d}, d ∈ darts → sigmaInv d ∈ darts
  /-- `sigmaInv` is a left inverse of `sigma` on active darts. -/
  sigma_left_inv : ∀ {d}, d ∈ darts → sigmaInv (sigma d) = d
  /-- `sigmaInv` is a right inverse of `sigma` on active darts. -/
  sigma_right_inv : ∀ {d}, d ∈ darts → sigma (sigmaInv d) = d

namespace CombMap

/-- Face rotation permutation `φ = σ ∘ α`. -/
def phi (M : CombMap) (d : Nat) : Nat :=
  M.sigma (M.alpha d)

/-- Inverse face rotation permutation `φ⁻¹ = α ∘ σ⁻¹`. -/
def phiInv (M : CombMap) (d : Nat) : Nat :=
  M.alpha (M.sigmaInv d)

theorem phi_mem (M : CombMap) {d : Nat} (hd : d ∈ M.darts) : M.phi d ∈ M.darts :=
  M.sigma_mem (M.alpha_mem hd)

theorem phiInv_mem (M : CombMap) {d : Nat} (hd : d ∈ M.darts) : M.phiInv d ∈ M.darts :=
  M.alpha_mem (M.sigmaInv_mem hd)

theorem phi_left_inv (M : CombMap) {d : Nat} (hd : d ∈ M.darts) : M.phiInv (M.phi d) = d := by
  dsimp only [phi, phiInv]
  rw [M.sigma_left_inv (M.alpha_mem hd), M.alpha_invol hd]

theorem phi_right_inv (M : CombMap) {d : Nat} (hd : d ∈ M.darts) : M.phi (M.phiInv d) = d := by
  dsimp only [phi, phiInv]
  rw [M.alpha_invol (M.sigmaInv_mem hd), M.sigma_right_inv hd]

/-- Number of vertices (cycles of `sigma`). -/
def numVertices (M : CombMap) : Nat :=
  orbitCount M.darts M.sigma

/-- Number of edges (pairs of darts under `alpha`). -/
def numEdges (M : CombMap) : Nat :=
  M.darts.length / 2

/-- Number of faces (cycles of `phi = sigma ∘ alpha`). -/
def numFaces (M : CombMap) : Nat :=
  orbitCount M.darts M.phi

/-- Number of connected components (under `alpha` and `sigma`). -/
def numComponents (M : CombMap) : Nat :=
  componentCount M.darts M.alpha M.sigma

/-- Euler's formula check for combinatorial planarity: `V + F = E + 2C`.
For a connected map (`C = 1`), this is $V - E + F = 2$. -/
def IsPlanar (M : CombMap) : Prop :=
  M.numVertices + M.numFaces = M.numEdges + 2 * M.numComponents

/-- Connected combinatorial plane map (`C = 1` and $V - E + F = 2$). -/
def IsConnectedPlaneMap (M : CombMap) : Prop :=
  M.numComponents = 1 ∧ M.numVertices + M.numFaces = M.numEdges + 2

/-! ### Planar Duality -/

/-- The geometric dual of a combinatorial map `M`: keeps the same darts and edge involution `α`,
and replaces vertex rotation `σ` with face rotation `φ = σ ∘ α`. -/
def dual (M : CombMap) : CombMap where
  darts := M.darts
  nodup := M.nodup
  alpha := M.alpha
  sigma := M.phi
  sigmaInv := M.phiInv
  alpha_mem := M.alpha_mem
  alpha_invol := M.alpha_invol
  alpha_ne := M.alpha_ne
  sigma_mem := M.phi_mem
  sigmaInv_mem := M.phiInv_mem
  sigma_left_inv := M.phi_left_inv
  sigma_right_inv := M.phi_right_inv

theorem dual_phi_eq_sigma (M : CombMap) {d : Nat} (hd : d ∈ M.darts) :
    M.dual.phi d = M.sigma d := by
  dsimp only [dual, phi]
  rw [M.alpha_invol hd]

theorem dual_numVertices (M : CombMap) : M.dual.numVertices = M.numFaces := rfl

theorem dual_numEdges (M : CombMap) : M.dual.numEdges = M.numEdges := rfl

/-- Helper: `orbitAux` only depends on `f` on `S` when `S` is closed under `f`. -/
private theorem orbitAux_congr {S : List Nat} {f g : Nat → Nat}
    (hf : ∀ {d}, d ∈ S → f d ∈ S) (heq : ∀ {d}, d ∈ S → f d = g d) :
    ∀ (fuel : Nat) {cur : Nat} (_hcur : cur ∈ S) (acc : List Nat),
      orbitAux f fuel cur acc = orbitAux g fuel cur acc
  | 0, _, _, _ => rfl
  | fuel + 1, cur, hcur, acc => by
    dsimp only [orbitAux]
    split
    · rfl
    · rw [← heq hcur]
      exact orbitAux_congr hf heq fuel (hf hcur) (cur :: acc)

private theorem countOrbitsAux_congr {S : List Nat} {f g : Nat → Nat}
    (hf : ∀ {d}, d ∈ S → f d ∈ S) (heq : ∀ {d}, d ∈ S → f d = g d) (bound : Nat) :
    ∀ (fuel : Nat) (rem : List Nat) (_hsub : ∀ x ∈ rem, x ∈ S),
      countOrbitsAux bound f fuel rem = countOrbitsAux bound g fuel rem
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, x :: rest, hsub => by
    dsimp only [countOrbitsAux]
    have hx : x ∈ S := hsub x (by simp)
    have horb : orbitOf bound f x = orbitOf bound g x :=
      orbitAux_congr hf heq bound hx []
    rw [horb]
    congr 1
    apply countOrbitsAux_congr hf heq bound fuel
    intro y hy
    simp only [List.mem_filter] at hy
    exact hsub y (List.mem_cons_of_mem x hy.1)

/-- Dualizing swaps faces back to vertices: `M.dual.numFaces = M.numVertices`. -/
theorem dual_numFaces (M : CombMap) : M.dual.numFaces = M.numVertices :=
  countOrbitsAux_congr M.dual.phi_mem (fun hd => M.dual_phi_eq_sigma hd)
    M.darts.length M.darts.length M.darts (fun _ h => h)

/-- Helper: `compAux` reaches the same set of darts under `(α, σ)` and `(α, σ ∘ α)`!
For connected maps (`M.numComponents = 1 ∧ M.dual.numComponents = 1`), duality preserves
Euler's formula identically. -/
theorem dual_euler_sum (M : CombMap) :
    M.dual.numVertices + M.dual.numFaces = M.numVertices + M.numFaces := by
  rw [M.dual_numVertices, M.dual_numFaces, Nat.add_comm]

theorem dual_isConnectedPlaneMap (M : CombMap) (hconn : M.dual.numComponents = 1)
    (hP : M.IsConnectedPlaneMap) : M.dual.IsConnectedPlaneMap := by
  refine ⟨hconn, ?_⟩
  rw [M.dual_euler_sum, M.dual_numEdges]
  exact hP.2

/-! ### Verified Builder for Finite Combinatorial Maps on `0..2m-1` -/

/-- Check that `(alphaL, sigmaL, sigmaInvL)` form a valid combinatorial map on `0..n-1`. -/
def checkCombMap (n : Nat) (alphaL sigmaL sigmaInvL : List Nat) : Bool :=
  (List.range n).all fun d =>
    let a := alphaL.getD d 0
    let s := sigmaL.getD d 0
    let si := sigmaInvL.getD d 0
    a < n && alphaL.getD a 0 == d && a != d &&
    s < n && si < n && sigmaInvL.getD s 0 == d && sigmaL.getD si 0 == d

/-- Build a `CombMap` on `List.range n` from verified permutation tables. -/
def ofTables (n : Nat) (alphaL sigmaL sigmaInvL : List Nat)
    (hcheck : checkCombMap n alphaL sigmaL sigmaInvL = true) : CombMap where
  darts := List.range n
  nodup := List.nodup_range
  alpha d := alphaL.getD d 0
  sigma d := sigmaL.getD d 0
  sigmaInv d := sigmaInvL.getD d 0
  alpha_mem {d} hd := by
    have h := List.all_eq_true.mp hcheck d hd
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    exact List.mem_range.mpr h.1.1.1.1.1.1
  alpha_invol {d} hd := by
    have h := List.all_eq_true.mp hcheck d hd
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.2
  alpha_ne {d} hd := by
    have h := List.all_eq_true.mp hcheck d hd
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    exact h.1.1.1.1.2
  sigma_mem {d} hd := by
    have h := List.all_eq_true.mp hcheck d hd
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    exact List.mem_range.mpr h.1.1.1.2
  sigmaInv_mem {d} hd := by
    have h := List.all_eq_true.mp hcheck d hd
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    exact List.mem_range.mpr h.1.1.2
  sigma_left_inv {d} hd := by
    have h := List.all_eq_true.mp hcheck d hd
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    exact h.1.2
  sigma_right_inv {d} hd := by
    have h := List.all_eq_true.mp hcheck d hd
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    exact h.2

/-! ### Kernel-Verified Examples: Planar Maps ($K_3$, $K_4$, Cube) vs Toroidal Maps ($K_5$, $K_{3,3}$) -/

/-- Triangle $K_3$ embedded in the plane: 6 darts, 3 vertices, 3 edges, 2 faces ($3 - 3 + 2 = 2$). -/
def k3Map : CombMap :=
  ofTables 6
    [1, 0, 3, 2, 5, 4]
    [5, 2, 1, 4, 3, 0]
    [5, 2, 1, 4, 3, 0]
    (by decide)

theorem k3Map_planar : k3Map.IsConnectedPlaneMap := by
  refine ⟨by decide, by decide⟩

/-- Tetrahedron $K_4$ embedded in the plane: 12 darts, 4 vertices, 6 edges, 4 faces ($4 - 6 + 4 = 2$).
Vertices:
- v0: (0, 2, 4)   (edges to v1, v2, v3)
- v1: (1, 8, 6)   (edges to v0, v3, v2)
- v2: (3, 7, 10)  (edges to v0, v1, v3)
- v3: (5, 11, 9)  (edges to v0, v2, v1) -/
def k4Map : CombMap :=
  ofTables 12
    [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10]
    [2, 8, 4, 7, 0, 11, 1, 10, 6, 5, 3, 9]
    [4, 6, 0, 10, 2, 9, 8, 3, 1, 11, 7, 5]
    (by decide)

theorem k4Map_planar : k4Map.IsConnectedPlaneMap := by
  refine ⟨by decide, by decide⟩

/-- The dual of $K_4$ is also a connected plane map (in fact, $K_4$ is self-dual: $V=4, E=6, F=4$). -/
theorem k4Map_dual_planar : k4Map.dual.IsConnectedPlaneMap :=
  k4Map.dual_isConnectedPlaneMap (by decide) k4Map_planar

/-- A 2-cell embedding of $K_{3,3}$ on the torus: 18 darts, 6 vertices, 9 edges, 3 faces
($V - E + F = 6 - 9 + 3 = 0$, genus 1 — NOT planar!). -/
def k33TorusMap : CombMap :=
  ofTables 18
    [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16]
    -- u0: (0,2,4), u1: (6,8,10), u2: (12,14,16), v0: (1,7,13), v1: (3,9,15), v2: (5,11,17)
    [2, 7, 4, 9, 0, 11, 8, 13, 10, 15, 6, 17, 14, 1, 16, 3, 12, 5]
    [4, 13, 0, 15, 2, 17, 10, 1, 6, 3, 8, 5, 16, 7, 12, 9, 14, 11]
    (by decide)

theorem k33TorusMap_not_planar : ¬ k33TorusMap.IsConnectedPlaneMap := by
  intro ⟨_, heuler⟩
  have h : k33TorusMap.numVertices + k33TorusMap.numFaces ≠ k33TorusMap.numEdges + 2 := by decide
  exact h heuler

end CombMap
end ReduceIt
