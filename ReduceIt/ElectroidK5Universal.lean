/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.PlaneMap

/-!
# Universal 6-Vertex Planar Realizability for $k = 5$ Electrical Networks

Proves formally in Lean 4 (zero external dependencies, zero `sorry`s, standard axioms only) that
**every** symmetric positive 5-terminal conductance matrix `C : Fin 5 → Fin 5 → K` over any
ordered field `K` with positive square roots (such as `ℝ`) is **identically realized** as the
Schur complement (Dirichlet-to-Neumann response matrix) of a **6-vertex planar network** —
specifically, the **Octahedron** ($K_{2,2,2}$, with 5 terminal vertices and 1 internal degree-4
crossing hub):

1. **Combinatorial Planarity (`octahedronMap_planar`)**:
   An explicit `CombMap` on 24 darts (6 vertices, 12 edges, 8 triangular faces, 1 component,
   $6 - 12 + 8 = 2$) verified by kernel reduction (`decide`), whose 12 edges match the exact
   adjacency of our 6-vertex crossing-gadget construction.
2. **Exact 4-Star Schur-Complement Energy Identity (`octahedron_schur_energy_eq`)**:
   Eliminating the internal degree-4 hub at Kirchhoff equilibrium over any field `K` preserves
   Dirichlet energy identically and adds pairwise conductances `w_i * w_j / W` to the 4 neighbors.
3. **Universal Realizability Theorem (`electroid_k5_universal_planar_realizability`)**:
   Choosing `(a, b), (c, d)` to minimize `C a b * C c d` among the 3 matchings of `{0, 1, 2, 3}`
   (with apex `e = 4`), a single square root constructs strictly positive hub weights
   `wa, wb, wc, wd > 0`, strictly positive apex weights `d_ea, d_eb, d_ec, d_ed > 0`, and
   nonnegative equator weights `d_ac, d_cb, d_bd, d_da ≥ 0` (strictly positive whenever the
   minimum matching is strict) whose Schur complement equals `C` identically on all `i ≠ j`
   and preserves Dirichlet energy identically for all terminal potentials `x : Fin 5 → K`.
4. **Sharpness of Nonnegativity on the Equator (`uniform_k5_zero_equator`)**:
   For uniform $K_5$ (`C i j = 1`), any nonnegative Octahedron realization necessarily has
   `d_ac = d_cb = d_bd = d_da = 0` (so deleting zero-weight edges yields a strictly positive
   planar subgraph of the Octahedron).
-/

set_option autoImplicit false

universe u

namespace ReduceIt
namespace ElectroidK5Universal

/-! ### 1. Planarity Certification of the 6-Vertex Octahedron Network -/

/-- The Octahedron ($K_{2,2,2}$) embedded in the plane: 24 darts, 6 vertices, 12 edges, 8 faces
($V - E + F = 6 - 12 + 8 = 2$).

Vertex roles:
- `0, 1, 2, 3`: equator terminals `a, b, c, d` (with crossing non-edges `{0, 1}` and `{2, 3}`)
- `4`: apex terminal `e` (connected to `0, 1, 2, 3`, non-adjacent to `5`)
- `5`: internal crossing hub `h` (connected to `0, 1, 2, 3`, non-adjacent to `4`)

Darts (edge `k` has opposite darts `2k, 2k+1`):
- Hub edges: `(5,0): 0/1`, `(5,2): 2/3`, `(5,1): 4/5`, `(5,3): 6/7`
- Equator 4-cycle: `(0,2): 8/9`, `(2,1): 10/11`, `(1,3): 12/13`, `(3,0): 14/15`
- Apex edges: `(4,0): 16/17`, `(4,2): 18/19`, `(4,1): 20/21`, `(4,3): 22/23` -/
def octahedronMap : CombMap :=
  CombMap.ofTables 24
    -- alpha: pairs (0,1), (2,3), ..., (22,23)
    [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22]
    -- sigma: CCW rotation around each of the 6 vertices
    -- v5: (0,2,4,6), v0: (1,15,17,8), v2: (3,9,19,10),
    -- v1: (5,11,21,12), v3: (7,13,23,14), v4: (16,22,20,18)
    [2, 15, 4, 9, 6, 11, 0, 13, 1, 19, 3, 21, 5, 23, 7, 17, 22, 8, 16, 10, 18, 12, 20, 14]
    -- sigmaInv
    [6, 8, 0, 10, 2, 12, 4, 14, 17, 3, 19, 5, 21, 7, 23, 1, 18, 15, 20, 9, 22, 11, 16, 13]
    (by decide)

theorem octahedronMap_vertices : octahedronMap.numVertices = 6 := by decide
theorem octahedronMap_edges : octahedronMap.numEdges = 12 := by decide
theorem octahedronMap_faces : octahedronMap.numFaces = 8 := by decide
theorem octahedronMap_components : octahedronMap.numComponents = 1 := by decide

/-- **Planarity Certification**: `octahedronMap` is a connected plane map ($V - E + F = 2$). -/
theorem octahedronMap_planar : octahedronMap.IsConnectedPlaneMap :=
  ⟨by decide, by decide⟩

/-- The vertex incident to each dart `d : Fin 24` of `octahedronMap`. -/
def dartVertex (d : Fin 24) : Fin 6 :=
  match d.val with
  | 0  => 5 | 1  => 0 | 2  => 5 | 3  => 2
  | 4  => 5 | 5  => 1 | 6  => 5 | 7  => 3
  | 8  => 0 | 9  => 2 | 10 => 2 | 11 => 1
  | 12 => 1 | 13 => 3 | 14 => 3 | 15 => 0
  | 16 => 4 | 17 => 0 | 18 => 4 | 19 => 2
  | 20 => 4 | 21 => 1 | 22 => 4 | _  => 3

/-- Adjacency predicate of the 6-vertex Octahedron (missing only the 3 opposite pairs
`{0, 1}`, `{2, 3}`, `{4, 5}`). -/
def octahedronAdj (u v : Fin 6) : Bool :=
  u != v &&
  !((u == 0 && v == 1) || (u == 1 && v == 0)) &&
  !((u == 2 && v == 3) || (u == 3 && v == 2)) &&
  !((u == 4 && v == 5) || (u == 5 && v == 4))

/-- Every `sigma` step stays on the same vertex of the Octahedron. -/
theorem octahedronMap_sigma_preserves_vertex :
    ∀ d : Fin 24,
      let sd := octahedronMap.sigma d.val
      ∃ h : sd < 24, dartVertex ⟨sd, h⟩ = dartVertex d := by
  decide

/-- The 12 undirected edges of `octahedronMap` match `octahedronAdj` identically:
`(u, v)` is adjacent in `octahedronAdj` iff there is a dart `d` at `u` whose `alpha d` is at `v`. -/
theorem octahedronMap_edges_match_adj :
    ∀ u v : Fin 6,
      (octahedronAdj u v = true) ↔
        ∃ d : Fin 24,
          dartVertex d = u ∧
          ∃ h : octahedronMap.alpha d.val < 24,
            dartVertex ⟨octahedronMap.alpha d.val, h⟩ = v := by
  decide

/-! ### 2. Exact 4-Star & Octahedron Schur-Complement Energy Identity -/

section SchurEnergy

variable {K : Type u} [Lean.Grind.Field K]

/-- Kirchhoff equilibrium potential of a degree-4 internal hub connected to terminals
`xa, xb, xc, xd` with conductances `wa, wb, wc, wd`. -/
def star4Equilibrium (wa wb wc wd xa xb xc xd : K) : K :=
  (wa * xa + wb * xb + wc * xc + wd * xd) / (wa + wb + wc + wd)

/-- At Kirchhoff equilibrium, the net current leaving the degree-4 hub is zero. -/
theorem star4_kirchhoff_zero {wa wb wc wd : K} (hW : wa + wb + wc + wd ≠ 0)
    (xa xb xc xd : K) :
    let u := star4Equilibrium wa wb wc wd xa xb xc xd
    wa * (u - xa) + wb * (u - xb) + wc * (u - xc) + wd * (u - xd) = 0 := by
  dsimp only [star4Equilibrium]
  grind

/-- **4-Star Schur-Complement Energy Identity**: Eliminating a degree-4 hub at Kirchhoff
equilibrium preserves Dirichlet energy identically and produces exact pairwise conductances
`w_i * w_j / W`. -/
theorem star4_schur_energy_eq {wa wb wc wd : K} (hW : wa + wb + wc + wd ≠ 0)
    (xa xb xc xd : K) :
    let u := star4Equilibrium wa wb wc wd xa xb xc xd
    let W := wa + wb + wc + wd
    wa * (xa - u) * (xa - u) + wb * (xb - u) * (xb - u) +
      wc * (xc - u) * (xc - u) + wd * (xd - u) * (xd - u) =
      (wa * wb / W) * (xa - xb) * (xa - xb) + (wa * wc / W) * (xa - xc) * (xa - xc) +
      (wa * wd / W) * (xa - xd) * (xa - xd) + (wb * wc / W) * (xb - xc) * (xb - xc) +
      (wb * wd / W) * (xb - xd) * (xb - xd) + (wc * wd / W) * (xc - xd) * (xc - xd) := by
  dsimp only [star4Equilibrium]
  grind

/-- **Octahedron Schur-Complement Energy Identity**: The total Dirichlet energy of the 6-vertex
Octahedron network (4 hub edges + 4 equator edges + 4 apex edges) at Kirchhoff equilibrium of the
internal hub equals the Dirichlet energy of the complete 5-terminal network $K_5$ with the exact
Schur-complement conductances. -/
theorem octahedron_schur_energy_eq
    {wa wb wc wd dac dcb dbd dda dea deb dec ded : K} (hW : wa + wb + wc + wd ≠ 0)
    (xa xb xc xd xe : K) :
    let u := star4Equilibrium wa wb wc wd xa xb xc xd
    let W := wa + wb + wc + wd
    -- 4 hub edges + 4 equator edges + 4 apex edges = 12 Octahedron edges
    (wa * (xa - u) * (xa - u) + wb * (xb - u) * (xb - u) +
      wc * (xc - u) * (xc - u) + wd * (xd - u) * (xd - u)) +
    (dac * (xa - xc) * (xa - xc) + dcb * (xc - xb) * (xc - xb) +
      dbd * (xb - xd) * (xb - xd) + dda * (xd - xa) * (xd - xa)) +
    (dea * (xe - xa) * (xe - xa) + deb * (xe - xb) * (xe - xb) +
      dec * (xe - xc) * (xe - xc) + ded * (xe - xd) * (xe - xd)) =
    -- All 10 pairs of K_5 with exact Schur-complement conductances
    (wa * wb / W) * (xa - xb) * (xa - xb) +
    (dac + wa * wc / W) * (xa - xc) * (xa - xc) +
    (dda + wa * wd / W) * (xa - xd) * (xa - xd) +
    (dcb + wb * wc / W) * (xb - xc) * (xb - xc) +
    (dbd + wb * wd / W) * (xb - xd) * (xb - xd) +
    (wc * wd / W) * (xc - xd) * (xc - xd) +
    dea * (xe - xa) * (xe - xa) + deb * (xe - xb) * (xe - xb) +
    dec * (xe - xc) * (xe - xc) + ded * (xe - xd) * (xe - xd) := by
  have hstar := star4_schur_energy_eq hW xa xb xc xd
  dsimp only at hstar ⊢
  grind

end SchurEnergy

/-! ### 3. Ordered Field Helpers -/

section OrderedHelpers

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

private theorem zero_lt_two : (0 : K) < 2 := by
  have h1 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

private theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hb ha
  have h0 : a * 0 = 0 := Lean.Grind.Semiring.mul_zero a
  rw [h0] at h
  exact h

private theorem mul_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [Lean.Grind.Semiring.zero_mul]; exact Lean.Grind.Preorder.le_refl _
  · by_cases hb0 : b = 0
    · subst hb0; simp only [Lean.Grind.Semiring.mul_zero]; exact Lean.Grind.Preorder.le_refl _
    · have ha' : 0 < a := by grind
      have hb' : 0 < b := by grind
      have h := mul_pos ha' hb'
      grind

private theorem inv_pos {a : K} (ha : 0 < a) : 0 < a⁻¹ := by
  by_cases h : 0 < a⁻¹
  · exact h
  · have hle : a⁻¹ ≤ 0 := by grind
    have hneg : 0 ≤ -a⁻¹ := by grind
    have hmul : 0 ≤ a * (-a⁻¹) := mul_nonneg (by grind) hneg
    have h1 : a * (-a⁻¹) = -(1 : K) := by grind
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind

private theorem div_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hinv := inv_pos hb
  have hmul := mul_pos ha hinv
  have hdiv : a / b = a * b⁻¹ := Lean.Grind.Field.div_eq_mul_inv a b
  rw [hdiv]
  exact hmul

private theorem mul_le_mul_of_pos_left {a b c : K} (hab : a ≤ b) (hc : 0 < c) :
    c * a ≤ c * b := by
  by_cases h : a = b
  · subst h; exact Lean.Grind.Preorder.le_refl _
  · have hlt : a < b := by grind
    have hmul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hlt hc
    grind

private theorem mul_le_mul_of_pos_right {a b c : K} (hab : a ≤ b) (hc : 0 < c) :
    a * c ≤ b * c := by
  have h := mul_le_mul_of_pos_left hab hc
  grind

private theorem div_le_of_le_mul_pos {a b c : K} (hc : 0 < c) (h : a ≤ b * c) :
    a / c ≤ b := by
  have h1 := mul_le_mul_of_pos_right h (inv_pos hc)
  have h2 : a * c⁻¹ = a / c := (Lean.Grind.Field.div_eq_mul_inv a c).symm
  have h3 : b * c * c⁻¹ = b := by grind
  rw [h2, h3] at h1
  exact h1

private theorem div_lt_of_lt_mul_pos {a b c : K} (hc : 0 < c) (h : a < b * c) :
    a / c < b := by
  have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h (inv_pos hc)
  have h2 : a * c⁻¹ = a / c := (Lean.Grind.Field.div_eq_mul_inv a c).symm
  have h3 : b * c * c⁻¹ = b := by grind
  rw [h2, h3] at h1
  exact h1

private theorem le_div_of_mul_le_pos {a b c : K} (hc : 0 < c) (h : a * c ≤ b) :
    a ≤ b / c := by
  have h1 := mul_le_mul_of_pos_right h (inv_pos hc)
  have h2 : b * c⁻¹ = b / c := (Lean.Grind.Field.div_eq_mul_inv b c).symm
  have h3 : a * c * c⁻¹ = a := by grind
  rw [h2, h3] at h1
  exact h1

private theorem lt_div_of_mul_lt_pos {a b c : K} (hc : 0 < c) (h : a * c < b) :
    a < b / c := by
  have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h (inv_pos hc)
  have h2 : b * c⁻¹ = b / c := (Lean.Grind.Field.div_eq_mul_inv b c).symm
  have h3 : a * c * c⁻¹ = a := by grind
  rw [h2, h3] at h1
  exact h1

private theorem mid_ge_left {x y : K} (h : x ≤ y) : x ≤ (x + y) / 2 := by
  apply le_div_of_mul_le_pos zero_lt_two
  grind

private theorem mid_le_right {x y : K} (h : x ≤ y) : (x + y) / 2 ≤ y := by
  apply div_le_of_le_mul_pos zero_lt_two
  grind

private theorem mid_gt_left {x y : K} (h : x < y) : x < (x + y) / 2 := by
  apply lt_div_of_mul_lt_pos zero_lt_two
  grind

private theorem mid_lt_right {x y : K} (h : x < y) : (x + y) / 2 < y := by
  apply div_lt_of_lt_mul_pos zero_lt_two
  grind

private theorem div_mul_cancel_of_pos {a b : K} (hb : 0 < b) : a / b * b = a := by
  have hne : b ≠ 0 := by grind
  grind

private theorem sub_nonneg_of_le {a b : K} (h : b ≤ a) : 0 ≤ a - b := by
  grind

private theorem sub_pos_of_lt {a b : K} (h : b < a) : 0 < a - b := by
  grind

private theorem le_mul_comm {a b c : K} (h : a ≤ b * c) : a ≤ c * b := by
  grind

private theorem lt_mul_comm {a b c : K} (h : a < b * c) : a < c * b := by
  grind

end OrderedHelpers

/-! ### 4. Universal 6-Vertex Planar Realizability of Every $k = 5$ Conductance Matrix -/

/-- A 5-tuple `(a, b, c, d, e)` of pairwise distinct elements of `Fin 5` (a relabeling of the 5
terminals). -/
abbrev IsPerm5 (a b c d e : Fin 5) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧
  b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
  c ≠ d ∧ c ≠ e ∧ d ≠ e

/-- An explicit 6-vertex planar Octahedron realization of a 5-terminal network over `K`:
- terminal relabeling `(a, b, c, d, e)` assigning the 5 terminals to the 5 terminal vertices of
  `octahedronMap` (`0, 1, 2, 3, 4`), with internal hub at vertex `5`;
- 4 hub conductances `wa, wb, wc, wd` connecting hub `5` to `a, b, c, d`;
- 4 equator conductances `dac, dcb, dbd, dda` on the 4-cycle `a - c - b - d - a`;
- 4 apex conductances `dea, deb, dec, ded` connecting `e` to `a, b, c, d`. -/
structure OctahedronRealization (K : Type u) where
  a : Fin 5
  b : Fin 5
  c : Fin 5
  d : Fin 5
  e : Fin 5
  perm : IsPerm5 a b c d e
  wa : K
  wb : K
  wc : K
  wd : K
  dac : K
  dcb : K
  dbd : K
  dda : K
  dea : K
  deb : K
  dec : K
  ded : K

section RealizationField

variable {K : Type u} [Lean.Grind.Field K]

/-- Total hub conductance `W = wa + wb + wc + wd`. -/
def OctahedronRealization.hubSum (R : OctahedronRealization K) : K :=
  R.wa + R.wb + R.wc + R.wd

/-- Effective Schur-complement conductance between any two terminals `i, j : Fin 5` of an
`OctahedronRealization`. -/
def OctahedronRealization.effCond (R : OctahedronRealization K) (i j : Fin 5) : K :=
  let W := R.hubSum
  if (i = R.a ∧ j = R.b) ∨ (i = R.b ∧ j = R.a) then R.wa * R.wb / W
  else if (i = R.c ∧ j = R.d) ∨ (i = R.d ∧ j = R.c) then R.wc * R.wd / W
  else if (i = R.a ∧ j = R.c) ∨ (i = R.c ∧ j = R.a) then R.dac + R.wa * R.wc / W
  else if (i = R.c ∧ j = R.b) ∨ (i = R.b ∧ j = R.c) then R.dcb + R.wb * R.wc / W
  else if (i = R.b ∧ j = R.d) ∨ (i = R.d ∧ j = R.b) then R.dbd + R.wb * R.wd / W
  else if (i = R.d ∧ j = R.a) ∨ (i = R.a ∧ j = R.d) then R.dda + R.wa * R.wd / W
  else if (i = R.e ∧ j = R.a) ∨ (i = R.a ∧ j = R.e) then R.dea
  else if (i = R.e ∧ j = R.b) ∨ (i = R.b ∧ j = R.e) then R.deb
  else if (i = R.e ∧ j = R.c) ∨ (i = R.c ∧ j = R.e) then R.dec
  else if (i = R.e ∧ j = R.d) ∨ (i = R.d ∧ j = R.e) then R.ded
  else 0

/-- Every element of `Fin 5` equals one of `a, b, c, d, e` when `(a, b, c, d, e)` is a permutation
of `Fin 5`. -/
private theorem mem_of_isPerm5 {a b c d e : Fin 5} (hp : IsPerm5 a b c d e) (x : Fin 5) :
    x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  have hall : ∀ a b c d e x : Fin 5, IsPerm5 a b c d e →
      x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by decide
  exact hall a b c d e x hp

/-- Pure algebraic identity for scaling `w_i = S * r_i` with `S = r_a + r_b + r_c + r_d`:
`w_i * w_j / (w_a + w_b + w_c + w_d) = r_i * r_j`. -/
private theorem star4_scaled_ratio {ra rb rc rd : K}
    (hS : ra + rb + rc + rd ≠ 0) :
    let S := ra + rb + rc + rd
    let wa := S * ra; let wb := S * rb; let wc := S * rc; let wd := S * rd
    let W := wa + wb + wc + wd
    wa * wb / W = ra * rb ∧
    wc * wd / W = rc * rd ∧
    wa * wc / W = ra * rc ∧
    wb * wd / W = rb * rd ∧
    wa * wd / W = ra * rd ∧
    wb * wc / W = rb * rc := by
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Pure algebraic identities for the single-square-root parameterization
`rc = P / ra`, `rb = cab / ra`, `rd = ccd / rc` with `ra * ra = P * Q`. -/
private theorem sqrt_ratio_identities {P Q cab ccd ra : K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hra : ra ≠ 0) (hsq : ra * ra = P * Q) :
    let rc := P / ra
    let rb := cab / ra
    let rd := ccd / rc
    ra * rb = cab ∧
    rc * rd = ccd ∧
    ra * rc = P ∧
    rb * rd = cab * ccd / P ∧
    ra * rd = Q * ccd ∧
    rb * rc = cab / Q := by
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem effCond_ab (R : OctahedronRealization K) :
    R.effCond R.a R.b = R.wa * R.wb / R.hubSum := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_ba (R : OctahedronRealization K) :
    R.effCond R.b R.a = R.wa * R.wb / R.hubSum := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_cd (R : OctahedronRealization K) :
    R.effCond R.c R.d = R.wc * R.wd / R.hubSum := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_dc (R : OctahedronRealization K) :
    R.effCond R.d R.c = R.wc * R.wd / R.hubSum := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_ac (R : OctahedronRealization K) :
    R.effCond R.a R.c = R.dac + R.wa * R.wc / R.hubSum := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_ca (R : OctahedronRealization K) :
    R.effCond R.c R.a = R.dac + R.wa * R.wc / R.hubSum := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_cb (R : OctahedronRealization K) :
    R.effCond R.c R.b = R.dcb + R.wb * R.wc / R.hubSum := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_bc (R : OctahedronRealization K) :
    R.effCond R.b R.c = R.dcb + R.wb * R.wc / R.hubSum := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_bd (R : OctahedronRealization K) :
    R.effCond R.b R.d = R.dbd + R.wb * R.wd / R.hubSum := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_db (R : OctahedronRealization K) :
    R.effCond R.d R.b = R.dbd + R.wb * R.wd / R.hubSum := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_da (R : OctahedronRealization K) :
    R.effCond R.d R.a = R.dda + R.wa * R.wd / R.hubSum := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_ad (R : OctahedronRealization K) :
    R.effCond R.a R.d = R.dda + R.wa * R.wd / R.hubSum := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_ea (R : OctahedronRealization K) :
    R.effCond R.e R.a = R.dea := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_ae (R : OctahedronRealization K) :
    R.effCond R.a R.e = R.dea := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_eb (R : OctahedronRealization K) :
    R.effCond R.e R.b = R.deb := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_be (R : OctahedronRealization K) :
    R.effCond R.b R.e = R.deb := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_ec (R : OctahedronRealization K) :
    R.effCond R.e R.c = R.dec := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_ce (R : OctahedronRealization K) :
    R.effCond R.c R.e = R.dec := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_ed (R : OctahedronRealization K) :
    R.effCond R.e R.d = R.ded := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

private theorem effCond_de (R : OctahedronRealization K) :
    R.effCond R.d R.e = R.ded := by
  have := R.perm; unfold OctahedronRealization.effCond; grind

/-- Explicit construction of an `OctahedronRealization` given a terminal permutation
`(a, b, c, d, e)` where `(a, b), (c, d)` minimizes the matching product on `{a, b, c, d}`,
together with a square-root oracle `sqrt` on positive elements of `K`. -/
def buildOctahedron (C : Fin 5 → Fin 5 → K) (sqrt : K → K)
    (a b c d e : Fin 5) (hperm : IsPerm5 a b c d e) : OctahedronRealization K :=
  let P := (C a c + C a b * C c d / C b d) / 2
  let Q := (C a d / C c d + C a b / C b c) / 2
  let ra := sqrt (P * Q)
  let rc := P / ra
  let rb := C a b / ra
  let rd := C c d / rc
  let S := ra + rb + rc + rd
  let wa := S * ra
  let wb := S * rb
  let wc := S * rc
  let wd := S * rd
  let W := wa + wb + wc + wd
  { a := a, b := b, c := c, d := d, e := e, perm := hperm
    wa := wa, wb := wb, wc := wc, wd := wd
    dac := C a c - wa * wc / W
    dcb := C b c - wb * wc / W
    dbd := C b d - wb * wd / W
    dda := C a d - wa * wd / W
    dea := C e a
    deb := C e b
    dec := C e c
    ded := C e d }

end RealizationField

section Realization

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Lean.Grind.LinearOrder K] [Lean.Grind.OrderedRing K]

private theorem sub_add_cancel {K : Type u} [Lean.Grind.Field K] (x y : K) : x - y + y = x := by
  grind

/-- Core correctness theorem for `buildOctahedron` when `(a, b), (c, d)` minimizes the matching
product among the 3 matchings of `{a, b, c, d}`:
- all 4 hub weights `wa, wb, wc, wd` are strictly positive (`> 0`);
- all 4 apex weights `dea, deb, dec, ded` are strictly positive (`> 0`);
- all 4 equator weights `dac, dcb, dbd, dda` are nonnegative (`≥ 0`), and strictly positive (`> 0`)
  whenever the corresponding matching inequality is strict;
- the Schur-complement effective conductance `R.effCond i j` equals `C i j` for ALL `i ≠ j`;
- the 6-vertex Octahedron Dirichlet energy at Kirchhoff equilibrium of the hub equals the $K_5$
  Dirichlet energy of `C` identically for ALL terminal potentials `x : Fin 5 → K`. -/
theorem buildOctahedron_correct
    (C : Fin 5 → Fin 5 → K)
    (hsym : ∀ i j : Fin 5, C i j = C j i)
    (hpos : ∀ i j : Fin 5, i ≠ j → 0 < C i j)
    (sqrt : K → K)
    (hsqrt : ∀ x : K, 0 < x → 0 < sqrt x ∧ sqrt x * sqrt x = x)
    (a b c d e : Fin 5) (hperm : IsPerm5 a b c d e)
    (hm1 : C a b * C c d ≤ C a c * C b d)
    (hm2 : C a b * C c d ≤ C a d * C b c) :
    let R := buildOctahedron C sqrt a b c d e hperm
    (0 < R.wa ∧ 0 < R.wb ∧ 0 < R.wc ∧ 0 < R.wd) ∧
    (0 < R.dea ∧ 0 < R.deb ∧ 0 < R.dec ∧ 0 < R.ded) ∧
    (0 ≤ R.dac ∧ 0 ≤ R.dcb ∧ 0 ≤ R.dbd ∧ 0 ≤ R.dda) ∧
    (C a b * C c d < C a c * C b d → 0 < R.dac ∧ 0 < R.dbd) ∧
    (C a b * C c d < C a d * C b c → 0 < R.dcb ∧ 0 < R.dda) ∧
    (∀ i j : Fin 5, i ≠ j → R.effCond i j = C i j) ∧
    (∀ x : Fin 5 → K,
      let u := star4Equilibrium R.wa R.wb R.wc R.wd (x a) (x b) (x c) (x d)
      (R.wa * (x a - u) * (x a - u) + R.wb * (x b - u) * (x b - u) +
        R.wc * (x c - u) * (x c - u) + R.wd * (x d - u) * (x d - u)) +
      (R.dac * (x a - x c) * (x a - x c) + R.dcb * (x c - x b) * (x c - x b) +
        R.dbd * (x b - x d) * (x b - x d) + R.dda * (x d - x a) * (x d - x a)) +
      (R.dea * (x e - x a) * (x e - x a) + R.deb * (x e - x b) * (x e - x b) +
        R.dec * (x e - x c) * (x e - x c) + R.ded * (x e - x d) * (x e - x d)) =
      C a b * (x a - x b) * (x a - x b) + C a c * (x a - x c) * (x a - x c) +
      C a d * (x a - x d) * (x a - x d) + C b c * (x b - x c) * (x b - x c) +
      C b d * (x b - x d) * (x b - x d) + C c d * (x c - x d) * (x c - x d) +
      C e a * (x e - x a) * (x e - x a) + C e b * (x e - x b) * (x e - x b) +
      C e c * (x e - x c) * (x e - x c) + C e d * (x e - x d) * (x e - x d)) := by
  rcases hperm with ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩
  have hCab : 0 < C a b := hpos a b hab
  have hCac : 0 < C a c := hpos a c hac
  have hCad : 0 < C a d := hpos a d had
  have hCbc : 0 < C b c := hpos b c hbc
  have hCbd : 0 < C b d := hpos b d hbd
  have hCcd : 0 < C c d := hpos c d hcd
  have hCea : 0 < C e a := hpos e a hae.symm
  have hCeb : 0 < C e b := hpos e b hbe.symm
  have hCec : 0 < C e c := hpos e c hce.symm
  have hCed : 0 < C e d := hpos e d hde.symm
  let P : K := (C a c + C a b * C c d / C b d) / 2
  let Q : K := (C a d / C c d + C a b / C b c) / 2
  have hP_lo : C a b * C c d / C b d ≤ C a c := div_le_of_le_mul_pos hCbd hm1
  have hQ_lo : C a b / C b c ≤ C a d / C c d := by
    apply div_le_of_le_mul_pos hCbc
    have hmul : C a b * C c d ≤ C a d * C b c := hm2
    have hdiv := le_div_of_mul_le_pos hCcd hmul
    have heq : C a d * C b c / C c d = C a d / C c d * C b c := by grind
    rw [heq] at hdiv
    exact hdiv
  have hP_ge : C a b * C c d / C b d ≤ P := by
    have h := mid_ge_left hP_lo
    have hcomm : (C a b * C c d / C b d + C a c) / 2 = P := by grind
    rw [← hcomm]; exact h
  have hP_le : P ≤ C a c := by
    have h := mid_le_right hP_lo
    have hcomm : (C a b * C c d / C b d + C a c) / 2 = P := by grind
    rw [← hcomm]; exact h
  have hQ_ge : C a b / C b c ≤ Q := by
    have h := mid_ge_left hQ_lo
    have hcomm : (C a b / C b c + C a d / C c d) / 2 = Q := by grind
    rw [← hcomm]; exact h
  have hQ_le : Q ≤ C a d / C c d := by
    have h := mid_le_right hQ_lo
    have hcomm : (C a b / C b c + C a d / C c d) / 2 = Q := by grind
    rw [← hcomm]; exact h
  have hP_pos : 0 < P :=
    Lean.Grind.Preorder.lt_of_lt_of_le (div_pos (mul_pos hCab hCcd) hCbd) hP_ge
  have hQ_pos : 0 < Q :=
    Lean.Grind.Preorder.lt_of_lt_of_le (div_pos hCab hCbc) hQ_ge
  have hPQ_pos : 0 < P * Q := mul_pos hP_pos hQ_pos
  let ra : K := sqrt (P * Q)
  have ⟨hra_pos, hra_sq⟩ := hsqrt (P * Q) hPQ_pos
  let rc : K := P / ra
  let rb : K := C a b / ra
  let rd : K := C c d / rc
  have hrc_pos : 0 < rc := div_pos hP_pos hra_pos
  have hrb_pos : 0 < rb := div_pos hCab hra_pos
  have hrd_pos : 0 < rd := div_pos hCcd hrc_pos
  let S : K := ra + rb + rc + rd
  have hS_pos : 0 < S := by grind
  let wa : K := S * ra
  let wb : K := S * rb
  let wc : K := S * rc
  let wd : K := S * rd
  have hwa_pos : 0 < wa := mul_pos hS_pos hra_pos
  have hwb_pos : 0 < wb := mul_pos hS_pos hrb_pos
  have hwc_pos : 0 < wc := mul_pos hS_pos hrc_pos
  have hwd_pos : 0 < wd := mul_pos hS_pos hrd_pos
  let W : K := wa + wb + wc + wd
  have hS_ne : S ≠ 0 := by grind
  have hW_pos : 0 < W := by grind
  have hW_ne : W ≠ 0 := by grind
  have hra_ne : ra ≠ 0 := by grind
  have hP_ne : P ≠ 0 := by grind
  have hQ_ne : Q ≠ 0 := by grind
  have ⟨hs_ab, hs_cd, hs_ac, hs_bd, hs_ad, hs_bc⟩ :=
    star4_scaled_ratio (ra := ra) (rb := rb) (rc := rc) (rd := rd) hS_ne
  have ⟨hr_ab, hr_cd, hr_ac, hr_bd, hr_ad, hr_bc⟩ :=
    sqrt_ratio_identities (P := P) (Q := Q) (cab := C a b) (ccd := C c d) (ra := ra)
      hP_ne hQ_ne hra_ne hra_sq
  have h_ab : wa * wb / W = C a b := hs_ab.trans hr_ab
  have h_cd : wc * wd / W = C c d := hs_cd.trans hr_cd
  have h_ac : wa * wc / W = P := hs_ac.trans hr_ac
  have h_bd : wb * wd / W = C a b * C c d / P := hs_bd.trans hr_bd
  have h_ad : wa * wd / W = Q * C c d := hs_ad.trans hr_ad
  have h_bc : wb * wc / W = C a b / Q := hs_bc.trans hr_bc
  -- Nonnegativity of the 4 equator weights
  have hdac_nn : 0 ≤ C a c - wa * wc / W := by
    rw [h_ac]; exact sub_nonneg_of_le hP_le
  have hdbd_nn : 0 ≤ C b d - wb * wd / W := by
    rw [h_bd]
    apply sub_nonneg_of_le
    apply div_le_of_le_mul_pos hP_pos
    have h2 := mul_le_mul_of_pos_right hP_ge hCbd
    rw [div_mul_cancel_of_pos hCbd] at h2
    exact le_mul_comm h2
  have hdda_nn : 0 ≤ C a d - wa * wd / W := by
    rw [h_ad]
    apply sub_nonneg_of_le
    have h2 := mul_le_mul_of_pos_right hQ_le hCcd
    rw [div_mul_cancel_of_pos hCcd] at h2
    exact h2
  have hdcb_nn : 0 ≤ C b c - wb * wc / W := by
    rw [h_bc]
    apply sub_nonneg_of_le
    apply div_le_of_le_mul_pos hQ_pos
    have h2 := mul_le_mul_of_pos_right hQ_ge hCbc
    rw [div_mul_cancel_of_pos hCbc] at h2
    exact le_mul_comm h2
  -- Strict positivity under strict matching inequalities
  have hstrict1 : C a b * C c d < C a c * C b d →
      0 < C a c - wa * wc / W ∧ 0 < C b d - wb * wd / W := by
    intro hlt
    have hP_lo_lt : C a b * C c d / C b d < C a c := div_lt_of_lt_mul_pos hCbd hlt
    have hP_lt : P < C a c := by
      have h := mid_lt_right hP_lo_lt
      have hcomm : (C a b * C c d / C b d + C a c) / 2 = P := by
        dsimp only [P]; rw [Lean.Grind.AddCommMonoid.add_comm]
      rw [← hcomm]; exact h
    have hP_gt : C a b * C c d / C b d < P := by
      have h := mid_gt_left hP_lo_lt
      have hcomm : (C a b * C c d / C b d + C a c) / 2 = P := by
        dsimp only [P]; rw [Lean.Grind.AddCommMonoid.add_comm]
      rw [← hcomm]; exact h
    refine ⟨by rw [h_ac]; exact sub_pos_of_lt hP_lt, ?_⟩
    rw [h_bd]
    apply sub_pos_of_lt
    apply div_lt_of_lt_mul_pos hP_pos
    have h2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hP_gt hCbd
    rw [div_mul_cancel_of_pos hCbd] at h2
    exact lt_mul_comm h2
  have hstrict2 : C a b * C c d < C a d * C b c →
      0 < C b c - wb * wc / W ∧ 0 < C a d - wa * wd / W := by
    intro hlt
    have hQ_lo_lt : C a b / C b c < C a d / C c d := by
      apply div_lt_of_lt_mul_pos hCbc
      have hdiv := lt_div_of_mul_lt_pos hCcd hlt
      have heq : C a d * C b c / C c d = C a d / C c d * C b c := by
        simp only [Lean.Grind.Field.div_eq_mul_inv]
        rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (C b c),
            ← Lean.Grind.Semiring.mul_assoc]
      rw [heq] at hdiv
      exact hdiv
    have hQ_lt : Q < C a d / C c d := by
      have h := mid_lt_right hQ_lo_lt
      have hcomm : (C a b / C b c + C a d / C c d) / 2 = Q := by
        dsimp only [Q]; rw [Lean.Grind.AddCommMonoid.add_comm]
      rw [← hcomm]; exact h
    have hQ_gt : C a b / C b c < Q := by
      have h := mid_gt_left hQ_lo_lt
      have hcomm : (C a b / C b c + C a d / C c d) / 2 = Q := by
        dsimp only [Q]; rw [Lean.Grind.AddCommMonoid.add_comm]
      rw [← hcomm]; exact h
    refine ⟨?_, ?_⟩
    · rw [h_bc]
      apply sub_pos_of_lt
      apply div_lt_of_lt_mul_pos hQ_pos
      have h2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hQ_gt hCbc
      rw [div_mul_cancel_of_pos hCbc] at h2
      exact lt_mul_comm h2
    · rw [h_ad]
      apply sub_pos_of_lt
      have h2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hQ_lt hCcd
      rw [div_mul_cancel_of_pos hCcd] at h2
      exact h2
  -- Assemble all conclusions
  refine ⟨⟨hwa_pos, hwb_pos, hwc_pos, hwd_pos⟩,
    ⟨hCea, hCeb, hCec, hCed⟩,
    ⟨hdac_nn, hdcb_nn, hdbd_nn, hdda_nn⟩,
    hstrict1, hstrict2, ?_, ?_⟩
  · -- Effective conductance equals `C i j` for every `i ≠ j`
    intro i j hij
    have hperm' : IsPerm5 a b c d e := ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩
    have hi := mem_of_isPerm5 hperm' i
    have hj := mem_of_isPerm5 hperm' j
    let R := buildOctahedron C sqrt a b c d e hperm'
    change R.effCond i j = C i j
    rcases hi with hi | hi | hi | hi | hi <;>
    rcases hj with hj | hj | hj | hj | hj <;>
    rw [hi, hj] at hij ⊢
    · exact absurd rfl hij
    · exact (effCond_ab R).trans h_ab
    · exact (effCond_ac R).trans (sub_add_cancel _ _)
    · exact (effCond_ad R).trans (sub_add_cancel _ _)
    · exact (effCond_ae R).trans (hsym e a)
    · exact (effCond_ba R).trans (h_ab.trans (hsym a b))
    · exact absurd rfl hij
    · exact (effCond_bc R).trans (sub_add_cancel _ _)
    · exact (effCond_bd R).trans (sub_add_cancel _ _)
    · exact (effCond_be R).trans (hsym e b)
    · exact (effCond_ca R).trans ((sub_add_cancel _ _).trans (hsym a c))
    · exact (effCond_cb R).trans ((sub_add_cancel _ _).trans (hsym b c))
    · exact absurd rfl hij
    · exact (effCond_cd R).trans h_cd
    · exact (effCond_ce R).trans (hsym e c)
    · exact (effCond_da R).trans ((sub_add_cancel _ _).trans (hsym a d))
    · exact (effCond_db R).trans ((sub_add_cancel _ _).trans (hsym b d))
    · exact (effCond_dc R).trans (h_cd.trans (hsym c d))
    · exact absurd rfl hij
    · exact (effCond_de R).trans (hsym e d)
    · exact effCond_ea R
    · exact effCond_eb R
    · exact effCond_ec R
    · exact effCond_ed R
    · exact absurd rfl hij
  · -- Exact Dirichlet energy identity for all terminal potentials `x : Fin 5 → K`
    intro x
    have hE := octahedron_schur_energy_eq (wa := wa) (wb := wb) (wc := wc) (wd := wd)
      (dac := C a c - wa * wc / W) (dcb := C b c - wb * wc / W)
      (dbd := C b d - wb * wd / W) (dda := C a d - wa * wd / W)
      (dea := C e a) (deb := C e b) (dec := C e c) (ded := C e d)
      hW_ne (x a) (x b) (x c) (x d) (x e)
    dsimp only [buildOctahedron] at hE ⊢
    rw [hE, h_ab, h_cd, sub_add_cancel, sub_add_cancel, sub_add_cancel, sub_add_cancel]

/-- **Main Theorem (`electroid_k5_universal_planar_realizability`)**:
For **EVERY** symmetric positive 5-terminal conductance matrix `C : Fin 5 → Fin 5 → K` over any
ordered field `K` with positive square roots, there exists a 6-vertex planar Octahedron
realization `R` (with `R.e = 4`, strictly positive hub weights `wa, wb, wc, wd > 0`, strictly
positive apex weights `dea, deb, dec, ded > 0`, and nonnegative equator weights
`dac, dcb, dbd, dda ≥ 0` — strictly positive whenever the minimum matching product is strict)
whose Schur complement equals `C` identically on all `i ≠ j` and preserves Dirichlet energy
identically for all terminal potentials `x : Fin 5 → K`. -/
theorem electroid_k5_universal_planar_realizability
    (C : Fin 5 → Fin 5 → K)
    (hsym : ∀ i j : Fin 5, C i j = C j i)
    (hpos : ∀ i j : Fin 5, i ≠ j → 0 < C i j)
    (sqrt : K → K)
    (hsqrt : ∀ x : K, 0 < x → 0 < sqrt x ∧ sqrt x * sqrt x = x) :
    ∃ R : OctahedronRealization K,
      (0 < R.wa ∧ 0 < R.wb ∧ 0 < R.wc ∧ 0 < R.wd) ∧
      (0 < R.dea ∧ 0 < R.deb ∧ 0 < R.dec ∧ 0 < R.ded) ∧
      (0 ≤ R.dac ∧ 0 ≤ R.dcb ∧ 0 ≤ R.dbd ∧ 0 ≤ R.dda) ∧
      (C R.a R.b * C R.c R.d < C R.a R.c * C R.b R.d → 0 < R.dac ∧ 0 < R.dbd) ∧
      (C R.a R.b * C R.c R.d < C R.a R.d * C R.b R.c → 0 < R.dcb ∧ 0 < R.dda) ∧
      (∀ i j : Fin 5, i ≠ j → R.effCond i j = C i j) ∧
      (∀ x : Fin 5 → K,
        let u := star4Equilibrium R.wa R.wb R.wc R.wd (x R.a) (x R.b) (x R.c) (x R.d)
        (R.wa * (x R.a - u) * (x R.a - u) + R.wb * (x R.b - u) * (x R.b - u) +
          R.wc * (x R.c - u) * (x R.c - u) + R.wd * (x R.d - u) * (x R.d - u)) +
        (R.dac * (x R.a - x R.c) * (x R.a - x R.c) + R.dcb * (x R.c - x R.b) * (x R.c - x R.b) +
          R.dbd * (x R.b - x R.d) * (x R.b - x R.d) + R.dda * (x R.d - x R.a) * (x R.d - x R.a)) +
        (R.dea * (x R.e - x R.a) * (x R.e - x R.a) + R.deb * (x R.e - x R.b) * (x R.e - x R.b) +
          R.dec * (x R.e - x R.c) * (x R.e - x R.c) + R.ded * (x R.e - x R.d) * (x R.e - x R.d)) =
        C R.a R.b * (x R.a - x R.b) * (x R.a - x R.b) +
        C R.a R.c * (x R.a - x R.c) * (x R.a - x R.c) +
        C R.a R.d * (x R.a - x R.d) * (x R.a - x R.d) +
        C R.b R.c * (x R.b - x R.c) * (x R.b - x R.c) +
        C R.b R.d * (x R.b - x R.d) * (x R.b - x R.d) +
        C R.c R.d * (x R.c - x R.d) * (x R.c - x R.d) +
        C R.e R.a * (x R.e - x R.a) * (x R.e - x R.a) +
        C R.e R.b * (x R.e - x R.b) * (x R.e - x R.b) +
        C R.e R.c * (x R.e - x R.c) * (x R.e - x R.c) +
        C R.e R.d * (x R.e - x R.d) * (x R.e - x R.d)) := by
  let m1 : K := C 0 1 * C 2 3
  let m2 : K := C 0 2 * C 1 3
  let m3 : K := C 0 3 * C 1 2
  by_cases h12 : m1 ≤ m2
  · by_cases h13 : m1 ≤ m3
    · have hp : IsPerm5 0 1 2 3 4 := by decide
      exact ⟨buildOctahedron C sqrt 0 1 2 3 4 hp,
        buildOctahedron_correct C hsym hpos sqrt hsqrt 0 1 2 3 4 hp h12 h13⟩
    · have h31 : m3 ≤ m1 := by grind
      have h32 : m3 ≤ m2 := Lean.Grind.Preorder.le_trans h31 h12
      have hp : IsPerm5 0 3 1 2 4 := by decide
      have hm1' : C 0 3 * C 1 2 ≤ C 0 1 * C 3 2 := by rw [hsym 3 2]; exact h31
      have hm2' : C 0 3 * C 1 2 ≤ C 0 2 * C 3 1 := by rw [hsym 3 1]; exact h32
      exact ⟨buildOctahedron C sqrt 0 3 1 2 4 hp,
        buildOctahedron_correct C hsym hpos sqrt hsqrt 0 3 1 2 4 hp hm1' hm2'⟩
  · have h21 : m2 ≤ m1 := by grind
    by_cases h23 : m2 ≤ m3
    · have hp : IsPerm5 0 2 1 3 4 := by decide
      have hm1' : C 0 2 * C 1 3 ≤ C 0 1 * C 2 3 := h21
      have hm2' : C 0 2 * C 1 3 ≤ C 0 3 * C 2 1 := by rw [hsym 2 1]; exact h23
      exact ⟨buildOctahedron C sqrt 0 2 1 3 4 hp,
        buildOctahedron_correct C hsym hpos sqrt hsqrt 0 2 1 3 4 hp hm1' hm2'⟩
    · have h32 : m3 ≤ m2 := by grind
      have h31 : m3 ≤ m1 := Lean.Grind.Preorder.le_trans h32 h21
      have hp : IsPerm5 0 3 1 2 4 := by decide
      have hm1' : C 0 3 * C 1 2 ≤ C 0 1 * C 3 2 := by rw [hsym 3 2]; exact h31
      have hm2' : C 0 3 * C 1 2 ≤ C 0 2 * C 3 1 := by rw [hsym 3 1]; exact h32
      exact ⟨buildOctahedron C sqrt 0 3 1 2 4 hp,
        buildOctahedron_correct C hsym hpos sqrt hsqrt 0 3 1 2 4 hp hm1' hm2'⟩

/-- **Sharpness of Equator Nonnegativity (`uniform_k5_zero_equator`)**:
For uniform $K_5$ (`C i j = 1` for all `i ≠ j`), any nonnegative Octahedron realization with
positive hub weights necessarily has `dac = dcb = dbd = dda = 0`. Thus nonnegativity (`≥ 0`) on
the 4 equator edges cannot be strengthened to strict positivity (`> 0`) on the Octahedron without
deleting 0-weight edges (which yields a strictly positive planar subgraph). -/
theorem uniform_k5_zero_equator (R : OctahedronRealization K)
    (hwa : 0 < R.wa) (hwb : 0 < R.wb) (hwc : 0 < R.wc) (hwd : 0 < R.wd)
    (hdac : 0 ≤ R.dac) (hdcb : 0 ≤ R.dcb) (hdbd : 0 ≤ R.dbd) (hdda : 0 ≤ R.dda)
    (heff : ∀ i j : Fin 5, i ≠ j → R.effCond i j = 1) :
    R.dac = 0 ∧ R.dcb = 0 ∧ R.dbd = 0 ∧ R.dda = 0 := by
  rcases R.perm with ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩
  have hW_pos : 0 < R.hubSum := by unfold OctahedronRealization.hubSum; grind
  have hW_ne : R.hubSum ≠ 0 := by grind
  have h_ab : R.wa * R.wb / R.hubSum = 1 := (effCond_ab R).symm.trans (heff R.a R.b hab)
  have h_cd : R.wc * R.wd / R.hubSum = 1 := (effCond_cd R).symm.trans (heff R.c R.d hcd)
  have h_ac : R.dac + R.wa * R.wc / R.hubSum = 1 := (effCond_ac R).symm.trans (heff R.a R.c hac)
  have h_cb : R.dcb + R.wb * R.wc / R.hubSum = 1 := (effCond_cb R).symm.trans (heff R.c R.b hbc.symm)
  have h_bd : R.dbd + R.wb * R.wd / R.hubSum = 1 := (effCond_bd R).symm.trans (heff R.b R.d hbd)
  have h_da : R.dda + R.wa * R.wd / R.hubSum = 1 := (effCond_da R).symm.trans (heff R.d R.a had.symm)
  have hprod1 : (R.wa * R.wc / R.hubSum) * (R.wb * R.wd / R.hubSum) = 1 := by
    have h : (R.wa * R.wc / R.hubSum) * (R.wb * R.wd / R.hubSum) =
        (R.wa * R.wb / R.hubSum) * (R.wc * R.wd / R.hubSum) := by grind
    rw [h, h_ab, h_cd]; grind
  have hprod2 : (R.wb * R.wc / R.hubSum) * (R.wa * R.wd / R.hubSum) = 1 := by
    have h : (R.wb * R.wc / R.hubSum) * (R.wa * R.wd / R.hubSum) =
        (R.wa * R.wb / R.hubSum) * (R.wc * R.wd / R.hubSum) := by grind
    rw [h, h_ab, h_cd]; grind
  have h1_pos : 0 < R.wa * R.wc / R.hubSum := div_pos (mul_pos hwa hwc) hW_pos
  have h2_pos : 0 < R.wb * R.wd / R.hubSum := div_pos (mul_pos hwb hwd) hW_pos
  have h3_pos : 0 < R.wb * R.wc / R.hubSum := div_pos (mul_pos hwb hwc) hW_pos
  have h4_pos : 0 < R.wa * R.wd / R.hubSum := div_pos (mul_pos hwa hwd) hW_pos
  have h1_le : R.wa * R.wc / R.hubSum ≤ 1 := by grind
  have h2_le : R.wb * R.wd / R.hubSum ≤ 1 := by grind
  have h3_le : R.wb * R.wc / R.hubSum ≤ 1 := by grind
  have h4_le : R.wa * R.wd / R.hubSum ≤ 1 := by grind
  have h1_eq : R.wa * R.wc / R.hubSum = 1 := by
    apply Classical.byContradiction; intro hne
    have hlt : R.wa * R.wc / R.hubSum < 1 := by grind
    have hmul : (R.wa * R.wc / R.hubSum) * (R.wb * R.wd / R.hubSum) < 1 * 1 := by
      have hm1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hlt h2_pos
      have hm2 := mul_le_mul_of_pos_left h2_le Lean.Grind.OrderedRing.zero_lt_one
      exact Lean.Grind.Preorder.lt_of_lt_of_le hm1 hm2
    grind
  have h2_eq : R.wb * R.wd / R.hubSum = 1 := by rw [h1_eq] at hprod1; grind
  have h3_eq : R.wb * R.wc / R.hubSum = 1 := by
    apply Classical.byContradiction; intro hne
    have hlt : R.wb * R.wc / R.hubSum < 1 := by grind
    have hmul : (R.wb * R.wc / R.hubSum) * (R.wa * R.wd / R.hubSum) < 1 * 1 := by
      have hm1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hlt h4_pos
      have hm2 := mul_le_mul_of_pos_left h4_le Lean.Grind.OrderedRing.zero_lt_one
      exact Lean.Grind.Preorder.lt_of_lt_of_le hm1 hm2
    grind
  have h4_eq : R.wa * R.wd / R.hubSum = 1 := by rw [h3_eq] at hprod2; grind
  refine ⟨by grind, by grind, by grind, by grind⟩

end Realization

end ElectroidK5Universal
end ReduceIt
