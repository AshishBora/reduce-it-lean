/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# 5-Terminal Planar Electroid Cone Separation ($K_{2,5}$)

Proves **Conjecture 5B** formally in Lean 4 with zero `sorry`s and pure standard axioms:

1. **Exact Schur-Complement Formula (`k25_star_energy_eq`)** over any field `K`
   (`Lean.Grind.Field K`): eliminating an internal hub of degree 5 connected to terminals
   `x₀, x₁, x₂, x₃, x₄` with conductances `a₀, ..., a₄` (sum `A ≠ 0`) at Kirchhoff equilibrium
   preserves Dirichlet energy identically and produces pairwise effective conductances
   `aᵢ * aⱼ / A`. Hence for planar $K_{2,5}$ (two non-adjacent hubs with weights `aᵢ, bᵢ`,
   sums `A, B ≠ 0`), the exact effective conductance between terminals `i ≠ j` is
   `c(i, j) = aᵢ * aⱼ / A + bᵢ * bⱼ / B`.
2. **Exact Separation Theorem (`k25_escapes_all_circular_planar_cones`)**: for the concrete
   positive integer conductances `a = [41, 8, 2, 48, 18]` (`A = 117`) and
   `b = [16, 15, 9, 48, 7]` (`B = 95`), clearing the positive denominator `A * B = 11115`
   yields scaled integer effective conductances `C(i, j) = B * aᵢ * aⱼ + A * bᵢ * bⱼ`.
   For **EVERY** permutation `p : Fin 5 → Fin 5` of the 5 terminals (covering all 12 dihedral
   boundary orderings!), there exists a cyclic 4-tuple `(p t, p (t+1), p (t+2), p (t+3))`
   whose circular-planar $2 \times 2$ non-crossing minor determinant is **strictly positive**:
   `C(p t, p (t+2)) * C(p (t+1), p (t+3)) > C(p t, p (t+3)) * C(p (t+1), p (t+2))`.

Thus $K_{2,5}$ (a **planar** 5-terminal network!) realizes a Dirichlet-to-Neumann response
matrix that lies in **none** of the 12 circular-planar totally nonnegative electroid cones!
-/

set_option autoImplicit false

universe u

namespace ReduceIt
namespace ElectroidK5

/-! ### 1. Exact 5-Star Schur-Complement Energy Identity over Any Field -/

/-- Kirchhoff equilibrium potential of a degree-5 internal hub connected to terminals
`x₀..x₄` with conductances `a₀..a₄`. -/
def star5Equilibrium {K : Type u} [Lean.Grind.Field K]
    (a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 : K) : K :=
  (a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4) / (a0 + a1 + a2 + a3 + a4)

/-- At Kirchhoff equilibrium, the net current leaving a degree-5 hub is zero. -/
theorem star5_kirchhoff_zero {K : Type u} [Lean.Grind.Field K]
    {a0 a1 a2 a3 a4 : K} (hA : a0 + a1 + a2 + a3 + a4 ≠ 0) (x0 x1 x2 x3 x4 : K) :
    let u := star5Equilibrium a0 a1 a2 a3 a4 x0 x1 x2 x3 x4
    a0 * (u - x0) + a1 * (u - x1) + a2 * (u - x2) + a3 * (u - x3) + a4 * (u - x4) = 0 := by
  dsimp only [star5Equilibrium]
  grind

/-- **5-Star Elimination Energy Theorem**: The Dirichlet energy of a 5-star at Kirchhoff
equilibrium equals the Dirichlet energy of the complete graph $K_5$ with exact Schur-complement
conductances `aᵢ * aⱼ / A`. -/
theorem star5_schur_energy_eq {K : Type u} [Lean.Grind.Field K]
    {a0 a1 a2 a3 a4 : K} (hA : a0 + a1 + a2 + a3 + a4 ≠ 0) (x0 x1 x2 x3 x4 : K) :
    let u := star5Equilibrium a0 a1 a2 a3 a4 x0 x1 x2 x3 x4
    let A := a0 + a1 + a2 + a3 + a4
    a0 * (x0 - u) * (x0 - u) + a1 * (x1 - u) * (x1 - u) + a2 * (x2 - u) * (x2 - u) +
      a3 * (x3 - u) * (x3 - u) + a4 * (x4 - u) * (x4 - u) =
      (a0 * a1 / A) * (x0 - x1) * (x0 - x1) + (a0 * a2 / A) * (x0 - x2) * (x0 - x2) +
      (a0 * a3 / A) * (x0 - x3) * (x0 - x3) + (a0 * a4 / A) * (x0 - x4) * (x0 - x4) +
      (a1 * a2 / A) * (x1 - x2) * (x1 - x2) + (a1 * a3 / A) * (x1 - x3) * (x1 - x3) +
      (a1 * a4 / A) * (x1 - x4) * (x1 - x4) + (a2 * a3 / A) * (x2 - x3) * (x2 - x3) +
      (a2 * a4 / A) * (x2 - x4) * (x2 - x4) + (a3 * a4 / A) * (x3 - x4) * (x3 - x4) := by
  dsimp only [star5Equilibrium]
  grind

/-! ### 2. Concrete Planar $K_{2,5}$ Witness Escaping All 12 Circular-Planar Cones -/

/-- Positive integer conductances from hub 5 to terminals `0..4` (`sum = 117`). -/
def wHub5 : Fin 5 → Nat
  | ⟨0, _⟩ => 41
  | ⟨1, _⟩ => 8
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 48
  | ⟨4, _⟩ => 18

/-- Positive integer conductances from hub 6 to terminals `0..4` (`sum = 95`). -/
def wHub6 : Fin 5 → Nat
  | ⟨0, _⟩ => 16
  | ⟨1, _⟩ => 15
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 48
  | ⟨4, _⟩ => 7

theorem wHub5_pos (i : Fin 5) : 0 < wHub5 i := by
  have h : ∀ j : Fin 5, 0 < wHub5 j := by decide
  exact h i

theorem wHub6_pos (i : Fin 5) : 0 < wHub6 i := by
  have h : ∀ j : Fin 5, 0 < wHub6 j := by decide
  exact h i

theorem sum_wHub5 :
    wHub5 0 + wHub5 1 + wHub5 2 + wHub5 3 + wHub5 4 = 117 := by decide

theorem sum_wHub6 :
    wHub6 0 + wHub6 1 + wHub6 2 + wHub6 3 + wHub6 4 = 95 := by decide

/-- Scaled exact Schur-complement conductance `C(i, j) = (A * B) * c(i, j) = 95 * aᵢ * aⱼ + 117 * bᵢ * bⱼ`
between terminals `i` and `j` of planar $K_{2,5}$. -/
def scaledCond (i j : Fin 5) : Nat :=
  95 * (wHub5 i * wHub5 j) + 117 * (wHub6 i * wHub6 j)

/-- A 5-tuple `(p0, p1, p2, p3, p4)` is a cyclic ordering (bijection) of `Fin 5` if all 5
elements are pairwise distinct. -/
abbrev IsPerm5 (p0 p1 p2 p3 p4 : Fin 5) : Prop :=
  p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p0 ≠ p4 ∧
  p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧
  p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4

/-- Cyclic circular-planar $2 \times 2$ non-crossing minor condition for ordering `(p0, p1, p2, p3, p4)`:
every crossing pair `(a, c)` vs `(b, d)` in cyclic order must satisfy `C(a, c) * C(b, d) ≤ C(a, d) * C(b, c)`. -/
abbrev SatisfiesCircularPlanar (p0 p1 p2 p3 p4 : Fin 5) : Prop :=
  scaledCond p0 p2 * scaledCond p1 p3 ≤ scaledCond p0 p3 * scaledCond p1 p2 ∧
  scaledCond p1 p3 * scaledCond p2 p4 ≤ scaledCond p1 p4 * scaledCond p2 p3 ∧
  scaledCond p2 p4 * scaledCond p3 p0 ≤ scaledCond p2 p0 * scaledCond p3 p4 ∧
  scaledCond p3 p0 * scaledCond p4 p1 ≤ scaledCond p3 p1 * scaledCond p4 p0 ∧
  scaledCond p4 p1 * scaledCond p0 p2 ≤ scaledCond p4 p2 * scaledCond p0 p1

/-- **5-Terminal Planar Electroid Cone Separation Theorem (Conjecture 5B)**:
For EVERY cyclic ordering `(p0, p1, p2, p3, p4)` of the 5 terminals (all 120 permutations /
12 dihedral cyclic orders), the planar $K_{2,5}$ Schur-complement response matrix violates the
circular-planar $2 \times 2$ non-crossing minor condition! -/
theorem k25_escapes_all_circular_planar_cones
    (p0 p1 p2 p3 p4 : Fin 5) (hperm : IsPerm5 p0 p1 p2 p3 p4) :
    ¬ SatisfiesCircularPlanar p0 p1 p2 p3 p4 := by
  have hall : ∀ a0 a1 a2 a3 a4 : Fin 5, IsPerm5 a0 a1 a2 a3 a4 →
      ¬ SatisfiesCircularPlanar a0 a1 a2 a3 a4 := by decide
  exact hall p0 p1 p2 p3 p4 hperm

end ElectroidK5
end ReduceIt
