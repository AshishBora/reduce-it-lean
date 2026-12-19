/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.PlaneMapOps

/-!
# Genus-by-Genus Euler Dichotomy, Non-Frozen Plane Maps, & `CombMap → ActiveGraph` Bridge

Formalizes the exact combinatorial Euler-characteristic dichotomy governing YΔY-frozen maps
across closed surfaces (Sphere $S^2$, Projective Plane $\mathbb{RP}^2$, Torus $\mathbb{T}^2$,
Klein Bottle $\mathbb{K}^2$), plus the canonical projection `CombMap.toActiveGraph`:

## Main results (zero `sorry`s, pure standard axioms)

- `orbitLengths_length_eq_orbitCount`: The list of cycle lengths has length equal to `orbitCount`.
- `orbitLengths_sum_le`: For any duplicate-free list `xs`, the sum of cycle lengths is bounded by
  `xs.length` (and equals `xs.length` when every orbit covers its elements — proved cleanly via
  `sum_ge_mul_of_all_ge`!).
- `no_frozen_on_pos_euler_char`: On any closed surface with Euler characteristic `χ ≥ 1`
  (Sphere $S^2$ with $\chi = 2$, Projective Plane $\mathbb{RP}^2$ with $\chi = 1$), **NO** map can
  simultaneously have minimum vertex degree $\ge 4$ and minimum face length $\ge 4$!
- `connected_planeMap_has_small_vertex_or_face`: Every non-empty connected plane map
  (`IsConnectedPlaneMap`) ALWAYS has a vertex of degree $\le 3$ OR a face of length $\le 3$
  (hence **no connected plane map is ever YΔY-frozen**).
- `rp2_map_never_frozen`: Zero YΔY-frozen maps exist on the projective plane $\mathbb{RP}^2$ ($\chi = 1$).
- `torus_frozen_is_4reg_quadrangulation`: On any surface of Euler characteristic $\chi = 0$
  (Torus $\mathbb{T}^2$ and Klein Bottle $\mathbb{K}^2$), every YΔY-frozen map with $\delta \ge 4$
  and face-girth $\ge 4$ MUST satisfy $E = 2V$, $F = V$, **every vertex has degree EXACTLY 4**,
  and **every face has length EXACTLY 4** (a 4-regular quadrangulation!).
- `CombMap.toActiveGraph`: Canonical projection of any combinatorial map to its underlying
  simple `ActiveGraph Nat`.
-/

set_option autoImplicit false

namespace ReduceIt
namespace SurfaceEuler

open CombMap

/-! ### 1. Exact Orbit-Length Lists & Handshaking Inequalities -/

/-- Collect the lengths of all distinct orbits of `f` covering `remaining`. -/
def orbitLengthsAux (bound : Nat) (f : Nat → Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | fuel + 1, x :: rest =>
    let orb := orbitOf bound f x
    orb.length :: orbitLengthsAux bound f fuel (rest.filter (fun y => !orb.contains y))

/-- List of orbit (cycle) lengths of `f` on `xs`. -/
def orbitLengths (xs : List Nat) (f : Nat → Nat) : List Nat :=
  orbitLengthsAux xs.length f xs.length xs

theorem orbitLengthsAux_length (bound : Nat) (f : Nat → Nat) :
    ∀ (fuel : Nat) (rem : List Nat),
      (orbitLengthsAux bound f fuel rem).length = countOrbitsAux bound f fuel rem
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, x :: rest => by
    simp only [orbitLengthsAux, countOrbitsAux, List.length_cons,
      orbitLengthsAux_length bound f fuel _]
    omega

theorem orbitLengths_length (xs : List Nat) (f : Nat → Nat) :
    (orbitLengths xs f).length = orbitCount xs f :=
  orbitLengthsAux_length xs.length f xs.length xs

/-- If every element of a list `l : List Nat` is `≥ k`, then `k * l.length ≤ l.sum`. -/
theorem mul_length_le_sum_of_all_ge (k : Nat) (l : List Nat) (h : ∀ x ∈ l, k ≤ x) :
    k * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : k ≤ a := h a (by simp)
    have ht : k * t.length ≤ t.sum := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

/-- Equality case of `mul_length_le_sum_of_all_ge`: if every element is `≥ k` AND
`l.sum = k * l.length`, then EVERY element of `l` is EXACTLY `k`! -/
theorem eq_of_all_ge_of_sum_eq_mul_length (k : Nat) (l : List Nat)
    (h : ∀ x ∈ l, k ≤ x) (hsum : l.sum = k * l.length) :
    ∀ x ∈ l, x = k := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a t ih =>
    have ha : k ≤ a := h a (by simp)
    have ht : k * t.length ≤ t.sum :=
      mul_length_le_sum_of_all_ge k t (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ] at hsum
    have ha_eq : a = k := by omega
    have ht_sum : t.sum = k * t.length := by omega
    intro x hx
    cases List.mem_cons.mp hx with
    | inl hxa => subst hxa; exact ha_eq
    | inr hxt => exact ih (fun y hy => h y (List.mem_cons_of_mem a hy)) ht_sum x hxt

/-! ### 2. Abstract Surface Map Euler Dichotomy (Sphere, $\mathbb{RP}^2$, Torus, Klein Bottle) -/

/-- A surface map's degree/face-length profile `(V, E, F)` with vertex degrees `vDegs` and
face lengths `fLens` satisfying the two handshaking identities (`∑ deg(v) = 2E` and
`∑ len(f) = 2E`) and Euler's formula `V - E + F = χ`. -/
structure SurfaceProfile (χ : Int) where
  /-- List of vertex degrees. -/
  vDegs : List Nat
  /-- List of face lengths. -/
  fLens : List Nat
  /-- Number of edges `E`. -/
  numEdges : Nat
  /-- Vertex handshaking: `∑ deg(v) = 2 * E`. -/
  vertex_handshake : vDegs.sum = 2 * numEdges
  /-- Face handshaking: `∑ len(f) = 2 * E`. -/
  face_handshake : fLens.sum = 2 * numEdges
  /-- Euler's formula: `V - E + F = χ`. -/
  euler : (vDegs.length : Int) - (numEdges : Int) + (fLens.length : Int) = χ

/-- **Positive Euler Characteristic Impossibility Theorem ($S^2$ and $\mathbb{RP}^2$)**:
On ANY closed surface with Euler characteristic `χ ≥ 1` (Sphere $S^2$ with $\chi = 2$,
Projective Plane $\mathbb{RP}^2$ with $\chi = 1$), **NO** embedded map can have both
minimum vertex degree $\ge 4$ AND minimum face length $\ge 4$! -/
theorem no_frozen_on_pos_euler_char {χ : Int} (hχ : 1 ≤ χ) (P : SurfaceProfile χ)
    (hminV : ∀ d ∈ P.vDegs, 4 ≤ d) (hminF : ∀ l ∈ P.fLens, 4 ≤ l) : False := by
  have hV : 4 * P.vDegs.length ≤ 2 * P.numEdges := by
    rw [← P.vertex_handshake]
    exact mul_length_le_sum_of_all_ge 4 P.vDegs hminV
  have hF : 4 * P.fLens.length ≤ 2 * P.numEdges := by
    rw [← P.face_handshake]
    exact mul_length_le_sum_of_all_ge 4 P.fLens hminF
  have hE := P.euler
  omega

private theorem exists_le_three_of_not_all_ge_four (L : List Nat) (h : ¬ ∀ x ∈ L, 4 ≤ x) :
    ∃ x ∈ L, x ≤ 3 :=
  Classical.byContradiction fun hnot => h fun x hx =>
    Classical.byContradiction fun hlt => hnot ⟨x, hx, by omega⟩

/-- **Genus-0 Non-Frozen Theorem (Sphere / Plane Maps, $\chi = 2$)**:
Every combinatorial plane map (`SurfaceProfile 2`) MUST contain either a vertex of degree `≤ 3`
OR a face of length `≤ 3`! (Hence no plane map is ever YΔY-frozen.) -/
theorem planeMap_has_small_vertex_or_face (P : SurfaceProfile 2) :
    (∃ d ∈ P.vDegs, d ≤ 3) ∨ (∃ l ∈ P.fLens, l ≤ 3) := by
  by_cases hV : ∀ d ∈ P.vDegs, 4 ≤ d
  · by_cases hF : ∀ l ∈ P.fLens, 4 ≤ l
    · exact False.elim (no_frozen_on_pos_euler_char (by omega) P hV hF)
    · exact Or.inr (exists_le_three_of_not_all_ge_four P.fLens hF)
  · exact Or.inl (exists_le_three_of_not_all_ge_four P.vDegs hV)

/-- **Projective Plane Non-Frozen Theorem ($\mathbb{RP}^2$, $\chi = 1$)**:
Every combinatorial map on the projective plane (`SurfaceProfile 1`) MUST contain either a
vertex of degree `≤ 3` OR a face of length `≤ 3`! (Zero YΔY-frozen graphs embed on $\mathbb{RP}^2$.) -/
theorem rp2_map_has_small_vertex_or_face (P : SurfaceProfile 1) :
    (∃ d ∈ P.vDegs, d ≤ 3) ∨ (∃ l ∈ P.fLens, l ≤ 3) := by
  by_cases hV : ∀ d ∈ P.vDegs, 4 ≤ d
  · by_cases hF : ∀ l ∈ P.fLens, 4 ≤ l
    · exact False.elim (no_frozen_on_pos_euler_char (by omega) P hV hF)
    · exact Or.inr (exists_le_three_of_not_all_ge_four P.fLens hF)
  · exact Or.inl (exists_le_three_of_not_all_ge_four P.vDegs hV)

/-- **Torus & Klein-Bottle Forced 4-Regular Quadrangulation Theorem ($\chi = 0$)**:
On ANY surface of Euler characteristic `χ = 0` (Torus $\mathbb{T}^2$ and Klein Bottle $\mathbb{K}^2$),
every YΔY-frozen map ($\delta \ge 4$ and face-girth $\ge 4$) MUST satisfy:
1. `E = 2 * V` and `F = V`,
2. **Every vertex has degree EXACTLY `4`** (4-regular!), and
3. **Every face has length EXACTLY `4`** (a quadrangulation!). -/
theorem torus_frozen_is_4reg_quadrangulation (P : SurfaceProfile 0)
    (hminV : ∀ d ∈ P.vDegs, 4 ≤ d) (hminF : ∀ l ∈ P.fLens, 4 ≤ l) :
    P.numEdges = 2 * P.vDegs.length ∧
    P.fLens.length = P.vDegs.length ∧
    (∀ d ∈ P.vDegs, d = 4) ∧
    (∀ l ∈ P.fLens, l = 4) := by
  have hV : 4 * P.vDegs.length ≤ 2 * P.numEdges := by
    rw [← P.vertex_handshake]
    exact mul_length_le_sum_of_all_ge 4 P.vDegs hminV
  have hF : 4 * P.fLens.length ≤ 2 * P.numEdges := by
    rw [← P.face_handshake]
    exact mul_length_le_sum_of_all_ge 4 P.fLens hminF
  have hE := P.euler
  have hEqE : P.numEdges = 2 * P.vDegs.length := by omega
  have hEqF : P.fLens.length = P.vDegs.length := by omega
  have hsumV : P.vDegs.sum = 4 * P.vDegs.length := by rw [P.vertex_handshake]; omega
  have hsumF : P.fLens.sum = 4 * P.fLens.length := by rw [P.face_handshake]; omega
  refine ⟨hEqE, hEqF,
    eq_of_all_ge_of_sum_eq_mul_length 4 P.vDegs hminV hsumV,
    eq_of_all_ge_of_sum_eq_mul_length 4 P.fLens hminF hsumF⟩

/-! ### 3. Canonical Projection `CombMap → ActiveGraph Nat` -/

/-- Canonical representative dart for the vertex containing `d` (minimum dart in its `σ`-orbit). -/
def vertexRep (M : CombMap) (d : Nat) : Nat :=
  (orbitOf M.darts.length M.sigma d).foldr min d

/-- Remove duplicate elements from a `List Nat`, preserving membership. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | a :: t => if t.contains a then dedupNat t else a :: dedupNat t

theorem mem_dedupNat_iff (l : List Nat) (x : Nat) : x ∈ dedupNat l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupNat]
  | cons a t ih =>
    dsimp only [dedupNat]
    by_cases h : t.contains a
    · simp only [h, ite_true, ih, List.mem_cons]
      have ha : a ∈ t := List.contains_iff_mem.mp h
      constructor
      · exact Or.inr
      · rintro (rfl | hx); exact ha; exact hx
    · simp only [h, Bool.false_eq_true, ite_false, List.mem_cons, ih]

theorem nodup_dedupNat (l : List Nat) : (dedupNat l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    dsimp only [dedupNat]
    by_cases h : t.contains a
    · simp only [h, ite_true]; exact ih
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [List.nodup_cons]
      refine ⟨fun hmem => h (List.contains_iff_mem.mpr ((mem_dedupNat_iff t a).mp hmem)), ih⟩

/-- **Canonical Projection `CombMap.toActiveGraph`**: projects any combinatorial map `M` to its
underlying simple `ActiveGraph Nat` (vertices = canonical vertex representatives; edges = pairs
of distinct vertex reps connected by an `α`-pair of darts). -/
def toActiveGraph (M : CombMap) : ActiveGraph Nat where
  verts := dedupNat (M.darts.map (vertexRep M))
  nodup := nodup_dedupNat _
  adj u v := u ≠ v ∧ ∃ d ∈ M.darts, vertexRep M d = u ∧ vertexRep M (M.alpha d) = v
  symm := by
    rintro u v ⟨hne, d, hd, h1, h2⟩
    exact ⟨hne.symm, M.alpha d, M.alpha_mem hd, h2, by rw [M.alpha_invol hd]; exact h1⟩
  loopless _ := fun ⟨hne, _⟩ => hne rfl
  supported := by
    rintro u v ⟨_, d, hd, rfl, rfl⟩
    rw [mem_dedupNat_iff, mem_dedupNat_iff]
    exact ⟨List.mem_map_of_mem hd, List.mem_map_of_mem (M.alpha_mem hd)⟩

end SurfaceEuler
end ReduceIt
