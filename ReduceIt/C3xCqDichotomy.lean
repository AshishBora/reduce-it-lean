/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt.Minors
import ReduceIt.PetersenFamily

/-!
# Exact $C_3 \square C_q$ Y-Δ Reducibility Dichotomy (`LEAN-C3XCQ`)

Machine-checks the exact Y-Δ / Δ-Y reducibility dichotomy for the toroidal prism family
$C_3 \square C_q$ ($q \ge 3$):

> **$C_3 \square C_q$ is Y-Δ-Y-reducible if and only if $q \le 5$.**
> For every $q \ge 6$, $C_3 \square C_q$ contains the Petersen graph as a minor and is therefore
> **not** Y-Δ-Y-reducible.

## Main results

1. **`c3xcq (q : Nat) : ActiveGraph Nat`**: Parametric definition of $C_3 \square C_q$ on
   vertices `0 .. 3*q - 1` where `3 * i + r` (`0 ≤ i < q`, `0 ≤ r < 3`) represents `(r, i)`.
2. **`c3xcq_minor_succ`** & **`c3xc6_isMinor_c3xcq`**: Inductive 3-matching contraction proving
   `IsMinor (c3xcq q) (c3xcq (q + 1))` for all `q ≥ 3`, and hence
   `∀ q, 6 ≤ q → IsMinor (c3xcq 6) (c3xcq q)`.
3. **`petersen_isMinor_c3xc6`** & **`c3xcq_not_reducible`**: Explicit 8-contraction +
   6-edge-deletion certificate proving `IsMinor (petersenGraph .petersen) (c3xcq 6)`, yielding
   `∀ q, 6 ≤ q → ¬ IsYDeltaReducible (c3xcq q)` via `not_reducible_of_petersen_minor`.
4. **`verifyMoves_sound`**, **`c3xc3_reducible`**, **`c3xc4_reducible`**, **`c3xc5_reducible`**:
   Sound executable Y-Δ / Δ-Y move-list verifier certifying reducibility of $C_3 \square C_3$
   (15 moves), $C_3 \square C_4$ (34 moves), and $C_3 \square C_5$ (61 moves).
5. **`c3xcq_dichotomy`**: `∀ q, 3 ≤ q → (IsYDeltaReducible (c3xcq q) ↔ q ≤ 5)`.
-/

set_option autoImplicit false

namespace ReduceIt

open ActiveGraph

/-! ### 1. Parametric Definition of $C_3 \square C_q$ -/

/-- Decidable adjacency of $C_3 \square C_q$ on vertices `0 .. 3*q - 1`.
Vertex `3 * i + r` (`0 ≤ i < q`, `0 ≤ r < 3`) represents `(r, i) ∈ C_3 × C_q`. -/
def c3xcqAdj (q u v : Nat) : Bool :=
  u < 3 * q && v < 3 * q && u != v &&
  ((u / 3 == v / 3) ||
   (u % 3 == v % 3 && ((u / 3 + 1) % q == v / 3 || (v / 3 + 1) % q == u / 3)))

private theorem c3xcqAdj_symm (q : Nat) {u v : Nat} (h : c3xcqAdj q u v = true) :
    c3xcqAdj q v u = true := by
  dsimp only [c3xcqAdj] at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨hu, hv⟩, hne⟩, htri | ⟨hmod, hcyc⟩⟩
  · exact ⟨⟨⟨hv, hu⟩, hne.symm⟩, Or.inl htri.symm⟩
  · exact ⟨⟨⟨hv, hu⟩, hne.symm⟩, Or.inr ⟨hmod.symm, hcyc.symm⟩⟩

private theorem c3xcqAdj_loopless (q u : Nat) : ¬ (c3xcqAdj q u u = true) := by
  intro h
  dsimp only [c3xcqAdj] at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.2 rfl

private theorem c3xcqAdj_supported (q : Nat) {u v : Nat} (h : c3xcqAdj q u v = true) :
    u ∈ List.range (3 * q) ∧ v ∈ List.range (3 * q) := by
  dsimp only [c3xcqAdj] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨List.mem_range.mpr h.1.1.1, List.mem_range.mpr h.1.1.2⟩

/-- The toroidal prism graph $C_3 \square C_q$ as an `ActiveGraph Nat`. -/
def c3xcq (q : Nat) : ActiveGraph Nat where
  verts := List.range (3 * q)
  nodup := List.nodup_range
  adj u v := c3xcqAdj q u v = true
  symm := c3xcqAdj_symm q
  loopless := c3xcqAdj_loopless q
  supported := c3xcqAdj_supported q

instance instDecidableAdjC3xCq (q : Nat) : ∀ u v, Decidable ((c3xcq q).adj u v) :=
  fun u v => inferInstanceAs (Decidable (c3xcqAdj q u v = true))

/-! ### 2. Inductive 3-Matching Contraction: `c3xcq q` is a Minor of `c3xcq (q + 1)` -/

private theorem succ_mod_eq_iff {q a b : Nat} (ha : a < q) (hb : b < q) :
    (a + 1) % q = b ↔ a + 1 = b ∨ (a + 1 = q ∧ b = 0) := by
  by_cases hlt : a + 1 < q
  · rw [Nat.mod_eq_of_lt hlt]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h1, _⟩)
      · exact h
      · omega
  · have heq : a + 1 = q := by omega
    rw [heq, Nat.mod_self]
    constructor
    · intro h; exact Or.inr ⟨rfl, h.symm⟩
    · rintro (h | ⟨_, h2⟩)
      · omega
      · exact h2.symm

private theorem c3xcq_adj_iff {q u v : Nat} (hu : u < 3 * q) (hv : v < 3 * q) :
    (c3xcq q).adj u v ↔
      u ≠ v ∧
      (u / 3 = v / 3 ∨
       (u % 3 = v % 3 ∧
        (u / 3 + 1 = v / 3 ∨ (u / 3 + 1 = q ∧ v / 3 = 0) ∨
         v / 3 + 1 = u / 3 ∨ (v / 3 + 1 = q ∧ u / 3 = 0)))) := by
  dsimp only [c3xcq, c3xcqAdj]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
  have hu3 : u / 3 < q := by omega
  have hv3 : v / 3 < q := by omega
  rw [succ_mod_eq_iff hu3 hv3, succ_mod_eq_iff hv3 hu3]
  constructor
  · rintro ⟨⟨⟨_, _⟩, hne⟩, h⟩
    refine ⟨hne, ?_⟩
    rcases h with htri | ⟨hmod, (h1 | h2) | (h3 | h4)⟩
    · exact Or.inl htri
    · exact Or.inr ⟨hmod, Or.inl h1⟩
    · exact Or.inr ⟨hmod, Or.inr (Or.inl h2)⟩
    · exact Or.inr ⟨hmod, Or.inr (Or.inr (Or.inl h3))⟩
    · exact Or.inr ⟨hmod, Or.inr (Or.inr (Or.inr h4))⟩
  · rintro ⟨hne, h⟩
    refine ⟨⟨⟨hu, hv⟩, hne⟩, ?_⟩
    rcases h with htri | ⟨hmod, h1 | h2 | h3 | h4⟩
    · exact Or.inl htri
    · exact Or.inr ⟨hmod, Or.inl (Or.inl h1)⟩
    · exact Or.inr ⟨hmod, Or.inl (Or.inr h2)⟩
    · exact Or.inr ⟨hmod, Or.inr (Or.inl h3)⟩
    · exact Or.inr ⟨hmod, Or.inr (Or.inr h4)⟩

private theorem mem_erase_of_nodup {α : Type} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) {x v : α} :
    x ∈ l.erase v ↔ x ≠ v ∧ x ∈ l := by
  constructor
  · intro h
    have hne : x ≠ v := by
      induction l with
      | nil => cases h
      | cons a t ih =>
        have hc := List.nodup_cons.mp hnd
        by_cases hav : a = v
        · subst hav
          simp only [List.erase_cons_head] at h
          intro heq; subst heq; exact hc.1 h
        · have hbeq : ¬ (a == v) = true := by simp [hav]
          simp only [List.erase_cons_tail hbeq] at h
          cases List.mem_cons.mp h with
          | inl hx => subst hx; exact hav
          | inr hx => exact ih hc.2 hx
    exact ⟨hne, List.mem_of_mem_erase h⟩
  · intro ⟨hne, hx⟩
    exact (List.mem_erase_of_ne hne).mpr hx

/-- **Inductive 3-Matching Contraction (`c3xcq_minor_succ`)**:
For every `q ≥ 3`, $C_3 \square C_q$ is a minor of $C_3 \square C_{q+1}$, obtained by contracting
the 3 matching edges between layer `q - 1` and layer `q`:
`(3*(q-1)+0, 3*q+0)`, `(3*(q-1)+1, 3*q+1)`, and `(3*(q-1)+2, 3*q+2)`. -/
theorem c3xcq_minor_succ (q : Nat) (hq : 3 ≤ q) :
    IsMinor (c3xcq q) (c3xcq (q + 1)) := by
  let G0 := c3xcq (q + 1)
  let a0 := 3 * (q - 1)
  let b0 := 3 * q
  let a1 := 3 * (q - 1) + 1
  let b1 := 3 * q + 1
  let a2 := 3 * (q - 1) + 2
  let b2 := 3 * q + 2
  have ha0 : a0 ∈ G0.verts := List.mem_range.mpr (by omega)
  have hab0 : a0 ≠ b0 := by omega
  have hadj0 : G0.adj a0 b0 := by
    rw [c3xcq_adj_iff (by omega) (by omega)]
    exact ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
  let G1 := G0.contractEdge a0 b0 ha0 hab0
  have ha1 : a1 ∈ G1.verts := by
    dsimp only [G1, contractEdge]
    rw [mem_erase_of_nodup G0.nodup]
    exact ⟨by omega, List.mem_range.mpr (by omega)⟩
  have hab1 : a1 ≠ b1 := by omega
  have hadj1 : G1.adj a1 b1 := by
    refine ⟨by omega, by omega, by omega, Or.inl ?_⟩
    rw [c3xcq_adj_iff (by omega) (by omega)]
    exact ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
  let G2 := G1.contractEdge a1 b1 ha1 hab1
  have ha2 : a2 ∈ G2.verts := by
    dsimp only [G2, G1, contractEdge]
    rw [mem_erase_of_nodup (G0.nodup.erase b0), mem_erase_of_nodup G0.nodup]
    exact ⟨by omega, by omega, List.mem_range.mpr (by omega)⟩
  have hab2 : a2 ≠ b2 := by omega
  have hadj2 : G2.adj a2 b2 := by
    refine ⟨by omega, by omega, by omega, Or.inl ⟨by omega, by omega, by omega, Or.inl ?_⟩⟩
    rw [c3xcq_adj_iff (by omega) (by omega)]
    exact ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
  let G3 := G2.contractEdge a2 b2 ha2 hab2
  refine ReflTransGen.head (MinorStep.contractEdge G0 a0 b0 ha0 hab0 hadj0) ?_
  refine ReflTransGen.head (MinorStep.contractEdge G1 a1 b1 ha1 hab1 hadj1) ?_
  refine ReflTransGen.head (MinorStep.contractEdge G2 a2 b2 ha2 hab2 hadj2) ?_
  refine ReflTransGen.single (MinorStep.iso (GraphIso.ofSameVerts ?_ ?_))
  · intro x
    dsimp only [G3, G2, G1, G0, contractEdge, c3xcq]
    rw [mem_erase_of_nodup ((List.nodup_range.erase b0).erase b1),
      mem_erase_of_nodup (List.nodup_range.erase b0), mem_erase_of_nodup List.nodup_range,
      List.mem_range, List.mem_range]
    omega
  · intro x y hx hy
    have hxv : x < 3 * q := by
      dsimp only [G3, G2, G1, G0, contractEdge, c3xcq] at hx
      rw [mem_erase_of_nodup ((List.nodup_range.erase b0).erase b1),
        mem_erase_of_nodup (List.nodup_range.erase b0), mem_erase_of_nodup List.nodup_range,
        List.mem_range] at hx
      omega
    have hyv : y < 3 * q := by
      dsimp only [G3, G2, G1, G0, contractEdge, c3xcq] at hy
      rw [mem_erase_of_nodup ((List.nodup_range.erase b0).erase b1),
        mem_erase_of_nodup (List.nodup_range.erase b0), mem_erase_of_nodup List.nodup_range,
        List.mem_range] at hy
      omega
    -- Characterize adjacency of `b0, b1, b2` in `G0 = c3xcq (q + 1)`
    have hb_adj : ∀ (r : Nat), r < 3 → ∀ z, z < 3 * (q + 1) →
        (G0.adj (3 * q + r) z ↔
          z ≠ 3 * q + r ∧
          (z / 3 = q ∨ (z % 3 = r ∧ (z / 3 = 0 ∨ z / 3 = q - 1)))) := by
      intro r hr z hz
      rw [c3xcq_adj_iff (by omega) hz]
      have hdiv : (3 * q + r) / 3 = q := by omega
      have hmod : (3 * q + r) % 3 = r := by omega
      rw [hdiv, hmod]
      constructor
      · rintro ⟨hne, htri | ⟨hm, h1 | h2 | h3 | h4⟩⟩
        · exact ⟨hne.symm, Or.inl htri.symm⟩
        · omega
        · exact ⟨hne.symm, Or.inr ⟨hm.symm, Or.inl h2.2⟩⟩
        · exact ⟨hne.symm, Or.inr ⟨hm.symm, Or.inr (by omega)⟩⟩
        · omega
      · rintro ⟨hne, htri | ⟨hm, h0 | hqm1⟩⟩
        · exact ⟨hne.symm, Or.inl htri.symm⟩
        · exact ⟨hne.symm, Or.inr ⟨hm.symm, Or.inr (Or.inl ⟨rfl, h0⟩)⟩⟩
        · exact ⟨hne.symm, Or.inr ⟨hm.symm, Or.inr (Or.inr (Or.inl (by omega)))⟩⟩
    have hxy0 : G0.adj x y ↔
        x ≠ y ∧
        (x / 3 = y / 3 ∨
         (x % 3 = y % 3 ∧ (x / 3 + 1 = y / 3 ∨ y / 3 + 1 = x / 3))) := by
      rw [c3xcq_adj_iff (by omega) (by omega)]
      omega
    have hxyq : (c3xcq q).adj x y ↔
        x ≠ y ∧
        (x / 3 = y / 3 ∨
         (x % 3 = y % 3 ∧
          (x / 3 + 1 = y / 3 ∨ (x / 3 + 1 = q ∧ y / 3 = 0) ∨
           y / 3 + 1 = x / 3 ∨ (y / 3 + 1 = q ∧ x / 3 = 0)))) :=
      c3xcq_adj_iff hxv hyv
    -- Unfold G3, G2, G1 adjacency for x, y < 3 * q
    dsimp only [G3, G2, G1, contractEdge]
    rw [hxyq]
    have hxb0 : x ≠ b0 := by omega
    have hyb0 : y ≠ b0 := by omega
    have hxb1 : x ≠ b1 := by omega
    have hyb1 : y ≠ b1 := by omega
    have hxb2 : x ≠ b2 := by omega
    have hyb2 : y ≠ b2 := by omega
    have hb1b2 : b1 ≠ b2 := by omega
    have hG0_b0y : G0.adj b0 y ↔ y % 3 = 0 ∧ (y / 3 = 0 ∨ y / 3 = q - 1) := by
      have h := hb_adj 0 (by omega) y (by omega); simp only [Nat.add_zero] at h; rw [h]; omega
    have hG0_b0x : G0.adj b0 x ↔ x % 3 = 0 ∧ (x / 3 = 0 ∨ x / 3 = q - 1) := by
      have h := hb_adj 0 (by omega) x (by omega); simp only [Nat.add_zero] at h; rw [h]; omega
    have hG0_b1y : G0.adj b1 y ↔ y % 3 = 1 ∧ (y / 3 = 0 ∨ y / 3 = q - 1) := by
      rw [hb_adj 1 (by omega) y (by omega)]; omega
    have hG0_b1x : G0.adj b1 x ↔ x % 3 = 1 ∧ (x / 3 = 0 ∨ x / 3 = q - 1) := by
      rw [hb_adj 1 (by omega) x (by omega)]; omega
    have hG0_b2y : G0.adj b2 y ↔ y % 3 = 2 ∧ (y / 3 = 0 ∨ y / 3 = q - 1) := by
      rw [hb_adj 2 (by omega) y (by omega)]; omega
    have hG0_b2x : G0.adj b2 x ↔ x % 3 = 2 ∧ (x / 3 = 0 ∨ x / 3 = q - 1) := by
      rw [hb_adj 2 (by omega) x (by omega)]; omega
    have hG0_b0b1 : G0.adj b0 b1 := by
      have h := hb_adj 0 (by omega) b1 (by omega); simp only [Nat.add_zero] at h
      exact h.mpr ⟨by omega, Or.inl (by omega)⟩
    have hG0_b0b2 : G0.adj b0 b2 := by
      have h := hb_adj 0 (by omega) b2 (by omega); simp only [Nat.add_zero] at h
      exact h.mpr ⟨by omega, Or.inl (by omega)⟩
    have hG0_b1b2 : G0.adj b1 b2 := by
      rw [hb_adj 1 (by omega) b2 (by omega)]; exact ⟨by omega, Or.inl (by omega)⟩
    have hb1b0 : b1 ≠ b0 := by omega
    have hb2b0 : b2 ≠ b0 := by omega
    have hba01 : b1 ≠ a0 := by omega
    have hba02 : b2 ≠ a0 := by omega
    have hba12 : b2 ≠ a1 := by omega
    simp only [hxb0, hyb0, hxb1, hyb1, hxb2, hyb2,
      hxb1.symm, hyb1.symm, hxb2.symm, hyb2.symm,
      hb1b0, hb2b0, hb1b2, hb1b2.symm, hba01, hba02, hba12,
      ne_eq, not_false_eq_true, true_and, and_true, false_and, or_false, false_or,
      hxy0, hG0_b0y, hG0_b0x, hG0_b1y, hG0_b1x, hG0_b2y, hG0_b2x,
      hG0_b0b1, hG0_b0b2, hG0_b1b2]
    constructor
    · rintro ⟨hxy, h⟩
      refine ⟨hxy, ?_⟩
      rcases h with
        ⟨_, ⟨_, ⟨_, h0⟩ | ⟨rfl, h0⟩ | ⟨rfl, h0⟩⟩ | ⟨rfl, h0 | rfl⟩ | ⟨rfl, h0 | rfl⟩⟩
        | ⟨rfl, (h0 | rfl) | rfl⟩
        | ⟨rfl, (h0 | rfl) | rfl⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · rintro ⟨hxy, htri | ⟨hmod, h1 | ⟨h2a, h2b⟩ | h3 | ⟨h4a, h4b⟩⟩⟩
      · exact ⟨hxy, Or.inl ⟨hxy, Or.inl ⟨hxy, Or.inl ⟨hxy, Or.inl htri⟩⟩⟩⟩
      · exact ⟨hxy, Or.inl ⟨hxy, Or.inl ⟨hxy, Or.inl ⟨hxy, Or.inr ⟨hmod, Or.inl h1⟩⟩⟩⟩⟩
      · have hxmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases hxmod with hm | hm | hm
        · have hxa : x = a0 := by omega
          exact ⟨hxy, Or.inl ⟨hxy, Or.inl ⟨hxy, Or.inr (Or.inl ⟨hxa, by omega, Or.inl h2b⟩)⟩⟩⟩
        · have hxa : x = a1 := by omega
          exact ⟨hxy, Or.inl ⟨hxy, Or.inr (Or.inl ⟨hxa, Or.inl ⟨by omega, Or.inl h2b⟩⟩)⟩⟩
        · have hxa : x = a2 := by omega
          exact ⟨hxy, Or.inr (Or.inl ⟨hxa, Or.inl (Or.inl ⟨by omega, Or.inl h2b⟩)⟩)⟩
      · exact ⟨hxy, Or.inl ⟨hxy, Or.inl ⟨hxy, Or.inl ⟨hxy, Or.inr ⟨hmod, Or.inr h3⟩⟩⟩⟩⟩
      · have hymod : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
        rcases hymod with hm | hm | hm
        · have hya : y = a0 := by omega
          exact ⟨hxy, Or.inl ⟨hxy, Or.inl ⟨hxy, Or.inr (Or.inr ⟨hya, by omega, Or.inl h4b⟩)⟩⟩⟩
        · have hya : y = a1 := by omega
          exact ⟨hxy, Or.inl ⟨hxy, Or.inr (Or.inr ⟨hya, Or.inl ⟨by omega, Or.inl h4b⟩⟩)⟩⟩
        · have hya : y = a2 := by omega
          exact ⟨hxy, Or.inr (Or.inr ⟨hya, Or.inl (Or.inl ⟨by omega, Or.inl h4b⟩)⟩)⟩

/-- For every `q ≥ 6`, $C_3 \square C_6$ is a minor of $C_3 \square C_q$. -/
theorem c3xc6_isMinor_c3xcq : ∀ q, 6 ≤ q → IsMinor (c3xcq 6) (c3xcq q) := by
  intro q hq
  induction q with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 5
    · subst hk; exact .refl
    · have hk6 : 6 ≤ k := by omega
      exact (c3xcq_minor_succ k (by omega)).trans (ih hk6)

/-! ### 3. Executable Graph Representation for Kernel-Checked Minor & Y-Δ Certificates -/

/-- Extensionality for `ActiveGraph` with identical vertex lists and logically equivalent adjacency. -/
private theorem activeGraph_ext {V : Type} {G H : ActiveGraph V}
    (hv : G.verts = H.verts) (ha : ∀ x y, G.adj x y ↔ H.adj x y) : G = H := by
  cases G with
  | mk verts nodup adj symm loopless supported =>
    cases H with
    | mk verts' nodup' adj' symm' loopless' supported' =>
      dsimp only at hv ha
      subst hv
      have hadj : adj = adj' := by
        funext x y; exact propext (ha x y)
      subst hadj
      rfl

/-- Concrete finite undirected graph on `Nat` stored as a vertex list and undirected edge list. -/
structure ExecGraph where
  /-- Active vertex list. -/
  verts : List Nat
  /-- Undirected edge list. -/
  edges : List (Nat × Nat)

namespace ExecGraph

/-- Boolean adjacency on `ExecGraph`. -/
def adj (g : ExecGraph) (u v : Nat) : Bool :=
  g.edges.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

/-- Check that every edge has distinct endpoints lying in `g.verts`. -/
def validEdges (g : ExecGraph) : Bool :=
  g.edges.all fun p => p.1 != p.2 && g.verts.contains p.1 && g.verts.contains p.2

/-- Check that `g.verts` has no duplicates. -/
def checkNodup : List Nat → Bool
  | [] => true
  | a :: t => !t.contains a && checkNodup t

theorem checkNodup_sound : ∀ {l : List Nat}, checkNodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [checkNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : a ∉ t := fun hmem => by
      have ht : t.contains a = true := List.contains_iff_mem.mpr hmem
      rw [h.1] at ht; cases ht
    exact List.nodup_cons.mpr ⟨hnot, checkNodup_sound h.2⟩

theorem adj_symm (g : ExecGraph) {u v : Nat} (h : g.adj u v = true) : g.adj v u = true := by
  simp only [adj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩

theorem adj_loopless (g : ExecGraph) (hval : g.validEdges = true) (u : Nat) :
    ¬ (g.adj u u = true) := by
  intro h
  simp only [adj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hv := List.all_eq_true.mp hval p hp
    simp only [Bool.and_eq_true, bne_iff_ne] at hv
    exact hv.1.1 (h1.trans h2.symm)
  · have hv := List.all_eq_true.mp hval p hp
    simp only [Bool.and_eq_true, bne_iff_ne] at hv
    exact hv.1.1 (h1.trans h2.symm)

theorem adj_supported (g : ExecGraph) (hval : g.validEdges = true) {u v : Nat}
    (h : g.adj u v = true) : u ∈ g.verts ∧ v ∈ g.verts := by
  simp only [adj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hv := List.all_eq_true.mp hval p hp
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hv
    exact ⟨hv.1.2, hv.2⟩
  · have hv := List.all_eq_true.mp hval p hp
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hv
    exact ⟨hv.2, hv.1.2⟩

/-- Convert a valid `ExecGraph` into an `ActiveGraph Nat`. -/
def toActiveGraph (g : ExecGraph) (hnd : g.verts.Nodup) (hval : g.validEdges = true) :
    ActiveGraph Nat where
  verts := g.verts
  nodup := hnd
  adj u v := g.adj u v = true
  symm := g.adj_symm
  loopless := g.adj_loopless hval
  supported := g.adj_supported hval

/-- Insert an undirected edge `{u, v}` if `u ≠ v` and not already present. -/
def addEdge (es : List (Nat × Nat)) (u v : Nat) : List (Nat × Nat) :=
  if u == v then es
  else if es.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) then es
  else (u, v) :: es

theorem adj_addEdge (es : List (Nat × Nat)) (u v x y : Nat) :
    ({ verts := [], edges := addEdge es u v } : ExecGraph).adj x y = true ↔
      ({ verts := [], edges := es } : ExecGraph).adj x y = true ∨
      (u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) := by
  dsimp only [addEdge]
  by_cases huv : u = v
  · subst huv; simp
  · have hbeq : (u == v) = false := by simp [huv]
    rw [hbeq]; simp only [Bool.false_eq_true, ite_false]
    by_cases hex : es.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) = true
    · rw [hex]; simp only [ite_true]
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact h
        · simp only [adj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hex ⊢
          rcases hex with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩
        · simp only [adj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hex ⊢
          rcases hex with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩
    · have hex' : es.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) = false := by
        cases h : es.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))
        · rfl
        · exact False.elim (hex h)
      rw [hex']; simp only [Bool.false_eq_true, ite_false, adj, List.any_cons, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h)
        · exact Or.inr ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨huv, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inl h
      · rintro (h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)

/-- Canonical `ExecGraph` representation of `c3xcq q`. -/
def ofC3xCq (q : Nat) : ExecGraph where
  verts := List.range (3 * q)
  edges :=
    (List.range q).flatMap fun i =>
      let ni := (i + 1) % q
      [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2), (3 * i, 3 * i + 2),
       (3 * i, 3 * ni), (3 * i + 1, 3 * ni + 1), (3 * i + 2, 3 * ni + 2)]

end ExecGraph

/-! ### 4. Explicit Petersen Minor in $C_3 \square C_6$ (`petersen_isMinor_c3xc6`) -/

/-- Atomic minor operation for executable certificate verification on `ExecGraph`. -/
inductive MinorOp where
  | contractEdge (a b : Nat)
  | deleteEdge (a b : Nat)

/-- Execute a `MinorOp` on an `ExecGraph`, returning the updated `ExecGraph` if valid. -/
def applyMinorOp (g : ExecGraph) : MinorOp → Option ExecGraph
  | .deleteEdge a b =>
    some {
      verts := g.verts
      edges := g.edges.filter fun p => !((p.1 == a && p.2 == b) || (p.1 == b && p.2 == a))
    }
  | .contractEdge a b =>
    if g.verts.contains a && a != b && g.adj a b then
      let es' := g.edges.foldl (fun acc p =>
        let u := if p.1 == b then a else p.1
        let v := if p.2 == b then a else p.2
        ExecGraph.addEdge acc u v) []
      some { verts := g.verts.erase b, edges := es' }
    else none

/-- Execute a list of `MinorOp`s on an `ExecGraph`. -/
def applyMinorOps : ExecGraph → List MinorOp → Option ExecGraph
  | g, [] => some g
  | g, op :: rest =>
    match applyMinorOp g op with
    | some g' => applyMinorOps g' rest
    | none => none

private theorem foldl_addEdge_adj (es : List (Nat × Nat)) (a b : Nat) (acc : List (Nat × Nat))
    (x y : Nat) :
    ({ verts := [], edges := es.foldl (fun acc p =>
        ExecGraph.addEdge acc (if p.1 == b then a else p.1) (if p.2 == b then a else p.2)) acc } :
        ExecGraph).adj x y = true ↔
      ({ verts := [], edges := acc } : ExecGraph).adj x y = true ∨
      ∃ p ∈ es,
        let u := if p.1 == b then a else p.1
        let v := if p.2 == b then a else p.2
        u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  induction es generalizing acc with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    rw [ExecGraph.adj_addEdge]
    constructor
    · rintro ((hacc | hp) | ⟨q, hq, h⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨p, Or.inl rfl, hp⟩
      · exact Or.inr ⟨q, Or.inr hq, h⟩
    · rintro (hacc | ⟨q, rfl | hq, h⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨q, hq, h⟩

private theorem applyMinorOp_sound {g g' : ExecGraph} {op : MinorOp}
    (hnd : g.verts.Nodup) (hval : g.validEdges = true)
    (happ : applyMinorOp g op = some g') :
    ∃ (hnd' : g'.verts.Nodup) (hval' : g'.validEdges = true),
      IsMinor (g'.toActiveGraph hnd' hval') (g.toActiveGraph hnd hval) := by
  cases op with
  | deleteEdge a b =>
    simp only [applyMinorOp, Option.some.injEq] at happ
    subst happ
    have hval' : (ExecGraph.mk g.verts
        (g.edges.filter (fun p =>
          !((p.1 == a && p.2 == b) || (p.1 == b && p.2 == a))))).validEdges = true := by
      simp only [ExecGraph.validEdges, List.all_eq_true, List.mem_filter]
      intro p ⟨hp, _⟩
      exact List.all_eq_true.mp hval p hp
    refine ⟨hnd, hval', ReflTransGen.head (MinorStep.delEdge (g.toActiveGraph hnd hval) a b) ?_⟩
    refine ReflTransGen.single (MinorStep.iso (GraphIso.ofSameVerts (fun _ => Iff.rfl) ?_))
    intro x y _ _
    dsimp only [ActiveGraph.deleteEdge, ExecGraph.toActiveGraph, ExecGraph.adj]
    simp only [List.any_eq_true, List.mem_filter, Bool.not_eq_true', Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    constructor
    · rintro ⟨⟨p, hp, hor⟩, hne⟩
      refine ⟨p, ⟨hp, ?_⟩, hor⟩
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · constructor
        · by_cases h1 : p.1 = a
          · right; intro h2; exact hne (Or.inl ⟨h1, h2⟩)
          · left; exact h1
        · by_cases h1 : p.1 = b
          · right; intro h2; exact hne (Or.inr ⟨h1, h2⟩)
          · left; exact h1
      · constructor
        · by_cases h1 : p.1 = a
          · right; intro h2; exact hne (Or.inr ⟨h2, h1⟩)
          · left; exact h1
        · by_cases h1 : p.1 = b
          · right; intro h2; exact hne (Or.inl ⟨h2, h1⟩)
          · left; exact h1
    · rintro ⟨p, ⟨hp, hnot1, hnot2⟩, hor⟩
      refine ⟨⟨p, hp, hor⟩, ?_⟩
      grind
  | contractEdge a b =>
    dsimp only [applyMinorOp] at happ
    split at happ
    · rename_i hcond
      simp only [Option.some.injEq] at happ
      subst happ
      simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨ha, hab⟩, hadj⟩
      have hnd' : (g.verts.erase b).Nodup := hnd.erase b
      -- Prove validEdges for contracted graph
      have hfold_val : ∀ (es acc : List (Nat × Nat)),
          (∀ p ∈ es, p.1 ∈ g.verts ∧ p.2 ∈ g.verts) →
          (∀ p ∈ acc, p.1 ≠ p.2 ∧ p.1 ∈ g.verts.erase b ∧ p.2 ∈ g.verts.erase b) →
          ∀ p ∈ es.foldl (fun acc p =>
            ExecGraph.addEdge acc (if p.1 == b then a else p.1) (if p.2 == b then a else p.2)) acc,
            p.1 ≠ p.2 ∧ p.1 ∈ g.verts.erase b ∧ p.2 ∈ g.verts.erase b := by
        intro es
        induction es with
        | nil => intro acc _ hacc; exact hacc
        | cons q rest ih =>
          intro acc hes hacc
          simp only [List.foldl_cons]
          apply ih
          · intro p hp; exact hes p (List.mem_cons_of_mem q hp)
          · intro p hp
            let u := if q.1 == b then a else q.1
            let v := if q.2 == b then a else q.2
            change p ∈ ExecGraph.addEdge acc u v at hp
            dsimp only [ExecGraph.addEdge] at hp
            by_cases huv : u = v
            · simp only [huv, beq_self_eq_true, ite_true] at hp
              exact hacc p hp
            · have hbeq : (u == v) = false := by simp [huv]
              simp only [hbeq, Bool.false_eq_true, ite_false] at hp
              split at hp
              · exact hacc p hp
              · cases List.mem_cons.mp hp with
                | inl heq =>
                  subst heq
                  have hq := hes q (by simp)
                  have hm1 : u ∈ g.verts.erase b := by
                    dsimp only [u]
                    by_cases h1 : q.1 = b
                    · simp [h1, (List.mem_erase_of_ne hab).mpr ha]
                    · simp [h1, (List.mem_erase_of_ne h1).mpr hq.1]
                  have hm2 : v ∈ g.verts.erase b := by
                    dsimp only [v]
                    by_cases h2 : q.2 = b
                    · simp [h2, (List.mem_erase_of_ne hab).mpr ha]
                    · simp [h2, (List.mem_erase_of_ne h2).mpr hq.2]
                  exact ⟨huv, hm1, hm2⟩
                | inr htail => exact hacc p htail
      have hval' : (ExecGraph.mk (g.verts.erase b)
          (g.edges.foldl (fun acc p =>
            ExecGraph.addEdge acc (if p.1 == b then a else p.1) (if p.2 == b then a else p.2)) [])).validEdges = true := by
        simp only [ExecGraph.validEdges, List.all_eq_true, Bool.and_eq_true, bne_iff_ne,
          List.contains_iff_mem]
        intro p hp
        have hes : ∀ q ∈ g.edges, q.1 ∈ g.verts ∧ q.2 ∈ g.verts := by
          intro q hq
          have hv := List.all_eq_true.mp hval q hq
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hv
          exact ⟨hv.1.2, hv.2⟩
        have ⟨h1, h2, h3⟩ := hfold_val g.edges [] hes (by intro _ h; cases h) p hp
        exact ⟨⟨h1, h2⟩, h3⟩
      refine ⟨hnd', hval',
        ReflTransGen.head (MinorStep.contractEdge (g.toActiveGraph hnd hval) a b ha hab hadj) ?_⟩
      refine ReflTransGen.single (MinorStep.iso (GraphIso.ofSameVerts (fun _ => Iff.rfl) ?_))
      intro x y hx hy
      dsimp only [ActiveGraph.contractEdge, ExecGraph.toActiveGraph] at hx hy ⊢
      have hxb : x ≠ b := (mem_erase_of_nodup hnd).mp hx |>.1
      have hyb : y ≠ b := (mem_erase_of_nodup hnd).mp hy |>.1
      change (x ≠ b ∧ y ≠ b ∧ x ≠ y ∧
        (g.adj x y = true ∨ (x = a ∧ g.adj b y = true) ∨ (y = a ∧ g.adj b x = true))) ↔
        ({ verts := [], edges := g.edges.foldl (fun acc p =>
            ExecGraph.addEdge acc (if p.1 == b then a else p.1) (if p.2 == b then a else p.2)) [] } :
          ExecGraph).adj x y = true
      rw [foldl_addEdge_adj]
      simp only [ExecGraph.adj, List.any_nil, Bool.false_eq_true, false_or,
        List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨_, _, hxy, ⟨p, hp, hor⟩ | ⟨rfl, p, hp, hor⟩ | ⟨rfl, p, hp, hor⟩⟩
        · refine ⟨p, hp, ?_⟩
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hxb, hyb, hxy]
          · simp [hxb, hyb, hxy.symm]
        · refine ⟨p, hp, ?_⟩
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hyb, hxy]
          · simp [hyb, hxy.symm]
        · refine ⟨p, hp, ?_⟩
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hxb, hxy.symm]
          · simp [hxb, hxy]
      · rintro ⟨p, hp, hne, hor⟩
        have hxy : x ≠ y := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm
        refine ⟨hxb, hyb, hxy, ?_⟩
        by_cases hp1 : p.1 = b <;> by_cases hp2 : p.2 = b
        · simp [hp1, hp2] at hne
        · simp only [hp1, ite_true, hp2, ite_false] at hor
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, p, hp, Or.inl ⟨hp1, rfl⟩⟩)
          · exact Or.inr (Or.inr ⟨rfl, p, hp, Or.inl ⟨hp1, rfl⟩⟩)
        · simp only [hp1, hp2, ite_true, ite_false] at hor
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨rfl, p, hp, Or.inr ⟨rfl, hp2⟩⟩)
          · exact Or.inr (Or.inl ⟨rfl, p, hp, Or.inr ⟨rfl, hp2⟩⟩)
        · simp only [hp1, hp2, ite_false] at hor
          exact Or.inl ⟨p, hp, by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    · cases happ

private theorem applyMinorOps_sound {g g' : ExecGraph} {ops : List MinorOp}
    (hnd : g.verts.Nodup) (hval : g.validEdges = true)
    (happ : applyMinorOps g ops = some g') :
    ∃ (hnd' : g'.verts.Nodup) (hval' : g'.validEdges = true),
      IsMinor (g'.toActiveGraph hnd' hval') (g.toActiveGraph hnd hval) := by
  induction ops generalizing g with
  | nil =>
    simp only [applyMinorOps, Option.some.injEq] at happ
    subst happ
    exact ⟨hnd, hval, .refl⟩
  | cons op rest ih =>
    simp only [applyMinorOps] at happ
    cases h1 : applyMinorOp g op with
    | none => rw [h1] at happ; cases happ
    | some g1 =>
      rw [h1] at happ
      rcases applyMinorOp_sound hnd hval h1 with ⟨hnd1, hval1, hm1⟩
      rcases ih hnd1 hval1 happ with ⟨hnd', hval', hm2⟩
      exact ⟨hnd', hval', hm1.trans hm2⟩

/-- Explicit 8-contraction + 6-edge-deletion sequence taking `c3xcq 6` (18v) to the Petersen graph (10v). -/
def c3xc6ToPetersenOps : List MinorOp :=
  [ .contractEdge 6 9,
    .contractEdge 2 17,
    .contractEdge 4 7,
    .contractEdge 4 8,
    .contractEdge 11 14,
    .contractEdge 6 10,
    .contractEdge 3 6,
    .contractEdge 11 12,
    .deleteEdge 0 2,
    .deleteEdge 1 2,
    .deleteEdge 2 11,
    .deleteEdge 3 4,
    .deleteEdge 3 11,
    .deleteEdge 15 16 ]

/-- Forward map from surviving vertices `{0,1,2,3,4,5,11,13,15,16}` to `petersenGraph .petersen` (`0..9`). -/
private def c3xc6ToPetersenToList : List Nat :=
  [0, 6, 8, 7, 2, 3, 0, 0, 0, 0, 0, 9, 0, 4, 0, 5, 1]

/-- Inverse map from `petersenGraph .petersen` (`0..9`) to surviving vertices of `c3xcq 6`. -/
private def c3xc6ToPetersenInvList : List Nat :=
  [0, 16, 4, 5, 13, 15, 1, 3, 2, 11]

/-- **Petersen Minor in $C_3 \square C_6$ (`petersen_isMinor_c3xc6`)**:
$P_{10}$ is a graph minor of $C_3 \square C_6$ (8 contractions, 6 edge deletions, and relabeling). -/
theorem petersen_isMinor_c3xc6 : IsMinor (petersenGraph .petersen) (c3xcq 6) := by
  let g0 := ExecGraph.ofC3xCq 6
  have hnd0 : g0.verts.Nodup := ExecGraph.checkNodup_sound (by decide)
  have hval0 : g0.validEdges = true := by decide
  have hiso0 : GraphIso (c3xcq 6) (g0.toActiveGraph hnd0 hval0) :=
    GraphIso.ofSameVerts (fun _ => Iff.rfl) (by
      have h : ∀ u ∈ List.range 18, ∀ v ∈ List.range 18, c3xcqAdj 6 u v = g0.adj u v := by decide
      intro u v hu hv
      dsimp only [c3xcq, ExecGraph.toActiveGraph]
      rw [h u hu v hv])
  -- Run the 14 minor operations
  cases happ : applyMinorOps g0 c3xc6ToPetersenOps with
  | none =>
    have hsome : (applyMinorOps g0 c3xc6ToPetersenOps).isSome = true := by decide
    rw [happ] at hsome
    cases hsome
  | some g1 =>
    rcases applyMinorOps_sound hnd0 hval0 happ with ⟨hnd1, hval1, hm1⟩
    have hcheck : checkIso g1.verts (List.range 10) g1.adj (petersenAdj .petersen)
        c3xc6ToPetersenToList c3xc6ToPetersenInvList = true := by
      have h : (match applyMinorOps g0 c3xc6ToPetersenOps with
        | some g => checkIso g.verts (List.range 10) g.adj (petersenAdj .petersen)
            c3xc6ToPetersenToList c3xc6ToPetersenInvList
        | none => false) = true := by decide
      rw [happ] at h
      exact h
    simp only [checkIso, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
      beq_iff_eq] at hcheck
    rcases hcheck with ⟨⟨h1, h2⟩, h3⟩
    have hiso1 : GraphIso (g1.toActiveGraph hnd1 hval1) (petersenGraph .petersen) :=
      { toFun := fun u => c3xc6ToPetersenToList.getD u 0
        invFun := fun w => c3xc6ToPetersenInvList.getD w 0
        left_inv := fun hu => (h1 _ hu).2
        right_inv := fun hw => (h2 _ hw).2
        map_mem := fun hu => (h1 _ hu).1
        inv_mem := fun hw => (h2 _ hw).1
        map_adj := fun hu hv => by
          dsimp only [ExecGraph.toActiveGraph, petersenGraph]
          rw [h3 _ hu _ hv] }
    exact (ReflTransGen.single (MinorStep.iso hiso0)).trans
      (hm1.trans (ReflTransGen.single (MinorStep.iso hiso1)))

/-- **Irreducibility for ALL $q \ge 6$ (`c3xcq_not_reducible`)**:
Every $C_3 \square C_q$ with $q \ge 6$ contains the Petersen graph as a minor and is therefore
**not** Y-Δ-Y-reducible. -/
theorem c3xcq_not_reducible (q : Nat) (hq : 6 ≤ q) : ¬ IsYDeltaReducible (c3xcq q) :=
  not_reducible_of_petersen_minor ((c3xc6_isMinor_c3xcq q hq).trans petersen_isMinor_c3xc6)

/-! ### 5. Sound Executable Y-Δ / Δ-Y Move Verifier & Reducibility for $q \in \{3, 4, 5\}$ -/

/-- One atomic Y-Δ / Δ-Y move in an executable reduction certificate. -/
inductive YDeltaMove where
  | iso (v : Nat)
  | dead (v a : Nat)
  | series (v a b : Nat)
  | yd (v a b c : Nat)
  | dy (w a b c : Nat)

/-- Check that `S` is the exact neighbor list of `v` in `g`. -/
def checkExactNeighbors (g : ExecGraph) (v : Nat) (S : List Nat) : Bool :=
  g.verts.all fun u => g.adj v u == S.contains u

private theorem checkExactNeighbors_sound {g : ExecGraph} {v : Nat} {S : List Nat}
    (hnd : g.verts.Nodup) (hval : g.validEdges = true)
    (hcheck : checkExactNeighbors g v S = true)
    (hS : ∀ u ∈ S, u ∈ g.verts) :
    (g.toActiveGraph hnd hval).HasExactNeighbors v S := by
  intro u
  have hall := List.all_eq_true.mp hcheck
  by_cases hu : u ∈ g.verts
  · have h := hall u hu
    simp only [beq_iff_eq] at h
    dsimp only [ExecGraph.toActiveGraph]
    rw [h]
    exact List.contains_iff_mem
  · constructor
    · intro hadj
      exact False.elim (hu ((g.adj_supported hval hadj).2))
    · intro hmem
      exact False.elim (hu (hS u hmem))

/-- Execute one `YDeltaMove` on an `ExecGraph`, checking all side conditions. -/
def stepMove (g : ExecGraph) : YDeltaMove → Option ExecGraph
  | .iso v =>
    if g.verts.contains v && checkExactNeighbors g v [] then
      some { verts := g.verts.erase v,
             edges := g.edges.filter fun p => p.1 != v && p.2 != v }
    else none
  | .dead v a =>
    if g.verts.contains v && g.verts.contains a && checkExactNeighbors g v [a] then
      some { verts := g.verts.erase v,
             edges := g.edges.filter fun p => p.1 != v && p.2 != v }
    else none
  | .series v a b =>
    if g.verts.contains v && g.verts.contains a && g.verts.contains b &&
       a != b && checkExactNeighbors g v [a, b] then
      let es0 := g.edges.filter fun p => p.1 != v && p.2 != v
      some { verts := g.verts.erase v,
             edges := ExecGraph.addEdge es0 a b }
    else none
  | .yd v a b c =>
    if g.verts.contains v && g.verts.contains a && g.verts.contains b && g.verts.contains c &&
       a != b && b != c && c != a && checkExactNeighbors g v [a, b, c] then
      let es0 := g.edges.filter fun p => p.1 != v && p.2 != v
      let es1 := ExecGraph.addEdge es0 a b
      let es2 := ExecGraph.addEdge es1 b c
      let es3 := ExecGraph.addEdge es2 c a
      some { verts := g.verts.erase v, edges := es3 }
    else none
  | .dy w a b c =>
    if !g.verts.contains w && g.verts.contains a && g.verts.contains b && g.verts.contains c &&
       g.adj a b && g.adj b c && g.adj c a then
      let inTri (u : Nat) := u == a || u == b || u == c
      let es0 := g.edges.filter fun p => !(inTri p.1 && inTri p.2)
      some { verts := w :: g.verts,
             edges := (w, a) :: (w, b) :: (w, c) :: es0 }
    else none

/-- Execute a list of `YDeltaMove`s and verify that the final graph is empty (`verts = []`). -/
def verifyMoves : ExecGraph → List YDeltaMove → Bool
  | g, [] => g.verts.isEmpty
  | g, m :: rest =>
    match stepMove g m with
    | some g' => verifyMoves g' rest
    | none => false

private theorem adj_filter_ne (es : List (Nat × Nat)) (v x y : Nat) :
    ({ verts := [], edges := es.filter fun p => p.1 != v && p.2 != v } : ExecGraph).adj x y = true ↔
      x ≠ v ∧ y ≠ v ∧ ({ verts := [], edges := es } : ExecGraph).adj x y = true := by
  simp only [ExecGraph.adj, List.any_eq_true, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨p, ⟨hp, h1, h2⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨h1, h2, p, hp, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨h2, h1, p, hp, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨hxv, hyv, p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨p, ⟨hp, hxv, hyv⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨p, ⟨hp, hyv, hxv⟩, Or.inr ⟨rfl, rfl⟩⟩

private theorem validEdges_addEdge {vs : List Nat} {es : List (Nat × Nat)} {a b : Nat}
    (hval : ({ verts := vs, edges := es } : ExecGraph).validEdges = true)
    (ha : a ∈ vs) (hb : b ∈ vs) :
    ({ verts := vs, edges := ExecGraph.addEdge es a b } : ExecGraph).validEdges = true := by
  dsimp only [ExecGraph.addEdge]
  by_cases hab : a = b
  · subst hab; simp [hval]
  · have hbeq : (a == b) = false := by simp [hab]
    rw [hbeq]; simp only [Bool.false_eq_true, ite_false]
    split
    · exact hval
    · simp only [ExecGraph.validEdges, List.all_cons, Bool.and_eq_true, bne_iff_ne,
        List.contains_iff_mem]
      exact ⟨⟨⟨hab, ha⟩, hb⟩, hval⟩

private theorem stepMove_sound {g g' : ExecGraph} {m : YDeltaMove}
    (hnd : g.verts.Nodup) (hval : g.validEdges = true)
    (hstep : stepMove g m = some g') :
    ∃ (hnd' : g'.verts.Nodup) (hval' : g'.validEdges = true),
      YDeltaStep (g.toActiveGraph hnd hval) (g'.toActiveGraph hnd' hval') := by
  cases m with
  | iso v =>
    dsimp only [stepMove] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
      have hN := checkExactNeighbors_sound hnd hval hcond.2 (by intro _ h; cases h)
      have hnd' : (g.verts.erase v).Nodup := hnd.erase v
      have hval' : (ExecGraph.mk (g.verts.erase v)
          (g.edges.filter (fun p => p.1 != v && p.2 != v))).validEdges = true := by
        simp only [ExecGraph.validEdges, List.all_eq_true, List.mem_filter, Bool.and_eq_true,
          bne_iff_ne, List.contains_iff_mem]
        intro p ⟨hp, h1, h2⟩
        have hv := List.all_eq_true.mp hval p hp
        simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at hv
        exact ⟨⟨hv.1.1, (List.mem_erase_of_ne h1).mpr hv.1.2⟩, (List.mem_erase_of_ne h2).mpr hv.2⟩
      refine ⟨hnd', hval', ?_⟩
      have heq : (g.toActiveGraph hnd hval).deleteVertex v =
          (ExecGraph.mk (g.verts.erase v)
             (g.edges.filter (fun p => p.1 != v && p.2 != v))).toActiveGraph hnd' hval' := by
        apply activeGraph_ext
        · rfl
        · intro x y
          exact (adj_filter_ne g.edges v x y).symm
      rw [← heq]
      exact YDeltaStep.isolated (g.toActiveGraph hnd hval) v hcond.1 hN
    · cases hstep
  | dead v a =>
    dsimp only [stepMove] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
      have hN := checkExactNeighbors_sound hnd hval hcond.2 (by
        intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact hcond.1.2)
      have hnd' : (g.verts.erase v).Nodup := hnd.erase v
      have hval' : (ExecGraph.mk (g.verts.erase v)
          (g.edges.filter (fun p => p.1 != v && p.2 != v))).validEdges = true := by
        simp only [ExecGraph.validEdges, List.all_eq_true, List.mem_filter, Bool.and_eq_true,
          bne_iff_ne, List.contains_iff_mem]
        intro p ⟨hp, h1, h2⟩
        have hv := List.all_eq_true.mp hval p hp
        simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at hv
        exact ⟨⟨hv.1.1, (List.mem_erase_of_ne h1).mpr hv.1.2⟩, (List.mem_erase_of_ne h2).mpr hv.2⟩
      refine ⟨hnd', hval', ?_⟩
      have heq : (g.toActiveGraph hnd hval).deleteVertex v =
          (ExecGraph.mk (g.verts.erase v)
             (g.edges.filter (fun p => p.1 != v && p.2 != v))).toActiveGraph hnd' hval' := by
        apply activeGraph_ext
        · rfl
        · intro x y
          exact (adj_filter_ne g.edges v x y).symm
      rw [← heq]
      exact YDeltaStep.deadEnd (g.toActiveGraph hnd hval) v a hcond.1.1 hN
    · cases hstep
  | series v a b =>
    dsimp only [stepMove] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨hv, ha⟩, hb⟩, hab⟩, hNchk⟩
      have hN := checkExactNeighbors_sound hnd hval hNchk (by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> assumption)
      have hnd' : (g.verts.erase v).Nodup := hnd.erase v
      have hSsub := hasExactNeighbors_subset_erase hN
      have ha' : a ∈ g.verts.erase v := hSsub a (by simp)
      have hb' : b ∈ g.verts.erase v := hSsub b (by simp)
      have hval0 : (ExecGraph.mk (g.verts.erase v)
          (g.edges.filter (fun p => p.1 != v && p.2 != v))).validEdges = true := by
        simp only [ExecGraph.validEdges, List.all_eq_true, List.mem_filter, Bool.and_eq_true,
          bne_iff_ne, List.contains_iff_mem]
        intro p ⟨hp, h1, h2⟩
        have hvp := List.all_eq_true.mp hval p hp
        simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at hvp
        exact ⟨⟨hvp.1.1, (List.mem_erase_of_ne h1).mpr hvp.1.2⟩, (List.mem_erase_of_ne h2).mpr hvp.2⟩
      have hval' := validEdges_addEdge hval0 ha' hb'
      refine ⟨hnd', hval', ?_⟩
      have heq : (g.toActiveGraph hnd hval).deleteVertexAndConnect v [a, b] hSsub =
          (ExecGraph.mk (g.verts.erase v)
             (ExecGraph.addEdge (g.edges.filter (fun p => p.1 != v && p.2 != v)) a b)).toActiveGraph hnd' hval' := by
        apply activeGraph_ext
        · rfl
        · intro x y
          dsimp only [deleteVertexAndConnect, ExecGraph.toActiveGraph]
          change ((x ≠ v ∧ y ≠ v ∧ g.adj x y = true) ∨ (x ≠ y ∧ x ∈ [a, b] ∧ y ∈ [a, b])) ↔
            ({ verts := [], edges := ExecGraph.addEdge (g.edges.filter (fun p => p.1 != v && p.2 != v)) a b } :
              ExecGraph).adj x y = true
          rw [ExecGraph.adj_addEdge, adj_filter_ne]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | ⟨hne, hx, hy⟩)
            · exact Or.inl h
            · refine Or.inr ⟨hab, ?_⟩
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact False.elim (hne rfl)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact False.elim (hne rfl)
          · rintro (h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hab, Or.inl rfl, Or.inr rfl⟩
            · exact Or.inr ⟨hab.symm, Or.inr rfl, Or.inl rfl⟩
      rw [← heq]
      exact YDeltaStep.series (g.toActiveGraph hnd hval) v a b hv hab hN
    · cases hstep
  | yd v a b c =>
    dsimp only [stepMove] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hv, ha⟩, hb⟩, hc⟩, hab⟩, hbc⟩, hca⟩, hNchk⟩
      have hN := checkExactNeighbors_sound hnd hval hNchk (by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;> assumption)
      have hnd' : (g.verts.erase v).Nodup := hnd.erase v
      have hSsub := hasExactNeighbors_subset_erase hN
      have ha' : a ∈ g.verts.erase v := hSsub a (by simp)
      have hb' : b ∈ g.verts.erase v := hSsub b (by simp)
      have hc' : c ∈ g.verts.erase v := hSsub c (by simp)
      have hval0 : (ExecGraph.mk (g.verts.erase v)
          (g.edges.filter (fun p => p.1 != v && p.2 != v))).validEdges = true := by
        simp only [ExecGraph.validEdges, List.all_eq_true, List.mem_filter, Bool.and_eq_true,
          bne_iff_ne, List.contains_iff_mem]
        intro p ⟨hp, h1, h2⟩
        have hvp := List.all_eq_true.mp hval p hp
        simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at hvp
        exact ⟨⟨hvp.1.1, (List.mem_erase_of_ne h1).mpr hvp.1.2⟩, (List.mem_erase_of_ne h2).mpr hvp.2⟩
      have hval1 := validEdges_addEdge hval0 ha' hb'
      have hval2 := validEdges_addEdge hval1 hb' hc'
      have hval' := validEdges_addEdge hval2 hc' ha'
      refine ⟨hnd', hval', ?_⟩
      let es0 := g.edges.filter (fun p => p.1 != v && p.2 != v)
      let es3 := ExecGraph.addEdge (ExecGraph.addEdge (ExecGraph.addEdge es0 a b) b c) c a
      have heq : (g.toActiveGraph hnd hval).deleteVertexAndConnect v [a, b, c] hSsub =
          (ExecGraph.mk (g.verts.erase v) es3).toActiveGraph hnd' hval' := by
        apply activeGraph_ext
        · rfl
        · intro x y
          dsimp only [deleteVertexAndConnect, ExecGraph.toActiveGraph]
          change ((x ≠ v ∧ y ≠ v ∧ g.adj x y = true) ∨ (x ≠ y ∧ x ∈ [a, b, c] ∧ y ∈ [a, b, c])) ↔
            ({ verts := [], edges := es3 } : ExecGraph).adj x y = true
          dsimp only [es3, es0]
          rw [ExecGraph.adj_addEdge, ExecGraph.adj_addEdge, ExecGraph.adj_addEdge, adj_filter_ne]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | ⟨hne, hx, hy⟩)
            · exact Or.inl (Or.inl (Or.inl h))
            · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact False.elim (hne rfl)
              · exact Or.inl (Or.inl (Or.inr ⟨hab, Or.inl ⟨rfl, rfl⟩⟩))
              · exact Or.inr ⟨hca, Or.inr ⟨rfl, rfl⟩⟩
              · exact Or.inl (Or.inl (Or.inr ⟨hab, Or.inr ⟨rfl, rfl⟩⟩))
              · exact False.elim (hne rfl)
              · exact Or.inl (Or.inr ⟨hbc, Or.inl ⟨rfl, rfl⟩⟩)
              · exact Or.inr ⟨hca, Or.inl ⟨rfl, rfl⟩⟩
              · exact Or.inl (Or.inr ⟨hbc, Or.inr ⟨rfl, rfl⟩⟩)
              · exact False.elim (hne rfl)
          · rintro (((h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
                    ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
            · exact Or.inr ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
            · exact Or.inr ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
            · exact Or.inr ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
            · exact Or.inr ⟨hca, Or.inr (Or.inr rfl), Or.inl rfl⟩
            · exact Or.inr ⟨hca.symm, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      rw [← heq]
      exact YDeltaStep.wyeDelta (g.toActiveGraph hnd hval) v a b c hv hab hbc hca hN
    · cases hstep
  | dy w a b c =>
    dsimp only [stepMove] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨hw', ha⟩, hb⟩, hc⟩, hab⟩, hbc⟩, hca⟩
      have hw : w ∉ g.verts := fun hmem => by
        have ht : g.verts.contains w = true := List.contains_iff_mem.mpr hmem
        rw [hw'] at ht; cases ht
      have hnd' : (w :: g.verts).Nodup := List.nodup_cons.mpr ⟨hw, hnd⟩
      have hwa : w ≠ a := fun h => hw (h ▸ ha)
      have hwb : w ≠ b := fun h => hw (h ▸ hb)
      have hwc : w ≠ c := fun h => hw (h ▸ hc)
      let inTri (u : Nat) := u == a || u == b || u == c
      have hval' : (ExecGraph.mk (w :: g.verts)
          ((w, a) :: (w, b) :: (w, c) ::
            (g.edges.filter (fun p => !(inTri p.1 && inTri p.2))))).validEdges = true := by
        simp only [ExecGraph.validEdges, List.all_cons, List.all_eq_true, List.mem_filter,
          Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem, List.mem_cons]
        refine ⟨⟨⟨hwa, Or.inl trivial⟩, Or.inr ha⟩, ⟨⟨hwb, Or.inl trivial⟩, Or.inr hb⟩,
          ⟨⟨hwc, Or.inl trivial⟩, Or.inr hc⟩, ?_⟩
        intro p ⟨hp, _⟩
        have hvp := List.all_eq_true.mp hval p hp
        simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at hvp
        exact ⟨⟨hvp.1.1, Or.inr hvp.1.2⟩, Or.inr hvp.2⟩
      refine ⟨hnd', hval',
        YDeltaStep.deltaWye (g.toActiveGraph hnd hval) _ w a b c hw ha hb hc hab hbc hca rfl ?_⟩
      intro x y
      dsimp only [ExecGraph.toActiveGraph, ExecGraph.adj]
      simp only [List.any_cons, List.any_eq_true, List.mem_filter, Bool.or_eq_true,
        Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq,
        List.mem_cons, List.not_mem_nil, or_false]
      have hinTri : ∀ u, inTri u = true ↔ u = a ∨ u = b ∨ u = c := by
        intro u; simp [inTri, or_assoc]
      have hnotTri : ∀ u, inTri u = false ↔ ¬ (u = a ∨ u = b ∨ u = c) := by
        intro u
        rw [← hinTri u]
        cases inTri u <;> simp
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
                (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨p, ⟨hp, hnt⟩, hor⟩)
        · exact Or.inl ⟨rfl, Or.inl rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
        · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
        · exact Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
        · refine Or.inr (Or.inr ⟨⟨p, hp, hor⟩, ?_⟩)
          rintro ⟨hx, hy⟩
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hnt with h | h
            · exact (hnotTri _).mp h hx
            · exact (hnotTri _).mp h hy
          · rcases hnt with h | h
            · exact (hnotTri _).mp h hy
            · exact (hnotTri _).mp h hx
      · rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨⟨p, hp, hor⟩, hnt⟩)
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
        · refine Or.inr (Or.inr (Or.inr ⟨p, ⟨hp, ?_⟩, hor⟩))
          by_cases h1 : inTri p.1 = true
          · right
            rw [hnotTri]
            intro h2
            rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnt ⟨(hinTri _).mp h1, h2⟩
            · exact hnt ⟨h2, (hinTri _).mp h1⟩
          · left
            cases h : inTri p.1
            · exact h
            · exact False.elim (h1 h)
    · cases hstep

/-- **Soundness of the executable Y-Δ / Δ-Y move verifier (`verifyMoves_sound`)**:
If `verifyMoves g moves = true`, then `g.toActiveGraph` is Y-Δ-Y-reducible! -/
theorem verifyMoves_sound {g : ExecGraph} {moves : List YDeltaMove}
    (hnd : g.verts.Nodup) (hval : g.validEdges = true)
    (hver : verifyMoves g moves = true) :
    IsYDeltaReducible (g.toActiveGraph hnd hval) := by
  induction moves generalizing g with
  | nil =>
    simp only [verifyMoves, List.isEmpty_iff] at hver
    have heq : g.toActiveGraph hnd hval = ActiveGraph.empty := by
      apply activeGraph_ext hver
      intro x y
      constructor
      · intro h
        have hx := (g.adj_supported hval h).1
        rw [hver] at hx
        cases hx
      · intro h; cases h
    rw [heq]
    exact .refl
  | cons m rest ih =>
    simp only [verifyMoves] at hver
    cases hstep : stepMove g m with
    | none => rw [hstep] at hver; cases hver
    | some g' =>
      rw [hstep] at hver
      rcases stepMove_sound hnd hval hstep with ⟨hnd', hval', hy⟩
      exact ReflTransGen.head hy (ih hnd' hval' hver)

/-- Explicit 15-move Y-Δ / Δ-Y reduction witness for $C_3 \square C_3$ (9 vertices). -/
def c3xc3Moves : List YDeltaMove :=
  [ .dy 9 0 1 2, .yd 0 3 6 9, .yd 1 4 7 9, .yd 2 5 8 9,
    .dy 10 3 4 5, .yd 3 6 9 10, .yd 4 7 9 10, .yd 5 8 9 10,
    .dy 11 6 7 8, .yd 6 9 10 11, .yd 7 9 10 11, .yd 8 9 10 11,
    .series 9 10 11, .dead 10 11, .iso 11 ]

/-- Explicit 34-move Y-Δ / Δ-Y reduction witness for $C_3 \square C_4$ (12 vertices). -/
def c3xc4Moves : List YDeltaMove :=
  [ .dy 12 0 1 2, .yd 0 3 9 12, .dy 13 3 6 9, .yd 6 7 8 13,
    .yd 1 4 10 12, .dy 14 4 7 10, .yd 7 8 13 14, .yd 2 5 11 12,
    .dy 15 8 13 14, .yd 8 5 11 15, .yd 13 3 9 15, .dy 16 3 4 5,
    .yd 4 12 14 16, .dy 17 3 9 15, .yd 3 12 16 17, .dy 18 9 10 11,
    .yd 9 12 17 18, .yd 10 12 14 18, .dy 19 5 11 15, .yd 5 12 16 19,
    .yd 11 12 18 19, .yd 15 14 17 19, .dy 20 12 14 16, .yd 16 17 19 20,
    .dy 21 12 17 18, .yd 12 19 20 21, .yd 18 14 19 21, .dy 22 14 17 19,
    .yd 14 20 21 22, .yd 17 20 21 22, .yd 19 20 21 22,
    .series 20 21 22, .dead 21 22, .iso 22 ]

/-- Explicit 61-move Y-Δ / Δ-Y reduction witness for $C_3 \square C_5$ (15 vertices). -/
def c3xc5Moves : List YDeltaMove :=
  [ .dy 15 0 1 2, .yd 0 3 12 15, .yd 1 4 13 15, .yd 2 5 14 15,
    .dy 16 6 7 8, .yd 6 3 9 16, .yd 7 4 10 16, .yd 8 5 11 16,
    .dy 17 3 9 12, .dy 18 9 10 11, .yd 9 16 17 18, .dy 19 4 10 13,
    .yd 10 16 18 19, .dy 20 11 16 18, .yd 11 5 14 20, .yd 18 17 19 20,
    .dy 21 12 13 14, .yd 12 15 17 21, .yd 13 15 19 21, .dy 22 14 15 21,
    .yd 14 5 20 22, .yd 21 17 19 22, .dy 23 3 4 5, .dy 24 3 15 17,
    .yd 3 16 23 24, .dy 25 4 15 19, .yd 4 16 23 25, .dy 26 5 15 22,
    .yd 15 24 25 26, .dy 27 5 16 23, .yd 23 24 25 27, .yd 5 20 26 27,
    .dy 28 17 19 22, .yd 22 20 26 28, .dy 29 16 17 24, .yd 17 20 28 29,
    .dy 30 19 20 28, .yd 19 16 25 30, .yd 28 26 29 30, .dy 31 24 25 27,
    .yd 24 26 29 31, .dy 32 16 20 27, .yd 27 26 31 32, .dy 33 16 25 30,
    .yd 25 26 31 33, .dy 34 20 29 30, .yd 20 26 32 34, .yd 30 26 33 34,
    .yd 16 29 32 33, .dy 35 26 29 31, .yd 31 32 33 35, .dy 36 26 32 34,
    .yd 26 33 35 36, .yd 34 29 33 36, .dy 37 29 32 33, .yd 29 35 36 37,
    .yd 32 35 36 37, .yd 33 35 36 37,
    .series 35 36 37, .dead 36 37, .iso 37 ]

private theorem c3xcq_eq_execGraph (q : Nat)
    (hnd : (ExecGraph.ofC3xCq q).verts.Nodup)
    (hval : (ExecGraph.ofC3xCq q).validEdges = true)
    (hadj : ∀ u ∈ List.range (3 * q), ∀ v ∈ List.range (3 * q),
      c3xcqAdj q u v = (ExecGraph.ofC3xCq q).adj u v) :
    c3xcq q = (ExecGraph.ofC3xCq q).toActiveGraph hnd hval := by
  apply activeGraph_ext
  · rfl
  · intro u v
    by_cases hu : u < 3 * q
    · by_cases hv : v < 3 * q
      · dsimp only [c3xcq, ExecGraph.toActiveGraph]
        rw [hadj u (List.mem_range.mpr hu) v (List.mem_range.mpr hv)]
      · constructor
        · intro h
          exact False.elim (hv (List.mem_range.mp (c3xcqAdj_supported q h).2))
        · intro h
          exact False.elim (hv (List.mem_range.mp ((ExecGraph.ofC3xCq q).adj_supported hval h).2))
    · constructor
      · intro h
        exact False.elim (hu (List.mem_range.mp (c3xcqAdj_supported q h).1))
      · intro h
        exact False.elim (hu (List.mem_range.mp ((ExecGraph.ofC3xCq q).adj_supported hval h).1))

/-- $C_3 \square C_3$ (9 vertices) is Y-Δ-Y-reducible (15-move kernel-checked witness). -/
theorem c3xc3_reducible : IsYDeltaReducible (c3xcq 3) := by
  have hnd : (ExecGraph.ofC3xCq 3).verts.Nodup := ExecGraph.checkNodup_sound (by decide)
  have hval : (ExecGraph.ofC3xCq 3).validEdges = true := by decide
  rw [c3xcq_eq_execGraph 3 hnd hval (by decide)]
  exact @verifyMoves_sound _ c3xc3Moves hnd hval (by decide)

/-- $C_3 \square C_4$ (12 vertices) is Y-Δ-Y-reducible (34-move kernel-checked witness). -/
theorem c3xc4_reducible : IsYDeltaReducible (c3xcq 4) := by
  have hnd : (ExecGraph.ofC3xCq 4).verts.Nodup := ExecGraph.checkNodup_sound (by decide)
  have hval : (ExecGraph.ofC3xCq 4).validEdges = true := by decide
  rw [c3xcq_eq_execGraph 4 hnd hval (by decide)]
  exact @verifyMoves_sound _ c3xc4Moves hnd hval (by decide)

/-- $C_3 \square C_5$ (15 vertices) is Y-Δ-Y-reducible (61-move kernel-checked witness). -/
theorem c3xc5_reducible : IsYDeltaReducible (c3xcq 5) := by
  have hnd : (ExecGraph.ofC3xCq 5).verts.Nodup := ExecGraph.checkNodup_sound (by decide)
  have hval : (ExecGraph.ofC3xCq 5).validEdges = true := by decide
  rw [c3xcq_eq_execGraph 5 hnd hval (by decide)]
  exact @verifyMoves_sound _ c3xc5Moves hnd hval (by decide)

/-! ### 6. Combined Exact Dichotomy Theorem (`c3xcq_dichotomy`) -/

/-- **Exact $C_3 \square C_q$ Y-Δ Reducibility Dichotomy**:
For every $q \ge 3$, the toroidal prism $C_3 \square C_q$ is Y-Δ-Y-reducible if and only if
$q \le 5$. -/
theorem c3xcq_dichotomy (q : Nat) (hq : 3 ≤ q) :
    IsYDeltaReducible (c3xcq q) ↔ q ≤ 5 := by
  constructor
  · intro hred
    by_cases hle : q ≤ 5
    · exact hle
    · exact False.elim (c3xcq_not_reducible q (by omega) hred)
  · intro hle
    have hcases : q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact c3xc3_reducible
    · exact c3xc4_reducible
    · exact c3xc5_reducible

end ReduceIt
