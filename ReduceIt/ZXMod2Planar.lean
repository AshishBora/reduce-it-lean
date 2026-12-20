/-
  ReduceIt/ZXMod2Planar.lean
  Planar Ancilla Unlocking Theorems for Mod-2 (ZX Pauli-Y) Y-Δ Reduction.

  Zero external dependencies (pure Lean 4 core + `ReduceIt.ZXMod2`).
  Proves:
  1. `block_packing_lower_bound`:
     Boundary-Isolated Block Packing Theorem (`k ≤ 3 * m`).
  2. `octa_chain_linear_lower_bound`:
     Bridge-connected chain of `k` octahedra (`n = 6 * k`) satisfies `k ≤ 3 * m`.
  3. `triangulation_gadget_linear_lower_bound` & `triangulatedGadgetGraph_numEdges`:
     3-connected maximal planar triangulation family (`e = 3 * n - 6`) with `k` glued
     9-vertex interior gadgets satisfies `k ≤ 3 * m` for all `k m : Nat`.
  4. Sharpness & famous planar witnesses (kernel-verified):
     - `octaChain3_ancilla_unlockable_2` (`u(octaChain 3) ≤ 2 < 3`)
     - `dodecahedron_not_mod2_reducible`, `dodecahedron_not_unlockable_0`,
       `dodecahedron_ancilla_unlockable_1` (`u(dodecahedron) = 1`)
     - `icosahedron_not_mod2_reducible`, `icosahedron_not_unlockable_0`,
       `icosahedron_ancilla_unlockable_1` (`u(icosahedron) = 1`)
  5. `ancillaUnlockable_edge_bound`:
     Universal upper bound `AncillaUnlockable G (numEdges G)` for every finite simple graph `G`.
-/

import ReduceIt.ZXMod2

namespace ReduceIt.ZXMod2Planar

open ReduceIt.ZXMod2

/-! ## 1. General Counting & Injection Helpers -/

@[simp] theorem castAdd_val {n m : Nat} (u : Fin n) : (Fin.castAdd m u).val = u.val := rfl

theorem countFin_comp_le_of_inj {d n : Nat} (f : Fin d → Fin n) (p : Fin n → Bool)
    (hinj : ∀ a b, f a = f b → a = b) :
    countFin (fun j : Fin d => p (f j)) ≤ countFin p := by
  rw [← sumFin_count_indicator (fun j : Fin d => p (f j)), ← sumFin_count_indicator p]
  have h1 : sumFin (fun j : Fin d => if p (f j) then 1 else 0) =
      sumFin (fun j : Fin d => sumFin (fun x : Fin n => if decide (x = f j) && p x then 1 else 0)) := by
    apply sumFin_congr; intro j
    rw [sumFin_count_indicator]
    cases hp : p (f j)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      apply countFin_eq_zero; intro x
      by_cases hxf : x = f j
      · subst hxf; simp [hp]
      · simp [hxf]
    · simp only [↓reduceIte]
      symm
      rw [countFin_congr _ (fun x => decide (x = f j)) (fun x => by
        by_cases hxf : x = f j
        · subst hxf; simp [hp]
        · simp [hxf])]
      exact countFin_single (f j)
  rw [h1, sumFin_swap]
  apply sumFin_mono; intro x
  rw [sumFin_count_indicator]
  cases hpx : p x
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hz : countFin (fun _ : Fin d => false) = 0 := countFin_eq_zero _ (fun _ => rfl)
    omega
  · simp only [Bool.and_true, ↓reduceIte]
    by_cases hex : ∃ j0 : Fin d, x = f j0
    · obtain ⟨j0, hj0⟩ := hex
      calc countFin (fun j : Fin d => decide (x = f j))
          ≤ countFin (fun j : Fin d => decide (j = j0)) := by
            apply countFin_mono; intro j hj
            simp only [decide_eq_true_eq] at hj ⊢
            exact hinj j j0 (hj.symm.trans hj0)
        _ = 1 := countFin_single j0
    · have hz : countFin (fun j : Fin d => decide (x = f j)) = 0 := by
        apply countFin_eq_zero; intro j
        simp only [decide_eq_false_iff_not]
        intro heq; exact hex ⟨j, heq⟩
      omega

theorem countFin_disjoint_any_le {k n : Nat} (S : Fin k → Fin n → Bool) (p : Fin n → Bool)
    (hdisj : ∀ i j u, S i u = true → S j u = true → i = j) :
    countFin (fun i : Fin k => (List.finRange n).any (fun u => S i u && p u)) ≤ countFin p := by
  rw [← sumFin_count_indicator (fun i : Fin k => (List.finRange n).any (fun u => S i u && p u)),
      ← sumFin_count_indicator p]
  calc sumFin (fun i : Fin k => if (List.finRange n).any (fun u => S i u && p u) then 1 else 0)
      ≤ sumFin (fun i : Fin k => sumFin (fun u : Fin n => if S i u && p u then 1 else 0)) := by
        apply sumFin_mono; intro i
        rw [sumFin_count_indicator]
        cases hany : (List.finRange n).any (fun u => S i u && p u)
        · simp
        · simp only [↓reduceIte]
          rw [List.any_eq_true] at hany
          obtain ⟨u, _, hu⟩ := hany
          have hpos : 0 < countFin (fun u => S i u && p u) := (countFin_pos_iff _).mpr ⟨u, hu⟩
          omega
    _ = sumFin (fun u : Fin n => sumFin (fun i : Fin k => if S i u && p u then 1 else 0)) :=
        sumFin_swap _
    _ ≤ sumFin (fun u : Fin n => if p u then 1 else 0) := by
        apply sumFin_mono; intro u
        rw [sumFin_count_indicator]
        cases hpu : p u
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          have hz : countFin (fun _ : Fin k => false) = 0 := countFin_eq_zero _ (fun _ => rfl)
          omega
        · simp only [Bool.and_true, ↓reduceIte]
          by_cases hex : ∃ i0 : Fin k, S i0 u = true
          · obtain ⟨i0, hi0⟩ := hex
            calc countFin (fun i : Fin k => S i u)
                ≤ countFin (fun i : Fin k => decide (i = i0)) := by
                  apply countFin_mono; intro i hi
                  simp only [decide_eq_true_eq]
                  exact hdisj i i0 u hi hi0
              _ = 1 := countFin_single i0
          · have hz : countFin (fun i : Fin k => S i u) = 0 := by
              apply countFin_eq_zero; intro i
              cases hi : S i u
              · rfl
              · exact absurd ⟨i, hi⟩ hex
            omega

theorem countFin_split_add {a b : Nat} (p : Fin (a + b) → Bool) :
    countFin p =
      countFin (fun u : Fin a => p (Fin.castAdd b u)) +
      countFin (fun v : Fin b => p (Fin.natAdd a v)) := by
  unfold countFin
  have hfin : List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_finRange] at h1
      by_cases hi : i < a
      · rw [List.getElem_append_left (by simp [hi])]
        simp [Fin.castAdd]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [Fin.natAdd]
        omega
  rw [hfin, List.countP_append, List.countP_map, List.countP_map]
  rfl

theorem list_sum_append (l1 l2 : List Nat) :
    (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [ih, Nat.add_assoc]

theorem sumFin_split_add {a b : Nat} (f : Fin (a + b) → Nat) :
    sumFin f =
      sumFin (fun u : Fin a => f (Fin.castAdd b u)) +
      sumFin (fun v : Fin b => f (Fin.natAdd a v)) := by
  unfold sumFin
  have hfin : List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_finRange] at h1
      by_cases hi : i < a
      · rw [List.getElem_append_left (by simp [hi])]
        simp [Fin.castAdd]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [Fin.natAdd]
        omega
  rw [hfin, List.map_append, list_sum_append, List.map_map, List.map_map]
  rfl

theorem sumFin_const {n : Nat} (c : Nat) :
    sumFin (fun _ : Fin n => c) = n * c := by
  have h := sumFin_if_const (fun _ : Fin n => true) c
  simp only [↓reduceIte, countFin_all_true] at h
  exact h

/-! ## 2. Boundary-Isolated Block Packing Lower Bound -/

/-- Block `i` is intact in `H` if every interior vertex `u ∈ S i` is active in `H` and
    its adjacency to all original vertices `w : Fin n` agrees with `G`. -/
def blockIntact {n m k : Nat} (G : SimpleGraph n) (S : Fin k → Fin n → Bool)
    (H : ActiveGraph (n + m)) (i : Fin k) : Bool :=
  (List.finRange n).all (fun u =>
    !S i u || (H.active (Fin.castAdd m u) &&
      (List.finRange n).all (fun w => H.adj (Fin.castAdd m u) (Fin.castAdd m w) == G.adj u w)))

/-- Number of intact blocks in `H`. -/
def intactCount {n m k : Nat} (G : SimpleGraph n) (S : Fin k → Fin n → Bool)
    (H : ActiveGraph (n + m)) : Nat :=
  countFin (blockIntact G S H)

theorem blockIntact_iff {n m k : Nat} (G : SimpleGraph n) (S : Fin k → Fin n → Bool)
    (H : ActiveGraph (n + m)) (i : Fin k) :
    blockIntact G S H i = true ↔
      ∀ u : Fin n, S i u = true →
        H.active (Fin.castAdd m u) = true ∧
        ∀ w : Fin n, H.adj (Fin.castAdd m u) (Fin.castAdd m w) = G.adj u w := by
  unfold blockIntact
  rw [List.all_eq_true]
  constructor
  · intro h u hSu
    have hu := h u (mem_finRange u)
    simp only [hSu, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq] at hu
    exact ⟨hu.1, fun w => hu.2 w (mem_finRange w)⟩
  · intro h u _
    cases hSu : S i u
    · simp
    · obtain ⟨hact, hadj⟩ := h u hSu
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
      exact ⟨hact, fun w _ => hadj w⟩

theorem intactCount_step_orig {n m k : Nat} (G : SimpleGraph n)
    (S B : Fin k → Fin n → Bool)
    (hisol : ∀ i u v, S i u = true → G.adj u v = true → S i v = true ∨ B i v = true)
    (hintDeg : ∀ i u, S i u = true → 4 ≤ sdeg G u)
    (hbndDeg : ∀ i b, B i b = true → 4 ≤ countFin (fun u => G.adj b u && S i u))
    (H : ActiveGraph (n + m)) (v0 : Fin n)
    (hdeg : deg H (Fin.castAdd m v0) ≤ 3) :
    intactCount G S H ≤ intactCount G S (reduceStep H (Fin.castAdd m v0)) := by
  apply countFin_mono
  intro i hint
  rw [blockIntact_iff] at hint ⊢
  -- v0 cannot be in S i
  have hv_not_S : S i v0 = false := by
    cases hS : S i v0
    · rfl
    · exfalso
      obtain ⟨_, hadj⟩ := hint v0 hS
      have hge4 : 4 ≤ deg H (Fin.castAdd m v0) := by
        calc 4 ≤ sdeg G v0 := hintDeg i v0 hS
          _ = countFin (fun w : Fin n => H.adj (Fin.castAdd m v0) (Fin.castAdd m w)) :=
              countFin_congr _ _ (fun w => (hadj w).symm)
          _ ≤ countFin (fun x => H.adj (Fin.castAdd m v0) x) :=
              countFin_castAdd_le (fun x => H.adj (Fin.castAdd m v0) x)
      omega
  -- v0 cannot be in B i
  have hv_not_B : B i v0 = false := by
    cases hB : B i v0
    · rfl
    · exfalso
      have hge4 : 4 ≤ deg H (Fin.castAdd m v0) := by
        calc 4 ≤ countFin (fun u : Fin n => G.adj v0 u && S i u) := hbndDeg i v0 hB
          _ ≤ countFin (fun u : Fin n => H.adj (Fin.castAdd m v0) (Fin.castAdd m u)) := by
              apply countFin_mono; intro u hu
              simp only [Bool.and_eq_true] at hu
              obtain ⟨_, hadj⟩ := hint u hu.2
              rw [H.symm, hadj v0, G.symm]; exact hu.1
          _ ≤ countFin (fun x => H.adj (Fin.castAdd m v0) x) :=
              countFin_castAdd_le (fun x => H.adj (Fin.castAdd m v0) x)
      omega
  -- Hence for every u ∈ S i, G.adj u v0 = false and H.adj (castAdd u) (castAdd v0) = false
  intro u hSu
  obtain ⟨hact, hadj⟩ := hint u hSu
  have huv0 : u ≠ v0 := fun heq => by subst heq; rw [hSu] at hv_not_S; cases hv_not_S
  have huv0' : Fin.castAdd m u ≠ Fin.castAdd m v0 := fun h => huv0 (castAdd_inj h)
  have hGuv0 : G.adj u v0 = false := by
    cases hG : G.adj u v0
    · rfl
    · rcases hisol i u v0 hSu hG with hS | hB
      · rw [hS] at hv_not_S; cases hv_not_S
      · rw [hB] at hv_not_B; cases hv_not_B
  have hHuv0 : H.adj (Fin.castAdd m u) (Fin.castAdd m v0) = false := by
    rw [hadj v0]; exact hGuv0
  refine ⟨by simp [reduceStep, huv0', hact], ?_⟩
  intro w
  by_cases hwv0 : w = v0
  · subst hwv0; simp [reduceStep, hGuv0]
  · have hwv0' : Fin.castAdd m w ≠ Fin.castAdd m v0 := fun h => hwv0 (castAdd_inj h)
    by_cases huw : u = w
    · subst huw; simp [reduceStep, G.loopless]
    · have huw' : Fin.castAdd m u ≠ Fin.castAdd m w := fun h => huw (castAdd_inj h)
      simp [reduceStep, huv0', hwv0', huw', hHuv0, hadj w]

theorem intactCount_step_anc {n m k : Nat} (G : SimpleGraph n)
    (S : Fin k → Fin n → Bool)
    (hdisj : ∀ i j u, S i u = true → S j u = true → i = j)
    (H : ActiveGraph (n + m)) (a0 : Fin m)
    (hdeg : deg H (Fin.natAdd n a0) ≤ 3) :
    intactCount G S H ≤ intactCount G S (reduceStep H (Fin.natAdd n a0)) + 3 := by
  let v := Fin.natAdd n a0
  let H' := reduceStep H v
  have hsplit := countFin_split (blockIntact G S H) (blockIntact G S H')
  have hkeep : countFin (fun i => blockIntact G S H i && blockIntact G S H' i) ≤
      intactCount G S H' :=
    countFin_mono _ _ (fun i hi => (Bool.and_eq_true _ _ |>.mp hi).2)
  have hbroken : countFin (fun i => blockIntact G S H i && !blockIntact G S H' i) ≤
      countFin (fun i : Fin k => (List.finRange n).any (fun u => S i u && H.adj (Fin.castAdd m u) v)) := by
    apply countFin_mono; intro i hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
    rw [List.any_eq_true]
    -- Proof by contradiction: if no u ∈ S i is adjacent to v in H, then i stays intact in H'
    by_cases hex : ∃ u : Fin n, S i u = true ∧ H.adj (Fin.castAdd m u) v = true
    · obtain ⟨u, hSu, hHuv⟩ := hex
      exact ⟨u, mem_finRange u, by simp [hSu, hHuv]⟩
    · exfalso
      have hint' : blockIntact G S H' i = true := by
        rw [blockIntact_iff]
        have hint := (blockIntact_iff G S H i).mp hi.1
        intro u hSu
        obtain ⟨hact, hadj⟩ := hint u hSu
        have huv : Fin.castAdd m u ≠ v := by
          intro h; have hv : u.val = n + a0.val := congrArg Fin.val h; omega
        have hHuv : H.adj (Fin.castAdd m u) v = false := by
          cases h : H.adj (Fin.castAdd m u) v
          · rfl
          · exact absurd ⟨u, hSu, h⟩ hex
        refine ⟨by simp [H', reduceStep, huv, hact], ?_⟩
        intro w
        have hwv : Fin.castAdd m w ≠ v := by
          intro h; have hv : w.val = n + a0.val := congrArg Fin.val h; omega
        by_cases huw : u = w
        · subst huw; simp [H', reduceStep, G.loopless]
        · have huw' : Fin.castAdd m u ≠ Fin.castAdd m w := fun h => huw (castAdd_inj h)
          simp [H', reduceStep, huv, hwv, huw', hHuv, hadj w]
      rw [hint'] at hi; cases hi.2
  have hle_deg : countFin (fun i : Fin k =>
      (List.finRange n).any (fun u => S i u && H.adj (Fin.castAdd m u) v)) ≤ 3 := by
    calc countFin (fun i : Fin k =>
            (List.finRange n).any (fun u => S i u && H.adj (Fin.castAdd m u) v))
        ≤ countFin (fun u : Fin n => H.adj (Fin.castAdd m u) v) :=
          countFin_disjoint_any_le S (fun u => H.adj (Fin.castAdd m u) v) hdisj
      _ ≤ countFin (fun x => H.adj x v) := countFin_castAdd_le (fun x => H.adj x v)
      _ = deg H v := countFin_congr _ _ (fun x => H.symm x v)
      _ ≤ 3 := hdeg
  change intactCount G S H ≤ intactCount G S H' + 3
  unfold intactCount at hsplit hkeep ⊢
  omega

theorem intactCount_le_three_activeAnc {n m k : Nat} (G : SimpleGraph n)
    (S B : Fin k → Fin n → Bool)
    (hnonempty : ∀ i, ∃ u, S i u = true)
    (hdisj : ∀ i j u, S i u = true → S j u = true → i = j)
    (hisol : ∀ i u v, S i u = true → G.adj u v = true → S i v = true ∨ B i v = true)
    (hintDeg : ∀ i u, S i u = true → 4 ≤ sdeg G u)
    (hbndDeg : ∀ i b, B i b = true → 4 ≤ countFin (fun u => G.adj b u && S i u))
    (H : ActiveGraph (n + m)) (hred : Mod2Reducible H) :
    intactCount G S H ≤ 3 * activeAnc H := by
  induction hred with
  | empty H hemp =>
    have hzero : intactCount G S H = 0 := by
      apply countFin_eq_zero; intro i
      cases hi : blockIntact G S H i
      · rfl
      · exfalso
        obtain ⟨u, hSu⟩ := hnonempty i
        have hact := ((blockIntact_iff G S H i).mp hi u hSu).1
        rw [hemp] at hact; cases hact
    omega
  | step H v hv_act hv_deg _ ih =>
    rcases fin_add_cases v with ⟨v0, rfl⟩ | ⟨a0, rfl⟩
    · have h1 := intactCount_step_orig G S B hisol hintDeg hbndDeg H v0 hv_deg
      have h2 := activeAnc_step_orig H v0
      omega
    · have h1 := intactCount_step_anc G S hdisj H a0 hv_deg
      have h2 := activeAnc_step_anc H a0 hv_act
      omega

/-- **Boundary-Isolated Block Packing Lower Bound**:
    If `G : SimpleGraph n` contains `k` blocks `(S_i, B_i)` with nonempty pairwise-disjoint
    interiors `S_i`, boundary isolation, interior degree ≥ 4, and boundary-to-interior degree ≥ 4,
    then any `m`-ancilla unlocking of `G` requires `k ≤ 3 * m`. -/
theorem block_packing_lower_bound {n k : Nat} (G : SimpleGraph n)
    (S B : Fin k → Fin n → Bool)
    (hnonempty : ∀ i, ∃ u, S i u = true)
    (hdisj : ∀ i j u, S i u = true → S j u = true → i = j)
    (_hSBdisj : ∀ i u, S i u = true → B i u = false)
    (hisol : ∀ i u v, S i u = true → G.adj u v = true → S i v = true ∨ B i v = true)
    (hintDeg : ∀ i u, S i u = true → 4 ≤ sdeg G u)
    (hbndDeg : ∀ i b, B i b = true → 4 ≤ countFin (fun u => G.adj b u && S i u)) :
    ∀ m, AncillaUnlockable G m → k ≤ 3 * m := by
  intro m ⟨G', hind, hred⟩
  have hbound := intactCount_le_three_activeAnc G S B hnonempty hdisj hisol hintDeg hbndDeg
    G'.toActive hred
  have hall : intactCount G S G'.toActive = k := by
    have hcongr : intactCount G S G'.toActive = countFin (fun _ : Fin k => true) := by
      apply countFin_congr; intro i
      rw [blockIntact_iff]
      intro u _
      exact ⟨rfl, fun w => hind u w⟩
    rw [hcongr, countFin_all_true]
  have hanc : activeAnc G'.toActive = m := countFin_all_true m
  omega

/-! ## 3. Bridge-Connected Octahedron Chain (`octaChain k`) -/

/-- Adjacency of the 6-vertex octahedron `K_{2,2,2}` (missing pairs `{0,5}`, `{1,3}`, `{2,4}`). -/
def octaAdj (a b : Fin 6) : Bool :=
  a != b &&
  !((a.val == 0 && b.val == 5) || (a.val == 5 && b.val == 0) ||
    (a.val == 1 && b.val == 3) || (a.val == 3 && b.val == 1) ||
    (a.val == 2 && b.val == 4) || (a.val == 4 && b.val == 2))

theorem octaAdj_symm (a b : Fin 6) : octaAdj a b = octaAdj b a := by
  revert a b; decide

theorem octaAdj_loopless (a : Fin 6) : octaAdj a a = false := by
  revert a; decide

theorem octaAdj_deg4 (a : Fin 6) : 4 ≤ countFin (fun b : Fin 6 => octaAdj a b) := by
  revert a; decide

theorem octaAdj_bnd_deg4 : 4 ≤ countFin (fun b : Fin 6 => octaAdj 0 b && (b.val != 0)) := by
  decide

/-- Bridge-connected chain of `k` octahedra on `6 * k` vertices:
    copy `i` occupies `6*i .. 6*i+5`, with bridges `6*i ~ 6*(i+1)`. -/
def octaChain (k : Nat) : SimpleGraph (6 * k) where
  adj u v :=
    let bu := u.val / 6
    let ru : Fin 6 := ⟨u.val % 6, Nat.mod_lt _ (by decide)⟩
    let bv := v.val / 6
    let rv : Fin 6 := ⟨v.val % 6, Nat.mod_lt _ (by decide)⟩
    (bu == bv && octaAdj ru rv) ||
    (ru.val == 0 && rv.val == 0 && (bu + 1 == bv || bv + 1 == bu))
  symm u v := by
    dsimp only
    have h1 : (u.val / 6 == v.val / 6) = (v.val / 6 == u.val / 6) := by
      by_cases h : u.val / 6 = v.val / 6
      · rw [h]
      · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
    have h2 : octaAdj ⟨u.val % 6, Nat.mod_lt _ (by decide)⟩ ⟨v.val % 6, Nat.mod_lt _ (by decide)⟩ =
        octaAdj ⟨v.val % 6, Nat.mod_lt _ (by decide)⟩ ⟨u.val % 6, Nat.mod_lt _ (by decide)⟩ :=
      octaAdj_symm _ _
    have h3 : (u.val / 6 + 1 == v.val / 6 || v.val / 6 + 1 == u.val / 6) =
        (v.val / 6 + 1 == u.val / 6 || u.val / 6 + 1 == v.val / 6) :=
      Bool.or_comm _ _
    rw [h1, h2, h3]
    cases (u.val % 6 == 0) <;> cases (v.val % 6 == 0) <;> simp
  loopless v := by
    dsimp only
    rw [octaAdj_loopless]
    have hne : (v.val / 6 + 1 == v.val / 6) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp [hne]

/-- **Linear Lower Bound for the Planar Octahedron Chain**:
    For all `k m : Nat`, unlocking `octaChain k` (`n = 6 * k`) with `m` ancillas requires `k ≤ 3 * m`. -/
theorem octa_chain_linear_lower_bound (k m : Nat)
    (h : AncillaUnlockable (octaChain k) m) :
    k ≤ 3 * m := by
  let S : Fin k → Fin (6 * k) → Bool := fun i u => (u.val / 6 == i.val) && (u.val % 6 != 0)
  let B : Fin k → Fin (6 * k) → Bool := fun i u => (u.val / 6 == i.val) && (u.val % 6 == 0)
  apply block_packing_lower_bound (octaChain k) S B
  · -- Nonempty interiors
    intro i
    refine ⟨⟨6 * i.val + 1, by omega⟩, ?_⟩
    have hdiv : (6 * i.val + 1) / 6 = i.val := by omega
    have hmod : (6 * i.val + 1) % 6 = 1 := by omega
    simp [S, hdiv, hmod]
  · -- Pairwise disjoint interiors
    intro i j u hi hj
    simp only [S, Bool.and_eq_true, beq_iff_eq] at hi hj
    exact Fin.ext (hi.1.symm.trans hj.1)
  · -- Interior / boundary disjoint
    intro i u hS
    simp only [S, Bool.and_eq_true, bne_iff_ne, ne_eq] at hS
    simp [B, hS.2]
  · -- Boundary isolation
    intro i u v hSu hadj
    simp only [S, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hSu
    simp only [octaChain, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
    rcases hadj with ⟨hdiv, _⟩ | ⟨⟨hmod0, _⟩, _⟩
    · have hvdiv : v.val / 6 = i.val := hdiv.symm.trans hSu.1
      by_cases hvm : v.val % 6 = 0
      · right; simp [B, hvdiv, hvm]
      · left; simp [S, hvdiv, hvm]
    · exact absurd hmod0 hSu.2
  · -- Interior degree ≥ 4
    intro i u hSu
    simp only [S, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hSu
    let f : Fin 6 → Fin (6 * k) := fun j => ⟨6 * i.val + j.val, by omega⟩
    have hinj : ∀ a b : Fin 6, f a = f b → a = b := by
      intro a b hab
      have hv : 6 * i.val + a.val = 6 * i.val + b.val := congrArg Fin.val hab
      exact Fin.ext (by omega)
    let ru : Fin 6 := ⟨u.val % 6, Nat.mod_lt _ (by decide)⟩
    calc 4 ≤ countFin (fun j : Fin 6 => octaAdj ru j) := octaAdj_deg4 ru
      _ ≤ countFin (fun j : Fin 6 => (octaChain k).adj u (f j)) := by
          apply countFin_mono; intro j hj
          have hfdiv : (f j).val / 6 = i.val := by simp only [f]; omega
          have hfmod : (f j).val % 6 = j.val := by simp only [f]; omega
          simp only [octaChain, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          left
          refine ⟨by rw [hSu.1, hfdiv], ?_⟩
          have hfin : (⟨(f j).val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = j := Fin.ext hfmod
          rw [hfin]; exact hj
      _ ≤ sdeg (octaChain k) u := countFin_comp_le_of_inj f (fun w => (octaChain k).adj u w) hinj
  · -- Boundary-to-interior degree ≥ 4
    intro i b hBb
    simp only [B, Bool.and_eq_true, beq_iff_eq] at hBb
    let f : Fin 6 → Fin (6 * k) := fun j => ⟨6 * i.val + j.val, by omega⟩
    have hinj : ∀ a c : Fin 6, f a = f c → a = c := by
      intro a c hac
      have hv : 6 * i.val + a.val = 6 * i.val + c.val := congrArg Fin.val hac
      exact Fin.ext (by omega)
    calc 4 ≤ countFin (fun j : Fin 6 => octaAdj 0 j && (j.val != 0)) := octaAdj_bnd_deg4
      _ ≤ countFin (fun j : Fin 6 => (octaChain k).adj b (f j) && S i (f j)) := by
          apply countFin_mono; intro j hj
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hj
          have hfdiv : (f j).val / 6 = i.val := by simp only [f]; omega
          have hfmod : (f j).val % 6 = j.val := by simp only [f]; omega
          simp only [Bool.and_eq_true]
          constructor
          · simp only [octaChain, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
            left
            refine ⟨by rw [hBb.1, hfdiv], ?_⟩
            have hrb : (⟨b.val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 0 := Fin.ext hBb.2
            have hrj : (⟨(f j).val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = j := Fin.ext hfmod
            rw [hrb, hrj]; exact hj.1
          · simp [S, hfdiv, hfmod, hj.2]
      _ ≤ countFin (fun u => (octaChain k).adj b u && S i u) :=
          countFin_comp_le_of_inj f (fun u => (octaChain k).adj b u && S i u) hinj
  · exact h

/-! ## 4. 3-Connected Maximal Planar Triangulation Family (`triangulatedGadgetGraph k`) -/

/-- Number of rim vertices of the base bipyramid (at least 3, with `2 * m ≥ k` faces). -/
def bipyramidRim (k : Nat) : Nat := max 3 ((k + 1) / 2)

/-- Number of vertices of the base bipyramid (`m + 2`). -/
def triBaseN (k : Nat) : Nat := bipyramidRim k + 2

/-- Total vertices of `triangulatedGadgetGraph k`: base bipyramid + `k` 9-vertex gadgets. -/
def triTotalN (k : Nat) : Nat := triBaseN k + 9 * k

theorem bipyramidRim_ge3 (k : Nat) : 3 ≤ bipyramidRim k := Nat.le_max_left _ _

theorem two_mul_bipyramidRim_ge (k : Nat) : k ≤ 2 * bipyramidRim k := by
  have h : (k + 1) / 2 ≤ bipyramidRim k := Nat.le_max_right _ _
  omega

/-- The 3 vertices `(a, b, c)` of the `g`-th triangular face of the `m`-rim bipyramid. -/
def faceVerts (m g : Nat) : Nat × Nat × Nat :=
  let q := g / 2
  let r1 := 2 + q
  let r2 := 2 + (q + 1) % m
  if g % 2 == 0 then (0, r1, r2) else (1, r2, r1)

theorem faceVerts_bounds_distinct (m g : Nat) (hm : 3 ≤ m) (hg : g < 2 * m) :
    let (a, b, c) := faceVerts m g
    a < m + 2 ∧ b < m + 2 ∧ c < m + 2 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  dsimp only [faceVerts]
  have hq : g / 2 < m := by omega
  have hmod : (g / 2 + 1) % m < m := Nat.mod_lt _ (by omega)
  have hne : g / 2 ≠ (g / 2 + 1) % m := by
    by_cases hlast : g / 2 + 1 < m
    · rw [Nat.mod_eq_of_lt hlast]; omega
    · have heq : g / 2 + 1 = m := by omega
      rw [heq, Nat.mod_self]; omega
  split <;> omega

/-- Internal adjacency of the 9-vertex planar triangulation gadget `S_i`:
    9-cycle `0-1-2-3-4-5-6-7-8-0` plus chords `(1,8),(2,4),(5,7),(1,4),(4,7),(7,1)`. -/
def gadgetIntAdj (i j : Fin 9) : Bool :=
  ((i.val + 1) % 9 == j.val) || ((j.val + 1) % 9 == i.val) ||
  (i.val == 1 && j.val == 8) || (i.val == 8 && j.val == 1) ||
  (i.val == 2 && j.val == 4) || (i.val == 4 && j.val == 2) ||
  (i.val == 5 && j.val == 7) || (i.val == 7 && j.val == 5) ||
  (i.val == 1 && j.val == 4) || (i.val == 4 && j.val == 1) ||
  (i.val == 4 && j.val == 7) || (i.val == 7 && j.val == 4) ||
  (i.val == 7 && j.val == 1) || (i.val == 1 && j.val == 7)

/-- Boundary-to-interior adjacency of the 9-vertex gadget for boundary vertices `slot ∈ {0,1,2}`:
    `a` connects to `{0,1,2,3}`, `b` connects to `{3,4,5,6}`, `c` connects to `{6,7,8,0}`. -/
def gadgetBndAdj (slot : Fin 3) (j : Fin 9) : Bool :=
  match slot.val with
  | 0 => j.val == 0 || j.val == 1 || j.val == 2 || j.val == 3
  | 1 => j.val == 3 || j.val == 4 || j.val == 5 || j.val == 6
  | _ => j.val == 6 || j.val == 7 || j.val == 8 || j.val == 0

theorem gadgetIntAdj_symm (i j : Fin 9) : gadgetIntAdj i j = gadgetIntAdj j i := by
  revert i j; decide

theorem gadgetIntAdj_loopless (i : Fin 9) : gadgetIntAdj i i = false := by
  revert i; decide

/-- Local 12-vertex adjacency (interior `0..8` + boundary `9,10,11`) for checking degrees by `decide`. -/
def gadgetLocalAdj (x y : Fin 12) : Bool :=
  if hx : x.val < 9 then
    if hy : y.val < 9 then gadgetIntAdj ⟨x.val, hx⟩ ⟨y.val, hy⟩
    else gadgetBndAdj ⟨y.val - 9, by omega⟩ ⟨x.val, hx⟩
  else
    if hy : y.val < 9 then gadgetBndAdj ⟨x.val - 9, by omega⟩ ⟨y.val, hy⟩
    else false

theorem gadget_int_deg4 (j : Fin 9) :
    4 ≤ countFin (fun y : Fin 12 => gadgetLocalAdj ⟨j.val, by omega⟩ y) := by
  revert j; decide

theorem gadget_bnd_deg4 (s : Fin 3) :
    4 ≤ countFin (fun j : Fin 9 => gadgetBndAdj s j) := by
  revert s; decide

theorem gadget_int_dirEdges :
    sumFin (fun i : Fin 9 => countFin (fun j : Fin 9 => gadgetIntAdj i j)) = 30 := by
  decide

theorem gadget_bnd_dirEdges :
    sumFin (fun s : Fin 3 => countFin (fun j : Fin 9 => gadgetBndAdj s j)) = 12 := by
  decide

/-- Adjacency of the `m`-rim bipyramid on `0 .. m+1` (poles `0, 1`, rim `2 .. m+1`). -/
def bipyramidAdj (m u v : Nat) : Bool :=
  (u == 0 && 2 ≤ v && v < m + 2) || (v == 0 && 2 ≤ u && u < m + 2) ||
  (u == 1 && 2 ≤ v && v < m + 2) || (v == 1 && 2 ≤ u && u < m + 2) ||
  (2 ≤ u && u < m + 2 && 2 ≤ v && v < m + 2 &&
    ((u - 2 + 1) % m == v - 2 || (v - 2 + 1) % m == u - 2))

theorem bipyramidAdj_symm (m u v : Nat) : bipyramidAdj m u v = bipyramidAdj m v u := by
  unfold bipyramidAdj
  have h1 : ((u - 2 + 1) % m == v - 2 || (v - 2 + 1) % m == u - 2) =
      ((v - 2 + 1) % m == u - 2 || (u - 2 + 1) % m == v - 2) := Bool.or_comm _ _
  rw [h1]
  cases (u == 0 && decide (2 ≤ v) && decide (v < m + 2)) <;>
  cases (v == 0 && decide (2 ≤ u) && decide (u < m + 2)) <;>
  cases (u == 1 && decide (2 ≤ v) && decide (v < m + 2)) <;>
  cases (v == 1 && decide (2 ≤ u) && decide (u < m + 2)) <;>
  cases (decide (2 ≤ u)) <;> cases (decide (u < m + 2)) <;>
  cases (decide (2 ≤ v)) <;> cases (decide (v < m + 2)) <;>
  simp

theorem bipyramidAdj_loopless (m u : Nat) (hm : 3 ≤ m) : bipyramidAdj m u u = false := by
  unfold bipyramidAdj
  by_cases hu0 : u = 0
  · subst hu0; simp
  · by_cases hu1 : u = 1
    · subst hu1; simp
    · by_cases hur : 2 ≤ u ∧ u < m + 2
      · have hne : (u - 2 + 1) % m ≠ u - 2 := by
          by_cases hlast : u - 2 + 1 < m
          · rw [Nat.mod_eq_of_lt hlast]; omega
          · have heq : u - 2 + 1 = m := by omega
            rw [heq, Nat.mod_self]; omega
        simp [hu0, hu1, hur.1, hur.2, hne]
      · simp [hu0, hu1]
        intro h1 h2
        exact absurd ⟨h1, h2⟩ hur

/-- Helper: boundary-to-interior adjacency between base vertex `u` and gadget vertex `v ≥ nb`. -/
def baseToGadgetAdj (m nb u v : Nat) : Bool :=
  let g := (v - nb) / 9
  let j : Fin 9 := ⟨(v - nb) % 9, Nat.mod_lt _ (by decide)⟩
  let (a, b, c) := faceVerts m g
  (u == a && gadgetBndAdj 0 j) ||
  (u == b && gadgetBndAdj 1 j) ||
  (u == c && gadgetBndAdj 2 j)

/-- **3-Connected Maximal Planar Triangulation Family**:
    Start with an `m`-rim bipyramid (`m = max 3 ((k+1)/2)`) and glue `k` copies of the
    9-vertex triangulated interior gadget into `k` distinct triangular faces. -/
def triangulatedGadgetGraph (k : Nat) : SimpleGraph (triTotalN k) where
  adj u v :=
    let m := bipyramidRim k
    let nb := triBaseN k
    if u.val < nb && v.val < nb then
      bipyramidAdj m u.val v.val
    else if u.val < nb && !(v.val < nb) then
      baseToGadgetAdj m nb u.val v.val
    else if !(u.val < nb) && v.val < nb then
      baseToGadgetAdj m nb v.val u.val
    else
      let gu := (u.val - nb) / 9
      let ju : Fin 9 := ⟨(u.val - nb) % 9, Nat.mod_lt _ (by decide)⟩
      let gv := (v.val - nb) / 9
      let jv : Fin 9 := ⟨(v.val - nb) % 9, Nat.mod_lt _ (by decide)⟩
      gu == gv && gadgetIntAdj ju jv
  symm u v := by
    dsimp only
    by_cases hu : u.val < triBaseN k <;> by_cases hv : v.val < triBaseN k
    · simp only [hu, hv, decide_true, Bool.and_self, ↓reduceIte]
      exact bipyramidAdj_symm _ _ _
    · simp [hu, hv]
    · simp [hu, hv]
    · simp only [hu, hv, decide_false, Bool.and_self, Bool.not_false, Bool.and_false,
        Bool.false_and, ↓reduceIte, Bool.false_eq_true]
      have h1 : ((u.val - triBaseN k) / 9 == (v.val - triBaseN k) / 9) =
          ((v.val - triBaseN k) / 9 == (u.val - triBaseN k) / 9) := by
        by_cases h : (u.val - triBaseN k) / 9 = (v.val - triBaseN k) / 9
        · rw [h]
        · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
      rw [h1, gadgetIntAdj_symm]
  loopless v := by
    dsimp only
    by_cases hv : v.val < triBaseN k
    · simp only [hv, decide_true, Bool.and_self, ↓reduceIte]
      exact bipyramidAdj_loopless _ _ (bipyramidRim_ge3 k)
    · simp only [hv, decide_false, Bool.and_self, Bool.not_false, Bool.and_false,
        Bool.false_and, ↓reduceIte, Bool.false_eq_true]
      rw [gadgetIntAdj_loopless]
      simp

/-- **Flagship 3-Connected Maximal Planar Triangulation Lower Bound**:
    For ALL `k m : Nat`, unlocking `triangulatedGadgetGraph k` with `m` ancillas
    requires `k ≤ 3 * m`. -/
theorem triangulation_gadget_linear_lower_bound (k m : Nat)
    (h : AncillaUnlockable (triangulatedGadgetGraph k) m) :
    k ≤ 3 * m := by
  let rm := bipyramidRim k
  let nb := triBaseN k
  let S : Fin k → Fin (triTotalN k) → Bool := fun g u =>
    decide (nb ≤ u.val) && ((u.val - nb) / 9 == g.val)
  let B : Fin k → Fin (triTotalN k) → Bool := fun g u =>
    let (a, b, c) := faceVerts rm g.val
    u.val == a || u.val == b || u.val == c
  have hrm3 : 3 ≤ rm := bipyramidRim_ge3 k
  have h2rm : k ≤ 2 * rm := two_mul_bipyramidRim_ge k
  apply block_packing_lower_bound (triangulatedGadgetGraph k) S B
  · -- Nonempty interiors
    intro g
    refine ⟨⟨nb + 9 * g.val, by unfold nb triTotalN triBaseN; omega⟩, ?_⟩
    have hdiv : (nb + 9 * g.val - nb) / 9 = g.val := by omega
    simp only [S, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨by omega, hdiv⟩
  · -- Pairwise disjoint interiors
    intro i j u hi hj
    simp only [S, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi hj
    exact Fin.ext (hi.2.symm.trans hj.2)
  · -- Interior / boundary disjoint
    intro g u hSu
    simp only [S, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSu
    have hfb := faceVerts_bounds_distinct rm g.val hrm3 (by omega)
    dsimp only [B]
    rcases hfv : faceVerts rm g.val with ⟨a, b, c⟩
    rw [hfv] at hfb
    have hnb : nb = rm + 2 := rfl
    have ha : u.val ≠ a := by omega
    have hb : u.val ≠ b := by omega
    have hc : u.val ≠ c := by omega
    simp [ha, hb, hc]
  · -- Boundary isolation
    intro g u v hSu hadj
    simp only [S, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSu
    have hu_nlt : ¬ u.val < triBaseN k := by change ¬ u.val < nb; omega
    by_cases hv : v.val < triBaseN k
    · right
      simp only [triangulatedGadgetGraph, hu_nlt, hv, decide_false, decide_true,
        Bool.false_and, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hadj
      change baseToGadgetAdj rm nb v.val u.val = true at hadj
      dsimp only [baseToGadgetAdj] at hadj
      rw [hSu.2] at hadj
      dsimp only [B]
      rcases hfv : faceVerts rm g.val with ⟨a, b, c⟩
      rw [hfv] at hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj ⊢
      rcases hadj with (⟨h1, _⟩ | ⟨h2, _⟩) | ⟨h3, _⟩
      · left; left; exact h1
      · left; right; exact h2
      · right; exact h3
    · left
      simp only [triangulatedGadgetGraph, hu_nlt, hv, decide_false, Bool.and_self,
        Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hadj
      simp only [Bool.and_eq_true, beq_iff_eq] at hadj
      have hvge : nb ≤ v.val := by change triBaseN k ≤ v.val; omega
      have hvdiv : (v.val - nb) / 9 = g.val := hadj.1.symm.trans hSu.2
      simp [S, hvge, hvdiv]
  · -- Interior degree ≥ 4
    intro g u hSu
    simp only [S, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSu
    have hfb := faceVerts_bounds_distinct rm g.val hrm3 (by omega)
    rcases hfv : faceVerts rm g.val with ⟨a, b, c⟩
    rw [hfv] at hfb
    have hnb : nb = rm + 2 := rfl
    have htot : triTotalN k = nb + 9 * k := rfl
    let f : Fin 12 → Fin (triTotalN k) := fun x =>
      if hx : x.val < 9 then ⟨nb + 9 * g.val + x.val, by omega⟩
      else if x.val == 9 then ⟨a, by omega⟩
      else if x.val == 10 then ⟨b, by omega⟩
      else ⟨c, by omega⟩
    have hinj : ∀ x y : Fin 12, f x = f y → x = y := by
      intro x y hxy
      have hval : (f x).val = (f y).val := congrArg Fin.val hxy
      dsimp only [f] at hval
      by_cases hx9 : x.val < 9 <;> by_cases hy9 : y.val < 9
      · simp only [hx9, hy9, ↓reduceDIte] at hval
        exact Fin.ext (by omega)
      · simp only [hx9, hy9, ↓reduceDIte] at hval
        have hyc : y.val = 9 ∨ y.val = 10 ∨ y.val = 11 := by omega
        rcases hyc with hyc | hyc | hyc <;> simp [hyc] at hval <;> omega
      · simp only [hx9, hy9, ↓reduceDIte] at hval
        have hxc : x.val = 9 ∨ x.val = 10 ∨ x.val = 11 := by omega
        rcases hxc with hxc | hxc | hxc <;> simp [hxc] at hval <;> omega
      · simp only [hx9, hy9, ↓reduceDIte] at hval
        have hxc : x.val = 9 ∨ x.val = 10 ∨ x.val = 11 := by omega
        have hyc : y.val = 9 ∨ y.val = 10 ∨ y.val = 11 := by omega
        rcases hxc with hxc | hxc | hxc <;> rcases hyc with hyc | hyc | hyc <;>
          simp [hxc, hyc] at hval <;> try (exact Fin.ext (by omega)) <;> omega
    let ju : Fin 9 := ⟨(u.val - nb) % 9, Nat.mod_lt _ (by decide)⟩
    have hu_nlt : ¬ u.val < triBaseN k := by change ¬ u.val < nb; omega
    calc 4 ≤ countFin (fun y : Fin 12 => gadgetLocalAdj ⟨ju.val, by omega⟩ y) :=
          gadget_int_deg4 ju
      _ ≤ countFin (fun y : Fin 12 => (triangulatedGadgetGraph k).adj u (f y)) := by
          apply countFin_mono; intro y hy
          by_cases hy9 : y.val < 9
          · have hfy_nlt : ¬ (f y).val < triBaseN k := by
              change ¬ (f y).val < nb; simp only [f, hy9, ↓reduceDIte]; omega
            have hfy_div : ((f y).val - nb) / 9 = g.val := by simp only [f, hy9, ↓reduceDIte]; omega
            have hfy_mod : ((f y).val - nb) % 9 = y.val := by simp only [f, hy9, ↓reduceDIte]; omega
            simp only [triangulatedGadgetGraph, hu_nlt, hfy_nlt, decide_false, Bool.and_self,
              Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq]
            refine ⟨by change (u.val - nb) / 9 = ((f y).val - nb) / 9; rw [hSu.2, hfy_div], ?_⟩
            have h1 : (⟨((f y).val - triBaseN k) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = ⟨y.val, hy9⟩ :=
              Fin.ext hfy_mod
            rw [h1]
            have hloc : gadgetLocalAdj ⟨ju.val, by omega⟩ y = gadgetIntAdj ju ⟨y.val, hy9⟩ := by
              simp [gadgetLocalAdj, ju.isLt, hy9]
            rw [hloc] at hy; exact hy
          · have hfy_lt : (f y).val < triBaseN k := by
              change (f y).val < nb
              simp only [f, hy9, ↓reduceDIte]
              have hyc : y.val = 9 ∨ y.val = 10 ∨ y.val = 11 := by omega
              rcases hyc with hyc | hyc | hyc <;> simp [hyc] <;> omega
            simp only [triangulatedGadgetGraph, hu_nlt, hfy_lt, decide_false, decide_true,
              Bool.false_and, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
            change baseToGadgetAdj rm nb (f y).val u.val = true
            dsimp only [baseToGadgetAdj]
            rw [hSu.2, hfv]
            have hloc : gadgetLocalAdj ⟨ju.val, by omega⟩ y =
                gadgetBndAdj ⟨y.val - 9, by omega⟩ ju := by
              simp [gadgetLocalAdj, ju.isLt, hy9]
            rw [hloc] at hy
            have hy_cases : y.val = 9 ∨ y.val = 10 ∨ y.val = 11 := by omega
            rcases hy_cases with hy9' | hy10 | hy11
            · have hfyv : (f y).val = a := by simp [f, hy9']
              have hs0 : (⟨y.val - 9, by omega⟩ : Fin 3) = 0 := Fin.ext (by simp [hy9'])
              rw [hs0] at hy; simp [hfyv, ju, hy]
            · have hfyv : (f y).val = b := by simp [f, hy10]
              have hs1 : (⟨y.val - 9, by omega⟩ : Fin 3) = 1 := Fin.ext (by simp [hy10])
              rw [hs1] at hy; simp [hfyv, ju, hy]
            · have hfyv : (f y).val = c := by simp [f, hy11]
              have hs2 : (⟨y.val - 9, by omega⟩ : Fin 3) = 2 := Fin.ext (by simp [hy11])
              rw [hs2] at hy; simp [hfyv, ju, hy]
      _ ≤ sdeg (triangulatedGadgetGraph k) u :=
          countFin_comp_le_of_inj f (fun w => (triangulatedGadgetGraph k).adj u w) hinj
  · -- Boundary-to-interior degree ≥ 4
    intro g v hBv
    have hfb := faceVerts_bounds_distinct rm g.val hrm3 (by omega)
    dsimp only [B] at hBv
    rcases hfv : faceVerts rm g.val with ⟨a, b, c⟩
    rw [hfv] at hfb hBv
    have hnb : nb = rm + 2 := rfl
    have htot : triTotalN k = nb + 9 * k := rfl
    let f : Fin 9 → Fin (triTotalN k) := fun j => ⟨nb + 9 * g.val + j.val, by omega⟩
    have hinj : ∀ x y : Fin 9, f x = f y → x = y := by
      intro x y hxy
      have hval : nb + 9 * g.val + x.val = nb + 9 * g.val + y.val := congrArg Fin.val hxy
      exact Fin.ext (by omega)
    simp only [Bool.or_eq_true, beq_iff_eq] at hBv
    have hv_lt : v.val < triBaseN k := by change v.val < nb; rcases hBv with (h1 | h2) | h3 <;> omega
    have step : ∀ s : Fin 3,
        (∀ j : Fin 9, gadgetBndAdj s j = true → baseToGadgetAdj rm nb v.val (f j).val = true) →
        4 ≤ countFin (fun u => (triangulatedGadgetGraph k).adj v u && S g u) := by
      intro s hs
      calc 4 ≤ countFin (fun j : Fin 9 => gadgetBndAdj s j) := gadget_bnd_deg4 s
        _ ≤ countFin (fun j : Fin 9 => (triangulatedGadgetGraph k).adj v (f j) && S g (f j)) := by
            apply countFin_mono; intro j hj
            have hfj_nlt : ¬ (f j).val < triBaseN k := by change ¬ (f j).val < nb; simp only [f]; omega
            have hfj_ge : nb ≤ (f j).val := by simp only [f]; omega
            have hfj_div : ((f j).val - nb) / 9 = g.val := by simp only [f]; omega
            simp only [Bool.and_eq_true]
            constructor
            · simp only [triangulatedGadgetGraph, hv_lt, hfj_nlt, decide_true, decide_false,
                Bool.and_false, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
              exact hs j hj
            · simp [S, hfj_ge, hfj_div]
        _ ≤ countFin (fun u => (triangulatedGadgetGraph k).adj v u && S g u) :=
            countFin_comp_le_of_inj f (fun u => (triangulatedGadgetGraph k).adj v u && S g u) hinj
    rcases hBv with (hva | hvb) | hvc
    · apply step 0; intro j hj
      dsimp only [baseToGadgetAdj]
      have hdiv : ((f j).val - nb) / 9 = g.val := by simp only [f]; omega
      have hmod : ((f j).val - nb) % 9 = j.val := by simp only [f]; omega
      rw [hdiv, hfv]
      have hfin : (⟨((f j).val - nb) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = j := Fin.ext hmod
      rw [hfin]; simp [hva, hj]
    · apply step 1; intro j hj
      dsimp only [baseToGadgetAdj]
      have hdiv : ((f j).val - nb) / 9 = g.val := by simp only [f]; omega
      have hmod : ((f j).val - nb) % 9 = j.val := by simp only [f]; omega
      rw [hdiv, hfv]
      have hfin : (⟨((f j).val - nb) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = j := Fin.ext hmod
      rw [hfin]; simp [hvb, hj]
    · apply step 2; intro j hj
      dsimp only [baseToGadgetAdj]
      have hdiv : ((f j).val - nb) / 9 = g.val := by simp only [f]; omega
      have hmod : ((f j).val - nb) % 9 = j.val := by simp only [f]; omega
      rw [hdiv, hfv]
      have hfin : (⟨((f j).val - nb) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = j := Fin.ext hmod
      rw [hfin]; simp [hvc, hj]
  · exact h

/-! ### Exact Edge Count `numEdges (triangulatedGadgetGraph k) = 3 * n - 6` -/

theorem bipyramid_dirEdges (m : Nat) (hm : 3 ≤ m) :
    sumFin (fun u : Fin (m + 2) => countFin (fun v : Fin (m + 2) => bipyramidAdj m u.val v.val)) =
      6 * m := by
  have hcast : m + 2 = 2 + m := Nat.add_comm m 2
  have hdeg0 : countFin (fun v : Fin (m + 2) => bipyramidAdj m 0 v.val) = m := by
    have h1 : countFin (fun v : Fin (m + 2) => bipyramidAdj m 0 v.val) =
        countFin (fun v : Fin (2 + m) => bipyramidAdj m 0 v.val) := by
      rw [hcast]
    rw [h1, countFin_split_add]
    have hleft : countFin (fun u : Fin 2 => bipyramidAdj m 0 (Fin.castAdd m u).val) = 0 := by
      apply countFin_eq_zero; intro u
      have hu : (Fin.castAdd m u).val = 0 ∨ (Fin.castAdd m u).val = 1 := by
        simp only [castAdd_val]; omega
      rcases hu with h | h <;> rw [h] <;> simp [bipyramidAdj]
    have hright : countFin (fun v : Fin m => bipyramidAdj m 0 (Fin.natAdd 2 v).val) = m := by
      rw [countFin_congr _ (fun _ => true) (fun v => by
        have hv1 : 2 ≤ (Fin.natAdd 2 v).val := by simp [Fin.natAdd]
        have hv2 : (Fin.natAdd 2 v).val < m + 2 := by simp [Fin.natAdd]; omega
        simp only [bipyramidAdj, beq_self_eq_true, Bool.true_and, hv1, hv2, decide_true,
          Bool.true_or])]
      exact countFin_all_true m
    omega
  have hdeg1 : countFin (fun v : Fin (m + 2) => bipyramidAdj m 1 v.val) = m := by
    have h1 : countFin (fun v : Fin (m + 2) => bipyramidAdj m 1 v.val) =
        countFin (fun v : Fin (2 + m) => bipyramidAdj m 1 v.val) := by
      rw [hcast]
    rw [h1, countFin_split_add]
    have hleft : countFin (fun u : Fin 2 => bipyramidAdj m 1 (Fin.castAdd m u).val) = 0 := by
      apply countFin_eq_zero; intro u
      have hu : (Fin.castAdd m u).val = 0 ∨ (Fin.castAdd m u).val = 1 := by
        simp only [castAdd_val]; omega
      rcases hu with h | h <;> rw [h] <;> simp [bipyramidAdj]
    have hright : countFin (fun v : Fin m => bipyramidAdj m 1 (Fin.natAdd 2 v).val) = m := by
      rw [countFin_congr _ (fun _ => true) (fun v => by
        have hv1 : 2 ≤ (Fin.natAdd 2 v).val := by simp [Fin.natAdd]
        have hv2 : (Fin.natAdd 2 v).val < m + 2 := by simp [Fin.natAdd]; omega
        simp only [bipyramidAdj, beq_self_eq_true, Bool.true_and, hv1, hv2, decide_true,
          Bool.or_true, Bool.true_or])]
      exact countFin_all_true m
    omega
  have hdegr : ∀ r : Fin m,
      countFin (fun v : Fin (m + 2) => bipyramidAdj m (2 + r.val) v.val) = 4 := by
    intro r
    have h1 : countFin (fun v : Fin (m + 2) => bipyramidAdj m (2 + r.val) v.val) =
        countFin (fun v : Fin (2 + m) => bipyramidAdj m (2 + r.val) v.val) := by
      rw [hcast]
    rw [h1, countFin_split_add]
    have hleft : countFin (fun u : Fin 2 => bipyramidAdj m (2 + r.val) (Fin.castAdd m u).val) = 2 := by
      rw [countFin_congr _ (fun _ => true) (fun u => by
        have hu : (Fin.castAdd m u).val = 0 ∨ (Fin.castAdd m u).val = 1 := by
          simp only [castAdd_val]; omega
        have hr1 : 2 ≤ 2 + r.val := by omega
        have hr2 : 2 + r.val < m + 2 := by omega
        rcases hu with h | h <;> rw [h] <;>
          simp only [bipyramidAdj, beq_self_eq_true, Bool.true_and, hr1, hr2, decide_true,
            Bool.and_true, Bool.or_true, Bool.true_or])]
      exact countFin_all_true 2
    have hright : countFin (fun v : Fin m => bipyramidAdj m (2 + r.val) (Fin.natAdd 2 v).val) = 2 := by
      let nxt : Fin m := ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let prv : Fin m := ⟨(r.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hne : nxt ≠ prv := by
        intro heq
        have hv : (r.val + 1) % m = (r.val + m - 1) % m := congrArg Fin.val heq
        by_cases h0 : r.val = 0
        · rw [h0] at hv
          simp only [Nat.zero_add] at hv
          rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv
          omega
        · by_cases hlast : r.val + 1 = m
          · have h1' : (r.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
            have h2' : (r.val + m - 1) % m = m - 2 := by
              have : r.val + m - 1 = (m - 2) + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have h1' : (r.val + 1) % m = r.val + 1 := Nat.mod_eq_of_lt (by omega)
            have h2' : (r.val + m - 1) % m = r.val - 1 := by
              have : r.val + m - 1 = (r.val - 1) + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
      have hcongr : countFin (fun v : Fin m => bipyramidAdj m (2 + r.val) (Fin.natAdd 2 v).val) =
          countFin (fun v : Fin m => decide (v = nxt) || decide (v = prv)) := by
        apply countFin_congr; intro v
        have hv1 : 2 ≤ (Fin.natAdd 2 v).val := by simp [Fin.natAdd]
        have hv2 : (Fin.natAdd 2 v).val < m + 2 := by simp [Fin.natAdd]; omega
        have hv_sub : (Fin.natAdd 2 v).val - 2 = v.val := by simp [Fin.natAdd]
        have hr_sub : 2 + r.val - 2 = r.val := by omega
        have hiff1 : ((r.val + 1) % m = v.val) ↔ v = nxt := by
          constructor
          · intro h; exact Fin.ext h.symm
          · intro h; exact (congrArg Fin.val h).symm
        have hiff2 : ((v.val + 1) % m = r.val) ↔ v = prv := by
          constructor
          · intro h
            apply Fin.ext
            dsimp only [prv]
            by_cases hvl : v.val + 1 < m
            · rw [Nat.mod_eq_of_lt hvl] at h
              have : r.val + m - 1 = v.val + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
            · have hvlast : v.val + 1 = m := by omega
              rw [hvlast, Nat.mod_self] at h
              rw [← h]; simp only [Nat.zero_add]
              rw [Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
          · intro h
            have hv_eq : v.val = (r.val + m - 1) % m := congrArg Fin.val h
            rw [hv_eq]
            by_cases h0 : r.val = 0
            · rw [h0]; simp only [Nat.zero_add]
              rw [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
              have : m - 1 + 1 = m := by omega
              rw [this, Nat.mod_self]
            · have : r.val + m - 1 = (r.val - 1) + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r.val - 1 < m)]
              have : r.val - 1 + 1 = r.val := by omega
              rw [this, Nat.mod_eq_of_lt r.isLt]
        have hr0 : (2 + r.val == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
        have hr1 : (2 + r.val == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
        have hv0 : ((Fin.natAdd 2 v).val == 0) = false := by simp only [Fin.natAdd, beq_eq_false_iff_ne]; omega
        have hv1' : ((Fin.natAdd 2 v).val == 1) = false := by simp only [Fin.natAdd, beq_eq_false_iff_ne]; omega
        have hr2 : 2 ≤ 2 + r.val := by omega
        have hrm : 2 + r.val < m + 2 := by omega
        simp only [bipyramidAdj, hv1, hv2, hv_sub, hr_sub, hr0, hr1, hv0, hv1', hr2, hrm,
          decide_true, Bool.false_or, Bool.true_and, Bool.and_true]
        by_cases h1' : v = nxt
        · simp [h1', hiff1.mpr h1']
        · by_cases h2' : v = prv
          · have h2eq : (v.val + 1) % m = r.val := hiff2.mpr h2'
            rw [h2eq]; simp [h2']
          · have hn1 : ((r.val + 1) % m == v.val) = false := by
              simp only [beq_eq_false_iff_ne]; exact fun h => h1' (hiff1.mp h)
            have hn2 : ((v.val + 1) % m == r.val) = false := by
              simp only [beq_eq_false_iff_ne]; exact fun h => h2' (hiff2.mp h)
            simp [h1', h2', hn1, hn2]
      rw [hcongr]
      have hsp := countFin_split (fun v : Fin m => decide (v = nxt) || decide (v = prv))
        (fun v : Fin m => decide (v = nxt))
      have ha : countFin (fun v : Fin m => (decide (v = nxt) || decide (v = prv)) && decide (v = nxt)) = 1 := by
        rw [countFin_congr _ (fun v => decide (v = nxt)) (fun v => by
          by_cases h : v = nxt <;> simp [h])]
        exact countFin_single nxt
      have hb : countFin (fun v : Fin m => (decide (v = nxt) || decide (v = prv)) && !decide (v = nxt)) = 1 := by
        rw [countFin_congr _ (fun v => decide (v = prv)) (fun v => by
          by_cases hv1 : v = nxt
          · subst hv1; simp [hne]
          · simp [hv1])]
        exact countFin_single prv
      omega
    omega
  have hsum : sumFin (fun u : Fin (m + 2) => countFin (fun v : Fin (m + 2) => bipyramidAdj m u.val v.val)) =
      sumFin (fun u : Fin (2 + m) => countFin (fun v : Fin (m + 2) => bipyramidAdj m u.val v.val)) := by
    rw [hcast]
  rw [hsum, sumFin_split_add]
  have hleft : sumFin (fun u : Fin 2 => countFin (fun v : Fin (m + 2) => bipyramidAdj m (Fin.castAdd m u).val v.val)) =
      2 * m := by
    simp only [sumFin, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, castAdd_val, Fin.val_zero, Fin.val_succ]
    rw [hdeg0, hdeg1]; omega
  have hright : sumFin (fun r : Fin m => countFin (fun v : Fin (m + 2) => bipyramidAdj m (Fin.natAdd 2 r).val v.val)) =
      4 * m := by
    rw [sumFin_congr _ (fun _ => 4) (fun r => by simpa [Fin.natAdd] using hdegr r)]
    rw [sumFin_const]; omega
  omega

theorem mul_add_lt_mul {k d : Nat} (g : Fin k) (j : Fin d) : d * g.val + j.val < d * k := by
  have h1 : d * g.val + d = d * (g.val + 1) := (Nat.mul_succ d g.val).symm
  have h2 : d * (g.val + 1) ≤ d * k := Nat.mul_le_mul_left d g.isLt
  omega

theorem sumFin_mul_split {k d : Nat} (f : Fin (d * k) → Nat) :
    sumFin f = sumFin (fun g : Fin k => sumFin (fun j : Fin d => f ⟨d * g.val + j.val, mul_add_lt_mul g j⟩)) := by
  induction k with
  | zero =>
    simp [sumFin]
  | succ k' ih =>
    have hmul : d * (k' + 1) = d * k' + d := Nat.mul_succ d k'
    have h1 : sumFin f = sumFin (fun x : Fin (d * k' + d) => f ⟨x.val, by omega⟩) := by
      cases hmul; rfl
    rw [h1, sumFin_split_add]
    have hleft := ih (fun x : Fin (d * k') => f ⟨x.val, by omega⟩)
    rw [sumFin_split_add (a := k') (b := 1)]
    have hright : sumFin (fun x : Fin 1 =>
        sumFin (fun j : Fin d => f ⟨d * (Fin.natAdd k' x).val + j.val, mul_add_lt_mul (Fin.natAdd k' x) j⟩)) =
        sumFin (fun v : Fin d => f ⟨(Fin.natAdd (d * k') v).val, by omega⟩) := by
      simp only [sumFin, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Fin.natAdd, Fin.val_zero, Nat.add_zero]
    rw [hright]
    exact congrArg (· + _) hleft

theorem countFin_mul_split {k d : Nat} (p : Fin (d * k) → Bool) :
    countFin p = sumFin (fun g : Fin k => countFin (fun j : Fin d => p ⟨d * g.val + j.val, mul_add_lt_mul g j⟩)) := by
  rw [← sumFin_count_indicator p, sumFin_mul_split]
  apply sumFin_congr; intro g
  exact sumFin_count_indicator _

/-- **Exact Maximal Planar Triangulation Edge Count**:
    `numEdges (triangulatedGadgetGraph k) = 3 * triTotalN k - 6` for all `k : Nat`. -/
theorem triangulatedGadgetGraph_numEdges (k : Nat) :
    numEdges (triangulatedGadgetGraph k) = 3 * triTotalN k - 6 := by
  let G := triangulatedGadgetGraph k
  let rm := bipyramidRim k
  let nb := triBaseN k
  have hrm3 : 3 ≤ rm := bipyramidRim_ge3 k
  have h2rm : k ≤ 2 * rm := two_mul_bipyramidRim_ge k
  have htwo := two_mul_numEdges G
  -- Compute dirEdges G = 6 * rm + 54 * k
  have hdir : dirEdges G = 6 * rm + 54 * k := by
    unfold dirEdges
    change sumFin (fun u : Fin (nb + 9 * k) => countFin (fun v : Fin (nb + 9 * k) => G.adj u v)) = _
    rw [sumFin_split_add]
    have hsplit_inner : ∀ u : Fin (nb + 9 * k),
        countFin (fun v : Fin (nb + 9 * k) => G.adj u v) =
          countFin (fun v : Fin nb => G.adj u (Fin.castAdd (9 * k) v)) +
          countFin (fun v : Fin (9 * k) => G.adj u (Fin.natAdd nb v)) :=
      fun u => countFin_split_add _
    -- Block 1: base-to-base = 6 * rm
    -- Block 2: base-to-gadget = 12 * k
    -- Block 3: gadget-to-base = 12 * k
    -- Block 4: gadget-to-gadget = 30 * k
    have h11 : sumFin (fun u : Fin nb => countFin (fun v : Fin nb =>
        G.adj (Fin.castAdd (9 * k) u) (Fin.castAdd (9 * k) v))) = 6 * rm := by
      have heq : sumFin (fun u : Fin nb => countFin (fun v : Fin nb =>
          G.adj (Fin.castAdd (9 * k) u) (Fin.castAdd (9 * k) v))) =
          sumFin (fun u : Fin (rm + 2) => countFin (fun v : Fin (rm + 2) => bipyramidAdj rm u.val v.val)) := by
        apply sumFin_congr; intro u
        apply countFin_congr; intro v
        have hu : u.val < triBaseN k := u.isLt
        have hv : v.val < triBaseN k := v.isLt
        simp only [G, triangulatedGadgetGraph, castAdd_val, hu, hv, decide_true, Bool.and_self,
          ↓reduceIte]; rfl
      rw [heq]
      exact bipyramid_dirEdges rm hrm3
    have h21 : sumFin (fun u : Fin (9 * k) => countFin (fun v : Fin nb =>
        G.adj (Fin.natAdd nb u) (Fin.castAdd (9 * k) v))) = 12 * k := by
      rw [sumFin_mul_split]
      have hper : ∀ g : Fin k,
          sumFin (fun j : Fin 9 => countFin (fun v : Fin nb =>
            G.adj (Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩) (Fin.castAdd (9 * k) v))) = 12 := by
        intro g
        have hfb := faceVerts_bounds_distinct rm g.val hrm3 (by omega)
        rcases hfv : faceVerts rm g.val with ⟨a, b, c⟩
        rw [hfv] at hfb
        have hnb : nb = rm + 2 := rfl
        have hrew : sumFin (fun j : Fin 9 => countFin (fun v : Fin nb =>
            G.adj (Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩) (Fin.castAdd (9 * k) v))) =
            sumFin (fun j : Fin 9 => sumFin (fun v : Fin nb =>
              if (v.val == a && gadgetBndAdj 0 j) ||
                 (v.val == b && gadgetBndAdj 1 j) ||
                 (v.val == c && gadgetBndAdj 2 j) then 1 else 0)) := by
          apply sumFin_congr; intro j
          rw [sumFin_count_indicator]
          apply countFin_congr; intro v
          have hu_nlt : ¬ (Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩).val < triBaseN k := by
            change ¬ (Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩).val < nb
            simp only [Fin.natAdd]; omega
          have hv_lt : (Fin.castAdd (9 * k) v).val < triBaseN k := v.isLt
          simp only [G, triangulatedGadgetGraph, hu_nlt, hv_lt, decide_false, decide_true,
            Bool.false_and, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          change baseToGadgetAdj rm nb (Fin.castAdd (9 * k) v).val (nb + (9 * g.val + j.val)) = _
          simp only [castAdd_val]
          dsimp only [baseToGadgetAdj]
          have hdiv : (nb + (9 * g.val + j.val) - nb) / 9 = g.val := by omega
          have hmod : (nb + (9 * g.val + j.val) - nb) % 9 = j.val := by omega
          rw [hdiv, hfv]
          have hfin : (⟨(nb + (9 * g.val + j.val) - nb) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = j :=
            Fin.ext hmod
          rw [hfin]
        rw [hrew, sumFin_swap]
        have hsum_v : sumFin (fun v : Fin nb => sumFin (fun j : Fin 9 =>
            if (v.val == a && gadgetBndAdj 0 j) ||
               (v.val == b && gadgetBndAdj 1 j) ||
               (v.val == c && gadgetBndAdj 2 j) then 1 else 0)) =
            countFin (fun j : Fin 9 => gadgetBndAdj 0 j) +
            countFin (fun j : Fin 9 => gadgetBndAdj 1 j) +
            countFin (fun j : Fin 9 => gadgetBndAdj 2 j) := by
          have hstep : ∀ v : Fin nb,
              sumFin (fun j : Fin 9 =>
                if (v.val == a && gadgetBndAdj 0 j) ||
                   (v.val == b && gadgetBndAdj 1 j) ||
                   (v.val == c && gadgetBndAdj 2 j) then 1 else 0) =
              (if v.val == a then countFin (fun j : Fin 9 => gadgetBndAdj 0 j) else 0) +
              (if v.val == b then countFin (fun j : Fin 9 => gadgetBndAdj 1 j) else 0) +
              (if v.val == c then countFin (fun j : Fin 9 => gadgetBndAdj 2 j) else 0) := by
            intro v
            rw [sumFin_count_indicator]
            by_cases hva : v.val = a
            · have hvb : (v.val == b) = false := by simp only [beq_eq_false_iff_ne]; omega
              have hvc : (v.val == c) = false := by simp only [beq_eq_false_iff_ne]; omega
              have hva' : (v.val == a) = true := by simp [hva]
              simp [hva', hvb, hvc]
            · by_cases hvb : v.val = b
              · have hva' : (v.val == a) = false := by simp only [beq_eq_false_iff_ne]; exact hva
                have hvc : (v.val == c) = false := by simp only [beq_eq_false_iff_ne]; omega
                have hvb' : (v.val == b) = true := by simp [hvb]
                simp [hva', hvb', hvc]
              · by_cases hvc : v.val = c
                · have hva' : (v.val == a) = false := by simp only [beq_eq_false_iff_ne]; exact hva
                  have hvb' : (v.val == b) = false := by simp only [beq_eq_false_iff_ne]; exact hvb
                  have hvc' : (v.val == c) = true := by simp [hvc]
                  simp [hva', hvb', hvc']
                · have hva' : (v.val == a) = false := by simp only [beq_eq_false_iff_ne]; exact hva
                  have hvb' : (v.val == b) = false := by simp only [beq_eq_false_iff_ne]; exact hvb
                  have hvc' : (v.val == c) = false := by simp only [beq_eq_false_iff_ne]; exact hvc
                  simp only [hva', hvb', hvc', Bool.false_and, Bool.false_or,
                    Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                  exact countFin_eq_zero _ (fun _ => rfl)
          rw [sumFin_congr _ _ hstep, sumFin_add, sumFin_add,
              sumFin_if_const, sumFin_if_const, sumFin_if_const]
          have hca : countFin (fun v : Fin nb => v.val == a) = 1 := by
            rw [countFin_congr _ (fun v : Fin nb => decide (v = ⟨a, by omega⟩))
              (fun v => by by_cases h : v.val = a <;> simp [h, Fin.ext_iff])]
            exact countFin_single ⟨a, by omega⟩
          have hcb : countFin (fun v : Fin nb => v.val == b) = 1 := by
            rw [countFin_congr _ (fun v : Fin nb => decide (v = ⟨b, by omega⟩))
              (fun v => by by_cases h : v.val = b <;> simp [h, Fin.ext_iff])]
            exact countFin_single ⟨b, by omega⟩
          have hcc : countFin (fun v : Fin nb => v.val == c) = 1 := by
            rw [countFin_congr _ (fun v : Fin nb => decide (v = ⟨c, by omega⟩))
              (fun v => by by_cases h : v.val = c <;> simp [h, Fin.ext_iff])]
            exact countFin_single ⟨c, by omega⟩
          rw [hca, hcb, hcc]; omega
        rw [hsum_v]
        have h12 : countFin (fun j : Fin 9 => gadgetBndAdj 0 j) +
            countFin (fun j : Fin 9 => gadgetBndAdj 1 j) +
            countFin (fun j : Fin 9 => gadgetBndAdj 2 j) = 12 := by decide
        exact h12
      rw [sumFin_congr _ (fun _ => 12) hper, sumFin_const]; omega
    have h12 : sumFin (fun u : Fin nb => countFin (fun v : Fin (9 * k) =>
        G.adj (Fin.castAdd (9 * k) u) (Fin.natAdd nb v))) = 12 * k := by
      have hswap : sumFin (fun u : Fin nb => countFin (fun v : Fin (9 * k) =>
          G.adj (Fin.castAdd (9 * k) u) (Fin.natAdd nb v))) =
          sumFin (fun v : Fin (9 * k) => countFin (fun u : Fin nb =>
            G.adj (Fin.natAdd nb v) (Fin.castAdd (9 * k) u))) := by
        have h1 : sumFin (fun u : Fin nb => countFin (fun v : Fin (9 * k) =>
            G.adj (Fin.castAdd (9 * k) u) (Fin.natAdd nb v))) =
            sumFin (fun u : Fin nb => sumFin (fun v : Fin (9 * k) =>
              if G.adj (Fin.castAdd (9 * k) u) (Fin.natAdd nb v) then 1 else 0)) :=
          sumFin_congr _ _ (fun _ => (sumFin_count_indicator _).symm)
        rw [h1, sumFin_swap]
        apply sumFin_congr; intro v
        rw [sumFin_count_indicator]
        apply countFin_congr; intro u
        exact G.symm _ _
      rw [hswap]; exact h21
    have h22 : sumFin (fun u : Fin (9 * k) => countFin (fun v : Fin (9 * k) =>
        G.adj (Fin.natAdd nb u) (Fin.natAdd nb v))) = 30 * k := by
      rw [sumFin_mul_split]
      have hper : ∀ g : Fin k,
          sumFin (fun j : Fin 9 => countFin (fun v : Fin (9 * k) =>
            G.adj (Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩) (Fin.natAdd nb v))) = 30 := by
        intro g
        have hinner : ∀ j : Fin 9,
            countFin (fun v : Fin (9 * k) =>
              G.adj (Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩) (Fin.natAdd nb v)) =
            countFin (fun j2 : Fin 9 => gadgetIntAdj j j2) := by
          intro j
          rw [countFin_mul_split]
          have hg_eq : ∀ g2 : Fin k,
              countFin (fun j2 : Fin 9 =>
                G.adj (Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩)
                      (Fin.natAdd nb ⟨9 * g2.val + j2.val, mul_add_lt_mul g2 j2⟩)) =
              if g2 = g then countFin (fun j2 : Fin 9 => gadgetIntAdj j j2) else 0 := by
            intro g2
            have hu_nlt : ¬ (Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩).val < triBaseN k := by
              change ¬ (Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩).val < nb
              simp only [Fin.natAdd]; omega
            by_cases hgg : g2 = g
            · subst g2
              simp only [↓reduceIte]
              apply countFin_congr; intro j2
              have hv_nlt : ¬ (Fin.natAdd nb ⟨9 * g.val + j2.val, mul_add_lt_mul g j2⟩).val < triBaseN k := by
                change ¬ (Fin.natAdd nb ⟨9 * g.val + j2.val, mul_add_lt_mul g j2⟩).val < nb
                simp only [Fin.natAdd]; omega
              simp only [G, triangulatedGadgetGraph, hu_nlt, hv_nlt, decide_false, Bool.and_self,
                Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have hd1 : ((Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩).val - triBaseN k) / 9 = g.val := by
                change (nb + (9 * g.val + j.val) - nb) / 9 = g.val; omega
              have hm1 : ((Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩).val - triBaseN k) % 9 = j.val := by
                change (nb + (9 * g.val + j.val) - nb) % 9 = j.val; omega
              have hd2 : ((Fin.natAdd nb ⟨9 * g.val + j2.val, mul_add_lt_mul g j2⟩).val - triBaseN k) / 9 = g.val := by
                change (nb + (9 * g.val + j2.val) - nb) / 9 = g.val; omega
              have hm2 : ((Fin.natAdd nb ⟨9 * g.val + j2.val, mul_add_lt_mul g j2⟩).val - triBaseN k) % 9 = j2.val := by
                change (nb + (9 * g.val + j2.val) - nb) % 9 = j2.val; omega
              rw [hd1, hd2]
              simp only [beq_self_eq_true, Bool.true_and]
              have hf1 : (⟨((Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩).val - triBaseN k) % 9,
                  Nat.mod_lt _ (by decide)⟩ : Fin 9) = j := Fin.ext hm1
              have hf2 : (⟨((Fin.natAdd nb ⟨9 * g.val + j2.val, mul_add_lt_mul g j2⟩).val - triBaseN k) % 9,
                  Nat.mod_lt _ (by decide)⟩ : Fin 9) = j2 := Fin.ext hm2
              rw [hf1, hf2]
            · simp only [hgg, ↓reduceIte]
              apply countFin_eq_zero; intro j2
              have hv_nlt : ¬ (Fin.natAdd nb ⟨9 * g2.val + j2.val, mul_add_lt_mul g2 j2⟩).val < triBaseN k := by
                change ¬ (Fin.natAdd nb ⟨9 * g2.val + j2.val, mul_add_lt_mul g2 j2⟩).val < nb
                simp only [Fin.natAdd]; omega
              simp only [G, triangulatedGadgetGraph, hu_nlt, hv_nlt, decide_false, Bool.and_self,
                Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have hd1 : ((Fin.natAdd nb ⟨9 * g.val + j.val, mul_add_lt_mul g j⟩).val - triBaseN k) / 9 = g.val := by
                change (nb + (9 * g.val + j.val) - nb) / 9 = g.val; omega
              have hd2 : ((Fin.natAdd nb ⟨9 * g2.val + j2.val, mul_add_lt_mul g2 j2⟩).val - triBaseN k) / 9 = g2.val := by
                change (nb + (9 * g2.val + j2.val) - nb) / 9 = g2.val; omega
              have hne : g.val ≠ g2.val := fun h => hgg (Fin.ext h.symm)
              rw [hd1, hd2]; simp [hne]
          rw [sumFin_congr _ _ hg_eq]
          have hif := sumFin_if_const (fun g2 : Fin k => decide (g2 = g))
            (countFin (fun j2 : Fin 9 => gadgetIntAdj j j2))
          rw [countFin_single, Nat.one_mul] at hif
          simpa using hif
        rw [sumFin_congr _ _ hinner]
        exact gadget_int_dirEdges
      rw [sumFin_congr _ (fun _ => 30) hper, sumFin_const]; omega
    have hL : sumFin (fun u : Fin nb => countFin (fun v : Fin (nb + 9 * k) =>
        G.adj (Fin.castAdd (9 * k) u) v)) = 6 * rm + 12 * k := by
      rw [sumFin_congr _ _ (fun u => hsplit_inner (Fin.castAdd (9 * k) u)), sumFin_add, h11, h12]
    have hR : sumFin (fun u : Fin (9 * k) => countFin (fun v : Fin (nb + 9 * k) =>
        G.adj (Fin.natAdd nb u) v)) = 12 * k + 30 * k := by
      rw [sumFin_congr _ _ (fun u => hsplit_inner (Fin.natAdd nb u)), sumFin_add, h21, h22]
    rw [hL, hR]; omega
  have htot : triTotalN k = rm + 2 + 9 * k := rfl
  change 2 * numEdges G = dirEdges G at htwo
  change numEdges G = 3 * triTotalN k - 6
  omega

/-! ## 5. Fast Kernel-Verified Reduction Checker (`RawGraph`) -/

/-- Flat list-based representation of an `ActiveGraph` for fast kernel reduction without
    nested closure blowup. -/
structure RawGraph where
  n      : Nat
  active : List Bool
  adj    : List (List Bool)

def rawActive (R : RawGraph) (v : Nat) : Bool :=
  R.active.getD v false

def rawAdj (R : RawGraph) (u w : Nat) : Bool :=
  (R.adj.getD u []).getD w false

def rawDeg (R : RawGraph) (v : Nat) : Nat :=
  (R.adj.getD v []).countP id

def rawOfActive {n : Nat} (H : ActiveGraph n) : RawGraph where
  n := n
  active := (List.finRange n).map H.active
  adj := (List.finRange n).map (fun u => (List.finRange n).map (fun w => H.adj u w))

def rawReduceStep (R : RawGraph) (v : Nat) : RawGraph :=
  let nv := R.adj.getD v []
  let active' := (List.range R.n).map (fun u => if u == v then false else rawActive R u)
  let adj' := (List.range R.n).map (fun u =>
    if u == v then List.replicate R.n false
    else
      let row := R.adj.getD u []
      let uAdjV := nv.getD u false
      (List.range R.n).map (fun w =>
        if w == v || u == w then false
        else if uAdjV && nv.getD w false then !(row.getD w false)
        else row.getD w false))
  ⟨R.n, active', adj'⟩

def rawCheckSeq : RawGraph → List Nat → Bool
  | R, [] => R.active.all (fun b => !b)
  | R, v :: rest =>
    decide (v < R.n) && rawActive R v && decide (rawDeg R v ≤ 3) &&
    rawCheckSeq (rawReduceStep R v) rest

def RawMatches {n : Nat} (H : ActiveGraph n) (R : RawGraph) : Prop :=
  R.n = n ∧
  R.active.length = n ∧
  R.adj.length = n ∧
  (∀ u : Fin n, rawActive R u.val = H.active u) ∧
  (∀ u : Fin n, (R.adj.getD u.val []).length = n) ∧
  (∀ u w : Fin n, rawAdj R u.val w.val = H.adj u w)

theorem list_getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

theorem rawMatches_of_active {n : Nat} (H : ActiveGraph n) :
    RawMatches H (rawOfActive H) := by
  refine ⟨rfl, by simp [rawOfActive], by simp [rawOfActive], ?_, ?_, ?_⟩
  · intro u
    simp [rawActive, rawOfActive, List.getD, u.isLt]
  · intro u
    simp [rawOfActive, List.getD, u.isLt]
  · intro u w
    simp [rawAdj, rawOfActive, List.getD, u.isLt, w.isLt]

theorem rawDeg_eq_deg {n : Nat} (H : ActiveGraph n) (R : RawGraph)
    (hm : RawMatches H R) (v : Fin n) :
    rawDeg R v.val = deg H v := by
  rcases hm with ⟨_, _, _, _, hrowlen, hadj⟩
  unfold rawDeg deg countFin
  have hrow : R.adj.getD v.val [] = (List.finRange n).map (fun w => H.adj v w) := by
    apply List.ext_getElem
    · rw [hrowlen v]; simp
    · intro i h1 h2
      have hi : i < n := by rw [hrowlen v] at h1; exact h1
      have hget := hadj v ⟨i, hi⟩
      unfold rawAdj at hget
      rw [list_getD_eq_getElem _ _ _ h1] at hget
      rw [hget]; simp
  rw [hrow, List.countP_map]
  rfl

theorem rawMatches_reduceStep {n : Nat} (H : ActiveGraph n) (R : RawGraph)
    (hm : RawMatches H R) (v : Fin n) :
    RawMatches (reduceStep H v) (rawReduceStep R v.val) := by
  rcases hm with ⟨hn, hactlen, hadjlen, hact, hrowlen, hadj⟩
  refine ⟨hn, by simp [rawReduceStep, hn], by simp [rawReduceStep, hn], ?_, ?_, ?_⟩
  · intro u
    unfold rawActive rawReduceStep
    rw [hn]
    simp only [List.getD, List.getElem?_map, List.getElem?_range, u.isLt,
      Option.map_some, Option.getD_some]
    by_cases huv : u = v
    · subst huv; simp [reduceStep]
    · have hne : (u.val == v.val) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun h => huv (Fin.ext h)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, reduceStep, huv, beq_iff_eq]
      exact hact u
  · intro u
    unfold rawReduceStep
    rw [hn]
    simp only [List.getD, List.getElem?_map, List.getElem?_range, u.isLt,
      Option.map_some, Option.getD_some]
    split <;> simp
  · intro u w
    unfold rawAdj rawReduceStep
    rw [hn]
    simp only [List.getD, List.getElem?_map, List.getElem?_range, u.isLt,
      Option.map_some, Option.getD_some]
    by_cases huv : u = v
    · subst huv
      simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_replicate, w.isLt,
        Option.getD_some, reduceStep, Bool.true_or]
    · have huv' : (u.val == v.val) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun h => huv (Fin.ext h)
      simp only [huv', Bool.false_eq_true, ↓reduceIte, List.getElem?_map, List.getElem?_range,
        w.isLt, Option.map_some, Option.getD_some]
      by_cases hwv : w = v
      · subst hwv; simp [reduceStep]
      · have hwv' : (w.val == v.val) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun h => hwv (Fin.ext h)
        by_cases huw : u = w
        · subst huw; simp [reduceStep]
        · have huw' : (u.val == w.val) = false := by
            simp only [beq_eq_false_iff_ne]; exact fun h => huw (Fin.ext h)
          have h1 : (R.adj.getD v.val []).getD u.val false = H.adj u v := by
            have := hadj v u; rw [H.symm v u] at this; exact this
          have h2 : (R.adj.getD v.val []).getD w.val false = H.adj w v := by
            have := hadj v w; rw [H.symm v w] at this; exact this
          have h3 : (R.adj.getD u.val []).getD w.val false = H.adj u w := hadj u w
          simp only [List.getD] at h1 h2 h3
          simp [reduceStep, huv, hwv, huw, hwv', huw', h1, h2, h3]

theorem mod2Reducible_of_rawCheckSeq_aux {n : Nat} (seq : List Nat) :
    ∀ (H : ActiveGraph n) (R : RawGraph),
      RawMatches H R → rawCheckSeq R seq = true → Mod2Reducible H := by
  induction seq with
  | nil =>
    intro H R hm hchk
    apply Mod2Reducible.empty
    intro v
    rcases hm with ⟨_, hactlen, _, hact, _, _⟩
    unfold rawCheckSeq at hchk
    rw [List.all_eq_true] at hchk
    have hmem : R.active[v.val]'(by omega) ∈ R.active := List.getElem_mem _
    have hfalse := hchk _ hmem
    have hv := hact v
    unfold rawActive at hv
    rw [list_getD_eq_getElem _ _ _ (by omega)] at hv
    rw [← hv]
    simpa using hfalse
  | cons v rest ih =>
    intro H R hm hchk
    unfold rawCheckSeq at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hv_lt : v < n := by rw [← hm.1]; exact hchk.1.1.1
    let vf : Fin n := ⟨v, hv_lt⟩
    have hv_act : H.active vf = true := by rw [← hm.2.2.2.1 vf]; exact hchk.1.1.2
    have hv_deg : deg H vf ≤ 3 := by rw [← rawDeg_eq_deg H R hm vf]; exact hchk.1.2
    exact Mod2Reducible.step H vf hv_act hv_deg
      (ih (reduceStep H vf) (rawReduceStep R v) (rawMatches_reduceStep H R hm vf) hchk.2)

theorem mod2Reducible_of_rawCheckSeq {n : Nat} (H : ActiveGraph n) (seq : List Nat)
    (h : rawCheckSeq (rawOfActive H) seq = true) :
    Mod2Reducible H :=
  mod2Reducible_of_rawCheckSeq_aux seq H (rawOfActive H) (rawMatches_of_active H) h

/-- Helper to add `m` ancillas to a `SimpleGraph n` given their neighbor lists in `0 .. n-1`. -/
def addAncillas {n m : Nat} (G : SimpleGraph n) (ancNbrs : Fin m → Fin n → Bool) :
    SimpleGraph (n + m) where
  adj u v :=
    if hu : u.val < n then
      if hv : v.val < n then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else ancNbrs ⟨v.val - n, by omega⟩ ⟨u.val, hu⟩
    else
      if hv : v.val < n then ancNbrs ⟨u.val - n, by omega⟩ ⟨v.val, hv⟩
      else false
  symm u v := by
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, ↓reduceDIte]; exact G.symm _ _
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
  loopless v := by
    by_cases hv : v.val < n
    · simp only [hv, ↓reduceDIte]; exact G.loopless _
    · simp only [hv, ↓reduceDIte]

theorem isInducedSubgraph_addAncillas {n m : Nat} (G : SimpleGraph n)
    (ancNbrs : Fin m → Fin n → Bool) :
    IsInducedSubgraph G (addAncillas G ancNbrs) := by
  intro u v
  simp [addAncillas, u.isLt, v.isLt]

/-! ## 6. Sharpness & Famous Planar Witnesses -/

/-- **Sharpness Witness (`u(octaChain 3) ≤ 2 < 3`)**:
    3 bridge-connected octahedra (`n = 18`) are unlocked by only 2 ancillas
    attached to `{1, 7, 13}` and `{0, 1, 2}`. -/
def octaChain3Anc : Fin 2 → Fin 18 → Bool
  | ⟨0, _⟩, u => u.val == 1 || u.val == 7 || u.val == 13
  | ⟨1, _⟩, u => u.val == 0 || u.val == 1 || u.val == 2

theorem octaChain3_ancilla_unlockable_2 : AncillaUnlockable (octaChain 3) 2 := by
  refine ⟨addAncillas (octaChain 3) octaChain3Anc,
    isInducedSubgraph_addAncillas _ _, ?_⟩
  apply mod2Reducible_of_rawCheckSeq _
    [19, 2, 0, 3, 4, 5, 18, 1, 7, 8, 11, 6, 13, 9, 10, 16, 17, 12, 14, 15]
  decide

/-- The 20-vertex Dodecahedron (3-regular, planar, girth 5):
    outer 5-cycle `0..4`, middle 10-cycle `5..14`, inner 5-cycle `15..19`. -/
def dodecaAdjRaw (u v : Nat) : Bool :=
  (u < 5 && v < 5 && ((u + 1) % 5 == v || (v + 1) % 5 == u)) ||
  (u < 5 && v == 5 + 2 * u) || (v < 5 && u == 5 + 2 * v) ||
  (5 ≤ u && u < 15 && 5 ≤ v && v < 15 && ((u - 5 + 1) % 10 == v - 5 || (v - 5 + 1) % 10 == u - 5)) ||
  (15 ≤ u && u < 20 && 15 ≤ v && v < 20 && ((u - 15 + 1) % 5 == v - 15 || (v - 15 + 1) % 5 == u - 15)) ||
  (15 ≤ u && u < 20 && v == 5 + 2 * (u - 15) + 1) ||
  (15 ≤ v && v < 20 && u == 5 + 2 * (v - 15) + 1)

def dodecahedron : SimpleGraph 20 where
  adj u v := dodecaAdjRaw u.val v.val
  symm u v := by revert u v; decide
  loopless v := by revert v; decide

theorem fourCycleFree_of_commonNbrs_le_one {n : Nat} (G : SimpleGraph n)
    (h : ∀ a c : Fin n, a ≠ c → countFin (fun b : Fin n => G.adj a b && G.adj b c) ≤ 1) :
    FourCycleFree G := by
  intro a b c d hac hbd hab hbc hcd
  cases hda : G.adj d a
  · rfl
  · exfalso
    have hle := h a c hac
    let p : Fin n → Bool := fun x => G.adj a x && G.adj x c
    have hpb : p b = true := by simp [p, hab, hbc]
    have hpd : p d = true := by simp [p, G.symm a d, hda, G.symm d c, hcd]
    have hsp := countFin_split p (fun x => decide (x = b))
    have h1 : countFin (fun x => p x && decide (x = b)) = 1 := by
      rw [countFin_congr _ (fun x => decide (x = b)) (fun x => by
        by_cases hxb : x = b
        · subst hxb; simp [hpb]
        · simp [hxb])]
      exact countFin_single b
    have hpos : 0 < countFin (fun x => p x && !decide (x = b)) :=
      (countFin_pos_iff _).mpr ⟨d, by simp [hpd, Ne.symm hbd]⟩
    change countFin p ≤ 1 at hle
    omega

theorem dodecahedron_not_mod2_reducible : ¬ Mod2Reducible dodecahedron.toActive := by
  apply girth5_not_mod2_reducible dodecahedron (by decide)
  · intro v; revert v; decide
  · intro a b c; revert a b c; decide
  · apply fourCycleFree_of_commonNbrs_le_one
    decide

theorem dodecahedron_not_unlockable_0 : ¬ AncillaUnlockable dodecahedron 0 := by
  rintro ⟨G', hind, hred⟩
  have heq : G'.toActive = dodecahedron.toActive := by
    have hadj : G'.adj = dodecahedron.adj := by
      funext u v; simpa using hind u v
    cases G'; simp only [SimpleGraph.toActive, dodecahedron] at hadj ⊢; congr
  rw [heq] at hred
  exact dodecahedron_not_mod2_reducible hred

def dodecaAnc : Fin 1 → Fin 20 → Bool
  | _, u => u.val == 0 || u.val == 1

theorem dodecahedron_ancilla_unlockable_1 : AncillaUnlockable dodecahedron 1 := by
  refine ⟨addAncillas dodecahedron dodecaAnc, isInducedSubgraph_addAncillas _ _, ?_⟩
  apply mod2Reducible_of_rawCheckSeq _
    [20, 0, 1, 2, 8, 4, 14, 5, 7, 6, 9, 11, 3, 10, 18, 12, 16, 17, 13, 15, 19]
  decide

/-- The 12-vertex Icosahedron (5-regular maximal planar triangulation):
    north pole `0`, upper 5-ring `1..5`, lower 5-ring `6..10`, south pole `11`. -/
def icosaAdjRaw (u v : Nat) : Bool :=
  (u == 0 && 1 ≤ v && v ≤ 5) || (v == 0 && 1 ≤ u && u ≤ 5) ||
  (1 ≤ u && u ≤ 5 && 1 ≤ v && v ≤ 5 && ((u - 1 + 1) % 5 == v - 1 || (v - 1 + 1) % 5 == u - 1)) ||
  (1 ≤ u && u ≤ 5 && 6 ≤ v && v ≤ 10 && (u - 1 == v - 6 || (v - 6 + 1) % 5 == u - 1)) ||
  (1 ≤ v && v ≤ 5 && 6 ≤ u && u ≤ 10 && (v - 1 == u - 6 || (u - 6 + 1) % 5 == v - 1)) ||
  (6 ≤ u && u ≤ 10 && 6 ≤ v && v ≤ 10 && ((u - 6 + 1) % 5 == v - 6 || (v - 6 + 1) % 5 == u - 6)) ||
  (u == 11 && 6 ≤ v && v ≤ 10) || (v == 11 && 6 ≤ u && u ≤ 10)

def icosahedron : SimpleGraph 12 where
  adj u v := icosaAdjRaw u.val v.val
  symm u v := by revert u v; decide
  loopless v := by revert v; decide

theorem icosahedron_not_mod2_reducible : ¬ Mod2Reducible icosahedron.toActive := by
  apply minDeg4_not_mod2_reducible
  · exact ⟨0, rfl⟩
  · decide

theorem icosahedron_not_unlockable_0 : ¬ AncillaUnlockable icosahedron 0 := by
  rintro ⟨G', hind, hred⟩
  have heq : G'.toActive = icosahedron.toActive := by
    have hadj : G'.adj = icosahedron.adj := by
      funext u v; simpa using hind u v
    cases G'; simp only [SimpleGraph.toActive, icosahedron] at hadj ⊢; congr
  rw [heq] at hred
  exact icosahedron_not_mod2_reducible hred

def icosaAnc : Fin 1 → Fin 12 → Bool
  | _, u => u.val == 0 || u.val == 1 || u.val == 2

theorem icosahedron_ancilla_unlockable_1 : AncillaUnlockable icosahedron 1 := by
  refine ⟨addAncillas icosahedron icosaAnc, isInducedSubgraph_addAncillas _ _, ?_⟩
  apply mod2Reducible_of_rawCheckSeq _
    [12, 0, 1, 2, 4, 7, 10, 3, 9, 5, 8, 6, 11]
  decide

/-! ## 7. Universal Edge-Count Upper Bound (`u(G) ≤ |E(G)|`) -/

/-- Any active graph with no edges is `Mod2Reducible`. -/
theorem mod2Reducible_of_edgeless {n : Nat} :
    ∀ k (H : ActiveGraph n),
      countFin H.active = k →
      (∀ u v, H.adj u v = false) →
      Mod2Reducible H := by
  intro k
  induction k with
  | zero =>
    intro H hcnt _
    apply Mod2Reducible.empty
    exact (countFin_eq_zero_iff H.active).mp hcnt
  | succ k' ih =>
    intro H hcnt hedg
    have hpos : 0 < countFin H.active := by omega
    obtain ⟨v, hv⟩ := (countFin_pos_iff _).mp hpos
    have hdeg0 : deg H v = 0 := countFin_eq_zero _ (fun u => hedg v u)
    apply Mod2Reducible.step H v hv (by omega)
    apply ih (reduceStep H v)
    · have hupd := countFin_upd H.active (reduceStep H v).active v
        (fun u huv => by simp [reduceStep, huv])
      have hv_new : (reduceStep H v).active v = false := by simp [reduceStep]
      rw [hv, hv_new] at hupd
      simp only [↓reduceIte, Bool.false_eq_true] at hupd
      omega
    · intro u w
      by_cases huv : u = v
      · subst huv; simp [reduceStep]
      · by_cases hwv : w = v
        · subst hwv; simp [reduceStep]
        · by_cases huw : u = w
          · subst huw; simp [reduceStep]
          · simp [reduceStep, hedg]

/-- Adding one inactive isolated vertex at index `N` preserves `Mod2Reducible`. -/
def liftInactive {N : Nat} (H : ActiveGraph N) : ActiveGraph (N + 1) where
  active u := if h : u.val < N then H.active ⟨u.val, h⟩ else false
  adj u v :=
    if hu : u.val < N then
      if hv : v.val < N then H.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
    else false
  symm u v := by
    by_cases hu : u.val < N <;> by_cases hv : v.val < N <;> simp [hu, hv, H.symm]
  loopless v := by
    by_cases hv : v.val < N <;> simp [hv, H.loopless]
  adj_active_left u v h := by
    by_cases hu : u.val < N
    · by_cases hv : v.val < N
      · simp only [hu, hv, ↓reduceDIte] at h ⊢
        exact H.adj_active_left _ _ h
      · simp [hu, hv] at h
    · simp [hu] at h

theorem deg_liftInactive {N : Nat} (H : ActiveGraph N) (v : Fin N) :
    deg (liftInactive H) (Fin.castAdd 1 v) = deg H v := by
  unfold deg
  rw [countFin_split_add]
  have hright : countFin (fun x : Fin 1 => (liftInactive H).adj (Fin.castAdd 1 v) (Fin.natAdd N x)) = 0 := by
    apply countFin_eq_zero; intro x
    simp [liftInactive]
  have hleft : countFin (fun u : Fin N => (liftInactive H).adj (Fin.castAdd 1 v) (Fin.castAdd 1 u)) =
      countFin (fun u : Fin N => H.adj v u) := by
    apply countFin_congr; intro u
    simp [liftInactive]
  omega

theorem reduceStep_liftInactive {N : Nat} (H : ActiveGraph N) (v : Fin N) :
    reduceStep (liftInactive H) (Fin.castAdd 1 v) = liftInactive (reduceStep H v) := by
  cases H
  simp only [reduceStep, liftInactive]
  congr 1
  · funext u
    by_cases hu : u.val < N
    · have hiff : (u == Fin.castAdd 1 v) = (⟨u.val, hu⟩ == v) := by
        by_cases h : u.val = v.val
        · have h1 : u = Fin.castAdd 1 v := Fin.ext h
          have h2 : (⟨u.val, hu⟩ : Fin N) = v := Fin.ext h
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h1 : u ≠ Fin.castAdd 1 v := fun heq => h (congrArg Fin.val heq)
          have h2 : (⟨u.val, hu⟩ : Fin N) ≠ v := fun heq => h (congrArg (Fin.val (n := N)) heq)
          rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      simp [hu, hiff]
    · have hne : u ≠ Fin.castAdd 1 v := by
        intro h; have := congrArg Fin.val h; simp only [castAdd_val] at this; omega
      simp [hu, hne]
  · funext u w
    by_cases hu : u.val < N <;> by_cases hw : w.val < N
    · have huv : (u == Fin.castAdd 1 v) = (⟨u.val, hu⟩ == v) := by
        by_cases h : u.val = v.val
        · have h1 : u = Fin.castAdd 1 v := Fin.ext h
          have h2 : (⟨u.val, hu⟩ : Fin N) = v := Fin.ext h
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h1 : u ≠ Fin.castAdd 1 v := fun heq => h (congrArg Fin.val heq)
          have h2 : (⟨u.val, hu⟩ : Fin N) ≠ v := fun heq => h (congrArg (Fin.val (n := N)) heq)
          rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      have hwv : (w == Fin.castAdd 1 v) = (⟨w.val, hw⟩ == v) := by
        by_cases h : w.val = v.val
        · have h1 : w = Fin.castAdd 1 v := Fin.ext h
          have h2 : (⟨w.val, hw⟩ : Fin N) = v := Fin.ext h
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h1 : w ≠ Fin.castAdd 1 v := fun heq => h (congrArg Fin.val heq)
          have h2 : (⟨w.val, hw⟩ : Fin N) ≠ v := fun heq => h (congrArg (Fin.val (n := N)) heq)
          rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      have huw : (u == w) = ((⟨u.val, hu⟩ : Fin N) == ⟨w.val, hw⟩) := by
        by_cases h : u.val = w.val
        · have h1 : u = w := Fin.ext h
          have h2 : (⟨u.val, hu⟩ : Fin N) = ⟨w.val, hw⟩ := Fin.ext h
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h1 : u ≠ w := fun heq => h (congrArg Fin.val heq)
          have h2 : (⟨u.val, hu⟩ : Fin N) ≠ ⟨w.val, hw⟩ := fun heq => h (congrArg (Fin.val (n := N)) heq)
          rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      simp [hu, hw, v.isLt, huv, hwv, huw]
    · have hne : w ≠ Fin.castAdd 1 v := by
        intro h; have := congrArg Fin.val h; simp only [castAdd_val] at this; omega
      simp [hu, hw, v.isLt, hne]
    · have hne : u ≠ Fin.castAdd 1 v := by
        intro h; have := congrArg Fin.val h; simp only [castAdd_val] at this; omega
      simp [hu, hw, v.isLt, hne]
    · have hne1 : u ≠ Fin.castAdd 1 v := by
        intro h; have := congrArg Fin.val h; simp only [castAdd_val] at this; omega
      have hne2 : w ≠ Fin.castAdd 1 v := by
        intro h; have := congrArg Fin.val h; simp only [castAdd_val] at this; omega
      simp [hu, hw, hne1, hne2]

theorem mod2Reducible_liftInactive {N : Nat} (H : ActiveGraph N) (h : Mod2Reducible H) :
    Mod2Reducible (liftInactive H) := by
  induction h with
  | empty H hemp =>
    apply Mod2Reducible.empty
    intro u
    by_cases hu : u.val < N
    · simp [liftInactive, hemp]
    · simp [liftInactive, hu]
  | step H v hv hdeg _ ih =>
    apply Mod2Reducible.step (liftInactive H) (Fin.castAdd 1 v)
    · simp [liftInactive, hv]
    · rw [deg_liftInactive]; exact hdeg
    · rw [reduceStep_liftInactive]; exact ih

/-- Remove a single undirected edge `{a, b}` from `G`. -/
def removeEdge {n : Nat} (G : SimpleGraph n) (a b : Fin n) : SimpleGraph n where
  adj u v := G.adj u v && !((u == a && v == b) || (u == b && v == a))
  symm u v := by
    rw [G.symm u v]
    cases (u == a) <;> cases (v == b) <;> cases (u == b) <;> cases (v == a) <;> simp
  loopless v := by simp [G.loopless]

theorem numEdges_removeEdge {n : Nat} (G : SimpleGraph n) (a b : Fin n)
    (hab : G.adj a b = true) :
    numEdges (removeEdge G a b) + 1 = numEdges G := by
  have hne : a ≠ b := fun h => by subst h; rw [G.loopless] at hab; cases hab
  have h1 := two_mul_numEdges G
  have h2 := two_mul_numEdges (removeEdge G a b)
  -- Show dirEdges (removeEdge G a b) + 2 = dirEdges G
  have hdir : dirEdges (removeEdge G a b) + 2 = dirEdges G := by
    unfold dirEdges
    have hrow : ∀ u : Fin n,
        countFin (fun w => (removeEdge G a b).adj u w) +
          (if u = a then 1 else 0) + (if u = b then 1 else 0) =
        countFin (fun w => G.adj u w) := by
      intro u
      by_cases hua : u = a
      · subst hua
        simp only [↓reduceIte, hne, Nat.add_zero]
        have hupd := countFin_upd (fun w => G.adj u w) (fun w => (removeEdge G u b).adj u w) b
          (fun w hwb => by
            by_cases hwu : w = u
            · subst hwu; simp [removeEdge, G.loopless]
            · simp [removeEdge, hwb, hwu])
        have hrem_f : (removeEdge G u b).adj u b = false := by simp [removeEdge]
        dsimp only at hupd
        rw [hab, hrem_f] at hupd
        simp only [↓reduceIte, Bool.false_eq_true] at hupd
        omega
      · by_cases hub : u = b
        · subst hub
          have hba : G.adj u a = true := by rw [G.symm]; exact hab
          simp only [hua, ↓reduceIte, Nat.add_zero]
          have hupd := countFin_upd (fun w => G.adj u w) (fun w => (removeEdge G a u).adj u w) a
            (fun w hwa => by
              by_cases hwu : w = u
              · subst hwu; simp [removeEdge, G.loopless]
              · simp [removeEdge, hwa, hwu])
          have hrem_f : (removeEdge G a u).adj u a = false := by simp [removeEdge]
          dsimp only at hupd
          rw [hba, hrem_f] at hupd
          simp only [↓reduceIte, Bool.false_eq_true] at hupd
          omega
        · simp only [hua, hub, ↓reduceIte, Nat.add_zero]
          apply countFin_congr; intro w
          simp [removeEdge, hua, hub]
    have hsum : sumFin (fun u => countFin (fun w => (removeEdge G a b).adj u w)) +
        sumFin (fun u : Fin n => if u = a then 1 else 0) +
        sumFin (fun u : Fin n => if u = b then 1 else 0) =
        sumFin (fun u => countFin (fun w => G.adj u w)) := by
      rw [← sumFin_add, ← sumFin_add]
      exact sumFin_congr _ _ hrow
    have hca : sumFin (fun u : Fin n => if u = a then 1 else 0) = 1 := by
      have h := sumFin_count_indicator (fun u : Fin n => decide (u = a))
      rw [countFin_single] at h; simpa using h
    have hcb : sumFin (fun u : Fin n => if u = b then 1 else 0) = 1 := by
      have h := sumFin_count_indicator (fun u : Fin n => decide (u = b))
      rw [countFin_single] at h; simpa using h
    omega
  omega

/-- **Universal Edge-Count Upper Bound**:
    Every finite simple graph `G` is unlocked by `numEdges G` ancillas (`u(G) ≤ |E(G)|`),
    by placing one degree-2 ancilla on each edge to XOR-cancel all edges. -/
theorem ancillaUnlockable_edge_bound {n : Nat} :
    ∀ m (G : SimpleGraph n), numEdges G = m → AncillaUnlockable G m := by
  intro m
  induction m with
  | zero =>
    intro G hm
    have hdir0 : dirEdges G = 0 := by have := two_mul_numEdges G; omega
    have hedg : ∀ u v, G.adj u v = false := by
      intro u v
      cases h : G.adj u v
      · rfl
      · exfalso
        have hpos_v : 0 < countFin (fun w => G.adj u w) := (countFin_pos_iff _).mpr ⟨v, h⟩
        have hle : countFin (fun w => G.adj u w) ≤ dirEdges G := by
          unfold dirEdges
          have hmono : sumFin (fun x : Fin n => if x = u then countFin (fun w => G.adj x w) else 0) ≤
              sumFin (fun x : Fin n => countFin (fun w => G.adj x w)) :=
            sumFin_mono _ _ (fun x => by split <;> omega)
          have heq : sumFin (fun x : Fin n => if x = u then countFin (fun w => G.adj x w) else 0) =
              countFin (fun w => G.adj u w) := by
            have hc := sumFin_if_const (fun x : Fin n => decide (x = u)) (countFin (fun w => G.adj u w))
            rw [countFin_single, Nat.one_mul] at hc
            rw [← hc]
            apply sumFin_congr; intro x
            by_cases hxu : x = u
            · subst hxu; simp
            · simp [hxu]
          omega
        omega
    refine ⟨G, fun u v => rfl, ?_⟩
    exact mod2Reducible_of_edgeless n G.toActive (countFin_all_true n) hedg
  | succ m' ih =>
    intro G hm
    -- Find an edge `(a, b)` of `G`
    have hdir_pos : 0 < dirEdges G := by have := two_mul_numEdges G; omega
    have hex : ∃ a b : Fin n, G.adj a b = true := by
      by_cases h : ∃ a b : Fin n, G.adj a b = true
      · exact h
      · exfalso
        have hz : dirEdges G = 0 := by
          apply sumFin_zero; intro a
          apply countFin_eq_zero; intro b
          cases hab : G.adj a b
          · rfl
          · exact absurd ⟨a, b, hab⟩ h
        omega
    obtain ⟨a, b, hab⟩ := hex
    have hne : a ≠ b := fun h => by subst h; rw [G.loopless] at hab; cases hab
    let G1 := removeEdge G a b
    have hm1 : numEdges G1 = m' := by
      have hrem := numEdges_removeEdge G a b hab
      change numEdges (removeEdge G a b) = m'
      omega
    obtain ⟨G1', hind1, hred1⟩ := ih G1 hm1
    -- Add one degree-2 ancilla at index `n + m'` connected to `a` and `b`, and restore `{a, b}`
    let a' : Fin (n + m') := Fin.castAdd m' a
    let b' : Fin (n + m') := Fin.castAdd m' b
    let G' : SimpleGraph (n + (m' + 1)) := {
      adj := fun u v =>
        if hu : u.val < n + m' then
          if hv : v.val < n + m' then
            let u0 : Fin (n + m') := ⟨u.val, hu⟩
            let v0 : Fin (n + m') := ⟨v.val, hv⟩
            if (u0 == a' && v0 == b') || (u0 == b' && v0 == a') then true
            else G1'.adj u0 v0
          else
            let u0 : Fin (n + m') := ⟨u.val, hu⟩
            u0 == a' || u0 == b'
        else
          if hv : v.val < n + m' then
            let v0 : Fin (n + m') := ⟨v.val, hv⟩
            v0 == a' || v0 == b'
          else false
      symm := fun u v => by
        by_cases hu : u.val < n + m' <;> by_cases hv : v.val < n + m'
        · simp only [hu, hv, ↓reduceDIte]
          have hor : (((⟨u.val, hu⟩ : Fin (n + m')) == a' && (⟨v.val, hv⟩ : Fin (n + m')) == b') ||
              ((⟨u.val, hu⟩ : Fin (n + m')) == b' && (⟨v.val, hv⟩ : Fin (n + m')) == a')) =
              (((⟨v.val, hv⟩ : Fin (n + m')) == a' && (⟨u.val, hu⟩ : Fin (n + m')) == b') ||
              ((⟨v.val, hv⟩ : Fin (n + m')) == b' && (⟨u.val, hu⟩ : Fin (n + m')) == a')) := by
            cases ((⟨u.val, hu⟩ : Fin (n + m')) == a') <;>
            cases ((⟨v.val, hv⟩ : Fin (n + m')) == b') <;>
            cases ((⟨u.val, hu⟩ : Fin (n + m')) == b') <;>
            cases ((⟨v.val, hv⟩ : Fin (n + m')) == a') <;> simp
          rw [hor, G1'.symm]
        · simp [hu, hv]
        · simp [hu, hv]
        · simp [hu, hv]
      loopless := fun v => by
        by_cases hv : v.val < n + m'
        · simp only [hv, ↓reduceDIte]
          have hna : ¬ (((⟨v.val, hv⟩ : Fin (n + m')) == a' && (⟨v.val, hv⟩ : Fin (n + m')) == b') ||
              ((⟨v.val, hv⟩ : Fin (n + m')) == b' && (⟨v.val, hv⟩ : Fin (n + m')) == a')) = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hne (castAdd_inj (h1.symm.trans h2))
            · exact hne (castAdd_inj (h2.symm.trans h1))
          have hfalse : (((⟨v.val, hv⟩ : Fin (n + m')) == a' && (⟨v.val, hv⟩ : Fin (n + m')) == b') ||
              ((⟨v.val, hv⟩ : Fin (n + m')) == b' && (⟨v.val, hv⟩ : Fin (n + m')) == a')) = false := by
            cases h : (((⟨v.val, hv⟩ : Fin (n + m')) == a' && (⟨v.val, hv⟩ : Fin (n + m')) == b') ||
              ((⟨v.val, hv⟩ : Fin (n + m')) == b' && (⟨v.val, hv⟩ : Fin (n + m')) == a'))
            · rfl
            · exact absurd h hna
          simp [hfalse, G1'.loopless]
        · simp [hv]
    }
    refine ⟨G', ?_, ?_⟩
    · -- IsInducedSubgraph G G'
      intro u v
      have hu : (Fin.castAdd (m' + 1) u).val < n + m' := by simp [Fin.castAdd]; omega
      have hv : (Fin.castAdd (m' + 1) v).val < n + m' := by simp [Fin.castAdd]; omega
      simp only [G', hu, hv, ↓reduceDIte]
      have hcast_u : (⟨(Fin.castAdd (m' + 1) u).val, hu⟩ : Fin (n + m')) = Fin.castAdd m' u := rfl
      have hcast_v : (⟨(Fin.castAdd (m' + 1) v).val, hv⟩ : Fin (n + m')) = Fin.castAdd m' v := rfl
      rw [hcast_u, hcast_v]
      by_cases hpair : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [a', b', hab]
        · simp only [a', b', beq_self_eq_true, Bool.and_self, Bool.or_true, ↓reduceIte]
          rw [G.symm]; exact hab.symm
      · have hcond : ((Fin.castAdd m' u == a' && Fin.castAdd m' v == b') ||
            (Fin.castAdd m' u == b' && Fin.castAdd m' v == a')) = false := by
          cases h : ((Fin.castAdd m' u == a' && Fin.castAdd m' v == b') ||
            (Fin.castAdd m' u == b' && Fin.castAdd m' v == a'))
          · rfl
          · exfalso
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hpair (Or.inl ⟨castAdd_inj h1, castAdd_inj h2⟩)
            · exact hpair (Or.inr ⟨castAdd_inj h1, castAdd_inj h2⟩)
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        rw [hind1 u v]
        simp only [G1, removeEdge]
        have hcond2 : ((u == a && v == b) || (u == b && v == a)) = false := by
          cases h : ((u == a && v == b) || (u == b && v == a))
          · rfl
          · exfalso
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
            exact hpair h
        simp [hcond2]
    · -- Mod2Reducible G'.toActive: reduce the new ancilla `last = n + m'` first!
      let last : Fin (n + (m' + 1)) := ⟨n + m', by omega⟩
      have hlast_val : last.val = n + m' := rfl
      have hdeg_last : deg G'.toActive last ≤ 3 := by
        unfold deg
        have hcast : n + (m' + 1) = (n + m') + 1 := (Nat.add_assoc n m' 1).symm
        have hsplit : countFin (fun w : Fin (n + (m' + 1)) => G'.toActive.adj last w) =
            countFin (fun w : Fin ((n + m') + 1) => G'.adj ⟨n + m', by omega⟩ ⟨w.val, by omega⟩) := by
          cases hcast; rfl
        rw [hsplit, countFin_split_add]
        have hright : countFin (fun x : Fin 1 =>
            G'.adj ⟨n + m', by omega⟩ ⟨(Fin.natAdd (n + m') x).val, by omega⟩) = 0 := by
          apply countFin_eq_zero; intro x
          simp [G']
        have hleft : countFin (fun w : Fin (n + m') =>
            G'.adj ⟨n + m', by omega⟩ ⟨(Fin.castAdd 1 w).val, by omega⟩) ≤ 2 := by
          calc countFin (fun w : Fin (n + m') =>
                  G'.adj ⟨n + m', by omega⟩ ⟨(Fin.castAdd 1 w).val, by omega⟩)
              = countFin (fun w : Fin (n + m') => decide (w = a') || decide (w = b')) := by
                apply countFin_congr; intro w
                simp only [G', Nat.lt_irrefl, ↓reduceDIte, castAdd_val, w.isLt]
                by_cases h1 : w = a' <;> by_cases h2 : w = b' <;> simp [h1, h2]
            _ ≤ countFin (fun w : Fin (n + m') => decide (w = a')) +
                countFin (fun w : Fin (n + m') => decide (w = b')) := countFin_or_le _ _
            _ = 1 + 1 := by rw [countFin_single, countFin_single]
            _ = 2 := rfl
        omega
      apply Mod2Reducible.step G'.toActive last rfl hdeg_last
      have hcast : n + (m' + 1) = (n + m') + 1 := (Nat.add_assoc n m' 1).symm
      have hlift : Mod2Reducible (liftInactive G1'.toActive) := mod2Reducible_liftInactive _ hred1
      have heq_graph : ∀ (H1 : ActiveGraph (n + (m' + 1))) (H2 : ActiveGraph ((n + m') + 1)),
          (∀ (u : Fin (n + (m' + 1))), H1.active u = H2.active ⟨u.val, by omega⟩) →
          (∀ (u v : Fin (n + (m' + 1))), H1.adj u v = H2.adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) →
          Mod2Reducible H2 → Mod2Reducible H1 := by
        intro H1 H2 hact hadj hred2
        cases hcast
        have h12 : H1 = H2 := by
          cases H1; cases H2
          simp only at hact hadj
          congr 1
          · funext u; exact hact u
          · funext u v; exact hadj u v
        rw [h12]; exact hred2
      apply heq_graph (reduceStep G'.toActive last) (liftInactive G1'.toActive)
      · intro u
        by_cases hu : u.val < n + m'
        · have hne : u ≠ last := fun h => by have := congrArg Fin.val h; omega
          simp [reduceStep, liftInactive, hu, hne]
        · have heq : u = last := Fin.ext (by omega)
          subst heq
          simp [reduceStep, liftInactive, hlast_val]
      · intro u v
        by_cases hu : u.val < n + m'
        · by_cases hv : v.val < n + m'
          · have hune : u ≠ last := fun h => by have := congrArg Fin.val h; omega
            have hvne : v ≠ last := fun h => by have := congrArg Fin.val h; omega
            have hune_b : (u == last) = false := by simp [hune]
            have hvne_b : (v == last) = false := by simp [hvne]
            simp only [reduceStep, liftInactive, hu, hv, ↓reduceDIte, hune_b, hvne_b,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, SimpleGraph.toActive_adj]
            by_cases huv : u = v
            · subst huv; simp [G1'.loopless]
            · have huv0 : (⟨u.val, hu⟩ : Fin (n + m')) ≠ ⟨v.val, hv⟩ :=
                fun h => huv (Fin.ext (congrArg (Fin.val (n := n + m')) h))
              have huv_b : (u == v) = false := by simp [huv]
              simp only [huv_b, Bool.false_eq_true, ↓reduceIte]
              have hG1_ab : G1'.adj a' b' = false := by
                have := hind1 a b
                simp [G1, removeEdge] at this
                exact this
              have hG1_ba : G1'.adj b' a' = false := by rw [G1'.symm]; exact hG1_ab
              simp only [G', hu, hv, ↓reduceDIte, Nat.lt_irrefl, hlast_val]
              by_cases hua : (⟨u.val, hu⟩ : Fin (n + m')) = a'
              · by_cases hvb : (⟨v.val, hv⟩ : Fin (n + m')) = b'
                · simp [hua, hvb, hG1_ab]
                · by_cases hva : (⟨v.val, hv⟩ : Fin (n + m')) = a'
                  · exact absurd (hua.trans hva.symm) huv0
                  · simp [hua, hvb, hva]
              · by_cases hub : (⟨u.val, hu⟩ : Fin (n + m')) = b'
                · by_cases hva : (⟨v.val, hv⟩ : Fin (n + m')) = a'
                  · simp [hub, hva, hG1_ba]
                  · by_cases hvb : (⟨v.val, hv⟩ : Fin (n + m')) = b'
                    · exact absurd (hub.trans hvb.symm) huv0
                    · simp [hub, hva, hvb]
                · simp [hua, hub]
          · have hv_eq : v = last := Fin.ext (by omega)
            subst hv_eq
            simp [reduceStep, liftInactive, hu, hlast_val]
        · have hu_eq : u = last := Fin.ext (by omega)
          subst hu_eq
          simp [reduceStep, liftInactive, hlast_val]
      · exact hlift

end ReduceIt.ZXMod2Planar
