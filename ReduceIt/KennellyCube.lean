/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Exact Cube-Recurrence τ-Factorization Invariant for `PureCubeZipper`

Formalizes and machine-checks the exact algebraic τ-factorization invariant of
electrical resistor networks under the 3D cube recurrence (Kenyon–Pemantle / Propp /
Speyer / Kennelly Y-Δ and Δ-Y moves) over **any field `K`** (`Lean.Grind.Field K`)
with zero external dependencies, together with a kernel-verified (`decide`) exact-integer
`PureCubeZipper` on the $k \times k$ planar grid $G_{k \times k}$ for $k = 2, 3, 4, 5$.

## Main Results
1. **Algebraic Cube-Recurrence Invariant (`Lean.Grind.Field K`):**
   - `cubeCond`: edge conductance formula $g_{uv} = \frac{X_u X_v}{Y_{f_1} Y_{f_2}}$.
   - `delta_to_wye_cube_invariant`: exact preservation under Kennelly $\Delta \to Y$
     with $X_u = \frac{X_a Y_a + X_b Y_b + X_m Y_m}{Y_0}$.
   - `wye_to_delta_cube_invariant`: exact preservation under Kennelly $Y \to \Delta$
     with $Y_{\text{new}} = \frac{X_u Y_u + X_d Y_d + X_f Y_f}{X_m}$.
   - `boundary_series_cube_invariant`: specialization of `wye_to_delta_cube_invariant`
     at $X_f = 0$ (virtual outer vertex $v_\infty$) giving exact series reduction
     $g_{ab} = \frac{g_{ma} g_{mb}}{g_{ma} + g_{mb}} = \frac{X_a X_b}{Y_{\text{new}} Y_c}$
     with $Y_{\text{new}} = \frac{X_a Y_a + X_b Y_b}{X_m}$.
   - `tau_bitlength_bound`: for positive integers bounded by $B$, the reduced fraction
     $(X_u X_v) / (Y_{f_1} Y_{f_2})$ has numerator and denominator $\le B^2$.
2. **Executable Exact-Integer `PureCubeZipper` Verification (`decide`):**
   - Pure `Nat` implementation of `PureCubeZipper` on $G_{k \times k}$, verifying at
     every step that every division has remainder `0` and all edges are eliminated.
   - Kernel-verified (`decide`) for $k = 2, 3, 4, 5$ that 100% of divisions are exact
     and `max X_v` equals the exact spanning-tree count $\tau(G_{k \times k})$:
     `4` ($k=2$), `192` ($k=3$), `100352` ($k=4$), `557568000` ($k=5$).
-/

namespace ReduceIt.KennellyCube

section AlgebraicInvariant

variable {K : Type u} [Lean.Grind.Field K]

/-- Cube-recurrence edge conductance factorization:
an edge `(u, v)` separating faces `f₁` and `f₂` carries conductance
`g = (X_u * X_v) / (Y_{f₁} * Y_{f₂})`. -/
def cubeCond (Xu Xv Yf1 Yf2 : K) : K :=
  (Xu * Xv) / (Yf1 * Yf2)

/-- Single-arm Δ → Y cube-recurrence identity. -/
private theorem delta_to_wye_cube_arm
    {Xa Xb Xm Y0 Ya Yb Ym : K}
    (hXb : Xb ≠ 0) (hXm : Xm ≠ 0)
    (hY0 : Y0 ≠ 0) (hYa : Ya ≠ 0) (hYb : Yb ≠ 0) (hYm : Ym ≠ 0) :
    let g_ab := cubeCond Xa Xb Y0 Ym
    let g_bm := cubeCond Xb Xm Y0 Ya
    let g_ma := cubeCond Xm Xa Y0 Yb
    let P := g_ab * g_bm + g_bm * g_ma + g_ma * g_ab
    let Xu := (Xa * Ya + Xb * Yb + Xm * Ym) / Y0
    P / g_bm = cubeCond Xu Xa Yb Ym := by
  dsimp only [cubeCond]
  have h1 : Y0 * Ym ≠ 0 := by grind
  have h2 : Y0 * Ya ≠ 0 := by grind
  have h3 : Y0 * Yb ≠ 0 := by grind
  have h4 : Yb * Ym ≠ 0 := by grind
  have h5 : Xb * Xm / (Y0 * Ya) ≠ 0 := by grind
  grind

/-- **Δ → Y Cube-Recurrence Invariant:**
Given triangle `(a, b, m)` around face `Y0` with outer faces `Ym` (opp. `m`),
`Ya` (opp. `a`), `Yb` (opp. `b`), setting
`Xu := (Xa * Ya + Xb * Yb + Xm * Ym) / Y0`
produces the exact Kennelly Δ → Y star conductances in `cubeCond` form. -/
theorem delta_to_wye_cube_invariant
    {Xa Xb Xm Y0 Ya Yb Ym : K}
    (hXa : Xa ≠ 0) (hXb : Xb ≠ 0) (hXm : Xm ≠ 0)
    (hY0 : Y0 ≠ 0) (hYa : Ya ≠ 0) (hYb : Yb ≠ 0) (hYm : Ym ≠ 0) :
    let g_ab := cubeCond Xa Xb Y0 Ym
    let g_bm := cubeCond Xb Xm Y0 Ya
    let g_ma := cubeCond Xm Xa Y0 Yb
    let P := g_ab * g_bm + g_bm * g_ma + g_ma * g_ab
    let Xu := (Xa * Ya + Xb * Yb + Xm * Ym) / Y0
    P / g_bm = cubeCond Xu Xa Yb Ym ∧
    P / g_ma = cubeCond Xu Xb Ym Ya ∧
    P / g_ab = cubeCond Xu Xm Ya Yb := by
  refine ⟨?_, ?_, ?_⟩
  · exact delta_to_wye_cube_arm hXb hXm hY0 hYa hYb hYm
  · have h := delta_to_wye_cube_arm (Xa := Xb) hXm hXa hY0 hYb hYm hYa
    dsimp only [cubeCond] at h ⊢
    grind
  · have h := delta_to_wye_cube_arm (Xa := Xm) hXa hXb hY0 hYm hYa hYb
    dsimp only [cubeCond] at h ⊢
    grind

/-- Single-edge Y → Δ cube-recurrence identity. -/
private theorem wye_to_delta_cube_edge
    {Xm Xu Xd Xf Yu Yd Yf : K}
    (hXm : Xm ≠ 0) (hYu : Yu ≠ 0) (hYd : Yd ≠ 0) (hYf : Yf ≠ 0)
    (hNum : Xu * Yu + Xd * Yd + Xf * Yf ≠ 0) :
    let g_mu := cubeCond Xm Xu Yd Yf
    let g_md := cubeCond Xm Xd Yf Yu
    let g_mf := cubeCond Xm Xf Yu Yd
    let S := g_mu + g_md + g_mf
    let Ynew := (Xu * Yu + Xd * Yd + Xf * Yf) / Xm
    (g_mu * g_md) / S = cubeCond Xu Xd Ynew Yf := by
  dsimp only [cubeCond]
  have h1 : Yd * Yf ≠ 0 := by grind
  have h2 : Yf * Yu ≠ 0 := by grind
  have h3 : Yu * Yd ≠ 0 := by grind
  have h4 : (Xu * Yu + Xd * Yd + Xf * Yf) / Xm * Yf ≠ 0 := by grind
  have hS : Xm * Xu / (Yd * Yf) + Xm * Xd / (Yf * Yu) + Xm * Xf / (Yu * Yd) ≠ 0 := by
    intro h0
    have hmul : (Xm * Xu / (Yd * Yf) + Xm * Xd / (Yf * Yu) + Xm * Xf / (Yu * Yd)) * (Yu * Yd * Yf) = 0 := by
      grind
    have hEq : (Xm * Xu / (Yd * Yf) + Xm * Xd / (Yf * Yu) + Xm * Xf / (Yu * Yd)) * (Yu * Yd * Yf) =
        Xm * (Xu * Yu + Xd * Yd + Xf * Yf) := by grind
    grind
  grind

/-- **Y → Δ Cube-Recurrence Invariant:**
Given a degree-3 star centered at `m` with neighbors `(u, d, f)` and incident faces
`Yu` (opp. `u`), `Yd` (opp. `d`), `Yf` (opp. `f`), setting
`Ynew := (Xu * Yu + Xd * Yd + Xf * Yf) / Xm`
produces the exact Kennelly Y → Δ triangle conductances in `cubeCond` form.
Note: `Xf` is NOT assumed nonzero, so boundary series reduction is an immediate
specialization at `Xf = 0`. -/
theorem wye_to_delta_cube_invariant
    {Xm Xu Xd Xf Yu Yd Yf : K}
    (hXm : Xm ≠ 0) (hYu : Yu ≠ 0) (hYd : Yd ≠ 0) (hYf : Yf ≠ 0)
    (hNum : Xu * Yu + Xd * Yd + Xf * Yf ≠ 0) :
    let g_mu := cubeCond Xm Xu Yd Yf
    let g_md := cubeCond Xm Xd Yf Yu
    let g_mf := cubeCond Xm Xf Yu Yd
    let S := g_mu + g_md + g_mf
    let Ynew := (Xu * Yu + Xd * Yd + Xf * Yf) / Xm
    (g_mu * g_md) / S = cubeCond Xu Xd Ynew Yf ∧
    (g_md * g_mf) / S = cubeCond Xd Xf Ynew Yu ∧
    (g_mf * g_mu) / S = cubeCond Xf Xu Ynew Yd := by
  refine ⟨?_, ?_, ?_⟩
  · exact wye_to_delta_cube_edge hXm hYu hYd hYf hNum
  · have hNum' : Xd * Yd + Xf * Yf + Xu * Yu ≠ 0 := by grind
    have h := wye_to_delta_cube_edge hXm hYd hYf hYu hNum'
    dsimp only [cubeCond] at h ⊢
    grind
  · have hNum' : Xf * Yf + Xu * Yu + Xd * Yd ≠ 0 := by grind
    have h := wye_to_delta_cube_edge hXm hYf hYu hYd hNum'
    dsimp only [cubeCond] at h ⊢
    grind

/-- **Boundary Series Cube-Recurrence Invariant:**
Specializing `wye_to_delta_cube_invariant` at `Xf = 0` (virtual outer vertex `v_∞`)
gives the exact series reduction `g_ab = (g_ma * g_mb) / (g_ma + g_mb) = (Xa * Xb) / (Ynew * Yc)`
with `Ynew := (Xa * Ya + Xb * Yb) / Xm`. -/
theorem boundary_series_cube_invariant
    {Xm Xa Xb Ya Yb Yc : K}
    (hXm : Xm ≠ 0) (hYa : Ya ≠ 0) (hYb : Yb ≠ 0) (hYc : Yc ≠ 0)
    (hNum : Xa * Ya + Xb * Yb ≠ 0) :
    let g_ma := cubeCond Xm Xa Yb Yc
    let g_mb := cubeCond Xm Xb Yc Ya
    let Ynew := (Xa * Ya + Xb * Yb) / Xm
    (g_ma * g_mb) / (g_ma + g_mb) = cubeCond Xa Xb Ynew Yc := by
  have hNum' : Xa * Ya + Xb * Yb + (0 : K) * Yc ≠ 0 := by grind
  have h := wye_to_delta_cube_invariant (Xm := Xm) (Xu := Xa) (Xd := Xb) (Xf := (0 : K))
    (Yu := Ya) (Yd := Yb) (Yf := Yc) hXm hYa hYb hYc hNum'
  dsimp only [cubeCond] at h ⊢
  grind

end AlgebraicInvariant

section BitLengthBound

/-- **Reduced-Fraction Numerator/Denominator Bound:**
For any positive integers `Xu, Xv, Yf1, Yf2 ≤ B`, the reduced fraction
`(Xu * Xv) / (Yf1 * Yf2)` has numerator `≤ B * B` and denominator `≤ B * B`
(hence bit-length at most `2 * ⌈log₂ B⌉`). -/
theorem tau_bitlength_bound
    (Xu Xv Yf1 Yf2 B : Nat)
    (_hXu_pos : 0 < Xu) (_hXv_pos : 0 < Xv)
    (_hYf1_pos : 0 < Yf1) (_hYf2_pos : 0 < Yf2)
    (hXu : Xu ≤ B) (hXv : Xv ≤ B) (hYf1 : Yf1 ≤ B) (hYf2 : Yf2 ≤ B) :
    let g := Nat.gcd (Xu * Xv) (Yf1 * Yf2)
    let num := (Xu * Xv) / g
    let den := (Yf1 * Yf2) / g
    num ≤ B * B ∧ den ≤ B * B := by
  dsimp only
  constructor
  · exact Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul hXu hXv)
  · exact Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul hYf1 hYf2)

end BitLengthBound

section PureCubeZipper

/-- An undirected planar edge `(u, v)` (canonicalized with `u ≤ v`) separating
faces `f1` and `f2`. Face ID `0` denotes the outer face (`Y[0] = 1`). -/
structure CubeEdge where
  u : Nat
  v : Nat
  f1 : Nat
  f2 : Nat
  deriving DecidableEq, Repr

/-- Canonicalize an edge so `u ≤ v`. -/
def mkEdge (u v f1 f2 : Nat) : CubeEdge :=
  if u ≤ v then { u := u, v := v, f1 := f1, f2 := f2 }
  else { u := v, v := u, f1 := f1, f2 := f2 }

/-- Return the face of `e` other than `f`. -/
def otherFace (e : CubeEdge) (f : Nat) : Nat :=
  if e.f1 == f then e.f2 else e.f1

/-- Return a face shared by two edges `e1` and `e2`. -/
def commonFace (e1 e2 : CubeEdge) : Nat :=
  if e1.f1 == e2.f1 || e1.f1 == e2.f2 then e1.f1 else e1.f2

/-- Return the endpoint of `e` other than `m`. -/
def otherVert (e : CubeEdge) (m : Nat) : Nat :=
  if e.u == m then e.v else e.u

/-- Fast kernel lookup in a `List Nat`. -/
def listGet : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGet xs n

/-- Fast kernel update in a `List Nat`. -/
def listSet : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

/-- Reverse-stored dynamic table (`O(1)` push, `O(n)` lookup). -/
structure NatTable where
  len : Nat
  rev : List Nat
  deriving DecidableEq, Repr

def NatTable.mkOnes (n : Nat) : NatTable :=
  { len := n, rev := List.replicate n 1 }

def NatTable.push (t : NatTable) (v : Nat) : Nat × NatTable :=
  (t.len, { len := t.len + 1, rev := v :: t.rev })

def NatTable.get (t : NatTable) (i : Nat) : Nat :=
  listGet t.rev (t.len - 1 - i)

/-- State of the exact-integer `PureCubeZipper`. -/
structure ZipperState where
  X : NatTable
  Y : NatTable
  edges : List CubeEdge
  allExact : Bool
  maxX : Nat
  divisions : Nat
  deriving DecidableEq, Repr

/-- Exact integer division check: sets `allExact := false` if `den == 0` or `num % den != 0`. -/
def exactDiv (st : ZipperState) (num den : Nat) : Nat × ZipperState :=
  let ok := st.allExact && den != 0 && num % den == 0
  let q := if den == 0 then 0 else num / den
  (q, { st with allExact := ok, divisions := st.divisions + 1 })

/-- Helper to look up `(r, c)` in a flat row-major `cols`-wide list. -/
def gridGet (a : List Nat) (cols r c : Nat) : Nat :=
  listGet a (r * cols + c)

/-- Helper to update `(r, c)` in a flat row-major `cols`-wide list. -/
def gridSet (a : List Nat) (cols r c val : Nat) : List Nat :=
  listSet a (r * cols + c) val

/-- Build the initial `k × k` grid graph `G_{k × k}` with all `X_v = 1` and all `Y_f = 1`.
Vertex `(r, c)` has ID `r * k + c`.
Outer face has ID `0`; interior face `(r, c)` has ID `1 + r * (k - 1) + c`. -/
def initGrid (k : Nat) : ZipperState :=
  let numV := k * k
  let numF := 1 + (k - 1) * (k - 1)
  let horiz : List CubeEdge :=
    (List.range k).foldl (fun acc r =>
      (List.range (k - 1)).foldl (fun acc2 c =>
        let f1 := if r == 0 then 0 else 1 + (r - 1) * (k - 1) + c
        let f2 := if r == k - 1 then 0 else 1 + r * (k - 1) + c
        mkEdge (r * k + c) (r * k + c + 1) f1 f2 :: acc2) acc) []
  let vert : List CubeEdge :=
    (List.range (k - 1)).foldl (fun acc r =>
      (List.range k).foldl (fun acc2 c =>
        let f1 := if c == 0 then 0 else 1 + r * (k - 1) + (c - 1)
        let f2 := if c == k - 1 then 0 else 1 + r * (k - 1) + c
        mkEdge (r * k + c) ((r + 1) * k + c) f1 f2 :: acc2) acc) []
  { X := NatTable.mkOnes numV
    Y := NatTable.mkOnes numF
    edges := horiz ++ vert
    allExact := true
    maxX := 1
    divisions := 0 }

/-- Boundary series move on degree-2 vertex `m` with common interior face `fc`.
Returns `(newFaceId, nextState)`. -/
def stepSeries (st : ZipperState) (m fc : Nat) : Nat × ZipperState :=
  let inc := st.edges.filter (fun e => e.u == m || e.v == m)
  match inc with
  | [e1, e2] =>
    let a := otherVert e1 m
    let b := otherVert e2 m
    let faOut := otherFace e1 fc
    let fbOut := otherFace e2 fc
    let num := st.X.get a * st.Y.get fbOut + st.X.get b * st.Y.get faOut
    let den := st.X.get m
    let (yn, st1) := exactDiv st num den
    let (fn, Y') := st1.Y.push yn
    let edges' := st1.edges.filter (fun e => e.u != m && e.v != m)
    let edges'' := mkEdge a b fn fc :: edges'
    (fn, { st1 with Y := Y', edges := edges'' })
  | _ => (0, { st with allExact := false })

/-- Find the edge between `x` and `y` in a list of incident edges. -/
def findEdge (es : List CubeEdge) (x y : Nat) : Option CubeEdge :=
  let lo := min x y
  let hi := max x y
  es.find? (fun e => e.u == lo && e.v == hi)

/-- Δ → Y move on triangular face `f0`. Returns `(newVertId, nextState)`. -/
def stepDeltaToWye (st : ZipperState) (f0 : Nat) : Nat × ZipperState :=
  let inc := st.edges.filter (fun e => e.f1 == f0 || e.f2 == f0)
  match inc with
  | [e0, e1, _e2] =>
    let a := e0.u
    let b := e0.v
    let m := if e1.u != a && e1.u != b then e1.u else e1.v
    match findEdge inc a b, findEdge inc b m, findEdge inc m a with
    | some eab, some ebm, some ema =>
      let fm := otherFace eab f0
      let fa := otherFace ebm f0
      let fb := otherFace ema f0
      let num := st.X.get a * st.Y.get fa + st.X.get b * st.Y.get fb + st.X.get m * st.Y.get fm
      let den := st.Y.get f0
      let (xu, st1) := exactDiv st num den
      let (u, X') := st1.X.push xu
      let edges' := st1.edges.filter (fun e => e.f1 != f0 && e.f2 != f0)
      let edges'' :=
        mkEdge u a fb fm :: mkEdge u b fm fa :: mkEdge u m fa fb :: edges'
      (u, { st1 with
              X := X'
              edges := edges''
              maxX := max st1.maxX xu })
    | _, _, _ => (0, { st with allExact := false })
  | _ => (0, { st with allExact := false })

/-- Y → Δ move on degree-3 vertex `m`. Returns `(newFaceId, nextState)`. -/
def stepWyeToDelta (st : ZipperState) (m : Nat) : Nat × ZipperState :=
  let inc := st.edges.filter (fun e => e.u == m || e.v == m)
  match inc with
  | [e1, e2, e3] =>
    let u := otherVert e1 m
    let d := otherVert e2 m
    let f := otherVert e3 m
    let fd := commonFace e1 e3
    let ff := commonFace e1 e2
    let fu := commonFace e2 e3
    let num := st.X.get u * st.Y.get fu + st.X.get d * st.Y.get fd + st.X.get f * st.Y.get ff
    let den := st.X.get m
    let (yn, st1) := exactDiv st num den
    let (fn, Y') := st1.Y.push yn
    let edges' := st1.edges.filter (fun e => e.u != m && e.v != m)
    let edges'' :=
      mkEdge u d fn ff :: mkEdge d f fn fu :: mkEdge f u fn fd :: edges'
    (fn, { st1 with Y := Y', edges := edges'' })
  | _ => (0, { st with allExact := false })

/-- Prune a degree-1 pendant (leaf) vertex `v`. -/
def stepPruneLeaf (st : ZipperState) (v : Nat) : ZipperState :=
  let inc := st.edges.filter (fun e => e.u == v || e.v == v)
  match inc with
  | [_] =>
    { st with edges := st.edges.filter (fun e => e.u != v && e.v != v) }
  | _ => { st with allExact := false }

/-- Summary result of running `PureCubeZipper` on `G_{k × k}`. -/
structure ZipperResult where
  allExact : Bool
  edgesEmpty : Bool
  divisions : Nat
  maxX : Nat
  deriving DecidableEq, Repr

/-- Zip a single diagonal starting at `(r0, c0)` across an `m × m` layer. -/
def zipDiagonal (m : Nat) (V F : List Nat) (r0 c0 : Nat)
    (acc : ZipperState × List Nat × List Nat) : ZipperState × List Nat × List Nat :=
  let (st0, U0, Y0) := acc
  let (_, st1) := stepSeries st0 (gridGet V m r0 c0) (gridGet F (m - 1) r0 c0)
  let steps := min (m - 1 - r0) (m - 1 - c0)
  (List.range steps).foldl (fun (st, U, Ynew) t =>
    let r := r0 + t
    let c := c0 + t
    let (stA, YnewA) :=
      if t > 0 then
        let (fn, st') := stepWyeToDelta st (gridGet V m r c)
        (st', gridSet Ynew (m - 2) (r - 1) (c - 1) fn)
      else (st, Ynew)
    let (u, stB) := stepDeltaToWye stA (gridGet F (m - 1) r c)
    (stB, gridSet U (m - 1) r c u, YnewA)) (st1, U0, Y0)

/-- Peel one full `m × m` layer down to `(m - 1) × (m - 1)`. -/
def peelLayer (m : Nat) (st : ZipperState) (V F : List Nat) :
    ZipperState × List Nat × List Nat :=
  let U0 := List.replicate ((m - 1) * (m - 1)) 0
  let Y0 := List.replicate ((m - 2) * (m - 2)) 0
  let starts : List (Nat × Nat) :=
    (0, 0) :: (List.range (m - 2)).flatMap (fun d => [(0, d + 1), (d + 1, 0)])
  let (st1, U, Ynew) := starts.foldl (fun acc (r0, c0) => zipDiagonal m V F r0 c0 acc) (st, U0, Y0)
  let st2 := stepPruneLeaf st1 (gridGet V m 0 (m - 1))
  let st3 := stepPruneLeaf st2 (gridGet V m (m - 1) 0)
  let st4 := stepPruneLeaf st3 (gridGet V m (m - 1) (m - 1))
  let st5 :=
    if m ≥ 3 then
      let stB := (List.range (m - 2)).foldl (fun s c =>
        (stepSeries s (gridGet V m (m - 1) (c + 1)) (gridGet Ynew (m - 2) (m - 3) c)).2) st4
      (List.range (m - 2)).foldl (fun s r =>
        (stepSeries s (gridGet V m (r + 1) (m - 1)) (gridGet Ynew (m - 2) r (m - 3))).2) stB
    else st4
  (st5, U, Ynew)

/-- Recursively peel layers `m, m - 1, ..., 2` of `G_{k × k}`. -/
def peelAll : Nat → ZipperState → List Nat → List Nat → ZipperState
  | 0, st, _, _ => st
  | 1, st, _, _ => st
  | m + 2, st, V, F =>
    let (st', U, Ynew) := peelLayer (m + 2) st V F
    peelAll (m + 1) st' U Ynew

/-- Run the diagonal-sweep `PureCubeZipper` on the `k × k` grid `G_{k × k}` (`k ≥ 2`),
peeling layer `m × m` down to `(m - 1) × (m - 1)` until a single vertex remains. -/
def runPureCubeZipper (k : Nat) : ZipperResult :=
  let st0 := initGrid k
  let V0 : List Nat := List.range (k * k)
  let F0 : List Nat := (List.range ((k - 1) * (k - 1))).map (· + 1)
  let st := peelAll k st0 V0 F0
  { allExact := st.allExact
    edgesEmpty := st.edges.isEmpty
    divisions := st.divisions
    maxX := st.maxX }

/-- Kernel-verified exact-integer `PureCubeZipper` on `G_{2 × 2}`:
100% exact divisions (`rem = 0`), complete reduction, and `max X_v = 4 = τ(G_{2 × 2})`. -/
theorem pureCubeZipper_k2 :
    runPureCubeZipper 2 =
      { allExact := true, edgesEmpty := true, divisions := 2, maxX := 4 } := by
  decide

/-- Kernel-verified exact-integer `PureCubeZipper` on `G_{3 × 3}`:
100% exact divisions (`rem = 0`), complete reduction, and `max X_v = 192 = τ(G_{3 × 3})`. -/
theorem pureCubeZipper_k3 :
    runPureCubeZipper 3 =
      { allExact := true, edgesEmpty := true, divisions := 12, maxX := 192 } := by
  decide

/-- Kernel-verified exact-integer `PureCubeZipper` on `G_{4 × 4}`:
100% exact divisions (`rem = 0`), complete reduction, and `max X_v = 100352 = τ(G_{4 × 4})`. -/
theorem pureCubeZipper_k4 :
    runPureCubeZipper 4 =
      { allExact := true, edgesEmpty := true, divisions := 34, maxX := 100352 } := by
  decide

set_option maxRecDepth 4096 in
/-- Kernel-verified exact-integer `PureCubeZipper` on `G_{5 × 5}`:
100% exact divisions (`rem = 0`), complete reduction, and `max X_v = 557568000 = τ(G_{5 × 5})`. -/
theorem pureCubeZipper_k5 :
    runPureCubeZipper 5 =
      { allExact := true, edgesEmpty := true, divisions := 72, maxX := 557568000 } := by
  decide

end PureCubeZipper

end ReduceIt.KennellyCube
