# `reduce-it-lean`

[![Lean 4 Build & Axiom Audit](https://github.com/AshishBora/reduce-it-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/AshishBora/reduce-it-lean/actions/workflows/ci.yml)

Zero-dependency **Lean 4 (`v4.23.0`)** formalization of Y-Δ / Δ-Y graph reductions, electrical network planarity thresholds, toroidal frozen obstructions, and degree-bounded Pauli-$Y$ (`mod2-YD`) graph-state reductions.

Every theorem compiles with **0 errors**, **0 warnings**, **0 `sorry`s**, and depends **only on standard Lean 4 axioms** (`[propext, Classical.choice, Quot.sound]`).

## Quick Verification

```bash
lake build
lake env lean Statements.lean
```

`Statements.lean` prints the exact type signature (`#check`) and axiom dependencies (`#print axioms`) of every headline theorem. GitHub Actions CI runs `lake build`, rejects any `sorry`/`admit`, and rejects any non-standard axiom (`sorryAx`, `ofReduceBool`, `trustCompiler`).

## Module Index (18 Modules)

### Paper 1 — Sharp Planarity Threshold for Electrical Networks ($k = 5$ vs. $k = 6$)
- `ReduceIt/ElectroidK5.lean` — Exact 5-star Schur-complement energy identity (`star5_schur_energy_eq`) and kernel-verified proof that planar $K_{2,5}$ escapes all 120 permutations / 12 dihedral circular-planar cones (`k25_escapes_all_circular_planar_cones`, `[propext]` only).
- `ReduceIt/ElectroidK5Universal.lean` — Universal 5-terminal planar realizability (`electroid_k5_universal_planar_realizability`: every positive $C \in \mathbb{R}_{>0}^{10}$ is realized by the 6-vertex planar Octahedron `octahedronMap_planar`).
- `ReduceIt/ElectroidK6.lean` — Over **any** ordered field: Discrete Maximum Principle (`discrete_max_principle`), constructive harmonic extensions via Schur-complement elimination (`exists_harmonic_extension`), Harmonic Separation Lemma (`harmonic_separation_or_k33_minor`), and the $k = 6$ Quantitative Planarity Obstruction Theorem (`k33_free_conductance_bound`, `k33_free_conductance_bound_six`).
- `ReduceIt/ElectroidK6Sharp.lean` — Ratio-corridor Harmonic Separation sharpening the $k = 6$ constant 2.4× from $6$ down to $\frac{5}{2}$ rationally (`k33_free_conductance_bound_five_halves`) and $1 + \sqrt{2} \approx 2.4142$ (`k33_free_conductance_bound_one_plus_sqrt2`).

### Paper 2 — Degree-Bounded Pauli-$Y$ Reductions & Ancilla Unlocking Number $u(G)$
- `ReduceIt/ZXMod2.lean` — Exact separation & non-confluence (`k6_not_mod2_reducible`, `k6_ancilla_unlockable_1`, `k33_plus_e_non_confluent`), Girth-5 Irreducibility (`girth5_not_mod2_reducible`), Triangle-Free $\delta \ge 4 \implies u(G) \ge 2$ (`triangleFree_minDeg4_not_unlockable_1`), and universal Edge-Potential (`edge_potential_lower_bound`: $m \le 6n + 3k$) & Max-Cut Potential (`maxcut_potential_lower_bound`: $\operatorname{mc} \le 4n + 2k$) lower bounds.

### Toroidal Frozen & Representativity-2 Obstruction Theory
- `ReduceIt/SurfaceEuler.lean` — Genus-by-genus Euler dichotomy ($S^2$, $\mathbb{RP}^2$, and $\chi = 0$ forced 4-regular quadrangulations) and `CombMap.toActiveGraph`.
- `ReduceIt/CombMapEpifanov.lean` — Exact `CombMap` handshaking (`two_mul_numEdges`, `vertexDegrees_sum`, `faceLengths_sum`), universal non-frozen progress on $S^2$ & $\mathbb{RP}^2$, and $\chi = 0$ frozen classification.
- `ReduceIt/ToroidalFrozen.lean` — Universal Toroidal Lattice-Minor Collapse Theorem (`toroidal_lattice_collapse`) for all $r, s, t \in \mathbb{N}$.
- `ReduceIt/TorusRep2.lean` — Exact representativity $\ge 3$ dichotomy for $K_{5,5} - M$ (`crown10_three_common_neighbors`, `crown10_two_quads_share_path`, `crown10_deleteVertex_nonplanar`).
- `ReduceIt/KleinFrozen.lean` — Universal Klein-bottle ($\mathbb{K}^2$) 4-regular quadrangulation collapse (`klein_collapse`), non-embeddability of $K_{5,5}-M$ on $\mathbb{K}^2$ (`no_bipartite_klein_quad_10`), & kernel-verified $K_{3,3,1}$ minors on all 3 bases (`all_klein_bases_contain_K331`).

### Classical Y-Δ / Δ-Y Foundations (Tiers 1–4)
- `ReduceIt/TimeM.lean`, `ReduceIt/YDelta.lean`, `ReduceIt/Kennelly.lean`, `ReduceIt/SeriesParallel.lean` (Tier 1; upstreamed in [leanprover/cslib#1365](https://github.com/leanprover/cslib/pull/1365)).
- `ReduceIt/PetersenFamily.lean`, `ReduceIt/Minors.lean` (Tier 2: Petersen family closure & Truemper's Minor-Closure Theorem).
- `ReduceIt/PlaneMap.lean`, `ReduceIt/PlaneMapOps.lean`, `ReduceIt/MedialGraph.lean` (Tier 3: Edmonds–Tutte combinatorial maps, self-dual 6-cycle Y-Δ surgery, & $O(n \cdot |W|)$ medial-graph Epifanov untangling).
- `ReduceIt/Tier4Bounds.lean` (Tier 4: Gitler–Sagols 3-terminal reductions, Chang–Erickson cubic triple-orientation bound, & $K_{5,5} - M$ minor obstruction).

## Transparency & License

Drafted with AI assistance (Google Antigravity / Gemini) under the author's direction and independently kernel-verified in Lean 4. Released under the Apache 2.0 License.
