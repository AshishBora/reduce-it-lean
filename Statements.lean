/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import ReduceIt

/-!
# Semantic-Fidelity & Axiom Audit (`Statements.lean`)

Prints the exact Lean 4 type signatures (`#check`) and axiom dependencies (`#print axioms`) of
every headline theorem in `reduce-it-lean`. Run `lake env lean Statements.lean` (executed in CI)
to verify zero `sorry`s and standard Lean 4 axioms only (`[propext, Classical.choice, Quot.sound]`).
-/

-- Paper 1: Sharp Planarity Threshold for Electrical Networks (k = 5 & k = 6)
#check @ReduceIt.ElectroidK5.star5_schur_energy_eq
#print axioms ReduceIt.ElectroidK5.star5_schur_energy_eq

#check @ReduceIt.ElectroidK5.k25_escapes_all_circular_planar_cones
#print axioms ReduceIt.ElectroidK5.k25_escapes_all_circular_planar_cones

#check @ReduceIt.ElectroidK5Universal.octahedronMap_planar
#print axioms ReduceIt.ElectroidK5Universal.octahedronMap_planar

#check @ReduceIt.ElectroidK5Universal.electroid_k5_universal_planar_realizability
#print axioms ReduceIt.ElectroidK5Universal.electroid_k5_universal_planar_realizability

#check @ReduceIt.ElectroidK6.discrete_max_principle
#print axioms ReduceIt.ElectroidK6.discrete_max_principle

#check @ReduceIt.ElectroidK6.exists_harmonic_extension
#print axioms ReduceIt.ElectroidK6.exists_harmonic_extension

#check @ReduceIt.ElectroidK6.harmonic_separation_or_k33_minor
#print axioms ReduceIt.ElectroidK6.harmonic_separation_or_k33_minor

#check @ReduceIt.ElectroidK6.k33_free_conductance_bound
#print axioms ReduceIt.ElectroidK6.k33_free_conductance_bound

#check @ReduceIt.ElectroidK6.k33_free_conductance_bound_six
#print axioms ReduceIt.ElectroidK6.k33_free_conductance_bound_six

#check @ReduceIt.ElectroidK6Sharp.k33_free_conductance_bound_sharp
#print axioms ReduceIt.ElectroidK6Sharp.k33_free_conductance_bound_sharp

#check @ReduceIt.ElectroidK6Sharp.k33_free_conductance_bound_five_halves
#print axioms ReduceIt.ElectroidK6Sharp.k33_free_conductance_bound_five_halves

#check @ReduceIt.ElectroidK6Sharp.k33_free_conductance_bound_one_plus_sqrt2
#print axioms ReduceIt.ElectroidK6Sharp.k33_free_conductance_bound_one_plus_sqrt2

#check @ReduceIt.ElectroidKrs.krs_free_conductance_bound_local
#print axioms ReduceIt.ElectroidKrs.krs_free_conductance_bound_local

#check @ReduceIt.ElectroidKrs.krs_free_conductance_bound_sharp
#print axioms ReduceIt.ElectroidKrs.krs_free_conductance_bound_sharp

#check @ReduceIt.ElectroidKrs.krs_free_conductance_bound_five_halves
#print axioms ReduceIt.ElectroidKrs.krs_free_conductance_bound_five_halves

#check @ReduceIt.ElectroidKrs.krs_free_conductance_bound_one_plus_sqrt2
#print axioms ReduceIt.ElectroidKrs.krs_free_conductance_bound_one_plus_sqrt2

-- Paper 2: Mod-2 / ZX Pauli-Y Reductions & Ancilla Unlocking Number u(G)
#check @ReduceIt.ZXMod2.k6_not_mod2_reducible
#print axioms ReduceIt.ZXMod2.k6_not_mod2_reducible

#check @ReduceIt.ZXMod2.k6_ancilla_unlockable_1
#print axioms ReduceIt.ZXMod2.k6_ancilla_unlockable_1

#check @ReduceIt.ZXMod2.k33_plus_e_non_confluent
#print axioms ReduceIt.ZXMod2.k33_plus_e_non_confluent

#check @ReduceIt.ZXMod2.girth5_not_mod2_reducible
#print axioms ReduceIt.ZXMod2.girth5_not_mod2_reducible

#check @ReduceIt.ZXMod2.triangleFree_minDeg4_not_unlockable_1
#print axioms ReduceIt.ZXMod2.triangleFree_minDeg4_not_unlockable_1

#check @ReduceIt.ZXMod2.edge_potential_lower_bound
#print axioms ReduceIt.ZXMod2.edge_potential_lower_bound

#check @ReduceIt.ZXMod2.maxcut_potential_lower_bound
#print axioms ReduceIt.ZXMod2.maxcut_potential_lower_bound

-- Toroidal Frozen & Representativity-2 Obstruction Theory
#check @ReduceIt.CombMap.isConnectedPlaneMap_has_step
#print axioms ReduceIt.CombMap.isConnectedPlaneMap_has_step

#check @ReduceIt.CombMap.isRP2Map_has_step
#print axioms ReduceIt.CombMap.isRP2Map_has_step

#check @ReduceIt.CombMap.isTorusMap_frozen_4reg_quad
#print axioms ReduceIt.CombMap.isTorusMap_frozen_4reg_quad

#check @ReduceIt.ToroidalFrozen.toroidal_lattice_collapse
#print axioms ReduceIt.ToroidalFrozen.toroidal_lattice_collapse

#check @ReduceIt.TorusRep2.crown10_three_common_neighbors
#print axioms ReduceIt.TorusRep2.crown10_three_common_neighbors

#check @ReduceIt.TorusRep2.crown10_two_quads_share_path
#print axioms ReduceIt.TorusRep2.crown10_two_quads_share_path

#check @ReduceIt.TorusRep2.crown10_deleteVertex_nonplanar
#print axioms ReduceIt.TorusRep2.crown10_deleteVertex_nonplanar

#check @ReduceIt.KleinFrozen.no_bipartite_klein_quad_10
#print axioms ReduceIt.KleinFrozen.no_bipartite_klein_quad_10

#check @ReduceIt.KleinFrozen.klein_collapse
#print axioms ReduceIt.KleinFrozen.klein_collapse

#check @ReduceIt.KleinFrozen.all_klein_bases_contain_K331
#print axioms ReduceIt.KleinFrozen.all_klein_bases_contain_K331

-- Classical Foundations (Tiers 1–4)
#check @ReduceIt.isYDeltaReducible_of_isMinor
#print axioms ReduceIt.isYDeltaReducible_of_isMinor

#check @ReduceIt.not_reducible_of_petersenFamily_minor
#print axioms ReduceIt.not_reducible_of_petersenFamily_minor

#check @ReduceIt.MedialGraph.epifanov_medial_reducible
#print axioms ReduceIt.MedialGraph.epifanov_medial_reducible

#check @ReduceIt.Tier4.not_reducible_of_crown10_minor
#print axioms ReduceIt.Tier4.not_reducible_of_crown10_minor

-- Exact 1-Apex Planar Non-Reducibility Thresholds (d*_frozen = 8, d* = 4)
#check @ReduceIt.ApexThreshold.frozen_one_apex_deg_ge_8
#print axioms ReduceIt.ApexThreshold.frozen_one_apex_deg_ge_8

#check @ReduceIt.ApexThreshold.frozen_one_apex_verts_ge_15
#print axioms ReduceIt.ApexThreshold.frozen_one_apex_verts_ge_15

#check @ReduceIt.ApexThreshold.g15_not_reducible
#print axioms ReduceIt.ApexThreshold.g15_not_reducible

#check @ReduceIt.ApexThreshold.g19_not_reducible
#print axioms ReduceIt.ApexThreshold.g19_not_reducible

#check @ReduceIt.ApexThreshold.h4Map_planar
#print axioms ReduceIt.ApexThreshold.h4Map_planar

-- C_3 □ C_q Exact Dichotomy (q ∈ {3,4,5} reducible vs q ≥ 6 irreducible)
#check @ReduceIt.c3xcq_dichotomy
#print axioms ReduceIt.c3xcq_dichotomy

-- Kennelly Cube-Recurrence & Exact-Integer PureCubeZipper
#check @ReduceIt.KennellyCube.delta_to_wye_cube_invariant
#print axioms ReduceIt.KennellyCube.delta_to_wye_cube_invariant

#check @ReduceIt.KennellyCube.wye_to_delta_cube_invariant
#print axioms ReduceIt.KennellyCube.wye_to_delta_cube_invariant

#check @ReduceIt.KennellyCube.tau_bitlength_bound
#print axioms ReduceIt.KennellyCube.tau_bitlength_bound

#check @ReduceIt.KennellyCube.pureCubeZipper_k5
#print axioms ReduceIt.KennellyCube.pureCubeZipper_k5

-- Sharpened Electroid c = 1 Bound & Exact Extremal R = 1/2 Lower Bound
#check @ReduceIt.ElectroidK6C1.electroid_k6_c1
#print axioms ReduceIt.ElectroidK6C1.electroid_k6_c1

#check @ReduceIt.ElectroidK6C1.electroid_k6_c1_geom
#print axioms ReduceIt.ElectroidK6C1.electroid_k6_c1_geom

#check @ReduceIt.ElectroidK6C1.krs_conductance_bound_c1
#print axioms ReduceIt.ElectroidK6C1.krs_conductance_bound_c1

#check @ReduceIt.ElectroidK6C1.planar_k33_crossing_achieves_half
#print axioms ReduceIt.ElectroidK6C1.planar_k33_crossing_achieves_half

-- 6D φ³ Feynman-Period Δ-YY Equivalence Classes (Jeffries–Yeats)
#check @ReduceIt.FeynmanDeltaYY.MGraph.doubled_cubic_girth_le_5_infinite
#print axioms ReduceIt.FeynmanDeltaYY.MGraph.doubled_cubic_girth_le_5_infinite

#check @ReduceIt.FeynmanDeltaYY.MGraph.doubled_cubic_simple_iff
#print axioms ReduceIt.FeynmanDeltaYY.MGraph.doubled_cubic_simple_iff

#check @ReduceIt.FeynmanDeltaYY.MGraph.conjecture_4_8_girth_ge_7
#print axioms ReduceIt.FeynmanDeltaYY.MGraph.conjecture_4_8_girth_ge_7

#check @ReduceIt.FeynmanDeltaYY.MGraph.sharp_disproof_n11
#print axioms ReduceIt.FeynmanDeltaYY.MGraph.sharp_disproof_n11

-- Treewidth Asymmetry, Treewidth-3 Preservation, & Lune Potential
#check @TreewidthLune.tw_le_of_deltaY
#print axioms TreewidthLune.tw_le_of_deltaY

#check @TreewidthLune.tw_le_of_yDelta
#print axioms TreewidthLune.tw_le_of_yDelta

#check @TreewidthLune.tw3_exact_reduction
#print axioms TreewidthLune.tw3_exact_reduction

#check @TreewidthLune.dist_SP_lune_lower_bound
#print axioms TreewidthLune.dist_SP_lune_lower_bound

-- Optimal Y-Δ Sequence Complexity: Minor-Monotonicity, Greedy-SP, Zipper Z_n, Prism_3
#check @ReduceIt.OptimalYDelta.canReduceIn_of_isMinor
#print axioms ReduceIt.OptimalYDelta.canReduceIn_of_isMinor

#check @ReduceIt.OptimalYDelta.sp_step_preserves_opt
#print axioms ReduceIt.OptimalYDelta.sp_step_preserves_opt

#check @ReduceIt.OptimalYDelta.zipperGraph_L_le_2
#print axioms ReduceIt.OptimalYDelta.zipperGraph_L_le_2

#check @ReduceIt.OptimalYDelta.prism3_canReduceIn_2
#print axioms ReduceIt.OptimalYDelta.prism3_canReduceIn_2

#check @ReduceIt.OptimalYDelta.prism3_not_pureYD_2
#print axioms ReduceIt.OptimalYDelta.prism3_not_pureYD_2

-- Exact Sharp Constant c* = 1/2 (c*_geo = 1) via Quantitative Hanani-Tutte
#check @ReduceIt.ElectroidK6Half.sevenQuads_injective
#print axioms ReduceIt.ElectroidK6Half.sevenQuads_injective

#check @ReduceIt.ElectroidK6Half.facet_lemma
#print axioms ReduceIt.ElectroidK6Half.facet_lemma

#check @ReduceIt.ElectroidK6Half.quantitative_hanani_tutte
#print axioms ReduceIt.ElectroidK6Half.quantitative_hanani_tutte

#check @ReduceIt.ElectroidK6Half.sharp_master_cross_ratio_and_half
#print axioms ReduceIt.ElectroidK6Half.sharp_master_cross_ratio_and_half

-- 6D φ³ Feynman Δ-YY: Exact Finiteness Dichotomy, Conj. 4.8 (Girth ≥ 6), & Sharp Girth-3/4 Disproofs
#check @ReduceIt.FeynmanGirth6.finiteness_dichotomy
#print axioms ReduceIt.FeynmanGirth6.finiteness_dichotomy

#check @ReduceIt.FeynmanGirth6.conjecture_4_8_girth_ge_6
#print axioms ReduceIt.FeynmanGirth6.conjecture_4_8_girth_ge_6

#check @ReduceIt.FeynmanGirth6.disproof_conj_4_8_girth_3
#print axioms ReduceIt.FeynmanGirth6.disproof_conj_4_8_girth_3

#check @ReduceIt.FeynmanGirth6.disproof_conj_4_8_girth_4
#print axioms ReduceIt.FeynmanGirth6.disproof_conj_4_8_girth_4

-- Embedding-Free Unrestricted Bounds: PureYD ⇔ tw ≤ 3, Exact Wheels, & Ω(n) Grid Bound
#check @ReduceIt.UnrestrictedBounds.pureYD_reducible_iff_tw_le_3
#print axioms ReduceIt.UnrestrictedBounds.pureYD_reducible_iff_tw_le_3

#check @ReduceIt.UnrestrictedBounds.deltay_count_ge_tw_sub_3
#print axioms ReduceIt.UnrestrictedBounds.deltay_count_ge_tw_sub_3

#check @ReduceIt.UnrestrictedBounds.wheelGraph_L_le
#print axioms ReduceIt.UnrestrictedBounds.wheelGraph_L_le

#check @ReduceIt.UnrestrictedBounds.wheelGraph_L_ge
#print axioms ReduceIt.UnrestrictedBounds.wheelGraph_L_ge

#check @ReduceIt.UnrestrictedBounds.gridGraph_L_ge
#print axioms ReduceIt.UnrestrictedBounds.gridGraph_L_ge

-- Complete Representativity-2 Toroidal Y-Δ-Y Completeness (26-State Automaton)
#check @ReduceIt.TorusRep2Complete.all_78_transitions_valid
#print axioms ReduceIt.TorusRep2Complete.all_78_transitions_valid

#check @ReduceIt.TorusRep2Complete.all_braids_reduce_to_26_states
#print axioms ReduceIt.TorusRep2Complete.all_braids_reduce_to_26_states

#check @ReduceIt.TorusRep2Complete.rep2_t4_k_ge_4_has_K44e_minor
#print axioms ReduceIt.TorusRep2Complete.rep2_t4_k_ge_4_has_K44e_minor

#check @ReduceIt.TorusRep2Complete.rep2_t4_complete
#print axioms ReduceIt.TorusRep2Complete.rep2_t4_complete

-- 6D φ³ Feynman Δ-YY: Essential 8-Edge-Connectivity, Strict Girth-4 Disproofs, & Girth-6 Sharpness
#check @ReduceIt.FeynmanGirth5.ess8_invariant
#print axioms ReduceIt.FeynmanGirth5.ess8_invariant

#check @ReduceIt.FeynmanGirth5.strict_disproof_conj_4_8_girth_4
#print axioms ReduceIt.FeynmanGirth5.strict_disproof_conj_4_8_girth_4

#check @ReduceIt.FeynmanGirth5.strict_disproof_conj_4_8_girth_4_prism5
#print axioms ReduceIt.FeynmanGirth5.strict_disproof_conj_4_8_girth_4_prism5

#check @ReduceIt.FeynmanGirth5.petersen_equiv_bipartite_12
#print axioms ReduceIt.FeynmanGirth5.petersen_equiv_bipartite_12

-- Planar & 3-Connected Maximal Planar Triangulation Θ(n) Ancilla Unlocking
#check @ReduceIt.ZXMod2Planar.block_packing_lower_bound
#print axioms ReduceIt.ZXMod2Planar.block_packing_lower_bound

#check @ReduceIt.ZXMod2Planar.triangulation_gadget_linear_lower_bound
#print axioms ReduceIt.ZXMod2Planar.triangulation_gadget_linear_lower_bound

#check @ReduceIt.ZXMod2Planar.triangulatedGadgetGraph_numEdges
#print axioms ReduceIt.ZXMod2Planar.triangulatedGadgetGraph_numEdges

#check @ReduceIt.ZXMod2Planar.dodecahedron_ancilla_unlockable_1
#print axioms ReduceIt.ZXMod2Planar.dodecahedron_ancilla_unlockable_1

-- Unrestricted Exact Bounds & General Leaf-Free tw ≤ k Edge-Deletion
#check @ReduceIt.UnrestrictedExact.deg4_disjoint_edges_strict_tw_drop
#print axioms ReduceIt.UnrestrictedExact.deg4_disjoint_edges_strict_tw_drop

#check @ReduceIt.UnrestrictedExact.grid3k_L_le
#print axioms ReduceIt.UnrestrictedExact.grid3k_L_le

#check @ReduceIt.UnrestrictedExact.prism_L_le
#print axioms ReduceIt.UnrestrictedExact.prism_L_le

#check @ReduceIt.UnrestrictedExact.tw2_edge_L2_zero
#print axioms ReduceIt.UnrestrictedExact.tw2_edge_L2_zero

-- Higher-Genus & Planar K_{r,s} Electroids: Θ(1/(rs)) Dichotomy, RP² Cover Lift, & Z₂ Hanani–Tutte
#check @ReduceIt.ElectroidSurface.planar_krs_master_cross_ratio
#print axioms ReduceIt.ElectroidSurface.planar_krs_master_cross_ratio

#check @ReduceIt.ElectroidSurface.krs_hub_no_krs_minor
#print axioms ReduceIt.ElectroidSurface.krs_hub_no_krs_minor

#check @ReduceIt.ElectroidSurface.rp2_covering_space_lift_k39
#print axioms ReduceIt.ElectroidSurface.rp2_covering_space_lift_k39

#check @ReduceIt.ElectroidSurface.rp2_hanani_tutte_k35_ge_3
#print axioms ReduceIt.ElectroidSurface.rp2_hanani_tutte_k35_ge_3

-- Representativity-3 Toroidal Completeness (t = 6, k ≥ 3) & K_{5,5}-M YΔY-Invariance
#check @ReduceIt.TorusRep3HighK.k55m_minor_ydeltaStep_iff
#print axioms ReduceIt.TorusRep3HighK.k55m_minor_ydeltaStep_iff

#check @ReduceIt.TorusRep3HighK.bExact_k_ge_4_not_reducible
#print axioms ReduceIt.TorusRep3HighK.bExact_k_ge_4_not_reducible

#check @ReduceIt.TorusRep3HighK.bExact_k3_reducible
#print axioms ReduceIt.TorusRep3HighK.bExact_k3_reducible

#check @ReduceIt.TorusRep3HighK.rep3_t6_k_ge_3_complete
#print axioms ReduceIt.TorusRep3HighK.rep3_t6_k_ge_3_complete

-- Full Toroidal Y-Δ / Δ-Y Classification: Formally Verified Lean 4 Certificate Checker (k ∈ {0,1,2}, all shifts)
#check @ReduceIt.TorusRep3Complete.hasToroidalForbiddenMinor_ydeltaStep_iff
#print axioms ReduceIt.TorusRep3Complete.hasToroidalForbiddenMinor_ydeltaStep_iff

#check @ReduceIt.TorusRep3Complete.glueTorus6_k0_deltaY_sound
#print axioms ReduceIt.TorusRep3Complete.glueTorus6_k0_deltaY_sound

#check @ReduceIt.TorusRep3Complete.classification_of_reflShift
#print axioms ReduceIt.TorusRep3Complete.classification_of_reflShift

#check @ReduceIt.TorusRep3Complete.checkToroidalAutomaton_sound
#print axioms ReduceIt.TorusRep3Complete.checkToroidalAutomaton_sound

-- Exact Unrestricted Y-Δ / Δ-Y Reduction Length L_unrest(G_{3 × k}) = 2k - 4 (∀ k ≥ 3) & tw ≤ 4 Structural Results
#check @ReduceIt.SlantedGridExact.slantedGrid_not_canReduceIn_zero
#print axioms ReduceIt.SlantedGridExact.slantedGrid_not_canReduceIn_zero

#check @ReduceIt.SlantedGridExact.spSlantedGrid_yDelta_closure
#print axioms ReduceIt.SlantedGridExact.spSlantedGrid_yDelta_closure

#check @ReduceIt.SlantedGridExact.spSlantedGrid_deltaY_closure
#print axioms ReduceIt.SlantedGridExact.spSlantedGrid_deltaY_closure

#check @ReduceIt.SlantedGridExact.slantedGrid_L_ge
#print axioms ReduceIt.SlantedGridExact.slantedGrid_L_ge

#check @ReduceIt.SlantedGridExact.grid3k_L_ge
#print axioms ReduceIt.SlantedGridExact.grid3k_L_ge

#check @ReduceIt.SlantedGridExact.grid3k_L_eq
#print axioms ReduceIt.SlantedGridExact.grid3k_L_eq

#check @ReduceIt.SlantedGridExact.grid3k_not_canReduceIn_pred
#print axioms ReduceIt.SlantedGridExact.grid3k_not_canReduceIn_pred

#check @ReduceIt.SlantedGridExact.k44_tw_le_4
#print axioms ReduceIt.SlantedGridExact.k44_tw_le_4

#check @ReduceIt.SlantedGridExact.k44_frozen
#print axioms ReduceIt.SlantedGridExact.k44_frozen

#check @ReduceIt.SlantedGridExact.deg4_leaf_bag_edge_flip
#print axioms ReduceIt.SlantedGridExact.deg4_leaf_bag_edge_flip

-- Higher-Genus Quantitative Hanani–Tutte (Zero Covering-Space Loss), Symplectic-Rank Genus Threshold, & Flipped Maps
#check @ReduceIt.ElectroidHigherGenus.surface_homology_conditioned_ht
#print axioms ReduceIt.ElectroidHigherGenus.surface_homology_conditioned_ht

#check @ReduceIt.ElectroidHigherGenus.rp2_k3s_exact_odd_count
#print axioms ReduceIt.ElectroidHigherGenus.rp2_k3s_exact_odd_count

#check @ReduceIt.ElectroidHigherGenus.rp2_k35_direct_bound
#print axioms ReduceIt.ElectroidHigherGenus.rp2_k35_direct_bound

#check @ReduceIt.ElectroidHigherGenus.rp2_k36_direct_bound
#print axioms ReduceIt.ElectroidHigherGenus.rp2_k36_direct_bound

#check @ReduceIt.ElectroidHigherGenus.symplectic_rank_genus_threshold_strong
#print axioms ReduceIt.ElectroidHigherGenus.symplectic_rank_genus_threshold_strong

#check @ReduceIt.ElectroidHigherGenus.universal_genus_master_bound
#print axioms ReduceIt.ElectroidHigherGenus.universal_genus_master_bound

#check @ReduceIt.ElectroidHigherGenus.torus_k45_even_exists
#print axioms ReduceIt.ElectroidHigherGenus.torus_k45_even_exists

#check @ReduceIt.ElectroidHigherGenus.torus_k37_min_odd_ge_5
#print axioms ReduceIt.ElectroidHigherGenus.torus_k37_min_odd_ge_5

#check @ReduceIt.ElectroidHigherGenus.torus_k37_direct_bound
#print axioms ReduceIt.ElectroidHigherGenus.torus_k37_direct_bound

#check @ReduceIt.ElectroidHigherGenus.k7RP2FlipMap_verified
#print axioms ReduceIt.ElectroidHigherGenus.k7RP2FlipMap_verified

#check @ReduceIt.ElectroidHigherGenus.k8T2FlipMap_verified
#print axioms ReduceIt.ElectroidHigherGenus.k8T2FlipMap_verified

-- 3D Legendre–Kirchhoff Invariant Λ_p(G) (∀ odd primes p), Local YY-Δ Invariance mod p², & Conjecture 4.8 Separations
#check @ReduceIt.FeynmanLegendre.p_dvd_legendre_sum
#print axioms ReduceIt.FeynmanLegendre.p_dvd_legendre_sum

#check @ReduceIt.FeynmanLegendre.legendre_sum_K3_triple
#print axioms ReduceIt.FeynmanLegendre.legendre_sum_K3_triple

#check @ReduceIt.FeynmanLegendre.lambda_K3_triple
#print axioms ReduceIt.FeynmanLegendre.lambda_K3_triple

#check @ReduceIt.FeynmanLegendre.local_yyDelta_sum_mod_p2
#print axioms ReduceIt.FeynmanLegendre.local_yyDelta_sum_mod_p2

#check @ReduceIt.FeynmanLegendre.yyDelta_legendre_sum_mod_p2
#print axioms ReduceIt.FeynmanLegendre.yyDelta_legendre_sum_mod_p2

#check @ReduceIt.FeynmanLegendre.G4_unique_2K4
#print axioms ReduceIt.FeynmanLegendre.G4_unique_2K4

#check @ReduceIt.FeynmanLegendre.lambda_2K4
#print axioms ReduceIt.FeynmanLegendre.lambda_2K4

#check @ReduceIt.FeynmanLegendre.legendre_sum_G5_K4_p3
#print axioms ReduceIt.FeynmanLegendre.legendre_sum_G5_K4_p3

#check @ReduceIt.FeynmanLegendre.legendre_sum_G5_M8_p3
#print axioms ReduceIt.FeynmanLegendre.legendre_sum_G5_M8_p3

#check @ReduceIt.FeynmanLegendre.lambda3_separates_G5_K4_G5_M8
#print axioms ReduceIt.FeynmanLegendre.lambda3_separates_G5_K4_G5_M8

-- Treewidth, Rank-Width, Local Complementation / Edge Pivoting, & Exact 1/2 m² Asymptotics for Mod-2 Pauli-Y Ancilla Unlocking
#check @ReduceIt.ZXMod2Treewidth.mod2_dominated_by_chordal
#print axioms ReduceIt.ZXMod2Treewidth.mod2_dominated_by_chordal

#check @ReduceIt.ZXMod2Treewidth.elimWidth3_mod2Reducible
#print axioms ReduceIt.ZXMod2Treewidth.elimWidth3_mod2Reducible

#check @ReduceIt.ZXMod2Treewidth.elimWidth_ancillaUnlockable
#print axioms ReduceIt.ZXMod2Treewidth.elimWidth_ancillaUnlockable

#check @ReduceIt.ZXMod2Treewidth.universal_quad_ancilla_bound
#print axioms ReduceIt.ZXMod2Treewidth.universal_quad_ancilla_bound

#check @ReduceIt.ZXMod2Treewidth.star_localComp_complete
#print axioms ReduceIt.ZXMod2Treewidth.star_localComp_complete

#check @ReduceIt.ZXMod2Treewidth.starGraph_mod2Reducible
#print axioms ReduceIt.ZXMod2Treewidth.starGraph_mod2Reducible

#check @ReduceIt.ZXMod2Treewidth.completeGraph_ancilla_lower
#print axioms ReduceIt.ZXMod2Treewidth.completeGraph_ancilla_lower

#check @ReduceIt.ZXMod2Treewidth.completeGraph_ancilla_upper
#print axioms ReduceIt.ZXMod2Treewidth.completeGraph_ancilla_upper

#check @ReduceIt.ZXMod2Treewidth.doubleStar_pivot_completeBipartite
#print axioms ReduceIt.ZXMod2Treewidth.doubleStar_pivot_completeBipartite

#check @ReduceIt.ZXMod2Treewidth.doubleStar_mod2Reducible
#print axioms ReduceIt.ZXMod2Treewidth.doubleStar_mod2Reducible

#check @ReduceIt.ZXMod2Treewidth.completeBipartite_ancilla_lower
#print axioms ReduceIt.ZXMod2Treewidth.completeBipartite_ancilla_lower

#check @ReduceIt.ZXMod2Treewidth.completeBipartite_ancilla_upper
#print axioms ReduceIt.ZXMod2Treewidth.completeBipartite_ancilla_upper

#check @ReduceIt.ZXMod2Treewidth.k33_elimWidth3
#print axioms ReduceIt.ZXMod2Treewidth.k33_elimWidth3

#check @ReduceIt.ZXMod2Treewidth.k33_mod2Reducible
#print axioms ReduceIt.ZXMod2Treewidth.k33_mod2Reducible

#check @ReduceIt.ZXMod2Treewidth.octaChain_elimWidth4
#print axioms ReduceIt.ZXMod2Treewidth.octaChain_elimWidth4

#check @ReduceIt.ZXMod2Treewidth.octaChain_ancilla_upper
#print axioms ReduceIt.ZXMod2Treewidth.octaChain_ancilla_upper

#check @ReduceIt.ZXMod2Treewidth.reduceStep_eq_f2_schur
#print axioms ReduceIt.ZXMod2Treewidth.reduceStep_eq_f2_schur
