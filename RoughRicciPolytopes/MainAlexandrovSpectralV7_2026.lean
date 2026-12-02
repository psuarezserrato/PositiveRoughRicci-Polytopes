/-
Copyright (c) 2026 Pablo Suárez-Serrato. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPLv3) for non-commercial use;
see LICENSE.md for details.
This project is licensed under non-commercial use. If you wish to use this software in a
commercial product, service, or enterprise environment, please contact the developer to purchase
a commercial license or negotiate royalty terms.
Authored by Pablo Suárez-Serrato (November 2026).
-/
module

public import RoughRicciPolytopes.MainAlexandrovSpectral2026
public import RoughRicciPolytopes.Polytopes.RadialBiLipschitz
public import RoughRicciPolytopes.RoughTransport.GeneralLambdaRoughCD
public import RoughRicciPolytopes.RoughTransport.PositiveRoughConsequences
public import RoughRicciPolytopes.Midsphere3.CanonicalTauAndTentacles
public import RoughRicciPolytopes.Midsphere3.MidsphereConsequences
public import RoughRicciPolytopes.Midsphere3.AntiprismTentacleBounds
public import RoughRicciPolytopes.BoundaryRoughCD.SphericalProjectionCD
public import RoughRicciPolytopes.BoundaryRoughCD.PositiveGraphTransfer
public import RoughRicciPolytopes.RoughTransport.MedianShellExpander
public import RoughRicciPolytopes.Families.NonVacuousBenchmarksV7

/-!
# Alexandrov Comparison and Spectral Geometry of Polytopal Graphs (V7, 2026)

Master re-export module for Pablo Suárez-Serrato, *"Alexandrov comparison and spectral geometry
of polytopal graphs"* (`AlexandrovSpectralPolytopes-V7-2026.tex`, 2026), built unconditionally in
Lean 4 (`v4.36.0`) with zero `sorry`, zero custom axioms, and zero hidden geometric typeclasses.

## V4–V7 Headline Additions Re-Exported Here

1. **Radial Bi-Lipschitz Geometry, General-$K$ $(\Lambda, h)$-CD & Positive Rough-Curvature Toolkit
   (`V7-W1`)**:
   - `lem_comb_vs_sphericalPath_diam`, `lem_radial_bilipschitz`,
     `lipschitz_linear_pullback_roundSphere_dim` (`Polytopes/RadialBiLipschitz.lean`);
   - `RoughLambdaCDGen`, `RoughLambdaCDsGen`, `lem_bilipschitz_rough_cd_transfer`,
     `roughLambdaCDGen_diam_lt_of_fintype`, `symTwoPoint_not_roughLambdaCDGen`
     (`RoughTransport/GeneralLambdaRoughCD.lean`);
   - `thm_BS_rough_talagrand`, `thm_BS_rough_concentration`, `thm_BS_rough_lipschitz_mgf`,
     `thm_Bonciocat_rough_brunn_minkowski`, `thm_BS_B_positive_consequences`
     (`RoughTransport/PositiveRoughConsequences.lean`).
2. **V7 MainTheorem A, Diaconis–Stroock Crossover, $P_{\mathrm{can}}(A_L)$, Tentacles $H_{n,s}$ &
   Midsphere Consequences (`V7-W2`)**:
   - `thm_3d_canonical_spectral_sandwich_v7` (conformal Poincaré, $\deg_G < \pi(1+\tau)$,
     $R_{\mathrm{can}}^2 \le 1 + 12\tau^2/N_V$, Cauchy–Binet stiffness, sharpened $\tau^{-3}$ walk
     bound), `rem_diaconis_stroock_comparison`, `canonicalStackedAntiprism`,
     `thm_canonical_stacked_antiprism_closed_form`, `antiprismTentacle`
     (`Midsphere3/CanonicalTauAndTentacles.lean`);
   - `thm_antiprism_tentacle_fast_mixing_unbounded_tau`
     (`Midsphere3/AntiprismTentacleBounds.lean`);
   - `prop_pos_roughBS_3polyhedra_v7`, `cor_pos_roughBS_consequences`,
     `cor_pos_roughBS_consequences_I1`, `thm_I4_projected_path_fails_pure_additive`
     (`Midsphere3/MidsphereConsequences.lean`).
3. **Spherical Jung, V7 MainTheorem B(5), Positive Graph Transfer & Median-Shell Expander Exclusion
   (`V7-W3`)**:
   - `lem_spherical_jung_voronoi_radius`, `thm_calibrated_rough_curvature_v7`,
     `cor_spherical_proj_consequences`, `cor_linear_objective_subgaussian_concentration`
     (`BoundaryRoughCD/SphericalProjectionCD.lean`);
   - `cor_graph_multiplicative_rough_cd_v7` (`BoundaryRoughCD/PositiveGraphTransfer.lean`);
   - `prop_rough_cd_median_shell_expander`, `medianShellCStar_one_four` ($2^{-39}$)
     (`RoughTransport/MedianShellExpander.lean`).
4. **V7 MainTheorem C & Certified 3D/4D Non-Vacuous Benchmark Families (`V7-W4`)**:
   - `thm_realization_invariants`, `qRotSO3`, `geodesicOctahedron`,
     `lem_geodesic_octahedron_acuteness`, `geodesicOctahedron_delaunay3`,
     `geodesicOctahedron_calibrated_benchmarks`, `geodesicOctahedron_pos_graph_nonvacuity`,
     `prolateSpheroidHex3`, `prolateSpheroidHex3_calibrated_benchmarks`,
     `prolateSpheroidIco4`, `prolateSpheroidIco4_calibrated_benchmarks`
     (`Families/NonVacuousBenchmarksV7.lean`).
-/

@[expose] public section

namespace RoughRicciPolytopes

/-- Master re-export alias for **V7 MainTheorem A** (`thm:3d-canonical-spectral-sandwich`). -/
abbrev mainTheoremA_v7 := @thm_3d_canonical_spectral_sandwich_v7

/-- Master re-export alias for **V7 MainTheorem B** (`thm:calibrated-rough-curvature`, Parts 1–5).
-/
abbrev mainTheoremB_v7 := @thm_calibrated_rough_curvature_v7

/-- Master re-export alias for **V7 MainTheorem C** (`thm:realization-invariants`, Parts 1–4). -/
abbrev mainTheoremC_v7 := @thm_realization_invariants

/-- Master re-export alias for V7 Lemma 3 (`lem:radial-bilipschitz`). -/
abbrev mainRadialBiLipschitz_v7 := @lem_radial_bilipschitz

/-- Master re-export alias for V7 Lemma 5 (`lem:bilipschitz-rough-cd-transfer`). -/
abbrev mainBiLipschitzRoughCDTransfer_v7 := @lem_bilipschitz_rough_cd_transfer

/-- Master re-export alias for V7 Theorem 8 (`thm:BS-B-positive-consequences`, Parts 1–5). -/
abbrev mainPositiveRoughConsequences_v7 := @thm_BS_B_positive_consequences

/-- Master re-export alias for V7 Remark 3 (`rem:diaconis-stroock-comparison`). -/
abbrev mainDiaconisStroockComparison_v7 := @rem_diaconis_stroock_comparison

/-- Master re-export alias for V7 Example 1 Part 3 (`H_{n,s}` fast mixing with unbounded `τ`). -/
abbrev mainAntiprismTentacle_v7 := @thm_antiprism_tentacle_fast_mixing_unbounded_tau

/-- Master re-export alias for V7 Corollary 17 (`cor:pos-roughBS-consequences`). -/
abbrev mainMidsphereConsequences_v7 := @cor_pos_roughBS_consequences

/-- Master re-export alias for V7 Remark 1 (`I_4` projected-path pure-additive counterexample). -/
abbrev mainI4ProjectedPathCounterexample_v7 := @thm_I4_projected_path_fails_pure_additive

/-- Master re-export alias for V7 Lemma 22(2) (Spherical Jung Voronoi radius bound). -/
abbrev mainSphericalJung_v7 := @lem_spherical_jung_voronoi_radius

/-- Master re-export alias for V7 Corollary 23 (`cor:spherical-proj-consequences`). -/
abbrev mainSphericalProjConsequences_v7 := @cor_spherical_proj_consequences

/-- Master re-export alias for V7 §1 linear-objective sub-Gaussian concentration. -/
abbrev mainLinearObjectiveConcentration_v7 := @cor_linear_objective_subgaussian_concentration

/-- Master re-export alias for V7 Corollary 25 (`cor:graph-multiplicative-rough-cd`, Parts 1–3).
-/
abbrev mainPositiveGraphTransfer_v7 := @cor_graph_multiplicative_rough_cd_v7

/-- Master re-export alias for V7 Proposition 26 (`prop:rough-cd-median-shell-expander`). -/
abbrev mainMedianShellExpander_v7 := @prop_rough_cd_median_shell_expander

end RoughRicciPolytopes
