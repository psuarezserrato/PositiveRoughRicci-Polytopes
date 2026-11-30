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

public import RoughRicciPolytopes.Main
public import RoughRicciPolytopes.RoughTransport.VacuityAndCouplings
public import RoughRicciPolytopes.RoughTransport.SharpCalibration
public import RoughRicciPolytopes.Polytopes.IntrinsicBoundary
public import RoughRicciPolytopes.Polytopes.SkeletonPathStretch
public import RoughRicciPolytopes.BoundaryAlexandrov.SmoothApproximation
public import RoughRicciPolytopes.BoundaryAlexandrov.SmoothHypersurfaceCD
public import RoughRicciPolytopes.BoundaryAlexandrov.BoundaryCDAndRCD
public import RoughRicciPolytopes.BoundaryAlexandrov.BoundaryBishopGromov
public import RoughRicciPolytopes.BoundaryAlexandrov.BoundaryPoincare
public import RoughRicciPolytopes.Spectral.SimplexFEM
public import RoughRicciPolytopes.Spectral.IntrinsicDeltaComplex
public import RoughRicciPolytopes.Spectral.PullingTriangulation
public import RoughRicciPolytopes.Spectral.TheoremA
public import RoughRicciPolytopes.Spectral.CheegerMixingAndChung
public import RoughRicciPolytopes.Spectral.HypercubeSpectralLoss
public import RoughRicciPolytopes.Midsphere3.SphericalRingLemma
public import RoughRicciPolytopes.Midsphere3.CanonicalI1Witness
public import RoughRicciPolytopes.Midsphere3.DualCapsAndSandwich
public import RoughRicciPolytopes.Midsphere3.BipyramidAndAntiprism
public import RoughRicciPolytopes.Midsphere3.EquatorialSeparation
public import RoughRicciPolytopes.Doubling.TheoremC
public import RoughRicciPolytopes.BoundaryRoughCD.JungVoronoi
public import RoughRicciPolytopes.BoundaryRoughCD.TheoremD
public import RoughRicciPolytopes.BoundaryRoughCD.IcosahedronAndNets
public import RoughRicciPolytopes.BoundaryRoughCD.DimensionOptimality
public import RoughRicciPolytopes.BoundaryRoughCD.GraphTransfer
public import RoughRicciPolytopes.Families.AnalyticalFamilies
public import RoughRicciPolytopes.Families.Trigonometric4Polytope
public import RoughRicciPolytopes.Families.RealizationInvariants

/-!
# Alexandrov Comparison and Spectral Geometry of Polytopal Graphs (V3, 2026)

Master re-export module for Pablo Suárez-Serrato, *"Alexandrov Comparison and Spectral Geometry
of Polytopal Graphs"* (`AlexandrovSpectralPolytopes-2026.tex`, 2026), built unconditionally in
Lean 4 (`v4.36.0`) with zero `sorry`, zero custom axioms, and zero hidden geometric typeclasses.

## Headline Results Re-Exported Here

1. **Continuum Pillar B (`BoundaryAlexandrov/*`, `Polytopes/SkeletonPathStretch.lean`)**:
   - `thm_boundary_alexandrov_cd`, `thm_boundary_rcd_zero` ($\mathrm{RCD}(0, d - 1)$ on
     $\partial P$),
   - `thm_boundary_isCBBZeroSpace`, `thm_boundary_essentiallyNonbranching`,
   - `thm_boundary_bishopGromov`, `thm_tangentCone_crofton_link`, `lem_exact_conical_ball`,
   - `thm_boundary_poincare_pi_sq` ($\lambda_1(\partial P) \ge \pi^2 / D_{\partial P}^2$).
2. **MainTheorem A (`thm_poincare_spectral_gap`, `Spectral/*`)**:
   - Geodesic $\Delta$-complex FEM (`IntrinsicDeltaComplex`, `lem_simplex_fem_mass_grad`,
     `lem_lip_extension_slope_deltaComplex`, `IntrinsicDelaunay3`), recursive pulling triangulations
     (`exists_pullingTriangulation`), Parts (1)–(4) spectral gap & convergence
     (`prop_spectral_convergence`, `rem_orbit_averaging_pulling`), Cheeger/mixing/Chung/scaling
     (`cor_cheeger_conductance`, `cor_mixing_time`, `cor_chung_diameter`,
     `cor_quasi_uniform_scaling`), and explicit $\partial Q_d$ continuum sandwich & $\Theta(d^5)$
     cut loss (`thm_hypercube_boundary_lambda1_sandwich`, `prop_hypercube_d5_loss`).
3. **MainTheorem B (`thm_3d_canonical_spectral_sandwich`, `Midsphere3/*`)**:
   - Closed-form $42$-vertex witness $P_{\mathrm{can}}(I_1)$ (`canonicalIcosahedronI1`,
     `prop_canonical_I1_witness`), Cauchy planar-slice diameter (`lem_cauchy_planar_slice_diam`),
     Spherical Ring Lemma (`thm_spherical_ring_lemma`), disjoint dual facet caps
     (`lem_dual_facet_caps_disjoint`), canonical spectral sandwich (Parts 1–3, explicit
     `CanonicalMidsphere3 P` & `HasEdgeSegmentTangency`), bipyramid/antiprism sharpness
     (`canonicalBipyramid_spectrum`, `canonicalBipyramid_p1_gap_theta`,
     `stackedAntiprism_rw_gap_theta`), and fixed-$(K, N, D)$ equatorial separation
     (`prop_pos_roughBS_3polyhedra_sharp`, `thm_midsphere3_card_thresholds`,
     `prop_equatorial_fixedKND_separation`).
4. **MainTheorem C (`thm_bishop_gromov_polytopal`, `Doubling/TheoremC.lean`)**:
   - Parts (1)–(4) intrinsic, path-metric, conical-ball, and combinatorial vertex-ball doubling,
     plus `rem_bonciocat_bm_comparison`.
5. **MainTheorem D & Sharp Calibration (`RoughTransport/SharpCalibration.lean`,
   `BoundaryRoughCD/*`)**:
   - Sharp $K = 0$ vacuity calibration (`thm_sharp_vacuity_calibration`), unit-ratio uniform
     two-point & broom-graph separation (`broomGraph`, `prop_bounded_ratio_calibration`),
     calibrated boundary rough $\mathsf{CD}$ (`thm_calibrated_rough_curvature`,
     `cor_combinatorial_nonvacuity`), geodesic icosahedra (`geodesicIcosahedron`,
     `lem_geodesic_icosahedron_acuteness`, `geodesicIcosahedron_delaunay3`,
     `thm_icosahedron_half_chord_table`, `prop_asymptotic_vanishing`), intermediate-scale dimension
     optimality on $\varepsilon_n$-nets and concrete $I_{32}$ (`prop_dimension_optimality_nets`,
     `prop_epsNet_satisfies_dimension_optimality`, `thm_I32_dimension_optimality_witness`),
     multiplicative graph transfer (`cor_graph_multiplicative_rough_cd`), and sharpened $L^2$ strip
     defect (`lem_strip_sturm_defect_const`).
6. **Analytical Families & Realization Invariants (`Families/*`)**:
   - `regularSimplex`, `crossPolytope`, `unitHypercube`, `cyclicPolytope`, `kleeMintyCube`,
     `trigonometric4Polytope`, `lem_ptrig_exterior_altitude_identity`, and
     `thm_realization_invariants` (Parts 1–4).
-/

@[expose] public section

namespace RoughRicciPolytopes

/-- Master re-export alias for **MainTheorem A** (`thm:poincare-spectral-gap`). -/
abbrev mainTheoremA := @thm_poincare_spectral_gap

/-- Master re-export alias for **MainTheorem B** (`thm:3d-canonical-spectral-sandwich`). -/
abbrev mainTheoremB := @thm_3d_canonical_spectral_sandwich

/-- Master re-export alias for **MainTheorem C** (`thm:bishop-gromov-polytopal`). -/
abbrev mainTheoremC := @thm_bishop_gromov_polytopal

/-- Master re-export alias for **MainTheorem D** (`thm:calibrated-rough-curvature`). -/
abbrev mainTheoremD := @thm_calibrated_rough_curvature

/-- Master re-export alias for the V3 realization-invariants theorem (`thm:realization-invariants`).
-/
abbrev mainRealizationInvariants := @thm_realization_invariants

/-- Master re-export alias for the $\partial Q_d$ spectral sandwich & $\Theta(d^5)$ cut loss
(`prop:hypercube-d5-loss`). -/
abbrev mainHypercubeSpectralLoss := @prop_hypercube_d5_loss

/-- Master re-export alias for the sharp $K = 0$ calibration theorem
(`thm:sharp-vacuity-calibration`). -/
abbrev mainSharpVacuityCalibration := @thm_sharp_vacuity_calibration

/-- Master re-export alias for the concrete finite $I_{32}$ dimension-optimality witness. -/
abbrev mainI32DimensionOptimality := @thm_I32_dimension_optimality_witness

end RoughRicciPolytopes
