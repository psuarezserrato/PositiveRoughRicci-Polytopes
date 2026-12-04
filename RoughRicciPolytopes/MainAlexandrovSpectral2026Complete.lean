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

public import RoughRicciPolytopes.MainAlexandrovSpectralV7_2026
public import RoughRicciPolytopes.Spectral.BobenkoSpringbornExistence
public import RoughRicciPolytopes.RoughTransport.V7AuditCompletions
public import RoughRicciPolytopes.Families.RegularDiametersAndV7Refinements
public import RoughRicciPolytopes.Midsphere3.ExplicitRingAndCircumradius
public import RoughRicciPolytopes.Midsphere3.SphericalIsoperimetry
public import RoughRicciPolytopes.Midsphere3.CombinatorialLogTau
public import RoughRicciPolytopes.Midsphere3.KrawczykIntervalCert
public import RoughRicciPolytopes.Midsphere3.CanonicalI2I3Witness

/-!
# Alexandrov & Spectral Geometry of Polytopal Graphs — Complete 2026 Formalization

Master strictly-additive re-export module combining all prior V1, V3, and V7 results with:

1. **Audit-§4 Completions & Unconditional Intrinsic Delaunay Existence (`Wave W1`)**:
   - Unconditional Bobenko–Springborn intrinsic Delaunay existence `exists_intrinsicDelaunay3`,
     triangle FEM identities `lem_triangle_fem_identities`, surface spectral transfer
     `prop_surface_spectral_transfer`, and exact $I_0$ gap separation
     `icosahedronI0_cotan_and_routed_gap` (`Spectral/BobenkoSpringbornExistence.lean`);
   - Optimal-coupling `RoughLambdaCDGenOpt`/`RoughLambdaCDsGenOpt`, unbounded
     $\mathcal{P}_2^{\mathrm{ac}}$ `thm_BS_B_positive_consequences_p2`, and compact Sturm
     $\mathbb{D}$-limit stability `thm_BS_sturm_limit_stability`
     (`RoughTransport/V7AuditCompletions.lean`);
   - Sharp $(d+1)/d \le 4/3$ realization invariant `thm_realization_invariants_v7`, exact
     $c_k^{-3}$ ball-measure sandwich `geodesicIcosahedron_ball_measure_sandwich_sharp`,
     unconditional $I_k, O_k$ positive graph rough-CD non-vacuity, octahedral degeneration
     `rem_octahedron_subdivision_degeneration`, and Theorem 21 (`thm_regular_intrinsic_diameters`)
     plus the exact all-$d$ resolution of Open Problem 4
     (`thm_regular_intrinsic_diameters_exact_all_dim`)
     (`Families/RegularDiametersAndV7Refinements.lean`).
2. **Explicit Fibonacci Ring Lemma & Uniform Bounded-Degree Circumradius (`Wave W2`)**:
   - Rescaled stereographic cap packing `lem_cap_packing_dual_cover`, unconditional sharp
     Hansen–Aharonov Euclidean Ring Lemma `thm_hansen_aharonov_euclidean_ring_lemma`, elementary
     horocycle induction `rem_ring_lemma_elementary_selfcontained`, horocycle ring lemma
     `lem_explicit_horocycle_ring`, unconditional `bounded_degree_canCircumradius_le`, and
     **MainTheorem A** (`thm_canonical_midsphere_ring_circumradius`)
     (`Midsphere3/ExplicitRingAndCircumradius.lean`).
3. **Spherical Polygonal Isoperimetry, Combinatorial $\log\tau(G)$ & Spectral Bounds (`Wave W3`)**:
   - Unconditional Bol–Fiala spherical polygonal isoperimetric inequality
     `spherical_isoperimetric_polygon` (`Midsphere3/SphericalIsoperimetry.lean`);
   - Cycle-polygon cap separation `lem_cycle_cap_isoperimetric`, **MainTheorem B**
     (`thm_combinatorial_log_tau`), **MainTheorem C** (`thm_canonical_spectral_bounds` with
     explicit `cConfExplicit` and unconditional `cConfUncond`), Diaconis–Stroock crossover
     `rem_diaconis_stroock_comparison_sharp`, and sharpness trichotomy
     `ex_canonical_sharpness_trichotomy` (`Midsphere3/CombinatorialLogTau.lean`).
4. **Zero-`native_decide` Banach–Krawczyk Certification of $P_{\mathrm{can}}(I_2)$ &
   $P_{\mathrm{can}}(I_3)$ (`Wave W4`)**:
   - Banach–Krawczyk existence & uniqueness `krawczyk_existsUnique_root` and fixed-point dyadic
     interval engine (`Midsphere3/KrawczykIntervalCert.lean`);
   - Certified `CanonicalMidsphere3` + `HasEdgeSegmentTangency` + `IntrinsicDelaunay3`
     realizations `canonicalIcosahedronI2` ($d_2 = 6$, $N_V = 162$) and `canonicalIcosahedronI3`
     ($d_3 = 20$, $N_V = 642$), Proposition 17 & Table 2 enclosures
     `prop_canonical_I2_I3_interval`, conformal cone scaling `rem_icosahedron_conformal_cone`,
     and V7 Corollary 17 instantiations `canonicalIcosahedronI2_pos_roughBS_consequences` and
     `canonicalIcosahedronI3_pos_roughBS_consequences` (`Midsphere3/CanonicalI2I3Witness.lean`).
-/

@[expose] public section

namespace RoughRicciPolytopes

/-- Master export for **MainTheorem A** (`thm:canonical-midsphere-ring-circumradius`):
universal cap-packing bounds, explicit Fibonacci spherical Ring Lemma, and unconditional
uniform bounded-degree circumradius `R_can ≤ rMaxBoundedDegree δ₀`. -/
abbrev mainTheoremA_canonical_ring_circumradius := @thm_canonical_midsphere_ring_circumradius

/-- Master export for **MainTheorem B** (`thm:combinatorial-log-tau`):
two-sided combinatorial theory of `log τ(G)` via nested-cycle conformal modulus and
unconditional bounded-degree shortest-path telescoping. -/
abbrev mainTheoremB_combinatorial_log_tau := @thm_combinatorial_log_tau

/-- Master export for **MainTheorem C** (`thm:canonical-spectral-bounds`):
two-sided canonical spectral bounds, `τ⁻³` random-walk lower bound, and unconditional
bounded-degree conformal Poincaré inequality. -/
abbrev mainTheoremC_canonical_spectral_bounds := @thm_canonical_spectral_bounds

/-- Master export for unconditional Bobenko–Springborn intrinsic Delaunay existence. -/
abbrev mainExistsIntrinsicDelaunay3 := @exists_intrinsicDelaunay3

/-- Master export for Lemma 3 (triangle FEM mass, gradient, and cotangent identities). -/
abbrev mainTriangleFEMIdentities := @lem_triangle_fem_identities

/-- Master export for Proposition 4 (surface-to-graph spectral transfer). -/
abbrev mainSurfaceSpectralTransfer := @prop_surface_spectral_transfer

/-- Master export for exact $I_0$ cotangent (`2`) and routed (`4`) spectral gaps. -/
abbrev mainIcosahedronI0ExactGaps := @icosahedronI0_cotan_and_routed_gap

/-- Master export for Lemma 6 (rescaled stereographic cap packing and dual cover). -/
abbrev mainCapPackingDualCover := @lem_cap_packing_dual_cover

/-- Master export for the sharp Hansen–Aharonov Euclidean Ring Lemma. -/
abbrev mainHansenAharonovRingLemma := @thm_hansen_aharonov_euclidean_ring_lemma

/-- Master export for Lemma 7 (explicit horocycle ring lower bound `xMinExplicit`). -/
abbrev mainExplicitHorocycleRing := @lem_explicit_horocycle_ring

/-- Master export for Remark 8 (elementary horocycle induction bound). -/
abbrev mainElementaryHorocycleRing := @rem_ring_lemma_elementary_selfcontained

/-- Master export for unconditional bounded-degree circumradius `R_can ≤ rMaxBoundedDegree δ₀`. -/
abbrev mainBoundedDegreeCircumradius := @bounded_degree_canCircumradius_le

/-- Master export for unconditional spherical polygonal isoperimetry `A(4π - A) ≤ L²`. -/
abbrev mainSphericalIsoperimetricPolygon := @spherical_isoperimetric_polygon

/-- Master export for Lemma 10 (cycle-polygon cap separation and isoperimetric contraction). -/
abbrev mainCycleCapIsoperimetric := @lem_cycle_cap_isoperimetric

/-- Master export for Remark 13 (sharpened Diaconis–Stroock crossover comparison). -/
abbrev mainDiaconisStroockComparisonSharp := @rem_diaconis_stroock_comparison_sharp

/-- Master export for Example 14 (sharpness trichotomy across `B_q`, `A_L`, and `H_{n,s}`). -/
abbrev mainCanonicalSharpnessTrichotomy := @ex_canonical_sharpness_trichotomy

/-- Master export for the general Banach–Krawczyk root existence and uniqueness theorem. -/
abbrev mainKrawczykExistsUniqueRoot := @krawczyk_existsUnique_root

/-- Master export for Proposition 17 & Table 2 (interval-certified `P_can(I_2)`, `P_can(I_3)`). -/
abbrev mainCanonicalI2I3IntervalCert := @prop_canonical_I2_I3_interval

/-- Master export for Remark 18 (conformal cone distortion ratios along `P_can(I_k)`). -/
abbrev mainIcosahedronConformalCone := @rem_icosahedron_conformal_cone

/-- Master export for V7 Corollary 17 instantiated on `P_can(I_2)`. -/
abbrev mainCanonicalI2RoughBSConsequences := @canonicalIcosahedronI2_pos_roughBS_consequences

/-- Master export for V7 Corollary 17 instantiated on `P_can(I_3)`. -/
abbrev mainCanonicalI3RoughBSConsequences := @canonicalIcosahedronI3_pos_roughBS_consequences

/-- Master export for Remark 20 (octahedral geodesic subdivision angle degeneration). -/
abbrev mainOctahedronSubdivisionDegeneration := @rem_octahedron_subdivision_degeneration

/-- Master export for Theorem 21 (intrinsic boundary diameters of `Q_d`, `β_d`, `T_d`). -/
abbrev mainRegularIntrinsicDiameters := @thm_regular_intrinsic_diameters

/-- Master export for the exact all-dimension (`d ≥ 3`) resolution of Open Problem 4. -/
abbrev mainRegularIntrinsicDiametersExactAllDim := @thm_regular_intrinsic_diameters_exact_all_dim

/-- Master export for unbounded `P₂^{ac}` positive rough-curvature consequences (Audit §4.6). -/
abbrev mainPositiveRoughConsequencesP2 := @thm_BS_B_positive_consequences_p2

/-- Master export for compact Sturm `𝔻`-limit stability of `h`-rough `CD(K, N)` (Audit §4.7). -/
abbrev mainSturmLimitStability := @thm_BS_sturm_limit_stability

/-- Master export for sharp `(d + 1) / d ≤ 4 / 3` realization invariants (Audit §4.1). -/
abbrev mainRealizationInvariantsSharp := @thm_realization_invariants_v7

/-- Master export for sharp `c_k⁻³` icosahedral ball-measure sandwich (Audit §4.8a). -/
abbrev mainIcosahedronBallMeasureSharp := @geodesicIcosahedron_ball_measure_sandwich_sharp

/-- Master export for unconditional positive graph rough-CD non-vacuity on `I_k` (Audit §4.8b). -/
abbrev mainIcosahedronPosGraphUncond := @geodesicIcosahedron_pos_graph_nonvacuity_uncond

/-- Master export for unconditional positive graph rough-CD non-vacuity on `O_3, O_4`. -/
abbrev mainOctahedronPosGraphUncond := @geodesicOctahedron_pos_graph_nonvacuity_uncond

end RoughRicciPolytopes
