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

public import Checks.PolytopeChecks
public import RoughRicciPolytopes.Midsphere3.CanonicalI1Witness
public import RoughRicciPolytopes.Midsphere3.DualCapsAndSandwich
public import RoughRicciPolytopes.Midsphere3.BipyramidAndAntiprism
public import RoughRicciPolytopes.Midsphere3.EquatorialSeparation
public import RoughRicciPolytopes.BoundaryRoughCD.IcosahedronAndNets
public import RoughRicciPolytopes.BoundaryRoughCD.DimensionOptimality
public import RoughRicciPolytopes.BoundaryRoughCD.TheoremD
public import RoughRicciPolytopes.RoughTransport.SharpCalibration
public import RoughRicciPolytopes.Spectral.HypercubeSpectralLoss
public import RoughRicciPolytopes.Families.AnalyticalFamilies
public import RoughRicciPolytopes.Families.Trigonometric4Polytope
public import RoughRicciPolytopes.Families.RealizationInvariants

/-!
# Certified Anti-Vacuity & Benchmark Suite (`Checks/AlexandrovSpectralChecks.lean`, Gate `L7`)

This module provides kernel-checked anti-vacuity witnesses and exact rational/radical benchmark
identities across Waves `W1`–`W5` of `AlexandrovSpectralPolytopes-2026.tex` (cross-checked against
`data/benchmarks_v3.json` with **zero `native_decide`**):

1. **Gate `L7` (i) — Canonical Midsphere Witnesses (`P_can(I_1)` & `Cube3`)**:
   - `cube3CanonicalMidsphere_hasEdgeSegmentTangency :`
     `cube3CanonicalMidsphere.HasEdgeSegmentTangency` and MainTheorem B
     (`thm_3d_canonical_spectral_sandwich`) on `Cube3`;
   - `canonicalIcosahedronI1` (`P_can(I_1)`): `CanonicalMidsphere3`, `HasEdgeSegmentTangency`,
     `IntrinsicDelaunay3` (nonnegative Delaunay cotangent weights), MainTheorem B with exact radical
     lower bounds `(5 + √5) / 8 ≤ λ₁^{P1}` and `(5 + √5) / 32 ≤ λ₁^{cot}`, Theorem 1 & sharp
     Corollary 2, and strict strong midsphere non-vacuity
     `r_max / r_mid = arccos(φ / √3) < π / 8 < π / 4`.
2. **Gate `L7` (ii) — Geodesic Icosahedra `I_2..I_4` Calibrated `K = 0` Non-Vacuity**:
   - Exact vertex/facet counts (`12/20`, `42/80`, `162/320`, `642/1280`, `2562/5120`),
     `IntrinsicDelaunay3`, strict weak non-vacuity `κ₀(I_2) < 1 / 4`, strict uniform-2-point &
     strong non-vacuity `κ₀(I_3), κ₀(I_4) < (√2 - 1) / 2` and `κ_s(I_3), κ_s(I_4) < 1 / 2`, and
     concrete MainTheorem D (`thm_calibrated_rough_curvature`) instantiations below `D_V / 4` and
     `D_V / 2`.
3. **Gate `L7` (iii) — Dimension Optimality Witness `I_{32}` (`geodesicIcosahedron 32`)**:
   - `HasIntermediateEuclideanBallGrowth` + `thm_I32_dimension_optimality_witness` refuting weak
     `4 R_{∂I_{32}}-CD(0, N)` for `N = 3 / 2 < 2`, `N = 1`, and every `N ∈ [1, 3 / 2]`, contrasted
     against positive `4 R_{∂I_{32}}-CD(0, 2)` from MainTheorem D on the exact same space and scale.
4. **Gate `L7` (iv) — Uniform-Measure (`ρ_vol = 1`) Sharp Separation (`Br_{2q, M}` & `E_{2q}`)**:
   - `broomGraph q M` (`prop_broom_uniform_calibration`) below `D / 4` at `K = 0` (general +
     `q = 4, D = 8` and `q = 6, D = 12` at `h / D = 0.24`), and `equatorialCycle q`
     (`prop_equatorial_fixedKND_separation`) at fixed `(K = 1 / r_mid², N = 2, D = π r_mid)`.
5. **Gate `L7` (v) — Exact Rational & Radical Identities (`benchmarks_v3.json`)**:
   - `T_3..T_5`, `β_3..β_4`, `Q_3..Q_4`, `B_q` (`q = 4, 6, 10, 20, 50`), `A_L` (`L = 4, 64`), and
     `P_trig(6)` (`H³(∂P_trig(6)) = 9`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology RoughRicciPolytopes
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Sym2

namespace Checks

/-! ### 1. Gate `L7` (i): Canonical Midsphere Witnesses on `Cube3` and `canonicalIcosahedronI1` -/

/-- Segment-tangency witness for `cube3CanonicalMidsphere` on `Cube3 = [-1, 1]^3`: every edge
tangency point `cube3Midpoint s(u, v) = (1 / 2) • (u + v)` lies on `segment ℝ u.1 v.1`. -/
theorem cube3CanonicalMidsphere_hasEdgeSegmentTangency :
    cube3CanonicalMidsphere.HasEdgeSegmentTangency := by
  intro u v _hadj
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  change (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1 = (1 / 2 : ℝ) • (u.1 + v.1)
  rw [smul_add]

/-- Concrete instantiation of MainTheorem B (`thm_3d_canonical_spectral_sandwich`) on `Cube3`
via `cube3CanonicalMidsphere` and `cube3CanonicalMidsphere_hasEdgeSegmentTangency`. -/
theorem check_cube3_canonical_spectral_sandwich :
    let C := cube3CanonicalMidsphere
    C.HasEdgeSegmentTangency ∧
    boundaryDiam Cube3 ≤ Real.pi * (Real.sqrt 2 * C.canCircumradius) ∧
    spectralGapRW Cube3 ≤ 8 * (Cube3.oneSkeleton.maxDegree : ℝ) / 24 ∧
    (∀ Δ : IntrinsicDeltaComplex Cube3,
      Real.pi ^ 2 / (boundaryDiam Cube3) ^ 2 ≤ p1SpectralGap Δ ∧
      1 / (Real.sqrt 2 * C.canCircumradius) ^ 2 ≤ p1SpectralGap Δ ∧
      Real.pi ^ 2 / (4 * (boundaryDiam Cube3) ^ 2) ≤ cotanSpectralGap Δ ∧
      1 / (4 * (Real.sqrt 2 * C.canCircumradius) ^ 2) ≤ cotanSpectralGap Δ) := by
  have hseg := cube3CanonicalMidsphere_hasEdgeSegmentTangency
  have hB := thm_3d_canonical_spectral_sandwich cube3CanonicalMidsphere hseg
  have hcard : (Fintype.card Cube3.Vertex : ℝ) = 8 := by
    exact_mod_cast check_cube3_separation_and_theorems.2.1
  have hrw : spectralGapRW Cube3 ≤ 8 * (Cube3.oneSkeleton.maxDegree : ℝ) / 24 := by
    have h1 := hB.2.1.1
    rw [hcard, show (3 : ℝ) * 8 = 24 by norm_num] at h1
    exact h1
  exact ⟨hseg, hB.1.2, hrw, hB.2.1.2.1⟩

/-- **Gate `L7` (i) (`check_canonicalI1_midsphere_delaunay_and_sandwich`)**:
kernel-checked verification on `canonicalIcosahedronI1` (`P_can(I_1)`) of:
- `CanonicalMidsphere3` (`c = 0`, `r_mid = 1`), `HasEdgeSegmentTangency`, and `IntrinsicDelaunay3`
  with nonnegative Delaunay cotangent weights;
- exact counts `V = 42, E = 120, F = 80` and Euler relation `42 - 120 + 80 = 2`;
- MainTheorem B (`thm_3d_canonical_spectral_sandwich`) with exact radical lower bounds
  `(5 + √5) / 8 ≤ p1SpectralGap Δ` and `(5 + √5) / 32 ≤ cotanSpectralGap Δ` (`benchmarks_v3.json`
  `thm_B_P1_lb = 0.904508497...`, `thm_B_cot_lb = 0.226127124...`);
- strict strong & weak midsphere non-vacuity
  `maxVoronoiRadius / r_mid = arccos(φ / √3) < π / 8 < π / 4` together with Theorem 1
  (`thm_pos_roughBS_3polyhedra`) and sharp Corollary 2 (`cor_BM_roughBS_diam_bd_sharp`). -/
theorem check_canonicalI1_midsphere_delaunay_and_sandwich :
    let P := canonicalIcosahedronI1
    let C := canonicalIcosahedronI1_midsphere
    Fintype.card P.Vertex = 42 ∧
    P.oneSkeleton.edgeFinset.card = 120 ∧
    Fintype.card P.Facet = 80 ∧
    IsSimplicialPolytope P ∧
    C.HasEdgeSegmentTangency ∧
    C.c = 0 ∧ C.r_mid = 1 ∧
    C.canCircumradius = canI1R2 ∧
    Nonempty (IntrinsicDelaunay3 P) ∧
    (∀ u v : P.Vertex, 0 ≤ canonicalIcosahedronI1_delaunay3.cotanWeight u v) ∧
    maxVoronoiRadius C / C.r_mid = Real.arccos (goldenRatioPhi / Real.sqrt 3) ∧
    maxVoronoiRadius C / C.r_mid < Real.pi / 8 ∧
    maxVoronoiRadius C / C.r_mid < Real.pi / 4 ∧
    boundaryDiam P ≤ Real.pi * canI1R2 ∧
    (∀ Δ : IntrinsicDeltaComplex P,
      (5 + Real.sqrt 5) / 8 ≤ p1SpectralGap Δ ∧
      (5 + Real.sqrt 5) / 32 ≤ cotanSpectralGap Δ) ∧
    (∀ T : PullingTriangulation P,
      (5 + Real.sqrt 5) / (32 * maxConductanceDeg P T) ≤ spectralGapStd P T) ∧
    RoughCD (canonicalSkeletonSphereSpace C) (4 * maxVoronoiRadius C + 1) 1 2 ∧
    Metric.diam (Set.univ : Set (canonicalVoronoiDiscretization C).NetCarrier) ≤
      Real.pi + Real.sqrt (8 * Real.pi * maxVoronoiRadius C) := by
  have hp := prop_canonical_I1_witness
  have hseg : canonicalIcosahedronI1_midsphere.HasEdgeSegmentTangency := hp.2.2.2.2.2.1
  have hR_can : canonicalIcosahedronI1_midsphere.canCircumradius = canI1R2 := hp.2.2.2.2.2.2.2.2.1
  have hrmid : canonicalIcosahedronI1_midsphere.r_mid = 1 := hp.2.2.2.2.2.2.2.1
  have hB := thm_3d_canonical_spectral_sandwich canonicalIcosahedronI1_midsphere hseg
  have hsq5_pos : (0 : ℝ) < 5 + Real.sqrt 5 := by positivity
  have hR2_sq : canI1R2 ^ 2 = 8 / (5 + Real.sqrt 5) :=
    Real.sq_sqrt (div_nonneg (by norm_num) hsq5_pos.le)
  have hinv_R2 : 1 / (1 * canI1R2) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    rw [one_mul, hR2_sq]; field_simp [hsq5_pos.ne']
  have hinv_4R2 : 1 / (4 * (1 * canI1R2) ^ 2) = (5 + Real.sqrt 5) / 32 := by
    rw [one_mul, hR2_sq]; field_simp [hsq5_pos.ne']; ring
  have hdiam_le : boundaryDiam canonicalIcosahedronI1 ≤ Real.pi * canI1R2 := by
    have h1 := hB.1.2
    change boundaryDiam canonicalIcosahedronI1 ≤
      Real.pi * (canonicalIcosahedronI1_midsphere.r_mid *
        canonicalIcosahedronI1_midsphere.canCircumradius) at h1
    rwa [hrmid, hR_can, one_mul] at h1
  have hΔ_lb : ∀ Δ : IntrinsicDeltaComplex canonicalIcosahedronI1,
      (5 + Real.sqrt 5) / 8 ≤ p1SpectralGap Δ ∧
      (5 + Real.sqrt 5) / 32 ≤ cotanSpectralGap Δ := by
    intro Δ
    have h1 := (hB.2.1.2.1 Δ).2.1
    have h2 := (hB.2.1.2.1 Δ).2.2.2
    change 1 / (canonicalIcosahedronI1_midsphere.r_mid *
      canonicalIcosahedronI1_midsphere.canCircumradius) ^ 2 ≤ p1SpectralGap Δ at h1
    change 1 / (4 * (canonicalIcosahedronI1_midsphere.r_mid *
      canonicalIcosahedronI1_midsphere.canCircumradius) ^ 2) ≤ cotanSpectralGap Δ at h2
    rw [hrmid, hR_can, hinv_R2] at h1
    rw [hrmid, hR_can, hinv_4R2] at h2
    exact ⟨h1, h2⟩
  have hT_lb : ∀ T : PullingTriangulation canonicalIcosahedronI1,
      (5 + Real.sqrt 5) / (32 * maxConductanceDeg canonicalIcosahedronI1 T) ≤
        spectralGapStd canonicalIcosahedronI1 T := by
    intro T
    have hM_pos := maxConductanceDeg_pos canonicalIcosahedronI1 T
    have h1 := (hB.2.1.2.2.1 T).2.1
    change 1 / (4 * maxConductanceDeg canonicalIcosahedronI1 T *
      (canonicalIcosahedronI1_midsphere.r_mid *
        canonicalIcosahedronI1_midsphere.canCircumradius) ^ 2) ≤
      spectralGapStd canonicalIcosahedronI1 T at h1
    rw [hrmid, hR_can, one_mul, hR2_sq] at h1
    refine le_trans (le_of_eq ?_) h1
    field_simp [hsq5_pos.ne', hM_pos.ne']
    ring
  have hvor := canonicalIcosahedronI1_voronoi
  have hlt_pi8 : maxVoronoiRadius canonicalIcosahedronI1_midsphere /
      canonicalIcosahedronI1_midsphere.r_mid < Real.pi / 8 := hvor.2
  have hlt_pi4 : maxVoronoiRadius canonicalIcosahedronI1_midsphere /
      canonicalIcosahedronI1_midsphere.r_mid < Real.pi / 4 :=
    hlt_pi8.trans (by linarith [Real.pi_pos])
  have hthm1 := (thm_pos_roughBS_3polyhedra canonicalIcosahedronI1
    canonicalIcosahedronI1_midsphere one_pos).1
  have hsq1 : 1 / canonicalIcosahedronI1_midsphere.r_mid ^ 2 = 1 := by rw [hrmid]; norm_num
  rw [hsq1] at hthm1
  have hcor2 := cor_BM_roughBS_diam_bd_sharp canonicalIcosahedronI1
    canonicalIcosahedronI1_midsphere
  have hcor_rhs : canonicalIcosahedronI1_midsphere.r_mid * Real.pi +
      Real.sqrt (8 * Real.pi * canonicalIcosahedronI1_midsphere.r_mid *
        maxVoronoiRadius canonicalIcosahedronI1_midsphere) =
      Real.pi + Real.sqrt (8 * Real.pi * maxVoronoiRadius canonicalIcosahedronI1_midsphere) := by
    rw [hrmid, one_mul, show 8 * Real.pi * 1 * maxVoronoiRadius canonicalIcosahedronI1_midsphere =
      8 * Real.pi * maxVoronoiRadius canonicalIcosahedronI1_midsphere by ring]
  rw [hcor_rhs] at hcor2
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.1, hseg, hp.2.2.2.2.2.2.1, hrmid, hR_can,
    ⟨canonicalIcosahedronI1_delaunay3⟩,
    fun u v ↦ canonicalIcosahedronI1_delaunay3.cotanWeight_nonneg u v,
    hvor.1, hlt_pi8, hlt_pi4,
    hdiam_le, hΔ_lb, hT_lb, hthm1, hcor2⟩

/-! ### 2. Gate `L7` (ii): Geodesic Icosahedra `I_2..I_4` Calibrated `K = 0` Non-Vacuity -/

/-- **Gate `L7` (ii) (`check_geodesicIcosahedron_calibrated_nonvacuity`)**:
kernel-checked certification on `geodesicIcosahedron 0..4` (`I_0..I_4`) of:
- exact vertex and facet counts (`12/20`, `42/80`, `162/320`, `642/1280`, `2562/5120`);
- `IntrinsicDelaunay3` with nonnegative cotangent weights for every level `k`;
- strict calibrated `K = 0` weak non-vacuity `κ₀(I_2) < 1 / 4`, uniform-two-point weak non-vacuity
  `κ₀(I_3) < (√2 - 1) / 2` and `κ₀(I_4) < (√2 - 1) / 2`, and strong non-vacuity
  `κ_s(I_3) < 1 / 2` and `κ_s(I_4) < 1 / 2`;
- MainTheorem D (`thm_calibrated_rough_curvature`) instantiated on `I_2`, `I_3`, and `I_4` with
  roughness scales strictly below `diam(supp[m_V]) / 4` (weak) and `diam(supp[m_V]) / 2`
  (strong on `I_3, I_4`). -/
theorem check_geodesicIcosahedron_calibrated_nonvacuity :
    (Fintype.card (geodesicIcosahedron 0).Vertex = 12 ∧
      Fintype.card (geodesicIcosahedron 0).Facet = 20 ∧
      Fintype.card (geodesicIcosahedron 1).Vertex = 42 ∧
      Fintype.card (geodesicIcosahedron 1).Facet = 80 ∧
      Fintype.card (geodesicIcosahedron 2).Vertex = 162 ∧
      Fintype.card (geodesicIcosahedron 2).Facet = 320 ∧
      Fintype.card (geodesicIcosahedron 3).Vertex = 642 ∧
      Fintype.card (geodesicIcosahedron 3).Facet = 1280 ∧
      Fintype.card (geodesicIcosahedron 4).Vertex = 2562 ∧
      Fintype.card (geodesicIcosahedron 4).Facet = 5120) ∧
    (∀ k : ℕ, Nonempty (IntrinsicDelaunay3 (geodesicIcosahedron k)) ∧
      ∀ u v : (geodesicIcosahedron k).Vertex,
        0 ≤ (geodesicIcosahedron_delaunay3 k).cotanWeight u v) ∧
    -- `I_2`: weak calibrated non-vacuity (`κ₀(I_2) < 1 / 4`) + MainTheorem D
    (let P₂ := geodesicIcosahedron 2
      let M₂ := boundaryVertexMMS P₂ (by decide)
      let R₂ := boundaryVoronoiRadius P₂ (by decide)
      roughScaleRatioWeak P₂ (by decide) < 1 / 4 ∧
      RoughCD M₂ (4 * R₂) 0 2 ∧
      4 * R₂ < Metric.diam M₂.support / 4) ∧
    -- `I_3`: uniform-2-point weak & strong calibrated non-vacuity + MainTheorem D
    (let P₃ := geodesicIcosahedron 3
      let M₃ := boundaryVertexMMS P₃ (by decide)
      let R₃ := boundaryVoronoiRadius P₃ (by decide)
      let D₃ := vertexBoundaryDiam P₃ (by decide)
      roughScaleRatioWeak P₃ (by decide) < (Real.sqrt 2 - 1) / 2 ∧
      roughScaleRatioStrong P₃ (by decide) < 1 / 2 ∧
      RoughCD M₃ (4 * R₃) 0 2 ∧
      4 * R₃ < Metric.diam M₃.support / 4 ∧
      RoughCDs M₃ (Real.sqrt (8 * D₃ * R₃)) 0 2 ∧
      Real.sqrt (8 * D₃ * R₃) < Metric.diam M₃.support / 2) ∧
    -- `I_4`: uniform-2-point weak & strong calibrated non-vacuity + MainTheorem D
    (let P₄ := geodesicIcosahedron 4
      let M₄ := boundaryVertexMMS P₄ (by decide)
      let R₄ := boundaryVoronoiRadius P₄ (by decide)
      let D₄ := vertexBoundaryDiam P₄ (by decide)
      roughScaleRatioWeak P₄ (by decide) < (Real.sqrt 2 - 1) / 2 ∧
      roughScaleRatioStrong P₄ (by decide) < 1 / 2 ∧
      RoughCD M₄ (4 * R₄) 0 2 ∧
      4 * R₄ < Metric.diam M₄.support / 4 ∧
      RoughCDs M₄ (Real.sqrt (8 * D₄ * R₄)) 0 2 ∧
      Real.sqrt (8 * D₄ * R₄) < Metric.diam M₄.support / 2) := by
  obtain ⟨hj0, hj1, hj2, hj3, hj4⟩ := thm_icosahedron_half_chord_table
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  have hunif_lt : uniformTwoPointThreshold < 1 / 4 := by
    unfold uniformTwoPointThreshold; linarith only [hsq2_lt]
  have h3_eq : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have hD2 := thm_calibrated_rough_curvature (geodesicIcosahedron 2) (by decide)
  have hD3 := thm_calibrated_rough_curvature (geodesicIcosahedron 3) (by decide)
  have hD4 := thm_calibrated_rough_curvature (geodesicIcosahedron 4) (by decide)
  have hk2_w : roughScaleRatioWeak (geodesicIcosahedron 2) (by decide) < 1 / 4 :=
    hj2.2.2.2.2.2.2.2.2.1
  have hk3_u : roughScaleRatioWeak (geodesicIcosahedron 3) (by decide) <
      uniformTwoPointThreshold := hj3.2.2.2.2.2.2.2.2.1
  have hk3_s : roughScaleRatioStrong (geodesicIcosahedron 3) (by decide) < 1 / 2 :=
    hj3.2.2.2.2.2.2.2.2.2
  have hk4_u : roughScaleRatioWeak (geodesicIcosahedron 4) (by decide) <
      uniformTwoPointThreshold := hj4.2.2.2.2.2.2.2.2.1
  have hk4_s : roughScaleRatioStrong (geodesicIcosahedron 4) (by decide) < 1 / 2 :=
    hj4.2.2.2.2.2.2.2.2.2
  refine ⟨⟨hj0.1, hj0.2.1, hj1.1, hj1.2.1, hj2.1, hj2.2.1, hj3.1, hj3.2.1, hj4.1, hj4.2.1⟩,
    fun k ↦ ⟨⟨geodesicIcosahedron_delaunay3 k⟩,
      fun u v ↦ (geodesicIcosahedron_delaunay3 k).cotanWeight_nonneg u v⟩,
    ⟨hk2_w, h3_eq ▸ hD2.1, hD2.2.2.2.2.2.1.1.mp hk2_w⟩,
    ⟨hk3_u, hk3_s, h3_eq ▸ hD3.1, hD3.2.2.2.2.2.1.1.mp (hk3_u.trans hunif_lt),
      h3_eq ▸ hD3.2.1, hD3.2.2.2.2.2.2.1.mp hk3_s⟩,
    ⟨hk4_u, hk4_s, h3_eq ▸ hD4.1, hD4.2.2.2.2.2.1.1.mp (hk4_u.trans hunif_lt),
      h3_eq ▸ hD4.2.1, hD4.2.2.2.2.2.2.1.mp hk4_s⟩⟩

/-! ### 3. Gate `L7` (iii): Dimension Optimality Witness `I_{32}` (`geodesicIcosahedron 32`) -/

/-- **Gate `L7` (iii) (`check_I32_dimension_optimality`)**:
certifies that `P₃₂ := geodesicIcosahedron 32` satisfies `HasIntermediateEuclideanBallGrowth` at
every boundary point `x₀ ∈ ∂P₃₂`, satisfies positive `4 R₃₂-CD(0, 2)` by MainTheorem D, and
unconditionally **fails** `4 R₃₂-CD(0, N)` at `N = 3 / 2 < 2`, `N = 1`, and every
`N ∈ [1, 3 / 2]`. -/
theorem check_I32_dimension_optimality :
    let P₃₂ := geodesicIcosahedron 32
    let R₃₂ := boundaryVoronoiRadius P₃₂ (by decide)
    let M₃₂ := boundaryVertexMMS P₃₂ (by decide)
    (∀ k : ℕ, 1 ≤ k → voronoiMassRatio (geodesicIcosahedron k) (by decide) < 82 / 10) ∧
    R₃₂ ≤ (17787 : ℝ) / 10 ^ 14 ∧
    (∃ (c₀ ϑ : ℝ),
      c₀ = (2305529 : ℝ) / 10 ^ 7 ∧
      0 < ϑ ∧ ϑ < (81586 : ℝ) / 10 ^ 6 ∧
      ∀ x₀ : BoundaryPoint P₃₂, HasIntermediateEuclideanBallGrowth P₃₂ x₀ (7 / 10) c₀ ϑ) ∧
    RoughCD M₃₂ (4 * R₃₂) 0 2 ∧
    ¬ RoughCD M₃₂ (4 * R₃₂) 0 (3 / 2) ∧
    ¬ RoughCD M₃₂ (4 * R₃₂) 0 1 ∧
    (∀ N ∈ Set.Icc (1 : ℝ) (3 / 2), ¬ RoughCD M₃₂ (4 * R₃₂) 0 N) := by
  have hw := thm_I32_dimension_optimality_witness
  obtain ⟨c₀, ϑ, hc₀, hϑ0, hϑ1, hgrow, _⟩ := hw.2.2.2.2.1
  have hD32 := (thm_calibrated_rough_curvature (geodesicIcosahedron 32) (by decide)).1
  have h3_eq : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  exact ⟨hw.1, hw.2.1.1, ⟨c₀, ϑ, hc₀, hϑ0, hϑ1, hgrow⟩,
    h3_eq ▸ hD32, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2⟩

/-! ### 4. Gate `L7` (iv): Uniform-Measure (`ρ_vol = 1`) Separation (`Br_{2q, M}` & `E_{2q}`) -/

/-- **Gate `L7` (iv) (`check_broom_and_equatorial_sharp_separation`)**:
certifies sharp roughness-threshold separation under exact volume uniformity (`ρ_vol = 1`) for:
1. connected uniform-measure broom graphs `broomGraph q M` (`prop_broom_uniform_calibration`) below
   `D / 4` at `K = 0` (both universally and at the `benchmarks_v3.json` instances
   `(q = 4, D = 8, h = 48 / 25)` and `(q = 6, D = 12, h = 72 / 25)` with `h / D = 0.24 < 1 / 4`);
2. equatorial cycles `equatorialCycle q c r_mid hr` (`prop_equatorial_fixedKND_separation`) at
   fixed `(K = 1 / r_mid², N = 2, D = π r_mid)`. -/
theorem check_broom_and_equatorial_sharp_separation :
    -- (a) Connected uniform-measure broom graphs (`q = 4, D = 8` and `q = 6, D = 12`, `h/D = 0.24`)
    (∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀,
      (broomGraph 4 M).Connected ∧
      Metric.diam (broomMMS 4 M 8).support = 8 ∧
      (∀ u v : BroomSpace 4 M 8,
        ((broomMMS 4 M 8).reference {u}).toReal /
          ((broomMMS 4 M 8).reference {v}).toReal = 1) ∧
      ¬ RoughCD (broomMMS 4 M 8) (48 / 25) 0 2 ∧
      ¬ RoughCurv (broomMMS 4 M 8) (48 / 25) 0) ∧
    (∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀,
      (broomGraph 6 M).Connected ∧
      Metric.diam (broomMMS 6 M 12).support = 12 ∧
      (∀ u v : BroomSpace 6 M 12,
        ((broomMMS 6 M 12).reference {u}).toReal /
          ((broomMMS 6 M 12).reference {v}).toReal = 1) ∧
      ¬ RoughCD (broomMMS 6 M 12) (72 / 25) 0 2 ∧
      ¬ RoughCurv (broomMMS 6 M 12) (72 / 25) 0) ∧
    -- (b) Equatorial cycles `E_{2q}` at fixed `(K = 1 / r_mid^2, N = 2, D = π * r_mid, ρ_vol = 1)`
    (∀ (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid),
      let K := 1 / r_mid ^ 2
      let D := Real.pi * r_mid
      (∀ q : ℕ, 1 ≤ q →
        Fintype.card (EquatorialCycleCarrier q c r_mid hr) = 2 * q ∧
        Metric.diam (equatorialCycle q c r_mid hr).support = D ∧
        (∀ x : EquatorialCycleCarrier q c r_mid hr,
          (equatorialCycle q c r_mid hr).reference {x} =
            ENNReal.ofReal (1 / (2 * (q : ℝ)))) ∧
        (∀ h : ℝ, 0 < h → h < (Real.pi / 60) * r_mid →
          ¬ RoughCDs (equatorialCycle q c r_mid hr) h K 2) ∧
        (∀ h₀ : ℝ, 0 ≤ h₀ → h₀ < (Real.pi / 7200) * r_mid →
          ¬ RoughCD (equatorialCycle q c r_mid hr) h₀ K 2)) ∧
      (∀ h : ℕ → ℝ, (∀ᶠ q in atTop, 0 ≤ h q) → Tendsto h atTop (nhds 0) →
        ¬ (∀ᶠ q in atTop, RoughCD (equatorialCycle q c r_mid hr) (h q) K 2) ∧
        ¬ (∀ᶠ q in atTop, RoughCurv (equatorialCycle q c r_mid hr) (h q) K))) := by
  have hb4 := prop_broom_uniform_calibration (D := 8) (h := 48 / 25) (N := 2)
    (by norm_num) (by norm_num) 4 (by decide) ⟨by norm_num, by norm_num⟩
  have hb6 := prop_broom_uniform_calibration (D := 12) (h := 72 / 25) (N := 2)
    (by norm_num) (by norm_num) 6 (by decide) ⟨by norm_num, by norm_num⟩
  refine ⟨hb4, hb6, fun c {r_mid} hr ↦ ?_⟩
  have heq := prop_equatorial_fixedKND_separation c hr
  refine ⟨fun q hq ↦ ?_, heq.2.2.2.2.2.2⟩
  have hq_base := heq.1 q hq
  have hq_sep := heq.2.2.2.1 q hq
  exact ⟨hq_base.1, hq_base.2.2.1, hq_base.2.2.2.1, hq_sep.1, hq_sep.2.2⟩

/-! ### 5. Gate `L7` (v): Exact Rational & Radical Benchmark Suite (`benchmarks_v3.json`) -/

/-- **Regular Simplices `T_3..T_5` (`benchmarks_v3.json` L15–185)**:
exact vertex/facet counts (`4, 5, 6`), covering radii (`√(1/3), √(3/8), √(2/5)`), `D_V = 1`,
`D_{∂T_d}` (`2 / √3, 5 / √24, 1`), `M_deg = 8, 18, 32`, `γ(K_std) = γ(K_RW) = Γ_std^* = 4/3, 5/4,
6/5`, `λ₁ = 32/3, 45/2, 192/5`, and `M_deg * D_{∂T_d}² = 32/3, 75/4, 32`. -/
theorem check_regularSimplex_benchmarks_T3_T4_T5 :
    -- `T_3` (`d = 3`)
    (let T3 := regularSimplex 3 (by decide);
      Fintype.card T3.Vertex = 4 ∧
      Fintype.card T3.Facet = 4 ∧
      boundaryVoronoiRadius T3 (by decide) = Real.sqrt (1 / 3) ∧
      vertexBoundaryDiam T3 (by decide) = 1 ∧
      boundaryDiam T3 = 2 / Real.sqrt 3 ∧
      gammaStdSup T3 = 4 / 3 ∧
      spectralGapRW T3 = 4 / 3 ∧
      ∀ T : PullingTriangulation T3,
        maxConductanceDeg T3 T = 8 ∧
        spectralGapStd T3 T = 4 / 3 ∧
        graphSpectralGap T3 (routedConductance T3 T) T.baryWeight = 32 / 3 ∧
        maxConductanceDeg T3 T * (boundaryDiam T3) ^ 2 = 32 / 3) ∧
    -- `T_4` (`d = 4`)
    (let T4 := regularSimplex 4 (by decide);
      Fintype.card T4.Vertex = 5 ∧
      Fintype.card T4.Facet = 5 ∧
      boundaryVoronoiRadius T4 (by decide) = Real.sqrt (3 / 8) ∧
      vertexBoundaryDiam T4 (by decide) = 1 ∧
      boundaryDiam T4 = 5 / Real.sqrt 24 ∧
      gammaStdSup T4 = 5 / 4 ∧
      spectralGapRW T4 = 5 / 4 ∧
      ∀ T : PullingTriangulation T4,
        maxConductanceDeg T4 T = 18 ∧
        spectralGapStd T4 T = 5 / 4 ∧
        graphSpectralGap T4 (routedConductance T4 T) T.baryWeight = 45 / 2 ∧
        maxConductanceDeg T4 T * (boundaryDiam T4) ^ 2 = 75 / 4) ∧
    -- `T_5` (`d = 5`)
    (let T5 := regularSimplex 5 (by decide);
      Fintype.card T5.Vertex = 6 ∧
      Fintype.card T5.Facet = 6 ∧
      boundaryVoronoiRadius T5 (by decide) = Real.sqrt (2 / 5) ∧
      vertexBoundaryDiam T5 (by decide) = 1 ∧
      boundaryDiam T5 = 1 ∧
      gammaStdSup T5 = 6 / 5 ∧
      spectralGapRW T5 = 6 / 5 ∧
      ∀ T : PullingTriangulation T5,
        maxConductanceDeg T5 T = 32 ∧
        spectralGapStd T5 T = 6 / 5 ∧
        graphSpectralGap T5 (routedConductance T5 T) T.baryWeight = 192 / 5 ∧
        maxConductanceDeg T5 T * (boundaryDiam T5) ^ 2 = 32) := by
  have hd3_diam : boundaryDiam (regularSimplex 3 (by decide)) = 2 / Real.sqrt 3 := by
    rw [regularSimplex_boundaryDiam 3 (by decide)]
    push_cast
    have h12 : Real.sqrt (2 * (3 : ℝ) * ((3 : ℝ) - 1)) = 2 * Real.sqrt 3 := by
      rw [show (2 : ℝ) * 3 * (3 - 1) = 4 * 3 by norm_num,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) 3,
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    have hfrac : ((3 : ℝ) + 1) / Real.sqrt (2 * (3 : ℝ) * ((3 : ℝ) - 1)) = 2 / Real.sqrt 3 := by
      rw [h12]; have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs3]; ring
    rw [hfrac, max_eq_right]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), one_mul]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hd4_diam : boundaryDiam (regularSimplex 4 (by decide)) = 5 / Real.sqrt 24 := by
    rw [regularSimplex_boundaryDiam 4 (by decide)]
    push_cast
    rw [show (2 : ℝ) * 4 * (4 - 1) = 24 by norm_num, show (4 : ℝ) + 1 = 5 by norm_num]
    rw [max_eq_right]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), one_mul]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hd5_diam : boundaryDiam (regularSimplex 5 (by decide)) = 1 := by
    rw [regularSimplex_boundaryDiam 5 (by decide)]
    push_cast
    rw [show (2 : ℝ) * 5 * (5 - 1) = 40 by norm_num, show (5 : ℝ) + 1 = 6 by norm_num]
    rw [max_eq_left]
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hT0 := canonicalPullingTriangulation (regularSimplex 3 (by decide)) (by decide)
    have hrw : spectralGapRW (regularSimplex 3 (by decide)) = 4 / 3 := by
      rw [(regularSimplex_spectral_invariants 3 (by decide) hT0).2.2.2.2.2]; norm_num
    have hgs : gammaStdSup (regularSimplex 3 (by decide)) = 4 / 3 := by
      rw [(thm_realization_invariants_part3 3 (by decide)).1]; norm_num
    refine ⟨regularSimplex_card_vertex 3 (by decide),
      regularSimplex_card_facets 3 (by decide),
      by rw [regularSimplex_boundaryVoronoiRadius 3 (by decide)]; norm_num,
      (regularSimplex_vertexBoundaryDiam_and_stretch 3 (by decide)).1,
      hd3_diam, hgs, hrw, fun T ↦ ?_⟩
    have hs := regularSimplex_spectral_invariants 3 (by decide) T
    have hm : maxConductanceDeg (regularSimplex 3 (by decide)) T = 8 := by rw [hs.2.2.1]; norm_num
    have hg : spectralGapStd (regularSimplex 3 (by decide)) T = 4 / 3 := by
      rw [hs.2.2.2.2.1]; norm_num
    have hl : graphSpectralGap (regularSimplex 3 (by decide))
        (routedConductance (regularSimplex 3 (by decide)) T) T.baryWeight = 32 / 3 := by
      rw [hs.2.2.2.1]; norm_num
    have hc : maxConductanceDeg (regularSimplex 3 (by decide)) T *
        (boundaryDiam (regularSimplex 3 (by decide))) ^ 2 = 32 / 3 := by
      rw [hm, hd3_diam, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact ⟨hm, hg, hl, hc⟩
  · have hT0 := canonicalPullingTriangulation (regularSimplex 4 (by decide)) (by decide)
    have hrw : spectralGapRW (regularSimplex 4 (by decide)) = 5 / 4 := by
      rw [(regularSimplex_spectral_invariants 4 (by decide) hT0).2.2.2.2.2]; norm_num
    have hgs : gammaStdSup (regularSimplex 4 (by decide)) = 5 / 4 := by
      rw [(thm_realization_invariants_part3 4 (by decide)).1]; norm_num
    refine ⟨regularSimplex_card_vertex 4 (by decide),
      regularSimplex_card_facets 4 (by decide),
      by rw [regularSimplex_boundaryVoronoiRadius 4 (by decide)]; norm_num,
      (regularSimplex_vertexBoundaryDiam_and_stretch 4 (by decide)).1,
      hd4_diam, hgs, hrw, fun T ↦ ?_⟩
    have hs := regularSimplex_spectral_invariants 4 (by decide) T
    have hm : maxConductanceDeg (regularSimplex 4 (by decide)) T = 18 := by rw [hs.2.2.1]; norm_num
    have hg : spectralGapStd (regularSimplex 4 (by decide)) T = 5 / 4 := by
      rw [hs.2.2.2.2.1]; norm_num
    have hl : graphSpectralGap (regularSimplex 4 (by decide))
        (routedConductance (regularSimplex 4 (by decide)) T) T.baryWeight = 45 / 2 := by
      rw [hs.2.2.2.1]; norm_num
    have hc : maxConductanceDeg (regularSimplex 4 (by decide)) T *
        (boundaryDiam (regularSimplex 4 (by decide))) ^ 2 = 75 / 4 := by
      rw [hm, hd4_diam, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact ⟨hm, hg, hl, hc⟩
  · have hT0 := canonicalPullingTriangulation (regularSimplex 5 (by decide)) (by decide)
    have hrw : spectralGapRW (regularSimplex 5 (by decide)) = 6 / 5 := by
      rw [(regularSimplex_spectral_invariants 5 (by decide) hT0).2.2.2.2.2]; norm_num
    have hgs : gammaStdSup (regularSimplex 5 (by decide)) = 6 / 5 := by
      rw [(thm_realization_invariants_part3 5 (by decide)).1]; norm_num
    refine ⟨regularSimplex_card_vertex 5 (by decide),
      regularSimplex_card_facets 5 (by decide),
      by rw [regularSimplex_boundaryVoronoiRadius 5 (by decide)]; norm_num,
      (regularSimplex_vertexBoundaryDiam_and_stretch 5 (by decide)).1,
      hd5_diam, hgs, hrw, fun T ↦ ?_⟩
    have hs := regularSimplex_spectral_invariants 5 (by decide) T
    have hm : maxConductanceDeg (regularSimplex 5 (by decide)) T = 32 := by rw [hs.2.2.1]; norm_num
    have hg : spectralGapStd (regularSimplex 5 (by decide)) T = 6 / 5 := by
      rw [hs.2.2.2.2.1]; norm_num
    have hl : graphSpectralGap (regularSimplex 5 (by decide))
        (routedConductance (regularSimplex 5 (by decide)) T) T.baryWeight = 192 / 5 := by
      rw [hs.2.2.2.1]; norm_num
    have hc : maxConductanceDeg (regularSimplex 5 (by decide)) T *
        (boundaryDiam (regularSimplex 5 (by decide))) ^ 2 = 32 := by
      rw [hm, hd5_diam]; norm_num
    exact ⟨hm, hg, hl, hc⟩

/-- **Cross-Polytopes `β_3..β_4` (`benchmarks_v3.json` L186–301)**:
exact vertex/facet counts (`6/8` and `8/16`), `combDiam = 2`, `R = √(2/3)` and `√3 / 2`,
`D_V = D_∂ = √6` and `4 / √3`, `M_deg = λ₁ = 4, 9`, `C_spec = M_deg * D_∂² = 24, 48`,
`γ(K_std) = γ(K_RW) = Γ_std^* = 1`, and realization bounds `π² / 4 ≤ C_spec^*(β_3) ≤ 24`,
`π² / 5 ≤ C_spec^*(β_4) ≤ 48`. -/
theorem check_crossPolytope_benchmarks_beta3_beta4 :
    -- `β_3` (`d = 3`)
    (let B3 := crossPolytope 3 (by decide);
      Fintype.card B3.Vertex = 6 ∧
      Fintype.card B3.Facet = 8 ∧
      B3.combDiam = 2 ∧
      boundaryVoronoiRadius B3 (by decide) = Real.sqrt (2 / 3) ∧
      vertexBoundaryDiam B3 (by decide) = Real.sqrt 6 ∧
      boundaryDiam B3 = Real.sqrt 6 ∧
      gammaStdSup B3 = 1 ∧
      Real.pi ^ 2 / 4 ≤ cSpecInf B3 ∧ cSpecInf B3 ≤ 24 ∧
      spectralGapRW B3 = 1 ∧
      ∀ T : PullingTriangulation B3,
        maxConductanceDeg B3 T = 4 ∧
        graphSpectralGap B3 (routedConductance B3 T) T.baryWeight = 4 ∧
        spectralGapStd B3 T = 1 ∧
        maxConductanceDeg B3 T * (boundaryDiam B3) ^ 2 = 24) ∧
    -- `β_4` (`d = 4`)
    (let B4 := crossPolytope 4 (by decide);
      Fintype.card B4.Vertex = 8 ∧
      Fintype.card B4.Facet = 16 ∧
      B4.combDiam = 2 ∧
      boundaryVoronoiRadius B4 (by decide) = Real.sqrt 3 / 2 ∧
      vertexBoundaryDiam B4 (by decide) = 4 / Real.sqrt 3 ∧
      boundaryDiam B4 = 4 / Real.sqrt 3 ∧
      gammaStdSup B4 = 1 ∧
      Real.pi ^ 2 / 5 ≤ cSpecInf B4 ∧ cSpecInf B4 ≤ 48 ∧
      spectralGapRW B4 = 1 ∧
      ∀ T : PullingTriangulation B4,
        maxConductanceDeg B4 T = 9 ∧
        graphSpectralGap B4 (routedConductance B4 T) T.baryWeight = 9 ∧
        spectralGapStd B4 T = 1 ∧
        maxConductanceDeg B4 T * (boundaryDiam B4) ^ 2 = 48) := by
  have hd3_sqrt : 2 * Real.sqrt ((3 : ℝ) / ((3 : ℝ) - 1)) = Real.sqrt 6 := by
    rw [show (3 : ℝ) / (3 - 1) = 3 / 2 by norm_num]
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg 6)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hd4_sqrt : 2 * Real.sqrt ((4 : ℝ) / ((4 : ℝ) - 1)) = 4 / Real.sqrt 3 := by
    rw [show (4 : ℝ) / (4 - 1) = 4 / 3 by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4) 3,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    ring
  have hr4_sqrt : Real.sqrt (((4 : ℝ) - 1) / (4 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show ((4 : ℝ) - 1) / 4 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3) 4,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  refine ⟨?_, ?_⟩
  · have hT0 := canonicalPullingTriangulation (crossPolytope 3 (by decide)) (by decide)
    have hr3 := thm_realization_invariants_part2 3 (by decide)
    have hcs_lb : Real.pi ^ 2 / 4 ≤ cSpecInf (crossPolytope 3 (by decide)) := by
      have h1 := hr3.2.1; norm_num at h1; exact h1
    have hcs_ub : cSpecInf (crossPolytope 3 (by decide)) ≤ 24 := by
      have h1 := hr3.2.2; norm_num at h1; exact h1
    refine ⟨crossPolytope_card_vertex 3 (by decide),
      crossPolytope_card_facets 3 (by decide),
      crossPolytope_combDiam 3 (by decide),
      by rw [crossPolytope_boundaryVoronoiRadius 3 (by decide)]; norm_num,
      (crossPolytope_vertexBoundaryDiam_and_stretch 3 (by decide)).1.trans hd3_sqrt,
      (crossPolytope_boundaryDiam 3 (by decide)).trans hd3_sqrt,
      hr3.1, hcs_lb, hcs_ub,
      (crossPolytope_spectral_invariants 3 (by decide) hT0).2.2.2.2.2, fun T ↦ ?_⟩
    have hs := crossPolytope_spectral_invariants 3 (by decide) T
    have hm : maxConductanceDeg (crossPolytope 3 (by decide)) T = 4 := by rw [hs.2.2.1]; norm_num
    have hl : graphSpectralGap (crossPolytope 3 (by decide))
        (routedConductance (crossPolytope 3 (by decide)) T) T.baryWeight = 4 := by
      rw [hs.2.2.2.1]; norm_num
    have hc : maxConductanceDeg (crossPolytope 3 (by decide)) T *
        (boundaryDiam (crossPolytope 3 (by decide))) ^ 2 = 24 := by
      rw [hm, (crossPolytope_boundaryDiam 3 (by decide)).trans hd3_sqrt,
        Real.sq_sqrt (by norm_num)]; norm_num
    exact ⟨hm, hl, hs.2.2.2.2.1, hc⟩
  · have hT0 := canonicalPullingTriangulation (crossPolytope 4 (by decide)) (by decide)
    have hr4 := thm_realization_invariants_part2 4 (by decide)
    have hcs_lb : Real.pi ^ 2 / 5 ≤ cSpecInf (crossPolytope 4 (by decide)) := by
      have h1 := hr4.2.1; norm_num at h1; exact h1
    have hcs_ub : cSpecInf (crossPolytope 4 (by decide)) ≤ 48 := by
      have h1 := hr4.2.2; norm_num at h1; exact h1
    refine ⟨crossPolytope_card_vertex 4 (by decide),
      crossPolytope_card_facets 4 (by decide),
      crossPolytope_combDiam 4 (by decide),
      (crossPolytope_boundaryVoronoiRadius 4 (by decide)).trans hr4_sqrt,
      (crossPolytope_vertexBoundaryDiam_and_stretch 4 (by decide)).1.trans hd4_sqrt,
      (crossPolytope_boundaryDiam 4 (by decide)).trans hd4_sqrt,
      hr4.1, hcs_lb, hcs_ub,
      (crossPolytope_spectral_invariants 4 (by decide) hT0).2.2.2.2.2, fun T ↦ ?_⟩
    have hs := crossPolytope_spectral_invariants 4 (by decide) T
    have hm : maxConductanceDeg (crossPolytope 4 (by decide)) T = 9 := by rw [hs.2.2.1]; norm_num
    have hl : graphSpectralGap (crossPolytope 4 (by decide))
        (routedConductance (crossPolytope 4 (by decide)) T) T.baryWeight = 9 := by
      rw [hs.2.2.2.1]; norm_num
    have hc : maxConductanceDeg (crossPolytope 4 (by decide)) T *
        (boundaryDiam (crossPolytope 4 (by decide))) ^ 2 = 48 := by
      rw [hm, (crossPolytope_boundaryDiam 4 (by decide)).trans hd4_sqrt, div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    exact ⟨hm, hl, hs.2.2.2.2.1, hc⟩

/-- **Hypercubes `Q_3..Q_4` (`benchmarks_v3.json` L303–421)**:
exact Kuhn `Aut(Q_d)`-averaged quantities `M_deg = 16, 60`, `λ₁ = 32/3, 30`,
`C_spec = M_deg * D_∂² = 80, 360`, `γ(K_std) = γ(K_RW) = Γ_std^{sym} = 2/3, 1/2`, gap-loss ratios
`640 / (3 π²)` and `900 / π²`, Cheeger cut factors `3 π² / 640` and `π² / 900`, and continuum
spectral-gap sandwich `(8 / 9 + π⁻²)⁻¹ ≤ λ₁(∂Q_d) ≤ 12 (d - 1) / (d + 2) < 12`. -/
theorem check_hypercube_benchmarks_Q3_Q4 :
    -- `Q_3` (`d = 3`)
    (let Q3 := unitHypercube 3 (by decide)
      let T3 := kuhnPullingTriangulation 3 (by decide)
      let c3 := orbitAvgConductance Q3 T3
      let m3 := orbitAvgBaryWeight Q3 T3
      let lb3 := Real.pi ^ 2 / 20
      Fintype.card Q3.Facet = 6 ∧
      (boundaryArea Q3).toReal = 6 ∧
      boundaryDiam Q3 = Real.sqrt 5 ∧
      (8 / 9 + Real.pi⁻¹ ^ 2)⁻¹ ≤ continuumSpectralGap Q3 ∧
      continuumSpectralGap Q3 ≤ 24 / 5 ∧
      (∀ v : Q3.Vertex, m3 v = 1 / 8) ∧
      (∀ u v : Q3.Vertex, c3 u v = if Q3.oneSkeleton.Adj u v then 2 / 3 else 0) ∧
      maxConductanceDegOf Q3 c3 m3 = 16 ∧
      graphSpectralGap Q3 c3 m3 = 32 / 3 ∧
      maxConductanceDegOf Q3 c3 m3 * (boundaryDiam Q3) ^ 2 = 80 ∧
      spectralGapStdOf Q3 c3 m3 = 2 / 3 ∧
      spectralGapRW Q3 = 2 / 3 ∧
      gammaStdSym 3 (by decide) = 2 / 3 ∧
      graphSpectralGap Q3 c3 m3 / lb3 = 640 / (3 * Real.pi ^ 2) ∧
      (∀ S : Finset Q3.Vertex, 0 < S.card → S.card ≤ 4 →
        (3 * Real.pi ^ 2 / 640) * (S.card : ℝ) ≤ (edgeBoundaryCard Q3 S : ℝ))) ∧
    -- `Q_4` (`d = 4`)
    (let Q4 := unitHypercube 4 (by decide)
      let T4 := kuhnPullingTriangulation 4 (by decide)
      let c4 := orbitAvgConductance Q4 T4
      let m4 := orbitAvgBaryWeight Q4 T4
      let lb4 := Real.pi ^ 2 / 30
      Fintype.card Q4.Facet = 8 ∧
      (boundaryArea Q4).toReal = 8 ∧
      boundaryDiam Q4 = Real.sqrt 6 ∧
      (8 / 9 + Real.pi⁻¹ ^ 2)⁻¹ ≤ continuumSpectralGap Q4 ∧
      continuumSpectralGap Q4 ≤ 6 ∧
      (∀ v : Q4.Vertex, m4 v = 1 / 16) ∧
      (∀ u v : Q4.Vertex, c4 u v = if Q4.oneSkeleton.Adj u v then 15 / 16 else 0) ∧
      maxConductanceDegOf Q4 c4 m4 = 60 ∧
      graphSpectralGap Q4 c4 m4 = 30 ∧
      maxConductanceDegOf Q4 c4 m4 * (boundaryDiam Q4) ^ 2 = 360 ∧
      spectralGapStdOf Q4 c4 m4 = 1 / 2 ∧
      spectralGapRW Q4 = 1 / 2 ∧
      gammaStdSym 4 (by decide) = 1 / 2 ∧
      graphSpectralGap Q4 c4 m4 / lb4 = 900 / Real.pi ^ 2 ∧
      (∀ S : Finset Q4.Vertex, 0 < S.card → S.card ≤ 8 →
        (Real.pi ^ 2 / 900) * (S.card : ℝ) ≤ (edgeBoundaryCard Q4 S : ℝ))) := by
  have hp3 := prop_hypercube_d5_loss 3 (by decide)
  have hp4 := prop_hypercube_d5_loss 4 (by decide)
  have hr3 := thm_realization_invariants_part3 3 (by decide)
  have hr4 := thm_realization_invariants_part3 4 (by decide)
  refine ⟨?_, ?_⟩
  · have harea3 : (boundaryArea (unitHypercube 3 (by decide))).toReal = 6 := by
      rw [(unitHypercube_boundaryArea 3 (by decide)).2]; norm_num
    have hdiam3 : boundaryDiam (unitHypercube 3 (by decide)) = Real.sqrt 5 := by
      rw [hp3.2.2.2.2.2.2.2.1]; norm_num
    have hcont_ub3 : continuumSpectralGap (unitHypercube 3 (by decide)) ≤ 24 / 5 := by
      refine hp3.1.2.1.trans_eq (by norm_num)
    have hm3_eq : ∀ v, orbitAvgBaryWeight (unitHypercube 3 (by decide))
        (kuhnPullingTriangulation 3 (by decide)) v = 1 / 8 := fun v ↦ by
      rw [hp3.2.1 v]; norm_num
    have hc3_eq : ∀ u v, orbitAvgConductance (unitHypercube 3 (by decide))
        (kuhnPullingTriangulation 3 (by decide)) u v =
        if (unitHypercube 3 (by decide)).oneSkeleton.Adj u v then 2 / 3 else 0 := fun u v ↦ by
      rw [orbitAvgConductance_kuhn 3 (by decide) u v]; congr 1; norm_num
    have hM3 : maxConductanceDegOf (unitHypercube 3 (by decide))
        (orbitAvgConductance (unitHypercube 3 (by decide))
          (kuhnPullingTriangulation 3 (by decide)))
        (orbitAvgBaryWeight (unitHypercube 3 (by decide))
          (kuhnPullingTriangulation 3 (by decide))) = 16 :=
      hp3.2.2.2.1.trans v3_hypercube_mdeg_d3
    have hlam3 : graphSpectralGap (unitHypercube 3 (by decide))
        (orbitAvgConductance (unitHypercube 3 (by decide))
          (kuhnPullingTriangulation 3 (by decide)))
        (orbitAvgBaryWeight (unitHypercube 3 (by decide))
          (kuhnPullingTriangulation 3 (by decide))) = 32 / 3 :=
      hp3.2.2.2.2.1.trans hypercube_kuhn_gap_d3
    have hcs3 : maxConductanceDegOf (unitHypercube 3 (by decide))
        (orbitAvgConductance (unitHypercube 3 (by decide))
          (kuhnPullingTriangulation 3 (by decide)))
        (orbitAvgBaryWeight (unitHypercube 3 (by decide))
          (kuhnPullingTriangulation 3 (by decide))) *
        (boundaryDiam (unitHypercube 3 (by decide))) ^ 2 = 80 := by
      rw [hM3, hdiam3, Real.sq_sqrt (by norm_num)]; norm_num
    have hrat3 : graphSpectralGap (unitHypercube 3 (by decide))
        (orbitAvgConductance (unitHypercube 3 (by decide))
          (kuhnPullingTriangulation 3 (by decide)))
        (orbitAvgBaryWeight (unitHypercube 3 (by decide))
          (kuhnPullingTriangulation 3 (by decide))) / (Real.pi ^ 2 / 20) =
        640 / (3 * Real.pi ^ 2) := by
      rw [hlam3]; have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
      field_simp [hpi]; ring
    have hcut3 : ∀ S : Finset (unitHypercube 3 (by decide)).Vertex,
        0 < S.card → S.card ≤ 4 →
        (3 * Real.pi ^ 2 / 640) * (S.card : ℝ) ≤
          (edgeBoundaryCard (unitHypercube 3 (by decide)) S : ℝ) := by
      intro S hpos hle
      have h1 := (hp3.2.2.2.2.2.2.2.2.1 S hpos (by simpa using hle)).1
      refine le_trans (le_of_eq ?_) h1
      ring
    exact ⟨unitHypercube_card_facets 3 (by decide), harea3, hdiam3, hp3.1.1, hcont_ub3,
      hm3_eq, hc3_eq, hM3, hlam3, hcs3,
      hp3.2.2.2.2.2.1.trans (by norm_num),
      hp3.2.2.2.2.2.2.1.trans (by norm_num),
      hr3.2.2.2.2.2.1.trans (by norm_num),
      hrat3, hcut3⟩
  · have harea4 : (boundaryArea (unitHypercube 4 (by decide))).toReal = 8 := by
      rw [(unitHypercube_boundaryArea 4 (by decide)).2]; norm_num
    have hdiam4 : boundaryDiam (unitHypercube 4 (by decide)) = Real.sqrt 6 := by
      rw [hp4.2.2.2.2.2.2.2.1]; norm_num
    have hcont_ub4 : continuumSpectralGap (unitHypercube 4 (by decide)) ≤ 6 :=
      hp4.1.2.1.trans_eq (by norm_num)
    have hm4_eq : ∀ v, orbitAvgBaryWeight (unitHypercube 4 (by decide))
        (kuhnPullingTriangulation 4 (by decide)) v = 1 / 16 := fun v ↦ by
      rw [hp4.2.1 v]; norm_num
    have hc4_eq : ∀ u v, orbitAvgConductance (unitHypercube 4 (by decide))
        (kuhnPullingTriangulation 4 (by decide)) u v =
        if (unitHypercube 4 (by decide)).oneSkeleton.Adj u v then 15 / 16 else 0 := fun u v ↦ by
      rw [orbitAvgConductance_kuhn 4 (by decide) u v]; congr 1; norm_num
    have hM4 : maxConductanceDegOf (unitHypercube 4 (by decide))
        (orbitAvgConductance (unitHypercube 4 (by decide))
          (kuhnPullingTriangulation 4 (by decide)))
        (orbitAvgBaryWeight (unitHypercube 4 (by decide))
          (kuhnPullingTriangulation 4 (by decide))) = 60 :=
      hp4.2.2.2.1.trans v3_hypercube_mdeg_d4
    have hlam4 : graphSpectralGap (unitHypercube 4 (by decide))
        (orbitAvgConductance (unitHypercube 4 (by decide))
          (kuhnPullingTriangulation 4 (by decide)))
        (orbitAvgBaryWeight (unitHypercube 4 (by decide))
          (kuhnPullingTriangulation 4 (by decide))) = 30 :=
      hp4.2.2.2.2.1.trans hypercube_kuhn_gap_d4
    have hcs4 : maxConductanceDegOf (unitHypercube 4 (by decide))
        (orbitAvgConductance (unitHypercube 4 (by decide))
          (kuhnPullingTriangulation 4 (by decide)))
        (orbitAvgBaryWeight (unitHypercube 4 (by decide))
          (kuhnPullingTriangulation 4 (by decide))) *
        (boundaryDiam (unitHypercube 4 (by decide))) ^ 2 = 360 := by
      rw [hM4, hdiam4, Real.sq_sqrt (by norm_num)]; norm_num
    have hrat4 : graphSpectralGap (unitHypercube 4 (by decide))
        (orbitAvgConductance (unitHypercube 4 (by decide))
          (kuhnPullingTriangulation 4 (by decide)))
        (orbitAvgBaryWeight (unitHypercube 4 (by decide))
          (kuhnPullingTriangulation 4 (by decide))) / (Real.pi ^ 2 / 30) =
        900 / Real.pi ^ 2 := by
      rw [hlam4]; have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
      field_simp [hpi]; ring
    have hcut4 : ∀ S : Finset (unitHypercube 4 (by decide)).Vertex,
        0 < S.card → S.card ≤ 8 →
        (Real.pi ^ 2 / 900) * (S.card : ℝ) ≤
          (edgeBoundaryCard (unitHypercube 4 (by decide)) S : ℝ) := by
      intro S hpos hle
      have h1 := (hp4.2.2.2.2.2.2.2.2.1 S hpos (by simpa using hle)).1
      refine le_trans (le_of_eq ?_) h1
      ring
    exact ⟨unitHypercube_card_facets 4 (by decide), harea4, hdiam4, hp4.1.1, hcont_ub4,
      hm4_eq, hc4_eq, hM4, hlam4, hcs4,
      hp4.2.2.2.2.2.1.trans (by norm_num),
      hp4.2.2.2.2.2.2.1.trans (by norm_num),
      hr4.2.2.2.2.2.1.trans (by norm_num),
      hrat4, hcut4⟩

/-- **Canonical Bipyramids `B_q` (`q = 4, 6, 10, 20, 50`, `benchmarks_v3.json` L1875–2046)**:
exact vertex/edge/facet/degree counts (`6/12/8/4`, `8/18/12/6`, `12/30/20/10`, `22/60/40/20`,
`52/150/100/50`), `HasEdgeSegmentTangency`, exact radical `R_can` and `γ(K_RW)` formulas (`√2, 1`
at `q = 4`; `2, 3/4` at `q = 6`; `√5 + 1, (7 - √5)/8` at `q = 10`; closed-form trig/radicals at
`q = 20, 50`), and `P_1` spectral-gap sandwiches (`[1/2, 2]` at `q = 4`, `[1/4, 6/5]` at `q = 6`,
and `Θ(q⁻²)` across all five benchmarks). -/
theorem check_bipyramid_benchmarks_q4_6_10_20_50 :
    -- `B_4` (`q = 4`)
    (let B4 := canonicalBipyramid 4 (by decide)
      let C4 := canonicalBipyramid_midsphere 4 (by decide)
      let T4 := canonicalPullingTriangulation B4 (by decide)
      Fintype.card B4.Vertex = 6 ∧ B4.oneSkeleton.edgeFinset.card = 12 ∧
      Fintype.card B4.Facet = 8 ∧ B4.oneSkeleton.maxDegree = 4 ∧
      C4.HasEdgeSegmentTangency ∧ C4.canCircumradius = Real.sqrt 2 ∧
      spectralGapRW B4 = 1 ∧
      1 / 2 ≤ p1SpectralGap T4.toIntrinsicDeltaComplex ∧
      p1SpectralGap T4.toIntrinsicDeltaComplex ≤ 2) ∧
    -- `B_6` (`q = 6`)
    (let B6 := canonicalBipyramid 6 (by decide)
      let C6 := canonicalBipyramid_midsphere 6 (by decide)
      let T6 := canonicalPullingTriangulation B6 (by decide)
      Fintype.card B6.Vertex = 8 ∧ B6.oneSkeleton.edgeFinset.card = 18 ∧
      Fintype.card B6.Facet = 12 ∧ B6.oneSkeleton.maxDegree = 6 ∧
      C6.HasEdgeSegmentTangency ∧ C6.canCircumradius = 2 ∧
      spectralGapRW B6 = 3 / 4 ∧
      1 / 4 ≤ p1SpectralGap T6.toIntrinsicDeltaComplex ∧
      p1SpectralGap T6.toIntrinsicDeltaComplex ≤ 6 / 5) ∧
    -- `B_{10}` (`q = 10`)
    (let B10 := canonicalBipyramid 10 (by decide)
      let C10 := canonicalBipyramid_midsphere 10 (by decide)
      let T10 := canonicalPullingTriangulation B10 (by decide)
      Fintype.card B10.Vertex = 12 ∧ B10.oneSkeleton.edgeFinset.card = 30 ∧
      Fintype.card B10.Facet = 20 ∧ B10.oneSkeleton.maxDegree = 10 ∧
      C10.HasEdgeSegmentTangency ∧ C10.canCircumradius = Real.sqrt 5 + 1 ∧
      spectralGapRW B10 = (7 - Real.sqrt 5) / 8 ∧
      (3 - Real.sqrt 5) / 8 ≤ p1SpectralGap T10.toIntrinsicDeltaComplex ∧
      p1SpectralGap T10.toIntrinsicDeltaComplex ≤ 6 * (3 - Real.sqrt 5) / (11 - Real.sqrt 5)) ∧
    -- `B_{20}` (`q = 20`)
    (let B20 := canonicalBipyramid 20 (by decide)
      let C20 := canonicalBipyramid_midsphere 20 (by decide)
      let T20 := canonicalPullingTriangulation B20 (by decide)
      Fintype.card B20.Vertex = 22 ∧ B20.oneSkeleton.edgeFinset.card = 60 ∧
      Fintype.card B20.Facet = 40 ∧ B20.oneSkeleton.maxDegree = 20 ∧
      C20.HasEdgeSegmentTangency ∧ C20.canCircumradius = (Real.sin (Real.pi / 20))⁻¹ ∧
      spectralGapRW B20 = 1 - (1 / 2) * Real.sqrt ((5 + Real.sqrt 5) / 8) ∧
      1 / 2 < spectralGapRW B20 ∧
      Real.sin (Real.pi / 20) ^ 2 ≤ p1SpectralGap T20.toIntrinsicDeltaComplex ∧
      p1SpectralGap T20.toIntrinsicDeltaComplex ≤
        6 * Real.sin (Real.pi / 20) ^ 2 / (1 + Real.sin (Real.pi / 20) ^ 2)) ∧
    -- `B_{50}` (`q = 50`)
    (let B50 := canonicalBipyramid 50 (by decide)
      let C50 := canonicalBipyramid_midsphere 50 (by decide)
      let T50 := canonicalPullingTriangulation B50 (by decide)
      Fintype.card B50.Vertex = 52 ∧ B50.oneSkeleton.edgeFinset.card = 150 ∧
      Fintype.card B50.Facet = 100 ∧ B50.oneSkeleton.maxDegree = 50 ∧
      C50.HasEdgeSegmentTangency ∧ C50.canCircumradius = (Real.sin (Real.pi / 50))⁻¹ ∧
      spectralGapRW B50 = 1 - (1 / 2) * Real.cos (Real.pi / 25) ∧
      1 / 2 < spectralGapRW B50 ∧
      Real.sin (Real.pi / 50) ^ 2 ≤ p1SpectralGap T50.toIntrinsicDeltaComplex ∧
      p1SpectralGap T50.toIntrinsicDeltaComplex ≤
        6 * Real.sin (Real.pi / 50) ^ 2 / (1 + Real.sin (Real.pi / 50) ^ 2)) := by
  have htrig := canI1_trig_identities
  have hcos_pi5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := htrig.2.2.2.2.2.1
  have hcos_pi10 : Real.cos (Real.pi / 10) = Real.sqrt ((5 + Real.sqrt 5) / 8) :=
    htrig.2.2.2.2.2.2.1
  have hsin_pi10 : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := htrig.2.2.2.2.2.2.2.1
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_gt1 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `q = 4`:
    have hc := canonicalBipyramid_combinatorics 4 (by decide)
    have hm := canonicalBipyramid_midsphere_props 4 (by decide)
    have hs := canonicalBipyramid_spectrum 4 (by decide)
    have hp := canonicalBipyramid_p1_gap_theta 4 (by decide)
    have hR : (canonicalBipyramid_midsphere 4 (by decide)).canCircumradius = Real.sqrt 2 := by
      rw [hm.2.2.2.2.2, bipyramidZq]
      rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.sin_pi_div_four]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hs2]
      exact (Real.sq_sqrt zero_le_two).symm
    have hrw : spectralGapRW (canonicalBipyramid 4 (by decide)) = 1 := by
      rw [hs.2.2.2.2.1, show 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
        Real.cos_pi_div_two]; norm_num
    have hsin_sq4 : Real.sin (Real.pi / ((4 : ℕ) : ℝ)) ^ 2 = 1 / 2 := by
      rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.sin_pi_div_four, div_pow,
        Real.sq_sqrt zero_le_two]; norm_num
    have hlb := hp.1 (canonicalPullingTriangulation
      (canonicalBipyramid 4 (by decide)) (by decide)).toIntrinsicDeltaComplex
    have hub := hp.2
    rw [hsin_sq4] at hlb hub
    norm_num at hub
    exact ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2, hm.1, hR, hrw, hlb, hub⟩
  · -- `q = 6`:
    have hc := canonicalBipyramid_combinatorics 6 (by decide)
    have hm := canonicalBipyramid_midsphere_props 6 (by decide)
    have hs := canonicalBipyramid_spectrum 6 (by decide)
    have hp := canonicalBipyramid_p1_gap_theta 6 (by decide)
    have hR : (canonicalBipyramid_midsphere 6 (by decide)).canCircumradius = 2 := by
      rw [hm.2.2.2.2.2, bipyramidZq, show ((6 : ℕ) : ℝ) = 6 by norm_num, Real.sin_pi_div_six]
      norm_num
    have hrw : spectralGapRW (canonicalBipyramid 6 (by decide)) = 3 / 4 := by
      rw [hs.2.2.2.2.1, show 2 * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring,
        Real.cos_pi_div_three]; norm_num
    have hsin_sq6 : Real.sin (Real.pi / ((6 : ℕ) : ℝ)) ^ 2 = 1 / 4 := by
      rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, Real.sin_pi_div_six]; norm_num
    have hlb := hp.1 (canonicalPullingTriangulation
      (canonicalBipyramid 6 (by decide)) (by decide)).toIntrinsicDeltaComplex
    have hub := hp.2
    rw [hsin_sq6] at hlb hub
    norm_num at hub
    exact ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2, hm.1, hR, hrw, hlb, hub⟩
  · -- `q = 10`:
    have hc := canonicalBipyramid_combinatorics 10 (by decide)
    have hm := canonicalBipyramid_midsphere_props 10 (by decide)
    have hs := canonicalBipyramid_spectrum 10 (by decide)
    have hp := canonicalBipyramid_p1_gap_theta 10 (by decide)
    have hR : (canonicalBipyramid_midsphere 10 (by decide)).canCircumradius =
        Real.sqrt 5 + 1 := by
      rw [hm.2.2.2.2.2, bipyramidZq, show ((10 : ℕ) : ℝ) = 10 by norm_num, hsin_pi10]
      have hne : Real.sqrt 5 - 1 ≠ 0 := sub_ne_zero.mpr hsq5_gt1.ne'
      apply mul_left_cancel₀ hne
      calc (Real.sqrt 5 - 1) * ((Real.sqrt 5 - 1) / 4)⁻¹ = 4 := by field_simp [hne]
        _ = Real.sqrt 5 ^ 2 - 1 := by rw [hsq5_sq]; norm_num
        _ = (Real.sqrt 5 - 1) * (Real.sqrt 5 + 1) := by ring
    have hrw : spectralGapRW (canonicalBipyramid 10 (by decide)) = (7 - Real.sqrt 5) / 8 := by
      rw [hs.2.2.2.2.1, show 2 * Real.pi / ((10 : ℕ) : ℝ) = Real.pi / 5 by push_cast; ring,
        hcos_pi5]; ring
    have hsin_sq10 : Real.sin (Real.pi / ((10 : ℕ) : ℝ)) ^ 2 = (3 - Real.sqrt 5) / 8 := by
      rw [show ((10 : ℕ) : ℝ) = 10 by norm_num, hsin_pi10]
      calc ((Real.sqrt 5 - 1) / 4) ^ 2
          = (Real.sqrt 5 ^ 2 - 2 * Real.sqrt 5 + 1) / 16 := by ring
        _ = (3 - Real.sqrt 5) / 8 := by rw [hsq5_sq]; ring
    have hlb := hp.1 (canonicalPullingTriangulation
      (canonicalBipyramid 10 (by decide)) (by decide)).toIntrinsicDeltaComplex
    have hub := hp.2
    rw [hsin_sq10] at hlb hub
    have hub' : 6 * ((3 - Real.sqrt 5) / 8) / (1 + (3 - Real.sqrt 5) / 8) =
        6 * (3 - Real.sqrt 5) / (11 - Real.sqrt 5) := by
      have h11 : 11 - Real.sqrt 5 ≠ 0 := by
        have hlt3 : Real.sqrt 5 < 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith only [hlt3]
      have h1_eq : 1 + (3 - Real.sqrt 5) / 8 = (11 - Real.sqrt 5) / 8 := by ring
      rw [h1_eq]; field_simp [h11]
    rw [hub'] at hub
    exact ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2, hm.1, hR, hrw, hlb, hub⟩
  · -- `q = 20`:
    have hc := canonicalBipyramid_combinatorics 20 (by decide)
    have hm := canonicalBipyramid_midsphere_props 20 (by decide)
    have hs := canonicalBipyramid_spectrum 20 (by decide)
    have hp := canonicalBipyramid_p1_gap_theta 20 (by decide)
    have hR : (canonicalBipyramid_midsphere 20 (by decide)).canCircumradius =
        (Real.sin (Real.pi / 20))⁻¹ := by
      rw [hm.2.2.2.2.2, bipyramidZq, show ((20 : ℕ) : ℝ) = 20 by norm_num]
    have hrw : spectralGapRW (canonicalBipyramid 20 (by decide)) =
        1 - (1 / 2) * Real.sqrt ((5 + Real.sqrt 5) / 8) := by
      rw [hs.2.2.2.2.1, show 2 * Real.pi / ((20 : ℕ) : ℝ) = Real.pi / 10 by push_cast; ring,
        hcos_pi10]
    have hlb := hp.1 (canonicalPullingTriangulation
      (canonicalBipyramid 20 (by decide)) (by decide)).toIntrinsicDeltaComplex
    have hub := hp.2
    rw [show ((20 : ℕ) : ℝ) = 20 by norm_num] at hlb hub
    exact ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2, hm.1, hR, hrw, hs.2.2.2.2.2, hlb, hub⟩
  · -- `q = 50`:
    have hc := canonicalBipyramid_combinatorics 50 (by decide)
    have hm := canonicalBipyramid_midsphere_props 50 (by decide)
    have hs := canonicalBipyramid_spectrum 50 (by decide)
    have hp := canonicalBipyramid_p1_gap_theta 50 (by decide)
    have hR : (canonicalBipyramid_midsphere 50 (by decide)).canCircumradius =
        (Real.sin (Real.pi / 50))⁻¹ := by
      rw [hm.2.2.2.2.2, bipyramidZq, show ((50 : ℕ) : ℝ) = 50 by norm_num]
    have hrw : spectralGapRW (canonicalBipyramid 50 (by decide)) =
        1 - (1 / 2) * Real.cos (Real.pi / 25) := by
      rw [hs.2.2.2.2.1, show 2 * Real.pi / ((50 : ℕ) : ℝ) = Real.pi / 25 by push_cast; ring]
    have hlb := hp.1 (canonicalPullingTriangulation
      (canonicalBipyramid 50 (by decide)) (by decide)).toIntrinsicDeltaComplex
    have hub := hp.2
    rw [show ((50 : ℕ) : ℝ) = 50 by norm_num] at hlb hub
    exact ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2, hm.1, hR, hrw, hs.2.2.2.2.2, hlb, hub⟩

/-- **Stacked Antiprisms `A_4, A_{64}` & Trigonometric `4`-Polytope `P_trig(6)`
(`benchmarks_v3.json` L968–1025, L2047–2088)**:
- `A_4` (`L = 4`): `V = 12, E = 30, F = 20, δ_max = 6, Δ = 3`,
  `1 / 432 ≤ 1 / 90 ≤ γ(K_RW(A_4)) ≤ 2 / 7 ≤ 3 / 8`;
- `A_{64}` (`L = 64`): `V = 192, E = 570, F = 380, δ_max = 6, Δ = 63`,
  `1 / 110592 ≤ 1 / 35910 ≤ γ(K_RW(A_{64})) ≤ 2 / 2017 ≤ 3 / 2048`;
- `P_trig(6)` (`q = 3`): `V = 6, F = 9, Δ = 1`, `IsSimplicialPolytope`, face-lattice equivalent to
  `C_4(6)` (`cyclicPolytope 4 6`), and exact boundary `3`-volume `H³(∂P_trig(6)) = 9`. -/
theorem check_antiprism_and_ptrig6_benchmarks :
    -- `A_4` (`L = 4`)
    (let A4 := stackedAntiprism 4 (by decide);
      Fintype.card A4.Vertex = 12 ∧ A4.oneSkeleton.edgeFinset.card = 30 ∧
      Fintype.card A4.Facet = 20 ∧ A4.oneSkeleton.maxDegree = 6 ∧ A4.combDiam = 3 ∧
      1 / 432 ≤ spectralGapRW A4 ∧ 1 / 90 ≤ spectralGapRW A4 ∧
      spectralGapRW A4 ≤ 2 / 7 ∧ spectralGapRW A4 ≤ 3 / 8) ∧
    -- `A_{64}` (`L = 64`)
    (let A64 := stackedAntiprism 64 (by decide);
      Fintype.card A64.Vertex = 192 ∧ A64.oneSkeleton.edgeFinset.card = 570 ∧
      Fintype.card A64.Facet = 380 ∧ A64.oneSkeleton.maxDegree = 6 ∧ A64.combDiam = 63 ∧
      1 / 110592 ≤ spectralGapRW A64 ∧ 1 / 35910 ≤ spectralGapRW A64 ∧
      spectralGapRW A64 ≤ 2 / 2017 ∧ spectralGapRW A64 ≤ 3 / 2048) ∧
    -- `P_trig(6)` (`q = 3`)
    (let P6 := trigonometric4Polytope 3 (by decide);
      Fintype.card P6.Vertex = 6 ∧ Fintype.card P6.Facet = 9 ∧ P6.combDiam = 1 ∧
      IsSimplicialPolytope P6 ∧
      IsFaceLatticeEquivalent P6 (cyclicPolytope 4 6 (by decide) (by decide)) ∧
      (boundaryArea P6).toReal = 9) := by
  refine ⟨?_, ?_, ?_⟩
  · have hc := stackedAntiprism_combinatorics 4 (by decide)
    have hg := stackedAntiprism_rw_gap_theta 4 (by decide)
    have h2 := hg.2.1; have h3 := hg.2.2.1
    change 1 / ((9 * ((4 : ℕ) : ℝ) - 6) * (((4 : ℕ) : ℝ) - 1)) ≤
      spectralGapRW (stackedAntiprism 4 (by decide)) at h2
    change spectralGapRW (stackedAntiprism 4 (by decide)) ≤
      4 / (((4 : ℕ) : ℝ) ^ 2 - ((4 : ℕ) : ℝ) + 2) at h3
    norm_num at h2 h3
    exact ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2,
      (by norm_num : (1 : ℝ) / 432 ≤ 1 / 90).trans h2, h2, h3,
      h3.trans (by norm_num : (2 : ℝ) / 7 ≤ 3 / 8)⟩
  · have hc := stackedAntiprism_combinatorics 64 (by decide)
    have hg := stackedAntiprism_rw_gap_theta 64 (by decide)
    have h2 := hg.2.1; have h3 := hg.2.2.1
    change 1 / ((9 * ((64 : ℕ) : ℝ) - 6) * (((64 : ℕ) : ℝ) - 1)) ≤
      spectralGapRW (stackedAntiprism 64 (by decide)) at h2
    change spectralGapRW (stackedAntiprism 64 (by decide)) ≤
      4 / (((64 : ℕ) : ℝ) ^ 2 - ((64 : ℕ) : ℝ) + 2) at h3
    norm_num at h2 h3
    exact ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2,
      (by norm_num : (1 : ℝ) / 110592 ≤ 1 / 35910).trans h2, h2, h3,
      h3.trans (by norm_num : (2 : ℝ) / 2017 ≤ 3 / 2048)⟩
  · exact ⟨trigonometric4Polytope_card_vertex 3 (by decide),
      trigonometric4Polytope_card_facets 3 (by decide),
      trigonometric4Polytope_combDiam 3 (by decide),
      trigonometric4Polytope_isSimplicial 3 (by decide),
      trigonometric4Polytope_faceLatticeEquivalent_cyclic 3 (by decide),
      trigonometric4Polytope_boundaryArea_q3⟩

end Checks

end
