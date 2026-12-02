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

public import Checks.AlexandrovSpectralChecks
public import RoughRicciPolytopes.Midsphere3.CanonicalTauAndTentacles
public import RoughRicciPolytopes.Midsphere3.AntiprismTentacleBounds
public import RoughRicciPolytopes.Midsphere3.MidsphereConsequences
public import RoughRicciPolytopes.BoundaryRoughCD.SphericalProjectionCD
public import RoughRicciPolytopes.BoundaryRoughCD.PositiveGraphTransfer
public import RoughRicciPolytopes.RoughTransport.MedianShellExpander
public import RoughRicciPolytopes.Families.NonVacuousBenchmarksV7

/-!
# V7 Certified Anti-Vacuity & Benchmark Witness Suite (`Checks/AlexandrovSpectralV7Checks.lean`)

This module provides kernel-checked instantiation, non-vacuity, and separation witnesses exercising
all Gate `L7` requirements of `MISSION_DIRECTIVE_AlexSpectralPolytopes_V7_2026.md` (§4 Item 7) and
cross-checking exact analytical values against `data/benchmarks_v7.json` with **zero
`native_decide`**:

1. **Gate `L7` (i) — Canonical Midsphere Sandwich, `[BS, B]` & V7 Table 4 (`A_3, A_4`)**:
   - `canonicalIcosahedronI1` (`P_can(I_1)`) and `canonicalStackedAntiprism L` (`L = 3, 4`) inhabit
     `CanonicalMidsphere3`, `HasEdgeSegmentTangency`, `thm_3d_canonical_spectral_sandwich_v7`,
     `prop_pos_roughBS_3polyhedra_v7`, and `cor_pos_roughBS_consequences`;
   - Exact V7 Table 4 values: `L = 3` gives `R_can = 2, τ(A_3) = 5, t_min = √3 / 5, t_max = √3`
     and `9 / 708125 ≤ spectralGapRW`; `L = 4` gives `R_can = √2, τ(A_4) = 9, t_min = 1 / 9,
     t_max = 1` and `1 / 1514376 ≤ spectralGapRW`.
2. **Gate `L7` (ii) — Antiprism-Tentacle Triangulations `H_{n, s}` & Diaconis–Stroock Crossover**:
   - `antiprismTentacle 2 2` (`H_{2, 2}`), `antiprismTentacle 4 3` (`H_{4, 3}`), and high-layer
     `antiprismTentacle 160 160` (`H_{160, 160}`, `18 < τ`) inhabit
     `thm_antiprism_tentacle_fast_mixing_unbounded_tau` (`δ_max = 8`, `Θ(N_V⁻¹)` walk mixing while
     `τ(H_{n, s}) → ∞`);
   - `canonicalIcosahedronI1` (`N_V = 42, 6 ≤ δ_max, τ = canI1TanW / canI1TanU < 3 / 2`) inhabits
     both the exact iff and two-branch sufficient crossover regimes of
     `rem_diaconis_stroock_comparison`.
3. **Gate `L7` (iii) — `geodesicIcosahedron 4` (`I_4`) Projected-Path Pure-Additive Refutation**:
   - `thm_I4_projected_path_fails_pure_additive` (`rem:edge-length-scale-2L`, `N_V = 2562`,
     `π + 2 L_S < diam(V', d_{G'}^{path})`, refuting `(2 L_S)-CD^s(1, 2)` at `Λ = 1`).
4. **Gate `L7` (iv) — `I_3, I_4` & `O_3, O_4` Calibrated `K = 0` & Positive Graph Rough-`CD`**:
   - `geodesicIcosahedron 3..4` and `geodesicOctahedron 3..4` inhabit `IntrinsicDelaunay3`,
     calibrated `K = 0` non-vacuity (`thm_calibrated_rough_curvature_v7` Part 1), positive spherical
     rough curvature (`thm_calibrated_rough_curvature_v7` Part 5), AND positive graph rough-`CD`
     (`cor_graph_multiplicative_rough_cd_v7` Part 3) with certified `Λ_G^S * h_{G, 0}^S < Δ(P)`.
5. **Gate `L7` (v) — 3D/4D Prolate Spheroids `E_3, E_4`, Linear-Objective MGF & Median-Shell**:
   - `prolateSpheroidHex3` (`E_3(8, 23)` Weak `†`, `E_3(20, 59)` Weak+Strong `†` in `d = 3`) and
     `prolateSpheroidIco4` (`E_4(10, 29)` Weak `†`, `E_4(24, 71)` Weak+Strong `†` in `d = 4`)
     inhabit `thm_calibrated_rough_curvature_v7` calibrated non-vacuity matching
     `benchmarks_v7.json`, plus `cor_spherical_proj_consequences`,
     `cor_linear_objective_subgaussian_concentration` (in `d = 3` and `d = 4`), and
     `prop_rough_cd_median_shell_expander` (`c_*(1, 4) = 2 ^ (-39)`, skewed two-point sharpness,
     and finite vertex-expander shell decay).
6. **Gate `L7` (vi) — `geodesicIcosahedron 32` (`I_{32}`) Sharp Dimension Optimality**:
   - Simultaneous validity of `RoughCD (boundaryVertexMMS (geodesicIcosahedron 32) _) (4 * R₃₂) 0 2`
     by `thm_calibrated_rough_curvature_v7` Part (1) and refutation of
     `RoughCD (boundaryVertexMMS (geodesicIcosahedron 32) _) (4 * R₃₂) 0 (3 / 2)` by
     `thm_I32_dimension_optimality_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology RoughRicciPolytopes
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Sym2 Matrix

namespace Checks

/-! ### 1. Gate `L7` (i): Canonical Midsphere Sandwich, `[BS, B]` Consequences & V7 Table 4 -/

/-- Exact tangent-length extremum and distortion evaluation on `canonicalIcosahedronI1_midsphere`:
`canTangentMin = canI1TanU`, `canTangentMax = canI1TanW`, `canPackingDistortion =
canI1TanW / canI1TanU < 3 / 2`, and `6 ≤ maxDegree`. -/
theorem canonicalIcosahedronI1_packingDistortion_and_degree :
    let P := canonicalIcosahedronI1
    let C := canonicalIcosahedronI1_midsphere
    C.canTangentMin = canI1TanU ∧
    C.canTangentMax = canI1TanW ∧
    C.canPackingDistortion = canI1TanW / canI1TanU ∧
    C.canPackingDistortion < 3 / 2 ∧
    6 ≤ P.oneSkeleton.maxDegree := by
  dsimp only
  set P := canonicalIcosahedronI1
  set C := canonicalIcosahedronI1_midsphere
  have hstr := canonicalIcosahedronI1_structure
  have hcond := canonicalIcosahedronI1_conditioning
  have htrig := canI1_trig_and_radical_props
  have htU_pos : 0 < canI1TanU := htrig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htU_lt_W : canI1TanU < canI1TanW := htrig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hval_or : ∀ v : P.Vertex,
      C.canTangentLen v = canI1TanU ∨ C.canTangentLen v = canI1TanW := by
    intro v
    have hv_mem : v.1 ∈ Set.range canI1Pos := hstr.2.2.1 ▸ v.2
    rcases hv_mem with ⟨i | e, hx⟩
    · exact Or.inl ((hcond.2.1 v).1 ⟨i, hx.symm⟩)
    · exact Or.inr ((hcond.2.1 v).2 ⟨e, hx.symm⟩)
  let i₀ : Fin 12 := 0
  have hu0_mem : canI1Pos (Sum.inl i₀) ∈ P.vertices := by
    rw [hstr.2.2.1]; exact ⟨Sum.inl i₀, rfl⟩
  let u₀ : P.Vertex := ⟨canI1Pos (Sum.inl i₀), hu0_mem⟩
  have hu0_tan : C.canTangentLen u₀ = canI1TanU := (hcond.2.1 u₀).1 ⟨i₀, rfl⟩
  have he0_ne : Nonempty icosahedronMesh0.EdgeCanon := by
    obtain ⟨t⟩ : Nonempty (icosahedronMesh 1).Tri :=
      Fintype.card_pos_iff.mp (by rw [(icosahedronMesh_counts_and_antipodal 1).2.1]; decide)
    exact ⟨icosahedronMesh0.toEdgeCanon (t.1, 0)⟩
  obtain ⟨e₀⟩ := he0_ne
  have hw0_mem : canI1Pos (Sum.inr e₀) ∈ P.vertices := by
    rw [hstr.2.2.1]; exact ⟨Sum.inr e₀, rfl⟩
  let w₀ : P.Vertex := ⟨canI1Pos (Sum.inr e₀), hw0_mem⟩
  have hw0_tan : C.canTangentLen w₀ = canI1TanW := (hcond.2.1 w₀).2 ⟨e₀, rfl⟩
  have htmin : C.canTangentMin = canI1TanU := by
    apply le_antisymm
    · exact (C.canTangentMin_le u₀).trans_eq hu0_tan
    · obtain ⟨v, hv⟩ := C.exists_eq_canTangentMin
      rw [← hv]
      rcases hval_or v with h | h <;> linarith
  have htmax : C.canTangentMax = canI1TanW := by
    apply le_antisymm
    · obtain ⟨v, hv⟩ := C.exists_eq_canTangentMax
      rw [← hv]
      rcases hval_or v with h | h <;> linarith
    · exact hw0_tan.symm.trans_le (C.le_canTangentMax w₀)
  have htau : C.canPackingDistortion = canI1TanW / canI1TanU := by
    dsimp [CanonicalMidsphere3.canPackingDistortion]; rw [htmax, htmin]
  -- Numerical verification `canI1TanW / canI1TanU < 3 / 2`:
  have hsq5_lo : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5_hi : Real.sqrt 5 < (2237 : ℝ) / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2237 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htW_pos : 0 < canI1TanW := htU_pos.trans htU_lt_W
  have htW_lt : canI1TanW < 33 / 100 := by
    have hsq : canI1TanW ^ 2 < (33 / 100 : ℝ) ^ 2 := by
      dsimp [canI1TanW]
      rw [Real.sq_sqrt (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)]
      have hdiv : (2 : ℝ) / (2237 / 1000) < 2 / Real.sqrt 5 :=
        div_lt_div_of_pos_left two_pos (by positivity) hsq5_hi
      linarith
    exact (sq_lt_sq₀ htW_pos.le (by norm_num)).mp hsq
  have hpinv : goldenRatioPhi⁻¹ = (Real.sqrt 5 - 1) / 2 := htrig.1.2.2
  have htU_gt : 23 / 100 < canI1TanU := by
    dsimp [canI1TanU]
    rw [hpinv]
    have hprod_lt : (Real.sqrt 5 - 1) / 2 * canI1TanW < (2237 / 1000 - 1) / 2 * (33 / 100) :=
      mul_lt_mul' (by linarith only [hsq5_hi]) htW_lt htW_pos.le (by norm_num)
    have hden_pos : 0 < 1 + (Real.sqrt 5 - 1) / 2 * canI1TanW :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith only [hsq5_lo]) htW_pos.le)
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith only [hsq5_lo, htW_lt, hprod_lt]
  have htau_lt : C.canPackingDistortion < 3 / 2 := by
    rw [htau, div_lt_iff₀ htU_pos]
    linarith only [htW_lt, htU_gt]
  -- Handshaking `∑ v, degree v = 2 * 120 = 240` forces `6 ≤ maxDegree` (`42 * 5 = 210 < 240`):
  have hdeg6 : 6 ≤ P.oneSkeleton.maxDegree := by
    have hshake := P.oneSkeleton.sum_degrees_eq_twice_card_edges
    rw [hstr.2.2.2.2.2.2.2.2.1] at hshake
    have hle_max : ∑ v : P.Vertex, P.oneSkeleton.degree v ≤
        Fintype.card P.Vertex * P.oneSkeleton.maxDegree := by
      simpa [Finset.sum_const, smul_eq_mul] using
        Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ P.oneSkeleton.degree_le_maxDegree v
    rw [hshake, hstr.2.2.2.1] at hle_max
    omega
  exact ⟨htmin, htmax, htau, htau_lt, hdeg6⟩

/-- **Gate `L7` (i) (`check_v7_canonical_midsphere_I1_and_antiprisms`)**:
certifies that `canonicalIcosahedronI1` (`P_can(I_1)`) and `canonicalStackedAntiprism L`
(`L = 3, 4`) inhabit `CanonicalMidsphere3`, `HasEdgeSegmentTangency`,
`thm_3d_canonical_spectral_sandwich_v7`, `prop_pos_roughBS_3polyhedra_v7`, and
`cor_pos_roughBS_consequences`, with exact `R_can`, `τ(A_L)`, `t_min`, `t_max`, and `τ^{-3}`
random-walk spectral gap bounds matching V7 Table 4 (`L = 3`: `R_can = 2, τ = 5, 9 / 708125 ≤
γ_RW`; `L = 4`: `R_can = √2, τ = 9, 1 / 1514376 ≤ γ_RW`). -/
theorem check_v7_canonical_midsphere_I1_and_antiprisms :
    -- (a) `canonicalIcosahedronI1` (`P_can(I_1)`)
    (let P := canonicalIcosahedronI1
      let C := canonicalIcosahedronI1_midsphere
      let τ := C.canPackingDistortion
      let M_V := canonicalProbSkeletonSphereSpace C
      C.HasEdgeSegmentTangency ∧
      IsSimplicialPolytope P ∧
      Nonempty (IntrinsicDelaunay3 P) ∧
      C.canCircumradius = canI1R2 ∧
      τ = canI1TanW / canI1TanU ∧
      τ < 3 / 2 ∧
      (P.oneSkeleton.maxDegree : ℝ) < Real.pi * (1 + τ) ∧
      C.canCircumradius ^ 2 ≤ 1 + 12 * τ ^ 2 / 42 ∧
      3 / ((7 * 42 - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / 42)) ≤ spectralGapRW P ∧
      (∀ T : PullingTriangulation P,
        Real.pi ^ 2 * C.canTangentMin ^ 2 / (8 * boundaryDiam P ^ 2 * τ) ≤ spectralGapStd P T) ∧
      maxVoronoiRadius C / C.r_mid < Real.pi / 8 ∧
      (∀ (ν : Measure (canonicalProbVoronoiDiscretization C).NetCarrier) [IsProbabilityMeasure ν],
        perturbedWassersteinPlus (4 * maxVoronoiRadius C) ν M_V.reference ≤
          Real.sqrt (2 * (TauCeti.boltzmannEntropy M_V.reference ν).toReal)) ∧
      Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) ≤
        Real.pi + Real.sqrt (8 * Real.pi * maxVoronoiRadius C)) ∧
    -- (b) `canonicalStackedAntiprism 3` (`P_can(A_3)`, odd `L = 3`, V7 Table 4: `R_can = 2, τ = 5`)
    (let P₃ := canonicalStackedAntiprism 3 (by decide)
      let C₃ := canonicalStackedAntiprism_midsphere 3 (by decide)
      let M₃ := canonicalProbSkeletonSphereSpace C₃
      C₃.HasEdgeSegmentTangency ∧
      IsSimplicialPolytope P₃ ∧
      Fintype.card P₃.Vertex = 9 ∧
      Fintype.card P₃.Facet = 14 ∧
      P₃.oneSkeleton.maxDegree = 6 ∧
      C₃.canCircumradius = 2 ∧
      C₃.canPackingDistortion = 5 ∧
      C₃.canTangentMin = Real.sqrt 3 / 5 ∧
      C₃.canTangentMax = Real.sqrt 3 ∧
      boundaryDiam P₃ ≤ 2 * Real.pi ∧
      9 / 708125 ≤ spectralGapRW P₃ ∧
      (∀ (ν : Measure (canonicalProbVoronoiDiscretization C₃).NetCarrier) [IsProbabilityMeasure ν],
        perturbedWassersteinPlus (4 * maxVoronoiRadius C₃) ν M₃.reference ≤
          C₃.r_mid * Real.sqrt (2 * (TauCeti.boltzmannEntropy M₃.reference ν).toReal)) ∧
      Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C₃).NetCarrier) ≤
        Real.pi * C₃.r_mid + Real.sqrt (8 * Real.pi * C₃.r_mid * maxVoronoiRadius C₃)) ∧
    -- (c) `canonicalStackedAntiprism 4` (`P_can(A_4)`, even `L = 4`, Table 4: `R_can = √2, τ = 9`)
    (let P₄ := canonicalStackedAntiprism 4 (by decide)
      let C₄ := canonicalStackedAntiprism_midsphere 4 (by decide)
      let M₄ := canonicalProbSkeletonSphereSpace C₄
      C₄.HasEdgeSegmentTangency ∧
      IsSimplicialPolytope P₄ ∧
      Fintype.card P₄.Vertex = 12 ∧
      Fintype.card P₄.Facet = 20 ∧
      P₄.oneSkeleton.maxDegree = 6 ∧
      C₄.canCircumradius = Real.sqrt 2 ∧
      C₄.canPackingDistortion = 9 ∧
      C₄.canTangentMin = 1 / 9 ∧
      C₄.canTangentMax = 1 ∧
      boundaryDiam P₄ ≤ Real.sqrt 2 * Real.pi ∧
      1 / 1514376 ≤ spectralGapRW P₄ ∧
      (∀ (ν : Measure (canonicalProbVoronoiDiscretization C₄).NetCarrier) [IsProbabilityMeasure ν],
        perturbedWassersteinPlus (4 * maxVoronoiRadius C₄) ν M₄.reference ≤
          C₄.r_mid * Real.sqrt (2 * (TauCeti.boltzmannEntropy M₄.reference ν).toReal)) ∧
      Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C₄).NetCarrier) ≤
        Real.pi * C₄.r_mid + Real.sqrt (8 * Real.pi * C₄.r_mid * maxVoronoiRadius C₄)) := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · -- (a) `canonicalIcosahedronI1`:
    have hp := prop_canonical_I1_witness
    have hpk := canonicalIcosahedronI1_packingDistortion_and_degree
    have hseg : canonicalIcosahedronI1_midsphere.HasEdgeSegmentTangency := hp.2.2.2.2.2.1
    have hSimp : IsSimplicialPolytope canonicalIcosahedronI1 := hp.2.2.2.2.1
    have hrmid : canonicalIcosahedronI1_midsphere.r_mid = 1 := hp.2.2.2.2.2.2.2.1
    have hcard_r : (Fintype.card canonicalIcosahedronI1.Vertex : ℝ) = 42 := by
      exact_mod_cast hp.1
    have hA := thm_3d_canonical_spectral_sandwich_v7 canonicalIcosahedronI1_midsphere hseg
    have hdeg_lt : (canonicalIcosahedronI1.oneSkeleton.maxDegree : ℝ) <
        Real.pi * (1 + canonicalIcosahedronI1_midsphere.canPackingDistortion) :=
      hA.2.2.2.2.1.trans hA.2.2.2.2.2.1
    have hR_ub := hA.2.2.2.2.2.2.2.2.2.2.1
    rw [hcard_r] at hR_ub
    have hSimpA := hA.2.2.2.2.2.2.2.2.2.2.2 hSimp
    have hrw_lb := hSimpA.2.2.2.2.1
    rw [hcard_r] at hrw_lb
    have hT_std : ∀ T : PullingTriangulation canonicalIcosahedronI1,
        Real.pi ^ 2 * canonicalIcosahedronI1_midsphere.canTangentMin ^ 2 /
          (8 * boundaryDiam canonicalIcosahedronI1 ^ 2 *
            canonicalIcosahedronI1_midsphere.canPackingDistortion) ≤
        spectralGapStd canonicalIcosahedronI1 T := by
      intro T
      have h1 := (hSimpA.2.1 T).2.2
      change Real.pi ^ 2 * canonicalIcosahedronI1_midsphere.r_mid ^ 2 *
        canonicalIcosahedronI1_midsphere.canTangentMin ^ 2 /
          (8 * boundaryDiam canonicalIcosahedronI1 ^ 2 *
            canonicalIcosahedronI1_midsphere.canPackingDistortion) ≤
        spectralGapStd canonicalIcosahedronI1 T at h1
      rwa [hrmid, one_pow, mul_one] at h1
    have hcorI1 := cor_pos_roughBS_consequences_I1
    set M_I1 := canonicalProbSkeletonSphereSpace canonicalIcosahedronI1_midsphere
    have htal : ∀ (ν : Measure
          (canonicalProbVoronoiDiscretization canonicalIcosahedronI1_midsphere).NetCarrier)
        [IsProbabilityMeasure ν],
        perturbedWassersteinPlus (4 * maxVoronoiRadius canonicalIcosahedronI1_midsphere) ν
          M_I1.reference ≤
        Real.sqrt (2 * (TauCeti.boltzmannEntropy M_I1.reference ν).toReal) :=
      fun ν _ ↦ (hcorI1.2.2.2.2.2.1 ν).trans_eq (by change 1 * _ = _; exact one_mul _)
    have hbm_I1 :
        Metric.diam (Set.univ : Set
          (canonicalProbVoronoiDiscretization canonicalIcosahedronI1_midsphere).NetCarrier) ≤
        Real.pi + Real.sqrt (8 * Real.pi * maxVoronoiRadius canonicalIcosahedronI1_midsphere) :=
      hcorI1.2.2.2.2.2.2.trans_eq (by
        change Real.pi * 1 + Real.sqrt (8 * Real.pi * 1 * _) = _
        rw [mul_one, show 8 * Real.pi * 1 * maxVoronoiRadius canonicalIcosahedronI1_midsphere =
          8 * Real.pi * maxVoronoiRadius canonicalIcosahedronI1_midsphere by ring])
    exact ⟨hseg, hSimp, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hp.2.2.2.2.2.2.2.2.1,
      hpk.2.2.1, hpk.2.2.2.1, hdeg_lt, hR_ub, hrw_lb, hT_std, hcorI1.2.2.1, htal, hbm_I1⟩
  · -- (b) `canonicalStackedAntiprism 3` (`L = 3`, `R_can = 2`, `τ = 5`):
    set P₃ := canonicalStackedAntiprism 3 (by decide)
    set C₃ := canonicalStackedAntiprism_midsphere 3 (by decide)
    have hcf := thm_canonical_stacked_antiprism_closed_form 3 (by decide)
    obtain ⟨hR3, htau3_raw⟩ := hcf.2.2.2.2.2.2.2.1 ⟨1, rfl⟩
    set α := Real.sqrt 3 + Real.sqrt 2
    set β := Real.sqrt 3 - Real.sqrt 2
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hαβ : α * β = 1 := by
      dsimp [α, β]
      calc (Real.sqrt 3 + Real.sqrt 2) * (Real.sqrt 3 - Real.sqrt 2)
          = Real.sqrt 3 ^ 2 - Real.sqrt 2 ^ 2 := by ring
        _ = 1 := by rw [hs3_sq, hs2_sq]; norm_num
    have hexp2 : Real.exp (((3 : ℕ) - 1) * Real.log α) = α ^ 2 := by
      rw [show ((3 : ℕ) : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log hα_pos]
    have hcosh2 : Real.cosh (((3 : ℕ) - 1) * Real.log α) = 5 := by
      rw [Real.cosh_eq, Real.exp_neg, hexp2]
      have hinv2 : (α ^ 2)⁻¹ = β ^ 2 := by
        have h1 : α ^ 2 * β ^ 2 = 1 := by calc α ^ 2 * β ^ 2 = (α * β) ^ 2 := by ring
          _ = 1 := by rw [hαβ]; norm_num
        exact inv_eq_of_mul_eq_one_right h1
      rw [hinv2]
      dsimp [α, β]
      calc ((Real.sqrt 3 + Real.sqrt 2) ^ 2 + (Real.sqrt 3 - Real.sqrt 2) ^ 2) / 2
          = Real.sqrt 3 ^ 2 + Real.sqrt 2 ^ 2 := by ring
        _ = 5 := by rw [hs3_sq, hs2_sq]; norm_num
    have htau3 : C₃.canPackingDistortion = 5 := htau3_raw.trans hcosh2
    have htmin3 : C₃.canTangentMin = Real.sqrt 3 / 5 := by
      rw [hcf.2.2.2.2.2.2.1, hcosh2]
    have htmax3 : C₃.canTangentMax = Real.sqrt 3 := by
      have hsq := C₃.canCircumradius_sq_eq
      rw [hR3] at hsq
      have ht_sq : C₃.canTangentMax ^ 2 = Real.sqrt 3 ^ 2 := by rw [hs3_sq]; linarith
      exact (sq_eq_sq₀ C₃.canTangentMax_pos.le (by positivity)).mp ht_sq
    have hA3 := thm_3d_canonical_spectral_sandwich_v7 C₃ hcf.1
    have hrmid3 : C₃.r_mid = 1 := rfl
    have hD3 : boundaryDiam P₃ ≤ 2 * Real.pi := by
      have h := hA3.2.1.1
      change boundaryDiam P₃ ≤ Real.pi * (C₃.r_mid * C₃.canCircumradius) at h
      rw [hrmid3, hR3, one_mul, mul_comm] at h
      exact h
    have hcard3_nat : Fintype.card P₃.Vertex = 9 := by rw [hcf.2.2.1]
    have hcardF3_nat : Fintype.card P₃.Facet = 14 := by rw [hcf.2.2.2.1]
    have hcard3_r : (Fintype.card P₃.Vertex : ℝ) = 9 := by exact_mod_cast hcard3_nat
    have hrw3 := (hA3.2.2.2.2.2.2.2.2.2.2.2 hcf.2.1).2.2.2.2.1
    rw [hcard3_r, htau3] at hrw3
    have hrw3' : (9 : ℝ) / 708125 ≤ spectralGapRW P₃ :=
      (by norm_num : (9 : ℝ) / 708125 ≤ 3 / ((7 * 9 - 8) * 5 ^ 3 * (1 + 12 * 5 ^ 2 / 9))).trans
        hrw3
    have hcor3 := cor_pos_roughBS_consequences P₃ C₃
    exact ⟨hcf.1, hcf.2.1, hcard3_nat, hcardF3_nat, hcf.2.2.2.2.1, hR3, htau3, htmin3, htmax3,
      hD3, hrw3', fun ν _ ↦ hcor3.1 le_rfl ν, hcor3.2.2.2.2.1⟩
  · -- (c) `canonicalStackedAntiprism 4` (`L = 4`, `R_can = √2`, `τ = 9`):
    set P₄ := canonicalStackedAntiprism 4 (by decide)
    set C₄ := canonicalStackedAntiprism_midsphere 4 (by decide)
    have hcf := thm_canonical_stacked_antiprism_closed_form 4 (by decide)
    obtain ⟨hR4, htau4_raw⟩ := hcf.2.2.2.2.2.2.2.2 ⟨2, rfl⟩
    have hsum3 : (Real.sqrt 3 + Real.sqrt 2) ^ 3 + (Real.sqrt 3 - Real.sqrt 2) ^ 3 =
        18 * Real.sqrt 3 := by
      calc (Real.sqrt 3 + Real.sqrt 2) ^ 3 + (Real.sqrt 3 - Real.sqrt 2) ^ 3
          = 2 * Real.sqrt 3 ^ 2 * Real.sqrt 3 + 6 * Real.sqrt 2 ^ 2 * Real.sqrt 3 := by ring
        _ = 18 * Real.sqrt 3 := by rw [hs3_sq, hs2_sq]; ring
    have htau4 : C₄.canPackingDistortion = 9 := by
      rw [htau4_raw, show 4 - 1 = 3 from rfl, hsum3]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      ring
    have htmax4 : C₄.canTangentMax = 1 := by
      have hsq := C₄.canCircumradius_sq_eq
      rw [hR4, hs2_sq] at hsq
      have ht_sq : C₄.canTangentMax ^ 2 = 1 ^ 2 := by linarith
      exact (sq_eq_sq₀ C₄.canTangentMax_pos.le zero_le_one).mp ht_sq
    have htmin4 : C₄.canTangentMin = 1 / 9 := by
      have hdef : C₄.canPackingDistortion = C₄.canTangentMax / C₄.canTangentMin := rfl
      rw [htau4, htmax4] at hdef
      have hne : C₄.canTangentMin ≠ 0 := C₄.canTangentMin_pos.ne'
      field_simp [hne] at hdef ⊢
      linarith
    have hA4 := thm_3d_canonical_spectral_sandwich_v7 C₄ hcf.1
    have hrmid4 : C₄.r_mid = 1 := rfl
    have hD4 : boundaryDiam P₄ ≤ Real.sqrt 2 * Real.pi := by
      have h := hA4.2.1.1
      change boundaryDiam P₄ ≤ Real.pi * (C₄.r_mid * C₄.canCircumradius) at h
      rw [hrmid4, hR4, one_mul, mul_comm] at h
      exact h
    have hcard4_nat : Fintype.card P₄.Vertex = 12 := by rw [hcf.2.2.1]
    have hcardF4_nat : Fintype.card P₄.Facet = 20 := by rw [hcf.2.2.2.1]
    have hcard4_r : (Fintype.card P₄.Vertex : ℝ) = 12 := by exact_mod_cast hcard4_nat
    have hrw4 := (hA4.2.2.2.2.2.2.2.2.2.2.2 hcf.2.1).2.2.2.2.1
    rw [hcard4_r, htau4] at hrw4
    have hrw4' : (1 : ℝ) / 1514376 ≤ spectralGapRW P₄ :=
      (by norm_num : (1 : ℝ) / 1514376 ≤ 3 / ((7 * 12 - 8) * 9 ^ 3 * (1 + 12 * 9 ^ 2 / 12))).trans
        hrw4
    have hcor4 := cor_pos_roughBS_consequences P₄ C₄
    exact ⟨hcf.1, hcf.2.1, hcard4_nat, hcardF4_nat, hcf.2.2.2.2.1, hR4, htau4, htmin4, htmax4,
      hD4, hrw4', fun ν _ ↦ hcor4.1 le_rfl ν, hcor4.2.2.2.2.1⟩

/-! ### 2. Gate `L7` (ii): Antiprism-Tentacle Triangulations `H_{n, s}` & Diaconis–Stroock -/

/-- **Gate `L7` (ii) (`check_v7_antiprism_tentacles_and_diaconis_stroock`)**:
certifies that:
1. `antiprismTentacle 2 2` (`H_{2, 2}`), `antiprismTentacle 4 3` (`H_{4, 3}`), and high-depth
   `antiprismTentacle 160 160` (`H_{160, 160}`, `18 < τ`) inhabit
   `thm_antiprism_tentacle_fast_mixing_unbounded_tau` (`δ_max = 8`, `Θ(N_V⁻¹)` walk mixing with
   `τ → ∞`);
2. `canonicalIcosahedronI1` (`P_can(I_1)`) inhabits both the exact polynomial crossover and the
   two-branch sufficient crossover hypotheses of `rem_diaconis_stroock_comparison`, proving strict
   dominance `2 / (δ_max * N_V ^ 2) < 3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V))` and
   `2 / (δ_max * N_V ^ 2) < spectralGapRW canonicalIcosahedronI1`. -/
theorem check_v7_antiprism_tentacles_and_diaconis_stroock :
    -- (a) `antiprismTentacle 2 2` (`N_V = 24, E = 66, n_F = 44, δ_max = 8`)
    (let H₂₂ := antiprismTentacle 2 2 (by decide) (by decide);
      IsSimplicialPolytope H₂₂ ∧
      Fintype.card H₂₂.Vertex = 24 ∧
      H₂₂.oneSkeleton.edgeFinset.card = 66 ∧
      Fintype.card H₂₂.Facet = 44 ∧
      H₂₂.oneSkeleton.maxDegree = 8 ∧
      1 / 336 ≤ spectralGapRW H₂₂ ∧
      spectralGapRW H₂₂ ≤ 8 / 9 ∧
      ∀ C : CanonicalMidsphere3 H₂₂, C.HasEdgeSegmentTangency →
        9 / 256 < C.canPackingDistortion ^ 2) ∧
    -- (b) `antiprismTentacle 4 3` (`N_V = 75, E = 219, n_F = 146, δ_max = 8`)
    (let H₄₃ := antiprismTentacle 4 3 (by decide) (by decide);
      IsSimplicialPolytope H₄₃ ∧
      Fintype.card H₄₃.Vertex = 75 ∧
      H₄₃.oneSkeleton.edgeFinset.card = 219 ∧
      Fintype.card H₄₃.Facet = 146 ∧
      H₄₃.oneSkeleton.maxDegree = 8 ∧
      1 / 1344 ≤ spectralGapRW H₄₃ ∧
      1 / 1056 ≤ spectralGapRW H₄₃ ∧
      spectralGapRW H₄₃ ≤ 64 / 225 ∧
      ∀ C : CanonicalMidsphere3 H₄₃, C.HasEdgeSegmentTangency →
        45 / 4136 < C.canPackingDistortion ^ 2) ∧
    -- (c) High-depth `antiprismTentacle 160 160` (`N_V = 102882, δ_max = 8, 18 < τ`)
    (let H₁₆₀ := antiprismTentacle 160 160 (by decide) (by decide);
      H₁₆₀.oneSkeleton.maxDegree = 8 ∧
      (84 * (160 : ℝ) ^ 2)⁻¹ ≤ spectralGapRW H₁₆₀ ∧
      spectralGapRW H₁₆₀ ≤ 64 / (3 * 102882) ∧
      ∀ C : CanonicalMidsphere3 H₁₆₀, C.HasEdgeSegmentTangency →
        18 < C.canPackingDistortion) ∧
    -- (d) `rem_diaconis_stroock_comparison` concrete crossover witness on `canonicalIcosahedronI1`
    (let P := canonicalIcosahedronI1
      let C := canonicalIcosahedronI1_midsphere
      let N_V := (Fintype.card P.Vertex : ℝ)
      let δ_max := (P.oneSkeleton.maxDegree : ℝ)
      let E_card := (P.oneSkeleton.edgeFinset.card : ℝ)
      let Δ := (P.combDiam : ℝ)
      let τ := C.canPackingDistortion
      1 / (3 * N_V ^ 2) < 1 / (3 * N_V * Δ) ∧
      1 / (3 * N_V * Δ) < 1 / (E_card * Δ) ∧
      1 / (E_card * Δ) ≤ spectralGapRW P ∧
      τ ^ 3 ≤ (1 / 64 : ℝ) * (δ_max * N_V) ∧
      τ ^ 5 ≤ (1 / 1024 : ℝ) * (δ_max * N_V ^ 2) ∧
      2 * (7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V) < 3 * δ_max * N_V ^ 2 ∧
      2 / (δ_max * N_V ^ 2) < 3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V)) ∧
      2 / (δ_max * N_V ^ 2) < spectralGapRW P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a) `H_{2, 2}`:
    have hc := antiprismTentacle_card_and_maxDegree 2 2 (by decide) (by decide)
    have ht := thm_antiprism_tentacle_fast_mixing_unbounded_tau 2 2 (by decide) (by decide)
    have hlo : (1 : ℝ) / 336 ≤ spectralGapRW (antiprismTentacle 2 2 (by decide) (by decide)) :=
      (by norm_num : (1 : ℝ) / 336 ≤ (12 * (2 : ℝ) ^ 2 + 72 * 2 * 2)⁻¹).trans ht.1.2.1
    have hhi : spectralGapRW (antiprismTentacle 2 2 (by decide) (by decide)) ≤ 8 / 9 :=
      ht.1.2.2.trans (by norm_num)
    refine ⟨hc.1, by rw [hc.2.1]; norm_num, by rw [hc.2.2.2.1]; norm_num,
      by rw [hc.2.2.1]; norm_num, hc.2.2.2.2.1, hlo, hhi, fun C hseg ↦ ?_⟩
    exact (by norm_num : (9 : ℝ) / 256 ≤
      9 / (2 * (7 * ((4 * 2 ^ 2 + 2 + 3 * 2 : ℕ) : ℝ) - 8)) * (5 / 4 : ℝ) ^ (2 / 2)).trans_lt
      (ht.2 C hseg)
  · -- (b) `H_{4, 3}`:
    have hc := antiprismTentacle_card_and_maxDegree 4 3 (by decide) (by decide)
    have ht := thm_antiprism_tentacle_fast_mixing_unbounded_tau 4 3 (by decide) (by decide)
    have hlo2 : (1 : ℝ) / 1056 ≤ spectralGapRW (antiprismTentacle 4 3 (by decide) (by decide)) :=
      (by norm_num : (1 : ℝ) / 1056 ≤ (12 * (4 : ℝ) ^ 2 + 72 * 4 * 3)⁻¹).trans ht.1.2.1
    have hlo1 : (1 : ℝ) / 1344 ≤ spectralGapRW (antiprismTentacle 4 3 (by decide) (by decide)) :=
      (by norm_num : (1 : ℝ) / 1344 ≤ 1 / 1056).trans hlo2
    have hhi : spectralGapRW (antiprismTentacle 4 3 (by decide) (by decide)) ≤ 64 / 225 :=
      ht.1.2.2.trans (by norm_num)
    refine ⟨hc.1, by rw [hc.2.1]; norm_num, by rw [hc.2.2.2.1]; norm_num,
      by rw [hc.2.2.1]; norm_num, hc.2.2.2.2.1, hlo1, hlo2, hhi, fun C hseg ↦ ?_⟩
    exact (by norm_num : (45 : ℝ) / 4136 ≤
      9 / (2 * (7 * ((4 * 4 ^ 2 + 2 + 3 * 3 : ℕ) : ℝ) - 8)) * (5 / 4 : ℝ) ^ (3 / 2)).trans_lt
      (ht.2 C hseg)
  · -- (c) `H_{160, 160}`:
    have hc := antiprismTentacle_card_and_maxDegree 160 160 (by decide) (by decide)
    have ht := thm_antiprism_tentacle_fast_mixing_unbounded_tau 160 160 (by decide) (by decide)
    have hlo := ht.1.1.trans ht.1.2.1
    have hhi : spectralGapRW (antiprismTentacle 160 160 (by decide) (by decide)) ≤
        64 / (3 * 102882) := ht.1.2.2.trans (by norm_num)
    refine ⟨hc.2.2.2.2.1, hlo, hhi, fun C hseg ↦ ?_⟩
    have hsq : (18 : ℝ) ^ 2 < C.canPackingDistortion ^ 2 :=
      (by norm_num : (18 : ℝ) ^ 2 ≤
        9 / (2 * (7 * ((4 * 160 ^ 2 + 2 + 3 * 160 : ℕ) : ℝ) - 8)) *
          (5 / 4 : ℝ) ^ (160 / 2)).trans_lt (ht.2 C hseg)
    exact (sq_lt_sq₀ (by norm_num) C.canPackingDistortion_pos.le).mp hsq
  · -- (d) `rem_diaconis_stroock_comparison` on `canonicalIcosahedronI1`:
    set P := canonicalIcosahedronI1
    set C := canonicalIcosahedronI1_midsphere
    have hp := prop_canonical_I1_witness
    have hpk := canonicalIcosahedronI1_packingDistortion_and_degree
    have hds := rem_diaconis_stroock_comparison P
    have hSimp : IsSimplicialPolytope P := hp.2.2.2.2.1
    have hseg : C.HasEdgeSegmentTangency := hp.2.2.2.2.2.1
    have hcard_r : (Fintype.card P.Vertex : ℝ) = 42 := by exact_mod_cast hp.1
    have hdeg_r : (6 : ℝ) ≤ (P.oneSkeleton.maxDegree : ℝ) := by exact_mod_cast hpk.2.2.2.2
    have htau_pos := C.canPackingDistortion_pos
    have htau_lt : C.canPackingDistortion < 3 / 2 := hpk.2.2.2.1
    have htau3 : C.canPackingDistortion ^ 3 ≤
        (1 / 64 : ℝ) * ((P.oneSkeleton.maxDegree : ℝ) * (Fintype.card P.Vertex : ℝ)) := by
      have hp3 : C.canPackingDistortion ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ htau_pos.le htau_lt.le 3
      rw [hcard_r]
      linarith
    have htau5 : C.canPackingDistortion ^ 5 ≤
        (1 / 1024 : ℝ) * ((P.oneSkeleton.maxDegree : ℝ) * (Fintype.card P.Vertex : ℝ) ^ 2) := by
      have hp5 : C.canPackingDistortion ^ 5 ≤ (3 / 2 : ℝ) ^ 5 :=
        pow_le_pow_left₀ htau_pos.le htau_lt.le 5
      rw [hcard_r]
      linarith
    have hsimp_ds := hds.2.2.2.2.2.1 hSimp
    have hcross := hds.2.2.2.2.2.2 C hseg hSimp
    have hdom := hcross.2 htau3 htau5
    exact ⟨hsimp_ds.1, hsimp_ds.2, hds.2.2.2.2.1, htau3, htau5,
      hcross.1.mp hdom.1, hdom.1, hdom.2⟩

/-! ### 3. Gate `L7` (iii): `geodesicIcosahedron 4` (`I_4`) Projected-Path Pure-Additive Failure -/

/-- **Gate `L7` (iii) (`check_v7_I4_projected_path_counterexample`, `rem:edge-length-scale-2L`)**:
certifies on `geodesicIcosahedron 4` (`N_V = 2562`) that `π + 2 L_S < 3 arccos(1 / √5) ≤
diam(V', d_{G'}^{path})`, refuting pure additive (`Λ = 1`) strong `(2 L_S)-CD^s(1, 2)` across every
full-support metric-measure structure on `I4ProjectedPathCarrier` (in particular
`I4ProjectedPathUnifMMS`). -/
theorem check_v7_I4_projected_path_counterexample :
    let P := geodesicIcosahedron 4
    let ℓ_S := minSphericalEdgeLength P (by decide) 0 1
    let L_S := maxSphericalEdgeLength P (by decide) 0 1
    Fintype.card P.Vertex = 2562 ∧
    48 ≤ P.combDiam ∧
    Real.arccos (1 / Real.sqrt 5) / 16 ≤ ℓ_S ∧
    Real.pi + 2 * L_S < 3 * Real.arccos (1 / Real.sqrt 5) ∧
    Real.pi + 2 * L_S < Metric.diam (Set.univ : Set I4ProjectedPathCarrier) ∧
    (∀ M : TauCeti.MetricMeasureSpace I4ProjectedPathCarrier,
      M.support = Set.univ → ¬ RoughCDs M (2 * L_S) 1 2) ∧
    ¬ RoughCDs I4ProjectedPathUnifMMS (2 * L_S) 1 2 := by
  have h := thm_I4_projected_path_fails_pure_additive
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ### 4. Gate `L7` (iv): `I_3, I_4` & `O_3, O_4` Calibrated `K = 0` & Positive Graph Rough-`CD` -/

/-- **Gate `L7` (iv) (`check_v7_icosahedron_octahedron_calibrated_and_pos_graph`)**:
certifies that `geodesicIcosahedron 3..4` (`I_3, I_4`) and `geodesicOctahedron 3..4` (`O_3, O_4`)
inhabit:
1. `IntrinsicDelaunay3` with nonnegative Delaunay cotangent weights;
2. calibrated `K = 0` non-vacuity via `thm_calibrated_rough_curvature_v7` Part (1) (`O_3`: Weak;
   `I_3, I_4, O_4`: Weak+Strong `†` below `uniformTwoPointThreshold = (√2 - 1) / 2`);
3. positive spherical rough curvature (`thm_calibrated_rough_curvature_v7` Part 5) and positive
   graph rough-`CD` (`cor_graph_multiplicative_rough_cd_v7` Part 3) on `(V, d_G, m_V^S)` with
   `0 < K_G^S`, `combDiam < Λ_G^S * (π * r_in / ℓ_max + h_{G, 0}^S)`, and certified diameter
   non-vacuity `Λ_G^S * h_{G, 0}^S < combDiam` under the `benchmarks_v7.json` stretch bounds
   (`ς ≤ 2` on `I_3, I_4, O_4`; `ς ≤ 3 / 2` on `O_3`). -/
theorem check_v7_icosahedron_octahedron_calibrated_and_pos_graph :
    -- (a) Universal `IntrinsicDelaunay3` for `I_k` and `O_k`
    (∀ k : ℕ,
      Nonempty (IntrinsicDelaunay3 (geodesicIcosahedron k)) ∧
      (∀ u v, 0 ≤ (geodesicIcosahedron_delaunay3 k).cotanWeight u v) ∧
      Nonempty (IntrinsicDelaunay3 (geodesicOctahedron k)) ∧
      (∀ u v, 0 ≤ (geodesicOctahedron_delaunay3 k).cotanWeight u v)) ∧
    -- (b) `O_3` (`N_V = 258, E = 768, n_F = 512, Δ = 16`): Weak `K = 0` + positive graph `CD`
    (let O₃ := geodesicOctahedron 3
      let M₃ := boundaryVertexMMS O₃ (by decide)
      let R₃ := boundaryVoronoiRadius O₃ (by decide)
      let c₃ := octInballRadius 3
      let h0₃ := geodesicOctahedron_zero_mem_interior 3
      let Λ_G₃ := posGraphLambdaScale O₃ c₃ 1
      let K_G₃ := posGraphCurvature O₃ 3 c₃
      let h_G₃ := posGraphWeakScale O₃ (by decide) h0₃ c₃ 1 one_pos
      Fintype.card O₃.Vertex = 258 ∧ O₃.oneSkeleton.edgeFinset.card = 768 ∧
      Fintype.card O₃.Facet = 512 ∧ O₃.combDiam = 16 ∧
      roughScaleRatioWeak O₃ (by decide) < 1 / 4 ∧
      RoughCD M₃ (4 * R₃) 0 2 ∧ 4 * R₃ < Metric.diam M₃.support / 4 ∧
      0 < K_G₃ ∧
      RoughLambdaCDGen (sphericalCombSkeletonVertexMMS O₃ (by decide) h0₃ one_pos)
        Λ_G₃ h_G₃ K_G₃ 2 ∧
      (O₃.combDiam : ℝ) < Λ_G₃ * (Real.pi * c₃ / maxEdgeLength O₃ + h_G₃) ∧
      (boundaryStretchFactor O₃ ≤ 3 / 2 → Λ_G₃ * h_G₃ < (O₃.combDiam : ℝ))) ∧
    -- (c) `O_4` (`N_V = 1026, E = 3072, n_F = 2048, Δ = 32`): Weak+Strong `†` + positive graph `CD`
    (let O₄ := geodesicOctahedron 4
      let M₄ := boundaryVertexMMS O₄ (by decide)
      let R₄ := boundaryVoronoiRadius O₄ (by decide)
      let D₄ := vertexBoundaryDiam O₄ (by decide)
      let c₄ := octInballRadius 4
      let h0₄ := geodesicOctahedron_zero_mem_interior 4
      let Λ_G₄ := posGraphLambdaScale O₄ c₄ 1
      let K_G₄ := posGraphCurvature O₄ 3 c₄
      let h_G₄ := posGraphWeakScale O₄ (by decide) h0₄ c₄ 1 one_pos
      Fintype.card O₄.Vertex = 1026 ∧ O₄.oneSkeleton.edgeFinset.card = 3072 ∧
      Fintype.card O₄.Facet = 2048 ∧ O₄.combDiam = 32 ∧
      roughScaleRatioWeak O₄ (by decide) < uniformTwoPointThreshold ∧
      roughScaleRatioStrong O₄ (by decide) < 1 / 2 ∧
      RoughCD M₄ (4 * R₄) 0 2 ∧ 4 * R₄ < Metric.diam M₄.support / 4 ∧
      RoughCDs M₄ (Real.sqrt (8 * D₄ * R₄)) 0 2 ∧
      Real.sqrt (8 * D₄ * R₄) < Metric.diam M₄.support / 2 ∧
      0 < K_G₄ ∧
      RoughLambdaCDGen (sphericalCombSkeletonVertexMMS O₄ (by decide) h0₄ one_pos)
        Λ_G₄ h_G₄ K_G₄ 2 ∧
      (O₄.combDiam : ℝ) < Λ_G₄ * (Real.pi * c₄ / maxEdgeLength O₄ + h_G₄) ∧
      (boundaryStretchFactor O₄ ≤ 2 → Λ_G₄ * h_G₄ < (O₄.combDiam : ℝ))) ∧
    -- (d) `I_3` & `I_4` (`N_V = 642, 2562`): Weak+Strong `†` + positive graph `CD`
    (∀ k : ℕ, k = 3 ∨ k = 4 →
      let I_k := geodesicIcosahedron k
      let M_k := boundaryVertexMMS I_k (by decide)
      let R_k := boundaryVoronoiRadius I_k (by decide)
      let D_k := vertexBoundaryDiam I_k (by decide)
      let c_k := icoInballRadius k
      let h0_k : (0 : Euc 3) ∈ interior I_k.carrier := (geodesicIcosahedron_structure k).2.1
      let Λ_Gk := posGraphLambdaScale I_k c_k 1
      let K_Gk := posGraphCurvature I_k 3 c_k
      let h_Gk := posGraphWeakScale I_k (by decide) h0_k c_k 1 one_pos
      roughScaleRatioWeak I_k (by decide) < uniformTwoPointThreshold ∧
      roughScaleRatioStrong I_k (by decide) < 1 / 2 ∧
      RoughCD M_k (4 * R_k) 0 2 ∧ 4 * R_k < Metric.diam M_k.support / 4 ∧
      RoughCDs M_k (Real.sqrt (8 * D_k * R_k)) 0 2 ∧
      Real.sqrt (8 * D_k * R_k) < Metric.diam M_k.support / 2 ∧
      0 < K_Gk ∧
      RoughLambdaCDGen (sphericalCombSkeletonVertexMMS I_k (by decide) h0_k one_pos)
        Λ_Gk h_Gk K_Gk 2 ∧
      (I_k.combDiam : ℝ) < Λ_Gk * (Real.pi * c_k / maxEdgeLength I_k + h_Gk) ∧
      (boundaryStretchFactor I_k ≤ 2 → Λ_Gk * h_Gk < (I_k.combDiam : ℝ))) := by
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  have hunif_lt : uniformTwoPointThreshold < 1 / 4 := by
    unfold uniformTwoPointThreshold; linarith only [hsq2_lt]
  have h3_eq : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  obtain ⟨ho3, ho4⟩ := geodesicOctahedron_calibrated_benchmarks
  refine ⟨fun k ↦ ⟨⟨geodesicIcosahedron_delaunay3 k⟩,
      fun u v ↦ (geodesicIcosahedron_delaunay3 k).cotanWeight_nonneg u v,
      ⟨geodesicOctahedron_delaunay3 k⟩,
      fun u v ↦ (geodesicOctahedron_delaunay3 k).cotanWeight_nonneg u v⟩,
    ?_, ?_, ?_⟩
  · -- (b) `O_3`:
    have hB3 := (thm_calibrated_rough_curvature_v7 (geodesicOctahedron 3) (by decide)).1
    have hp3 := geodesicOctahedron_pos_graph_nonvacuity 3
    have htr3 := (cor_graph_multiplicative_rough_cd_v7 (geodesicOctahedron 3) (by decide)).2.2
      (geodesicOctahedron_zero_mem_interior 3) hp3.1 hp3.2.1 hp3.2.2.1 hp3.2.2.2.1 one_pos
    exact ⟨ho3.1, ho3.2.1, ho3.2.2.1, ho3.2.2.2.1, ho3.2.2.2.2,
      h3_eq ▸ hB3.1, hB3.2.2.2.2.2.1.1.mp ho3.2.2.2.2,
      htr3.1.2, h3_eq ▸ htr3.2.2.2.1.1, htr3.2.2.2.2.1.2, (hp3.2.2.2.2.2.1 rfl).2⟩
  · -- (c) `O_4`:
    have hB4 := (thm_calibrated_rough_curvature_v7 (geodesicOctahedron 4) (by decide)).1
    have hp4 := geodesicOctahedron_pos_graph_nonvacuity 4
    have htr4 := (cor_graph_multiplicative_rough_cd_v7 (geodesicOctahedron 4) (by decide)).2.2
      (geodesicOctahedron_zero_mem_interior 4) hp4.1 hp4.2.1 hp4.2.2.1 hp4.2.2.2.1 one_pos
    exact ⟨ho4.1, ho4.2.1, ho4.2.2.1, ho4.2.2.2.1, ho4.2.2.2.2.1, ho4.2.2.2.2.2,
      h3_eq ▸ hB4.1, hB4.2.2.2.2.2.1.1.mp (ho4.2.2.2.2.1.trans hunif_lt),
      h3_eq ▸ hB4.2.1, hB4.2.2.2.2.2.2.1.mp ho4.2.2.2.2.2,
      htr4.1.2, h3_eq ▸ htr4.2.2.2.1.1, htr4.2.2.2.2.1.2, (hp4.2.2.2.2.2.2 rfl).2⟩
  · -- (d) `I_3` and `I_4`:
    obtain ⟨_, _, _, hj3, hj4⟩ := thm_icosahedron_half_chord_table
    intro k hk
    rcases hk with rfl | rfl
    · have hB := (thm_calibrated_rough_curvature_v7 (geodesicIcosahedron 3) (by decide)).1
      have hp := geodesicIcosahedron_pos_graph_nonvacuity 3
      have htr := (cor_graph_multiplicative_rough_cd_v7 (geodesicIcosahedron 3) (by decide)).2.2
        (geodesicIcosahedron_structure 3).2.1 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 one_pos
      have hkw : roughScaleRatioWeak (geodesicIcosahedron 3) (by decide) <
          uniformTwoPointThreshold := hj3.2.2.2.2.2.2.2.2.1
      have hks : roughScaleRatioStrong (geodesicIcosahedron 3) (by decide) < 1 / 2 :=
        hj3.2.2.2.2.2.2.2.2.2
      exact ⟨hkw, hks, by simpa only [h3_eq] using hB.1,
        hB.2.2.2.2.2.1.1.mp (hkw.trans hunif_lt),
        by simpa only [h3_eq] using hB.2.1, hB.2.2.2.2.2.2.1.mp hks,
        htr.1.2, by simpa only [h3_eq] using htr.2.2.2.1.1, htr.2.2.2.2.1.2,
        hp.2.2.2.2.2.1 (by decide)⟩
    · have hB := (thm_calibrated_rough_curvature_v7 (geodesicIcosahedron 4) (by decide)).1
      have hp := geodesicIcosahedron_pos_graph_nonvacuity 4
      have htr := (cor_graph_multiplicative_rough_cd_v7 (geodesicIcosahedron 4) (by decide)).2.2
        (geodesicIcosahedron_structure 4).2.1 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 one_pos
      have hkw : roughScaleRatioWeak (geodesicIcosahedron 4) (by decide) <
          uniformTwoPointThreshold := hj4.2.2.2.2.2.2.2.2.1
      have hks : roughScaleRatioStrong (geodesicIcosahedron 4) (by decide) < 1 / 2 :=
        hj4.2.2.2.2.2.2.2.2.2
      exact ⟨hkw, hks, by simpa only [h3_eq] using hB.1,
        hB.2.2.2.2.2.1.1.mp (hkw.trans hunif_lt),
        by simpa only [h3_eq] using hB.2.1, hB.2.2.2.2.2.2.1.mp hks,
        htr.1.2, by simpa only [h3_eq] using htr.2.2.2.1.1, htr.2.2.2.2.1.2,
        hp.2.2.2.2.2.1 (by decide)⟩

/-! ### 5. Gate `L7` (v): 3D/4D Prolate Spheroids `E_3, E_4`, Linear-Objective & Median-Shell -/

/-- **Gate `L7` (v) Part A (`check_v7_prolate_3d_4d_benchmarks_and_calibrated_cd`)**:
certifies exact `qRotSO3 ∈ SO(3)` orthogonality and `thm_calibrated_rough_curvature_v7` calibrated
non-vacuity on `prolateSpheroidHex3` (`E_3(8, 23)` Weak `†`, `E_3(20, 59)` Weak+Strong `†` in
`d = 3, N = 2`) and `prolateSpheroidIco4` (`E_4(10, 29)` Weak `†`, `E_4(24, 71)` Weak+Strong `†` in
`d = 4, N = 3`), together with `MainTheorem B(5)` and `cor_spherical_proj_consequences` at
`K_S = 2 > 0, N = 3` in dimension `d = 4`. -/
theorem check_v7_prolate_3d_4d_benchmarks_and_calibrated_cd :
    -- (a) Exact rational `SO(3)` slice rotation matrix `qRotSO3`
    (qRotSO3ᵀ * qRotSO3 = 1 ∧ qRotSO3 * qRotSO3ᵀ = 1 ∧ Matrix.det qRotSO3 = 1) ∧
    -- (b) `E_3(8, 23)` (`N_V = 140`, Weak `†` in `d = 3, N = 2`)
    (let P₁ := prolateSpheroidHex3 8 23 (by norm_num) (by decide)
      let M₁ := boundaryVertexMMS P₁ (by decide)
      let R₁ := boundaryVoronoiRadius P₁ (by decide)
      Fintype.card P₁.Vertex = 140 ∧ 16 ≤ vertexBoundaryDiam P₁ (by decide) ∧ R₁ ≤ 4 / 5 ∧
      roughScaleRatioWeak P₁ (by decide) < uniformTwoPointThreshold ∧
      RoughCD M₁ (4 * R₁) 0 2 ∧ 4 * R₁ < Metric.diam M₁.support / 4) ∧
    -- (c) `E_3(20, 59)` (`N_V = 356`, Weak+Strong `†` in `d = 3, N = 2`)
    (let P₂ := prolateSpheroidHex3 20 59 (by norm_num) (by decide)
      let M₂ := boundaryVertexMMS P₂ (by decide)
      let R₂ := boundaryVoronoiRadius P₂ (by decide)
      let D₂ := vertexBoundaryDiam P₂ (by decide)
      Fintype.card P₂.Vertex = 356 ∧ 40 ≤ D₂ ∧ R₂ ≤ 4 / 5 ∧
      roughScaleRatioWeak P₂ (by decide) < uniformTwoPointThreshold ∧
      roughScaleRatioStrong P₂ (by decide) < 1 / 2 ∧
      RoughCD M₂ (4 * R₂) 0 2 ∧ 4 * R₂ < Metric.diam M₂.support / 4 ∧
      RoughCDs M₂ (Real.sqrt (8 * D₂ * R₂)) 0 2 ∧
      Real.sqrt (8 * D₂ * R₂) < Metric.diam M₂.support / 2) ∧
    -- (d) `E_4(10, 29)` (`N_V = 350`, Weak `†` in `d = 4, N = 3`)
    (let Q₁ := prolateSpheroidIco4 10 29 (by norm_num) (by decide)
      let M₁' := boundaryVertexMMS Q₁ (by decide)
      let R₁' := boundaryVoronoiRadius Q₁ (by decide)
      Fintype.card Q₁.Vertex = 350 ∧ 20 ≤ vertexBoundaryDiam Q₁ (by decide) ∧ R₁' ≤ 19 / 20 ∧
      roughScaleRatioWeak Q₁ (by decide) < uniformTwoPointThreshold ∧
      RoughCD M₁' (4 * R₁') 0 3 ∧ 4 * R₁' < Metric.diam M₁'.support / 4) ∧
    -- (e) `E_4(24, 71)` (`N_V = 854`, Weak+Strong `†` in `d = 4, N = 3` + positive `K_S = 2`)
    (let Q₂ := prolateSpheroidIco4 24 71 (by norm_num) (by decide)
      let M₂' := boundaryVertexMMS Q₂ (by decide)
      let R₂' := boundaryVoronoiRadius Q₂ (by decide)
      let D₂' := vertexBoundaryDiam Q₂ (by decide)
      let h0 := (prolateSpheroidIco4_structure 24 71 (by norm_num) (by decide)).1
      let M_S := sphericalVertexMMS Q₂ (by decide) h0 one_pos
      let R_S := sphericalVoronoiRadius Q₂ (by decide) h0 one_pos
      Fintype.card Q₂.Vertex = 854 ∧ 48 ≤ D₂' ∧ R₂' ≤ 19 / 20 ∧
      roughScaleRatioWeak Q₂ (by decide) < uniformTwoPointThreshold ∧
      roughScaleRatioStrong Q₂ (by decide) < 1 / 2 ∧
      RoughCD M₂' (4 * R₂') 0 3 ∧ 4 * R₂' < Metric.diam M₂'.support / 4 ∧
      RoughCDs M₂' (Real.sqrt (8 * D₂' * R₂')) 0 3 ∧
      Real.sqrt (8 * D₂' * R₂') < Metric.diam M₂'.support / 2 ∧
      RoughCD M_S (4 * R_S) 2 3 ∧
      RoughCDs M_S (Real.sqrt (8 * Real.pi * 1 * R_S)) 2 3 ∧
      Metric.diam M_S.support ≤ Real.pi * 1 + Real.sqrt (8 * Real.pi * 1 * R_S)) := by
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  have hunif_lt : uniformTwoPointThreshold < 1 / 4 := by
    unfold uniformTwoPointThreshold; linarith only [hsq2_lt]
  have h3_eq : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have h4_eq : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  have hK4_eq : (((4 : ℕ) : ℝ) - 2) / (1 : ℝ) ^ 2 = 2 := by norm_num
  obtain ⟨he3_1, he3_2⟩ := prolateSpheroidHex3_calibrated_benchmarks
  obtain ⟨he4_1, he4_2⟩ := prolateSpheroidIco4_calibrated_benchmarks
  have hB3_1 := (thm_calibrated_rough_curvature_v7
    (prolateSpheroidHex3 8 23 (by norm_num) (by decide)) (by decide)).1
  have hB3_2 := (thm_calibrated_rough_curvature_v7
    (prolateSpheroidHex3 20 59 (by norm_num) (by decide)) (by decide)).1
  have hB4_1 := (thm_calibrated_rough_curvature_v7
    (prolateSpheroidIco4 10 29 (by norm_num) (by decide)) (by decide)).1
  have hB4_2_full := thm_calibrated_rough_curvature_v7
    (prolateSpheroidIco4 24 71 (by norm_num) (by decide)) (by decide)
  have hB4_2 := hB4_2_full.1
  have h0_4 := (prolateSpheroidIco4_structure 24 71 (by norm_num) (by decide)).1
  have hS4_2 := hB4_2_full.2 h0_4 one_pos
  have hcor_S4 := cor_spherical_proj_consequences
    (prolateSpheroidIco4 24 71 (by norm_num) (by decide)) (by decide) h0_4 one_pos
  have hcd_S4 : RoughCD
      (sphericalVertexMMS (prolateSpheroidIco4 24 71 (by norm_num) (by decide))
        (by decide) h0_4 one_pos)
      (4 * sphericalVoronoiRadius (prolateSpheroidIco4 24 71 (by norm_num) (by decide))
        (by decide) h0_4 one_pos) 2 3 := by
    have h := hS4_2.2.2.2.2.2.1
    rwa [hK4_eq, h4_eq] at h
  have hcds_S4 : RoughCDs
      (sphericalVertexMMS (prolateSpheroidIco4 24 71 (by norm_num) (by decide))
        (by decide) h0_4 one_pos)
      (Real.sqrt (8 * Real.pi * 1 *
        sphericalVoronoiRadius (prolateSpheroidIco4 24 71 (by norm_num) (by decide))
          (by decide) h0_4 one_pos)) 2 3 := by
    have h := hS4_2.2.2.2.2.2.2.2.2.2.1
    rwa [hK4_eq, h4_eq] at h
  exact ⟨⟨qRotSO3_transpose_mul_self, qRotSO3_mul_transpose_self, qRotSO3_det⟩,
    ⟨he3_1.1, he3_1.2.1, he3_1.2.2.1, he3_1.2.2.2,
      h3_eq ▸ hB3_1.1, hB3_1.2.2.2.2.2.1.1.mp (he3_1.2.2.2.trans hunif_lt)⟩,
    ⟨he3_2.1, he3_2.2.1, he3_2.2.2.1, he3_2.2.2.2.1, he3_2.2.2.2.2,
      h3_eq ▸ hB3_2.1, hB3_2.2.2.2.2.2.1.1.mp (he3_2.2.2.2.1.trans hunif_lt),
      h3_eq ▸ hB3_2.2.1, hB3_2.2.2.2.2.2.2.1.mp he3_2.2.2.2.2⟩,
    ⟨he4_1.1, he4_1.2.1, he4_1.2.2.1, he4_1.2.2.2,
      h4_eq ▸ hB4_1.1, hB4_1.2.2.2.2.2.1.1.mp (he4_1.2.2.2.trans hunif_lt)⟩,
    ⟨he4_2.1, he4_2.2.1, he4_2.2.2.1, he4_2.2.2.2.1, he4_2.2.2.2.2,
      h4_eq ▸ hB4_2.1, hB4_2.2.2.2.2.2.1.1.mp (he4_2.2.2.2.1.trans hunif_lt),
      h4_eq ▸ hB4_2.2.1, hB4_2.2.2.2.2.2.2.1.mp he4_2.2.2.2.2,
      hcd_S4, hcds_S4, hcor_S4.2.2.2.2.2.1⟩⟩

/-- **Gate `L7` (v) Part B (`check_v7_linear_objective_and_median_shell`)**:
concrete instantiations of:
1. `cor_linear_objective_subgaussian_concentration` in BOTH `d = 3` (`geodesicOctahedron 4`) and
   `d = 4` (`prolateSpheroidIco4 24 71`, `R_out = 24`, unit objective `c = !₂[0, 0, 0, 1]`),
   exercising Lipschitz pullback, sub-Gaussian MGF, two-sided Chernoff tail, and Marton median
   concentration;
2. `prop_rough_cd_median_shell_expander`: exact `medianShellT0 1 4 = 2 ^ (-(17 / 2))` and
   `medianShellCStar 1 4 = 2 ^ (-39)`, concrete skewed two-point witness
   `asymTwoPointMMS 1 (2 ^ (-40 : ℤ))` at `(D = 1, Λ = 1, N = 3, h = 2 ^ (-9 : ℤ))` refuting
   sub-median `RoughLambdaCD` while satisfying `RoughCD ... (1 / 4) 0 3`, and concrete finite
   `1`-vertex expander shell decay on `(regularSimplex 3 _).oneSkeleton`. -/
theorem check_v7_linear_objective_and_median_shell :
    -- (a) `cor_linear_objective_subgaussian_concentration` on `geodesicOctahedron 4` (`d = 3`)
    (let O₄ := geodesicOctahedron 4
      let c₄ := octInballRadius 4
      let h0 := geodesicOctahedron_zero_mem_interior 4
      let c_vec : Euc 3 := WithLp.toLp 2 ![1, 0, 0]
      let M_S := sphericalVertexMMS O₄ (by decide) h0 one_pos
      let R_S := sphericalVoronoiRadius O₄ (by decide) h0 one_pos
      let φ := sphericalLinearObjective O₄ (by decide) h0 one_pos c_vec
      let err := 4 * (R_S / 1) * (1 ^ 2 / c₄) * ‖c_vec‖
      (∀ u w, |φ u - φ w| ≤ ((1 ^ 2 / (1 * c₄)) * ‖c_vec‖) * dist u w) ∧
      ∀ {s : ℝ}, 0 ≤ s →
        (M_S.reference {u | err + s ≤ |φ u - ∫ z, φ z ∂M_S.reference|}).toReal ≤
          2 * Real.exp (-((((3 : ℕ) : ℝ) - 2) * c₄ ^ 2 * s ^ 2) / (2 * 1 ^ 4 * ‖c_vec‖ ^ 2))) ∧
    -- (b) `cor_linear_objective_subgaussian_concentration` on `prolateSpheroidIco4 24 71` (`d = 4`)
    (let Q₂ := prolateSpheroidIco4 24 71 (by norm_num) (by decide)
      let h0 := (prolateSpheroidIco4_structure 24 71 (by norm_num) (by decide)).1
      let r_in := minInscribedSupport Q₂ (by decide) h0
      let c_vec : Euc 4 := WithLp.toLp 2 ![0, 0, 0, 1]
      let M_S := sphericalVertexMMS Q₂ (by decide) h0 one_pos
      let R_S := sphericalVoronoiRadius Q₂ (by decide) h0 one_pos
      let φ := sphericalLinearObjective Q₂ (by decide) h0 one_pos c_vec
      let err := 4 * (R_S / 1) * ((24 : ℝ) ^ 2 / r_in) * ‖c_vec‖
      0 < r_in ∧ r_in ≤ 24 ∧ ‖c_vec‖ = 1 ∧
      (∀ u w, |φ u - φ w| ≤ (((24 : ℝ) ^ 2 / (1 * r_in)) * ‖c_vec‖) * dist u w) ∧
      (∀ {ξ : ℝ}, 0 < ξ →
        ∫ u, Real.exp (ξ * φ u) ∂M_S.reference ≤
          Real.exp (ξ * ∫ u, φ u ∂M_S.reference +
            (24 : ℝ) ^ 4 * ‖c_vec‖ ^ 2 / (2 * (((4 : ℕ) : ℝ) - 2) * r_in ^ 2) * ξ ^ 2 +
            err * ξ)) ∧
      (∀ {s : ℝ}, 0 ≤ s →
        (M_S.reference {u | err + s ≤ |φ u - ∫ z, φ z ∂M_S.reference|}).toReal ≤
          2 * Real.exp (-((((4 : ℕ) : ℝ) - 2) * r_in ^ 2 * s ^ 2) /
            (2 * (24 : ℝ) ^ 4 * ‖c_vec‖ ^ 2))) ∧
      (∀ {med s : ℝ},
        1 / 2 ≤ (M_S.reference {u | φ u ≤ med}).toReal → 0 < s →
        (M_S.reference {u | med + s ≤ φ u}).toReal ≤
          Real.exp (-((((4 : ℕ) : ℝ) - 2) / 2) *
            (max 0 (r_in * s / ((24 : ℝ) ^ 2 * ‖c_vec‖) - 8 * R_S / 1 -
              Real.sqrt (2 * Real.log 2 / (((4 : ℕ) : ℝ) - 2)))) ^ 2))) ∧
    -- (c) `prop_rough_cd_median_shell_expander`: `c_*(1, 4) = 2 ^ (-39)` & skewed 2-point sharpness
    (medianShellT0 1 4 = (2 : ℝ) ^ (-(17 / 2 : ℝ)) ∧
      medianShellCStar 1 4 = (2 : ℝ) ^ (-39 : ℤ) ∧
      (let M_asym := asymTwoPointMMS 1 ((2 : ℝ) ^ (-40 : ℤ));
        medianRadius M_asym.reference (twoPt₀ 1) = 1 ∧
        (M_asym.reference (Metric.closedBall (twoPt₀ 1) (1 / 2))).toReal =
          (2 : ℝ) ^ (-40 : ℤ) ∧
        ¬ RoughLambdaCD M_asym 1 ((2 : ℝ) ^ (-9 : ℤ)) 3 ∧
        RoughLambdaCD M_asym 1 (1 / 4) 3 ∧
        RoughCD M_asym (1 / 4) 0 3) ∧
      (let T₃ := regularSimplex 3 (by decide)
        let G := T₃.oneSkeleton
        IsVertexExpander G 1 ∧
        ∀ x₀ : GraphPathVertex G,
          let m_u := uniformFiniteMeasure (GraphPathVertex G)
          let R := medianRadius m_u x₀
          let k₀ := Nat.ceil (R / 2)
          (m_u (Metric.closedBall x₀ (R / 2))).toReal ≤
            min ((2 : ℝ) ^ (-(k₀ : ℤ))) ((1 / 2 : ℝ) * (2 : ℝ) ^ (1 - (k₀ : ℤ))))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (a) `geodesicOctahedron 4` (`d = 3`):
    have hp4 := geodesicOctahedron_pos_graph_nonvacuity 4
    have hlin := cor_linear_objective_subgaussian_concentration
      (geodesicOctahedron 4) (by decide) (geodesicOctahedron_zero_mem_interior 4)
      hp4.1 hp4.2.1 hp4.2.2.1 hp4.2.2.2.1 one_pos (WithLp.toLp 2 ![1, 0, 0])
    exact ⟨hlin.1, fun hs ↦ (hlin.2.2.1 hs).2⟩
  · -- (b) `prolateSpheroidIco4 24 71` (`d = 4`):
    set Q₂ := prolateSpheroidIco4 24 71 (by norm_num) (by decide)
    have h0 := (prolateSpheroidIco4_structure 24 71 (by norm_num) (by decide)).1
    set r_in := minInscribedSupport Q₂ (by decide) h0
    have hr_pos : 0 < r_in := minInscribedSupport_pos Q₂ (by decide) h0
    have hr_sub := closedBall_minInscribedSupport_subset Q₂ (by decide) h0
    -- Prove `Q₂.carrier ⊆ Metric.closedBall 0 24`:
    have hsub_out : Q₂.carrier ⊆ Metric.closedBall (0 : Euc 4) 24 := by
      have hstr := mkProlatePolytope_structure 24 71 (by norm_num) (by decide)
        (icoRotSliceUnit 71) (icoRotSliceUnit_props 71 (by decide)).1
        (icoRotSliceUnit_props 71 (by decide)).2.1
        ⟨icoInballRadius 0, (geodesicIcosahedron_pos_graph_nonvacuity 0).1,
          (icoRotSliceUnit_props 71 (by decide)).2.2.1⟩
      intro x hx
      have hq : prolateQuad 24 x ≤ 1 := hstr.2.1 hx
      obtain ⟨_, _, _, _, _, _, _, hnorm_sq⟩ := @prolateSlice_props 3
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq_le : ‖x‖ ^ 2 ≤ (24 : ℝ) ^ 2 := by
        rw [hnorm_sq x]
        dsimp [prolateQuad] at hq
        nlinarith [sq_nonneg ‖prolateSliceHead x‖]
      exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp hsq_le
    obtain ⟨v₀⟩ := Q₂.vertex_nonempty (by decide)
    have hrin_le : r_in ≤ 24 := by
      have h1 := hr_sub.2 (vertexBoundaryPoint Q₂ (by decide) v₀)
      have h2 : v₀.1 ∈ Metric.closedBall (0 : Euc 4) 24 := hsub_out v₀.2.1
      rw [Metric.mem_closedBall, dist_zero_right] at h2
      exact h1.trans h2
    let c_vec : Euc 4 := WithLp.toLp 2 ![0, 0, 0, 1]
    have hc_norm : ‖c_vec‖ = 1 := by
      have hsq : ‖c_vec‖ ^ 2 = 1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
        dsimp [c_vec]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hc_ne : c_vec ≠ 0 := fun h ↦ by rw [h, norm_zero] at hc_norm; norm_num at hc_norm
    have hlin := cor_linear_objective_subgaussian_concentration Q₂ (by decide) h0
      hr_pos hrin_le hr_sub.1 hsub_out one_pos c_vec
    exact ⟨hr_pos, hrin_le, hc_norm, hlin.1, fun hξ ↦ hlin.2.1 hξ,
      fun hs ↦ (hlin.2.2.1 hs).2, fun hmed hs ↦ hlin.2.2.2 hc_ne hmed hs⟩
  · -- (c) `prop_rough_cd_median_shell_expander`:
    have hp26 := prop_rough_cd_median_shell_expander.{0, 0, 0}
    have ht0_13 : medianShellT0 1 3 = (2 : ℝ) ^ (-(17 / 2 : ℝ)) := by
      have hN3 : medianShellN 3 = medianShellN 4 := by
        dsimp [medianShellN]; norm_num
      unfold medianShellT0
      rw [hN3]
      exact hp26.1.1
    have hc_13 : medianShellCStar 1 3 = (2 : ℝ) ^ (-39 : ℤ) := by
      unfold medianShellCStar
      rw [ht0_13, show medianShellN 3 = 4 by dsimp [medianShellN]; norm_num]
      have h4 : medianShellN 4 = 4 := by dsimp [medianShellN]; norm_num
      have h := hp26.1.2
      unfold medianShellCStar at h
      rwa [hp26.1.1, h4] at h
    have hh_le : (2 : ℝ) ^ (-9 : ℤ) ≤ medianShellT0 1 3 * 1 * 1 := by
      rw [ht0_13, mul_one, mul_one, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have hε_pos : (0 : ℝ) < (2 : ℝ) ^ (-40 : ℤ) := by positivity
    have hε_lt : (2 : ℝ) ^ (-40 : ℤ) < medianShellCStar 1 3 := by
      rw [hc_13]
      exact zpow_lt_zpow_right₀ one_lt_two (by omega)
    have h2pt := hp26.2.2.1 one_pos
    have h2pt_fail := h2pt.1 le_rfl (by norm_num : (1 : ℝ) ≤ 3) (by positivity) hh_le hε_pos hε_lt
    have h2pt_hold := h2pt.2 (by norm_num : (1 : ℝ) ≤ 3) hε_pos hε_lt
    -- Concrete `1`-vertex expander `(regularSimplex 3 _).oneSkeleton` (`K_4`, `4` vertices):
    set T₃ := regularSimplex 3 (by decide)
    have hcard_T3 : Fintype.card T₃.Vertex = 4 := regularSimplex_card_vertex 3 (by decide)
    have hadj_all : ∀ {u v : T₃.Vertex}, u ≠ v → T₃.oneSkeleton.Adj u v := by
      have hdeg3 : ∀ u : T₃.Vertex, 3 ≤ T₃.oneSkeleton.degree u :=
        SimpleGraph.IsThreeConnected.three_le_degree T₃.oneSkeleton_isThreeConnected
      intro u v huv
      by_contra hnot
      have hsub : T₃.oneSkeleton.neighborFinset u ⊆ (Finset.univ.erase u).erase v := by
        intro w hw
        have hadj_uw := (T₃.oneSkeleton.mem_neighborFinset u w).mp hw
        exact Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ hadj_uw),
          Finset.mem_erase.mpr ⟨hadj_uw.ne', Finset.mem_univ w⟩⟩
      have hc_nb : T₃.oneSkeleton.degree u ≤ ((Finset.univ.erase u).erase v).card :=
        Finset.card_le_card hsub
      have hu_in : u ∈ (Finset.univ : Finset T₃.Vertex) := Finset.mem_univ u
      have hv_in : v ∈ (Finset.univ : Finset T₃.Vertex).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem hu_in,
        Finset.card_univ, hcard_T3] at hc_nb
      have := hdeg3 u; omega
    have hexp_T3 : IsVertexExpander T₃.oneSkeleton 1 := by
      intro S hS
      rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
      · simp
      · have hcard_le2 : S.card ≤ 2 := by
          rw [hcard_T3] at hS
          push_cast at hS
          exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith only [hS])
        have hbd_eq : graphVertexBoundary T₃.oneSkeleton S = Finset.univ \ S := by
          ext v
          simp only [graphVertexBoundary, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          exact ⟨fun h ↦ h.1, fun hv_not ↦ ⟨hv_not, u₀, hu₀,
            hadj_all (fun h ↦ hv_not (h ▸ hu₀))⟩⟩
        rw [hbd_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_T3, one_mul]
        have hle : S.card ≤ 4 - S.card := by omega
        exact_mod_cast hle
    let G_path : SimpleGraph (GraphPathVertex T₃.oneSkeleton) := T₃.oneSkeleton
    have hconn_p : G_path.Connected := T₃.oneSkeleton_connected
    have hc3_p : 3 ≤ Fintype.card (GraphPathVertex T₃.oneSkeleton) := by
      change 3 ≤ Fintype.card T₃.Vertex; omega
    have hdist_p : ∀ u v : GraphPathVertex T₃.oneSkeleton, dist u v = (G_path.dist u v : ℝ) :=
      fun u v ↦ GraphPathVertex.dist_eq_of_connected T₃.oneSkeleton_connected u v
    have hexp_bound := (hp26.2.2.2.1 G_path hconn_p hc3_p hdist_p one_pos hexp_T3).1
    refine ⟨hp26.1.1, hp26.1.2,
      ⟨h2pt_fail.1, h2pt_fail.2.1, h2pt_fail.2.2, h2pt_hold.1, h2pt_hold.2.1⟩,
      hexp_T3, fun x₀ ↦ ?_⟩
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hexp_bound x₀

/-! ### 6. Gate `L7` (vi): `geodesicIcosahedron 32` (`I_{32}`) Sharp Dimension Optimality -/

/-- **Gate `L7` (vi) (`check_v7_I32_dimension_optimality_and_mainTheoremB`)**:
certifies that `P₃₂ := geodesicIcosahedron 32` simultaneously satisfies
`RoughCD (boundaryVertexMMS P₃₂ _) (4 * R₃₂) 0 2` (by `thm_calibrated_rough_curvature_v7` Part 1,
with `4 * R₃₂ < diam / 4`) AND refutes `RoughCD (boundaryVertexMMS P₃₂ _) (4 * R₃₂) 0 (3 / 2)`
(and `N = 1` and all `N ∈ [1, 3 / 2]`) by `thm_I32_dimension_optimality_witness`. -/
theorem check_v7_I32_dimension_optimality_and_mainTheoremB :
    let P₃₂ := geodesicIcosahedron 32
    let R₃₂ := boundaryVoronoiRadius P₃₂ (by decide)
    let M₃₂ := boundaryVertexMMS P₃₂ (by decide)
    R₃₂ ≤ (17787 : ℝ) / 10 ^ 14 ∧
    RoughCD M₃₂ (4 * R₃₂) 0 2 ∧
    ¬ RoughCD M₃₂ (4 * R₃₂) 0 (3 / 2) ∧
    ¬ RoughCD M₃₂ (4 * R₃₂) 0 1 ∧
    (∀ N ∈ Set.Icc (1 : ℝ) (3 / 2), ¬ RoughCD M₃₂ (4 * R₃₂) 0 N) := by
  have hw := thm_I32_dimension_optimality_witness
  have hB32 := (thm_calibrated_rough_curvature_v7 (geodesicIcosahedron 32) (by decide)).1.1
  have h3_eq : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  exact ⟨hw.2.1.1, h3_eq ▸ hB32, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2⟩

end Checks

end
