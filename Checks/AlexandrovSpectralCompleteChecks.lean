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

public import Checks.AlexandrovSpectralV7Checks
public import RoughRicciPolytopes.Spectral.BobenkoSpringbornExistence
public import RoughRicciPolytopes.RoughTransport.V7AuditCompletions
public import RoughRicciPolytopes.Families.RegularDiametersAndV7Refinements
public import RoughRicciPolytopes.Midsphere3.ExplicitRingAndCircumradius
public import RoughRicciPolytopes.Midsphere3.SphericalIsoperimetry
public import RoughRicciPolytopes.Midsphere3.CombinatorialLogTau
public import RoughRicciPolytopes.Midsphere3.KrawczykIntervalCert
public import RoughRicciPolytopes.Midsphere3.CanonicalI2I3Witness
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Complete Anti-Vacuity & Non-Vacuity Witness Suite (`Checks/AlexandrovSpectralCompleteChecks.lean`)

This module provides kernel-verified concrete witnesses (zero `sorry`, zero `native_decide`, zero
`True` placeholders, all axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`) covering all
five verification suites across Waves `W1`–`W4`:

1. **Suite 1 — Unconditional Bobenko–Springborn Existence, Triangle FEM & Surface Spectral
   Transfer**:
   - Unconditional `exists_intrinsicDelaunay3` on non-simplicial `Cube3` (`¬ IsSimplicialPolytope`)
     and simplicial `canonicalIcosahedronI1`, `geodesicIcosahedron 3`, `geodesicOctahedron 3`;
   - `lem_triangle_fem_identities` and `prop_surface_spectral_transfer` on concrete polytopes
     (`Cube3`, `canonicalIcosahedronI1`, plus a regular equilateral triangle);
   - `icosahedronI0_cotan_and_routed_gap` (exact cotangent gap `2` and routed gap `4` on `I_0`).
2. **Suite 2 — MainTheorem A (`thm_canonical_midsphere_ring_circumradius`), Fibonacci Ring
   Constants & Table 1 (`A_3, A_4, A_8, A_16`)**:
   - Exact Fibonacci Ring Lemma denominators `Nat.fib (2 * k - 3) - 1 = 1, 4, 12, 33` at
     `k = 3, 4, 5, 6` and `xMinExplicit` positivity;
   - Unconditional Part 3 (`C.canCircumradius ≤ rMaxBoundedDegree δ₀`, no `R₀` hypothesis) on
     `canonicalIcosahedronI1`, `canonicalIcosahedronI2`, `canonicalIcosahedronI3`, and
     `canonicalStackedAntiprism L`;
   - Exact Table 1 evaluations for `A_3, A_4, A_8, A_16`: `N_V = 9, 12, 24, 48`,
     `R_can = 2, √2, √2, √2`, and exact packing distortion `τ = 5, 9, 881, 8459361`.
3. **Suite 3 — MainTheorem B (`thm_combinatorial_log_tau`), MainTheorem C
   (`thm_canonical_spectral_bounds`), Remark 13 & Example 14**:
   - Concrete witnesses for `spherical_isoperimetric_polygon` and `lem_cycle_cap_isoperimetric`
     on the equatorial 4-cycle of `canonicalBipyramid 4`;
   - `thm_combinatorial_log_tau` (Parts 1 & 2), `thm_canonical_spectral_bounds` (Parts 1–3
     including unconditional `cConfUncond` and tighter `cConfExplicit`),
     `rem_diaconis_stroock_comparison_sharp` on `P_can(I_1)`, and
     `ex_canonical_sharpness_trichotomy` across `B_4, B_6`, `A_3, A_4`, and
     `H_{2,2}, H_{4,3}, H_{10,10}`.
4. **Suite 4 — Proposition 17 (`prop_canonical_I2_I3_interval`), Table 2, Remark 18 & V7
   Corollary 17 on `P_can(I_2), P_can(I_3)`**:
   - Complete witness bundle for both `canonicalIcosahedronI2` (`N_V = 162, |E| = 480, n_F = 320`)
     and `canonicalIcosahedronI3` (`N_V = 642, |E| = 1920, n_F = 1280`), Table 2 `< 10^{-14}`
     enclosures, and `rem_icosahedron_conformal_cone` ratios `(1.137, 1.139)` / `(1.155, 1.157)`.
5. **Suite 5 — Remark 20, Theorem 21 (Exact All-$d$ Open Problem 4 Resolution) & Audit-§4
   Completions**:
   - `rem_octahedron_subdivision_degeneration` on `O_1 .. O_5`;
   - `thm_regular_intrinsic_diameters` and `thm_regular_intrinsic_diameters_exact_all_dim` at
     `d = 3, 4, 5` for `Q_d, β_d, T_d`;
   - `thm_realization_invariants_v7` at `d = 3, 4, 5`;
   - `geodesicIcosahedron_ball_measure_sandwich_sharp` (`c_k^{-3}` at `I_{32}`);
   - `geodesicIcosahedron_pos_graph_nonvacuity_uncond` (`I_3, I_4`) and
     `geodesicOctahedron_pos_graph_nonvacuity_uncond` (`O_3, O_4`);
   - Non-vacuous instantiations of Audit §4.2 (`RoughLambdaCDGenOpt`), Audit §4.6
     (`thm_BS_B_positive_consequences_p2` without `IsBounded`), and Audit §4.7
     (`thm_BS_sturm_limit_stability` on both non-constant `I_k → S^2` and positive-curvature
     compact converging sequences).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology RoughRicciPolytopes
open scoped Classical ENNReal NNReal BigOperators RealInnerProductSpace Sym2

namespace Checks

/-! ### 1. Suite 1: Unconditional Bobenko–Springborn Existence, Triangle FEM & Surface Transfer -/

/-- `Cube3` has `12` edges and is strictly non-simplicial (`3 * 8 - 6 = 18 ≠ 12`). -/
private theorem cube3_edges_and_not_simplicial :
    Fintype.card Cube3.Vertex = 8 ∧
    Cube3.oneSkeleton.edgeFinset.card = 12 ∧
    ¬ IsSimplicialPolytope Cube3 := by
  have hcardV : Fintype.card Cube3.Vertex = 8 := by
    simpa using hypercube_card_vertex 3 (by decide)
  have hdeg3 : ∀ v : Cube3.Vertex, Cube3.oneSkeleton.degree v = 3 := by
    intro v
    set e := cubeVertexEquiv 3 (by decide)
    let σ : Fin 3 → Bool := e.symm v
    have hv : v = e σ := (e.apply_symm_apply v).symm
    rw [hv, SimpleGraph.degree]
    have hcard_eq :
        (Cube3.oneSkeleton.neighborFinset (e σ)).card =
          (Finset.univ.filter fun τ : Fin 3 → Bool ↦
            (Finset.univ.filter fun i : Fin 3 ↦ σ i ≠ τ i).card = 1).card := by
      refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_
      · intro w hw
        have hadj : Cube3.oneSkeleton.Adj (e σ) (e (e.symm w)) := by
          simpa [e.apply_symm_apply] using (Cube3.oneSkeleton.mem_neighborFinset _ _).mp hw
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hypercube_adj_iff_card_diff_eq_one 3 (by decide) σ _).mp hadj⟩
      · intro w₁ _ w₂ _ h
        exact e.symm.injective h
      · intro τ hτ
        have hdiff := (Finset.mem_filter.mp hτ).2
        have hadj := (hypercube_adj_iff_card_diff_eq_one 3 (by decide) σ τ).mpr hdiff
        exact ⟨e τ, (Cube3.oneSkeleton.mem_neighborFinset _ _).mpr hadj, e.symm_apply_apply τ⟩
    rw [hcard_eq]
    exact (by decide : ∀ s : Fin 3 → Bool,
      (Finset.univ.filter fun t : Fin 3 → Bool ↦
        (Finset.univ.filter fun i : Fin 3 ↦ s i ≠ t i).card = 1).card = 3) σ
  have hshake := Cube3.oneSkeleton.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg3] at hshake
  rw [Finset.sum_const, Finset.card_univ, hcardV, smul_eq_mul] at hshake
  have hcardE : Cube3.oneSkeleton.edgeFinset.card = 12 := by omega
  have hnotSimp : ¬ IsSimplicialPolytope Cube3 := by
    intro hSimp
    have hE := (simplicial_polytope3_euler Cube3 hSimp).2.2
    omega
  exact ⟨hcardV, hcardE, hnotSimp⟩

/-- Explicit unit-edge equilateral triangle `σ_eq : EuclideanSimplex 3` in `Euc 2`. -/
def equilateralTriangle2D : EuclideanSimplex 3 where
  one_le_dim := by decide
  vertex := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![(1 : ℝ) / 2, Real.sqrt 3 / 2]]
  affineIndependent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
      Fintype.linearIndependent_iff]
    intro g hg i
    have hpair : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [hpair, Finset.sum_pair (by decide)] at hg
    have h0 := congrArg (fun z : Euc 2 ↦ z 0) hg
    have h1 := congrArg (fun z : Euc 2 ↦ z 1) hg
    simp only [vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_zero, mul_zero, zero_add, mul_one] at h0 h1
    have hsq3 : Real.sqrt 3 / 2 ≠ 0 := by positivity
    have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp h1).resolve_right hsq3
    have hg1 : g ⟨1, by decide⟩ = 0 := by rw [hg2, zero_mul, add_zero] at h0; exact h0
    rcases i with ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · exact hg1
    · exact hg2

/-- `equilateralTriangle2D` is a regular Euclidean triangle of side length `1`. -/
private theorem equilateralTriangle2D_isRegular : IsRegularSimplex equilateralTriangle2D := by
  refine ⟨1, one_pos, fun i j hij ↦ ?_⟩
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖equilateralTriangle2D.vertex i - equilateralTriangle2D.vertex j‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
    | 0, 1 | 1, 0 =>
      simp [equilateralTriangle2D]
    | 0, 2 | 2, 0 | 1, 2 | 2, 1 =>
      simp only [equilateralTriangle2D, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring_nf; rw [hs3]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- **Suite 1 (`check_suite1_bobenko_springborn_fem_and_surface_transfer`)**:
concrete witness suite for:
1. Unconditional Bobenko–Springborn `exists_intrinsicDelaunay3` on non-simplicial `Cube3`
   (`¬ IsSimplicialPolytope Cube3`) and simplicial `canonicalIcosahedronI1`,
   `geodesicIcosahedron 3`, `geodesicOctahedron 3`;
2. `lem_triangle_fem_identities` on pulling-triangulation cells of `Cube3` and
   `canonicalIcosahedronI1` plus `equilateralTriangle2D` (inhabiting `IsRegularSimplex`);
3. `prop_surface_spectral_transfer` on `Cube3` and `canonicalIcosahedronI1` (including the
   simplicial specialization `routingLoad = 1`);
4. `icosahedronI0_cotan_and_routed_gap` (exact cotangent gap `2` and routed gap `4` on `I_0`). -/
theorem check_suite1_bobenko_springborn_fem_and_surface_transfer :
    -- (a) Unconditional `exists_intrinsicDelaunay3` on non-simplicial & simplicial polytopes
    (¬ IsSimplicialPolytope Cube3 ∧
      Fintype.card Cube3.Vertex = 8 ∧
      Cube3.oneSkeleton.edgeFinset.card = 12 ∧
      Nonempty (IntrinsicDelaunay3 Cube3) ∧
      IsSimplicialPolytope canonicalIcosahedronI1 ∧
      Nonempty (IntrinsicDelaunay3 canonicalIcosahedronI1) ∧
      IsSimplicialPolytope (geodesicIcosahedron 3) ∧
      Nonempty (IntrinsicDelaunay3 (geodesicIcosahedron 3)) ∧
      IsSimplicialPolytope (geodesicOctahedron 3) ∧
      Nonempty (IntrinsicDelaunay3 (geodesicOctahedron 3))) ∧
    -- (b) `lem_triangle_fem_identities` on `Cube3`, `canonicalIcosahedronI1`, & regular triangle
    ((let T_c := canonicalPullingTriangulation Cube3 (le_refl 3)
      ∀ c : T_c.Cell,
        let σ := T_c.simplex c
        let g : Fin 3 → ℝ := ![1, -1, 0]
        (∀ i : Fin 3, ∫ x in σ.carrier, baryCoord σ i x ∂volume = simplexVolume σ / 3) ∧
        (∫ x in σ.carrier, affineExt σ g x ∂volume = (simplexVolume σ / 3) * ∑ i : Fin 3, g i) ∧
        (simplexVolume σ * (∑ r : Fin 3, (simplexAltitude σ r)⁻¹ ^ 2) =
          Real.cot (triangleOppositeAngle σ 1 2 0) +
            Real.cot (triangleOppositeAngle σ 0 2 1) +
            Real.cot (triangleOppositeAngle σ 0 1 2))) ∧
     (let T_i := canonicalPullingTriangulation canonicalIcosahedronI1 (le_refl 3)
      ∀ c : T_i.Cell,
        let σ := T_i.simplex c
        let g : Fin 3 → ℝ := ![1, 0, -1]
        (∫ x in σ.carrier, (affineExt σ g x) ^ 2 ∂volume =
          (simplexVolume σ / 12) * ((∑ i : Fin 3, (g i) ^ 2) + (∑ i : Fin 3, g i) ^ 2)) ∧
        (‖affineExtGrad σ g‖ ^ 2 ≤
          (∑ i : Fin 3, (simplexAltitude σ i)⁻¹ ^ 2) *
            ((1 / 3 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2))) ∧
     (let σ := equilateralTriangle2D
      let g : Fin 3 → ℝ := ![1, 0, -1]
      IsRegularSimplex σ ∧
      ‖affineExtGrad σ g‖ ^ 2 =
        (1 / 6 : ℝ) * (∑ i : Fin 3, (simplexAltitude σ i)⁻¹ ^ 2) *
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2)) ∧
    -- (c) `prop_surface_spectral_transfer` on `Cube3` and `canonicalIcosahedronI1`
    ((Real.pi ^ 2 / (boundaryDiam Cube3) ^ 2 ≤ continuumSpectralGap Cube3 ∧
      (∃ D : IntrinsicDelaunay3 Cube3,
        (∀ s : D.Cell × Fin 3, 0 ≤ D.delaunayEdgeWeight s) ∧
        (∀ u v : Cube3.Vertex, 0 ≤ D.cotanWeight u v) ∧
        Real.pi ^ 2 / (4 * (boundaryDiam Cube3) ^ 2) ≤
          cotanSpectralGap D.toIntrinsicDeltaComplex) ∧
      (∃ T : PullingTriangulation Cube3,
        (∀ a b : Cube3.Vertex, Cube3.oneSkeleton.Adj a b → 0 < routedConductance Cube3 T a b) ∧
        (Real.pi ^ 2 / (24 * routingLoad Cube3 T)) *
            (minSimplexAltitude T.toIntrinsicDeltaComplex / boundaryDiam Cube3) ^ 2 ≤
          spectralGapStd Cube3 T)) ∧
     (let P := canonicalIcosahedronI1
      let T := canonicalPullingTriangulation P (le_refl 3)
      Real.pi ^ 2 / (boundaryDiam P) ^ 2 ≤ continuumSpectralGap P ∧
      (∃ D : IntrinsicDelaunay3 P,
        (∀ s : D.Cell × Fin 3, 0 ≤ D.delaunayEdgeWeight s) ∧
        (∀ u v : P.Vertex, 0 ≤ D.cotanWeight u v)) ∧
      routingLoad P T = 1 ∧
      maxConductanceDeg P T ≤ 6 / (minSimplexAltitude T.toIntrinsicDeltaComplex) ^ 2 ∧
      (Real.pi ^ 2 / 24) *
          (minSimplexAltitude T.toIntrinsicDeltaComplex / boundaryDiam P) ^ 2 ≤
        spectralGapStd P T)) ∧
    -- (d) `icosahedronI0_cotan_and_routed_gap` (exact gaps `2` and `4` on `I_0`)
    (let P₀ := geodesicIcosahedron 0
     let T₀ := canonicalPullingTriangulation P₀ (le_refl 3)
     cotanSpectralGap T₀.toIntrinsicDeltaComplex = 2 ∧
     graphSpectralGap P₀ (routedConductance P₀ T₀) T₀.baryWeight = 4) := by
  dsimp only
  obtain ⟨hcV, hcE, hcNotSimp⟩ := cube3_edges_and_not_simplicial
  have hSimpI1 : IsSimplicialPolytope canonicalIcosahedronI1 :=
    canonicalIcosahedronI1_structure.2.2.2.2.2.2.2.1
  have hSimpI3 : IsSimplicialPolytope (geodesicIcosahedron 3) :=
    (geodesicIcosahedron_structure 3).2.2.2.2.2.2.2.2.2.1
  have hSimpO3 : IsSimplicialPolytope (geodesicOctahedron 3) :=
    (lem_geodesic_octahedron_acuteness 3).choose_spec.2.1
  have htrC := prop_surface_spectral_transfer Cube3
  have htrI1 := prop_surface_spectral_transfer canonicalIcosahedronI1
  refine ⟨⟨hcNotSimp, hcV, hcE, exists_intrinsicDelaunay3 Cube3,
      hSimpI1, exists_intrinsicDelaunay3 canonicalIcosahedronI1,
      hSimpI3, exists_intrinsicDelaunay3 (geodesicIcosahedron 3),
      hSimpO3, exists_intrinsicDelaunay3 (geodesicOctahedron 3)⟩,
    ⟨fun c ↦ ?_, fun c ↦ ?_, ?_⟩,
    ⟨?_, ?_⟩, icosahedronI0_cotan_and_routed_gap⟩
  · have hf := lem_triangle_fem_identities
      ((canonicalPullingTriangulation Cube3 (le_refl 3)).simplex c) ![1, -1, 0]
    exact ⟨hf.1, hf.2.2.1, hf.2.2.2.2.2.2.2.1⟩
  · have hf := lem_triangle_fem_identities
      ((canonicalPullingTriangulation canonicalIcosahedronI1 (le_refl 3)).simplex c) ![1, 0, -1]
    exact ⟨hf.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1⟩
  · have hf := lem_triangle_fem_identities equilateralTriangle2D ![1, 0, -1]
    exact ⟨equilateralTriangle2D_isRegular,
      hf.2.2.2.2.2.2.2.2.2.2 equilateralTriangle2D_isRegular⟩
  · obtain ⟨D, hD1, hD2⟩ := htrC.2.1.2.2.1
    have hcot := (le_max_left _ _).trans (htrC.2.1.2.1 D.toIntrinsicDeltaComplex).2.2
    exact ⟨htrC.1.1, ⟨D, hD1, hD2, hcot⟩, htrC.2.2.1⟩
  · have hT := (htrI1.2.2.2 (canonicalPullingTriangulation canonicalIcosahedronI1
      (le_refl 3))).2.2.2.2.2.2.2 hSimpI1
    exact ⟨htrI1.1.1, htrI1.2.1.2.2.1, hT.1, hT.2.1, hT.2.2⟩

/-! ### 2. Suite 2: MainTheorem A, Fibonacci Ring Constants & Table 1 (`A_3, A_4, A_8, A_16`) -/

/-- Exact degree bracket `6 ≤ maxDegree ≤ 7` on `canonicalIcosahedronI1` (`I_1`), combining
handshaking with `thm_canonical_midsphere_ring_circumradius` Part (1). -/
private theorem canonicalIcosahedronI1_maxDegree_bounds :
    6 ≤ canonicalIcosahedronI1.oneSkeleton.maxDegree ∧
    canonicalIcosahedronI1.oneSkeleton.maxDegree ≤ 7 := by
  refine ⟨canonicalIcosahedronI1_packingDistortion_and_degree.2.2.2.2, ?_⟩
  have hA := (thm_canonical_midsphere_ring_circumradius
    canonicalIcosahedronI1_midsphere canonicalIcosahedronI1_hasEdgeSegmentTangency).1
  have hdeg_lt : (canonicalIcosahedronI1.oneSkeleton.maxDegree : ℝ) <
      Real.pi * (1 + canonicalIcosahedronI1_midsphere.canPackingDistortion) :=
    hA.2.2.1.trans hA.2.2.2.1
  have htau_lt : canonicalIcosahedronI1_midsphere.canPackingDistortion < 13312 / 10000 :=
    canonicalIcosahedronI1_canPackingDistortion_bounds.2.2
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlt8 : (canonicalIcosahedronI1.oneSkeleton.maxDegree : ℝ) < 8 := by
    have hpos : 0 < 1 + canonicalIcosahedronI1_midsphere.canPackingDistortion :=
      by linarith [canonicalIcosahedronI1_midsphere.one_le_canPackingDistortion]
    nlinarith [Real.pi_pos]
  exact Nat.lt_succ_iff.mp (Nat.cast_lt (α := ℝ).mp (by simpa using hlt8))

/-- Exact degree bracket `6 ≤ maxDegree ≤ 7` on `canonicalIcosahedronI2` (`I_2`). -/
private theorem canonicalIcosahedronI2_maxDegree_bounds :
    6 ≤ canonicalIcosahedronI2.oneSkeleton.maxDegree ∧
    canonicalIcosahedronI2.oneSkeleton.maxDegree ≤ 7 := by
  have hs2 := canonicalIcosahedronI2_structure
  have hdeg6 : 6 ≤ canonicalIcosahedronI2.oneSkeleton.maxDegree := by
    have hshake := canonicalIcosahedronI2.oneSkeleton.sum_degrees_eq_twice_card_edges
    rw [hs2.2.1] at hshake
    have hle : ∑ v : canonicalIcosahedronI2.Vertex, canonicalIcosahedronI2.oneSkeleton.degree v ≤
        Fintype.card canonicalIcosahedronI2.Vertex *
          canonicalIcosahedronI2.oneSkeleton.maxDegree := by
      simpa [Finset.sum_const, smul_eq_mul] using
        Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
          canonicalIcosahedronI2.oneSkeleton.degree_le_maxDegree v
    rw [hshake, hs2.1] at hle
    omega
  have hA := (thm_canonical_midsphere_ring_circumradius
    canonicalIcosahedronI2_midsphere canonicalIcosahedronI2_hasEdgeSegmentTangency).1
  have hdeg_lt : (canonicalIcosahedronI2.oneSkeleton.maxDegree : ℝ) <
      Real.pi * (1 + canonicalIcosahedronI2_midsphere.canPackingDistortion) :=
    hA.2.2.1.trans hA.2.2.2.1
  have htau_le : canonicalIcosahedronI2_midsphere.canPackingDistortion ≤
      15148972696146189 / 10 ^ 16 :=
    canonicalIcosahedronI2_table2.2.2.2.2.2.2.2.1
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlt8 : (canonicalIcosahedronI2.oneSkeleton.maxDegree : ℝ) < 8 := by
    nlinarith [Real.pi_pos, canonicalIcosahedronI2_midsphere.one_le_canPackingDistortion]
  exact ⟨hdeg6, Nat.lt_succ_iff.mp (Nat.cast_lt (α := ℝ).mp (by simpa using hlt8))⟩

/-- Exact degree bracket `6 ≤ maxDegree ≤ 8` on `canonicalIcosahedronI3` (`I_3`). -/
private theorem canonicalIcosahedronI3_maxDegree_bounds :
    6 ≤ canonicalIcosahedronI3.oneSkeleton.maxDegree ∧
    canonicalIcosahedronI3.oneSkeleton.maxDegree ≤ 8 := by
  have hs3 := canonicalIcosahedronI3_structure
  have hdeg6 : 6 ≤ canonicalIcosahedronI3.oneSkeleton.maxDegree := by
    have hshake := canonicalIcosahedronI3.oneSkeleton.sum_degrees_eq_twice_card_edges
    rw [hs3.2.1] at hshake
    have hle : ∑ v : canonicalIcosahedronI3.Vertex, canonicalIcosahedronI3.oneSkeleton.degree v ≤
        Fintype.card canonicalIcosahedronI3.Vertex *
          canonicalIcosahedronI3.oneSkeleton.maxDegree := by
      simpa [Finset.sum_const, smul_eq_mul] using
        Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
          canonicalIcosahedronI3.oneSkeleton.degree_le_maxDegree v
    rw [hshake, hs3.1] at hle
    omega
  have hA := (thm_canonical_midsphere_ring_circumradius
    canonicalIcosahedronI3_midsphere canonicalIcosahedronI3_hasEdgeSegmentTangency).1
  have hdeg_lt : (canonicalIcosahedronI3.oneSkeleton.maxDegree : ℝ) <
      Real.pi * (1 + canonicalIcosahedronI3_midsphere.canPackingDistortion) :=
    hA.2.2.1.trans hA.2.2.2.1
  have htau_le : canonicalIcosahedronI3_midsphere.canPackingDistortion ≤
      17516342207763739 / 10 ^ 16 :=
    canonicalIcosahedronI3_table2.2.2.2.2.2.2.2.1
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlt9 : (canonicalIcosahedronI3.oneSkeleton.maxDegree : ℝ) < 9 := by
    nlinarith [Real.pi_pos, canonicalIcosahedronI3_midsphere.one_le_canPackingDistortion]
  exact ⟨hdeg6, Nat.lt_succ_iff.mp (Nat.cast_lt (α := ℝ).mp (by simpa using hlt9))⟩

/-- Three-term Lucas recurrence `u_{k + 4} = 10 u_{k + 2} - u_k` for even stacked-antiprism
packing distortion `u_k := ((√3 + √2)^k + (√3 - √2)^k) / (2 √3)`. -/
private theorem antiprism_even_tau_step (k : ℕ) :
    let a := Real.sqrt 3 + Real.sqrt 2
    let b := Real.sqrt 3 - Real.sqrt 2
    (a ^ (k + 4) + b ^ (k + 4)) / (2 * Real.sqrt 3) =
      10 * ((a ^ (k + 2) + b ^ (k + 2)) / (2 * Real.sqrt 3)) -
        (a ^ k + b ^ k) / (2 * Real.sqrt 3) := by
  dsimp only
  set a := Real.sqrt 3 + Real.sqrt 2
  set b := Real.sqrt 3 - Real.sqrt 2
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hab : a * b = 1 := by
    dsimp [a, b]
    calc (Real.sqrt 3 + Real.sqrt 2) * (Real.sqrt 3 - Real.sqrt 2)
        = Real.sqrt 3 ^ 2 - Real.sqrt 2 ^ 2 := by ring
      _ = 1 := by rw [hs3, hs2]; norm_num
  have ha2b2 : a ^ 2 + b ^ 2 = 10 := by
    dsimp [a, b]
    calc (Real.sqrt 3 + Real.sqrt 2) ^ 2 + (Real.sqrt 3 - Real.sqrt 2) ^ 2
        = 2 * (Real.sqrt 3 ^ 2 + Real.sqrt 2 ^ 2) := by ring
      _ = 10 := by rw [hs3, hs2]; norm_num
  have hnum : a ^ (k + 4) + b ^ (k + 4) = 10 * (a ^ (k + 2) + b ^ (k + 2)) - (a ^ k + b ^ k) := by
    have hmul : (a ^ 2 + b ^ 2) * (a ^ (k + 2) + b ^ (k + 2)) - (a * b) ^ 2 * (a ^ k + b ^ k) =
        a ^ (k + 4) + b ^ (k + 4) := by ring
    rw [ha2b2, hab, one_pow, one_mul] at hmul
    exact hmul.symm
  rw [hnum]
  ring

/-- Exact Table 1 evaluations of `((√3 + √2)^m + (√3 - √2)^m) / (2 √3)` at
`m = 1, 3, 5, 7, 9, 11, 13, 15`, yielding `τ(A_4) = 9`, `τ(A_8) = 881`, `τ(A_16) = 8459361`. -/
private theorem antiprism_even_tau_values :
    let f : ℕ → ℝ := fun m ↦
      ((Real.sqrt 3 + Real.sqrt 2) ^ m + (Real.sqrt 3 - Real.sqrt 2) ^ m) / (2 * Real.sqrt 3)
    f 3 = 9 ∧ f 7 = 881 ∧ f 15 = 8459361 := by
  dsimp only
  set f : ℕ → ℝ := fun m ↦
    ((Real.sqrt 3 + Real.sqrt 2) ^ m + (Real.sqrt 3 - Real.sqrt 2) ^ m) / (2 * Real.sqrt 3)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hf1 : f 1 = 1 := by
    dsimp [f]; field_simp [hs3_ne]; ring
  have hf3 : f 3 = 9 := by
    dsimp [f]
    have h3 : (Real.sqrt 3 + Real.sqrt 2) ^ 3 + (Real.sqrt 3 - Real.sqrt 2) ^ 3 =
        18 * Real.sqrt 3 := by
      calc (Real.sqrt 3 + Real.sqrt 2) ^ 3 + (Real.sqrt 3 - Real.sqrt 2) ^ 3
          = 2 * Real.sqrt 3 ^ 2 * Real.sqrt 3 + 6 * Real.sqrt 2 ^ 2 * Real.sqrt 3 := by ring
        _ = 18 * Real.sqrt 3 := by rw [hs3, hs2]; ring
    rw [h3]; field_simp [hs3_ne]; ring
  have hf5 : f 5 = 89 := by
    have h := antiprism_even_tau_step 1; dsimp only at h; change f 5 = 10 * f 3 - f 1 at h
    rw [h, hf3, hf1]; norm_num
  have hf7 : f 7 = 881 := by
    have h := antiprism_even_tau_step 3; dsimp only at h; change f 7 = 10 * f 5 - f 3 at h
    rw [h, hf5, hf3]; norm_num
  have hf9 : f 9 = 8721 := by
    have h := antiprism_even_tau_step 5; dsimp only at h; change f 9 = 10 * f 7 - f 5 at h
    rw [h, hf7, hf5]; norm_num
  have hf11 : f 11 = 86329 := by
    have h := antiprism_even_tau_step 7; dsimp only at h; change f 11 = 10 * f 9 - f 7 at h
    rw [h, hf9, hf7]; norm_num
  have hf13 : f 13 = 854569 := by
    have h := antiprism_even_tau_step 9; dsimp only at h; change f 13 = 10 * f 11 - f 9 at h
    rw [h, hf11, hf9]; norm_num
  have hf15 : f 15 = 8459361 := by
    have h := antiprism_even_tau_step 11; dsimp only at h; change f 15 = 10 * f 13 - f 11 at h
    rw [h, hf13, hf11]; norm_num
  exact ⟨hf3, hf7, hf15⟩

/-- **Suite 2 (`check_suite2_mainTheoremA_ring_constants_and_table1`)**:
concrete witness suite for MainTheorem A (`thm_canonical_midsphere_ring_circumradius`):
1. Exact Fibonacci Ring Lemma denominators `Nat.fib (2 * k - 3) - 1 = 1, 4, 12, 33` at
   `k = 3, 4, 5, 6`, `0 < xMinExplicit k 2`, monotonicity `xMinExplicit 6 2 ≤ xMinExplicit 3 2`,
   and `4 ≤ rMaxBoundedDegree k`;
2. Unconditional Part (3) (`C.canCircumradius ≤ rMaxBoundedDegree δ₀` and edgewise
   `t_u / t_v ≤ kappaRingUncond δ₀` with **NO `R₀` hypothesis**) instantiated on
   `canonicalIcosahedronI1` (`δ₀ = 7`), `canonicalIcosahedronI2` (`δ₀ = 7`),
   `canonicalIcosahedronI3` (`δ₀ = 8`), and every `canonicalStackedAntiprism L` (`3 ≤ L`, `δ₀ = 6`);
3. Exact Table 1 evaluations for `P_can(A_3), P_can(A_4), P_can(A_8), P_can(A_16)`:
   `N_V = 9, 12, 24, 48`, `R_can = 2, √2, √2, √2`, and exact packing distortion
   `τ(A_3) = 5, τ(A_4) = 9, τ(A_8) = 881, τ(A_16) = 8459361`. -/
theorem check_suite2_mainTheoremA_ring_constants_and_table1 :
    -- (a) Exact Fibonacci Ring Lemma denominators & `xMinExplicit` positivity
    (Nat.fib (2 * 3 - 3) - 1 = 1 ∧
      Nat.fib (2 * 4 - 3) - 1 = 4 ∧
      Nat.fib (2 * 5 - 3) - 1 = 12 ∧
      Nat.fib (2 * 6 - 3) - 1 = 33 ∧
      0 < xMinExplicit 3 2 ∧ 0 < xMinExplicit 4 2 ∧
      0 < xMinExplicit 5 2 ∧ 0 < xMinExplicit 6 2 ∧
      xMinExplicit 6 2 ≤ xMinExplicit 3 2 ∧
      4 ≤ rMaxBoundedDegree 6) ∧
    -- (b) Unconditional Part (3) of `thm_canonical_midsphere_ring_circumradius` (NO `R₀` bound)
    ((let C₁ := canonicalIcosahedronI1_midsphere
      C₁.canCircumradius ≤ rMaxBoundedDegree 7 ∧
      ∀ ⦃u v : C₁.P_can.Vertex⦄, C₁.P_can.oneSkeleton.Adj u v →
        C₁.canTangentLen u / C₁.canTangentLen v ≤ kappaRingUncond 7) ∧
     (let C₂ := canonicalIcosahedronI2_midsphere
      C₂.canCircumradius ≤ rMaxBoundedDegree 7 ∧
      ∀ ⦃u v : C₂.P_can.Vertex⦄, C₂.P_can.oneSkeleton.Adj u v →
        C₂.canTangentLen u / C₂.canTangentLen v ≤ kappaRingUncond 7) ∧
     (let C₃ := canonicalIcosahedronI3_midsphere
      C₃.canCircumradius ≤ rMaxBoundedDegree 8 ∧
      ∀ ⦃u v : C₃.P_can.Vertex⦄, C₃.P_can.oneSkeleton.Adj u v →
        C₃.canTangentLen u / C₃.canTangentLen v ≤ kappaRingUncond 8) ∧
     (∀ (L : ℕ) (hL : 3 ≤ L),
      let C_L := canonicalStackedAntiprism_midsphere L hL
      C_L.canCircumradius ≤ rMaxBoundedDegree 6 ∧
      ∀ ⦃u v : C_L.P_can.Vertex⦄, C_L.P_can.oneSkeleton.Adj u v →
        C_L.canTangentLen u / C_L.canTangentLen v ≤ kappaRingUncond 6)) ∧
    -- (c) Exact Table 1 evaluations for `P_can(A_3), P_can(A_4), P_can(A_8), P_can(A_16)`
    ((let P₃ := canonicalStackedAntiprism 3 (by decide)
      let C₃ := canonicalStackedAntiprism_midsphere 3 (by decide)
      Fintype.card P₃.Vertex = 9 ∧ Fintype.card P₃.Facet = 14 ∧
      P₃.oneSkeleton.maxDegree = 6 ∧ C₃.canCircumradius = 2 ∧ C₃.canPackingDistortion = 5) ∧
     (let P₄ := canonicalStackedAntiprism 4 (by decide)
      let C₄ := canonicalStackedAntiprism_midsphere 4 (by decide)
      Fintype.card P₄.Vertex = 12 ∧ Fintype.card P₄.Facet = 20 ∧
      P₄.oneSkeleton.maxDegree = 6 ∧ C₄.canCircumradius = Real.sqrt 2 ∧
      C₄.canPackingDistortion = 9) ∧
     (let P₈ := canonicalStackedAntiprism 8 (by decide)
      let C₈ := canonicalStackedAntiprism_midsphere 8 (by decide)
      Fintype.card P₈.Vertex = 24 ∧ Fintype.card P₈.Facet = 44 ∧
      P₈.oneSkeleton.maxDegree = 6 ∧ C₈.canCircumradius = Real.sqrt 2 ∧
      C₈.canPackingDistortion = 881) ∧
     (let P₁₆ := canonicalStackedAntiprism 16 (by decide)
      let C₁₆ := canonicalStackedAntiprism_midsphere 16 (by decide)
      Fintype.card P₁₆.Vertex = 48 ∧ Fintype.card P₁₆.Facet = 92 ∧
      P₁₆.oneSkeleton.maxDegree = 6 ∧ C₁₆.canCircumradius = Real.sqrt 2 ∧
      C₁₆.canPackingDistortion = 8459361)) := by
  dsimp only
  have hI1_A3 := (thm_canonical_midsphere_ring_circumradius
    canonicalIcosahedronI1_midsphere canonicalIcosahedronI1_hasEdgeSegmentTangency).2.2
    canonicalIcosahedronI1_structure.2.2.2.2.2.2.2.1 (by decide : 3 ≤ 7)
    canonicalIcosahedronI1_maxDegree_bounds.2
  have hI2_A3 := (thm_canonical_midsphere_ring_circumradius
    canonicalIcosahedronI2_midsphere canonicalIcosahedronI2_hasEdgeSegmentTangency).2.2
    canonicalIcosahedronI2_structure.2.2.2.2.1 (by decide : 3 ≤ 7)
    canonicalIcosahedronI2_maxDegree_bounds.2
  have hI3_A3 := (thm_canonical_midsphere_ring_circumradius
    canonicalIcosahedronI3_midsphere canonicalIcosahedronI3_hasEdgeSegmentTangency).2.2
    canonicalIcosahedronI3_structure.2.2.2.2.1 (by decide : 3 ≤ 8)
    canonicalIcosahedronI3_maxDegree_bounds.2
  obtain ⟨hf3, hf7, hf15⟩ := antiprism_even_tau_values
  have hA3_v7 := check_v7_canonical_midsphere_I1_and_antiprisms.2.1
  have hcf4 := thm_canonical_stacked_antiprism_closed_form 4 (by decide)
  have hcf8 := thm_canonical_stacked_antiprism_closed_form 8 (by decide)
  have hcf16 := thm_canonical_stacked_antiprism_closed_form 16 (by decide)
  obtain ⟨hR4, htau4_raw⟩ := hcf4.2.2.2.2.2.2.2.2 ⟨2, rfl⟩
  obtain ⟨hR8, htau8_raw⟩ := hcf8.2.2.2.2.2.2.2.2 ⟨4, rfl⟩
  obtain ⟨hR16, htau16_raw⟩ := hcf16.2.2.2.2.2.2.2.2 ⟨8, rfl⟩
  refine ⟨⟨by decide, by decide, by decide, by decide,
      xMinExplicit_pos (by decide) two_pos, xMinExplicit_pos (by decide) two_pos,
      xMinExplicit_pos (by decide) two_pos, xMinExplicit_pos (by decide) two_pos,
      xMinExplicit_anti_k (by decide) (by decide) two_pos,
      (ring_circumradius_constants_pos (by decide : 3 ≤ 6)).2.2.2.2.2.1⟩,
    ⟨hI1_A3, hI2_A3, hI3_A3, fun L hL ↦ ?_⟩,
    ⟨⟨hA3_v7.2.2.1, hA3_v7.2.2.2.1, hA3_v7.2.2.2.2.1, hA3_v7.2.2.2.2.2.1, hA3_v7.2.2.2.2.2.2.1⟩,
     ⟨by rw [hcf4.2.2.1], by rw [hcf4.2.2.2.1], hcf4.2.2.2.2.1, hR4, htau4_raw.trans hf3⟩,
     ⟨by rw [hcf8.2.2.1], by rw [hcf8.2.2.2.1], hcf8.2.2.2.2.1, hR8, htau8_raw.trans hf7⟩,
     ⟨by rw [hcf16.2.2.1], by rw [hcf16.2.2.2.1], hcf16.2.2.2.2.1, hR16, htau16_raw.trans hf15⟩⟩⟩
  have hcfL := thm_canonical_stacked_antiprism_closed_form L hL
  exact (thm_canonical_midsphere_ring_circumradius
    (canonicalStackedAntiprism_midsphere L hL) hcfL.1).2.2
    hcfL.2.1 (by decide : 3 ≤ 6) (le_of_eq hcfL.2.2.2.2.1)

/-! ### 3. Suite 3: MainTheorem B, MainTheorem C, Remark 13 & Example 14 -/

/-- Concrete equatorial 4-cycle on `canonicalBipyramid 4` (`B_4`, regular octahedron). -/
def bipyramid4EquatorialCycle :
    SimpleGraphCycle (canonicalBipyramid_midsphere 4 (by decide)).P_can.oneSkeleton where
  ℓ := 4
  hℓ := by decide
  v := fun i ↦ canonicalBipyramidVertEquiv 4 (by decide) (Sum.inl i)
  hinj := fun a b h ↦ by
    have h1 := (canonicalBipyramidVertEquiv 4 (by decide)).injective h
    exact Sum.inl.inj h1
  hadj := fun i ↦ by
    have hadj_iff := (canonicalBipyramid_combinatorics 4 (by decide)).2.2.2.1
    change (canonicalBipyramid 4 (by decide)).oneSkeleton.Adj _ _
    rw [hadj_iff]
    refine Or.inl ⟨i, Or.inl ⟨rfl, ?_⟩⟩
    congr 1

/-- Lower bound `5 ≤ canonicalIcosahedronI1.combDiam`: every edge spans spherical angle
`α_u + α_v ≤ π / 5` on `S^2`, while antipodal vertices lie at spherical distance `π`. -/
private theorem canonicalIcosahedronI1_five_le_combDiam :
    5 ≤ canonicalIcosahedronI1.combDiam := by
  set P := canonicalIcosahedronI1
  set C := canonicalIcosahedronI1_midsphere
  have hseg := canonicalIcosahedronI1_hasEdgeSegmentTangency
  have hstr := canonicalIcosahedronI1_structure
  have htrig := canI1_trig_and_radical_props
  have hR2_cos : canI1R2 = (Real.cos (Real.pi / 10))⁻¹ := htrig.2.2.2.2.2.2.2.2.2.2.1
  have hR2_eq : C.canCircumradius = canI1R2 := prop_canonical_I1_witness.2.2.2.2.2.2.2.2.1
  have hcos_pi10_pos : 0 < Real.cos (Real.pi / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcap_le : ∀ w : P.Vertex, C.canCapAngle w ≤ Real.pi / 10 := by
    intro w
    have hcos_ge : Real.cos (Real.pi / 10) ≤ Real.cos (C.canCapAngle w) := by
      rw [(C.cos_and_sin_canCapAngle w).1]
      have hRw_le : C.canVertexNormRatio w ≤ (Real.cos (Real.pi / 10))⁻¹ := by
        rw [← hR2_cos, ← hR2_eq]
        exact C.canVertexNormRatio_le_canCircumradius w
      have hinv := inv_anti₀ (C.canVertexNormRatio_pos w) hRw_le
      rwa [inv_inv] at hinv
    have hα := C.canCapAngle_mem_Ioo w
    by_contra hgt
    push Not at hgt
    have hlt := Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩ hgt
    linarith
  have hedge_le : ∀ {u v : P.Vertex}, P.oneSkeleton.Adj u v →
      dist (C.unitProj u) (C.unitProj v) ≤ Real.pi / 5 := by
    intro u v hadj
    have hstep := (C.sphereGeodSeg_adj_caps hseg hadj).1
    have hu := hcap_le u
    have hv := hcap_le v
    linarith
  have hwalk_le : ∀ {u v : P.Vertex} (p : P.oneSkeleton.Walk u v),
      dist (C.unitProj u) (C.unitProj v) ≤ (p.length : ℝ) * (Real.pi / 5) := by
    intro u v p
    induction p with
    | nil => simp
    | @cons a b c hadj p_rest ih =>
      rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      calc dist (C.unitProj a) (C.unitProj c)
          ≤ dist (C.unitProj a) (C.unitProj b) + dist (C.unitProj b) (C.unitProj c) :=
            dist_triangle _ _ _
        _ ≤ Real.pi / 5 + (p_rest.length : ℝ) * (Real.pi / 5) :=
            add_le_add (hedge_le hadj) ih
        _ = (p_rest.length : ℝ) * (Real.pi / 5) + Real.pi / 5 := add_comm _ _
  -- Pick a vertex `u₀` and its antipode `u₁ = -u₀` (guaranteed by central symmetry of `I_1`):
  obtain ⟨u₀⟩ := P.vertex_nonempty (by decide)
  have hu1_mem : -u₀.1 ∈ P.vertices := by
    have hsym := hstr.2.2.2.2.2.2.2.2.2
    refine ⟨(hsym u₀.1).mp u₀.2.1, fun x hx y hy hmid ↦ ?_⟩
    have hx' : -x ∈ P.carrier := (hsym x).mp hx
    have hy' : -y ∈ P.carrier := (hsym y).mp hy
    have hmid' : u₀.1 ∈ openSegment ℝ (-x) (-y) := by
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hmid
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have hneg := congrArg Neg.neg hcomb
      simpa [smul_neg, neg_add, add_comm] using hneg
    have hxy := u₀.2.2 hx' hy' hmid'
    simpa using congrArg Neg.neg hxy
  let u₁ : P.Vertex := ⟨-u₀.1, hu1_mem⟩
  have hconn := oneSkeleton_connected P
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u₀ u₁
  have hanti_dist : dist (C.unitProj u₀) (C.unitProj u₁) = Real.pi := by
    have hp0 : (C.unitProj u₀).coeEuc = ‖u₀.1 - C.c‖⁻¹ • (u₀.1 - C.c) := C.coeEuc_unitProj u₀
    have hp1 : (C.unitProj u₁).coeEuc = ‖u₁.1 - C.c‖⁻¹ • (u₁.1 - C.c) := C.coeEuc_unitProj u₁
    rw [dist_unitSphere_eq_arccos, hp0, hp1]
    have hc0 : C.c = 0 := rfl
    have hu0_ne : ‖u₀.1‖ ≠ 0 := by
      have hpos := C.vertex_sub_center_norm_pos u₀
      rw [hc0, sub_zero] at hpos
      exact hpos.ne'
    have hinner : ⟪‖u₀.1 - C.c‖⁻¹ • (u₀.1 - C.c), ‖u₁.1 - C.c‖⁻¹ • (u₁.1 - C.c)⟫ = -1 := by
      change ⟪‖u₀.1 - C.c‖⁻¹ • (u₀.1 - C.c), ‖-u₀.1 - C.c‖⁻¹ • (-u₀.1 - C.c)⟫ = -1
      rw [hc0, sub_zero, sub_zero, norm_neg, real_inner_smul_left, real_inner_smul_right,
        inner_neg_right, real_inner_self_eq_norm_sq]
      field_simp [hu0_ne]
    rw [hinner, Real.arccos_neg_one]
  have hlen_ge : (5 : ℝ) ≤ (P.oneSkeleton.dist u₀ u₁ : ℝ) := by
    have h1 := hwalk_le p
    rw [hanti_dist, hp] at h1
    nlinarith [Real.pi_pos]
  have h5_dist : 5 ≤ P.oneSkeleton.dist u₀ u₁ := Nat.cast_le (α := ℝ).mp (by simpa using hlen_ge)
  exact h5_dist.trans (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn))

/-- Upper bound `canonicalIcosahedronI1_midsphere.canCircumradius ≤ 2`. -/
private theorem canonicalIcosahedronI1_circumradius_le_two :
    canonicalIcosahedronI1_midsphere.canCircumradius ≤ 2 := by
  have hsq : canonicalIcosahedronI1_midsphere.canCircumradius ^ 2 ≤ 2 ^ 2 := by
    rw [canonicalIcosahedronI1_midsphere.canCircumradius_sq_eq,
      canonicalIcosahedronI1_packingDistortion_and_degree.2.1]
    have hsq5 : 2 < Real.sqrt 5 :=
      (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 5)).mp
        (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    dsimp [canI1TanW]
    rw [Real.sq_sqrt (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)]
    have : 0 < 2 / Real.sqrt 5 := by positivity
    linarith
  exact (sq_le_sq₀ canonicalIcosahedronI1_midsphere.canCircumradius_pos.le (by norm_num)).mp hsq

/-- **Suite 3A (`check_suite3a_isoperimetry_mainB_mainC`)**:
concrete witness suite covering:
1. `spherical_isoperimetric_polygon` and `lem_cycle_cap_isoperimetric` on the equatorial 4-cycle
   of `canonicalBipyramid 4` (`B_4`), with a genuine open Jordan hemisphere `Ω_min` satisfying
   `0 < area Ω_min ≤ 2π`, `A (4π - A) ≤ L²`, and `∑_{w ∈ U(Ω_min)} capArea w ≤ area Ω_min ≤
   ∑_{i} capArea (c.v i)`;
2. MainTheorem B (`thm_combinatorial_log_tau`, Parts 1 & 2) on `canonicalStackedAntiprism 4` and
   `canonicalIcosahedronI1`;
3. MainTheorem C (`thm_canonical_spectral_bounds`, Gate L4 + Parts 1, 2, AND Part 3 with both
   unconditional `cConfUncond` and tighter `cConfExplicit`) on `canonicalIcosahedronI1` and
   `canonicalStackedAntiprism 3`. -/
theorem check_suite3a_isoperimetry_mainB_mainC :
    -- (a) Concrete `spherical_isoperimetric_polygon` & `lem_cycle_cap_isoperimetric` on `B_4`
    (let C := canonicalBipyramid_midsphere 4 (by decide)
     let c := bipyramid4EquatorialCycle
     let cHat : Fin 4 → RoundSphere 2 (0 : Euc 3) 1 := fun i ↦ C.unitProj (c.v i)
     let Γ := spherePolygonTrace (by decide : 0 < 4) cHat
     IsSimpleSpherePolygon cHat ∧
     spherePolygonPerim (by decide : 0 < 4) cHat = 2 * ∑ i : Fin 4, C.canCapAngle (c.v i) ∧
     ∃ Ω : Set (RoundSphere 2 (0 : Euc 3) 1),
       IsOpen Ω ∧ Ω.Nonempty ∧ Ω ⊆ Γᶜ ∧ frontier Ω ⊆ Γ ∧
       let A := (roundSphereMeasure 2 (0 : Euc 3) 1 Ω).toReal
       let L := spherePolygonPerim (by decide : 0 < 4) cHat
       let U_Ω := Finset.univ.filter (fun w : C.P_can.Vertex ↦ C.unitProj w ∈ Ω)
       0 < A ∧ A ≤ 2 * Real.pi ∧
       A * (4 * Real.pi - A) ≤ L ^ 2 ∧
       ∑ w ∈ U_Ω, C.unitPrimalCapArea w ≤ A ∧
       A ≤ ((4 : ℝ) / 4) * ∑ i : Fin 4, C.unitPrimalCapArea (c.v i)) ∧
    -- (b) MainTheorem B (`thm_combinatorial_log_tau` Parts 1 & 2) on `A_4` and `I_1`
    ((let C₄ := canonicalStackedAntiprism_midsphere 4 (by decide)
      0 ≤ nestedCycleConformalModulus C₄ ∧
      (1 / 4 : ℝ) * nestedCycleConformalModulus C₄ - (1 / 2 : ℝ) * Real.log ((7 * 12 - 8) / 3) ≤
        Real.log C₄.canPackingDistortion ∧
      (∃ v_min v_max : C₄.P_can.Vertex,
        C₄.canTangentLen v_min = C₄.canTangentMin ∧
        C₄.canTangentLen v_max = C₄.canTangentMax ∧
        Real.log C₄.canPackingDistortion ≤
          (C₄.P_can.oneSkeleton.dist v_min v_max : ℝ) * Real.log (kappaRingUncond 6) ∧
        (C₄.P_can.oneSkeleton.dist v_min v_max : ℝ) * Real.log (kappaRingUncond 6) ≤
          (C₄.P_can.combDiam : ℝ) * Real.log (kappaRingUncond 6)) ∧
      Real.log C₄.canPackingDistortion ≤
        (C₄.P_can.combDiam : ℝ) * Real.log (kappaRingExplicit 6 2)) ∧
     (let C₁ := canonicalIcosahedronI1_midsphere
      0 ≤ nestedCycleConformalModulus C₁ ∧
      (1 / 4 : ℝ) * nestedCycleConformalModulus C₁ - (1 / 2 : ℝ) * Real.log ((7 * 42 - 8) / 3) ≤
        Real.log C₁.canPackingDistortion ∧
      Real.log C₁.canPackingDistortion ≤
        (C₁.P_can.combDiam : ℝ) * Real.log (kappaRingUncond 7) ∧
      Real.log C₁.canPackingDistortion ≤
        (C₁.P_can.combDiam : ℝ) * Real.log (kappaRingExplicit 7 2))) ∧
    -- (c) MainTheorem C (`thm_canonical_spectral_bounds` Parts 1–3: `cConfUncond`, `cConfExplicit`)
    ((let P₁ := canonicalIcosahedronI1
      let C₁ := canonicalIcosahedronI1_midsphere
      0 < cConfUncond 7 ∧ 0 < cConfExplicit 7 2 ∧
      (∑ v : P₁.Vertex, conformalProbMeasure C₁ v = 1) ∧
      3 / (7 * (3 / 2 : ℝ) ^ 3 * (1 + 3 * (3 / 2 : ℝ) ^ 2)) / 42 ≤ spectralGapRW P₁ ∧
      spectralGapRW P₁ ≤ 8 * Real.pi * (1 + 3 / 2 : ℝ) / 3 / 42 ∧
      (∀ f : P₁.Vertex → ℝ,
        cConfUncond 7 * discreteVar P₁ (conformalProbMeasure C₁) f ≤
          (1 / 2 : ℝ) * ∑ u : P₁.Vertex,
            ∑ v ∈ P₁.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) ∧
      (∀ f : P₁.Vertex → ℝ,
        cConfExplicit 7 2 * discreteVar P₁ (conformalProbMeasure C₁) f ≤
          (1 / 2 : ℝ) * ∑ u : P₁.Vertex,
            ∑ v ∈ P₁.oneSkeleton.neighborFinset u, (f u - f v) ^ 2)) ∧
     (let P₃ := canonicalStackedAntiprism 3 (by decide)
      let C₃ := canonicalStackedAntiprism_midsphere 3 (by decide)
      0 < cConfUncond 6 ∧ 0 < cConfExplicit 6 2 ∧
      (∀ f : P₃.Vertex → ℝ,
        cConfUncond 6 * discreteVar P₃ (conformalProbMeasure C₃) f ≤
          (1 / 2 : ℝ) * ∑ u : P₃.Vertex,
            ∑ v ∈ P₃.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) ∧
      (∀ f : P₃.Vertex → ℝ,
        cConfExplicit 6 2 * discreteVar P₃ (conformalProbMeasure C₃) f ≤
          (1 / 2 : ℝ) * ∑ u : P₃.Vertex,
            ∑ v ∈ P₃.oneSkeleton.neighborFinset u, (f u - f v) ^ 2))) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- (a) `spherical_isoperimetric_polygon` & `lem_cycle_cap_isoperimetric` on `B_4`
    set C := canonicalBipyramid_midsphere 4 (by decide)
    have hseg : C.HasEdgeSegmentTangency := (canonicalBipyramid_midsphere_props 4 (by decide)).1
    have hlem := lem_cycle_cap_isoperimetric C hseg bipyramid4EquatorialCycle
    obtain ⟨hpoly, _, hperim⟩ := hlem.1
    obtain ⟨_, Ω₁, Ω₂, hO1, hO2, hne1, hne2, _, _, _, hcompl, hfr1, hfr2, hsum4pi, _⟩ := hlem.2.1
    have : IsFiniteMeasure (roundSphereMeasure 2 (0 : Euc 3) 1) :=
      isFiniteMeasure_roundSphereMeasure 2 0 one_pos
    have : (roundSphereMeasure 2 (0 : Euc 3) 1).IsOpenPosMeasure :=
      isOpenPosMeasure_roundSphereMeasure 2 0 one_pos
    have hpos_of_open : ∀ {U : Set (RoundSphere 2 (0 : Euc 3) 1)}, IsOpen U → U.Nonempty →
        0 < (roundSphereMeasure 2 (0 : Euc 3) 1 U).toReal := fun hUo hUne ↦
      ENNReal.toReal_pos (hUo.measure_ne_zero _ hUne) (measure_ne_top _ _)
    refine ⟨hpoly, hperim, ?_⟩
    by_cases h1 : (roundSphereMeasure 2 (0 : Euc 3) 1 Ω₁).toReal ≤ 2 * Real.pi
    · have hsub1 : Ω₁ ⊆ (spherePolygonTrace (by decide : 0 < 4)
          (fun i ↦ C.unitProj (bipyramid4EquatorialCycle.v i)))ᶜ :=
        hcompl ▸ Set.subset_union_left
      have hisop := spherical_isoperimetric_polygon hpoly hO1 hsub1 hfr1 h1
      have hcap := hlem.2.2 Ω₁ hO1 hsub1 hfr1 h1
      exact ⟨Ω₁, hO1, hne1, hsub1, hfr1, hpos_of_open hO1 hne1, h1, hisop, hcap.1, hcap.2⟩
    · have h2 : (roundSphereMeasure 2 (0 : Euc 3) 1 Ω₂).toReal ≤ 2 * Real.pi := by linarith
      have hsub2 : Ω₂ ⊆ (spherePolygonTrace (by decide : 0 < 4)
          (fun i ↦ C.unitProj (bipyramid4EquatorialCycle.v i)))ᶜ :=
        hcompl ▸ Set.subset_union_right
      have hisop := spherical_isoperimetric_polygon hpoly hO2 hsub2 hfr2 h2
      have hcap := hlem.2.2 Ω₂ hO2 hsub2 hfr2 h2
      exact ⟨Ω₂, hO2, hne2, hsub2, hfr2, hpos_of_open hO2 hne2, h2, hisop, hcap.1, hcap.2⟩
  · -- (b) `thm_combinatorial_log_tau` on `A_4` and `I_1`
    have hcf4 := thm_canonical_stacked_antiprism_closed_form 4 (by decide)
    have hlt4 := thm_combinatorial_log_tau
      (canonicalStackedAntiprism_midsphere 4 (by decide)) hcf4.1 hcf4.2.1
    have hcard4 : (Fintype.card (canonicalStackedAntiprism 4 (by decide)).Vertex : ℝ) = 12 := by
      exact_mod_cast (by rw [hcf4.2.2.1] :
        Fintype.card (canonicalStackedAntiprism 4 (by decide)).Vertex = 12)
    have hR4_le2 : (canonicalStackedAntiprism_midsphere 4 (by decide)).canCircumradius ≤ 2 := by
      rw [(hcf4.2.2.2.2.2.2.2.2 ⟨2, rfl⟩).1]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    obtain ⟨v_min, v_max, h1, h2, h3, h4, _⟩ :=
      hlt4.2.1 (by decide : 3 ≤ 6) (le_of_eq hcf4.2.2.2.2.1)
    have hmod4 := hlt4.1.2.1
    rw [hcard4] at hmod4
    have hlt1 := thm_combinatorial_log_tau
      canonicalIcosahedronI1_midsphere canonicalIcosahedronI1_hasEdgeSegmentTangency
      canonicalIcosahedronI1_structure.2.2.2.2.2.2.2.1
    have hcard1 : (Fintype.card canonicalIcosahedronI1.Vertex : ℝ) = 42 := by
      exact_mod_cast canonicalIcosahedronI1_structure.2.2.2.1
    have hmod1 := hlt1.1.2.1
    rw [hcard1] at hmod1
    obtain ⟨_, _, _, _, hu1, hu2, _⟩ :=
      hlt1.2.1 (by decide : 3 ≤ 7) canonicalIcosahedronI1_maxDegree_bounds.2
    exact ⟨⟨hlt4.1.1, hmod4, ⟨v_min, v_max, h1, h2, h3, h4⟩,
        hlt4.2.2 (by decide : 3 ≤ 6) (le_of_eq hcf4.2.2.2.2.1) hR4_le2⟩,
      ⟨hlt1.1.1, hmod1, hu1.trans hu2,
        hlt1.2.2 (by decide : 3 ≤ 7) canonicalIcosahedronI1_maxDegree_bounds.2
          canonicalIcosahedronI1_circumradius_le_two⟩⟩
  · -- (c) `thm_canonical_spectral_bounds` on `I_1` and `A_3`
    have hsp1 := thm_canonical_spectral_bounds
      canonicalIcosahedronI1_midsphere canonicalIcosahedronI1_hasEdgeSegmentTangency
    have hSimp1 : IsSimplicialPolytope canonicalIcosahedronI1 :=
      canonicalIcosahedronI1_structure.2.2.2.2.2.2.2.1
    have hcard1 : (Fintype.card canonicalIcosahedronI1.Vertex : ℝ) = 42 := by
      exact_mod_cast canonicalIcosahedronI1_structure.2.2.2.1
    have htau1_le : canonicalIcosahedronI1_midsphere.canPackingDistortion ≤ 3 / 2 :=
      canonicalIcosahedronI1_packingDistortion_and_degree.2.2.2.1.le
    have htheta1 := (hsp1.2.2.1 hSimp1).2.2.2.2 (by norm_num : (1 : ℝ) ≤ 3 / 2) htau1_le
    rw [hcard1] at htheta1
    have hp3_1_u := (hsp1.2.2.2 hSimp1).2 (by decide : 3 ≤ 7)
      canonicalIcosahedronI1_maxDegree_bounds.2
    have hp3_1_e := (hsp1.2.2.2 hSimp1).1 (by decide : 3 ≤ 7)
      canonicalIcosahedronI1_maxDegree_bounds.2 canonicalIcosahedronI1_circumradius_le_two
    have hcf3 := thm_canonical_stacked_antiprism_closed_form 3 (by decide)
    have hsp3 := thm_canonical_spectral_bounds
      (canonicalStackedAntiprism_midsphere 3 (by decide)) hcf3.1
    have hR3_le2 : (canonicalStackedAntiprism_midsphere 3 (by decide)).canCircumradius ≤ 2 :=
      (hcf3.2.2.2.2.2.2.2.1 ⟨1, rfl⟩).1.le
    have hp3_3_u := (hsp3.2.2.2 hcf3.2.1).2 (by decide : 3 ≤ 6) (le_of_eq hcf3.2.2.2.2.1)
    have hp3_3_e := (hsp3.2.2.2 hcf3.2.1).1 (by decide : 3 ≤ 6) (le_of_eq hcf3.2.2.2.2.1) hR3_le2
    exact ⟨⟨hp3_1_u.2.1, hp3_1_e.1, hsp1.1.2.2.2.2.2, htheta1.2.2.2.1, htheta1.2.2.2.2.1,
        hp3_1_u.2.2.2.2.2, hp3_1_e.2.2.2.2⟩,
      ⟨hp3_3_u.2.1, hp3_3_e.1, hp3_3_u.2.2.2.2.2, hp3_3_e.2.2.2.2⟩⟩

/-- **Suite 3B (`check_suite3b_rem13_and_ex14_trichotomy`)**:
concrete witness suite covering:
1. Remark 13 (`rem_diaconis_stroock_comparison_sharp`) on `P_can(I_1)` (`canonicalIcosahedronI1`)
   witnessing the strict crossover `1 / (3 N_V Δ) < spectralGapRW P` and `Δ^{1/3} < (N_V Δ)^{1/5}`;
2. Example 14 (`ex_canonical_sharpness_trichotomy`) across `B_4, B_6`, `A_3, A_4`, and
   `H_{2,2}, H_{4,3}, H_{10,10}` (including sharpened `(7/3)^{⌊s/2⌋}` and
   `log τ(H_{n,n}) = Θ(√N_V)`). -/
theorem check_suite3b_rem13_and_ex14_trichotomy :
    -- (d) Remark 13 (`rem_diaconis_stroock_comparison_sharp`) on `P_can(I_1)`
    (let P := canonicalIcosahedronI1
     let C := canonicalIcosahedronI1_midsphere
     let N_V := (Fintype.card P.Vertex : ℝ)
     let Δ := (P.combDiam : ℝ)
     let τ := C.canPackingDistortion
     5 ≤ P.combDiam ∧
     τ ^ 3 ≤ (1 / 2 : ℝ) * Δ ∧
     τ ^ 5 ≤ (1 / 24 : ℝ) * (N_V * Δ) ∧
     1 / (3 * N_V * Δ) < 3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V)) ∧
     1 / (3 * N_V * Δ) < spectralGapRW P ∧
     Δ ^ (1 / 3 : ℝ) < (N_V * Δ) ^ (1 / 5 : ℝ)) ∧
    -- (e) Example 14 (`ex_canonical_sharpness_trichotomy`) on `B_4, B_6`, `A_3, A_4`, `H_{n,s}`
    (((let P₄ := canonicalBipyramid 4 (by decide)
       let C₄ := canonicalBipyramid_midsphere 4 (by decide)
       C₄.canCircumradius = (Real.sin (Real.pi / 4))⁻¹ ∧
       (Real.sin (Real.pi / 4))⁻¹ ≤ rMaxBoundedDegree 4 ∧
       spectralGapRW P₄ = 1 ∧ (1 / 2 : ℝ) < spectralGapRW P₄) ∧
      (let P₆ := canonicalBipyramid 6 (by decide)
       let C₆ := canonicalBipyramid_midsphere 6 (by decide)
       C₆.canCircumradius = (Real.sin (Real.pi / 6))⁻¹ ∧
       (Real.sin (Real.pi / 6))⁻¹ ≤ rMaxBoundedDegree 6 ∧
       spectralGapRW P₆ = 3 / 4 ∧ (1 / 2 : ℝ) < spectralGapRW P₆)) ∧
     (0 < cConfExplicit 6 2 ∧
      (∀ (L : ℕ) (hL : 3 ≤ L), L = 3 ∨ L = 4 →
        let P_c := canonicalStackedAntiprism L hL
        let C := canonicalStackedAntiprism_midsphere L hL
        (∀ f : P_c.Vertex → ℝ,
          cConfExplicit 6 2 * discreteVar P_c (conformalProbMeasure C) f ≤
            (1 / 2 : ℝ) * ∑ u : P_c.Vertex,
              ∑ v ∈ P_c.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) ∧
        ((L : ℝ) - 1) * Real.log (Real.sqrt 3 + Real.sqrt 2) - Real.log (2 * Real.sqrt 3) ≤
          Real.log C.canPackingDistortion ∧
        Real.log C.canPackingDistortion ≤
          ((L : ℝ) - 1) * Real.log (Real.sqrt 3 + Real.sqrt 2))) ∧
     ((let H₂₂ := antiprismTentacle 2 2 (by decide) (by decide)
       (1 / 336 : ℝ) ≤ spectralGapRW H₂₂ ∧ H₂₂.combDiam ≤ 8 ∧
       ∀ (C : CanonicalMidsphere3 H₂₂), C.HasEdgeSegmentTangency →
         3 ≤ cycleNestingDepth C 3 ∧
         (3 / (7 * 24 - 8 : ℝ)) * (7 / 3 : ℝ) ^ (2 / 2) ≤ C.canPackingDistortion ^ 2) ∧
      (let H₄₃ := antiprismTentacle 4 3 (by decide) (by decide)
       (1 / 1056 : ℝ) ≤ spectralGapRW H₄₃ ∧ H₄₃.combDiam ≤ 16 ∧
       ∀ (C : CanonicalMidsphere3 H₄₃), C.HasEdgeSegmentTangency →
         4 ≤ cycleNestingDepth C 3 ∧
         (3 / (7 * 75 - 8 : ℝ)) * (7 / 3 : ℝ) ^ (3 / 2) ≤ C.canPackingDistortion ^ 2) ∧
      (let H₁₀ := antiprismTentacle 10 10 (by decide) (by decide)
       (1 / 8400 : ℝ) ≤ spectralGapRW H₁₀ ∧ H₁₀.combDiam ≤ 40 ∧
       ∀ (C : CanonicalMidsphere3 H₁₀), C.HasEdgeSegmentTangency →
         11 ≤ cycleNestingDepth C 3 ∧
         (3 / (7 * 432 - 8 : ℝ)) * (7 / 3 : ℝ) ^ (10 / 2) ≤ C.canPackingDistortion ^ 2 ∧
         (Real.sqrt 432 / 12 - 1 / 4) * Real.log (7 / 3) -
             (1 / 2 : ℝ) * Real.log ((7 * 432 - 8) / 3) ≤ Real.log C.canPackingDistortion ∧
         Real.log C.canPackingDistortion ≤
           2 * Real.sqrt 432 * Real.log (kappaRingUncond 8)))) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · -- (d) Remark 13 (`rem_diaconis_stroock_comparison_sharp`) on `P_can(I_1)`
    set P := canonicalIcosahedronI1
    set C := canonicalIcosahedronI1_midsphere
    have hSimp := canonicalIcosahedronI1_structure.2.2.2.2.2.2.2.1
    have hrem := rem_diaconis_stroock_comparison_sharp P hSimp C
      canonicalIcosahedronI1_hasEdgeSegmentTangency hSimp
    have h5_diam : 5 ≤ P.combDiam := canonicalIcosahedronI1_five_le_combDiam
    have hΔ5 : (5 : ℝ) ≤ (P.combDiam : ℝ) := by exact_mod_cast h5_diam
    have hcard42 : (Fintype.card P.Vertex : ℝ) = 42 := by
      exact_mod_cast canonicalIcosahedronI1_structure.2.2.2.1
    have htau_lt : C.canPackingDistortion < 13312 / 10000 :=
      canonicalIcosahedronI1_canPackingDistortion_bounds.2.2
    have htau_nn : 0 ≤ C.canPackingDistortion := C.canPackingDistortion_pos.le
    have htau3 : C.canPackingDistortion ^ 3 ≤ (1 / 2 : ℝ) * (P.combDiam : ℝ) := by
      have hp3 : C.canPackingDistortion ^ 3 ≤ (13312 / 10000 : ℝ) ^ 3 :=
        pow_le_pow_left₀ htau_nn htau_lt.le 3
      linarith
    have htau5 : C.canPackingDistortion ^ 5 ≤
        (1 / 24 : ℝ) * ((Fintype.card P.Vertex : ℝ) * (P.combDiam : ℝ)) := by
      have hp5 : C.canPackingDistortion ^ 5 ≤ (13312 / 10000 : ℝ) ^ 5 :=
        pow_le_pow_left₀ htau_nn htau_lt.le 5
      rw [hcard42]; linarith
    have hdom := hrem.2.2.2.2.2.2.1 htau3 htau5
    exact ⟨h5_diam, htau3, htau5, hdom.1, hdom.2, hrem.2.2.2.2.2.2.2⟩
  · -- (e) Example 14 (`ex_canonical_sharpness_trichotomy`) across `B_4, B_6`, `A_3, A_4`, `H_{n,s}`
    have hex := ex_canonical_sharpness_trichotomy
    have hB4 := hex.1 4 (by decide)
    have hB6 := hex.1 6 (by decide)
    have hgapB4 : spectralGapRW (canonicalBipyramid 4 (by decide)) = 1 := by
      have h := hB4.2.2.2.1
      rw [show 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
        Real.cos_pi_div_two] at h
      linarith
    have hgapB6 : spectralGapRW (canonicalBipyramid 6 (by decide)) = 3 / 4 := by
      have h := hB6.2.2.2.1
      rw [show 2 * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring,
        Real.cos_pi_div_three] at h
      linarith
    have hH22 := hex.2.2 2 2 (by decide) (by decide)
    have hH43 := hex.2.2 4 3 (by decide) (by decide)
    have hH10 := hex.2.2 10 10 (by decide) (by decide)
    refine ⟨⟨⟨hB4.2.1, hB4.2.2.1, hgapB4, hB4.2.2.2.2.1⟩,
        ⟨hB6.2.1, hB6.2.2.1, hgapB6, hB6.2.2.2.2.1⟩⟩,
      ⟨hex.2.1.1, fun L hL _ ↦ by
        have hAL := hex.2.1.2 L hL
        exact ⟨hAL.2.2.1, hAL.2.2.2.1, hAL.2.2.2.2⟩⟩,
      ⟨⟨(by norm_num : (1 / 336 : ℝ) ≤ (12 * (2 : ℝ) ^ 2 + 72 * 2 * 2)⁻¹).trans hH22.2.1,
          hH22.2.2.2.1, fun C hseg ↦ by
            have hc := hH22.2.2.2.2 C hseg
            exact ⟨hc.1, by simpa [show ((4 * 2 ^ 2 + 2 + 3 * 2 : ℕ) : ℝ) = 24 by norm_num] using
              hc.2.1⟩⟩,
       ⟨(by norm_num : (1 / 1056 : ℝ) ≤ (12 * (4 : ℝ) ^ 2 + 72 * 4 * 3)⁻¹).trans hH43.2.1,
          hH43.2.2.2.1, fun C hseg ↦ by
            have hc := hH43.2.2.2.2 C hseg
            exact ⟨hc.1, by simpa [show ((4 * 4 ^ 2 + 2 + 3 * 3 : ℕ) : ℝ) = 75 by norm_num] using
              hc.2.1⟩⟩,
       ⟨(by norm_num : (1 / 8400 : ℝ) ≤ (84 * (10 : ℝ) ^ 2)⁻¹).trans (hH10.1.trans hH10.2.1),
          hH10.2.2.2.1, fun C hseg ↦ by
            have hc := hH10.2.2.2.2 C hseg
            have h432 : ((4 * 10 ^ 2 + 2 + 3 * 10 : ℕ) : ℝ) = 432 := by norm_num
            have hsn := hc.2.2 rfl
            rw [h432] at hsn
            exact ⟨hc.1, by simpa [h432] using hc.2.1, hsn.1, hsn.2⟩⟩⟩⟩

/-! ### 4. Suite 4: Proposition 17, Table 2, Remark 18 & V7 Corollary 17 on `I_2, I_3` -/

/-- **Suite 4 (`check_suite4_canonical_I2_I3_complete_bundle`)**:
simultaneous concrete witness bundle for both `canonicalIcosahedronI2`
(`N_V = 162, |E| = 480, n_F = 320`) and `canonicalIcosahedronI3`
(`N_V = 642, |E| = 1920, n_F = 1280`), certifying:
1. Krawczyk residual, contraction, and unique exact root (`prop_canonical_I2_I3_interval`);
2. `CanonicalMidsphere3` (`c = 0, r_mid = 1`), `HasEdgeSegmentTangency`, `IsSimplicialPolytope`,
   strict facet acuteness, and `IntrinsicDelaunay3` with nonnegative edge/cotangent weights;
3. MainTheorem A (`thm_canonical_midsphere_ring_circumradius` Part 3 unconditional
   `C.canCircumradius ≤ rMaxBoundedDegree δ₀` & `kappaRingUncond δ₀`);
4. MainTheorem C (`thm_canonical_spectral_bounds` Parts 1–3 including `Θ_2(N_V⁻¹)` walk mixing,
   unconditional `cConfUncond`, and tighter `cConfExplicit` at `R₀ = 2`);
5. Table 2 `< 10^{-14}` enclosures for `R_can, t_min, t_max, τ`, and max facet angle;
6. V7 Corollary 17 (`canonicalIcosahedronI2_pos_roughBS_consequences`,
   `canonicalIcosahedronI3_pos_roughBS_consequences`);
7. Remark 18 (`rem_icosahedron_conformal_cone`) ratios `(1.137, 1.139)` and `(1.155, 1.157)`. -/
theorem check_suite4_canonical_I2_I3_complete_bundle :
    -- (a) Complete bundle on `canonicalIcosahedronI2` (`N_V = 162, |E| = 480, n_F = 320`)
    (let P₂ := canonicalIcosahedronI2
     let C₂ := canonicalIcosahedronI2_midsphere
     let D₂ := canonicalIcosahedronI2_delaunay3
     let M₂ := canonicalProbSkeletonSphereSpace C₂
     let rBox : ℝ := 1 / (10 : ℝ) ^ 30
     Fintype.card P₂.Vertex = 162 ∧
     P₂.oneSkeleton.edgeFinset.card = 480 ∧
     Fintype.card P₂.Facet = 320 ∧
     ((Fintype.card P₂.Vertex : ℤ) - P₂.oneSkeleton.edgeFinset.card +
       Fintype.card P₂.Facet = 2) ∧
     IsSimplicialPolytope P₂ ∧
     C₂.HasEdgeSegmentTangency ∧
     C₂.c = 0 ∧ C₂.r_mid = 1 ∧
     (∃! xStar : Fin 6 → ℝ,
       xStar ∈ Metric.closedBall i2XHat rBox ∧ edgeSystemF i2EdgeSpecs xStar = 0) ∧
     (∀ s : D₂.Cell × Fin 3, 0 ≤ D₂.delaunayEdgeWeight s) ∧
     (∀ u v : P₂.Vertex, 0 ≤ D₂.cotanWeight u v) ∧
     -- MainTheorem A (unconditional Part 3 at `δ₀ = 7`) & MainTheorem C (Parts 2 & 3)
     C₂.canCircumradius ≤ rMaxBoundedDegree 7 ∧
     (∀ ⦃u v : P₂.Vertex⦄, P₂.oneSkeleton.Adj u v →
       C₂.canTangentLen u / C₂.canTangentLen v ≤ kappaRingUncond 7) ∧
     3 / (7 * (2 : ℝ) ^ 3 * (1 + 3 * (2 : ℝ) ^ 2)) / 162 ≤ spectralGapRW P₂ ∧
     spectralGapRW P₂ ≤ 8 * Real.pi * (1 + 2 : ℝ) / 3 / 162 ∧
     0 < cConfUncond 7 ∧ 0 < cConfExplicit 7 2 ∧
     (∀ f : P₂.Vertex → ℝ,
       cConfUncond 7 * discreteVar P₂ (conformalProbMeasure C₂) f ≤
         (1 / 2 : ℝ) * ∑ u : P₂.Vertex,
           ∑ v ∈ P₂.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) ∧
     (∀ f : P₂.Vertex → ℝ,
       cConfExplicit 7 2 * discreteVar P₂ (conformalProbMeasure C₂) f ≤
         (1 / 2 : ℝ) * ∑ u : P₂.Vertex,
           ∑ v ∈ P₂.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) ∧
     -- Table 2 `< 10^{-14}` enclosures
     |C₂.canCircumradius - 10124726877920862 / 10 ^ 16| < 1 / 10 ^ 14 ∧
     |C₂.canTangentMin - 1045831793783280 / 10 ^ 16| < 1 / 10 ^ 14 ∧
     |C₂.canTangentMax - 1584327728878449 / 10 ^ 16| < 1 / 10 ^ 14 ∧
     |C₂.canPackingDistortion - 15148972696146176 / 10 ^ 16| < 1 / 10 ^ 14 ∧
     -- V7 Corollary 17 (`cor_pos_roughBS_consequences`) on `P_can(I_2)`
     maxVoronoiRadius C₂ / C₂.r_mid < Real.pi / 8 ∧
     (∀ (ν : Measure (canonicalProbVoronoiDiscretization C₂).NetCarrier) [IsProbabilityMeasure ν],
       perturbedWassersteinPlus (4 * maxVoronoiRadius C₂) ν M₂.reference ≤
         C₂.r_mid * Real.sqrt (2 * (TauCeti.boltzmannEntropy M₂.reference ν).toReal)) ∧
     Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C₂).NetCarrier) ≤
       Real.pi * C₂.r_mid + Real.sqrt (8 * Real.pi * C₂.r_mid * maxVoronoiRadius C₂)) ∧
    -- (b) Complete bundle on `canonicalIcosahedronI3` (`N_V = 642, |E| = 1920, n_F = 1280`)
    (let P₃ := canonicalIcosahedronI3
     let C₃ := canonicalIcosahedronI3_midsphere
     let D₃ := canonicalIcosahedronI3_delaunay3
     let M₃ := canonicalProbSkeletonSphereSpace C₃
     let rBox : ℝ := 1 / (10 : ℝ) ^ 30
     Fintype.card P₃.Vertex = 642 ∧
     P₃.oneSkeleton.edgeFinset.card = 1920 ∧
     Fintype.card P₃.Facet = 1280 ∧
     ((Fintype.card P₃.Vertex : ℤ) - P₃.oneSkeleton.edgeFinset.card +
       Fintype.card P₃.Facet = 2) ∧
     IsSimplicialPolytope P₃ ∧
     C₃.HasEdgeSegmentTangency ∧
     C₃.c = 0 ∧ C₃.r_mid = 1 ∧
     (∃! xStar : Fin 20 → ℝ,
       xStar ∈ Metric.closedBall i3XHat rBox ∧ edgeSystemF i3EdgeSpecs xStar = 0) ∧
     (∀ s : D₃.Cell × Fin 3, 0 ≤ D₃.delaunayEdgeWeight s) ∧
     (∀ u v : P₃.Vertex, 0 ≤ D₃.cotanWeight u v) ∧
     -- MainTheorem A (unconditional Part 3 at `δ₀ = 8`) & MainTheorem C (Parts 2 & 3)
     C₃.canCircumradius ≤ rMaxBoundedDegree 8 ∧
     (∀ ⦃u v : P₃.Vertex⦄, P₃.oneSkeleton.Adj u v →
       C₃.canTangentLen u / C₃.canTangentLen v ≤ kappaRingUncond 8) ∧
     3 / (7 * (2 : ℝ) ^ 3 * (1 + 3 * (2 : ℝ) ^ 2)) / 642 ≤ spectralGapRW P₃ ∧
     spectralGapRW P₃ ≤ 8 * Real.pi * (1 + 2 : ℝ) / 3 / 642 ∧
     0 < cConfUncond 8 ∧ 0 < cConfExplicit 8 2 ∧
     (∀ f : P₃.Vertex → ℝ,
       cConfUncond 8 * discreteVar P₃ (conformalProbMeasure C₃) f ≤
         (1 / 2 : ℝ) * ∑ u : P₃.Vertex,
           ∑ v ∈ P₃.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) ∧
     (∀ f : P₃.Vertex → ℝ,
       cConfExplicit 8 2 * discreteVar P₃ (conformalProbMeasure C₃) f ≤
         (1 / 2 : ℝ) * ∑ u : P₃.Vertex,
           ∑ v ∈ P₃.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) ∧
     -- Table 2 `< 10^{-14}` enclosures
     |C₃.canCircumradius - 10031496682809062 / 10 ^ 16| < 1 / 10 ^ 14 ∧
     |C₃.canTangentMin - 453466999146432 / 10 ^ 16| < 1 / 10 ^ 14 ∧
     |C₃.canTangentMax - 794308313697660 / 10 ^ 16| < 1 / 10 ^ 14 ∧
     |C₃.canPackingDistortion - 17516342207763708 / 10 ^ 16| < 1 / 10 ^ 14 ∧
     -- V7 Corollary 17 (`cor_pos_roughBS_consequences`) on `P_can(I_3)`
     maxVoronoiRadius C₃ / C₃.r_mid < Real.pi / 32 ∧
     Real.sqrt (8 * Real.pi * C₃.r_mid * maxVoronoiRadius C₃) / (Real.pi * C₃.r_mid) < 1 / 2 ∧
     (∀ (ν : Measure (canonicalProbVoronoiDiscretization C₃).NetCarrier) [IsProbabilityMeasure ν],
       perturbedWassersteinPlus (4 * maxVoronoiRadius C₃) ν M₃.reference ≤
         C₃.r_mid * Real.sqrt (2 * (TauCeti.boltzmannEntropy M₃.reference ν).toReal)) ∧
     Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C₃).NetCarrier) ≤
       Real.pi * C₃.r_mid + Real.sqrt (8 * Real.pi * C₃.r_mid * maxVoronoiRadius C₃)) ∧
    -- (c) Remark 18 (`rem_icosahedron_conformal_cone`) ratios
    (let τ₁ := canonicalIcosahedronI1_midsphere.canPackingDistortion
     let τ₂ := canonicalIcosahedronI2_midsphere.canPackingDistortion
     let τ₃ := canonicalIcosahedronI3_midsphere.canPackingDistortion
     (1137 / 1000 : ℝ) < τ₂ / τ₁ ∧ τ₂ / τ₁ < 1139 / 1000 ∧
     (1155 / 1000 : ℝ) < τ₃ / τ₂ ∧ τ₃ / τ₂ < 1157 / 1000 ∧
     (1148 / 1000 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 5) ∧ (2 : ℝ) ^ ((1 : ℝ) / 5) < 1150 / 1000) := by
  dsimp only
  obtain ⟨hP2, hP3⟩ := prop_canonical_I2_I3_interval
  have htr2 := prop_surface_spectral_transfer canonicalIcosahedronI2
  have htr3 := prop_surface_spectral_transfer canonicalIcosahedronI3
  have hdel2 := htr2.2.1.2.2.2 canonicalIcosahedronI2_delaunay3
  have hdel3 := htr3.2.1.2.2.2 canonicalIcosahedronI3_delaunay3
  have hSimp2 : IsSimplicialPolytope canonicalIcosahedronI2 :=
    canonicalIcosahedronI2_structure.2.2.2.2.1
  have hSimp3 : IsSimplicialPolytope canonicalIcosahedronI3 :=
    canonicalIcosahedronI3_structure.2.2.2.2.1
  have hA2 := (thm_canonical_midsphere_ring_circumradius
    canonicalIcosahedronI2_midsphere canonicalIcosahedronI2_hasEdgeSegmentTangency).2.2
    hSimp2 (by decide : 3 ≤ 7) canonicalIcosahedronI2_maxDegree_bounds.2
  have hA3 := (thm_canonical_midsphere_ring_circumradius
    canonicalIcosahedronI3_midsphere canonicalIcosahedronI3_hasEdgeSegmentTangency).2.2
    hSimp3 (by decide : 3 ≤ 8) canonicalIcosahedronI3_maxDegree_bounds.2
  have hsp2 := thm_canonical_spectral_bounds
    canonicalIcosahedronI2_midsphere canonicalIcosahedronI2_hasEdgeSegmentTangency
  have hsp3 := thm_canonical_spectral_bounds
    canonicalIcosahedronI3_midsphere canonicalIcosahedronI3_hasEdgeSegmentTangency
  have hcard2 : (Fintype.card canonicalIcosahedronI2.Vertex : ℝ) = 162 := by
    exact_mod_cast canonicalIcosahedronI2_structure.1
  have hcard3 : (Fintype.card canonicalIcosahedronI3.Vertex : ℝ) = 642 := by
    exact_mod_cast canonicalIcosahedronI3_structure.1
  have ht2 := canonicalIcosahedronI2_table2
  have ht3 := canonicalIcosahedronI3_table2
  have hR2_le2 : canonicalIcosahedronI2_midsphere.canCircumradius ≤ 2 := by linarith [ht2.2.1]
  have hR3_le2 : canonicalIcosahedronI3_midsphere.canCircumradius ≤ 2 := by linarith [ht3.2.1]
  have htau2_le2 : canonicalIcosahedronI2_midsphere.canPackingDistortion ≤ 2 := by
    linarith [ht2.2.2.2.2.2.2.2.1]
  have htau3_le2 : canonicalIcosahedronI3_midsphere.canPackingDistortion ≤ 2 := by
    linarith [ht3.2.2.2.2.2.2.2.1]
  have hth2 := (hsp2.2.2.1 hSimp2).2.2.2.2 (by norm_num : (1 : ℝ) ≤ 2) htau2_le2
  rw [hcard2] at hth2
  have hth3 := (hsp3.2.2.1 hSimp3).2.2.2.2 (by norm_num : (1 : ℝ) ≤ 2) htau3_le2
  rw [hcard3] at hth3
  have hp3_2_u := (hsp2.2.2.2 hSimp2).2 (by decide : 3 ≤ 7)
    canonicalIcosahedronI2_maxDegree_bounds.2
  have hp3_2_e := (hsp2.2.2.2 hSimp2).1 (by decide : 3 ≤ 7)
    canonicalIcosahedronI2_maxDegree_bounds.2 hR2_le2
  have hp3_3_u := (hsp3.2.2.2 hSimp3).2 (by decide : 3 ≤ 8)
    canonicalIcosahedronI3_maxDegree_bounds.2
  have hp3_3_e := (hsp3.2.2.2 hSimp3).1 (by decide : 3 ≤ 8)
    canonicalIcosahedronI3_maxDegree_bounds.2 hR3_le2
  have hcor2 := canonicalIcosahedronI2_pos_roughBS_consequences
  have hcor3 := canonicalIcosahedronI3_pos_roughBS_consequences
  refine ⟨?_, ?_, rem_icosahedron_conformal_cone⟩
  · exact ⟨hP2.2.2.2.1, hP2.2.2.2.2.1, hP2.2.2.2.2.2.1, hP2.2.2.2.2.2.2.1,
      hP2.2.2.2.2.2.2.2.1, hP2.2.2.2.2.2.2.2.2.1, hP2.2.2.2.2.2.2.2.2.2.1,
      hP2.2.2.2.2.2.2.2.2.2.2.1, hP2.2.2.1, hdel2.1, hdel2.2,
      hA2.1, hA2.2, hth2.2.2.2.1, hth2.2.2.2.2.1,
      hp3_2_u.2.1, hp3_2_e.1, hp3_2_u.2.2.2.2.2, hp3_2_e.2.2.2.2,
      hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hcor2.2.2.1, hcor2.2.2.2.2.2.1, hcor2.2.2.2.2.2.2.2⟩
  · exact ⟨hP3.2.2.2.1, hP3.2.2.2.2.1, hP3.2.2.2.2.2.1, hP3.2.2.2.2.2.2.1,
      hP3.2.2.2.2.2.2.2.1, hP3.2.2.2.2.2.2.2.2.1, hP3.2.2.2.2.2.2.2.2.2.1,
      hP3.2.2.2.2.2.2.2.2.2.2.1, hP3.2.2.1, hdel3.1, hdel3.2,
      hA3.1, hA3.2, hth3.2.2.2.1, hth3.2.2.2.2.1,
      hp3_3_u.2.1, hp3_3_e.1, hp3_3_u.2.2.2.2.2, hp3_3_e.2.2.2.2,
      hP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hcor3.2.2.1, hcor3.2.2.2.2.2.1, hcor3.2.2.2.2.2.2.2.1, hcor3.2.2.2.2.2.2.2.2.2⟩

/-! ### 5. Suite 5: Remark 20, Theorem 21 (All-$d$ Open Problem 4) & Audit-§4 Completions -/

/-- **Suite 5 (`check_suite5_rem20_thm21_and_audit4_completions`)**:
concrete witness suite covering:
1. Remark 20 (`rem_octahedron_subdivision_degeneration`): corner-angle degeneration on `O_1 .. O_5`
   (`octCornerCosAngle` strictly decreasing to `0`, no uniform acuteness bound, exact degree
   brackets around `81.58°, 87.82°, 89.45°, 89.86°, 89.97°`);
2. Theorem 21 (`thm_regular_intrinsic_diameters`) AND exact all-$d$ Open Problem 4 resolution
   (`thm_regular_intrinsic_diameters_exact_all_dim`) concretely evaluated at `d = 3, 4, 5` for
   `Q_d`, `β_d`, and `T_d` (explicitly certifying `D_{∂β_4} = 2 √(4 / 3)`, `D_{∂β_5} = √5`,
   `D_{∂T_4} = max 1 (5 / √24) = 5 / √24`, and `D_{∂T_5} = 1`);
3. Audit §4.1 (`thm_realization_invariants_v7`): `gammaStdSup ≤ (d + 1) / d ≤ 4 / 3` at
   `d = 3, 4, 5`;
4. Audit §4.8(a) (`geodesicIcosahedron_ball_measure_sandwich_sharp`): exact `c_k^{-3}` upper
   bound and `c_k^3` lower bound at `I_{32}` (`r = 1 / 2`);
5. Audit §4.8(b) (`geodesicIcosahedron_pos_graph_nonvacuity_uncond` on `I_3, I_4` and
   `geodesicOctahedron_pos_graph_nonvacuity_uncond` on `O_3, O_4`, zero external stretch
   hypothesis);
6. Audit §4.2 (`curvatureDimension_to_roughLambdaCDGenOpt_and_gen`,
   `roughLambdaCDGenOpt_zero_iff_roughLambdaCDGen`), Audit §4.6
   (`thm_BS_B_positive_consequences_p2` without `IsBounded`), and Audit §4.7
   (`thm_BS_sturm_limit_stability` on both the non-constant converging sequence `I_k → S^2` in
   `sturmEDist 2` and a positive-curvature compact converging sequence on `P_can(I_1)`). -/
theorem check_suite5_rem20_thm21_and_audit4_completions :
    -- (a) Remark 20 (`rem_octahedron_subdivision_degeneration`) on `O_1 .. O_5`
    ((∀ k : ℕ, 0 < octMinCosAngle k ∧ octMinCosAngle k ≤ octCornerCosAngle k) ∧
      octCornerCosAngle 5 < octCornerCosAngle 4 ∧
      octCornerCosAngle 4 < octCornerCosAngle 3 ∧
      octCornerCosAngle 3 < octCornerCosAngle 2 ∧
      octCornerCosAngle 2 < octCornerCosAngle 1 ∧
      Tendsto octCornerCosAngle atTop (𝓝 0) ∧
      Tendsto octMinCosAngle atTop (𝓝 0) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ octMinCosAngle k) ∧
      (81.575 < Real.arccos (octCornerCosAngle 1) * (180 / Real.pi) ∧
        Real.arccos (octCornerCosAngle 1) * (180 / Real.pi) < 81.585) ∧
      (87.815 < Real.arccos (octCornerCosAngle 2) * (180 / Real.pi) ∧
        Real.arccos (octCornerCosAngle 2) * (180 / Real.pi) < 87.825) ∧
      (89.445 < Real.arccos (octCornerCosAngle 3) * (180 / Real.pi) ∧
        Real.arccos (octCornerCosAngle 3) * (180 / Real.pi) < 89.455) ∧
      (89.855 < Real.arccos (octCornerCosAngle 4) * (180 / Real.pi) ∧
        Real.arccos (octCornerCosAngle 4) * (180 / Real.pi) < 89.865) ∧
      (89.965 < Real.arccos (octCornerCosAngle 5) * (180 / Real.pi) ∧
        Real.arccos (octCornerCosAngle 5) * (180 / Real.pi) < 89.975)) ∧
    -- (b) Theorem 21 & Exact All-$d$ Open Problem 4 at `d = 3, 4, 5` for `Q_d, β_d, T_d`
    ((boundaryDiam (unitHypercube 3 (by decide)) = Real.sqrt 5 ∧
      vertexBoundaryDiam (unitHypercube 3 (by decide)) (by decide) = Real.sqrt 5 ∧
      boundaryDiam (crossPolytope 3 (by decide)) = Real.sqrt 6 ∧
      vertexBoundaryDiam (crossPolytope 3 (by decide)) (by decide) = Real.sqrt 6 ∧
      boundaryDiam (regularSimplex 3 (by decide)) = 2 / Real.sqrt 3) ∧
     (boundaryDiam (unitHypercube 4 (by decide)) = Real.sqrt 6 ∧
      vertexBoundaryDiam (unitHypercube 4 (by decide)) (by decide) = Real.sqrt 6 ∧
      boundaryDiam (crossPolytope 4 (by decide)) = 2 * Real.sqrt (4 / 3) ∧
      vertexBoundaryDiam (crossPolytope 4 (by decide)) (by decide) = 2 * Real.sqrt (4 / 3) ∧
      boundaryDiam (crossPolytope 4 (by decide)) ≤ 2 * Real.sqrt 2 ∧
      boundaryDiam (regularSimplex 4 (by decide)) = max 1 (5 / Real.sqrt 24) ∧
      boundaryDiam (regularSimplex 4 (by decide)) = 5 / Real.sqrt 24) ∧
     (boundaryDiam (unitHypercube 5 (by decide)) = Real.sqrt 7 ∧
      vertexBoundaryDiam (unitHypercube 5 (by decide)) (by decide) = Real.sqrt 7 ∧
      boundaryDiam (crossPolytope 5 (by decide)) = Real.sqrt 5 ∧
      vertexBoundaryDiam (crossPolytope 5 (by decide)) (by decide) = Real.sqrt 5 ∧
      boundaryDiam (crossPolytope 5 (by decide)) ≤ 2 * Real.sqrt 2 ∧
      boundaryDiam (regularSimplex 5 (by decide)) = 1)) ∧
    -- (c) Audit §4.1 (`thm_realization_invariants_v7`) at `d = 3, 4, 5`
    ((gammaStdSup (regularSimplex 3 (by decide)) = 4 / 3 ∧
      gammaStdSup (unitHypercube 3 (by decide)) ≤ 4 / 3 ∧
      gammaStdSup (crossPolytope 3 (by decide)) = 1) ∧
     (gammaStdSup (regularSimplex 4 (by decide)) = 5 / 4 ∧
      gammaStdSup (unitHypercube 4 (by decide)) ≤ 5 / 4 ∧
      (5 / 4 : ℝ) ≤ 4 / 3 ∧
      gammaStdSup (crossPolytope 4 (by decide)) = 1) ∧
     (gammaStdSup (regularSimplex 5 (by decide)) = 6 / 5 ∧
      gammaStdSup (unitHypercube 5 (by decide)) ≤ 6 / 5 ∧
      (6 / 5 : ℝ) ≤ 4 / 3 ∧
      gammaStdSup (crossPolytope 5 (by decide)) = 1)) ∧
    -- (d) Audit §4.8(a) (`geodesicIcosahedron_ball_measure_sandwich_sharp` at `I_{32}`)
    (∀ x₀ : BoundaryPoint (geodesicIcosahedron 32),
      icoInballRadius 32 ^ 3 * Real.sin (icoInballRadius 32 * (1 / 2 : ℝ) / 2) ^ 2 ≤
        (boundaryMeasure (geodesicIcosahedron 32) (Metric.ball x₀ (1 / 2 : ℝ))).toReal ∧
      (boundaryMeasure (geodesicIcosahedron 32) (Metric.ball x₀ (1 / 2 : ℝ))).toReal ≤
        (icoInballRadius 32 ^ 3)⁻¹ *
          Real.sin ((1 / 2 : ℝ) / (2 * icoInballRadius 32)) ^ 2) ∧
    -- (e) Audit §4.8(b): unconditional positive graph rough-`CD` on `I_3, I_4, O_3, O_4`
    ((∀ k : ℕ, k = 3 ∨ k = 4 →
      let P_k := geodesicIcosahedron k
      let c_k := icoInballRadius k
      let h0 : (0 : Euc 3) ∈ interior P_k.carrier := (geodesicIcosahedron_structure k).2.1
      let M_comb := sphericalCombSkeletonVertexMMS P_k (by decide) h0 one_pos
      let Λ_GS := posGraphLambdaScale P_k c_k 1
      let K_GS := posGraphCurvature P_k 3 c_k
      let h_G0S := posGraphWeakScale P_k (by decide) h0 c_k 1 one_pos
      boundaryStretchFactor P_k ≤ Real.sqrt 2 ∧
      0 < K_GS ∧
      RoughLambdaCDGen M_comb Λ_GS h_G0S K_GS ((3 : ℝ) - 1) ∧
      Λ_GS * h_G0S < (P_k.combDiam : ℝ)) ∧
     (let O₃ := geodesicOctahedron 3
      let c₃ := octInballRadius 3
      let h0₃ := geodesicOctahedron_zero_mem_interior 3
      let O₄ := geodesicOctahedron 4
      let c₄ := octInballRadius 4
      let h0₄ := geodesicOctahedron_zero_mem_interior 4
      boundaryStretchFactor O₃ ≤ Real.sqrt 2 ∧
      0 < posGraphCurvature O₃ 3 c₃ ∧
      posGraphLambdaScale O₃ c₃ 1 * posGraphWeakScale O₃ (by decide) h0₃ c₃ 1 one_pos <
        (O₃.combDiam : ℝ) ∧
      boundaryStretchFactor O₄ ≤ Real.sqrt 2 ∧
      0 < posGraphCurvature O₄ 3 c₄ ∧
      posGraphLambdaScale O₄ c₄ 1 * posGraphWeakScale O₄ (by decide) h0₄ c₄ 1 one_pos <
        (O₄.combDiam : ℝ))) ∧
    -- (f) Audit §4.2, §4.6 (`thm_BS_B_positive_consequences_p2`), & §4.7
    -- (`thm_BS_sturm_limit_stability`)
    ((RoughLambdaCDGenOpt (SphereProbMMS 2 0 1 one_pos) 1 0 1 2 ∧
      RoughCDOpt (SphereProbMMS 2 0 1 one_pos) 0 1 2 ∧
      RoughLambdaCDGenOpt (boundaryVertexMMS (geodesicIcosahedron 3) (by decide)) 1
        (4 * boundaryVoronoiRadius (geodesicIcosahedron 3) (by decide)) 0 2) ∧
     (let C₁ := canonicalIcosahedronI1_midsphere
      let M₁ := canonicalProbSkeletonSphereSpace C₁
      let h₀ := 4 * maxVoronoiRadius C₁
      let h_s := Real.sqrt (8 * Real.pi * C₁.r_mid * maxVoronoiRadius C₁)
      RoughCurvP2 M₁ h₀ 1 ∧
      (∀ (ν : Measure (canonicalProbVoronoiDiscretization C₁).NetCarrier) [IsProbabilityMeasure ν],
        perturbedWassersteinPlus h₀ ν M₁.reference ≤
          Real.sqrt (2 * (TauCeti.boltzmannEntropy M₁.reference ν).toReal / 1)) ∧
      (∀ {r : ℝ}, 2 * Real.sqrt (2 * Real.log 2 / 1) + 4 * h₀ ≤ r →
        roughConcentrationFn M₁ r ≤ Real.exp (-1 * r ^ 2 / 8)) ∧
      (∀ {φ : (canonicalProbVoronoiDiscretization C₁).NetCarrier → ℝ} {L : ℝ},
        0 ≤ L → (∀ x y, |φ x - φ y| ≤ L * dist x y) → ∀ {ξ : ℝ}, 0 < ξ →
        ∫ x, Real.exp (ξ * φ x) ∂M₁.reference ≤
          Real.exp (ξ * ∫ x, φ x ∂M₁.reference + ξ ^ 2 / (2 * 1) * L ^ 2 + h₀ * ξ * L)) ∧
      Metric.diam M₁.support ≤ Real.sqrt ((2 - 1) / 1) * Real.pi + h_s) ∧
     (RoughCurv (UnitSphereProbMMS 3) 0 0 ∧
      RoughCD (UnitSphereProbMMS 3) 0 0 2 ∧
      RoughCurv (canonicalProbSkeletonSphereSpace canonicalIcosahedronI1_midsphere)
        (4 * maxVoronoiRadius canonicalIcosahedronI1_midsphere) 1 ∧
      RoughCD (canonicalProbSkeletonSphereSpace canonicalIcosahedronI1_midsphere)
        (4 * maxVoronoiRadius canonicalIcosahedronI1_midsphere) 1 2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Remark 20 (`rem_octahedron_subdivision_degeneration`)
    obtain ⟨hmin, _, hanti, _, hlimC, hlimM, hnoU, hb1, hb2, hb3, hb4, hb5⟩ :=
      rem_octahedron_subdivision_degeneration
    exact ⟨hmin, hanti (by decide : 4 < 5), hanti (by decide : 3 < 4),
      hanti (by decide : 2 < 3), hanti (by decide : 1 < 2),
      hlimC, hlimM, hnoU, hb1, hb2, hb3, hb4, hb5⟩
  · -- (b) Theorem 21 & Exact All-$d$ Open Problem 4 at `d = 3, 4, 5`
    have h3 := thm_regular_intrinsic_diameters 3 (by decide)
    have h4 := thm_regular_intrinsic_diameters 4 (by decide)
    have h4e := thm_regular_intrinsic_diameters_exact_all_dim 4 (by decide)
    have h5 := thm_regular_intrinsic_diameters 5 (by decide)
    have h5e := thm_regular_intrinsic_diameters_exact_all_dim 5 (by decide)
    have hβ4_eq : 2 * Real.sqrt ((4 : ℝ) / ((4 : ℝ) - 1)) = 2 * Real.sqrt (4 / 3) := by
      norm_num
    have hβ5_eq : 2 * Real.sqrt ((5 : ℝ) / ((5 : ℝ) - 1)) = Real.sqrt 5 := by
      have h54 : (5 : ℝ) / ((5 : ℝ) - 1) = 5 / 2 ^ 2 := by norm_num
      rw [h54, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    have hT4_raw :
        max (1 : ℝ) (((4 : ℝ) + 1) / Real.sqrt (2 * (4 : ℝ) * ((4 : ℝ) - 1))) =
          max 1 (5 / Real.sqrt 24) := by norm_num
    have hT4_eval : max (1 : ℝ) (5 / Real.sqrt 24) = 5 / Real.sqrt 24 := by
      rw [max_eq_right]
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), one_mul]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hT5_eval :
        max (1 : ℝ) (((5 : ℝ) + 1) / Real.sqrt (2 * (5 : ℝ) * ((5 : ℝ) - 1))) = 1 := by
      rw [show ((5 : ℝ) + 1) = 6 by norm_num, show 2 * (5 : ℝ) * ((5 : ℝ) - 1) = 40 by norm_num,
        max_eq_left]
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    refine ⟨⟨by simpa [show (3 : ℝ) + 2 = 5 by norm_num] using h3.1.1,
        by simpa [show (3 : ℝ) + 2 = 5 by norm_num] using h3.1.2,
        h3.2.1.2.2.2.1, h3.2.1.2.2.2.2, h3.2.2.2.2⟩,
      ⟨by simpa [show (4 : ℝ) + 2 = 6 by norm_num] using h4e.1,
        by simpa [show (4 : ℝ) + 2 = 6 by norm_num] using h4e.2.1,
        h4e.2.2.1.trans hβ4_eq, h4e.2.2.2.1.trans hβ4_eq, h4.2.1.2.2.1,
        h4e.2.2.2.2.trans hT4_raw, (h4e.2.2.2.2.trans hT4_raw).trans hT4_eval⟩,
      ⟨by simpa [show (5 : ℝ) + 2 = 7 by norm_num] using h5e.1,
        by simpa [show (5 : ℝ) + 2 = 7 by norm_num] using h5e.2.1,
        h5e.2.2.1.trans hβ5_eq, h5e.2.2.2.1.trans hβ5_eq, h5.2.1.2.2.1,
        h5e.2.2.2.2.trans hT5_eval⟩⟩
  · -- (c) Audit §4.1 (`thm_realization_invariants_v7`) at `d = 3, 4, 5`
    have hr3 := thm_realization_invariants_v7 3 (by decide)
      (unitHypercube 3 (by decide)) 3 (by decide)
    have hr4 := thm_realization_invariants_v7 4 (by decide)
      (unitHypercube 4 (by decide)) 3 (by decide)
    have hr5 := thm_realization_invariants_v7 5 (by decide)
      (unitHypercube 5 (by decide)) 3 (by decide)
    refine ⟨⟨by simpa [show ((3 : ℝ) + 1) / (3 : ℝ) = 4 / 3 by norm_num] using hr3.2.2.1.1,
        by simpa [show ((3 : ℝ) + 1) / (3 : ℝ) = 4 / 3 by norm_num] using hr3.1.2.2.2.1,
        hr3.2.1.1⟩,
      ⟨by simpa [show ((4 : ℝ) + 1) / (4 : ℝ) = 5 / 4 by norm_num] using hr4.2.2.1.1,
        by simpa [show ((4 : ℝ) + 1) / (4 : ℝ) = 5 / 4 by norm_num] using hr4.1.2.2.2.1,
        by simpa [show ((4 : ℝ) + 1) / (4 : ℝ) = 5 / 4 by norm_num] using hr4.1.2.2.2.2.1,
        hr4.2.1.1⟩,
      ⟨by simpa [show ((5 : ℝ) + 1) / (5 : ℝ) = 6 / 5 by norm_num] using hr5.2.2.1.1,
        by simpa [show ((5 : ℝ) + 1) / (5 : ℝ) = 6 / 5 by norm_num] using hr5.1.2.2.2.1,
        by simpa [show ((5 : ℝ) + 1) / (5 : ℝ) = 6 / 5 by norm_num] using hr5.1.2.2.2.2.1,
        hr5.2.1.1⟩⟩
  · -- (d) Audit §4.8(a) (`geodesicIcosahedron_ball_measure_sandwich_sharp` at `I_{32}`)
    intro x₀
    have hly := icoRec_lyapunov_bounds 32
    have hS32_lt : icoSMax 32 < 31 / 100 := (hly.2.2.2.1 (by decide)).1
    have hS32_nn : 0 ≤ icoSMax 32 := (hly.1.trans_le hly.2.1).le
    have hck_ge : (9 / 10 : ℝ) ≤ icoInballRadius 32 := by
      unfold icoInballRadius
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : icoSMax 32 ^ 2 ≤ (31 / 100 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hS32_nn hS32_lt.le 2
      linarith
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hr_le : (1 / 2 : ℝ) ≤ icoInballRadius 32 * Real.pi := by nlinarith
    exact geodesicIcosahedron_ball_measure_sandwich_sharp 32 x₀ (by norm_num) hr_le
  · -- (e) Audit §4.8(b): unconditional positive graph rough-`CD` on `I_3, I_4, O_3, O_4`
    obtain ⟨ho3, ho4⟩ := geodesicOctahedron_pos_graph_nonvacuity_uncond
    refine ⟨fun k hk ↦ ?_,
      ⟨ho3.1, ho3.2.1, ho3.2.2.2.2.2, ho4.1, ho4.2.1, ho4.2.2.2.2.2⟩⟩
    have hk3 : 3 ≤ k := by rcases hk with rfl | rfl <;> decide
    have hu := geodesicIcosahedron_pos_graph_nonvacuity_uncond k hk3
    exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.2.2⟩
  · -- (f) Audit §4.2, §4.6 (`thm_BS_B_positive_consequences_p2`), & §4.7
    -- (`thm_BS_sturm_limit_stability`)
    -- 1. Audit §4.2:
    have hCD_sph : (SphereMMS 2 0 1 one_pos).CurvatureDimension 1 2 := by
      have h := sphere_curvatureDimension (by decide : 1 ≤ 2) (0 : Euc 3) one_pos
      have hK1 : (((2 : ℕ) : ℝ) - 1) / (1 : ℝ) ^ 2 = 1 := by norm_num
      have hN2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hK1, hN2] at h
      exact h
    have hCD_prob : (SphereProbMMS 2 0 1 one_pos).CurvatureDimension 1 2 := by
      have h := (sphereToProbEquiv 2 (0 : Euc 3) one_pos).curvatureDimension (by norm_num) hCD_sph
      simpa [one_pow, div_one] using h
    have hOptS2 := curvatureDimension_to_roughLambdaCDGenOpt_and_gen hCD_prob
    have h32 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
    have hI3_weak : RoughCD (boundaryVertexMMS (geodesicIcosahedron 3) (by decide))
        (4 * boundaryVoronoiRadius (geodesicIcosahedron 3) (by decide)) 0 2 := by
      have h := (thm_calibrated_rough_curvature_v7 (geodesicIcosahedron 3) (by decide)).1.1
      rw [h32] at h
      exact h
    have hI3_opt : RoughLambdaCDGenOpt (boundaryVertexMMS (geodesicIcosahedron 3) (by decide)) 1
        (4 * boundaryVoronoiRadius (geodesicIcosahedron 3) (by decide)) 0 2 :=
      (roughLambdaCDGenOpt_zero_iff_roughLambdaCDGen _ 1 _ 2).mpr
        ((roughLambdaCDGen_one_iff_roughCD _ _ 0 2).mpr hI3_weak)
    -- 2. Audit §4.6 (`thm_BS_B_positive_consequences_p2` without `IsBounded`):
    set C₁ := canonicalIcosahedronI1_midsphere
    set M₁ := canonicalProbSkeletonSphereSpace C₁
    set h₀ := 4 * maxVoronoiRadius C₁
    set h_s := Real.sqrt (8 * Real.pi * C₁.r_mid * maxVoronoiRadius C₁)
    have hrmid1 : C₁.r_mid = 1 := rfl
    have h16 := prop_pos_roughBS_3polyhedra_v7 canonicalIcosahedronI1 C₁
    have hCurv1 : RoughCurv M₁ h₀ 1 := by
      have h := (h16.2.1 h₀ le_rfl).2.1
      simpa [hrmid1] using h
    have hCDs1 : RoughCDs M₁ h_s 1 2 := by
      have h := (h16.2.2.1 h_s le_rfl).1
      simpa [hrmid1] using h
    have hCurvP2 : RoughCurvP2 M₁ h₀ 1 :=
      (roughCurvP2_iff_roughCurv_of_isBounded M₁
        (canonicalProbSkeletonSphereSpace_isBounded_support C₁) h₀ 1).mpr hCurv1
    obtain ⟨x₀_net⟩ : Nonempty (canonicalProbVoronoiDiscretization C₁).NetCarrier :=
      ⟨(canonicalProbVoronoiDiscretization C₁).netPoint
        ⟨0, (canonicalProbVoronoiDiscretization C₁).hk⟩⟩
    have hm2_1 : TauCeti.HasFiniteMoment 2 M₁.reference :=
      TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀_net BoundedSpace.bounded_univ
        (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    have hh₀_nn : 0 ≤ h₀ := mul_nonneg (by norm_num) (maxVoronoiRadius_pos C₁).le
    have hhs_pos : 0 < h_s := Real.sqrt_pos.mpr
      (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) C₁.r_mid_pos)
        (maxVoronoiRadius_pos C₁))
    have hp2 := thm_BS_B_positive_consequences_p2 M₁
    -- 3. Audit §4.7 (`thm_BS_sturm_limit_stability`) — non-constant `I_k → S^2` AND `K = 1`
    have h13 : (1 : ℕ) ≤ 3 := by decide
    have : ∀ k : ℕ, CompactSpace
        (boundaryVoronoiDiscretization (geodesicIcosahedron k) h13).NetCarrier :=
      fun _ ↦ Finite.compactSpace
    have : ∀ k : ℕ, IsProbabilityMeasure
        (boundaryVertexMMS (geodesicIcosahedron k) h13).reference :=
      fun k ↦ isProbabilityMeasure_boundaryVertexMMS (geodesicIcosahedron k) (by decide)
    have : IsProbabilityMeasure (UnitSphereProbMMS 3).reference :=
      isProbabilityMeasure_unitSphereProbMeasure (by decide : 2 ≤ 3)
    obtain ⟨_, _, _, _, hR_tend, _, _, _, _, hD_tend, _⟩ := prop_asymptotic_vanishing.2.2
    have h4R_tend : Tendsto
        (fun k ↦ 4 * boundaryVoronoiRadius (geodesicIcosahedron k) h13) atTop (𝓝 0) := by
      simpa using hR_tend.const_mul (4 : ℝ)
    have hstab_I := thm_BS_sturm_limit_stability
      (fun k ↦ boundaryVertexMMS (geodesicIcosahedron k) h13)
      (UnitSphereProbMMS 3)
      (h_n := fun k ↦ 4 * boundaryVoronoiRadius (geodesicIcosahedron k) h13)
      (K_n := fun _ ↦ (0 : ℝ)) (N_n := fun _ ↦ (2 : ℝ))
      (h := 0) (K := 0) (N := 2)
      (fun k ↦ mul_nonneg (by norm_num)
        (boundaryVoronoiRadius_pos (geodesicIcosahedron k) (by decide)).le)
      (fun _ ↦ by norm_num) hD_tend h4R_tend tendsto_const_nhds tendsto_const_nhds
    have hI_allCurv : ∀ k : ℕ,
        RoughCurv (boundaryVertexMMS (geodesicIcosahedron k) h13)
          (4 * boundaryVoronoiRadius (geodesicIcosahedron k) h13) 0 :=
      fun k ↦ (thm_calibrated_rough_curvature_v7 (geodesicIcosahedron k) (by decide)).1.2.2.1
        le_rfl
    have hI_allCD : ∀ k : ℕ,
        RoughCD (boundaryVertexMMS (geodesicIcosahedron k) h13)
          (4 * boundaryVoronoiRadius (geodesicIcosahedron k) h13) 0 2 := fun k ↦ by
      have h := (thm_calibrated_rough_curvature_v7 (geodesicIcosahedron k) (by decide)).1.1
      rw [h32] at h
      exact h
    -- Positive-curvature `K = 1, N = 2` compact converging sequence on `P_can(I_1)`:
    have : CompactSpace (canonicalProbVoronoiDiscretization C₁).NetCarrier := Finite.compactSpace
    have hD_const : Tendsto
        (fun _ : ℕ ↦ TauCeti.sturmEDist 2 M₁.reference M₁.reference) atTop (𝓝 0) := by
      simp [TauCeti.sturmEDist_self]
    have hh_seq : Tendsto (fun n : ℕ ↦ h₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 h₀) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add hinv
    have hstab_pos := thm_BS_sturm_limit_stability
      (fun _ : ℕ ↦ M₁) M₁
      (h_n := fun n ↦ h₀ + 1 / ((n : ℝ) + 1))
      (K_n := fun _ ↦ (1 : ℝ)) (N_n := fun _ ↦ (2 : ℝ))
      (h := h₀) (K := 1) (N := 2)
      (fun n ↦ by positivity) (fun _ ↦ by norm_num)
      hD_const hh_seq tendsto_const_nhds tendsto_const_nhds
    have hCD1_seq : ∀ n : ℕ, RoughCD M₁ (h₀ + 1 / ((n : ℝ) + 1)) 1 2 := fun n ↦ by
      have h := (h16.2.1 (h₀ + 1 / ((n : ℝ) + 1)) (le_add_of_nonneg_right (by positivity))).1
      simpa [hrmid1] using h
    have hCurv1_seq : ∀ n : ℕ, RoughCurv M₁ (h₀ + 1 / ((n : ℝ) + 1)) 1 := fun n ↦ by
      have h := (h16.2.1 (h₀ + 1 / ((n : ℝ) + 1)) (le_add_of_nonneg_right (by positivity))).2.1
      simpa [hrmid1] using h
    exact ⟨⟨hOptS2.1, hOptS2.2.2.1, hI3_opt⟩,
      ⟨hCurvP2,
        fun ν _ ↦ hp2.1 hm2_1 one_pos hh₀_nn hCurvP2 ν
          (canonicalProbSkeletonSphereSpace_boltzmannEntropy_ne_top C₁ ν),
        fun hr ↦ (hp2.2.1 hm2_1 one_pos hh₀_nn hCurvP2).2 hr,
        fun {φ L} hL hlip {ξ} hξ ↦ (hp2.2.2.1 hm2_1 one_pos hh₀_nn hCurvP2 hL hlip hξ).2,
        hp2.2.2.2.2 hhs_pos one_pos (by norm_num) hCDs1⟩,
      ⟨hstab_I.1 hI_allCurv, hstab_I.2 hI_allCD,
        hstab_pos.1 hCurv1_seq, hstab_pos.2 hCD1_seq⟩⟩

end Checks

end
