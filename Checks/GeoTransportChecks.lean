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

/-!
# Adversarial Transport & Non-Vacuity Witnesses (`Checks/GeoTransportChecks.lean`, Gate G5.1 & G5.4)

This module provides machine-checked adversarial separation and anti-vacuity witnesses for `M7`
(Gate G5.1 and Gate G5.4):

1. **Gate G5.1 (Discrete Non-Geodesic Separation — Necessity of Roughness $h > 0$)**:
   On the discrete two-point metric-measure space $X = (\{0, 1\}, d, \tfrac{1}{2}\delta_0 +
   \tfrac{1}{2}\delta_1)$ with $d(0, 1) = 1$, exact Lott–Sturm–Villani curvature
   `TauCeti.MetricMeasureSpace.CurvatureDimensionInfinity X K` (and hence finite-dimensional
   `CurvatureDimension X K N` for all `1 ≤ N`) **fails for every `K : ℝ`**
   (`twoPoint_not_curvatureDimensionInfinity`, `twoPoint_not_curvatureDimension`), whereas
   Bonciocat's strong rough curvature `RoughCDs` **holds** with explicit `K > 0, h > 0` on
   `optimalPathMMS Cube3` (`thm_LinearHirsch_BS`) and with `K = 0, h > 0` on
   `combGraphBoxMMS Cube3` (`lem_threePolytopal_graph_nonnegBS`).
2. **Gate G5.4 (Transversal Strip Non-Convergence — Remark 7)**:
   Instantiates `rem_transversal_strip_sturmEDist_ge` on `unitSquare2` (`[0, 1]^2`) witnessing a
   strictly positive uniform lower bound `0 < transversalStripLowerBound` on Sturm's
   $\mathbb{D}$-distance for all subdivision scales `n ≥ 2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric RoughRicciPolytopes
open scoped ENNReal NNReal

namespace Checks

/-! ### 1. Gate G5.1: Two-Point Discrete Space Fails Exact `CD(K, ∞)` & `CD(K, N)` for All `K` -/

/-- Discrete two-point carrier `{0, 1}` with `dist zero one = 1`. -/
inductive TwoPointCarrier : Type
  | zero : TwoPointCarrier
  | one : TwoPointCarrier
  deriving DecidableEq

namespace TwoPointCarrier

/-- Isometric coordinate embedding into `ℝ` sending `zero ↦ 0` and `one ↦ 1`. -/
def toReal : TwoPointCarrier → ℝ
  | zero => 0
  | one => 1

theorem toReal_injective : Function.Injective toReal := by
  intro a b h
  cases a <;> cases b <;> simp [toReal] at h ⊢

instance instFintype : Fintype TwoPointCarrier where
  elems := {zero, one}
  complete x := by cases x <;> simp

instance instMetricSpace : MetricSpace TwoPointCarrier :=
  MetricSpace.induced toReal toReal_injective inferInstance

@[simp]
theorem dist_zero_one : dist zero one = 1 := by
  change |toReal zero - toReal one| = 1
  norm_num [toReal]

instance instMeasurableSpace : MeasurableSpace TwoPointCarrier :=
  borel TwoPointCarrier

instance instBorelSpace : BorelSpace TwoPointCarrier :=
  ⟨rfl⟩

instance instDiscreteTopology : DiscreteTopology TwoPointCarrier :=
  Finite.instDiscreteTopology

instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace TwoPointCarrier := by
  infer_instance

instance instCompactSpace : CompactSpace TwoPointCarrier :=
  ⟨(Set.toFinite (Set.univ : Set TwoPointCarrier)).isCompact⟩

instance instCompleteSpace : CompleteSpace TwoPointCarrier :=
  completeSpace_of_isComplete_univ isCompact_univ.isComplete

instance instSecondCountableTopology : SecondCountableTopology TwoPointCarrier :=
  letI : TopologicalSpace.SeparableSpace TwoPointCarrier :=
    ⟨⟨Set.univ, Set.to_countable Set.univ, dense_univ⟩⟩
  UniformSpace.secondCountable_of_separable TwoPointCarrier

instance instBoundedSpace : BoundedSpace TwoPointCarrier :=
  ⟨(Set.toFinite (Set.univ : Set TwoPointCarrier)).isBounded⟩

end TwoPointCarrier

/-- Uniform two-point probability measure $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$. -/
def twoPointMeasure : Measure TwoPointCarrier :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac TwoPointCarrier.zero +
    (1 / 2 : ℝ≥0∞) • Measure.dirac TwoPointCarrier.one

instance instIsFiniteMeasureTwoPoint : IsFiniteMeasure twoPointMeasure := by
  refine ⟨?_⟩
  simp only [twoPointMeasure, FunLike.coe_add, Pi.add_apply, smul_apply,
    MeasurableSet.univ, Measure.dirac_apply', Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  norm_num

/-- Discrete two-point metric-measure space $(\{0, 1\}, d, \frac{1}{2}\delta_0 +
\frac{1}{2}\delta_1)$ with $d(0, 1) = 1$. -/
def TwoPointMMS : TauCeti.MetricMeasureSpace TwoPointCarrier :=
  TauCeti.MetricMeasureSpace.ofFinite twoPointMeasure

theorem twoPointMMS_support_eq_pair :
    TwoPointMMS.support = {TwoPointCarrier.zero, TwoPointCarrier.one} := by
  rw [TauCeti.MetricMeasureSpace.support_def, TwoPointMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite]
  ext x
  have hx_univ : x ∈ ({TwoPointCarrier.zero, TwoPointCarrier.one} : Set TwoPointCarrier) := by
    cases x <;> simp
  simp only [hx_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have hU_meas : MeasurableSet U := DiscreteMeasurableSpace.forall_measurableSet U
  have hpos : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  cases x
  · calc (0 : ℝ≥0∞) < 1 / 2 := hpos
      _ = ((1 / 2 : ℝ≥0∞) • Measure.dirac TwoPointCarrier.zero) U := by
          simp [Measure.dirac_apply' _ hU_meas, hxU]
      _ ≤ twoPointMeasure U := Measure.le_add_right le_rfl U
  · calc (0 : ℝ≥0∞) < 1 / 2 := hpos
      _ = ((1 / 2 : ℝ≥0∞) • Measure.dirac TwoPointCarrier.one) U := by
          simp [Measure.dirac_apply' _ hU_meas, hxU]
      _ ≤ twoPointMeasure U := Measure.le_add_left le_rfl U

theorem twoPointMMS_support_eq_univ : TwoPointMMS.support = Set.univ := by
  rw [twoPointMMS_support_eq_pair]
  ext x
  cases x <;> simp

/-- **Gate G5.1a**: Exact `CurvatureDimensionInfinity` ($CD(K, \infty)$) fails on the discrete
two-point space `TwoPointMMS` for **every** `K : ℝ`, proving that positive roughness `h > 0` is
genuinely indispensable on discrete graphs. -/
theorem twoPoint_not_curvatureDimensionInfinity (K : ℝ) :
    ¬ TwoPointMMS.CurvatureDimensionInfinity K :=
  TauCeti.MetricMeasureSpace.not_curvatureDimensionInfinity_of_support_eq_pair
    (by decide : TwoPointCarrier.zero ≠ TwoPointCarrier.one)
    twoPointMMS_support_eq_pair K

/-- **Gate G5.1b**: Exact finite-dimensional `CurvatureDimension` ($CD(K, N)$) likewise fails on
`TwoPointMMS` for **every** `K : ℝ` and `1 ≤ N`. -/
theorem twoPoint_not_curvatureDimension (K : ℝ) {N : ℝ} (hN : 1 ≤ N) :
    ¬ TwoPointMMS.CurvatureDimension K N := fun hCD ↦
  twoPoint_not_curvatureDimensionInfinity K
    (curvatureDimensionInfinity_of_curvatureDimension TwoPointMMS
      twoPointMMS_support_eq_univ hN hCD)

/-- **Gate G5.1 Separation Summary**: While exact `CD(K, ∞)` fails for all `K ∈ ℝ` on discrete
spaces (`TwoPointMMS`), strong rough curvature `RoughCDs` holds both with strictly positive
curvature `K > 0, h > 0` on `optimalPathMMS Cube3` (`thm_LinearHirsch_BS`) and with non-negative
curvature `K = 0, h > 0` on `combGraphBoxMMS Cube3` (`lem_threePolytopal_graph_nonnegBS`). -/
theorem check_discrete_rough_vs_exact_separation :
    (dist TwoPointCarrier.zero TwoPointCarrier.one = 1 ∧
      ∀ K : ℝ, ¬ TwoPointMMS.CurvatureDimensionInfinity K) ∧
    (∃ K h : ℝ, 0 < K ∧ 0 < h ∧
      RoughCDs (optimalPathMMS Cube3 (by decide)) h K 2) ∧
    (∃ C_G : ℝ, 0 < C_G ∧
      RoughCDs (combGraphBoxMMS Cube3 (by decide)) C_G 0 2) := by
  refine ⟨⟨TwoPointCarrier.dist_zero_one, twoPoint_not_curvatureDimensionInfinity⟩, ?_, ?_⟩
  · obtain ⟨hK, _, hCDs, _⟩ := thm_LinearHirsch_BS_curvatureForm (N := 2) Cube3 (by decide)
    exact ⟨_, optimalRoughScale Cube3 (by decide), hK,
      optimalRoughScale_pos Cube3 (by decide), hCDs⟩
  · obtain ⟨hC, _, hCDs, _⟩ := lem_threePolytopal_graph_nonnegBS Cube3
    exact ⟨_, hC, hCDs⟩

/-! ### 2. Gate G5.4: Transversal Strip Non-Convergence Witness on `[0, 1]^2` (Remark 7) -/

/-- **Gate G5.4 (`check_transversal_strip_nonconvergence`)**: concrete instantiation of
`rem_transversal_strip_sturmEDist_ge` on `unitSquare2 = [0, 1]^2` with explicit positive lower
bound `0 < transversalStripLowerBound`. -/
theorem check_transversal_strip_nonconvergence :
    0 < transversalStripLowerBound ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
        ENNReal.ofReal transversalStripLowerBound ≤
          TauCeti.sturmEDist 2 unitSquareMeasure (transversalStripMeasure n) :=
  rem_transversal_strip_sturmEDist_ge

end Checks

end
