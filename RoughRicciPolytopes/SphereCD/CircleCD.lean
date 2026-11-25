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

public import RoughRicciPolytopes.SphereCD.SphericalMetricMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Convex.McCannCondition
import TauCeti.Analysis.Convex.MongeAmpere.Decomposition
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Basic
import TauCeti.MeasureTheory.OptimalTransport.Duality.Attainment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.DisplacementConvexity

/-!
# Unconditional `CD(0, 1)` on the Unit Circle $S^1$ (`M3`)

This module proves unconditionally that the intrinsic unit circle
`SphereMMS 1 0 1 one_pos` satisfies Sturm's synthetic curvature-dimension condition `CD(0, 1)`:

* `circle_curvatureDimension`: `(SphereMMS 1 0 1 one_pos).CurvatureDimension 0 1`.

The proof unwraps any pair of absolutely continuous laws on $S^1$ across a differentiability angle
`θ₀` of the periodic Brenier–McCann potential `u(θ) := θ ^ 2 / 2 - φ(circleParam θ)` associated to
a Kantorovich dual certificate `(q, φ, ψ)`, lifts McCann's 1D displacement interpolation
`T_t(θ) := (1 - t) θ + t ∇u(θ)` to a geodesic dynamic plan on $S^1$ (since `|∇u(θ) - θ| ≤ π`
everywhere on the differentiability locus), identifies `roundSphereMeasure 1 0 1` with Lebesgue
measure on any half-open fundamental domain `[y, y + 2π)` via the 1D area formula
`MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image`, and concludes by
`TauCeti.internalEnergy_map_smul_add_smul_gradient_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Module
open scoped ENNReal NNReal Topology RealInnerProductSpace unitInterval Gradient

namespace RoughRicciPolytopes

section CircleGeometry

/-- First standard basis vector `(1, 0)` of `Euc 2`. -/
def circleE0 : Euc 2 := EuclideanSpace.single 0 1

/-- Second standard basis vector `(0, 1)` of `Euc 2`. -/
def circleE1 : Euc 2 := EuclideanSpace.single 1 1

private theorem inner_circleE0_self : ⟪circleE0, circleE0⟫ = 1 := by
  simp [circleE0]

private theorem inner_circleE1_self : ⟪circleE1, circleE1⟫ = 1 := by
  simp [circleE1]

private theorem inner_circleE0_circleE1 : ⟪circleE0, circleE1⟫ = 0 := by
  simp [circleE0, circleE1, EuclideanSpace.inner_single_right]

private theorem inner_circleE1_circleE0 : ⟪circleE1, circleE0⟫ = 0 := by
  simp [circleE0, circleE1, EuclideanSpace.inner_single_right]

private theorem euc2_eq_inner_basis (z : Euc 2) :
    z = ⟪z, circleE0⟫ • circleE0 + ⟪z, circleE1⟫ • circleE1 := by
  ext i
  fin_cases i <;> simp [circleE0, circleE1, EuclideanSpace.inner_single_right]

private theorem inner_basis_sq_sum (z : Euc 2) :
    ⟪z, circleE0⟫ ^ 2 + ⟪z, circleE1⟫ ^ 2 = ‖z‖ ^ 2 := by
  conv_rhs => rw [← real_inner_self_eq_norm_sq, euc2_eq_inner_basis z]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_circleE0_self, inner_circleE1_self, inner_circleE0_circleE1,
    inner_circleE1_circleE0]
  ring

/-- Unit-speed parametrization `θ ↦ (cos θ, sin θ)` in `Euc 2`. -/
def circleVec (θ : ℝ) : Euc 2 :=
  Real.cos θ • circleE0 + Real.sin θ • circleE1

theorem inner_circleVec (θ₁ θ₂ : ℝ) :
    ⟪circleVec θ₁, circleVec θ₂⟫ = Real.cos (θ₁ - θ₂) := by
  rw [Real.cos_sub]
  simp only [circleVec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_circleE0_self, inner_circleE1_self, inner_circleE0_circleE1,
    inner_circleE1_circleE0]
  ring

theorem norm_circleVec (θ : ℝ) : ‖circleVec θ‖ = 1 := by
  have hsq : ‖circleVec θ‖ ^ 2 = 1 ^ 2 := by
    rw [one_pow, ← real_inner_self_eq_norm_sq, inner_circleVec, sub_self, Real.cos_zero]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private theorem hasDerivAt_circleVec (θ : ℝ) :
    HasDerivAt circleVec (-Real.sin θ • circleE0 + Real.cos θ • circleE1) θ := by
  refine HasDerivAt.congr_of_eventuallyEq
    ((((Real.hasDerivAt_cos θ).smul_const circleE0).add
      ((Real.hasDerivAt_sin θ).smul_const circleE1)).congr_deriv (by simp [neg_smul]))
    (Eventually.of_forall fun _ ↦ rfl)

private theorem differentiableAt_circleVec (θ : ℝ) : DifferentiableAt ℝ circleVec θ :=
  (hasDerivAt_circleVec θ).differentiableAt

private theorem norm_deriv_circleVec (θ : ℝ) :
    ‖-Real.sin θ • circleE0 + Real.cos θ • circleE1‖ = 1 := by
  have heq : -Real.sin θ • circleE0 + Real.cos θ • circleE1 =
      circleVec (θ + Real.pi / 2) := by
    simp [circleVec, Real.cos_add, Real.sin_add, neg_smul]
  rw [heq, norm_circleVec]

private theorem normDet_fderiv_circleVec (θ : ℝ) :
    (fderiv ℝ circleVec θ).normDet = 1 := by
  have hf := (hasDerivAt_circleVec θ).hasFDerivAt.fderiv
  rw [LinearMap.normDet_eq_norm_apply_one, ContinuousLinearMap.coe_coe, hf,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, norm_deriv_circleVec]

private theorem injective_fderiv_circleVec (θ : ℝ) :
    Function.Injective (fderiv ℝ circleVec θ) := by
  intro a b hab
  have hf := (hasDerivAt_circleVec θ).hasFDerivAt.fderiv
  rw [hf, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.toSpanSingleton_apply] at hab
  have hsub : (a - b) • (-Real.sin θ • circleE0 + Real.cos θ • circleE1) = 0 := by
    rw [sub_smul, hab, sub_self]
  have hn := congrArg norm hsub
  rw [norm_smul, norm_deriv_circleVec, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at hn
  exact sub_eq_zero.mp hn

/-- Universal covering map `ℝ → RoundSphere 1 0 1`. -/
def circleParam (θ : ℝ) : RoundSphere 1 0 1 :=
  RoundSphere.ofSphere ⟨circleVec θ, by rw [mem_sphere_zero_iff_norm, norm_circleVec]⟩

instance : Nonempty (RoundSphere 1 0 1) :=
  ⟨circleParam 0⟩

@[simp]
theorem coeEuc_circleParam (θ : ℝ) : (circleParam θ).coeEuc = circleVec θ :=
  rfl

theorem dist_circleParam (θ₁ θ₂ : ℝ) :
    dist (circleParam θ₁) (circleParam θ₂) = Real.arccos (Real.cos (θ₁ - θ₂)) := by
  rw [RoundSphere.dist_eq_mul_arccos one_pos]
  simp [circleParam, RoundSphere.val, inner_circleVec]

theorem dist_circleParam_eq_abs {θ₁ θ₂ : ℝ} (h : |θ₁ - θ₂| ≤ Real.pi) :
    dist (circleParam θ₁) (circleParam θ₂) = |θ₁ - θ₂| := by
  rw [dist_circleParam, ← Real.cos_abs (θ₁ - θ₂), Real.arccos_cos (abs_nonneg _) h]

theorem dist_circleParam_le_abs (θ₁ θ₂ : ℝ) :
    dist (circleParam θ₁) (circleParam θ₂) ≤ |θ₁ - θ₂| := by
  rcases le_or_gt |θ₁ - θ₂| Real.pi with h | h
  · rw [dist_circleParam_eq_abs h]
  · rw [dist_circleParam]
    exact (Real.arccos_le_pi _).trans h.le

theorem lipschitz_circleParam : LipschitzWith 1 circleParam :=
  LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ by
    simpa [Real.dist_eq, one_mul] using dist_circleParam_le_abs θ₁ θ₂

theorem continuous_circleParam : Continuous circleParam :=
  lipschitz_circleParam.continuous

theorem circleParam_add_two_pi (θ : ℝ) :
    circleParam (θ + 2 * Real.pi) = circleParam θ := by
  apply RoundSphere.ext; apply Subtype.ext
  simp [circleParam, circleVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem circleParam_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    circleParam (θ + k * (2 * Real.pi)) = circleParam θ := by
  apply RoundSphere.ext; apply Subtype.ext
  simp [circleParam, circleVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem injOn_circleParam_Ico (θ₀ : ℝ) :
    InjOn circleParam (Ico θ₀ (θ₀ + 2 * Real.pi)) := by
  have haux : ∀ {a b : ℝ}, a ∈ Ico θ₀ (θ₀ + 2 * Real.pi) → b ∈ Ico θ₀ (θ₀ + 2 * Real.pi) →
      a ≤ b → circleParam a = circleParam b → a = b := by
    intro a b ha hb hab heq
    rcases hab.eq_or_lt with rfl | hlt
    · rfl
    exfalso
    rcases le_or_gt (b - a) Real.pi with hpi | hpi
    · have hd : dist (circleParam b) (circleParam a) = b - a := by
        rw [dist_circleParam_eq_abs (by rw [abs_of_pos (sub_pos.mpr hlt)]; exact hpi),
          abs_of_pos (sub_pos.mpr hlt)]
      rw [heq, dist_self] at hd
      linarith
    · have hlt2 : b - a < 2 * Real.pi := by linarith [ha.1, hb.2]
      have hdiff_pos : 0 < a + 2 * Real.pi - b := by linarith
      have hdiff_le : |a + 2 * Real.pi - b| ≤ Real.pi := by
        rw [abs_of_pos hdiff_pos]; linarith
      have hd : dist (circleParam (a + 2 * Real.pi)) (circleParam b) = a + 2 * Real.pi - b := by
        rw [dist_circleParam_eq_abs hdiff_le, abs_of_pos hdiff_pos]
      rw [circleParam_add_two_pi, heq, dist_self] at hd
      linarith
  intro θ₁ h₁ θ₂ h₂ heq
  rcases le_total θ₁ θ₂ with hle | hle
  · exact haux h₁ h₂ hle heq
  · exact (haux h₂ h₁ hle heq.symm).symm

private theorem injOn_circleVec_Ico (θ₀ : ℝ) :
    InjOn circleVec (Ico θ₀ (θ₀ + 2 * Real.pi)) := fun _ h₁ _ h₂ heq ↦
  injOn_circleParam_Ico θ₀ h₁ h₂ (RoundSphere.ext (Subtype.ext heq))

/-- Principal Borel angle representative in `[-π, π]` via `arccos` and sign of the second
coordinate. -/
def circleRawAngle (x : RoundSphere 1 0 1) : ℝ :=
  if 0 ≤ ⟪x.coeEuc, circleE1⟫ then Real.arccos ⟪x.coeEuc, circleE0⟫
  else -Real.arccos ⟪x.coeEuc, circleE0⟫

private theorem measurable_circleRawAngle : Measurable circleRawAngle := by
  have hc0 : Measurable fun x : RoundSphere 1 0 1 ↦ ⟪x.coeEuc, circleE0⟫ :=
    (continuous_id.inner continuous_const).measurable.comp
      RoundSphere.measurableEmbedding_coeEuc.measurable
  have hc1 : Measurable fun x : RoundSphere 1 0 1 ↦ ⟪x.coeEuc, circleE1⟫ :=
    (continuous_id.inner continuous_const).measurable.comp
      RoundSphere.measurableEmbedding_coeEuc.measurable
  exact Measurable.ite (measurableSet_le measurable_const hc1)
    (Real.continuous_arccos.measurable.comp hc0)
    ((Real.continuous_arccos.measurable.comp hc0).neg)

private theorem circleParam_circleRawAngle (x : RoundSphere 1 0 1) :
    circleParam (circleRawAngle x) = x := by
  have hnorm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  have hsq : ⟪x.coeEuc, circleE0⟫ ^ 2 + ⟪x.coeEuc, circleE1⟫ ^ 2 = 1 := by
    rw [inner_basis_sq_sum, hnorm, one_pow]
  have hc0_le : -1 ≤ ⟪x.coeEuc, circleE0⟫ ∧ ⟪x.coeEuc, circleE0⟫ ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg ⟪x.coeEuc, circleE1⟫, sq_nonneg (⟪x.coeEuc, circleE0⟫ + 1),
      sq_nonneg (⟪x.coeEuc, circleE0⟫ - 1)]
  have hsin_arccos : Real.sin (Real.arccos ⟪x.coeEuc, circleE0⟫) = |⟪x.coeEuc, circleE1⟫| := by
    rw [Real.sin_arccos, show 1 - ⟪x.coeEuc, circleE0⟫ ^ 2 = ⟪x.coeEuc, circleE1⟫ ^ 2 by linarith,
      Real.sqrt_sq_eq_abs]
  apply RoundSphere.ext; apply Subtype.ext
  change circleVec (circleRawAngle x) = x.coeEuc
  conv_rhs => rw [euc2_eq_inner_basis x.coeEuc]
  dsimp only [circleRawAngle, circleVec]
  split_ifs with h1
  · rw [Real.cos_arccos hc0_le.1 hc0_le.2, hsin_arccos, abs_of_nonneg h1]
  · rw [Real.cos_neg, Real.sin_neg, Real.cos_arccos hc0_le.1 hc0_le.2, hsin_arccos,
      abs_of_neg (lt_of_not_ge h1), neg_neg]

/-- Borel measurable inverse `RoundSphere 1 0 1 → ℝ` into `Ico θ₀ (θ₀ + 2 * Real.pi)`. -/
def circleUnwrap (θ₀ : ℝ) (x : RoundSphere 1 0 1) : ℝ :=
  circleRawAngle x - ⌊(circleRawAngle x - θ₀) / (2 * Real.pi)⌋ * (2 * Real.pi)

theorem measurable_circleUnwrap (θ₀ : ℝ) : Measurable (circleUnwrap θ₀) := by
  have hfl_int : Measurable (Int.floor : ℝ → ℤ) := by
    intro s _
    rw [← biUnion_preimage_singleton Int.floor s]
    refine MeasurableSet.biUnion (to_countable s) fun k _ ↦ ?_
    have heq : Int.floor ⁻¹' {k} = Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext u; simp
    rw [heq]; exact measurableSet_Ico
  have hfl : Measurable fun x : RoundSphere 1 0 1 ↦
      (⌊(circleRawAngle x - θ₀) / (2 * Real.pi)⌋ : ℝ) :=
    measurable_from_top.comp
      (hfl_int.comp ((measurable_circleRawAngle.sub_const θ₀).div_const (2 * Real.pi)))
  exact measurable_circleRawAngle.sub (hfl.mul_const (2 * Real.pi))

theorem circleUnwrap_mem_Ico (θ₀ : ℝ) (x : RoundSphere 1 0 1) :
    circleUnwrap θ₀ x ∈ Ico θ₀ (θ₀ + 2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set q := (circleRawAngle x - θ₀) / (2 * Real.pi)
  have hle : (⌊q⌋ : ℝ) * (2 * Real.pi) ≤ circleRawAngle x - θ₀ :=
    (le_div_iff₀ h2pi).mp (Int.floor_le q)
  have hlt : circleRawAngle x - θ₀ < ((⌊q⌋ : ℝ) + 1) * (2 * Real.pi) := by
    have h1 : q < (⌊q⌋ : ℝ) + 1 := Int.lt_floor_add_one q
    exact (div_lt_iff₀ h2pi).mp h1
  dsimp only [circleUnwrap]
  exact ⟨by linarith, by linarith⟩

theorem circleParam_circleUnwrap (θ₀ : ℝ) (x : RoundSphere 1 0 1) :
    circleParam (circleUnwrap θ₀ x) = x := by
  have heq : circleUnwrap θ₀ x =
      circleRawAngle x + (-⌊(circleRawAngle x - θ₀) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
    dsimp only [circleUnwrap]; push_cast; ring
  rw [heq, circleParam_add_int_mul_two_pi, circleParam_circleRawAngle]

theorem circleUnwrap_circleParam {θ₀ θ : ℝ} (hθ : θ ∈ Ico θ₀ (θ₀ + 2 * Real.pi)) :
    circleUnwrap θ₀ (circleParam θ) = θ :=
  injOn_circleParam_Ico θ₀ (circleUnwrap_mem_Ico θ₀ (circleParam θ)) hθ
    (circleParam_circleUnwrap θ₀ (circleParam θ))

/-! ### Surface Measure on $S^1$ and Rényi Entropy Transfer on `[y₀, y₀ + 2π)` -/

theorem map_circleParam_restrict_Ico (θ₀ : ℝ) :
    (volume.restrict (Ico θ₀ (θ₀ + 2 * Real.pi))).map circleParam = roundSphereMeasure 1 0 1 := by
  ext A hA
  rw [Measure.map_apply continuous_circleParam.measurable hA,
    Measure.restrict_apply (hA.preimage continuous_circleParam.measurable),
    roundSphereMeasure_apply]
  set s := circleParam ⁻¹' A ∩ Ico θ₀ (θ₀ + 2 * Real.pi)
  have hs : MeasurableSet s :=
    (hA.preimage continuous_circleParam.measurable).inter measurableSet_Ico
  have himg : circleVec '' s = RoundSphere.coeEuc '' A := by
    ext z
    simp only [s, mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨θ, ⟨hθA, _⟩, rfl⟩
      exact ⟨circleParam θ, hθA, rfl⟩
    · rintro ⟨x, hxA, rfl⟩
      refine ⟨circleUnwrap θ₀ x, ⟨?_, circleUnwrap_mem_Ico θ₀ x⟩, ?_⟩
      · rwa [circleParam_circleUnwrap]
      · exact congrArg RoundSphere.coeEuc (circleParam_circleUnwrap θ₀ x)
  have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hs
    (fun θ _ ↦ differentiableAt_circleVec θ) (fun θ _ ↦ injective_fderiv_circleVec θ)
    ((injOn_circleVec_Ico θ₀).mono inter_subset_right)
  simp only [Module.finrank_self, normDet_fderiv_circleVec, ENNReal.ofReal_one, setLIntegral_one,
    himg] at harea
  exact harea

theorem roundSphereMeasure_one_singleton (p : RoundSphere 1 0 1) :
    roundSphereMeasure 1 0 1 {p} = 0 := by
  rw [← map_circleParam_restrict_Ico 0,
    Measure.map_apply continuous_circleParam.measurable (measurableSet_singleton p),
    Measure.restrict_apply (continuous_circleParam.measurable (measurableSet_singleton p))]
  have hsub : circleParam ⁻¹' {p} ∩ Ico 0 (0 + 2 * Real.pi) ⊆ {circleUnwrap 0 p} := by
    rintro θ ⟨hθp, hθI⟩
    rw [mem_preimage, mem_singleton_iff] at hθp
    rw [mem_singleton_iff, ← hθp, circleUnwrap_circleParam hθI]
  exact measure_mono_null hsub (by simp)

private theorem map_circleParam_eq_withDensity (y₀ : ℝ) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν_ac : ν ≪ volume) (hν_supp : ν (Ico y₀ (y₀ + 2 * Real.pi))ᶜ = 0) :
    ν.map circleParam =
      (roundSphereMeasure 1 0 1).withDensity (fun x ↦ ν.rnDeriv volume (circleUnwrap y₀ x)) := by
  set I_y := Ico y₀ (y₀ + 2 * Real.pi)
  have hI_meas : MeasurableSet I_y := measurableSet_Ico
  have hg_meas : Measurable fun x : RoundSphere 1 0 1 ↦ ν.rnDeriv volume (circleUnwrap y₀ x) :=
    (Measure.measurable_rnDeriv ν volume).comp (measurable_circleUnwrap y₀)
  ext A hA
  rw [Measure.map_apply continuous_circleParam.measurable hA, withDensity_apply _ hA,
    ← map_circleParam_restrict_Ico y₀,
    setLIntegral_map hA hg_meas continuous_circleParam.measurable,
    Measure.restrict_restrict (hA.preimage continuous_circleParam.measurable)]
  have hcongr : ∫⁻ θ in circleParam ⁻¹' A ∩ I_y,
      ν.rnDeriv volume (circleUnwrap y₀ (circleParam θ)) =
      ∫⁻ θ in circleParam ⁻¹' A ∩ I_y, ν.rnDeriv volume θ :=
    setLIntegral_congr_fun ((hA.preimage continuous_circleParam.measurable).inter hI_meas)
      fun θ hθ ↦ by rw [circleUnwrap_circleParam hθ.2]
  rw [hcongr, ← withDensity_apply _ ((hA.preimage continuous_circleParam.measurable).inter hI_meas),
    Measure.withDensity_rnDeriv_eq _ _ hν_ac]
  have hdiff : ν ((circleParam ⁻¹' A) \ I_y) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) hν_supp
  rw [← measure_inter_add_sdiff (circleParam ⁻¹' A) hI_meas, hdiff, add_zero]

private theorem map_circleParam_absCont_of_absCont (y₀ : ℝ) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν_ac : ν ≪ volume) (hν_supp : ν (Ico y₀ (y₀ + 2 * Real.pi))ᶜ = 0) :
    ν.map circleParam ≪ roundSphereMeasure 1 0 1 := by
  rw [map_circleParam_eq_withDensity y₀ hν_ac hν_supp]
  exact withDensity_absolutelyContinuous _ _

private theorem absCont_of_map_circleParam_absCont (y₀ : ℝ) {ν : Measure ℝ}
    (hν_map : ν.map circleParam ≪ roundSphereMeasure 1 0 1)
    (hν_supp : ν (Ico y₀ (y₀ + 2 * Real.pi))ᶜ = 0) :
    ν ≪ volume := by
  set I_y := Ico y₀ (y₀ + 2 * Real.pi)
  have hI_meas : MeasurableSet I_y := measurableSet_Ico
  intro B hB0
  set B_hull := toMeasurable volume B
  have hBh_meas : MeasurableSet B_hull := measurableSet_toMeasurable volume B
  have hBh0 : volume B_hull = 0 := by rwa [measure_toMeasurable]
  suffices h0 : ν B_hull = 0 from measure_mono_null (subset_toMeasurable volume B) h0
  set B_int := B_hull ∩ I_y
  have hBint_meas : MeasurableSet B_int := hBh_meas.inter hI_meas
  set E_sph : Set (RoundSphere 1 0 1) := circleUnwrap y₀ ⁻¹' B_int
  have hE_meas : MeasurableSet E_sph := hBint_meas.preimage (measurable_circleUnwrap y₀)
  have hσ0 : roundSphereMeasure 1 0 1 E_sph = 0 := by
    rw [← map_circleParam_restrict_Ico y₀,
      Measure.map_apply continuous_circleParam.measurable hE_meas,
      Measure.restrict_apply (hE_meas.preimage continuous_circleParam.measurable)]
    have hsub : circleParam ⁻¹' E_sph ∩ I_y ⊆ B_hull := by
      rintro θ ⟨hθE, hθI⟩
      have hmem : circleUnwrap y₀ (circleParam θ) ∈ B_int := hθE
      rw [circleUnwrap_circleParam hθI] at hmem
      exact hmem.1
    exact measure_mono_null hsub hBh0
  have hνE0 : (ν.map circleParam) E_sph = 0 := hν_map hσ0
  rw [Measure.map_apply continuous_circleParam.measurable hE_meas] at hνE0
  have hsub_int : B_int ⊆ circleParam ⁻¹' E_sph := by
    rintro θ ⟨hθB, hθI⟩
    change circleUnwrap y₀ (circleParam θ) ∈ B_int
    rw [circleUnwrap_circleParam hθI]
    exact ⟨hθB, hθI⟩
  have hν_int0 : ν B_int = 0 := measure_mono_null hsub_int hνE0
  have hν_diff0 : ν (B_hull \ I_y) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hν_supp
  rw [← measure_inter_add_sdiff B_hull hI_meas, hν_int0, hν_diff0, add_zero]

private theorem renyiEntropy_map_circleParam (y₀ : ℝ) {N' : ℝ} (hN' : 0 < N')
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hν_ac : ν ≪ volume)
    (hν_supp : ν (Ico y₀ (y₀ + 2 * Real.pi))ᶜ = 0) :
    TauCeti.renyiEntropy N' (roundSphereMeasure 1 0 1) (ν.map circleParam) =
      TauCeti.renyiEntropy N' volume ν := by
  have : IsFiniteMeasure (roundSphereMeasure 1 0 1) :=
    isFiniteMeasure_roundSphereMeasure 1 0 one_pos
  set I_y := Ico y₀ (y₀ + 2 * Real.pi)
  have hI_meas : MeasurableSet I_y := measurableSet_Ico
  set g : RoundSphere 1 0 1 → ℝ≥0∞ := fun x ↦ ν.rnDeriv volume (circleUnwrap y₀ x)
  have hg_meas : Measurable g :=
    (Measure.measurable_rnDeriv ν volume).comp (measurable_circleUnwrap y₀)
  rw [map_circleParam_eq_withDensity y₀ hν_ac hν_supp,
    TauCeti.renyiEntropy_withDensity hg_meas.aemeasurable (Or.inl hN'),
    TauCeti.renyiEntropy_eq_neg_lintegral hN']
  congr 2
  rw [← map_circleParam_restrict_Ico y₀,
    lintegral_map (f := fun x ↦ g x * g x ^ (-N'⁻¹))
      (hg_meas.mul (hg_meas.pow_const _)) continuous_circleParam.measurable]
  have hcongr_I : ∫⁻ θ in I_y, g (circleParam θ) * g (circleParam θ) ^ (-N'⁻¹) =
      ∫⁻ θ in I_y, ν.rnDeriv volume θ * ν.rnDeriv volume θ ^ (-N'⁻¹) :=
    setLIntegral_congr_fun hI_meas fun θ hθ ↦ by
      dsimp only [g]
      rw [circleUnwrap_circleParam hθ]
  have hcompl0 : ∫⁻ θ in I_yᶜ, ν.rnDeriv volume θ * ν.rnDeriv volume θ ^ (-N'⁻¹) = 0 := by
    have hrn0 : ∫⁻ θ in I_yᶜ, ν.rnDeriv volume θ = 0 := by
      rw [← withDensity_apply _ hI_meas.compl, Measure.withDensity_rnDeriv_eq _ _ hν_ac, hν_supp]
    have hae0 : ∀ᵐ θ ∂(volume.restrict I_yᶜ), ν.rnDeriv volume θ = 0 :=
      (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp hrn0
    have hae_prod : (fun θ ↦ ν.rnDeriv volume θ * ν.rnDeriv volume θ ^ (-N'⁻¹)) =ᵐ[
        volume.restrict I_yᶜ] 0 :=
      hae0.mono fun θ hθ ↦ by dsimp only [Pi.zero_apply]; rw [hθ, zero_mul]
    rw [lintegral_congr_ae hae_prod]
    simp
  conv_rhs => rw [← lintegral_add_compl _ hI_meas]
  rw [hcongr_I, hcompl0, add_zero]

end CircleGeometry

/-! ### Main Theorem: `(SphereMMS 1 0 1 one_pos).CurvatureDimension 0 1` -/

private theorem gradient_eq_deriv_real {u : ℝ → ℝ} {θ : ℝ} (hd : DifferentiableAt ℝ u θ) :
    HasGradientAt u (deriv u θ) θ ∧ (∇ u) θ = deriv u θ := by
  have hgrad : HasGradientAt u (deriv u θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hd.hasDerivAt.hasFDerivAt.congr_fderiv ?_
    ext
    simp [InnerProductSpace.toDual_apply_apply, mul_comm]
  exact ⟨hgrad, hgrad.gradient⟩

private theorem subgradient_mono_real {f : ℝ → EReal} {θ₁ θ₂ s₁ s₂ : ℝ} (hlt : θ₁ < θ₂)
    (h₁ : s₁ ∈ TauCeti.subdifferential (innerₗ ℝ) f θ₁)
    (h₂ : s₂ ∈ TauCeti.subdifferential (innerₗ ℝ) f θ₂) :
    s₁ ≤ s₂ := by
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ ℝ) h₁ h₂
  simp only [innerₗ_apply_apply, RCLike.inner_apply, RCLike.conj_to_real] at hmono
  have hprod : 0 ≤ (θ₂ - θ₁) * (s₂ - s₁) := by linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hlt))

/-- **Unconditional Synthetic `CD(0, 1)` on the Unit Circle $S^1$ (`M3`)**:
`(SphereMMS 1 0 1 one_pos).CurvatureDimension 0 1`. -/
theorem circle_curvatureDimension :
    (SphereMMS 1 0 1 one_pos).CurvatureDimension 0 1 := by
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff]
  intro μ₀ μ₁ hac₀ hac₁ _ _
  set m_sph := roundSphereMeasure 1 0 1
  change ((μ₀ : ProbabilityMeasure (RoundSphere 1 0 1)) : Measure (RoundSphere 1 0 1)) ≪ m_sph
    at hac₀
  change ((μ₁ : ProbabilityMeasure (RoundSphere 1 0 1)) : Measure (RoundSphere 1 0 1)) ≪ m_sph
    at hac₁
  set ν₀ : Measure (RoundSphere 1 0 1) :=
    ((μ₀ : ProbabilityMeasure (RoundSphere 1 0 1)) : Measure (RoundSphere 1 0 1))
  set ν₁ : Measure (RoundSphere 1 0 1) :=
    ((μ₁ : ProbabilityMeasure (RoundSphere 1 0 1)) : Measure (RoundSphere 1 0 1))
  have : IsProbabilityMeasure ν₀ := inferInstance
  have : IsProbabilityMeasure ν₁ := inferInstance
  have : IsFiniteMeasure m_sph := isFiniteMeasure_roundSphereMeasure 1 0 one_pos
  -- Step 1: Kantorovich dual certificate for `c_half (x, y) := dist x y ^ 2 / 2`.
  let c_half : RoundSphere 1 0 1 × RoundSphere 1 0 1 → ℝ := fun z ↦ dist z.1 z.2 ^ 2 / 2
  have hc_cont : Continuous c_half :=
    ((continuous_fst.dist continuous_snd).pow 2).div_const 2
  have hc_nn : ∀ z, 0 ≤ c_half z := fun z ↦ by dsimp only [c_half]; positivity
  have hc_bdd : BddAbove (range c_half) := by
    refine ⟨Real.pi ^ 2 / 2, forall_mem_range.mpr fun z ↦ ?_⟩
    dsimp only [c_half]
    have hd : dist z.1 z.2 ≤ Real.pi := by
      simpa using RoundSphere.dist_le_pi_mul_radius zero_le_one z.1 z.2
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hd 2) zero_le_two
  obtain ⟨q, φ, ψ, hcert, hφ_eq, _⟩ :=
    TauCeti.exists_isDualCertificate_of_continuous (μ := ν₀) (ν := ν₁) hc_cont hc_nn hc_bdd
  have : IsProbabilityMeasure q := hcert.toIsCoupling.isProbabilityMeasure
  have hfeas : ∀ x y, φ x + ψ y ≤ dist x y ^ 2 / 2 :=
    (TauCeti.dualFeasible_ofReal_iff hc_nn φ ψ).mp hcert.dualFeasible
  -- Optimality of `q` for `edist z.1 z.2 ^ (2 : ℝ) = 2 * ENNReal.ofReal (c_half z)`.
  have hcost_two (z : RoundSphere 1 0 1 × RoundSphere 1 0 1) :
      edist z.1 z.2 ^ (2 : ℝ) = ENNReal.ofReal 2 * ENNReal.ofReal (c_half z) := by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two,
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    dsimp only [c_half]; ring
  have hq_opt : TauCeti.IsOptimalCoupling
      (fun z : RoundSphere 1 0 1 × RoundSphere 1 0 1 ↦ edist z.1 z.2 ^ (2 : ℝ)) q ν₀ ν₁ := by
    refine TauCeti.isOptimalCoupling_iff.mpr ⟨hcert.toIsCoupling, fun q' hq' ↦ ?_⟩
    simp_rw [hcost_two]
    have hm_c : Measurable fun z ↦ ENNReal.ofReal (c_half z) :=
      ENNReal.measurable_ofReal.comp hc_cont.measurable
    rw [lintegral_const_mul _ hm_c, lintegral_const_mul _ hm_c]
    exact mul_le_mul_right (hcert.isOptimalCoupling.lintegral_le hq') _
  -- Step 2: `Real.pi`-Lipschitz continuity of `φ` and convexity of `u(θ) = θ ^ 2 / 2 - φ(p(θ))`.
  have hφ_lip : ∀ x₁ x₂ : RoundSphere 1 0 1, |φ x₁ - φ x₂| ≤ Real.pi * dist x₁ x₂ := by
    have hle : ∀ x₁ x₂ : RoundSphere 1 0 1, φ x₁ - φ x₂ ≤ Real.pi * dist x₁ x₂ := by
      intro x₁ x₂
      have hle_y : ∀ y, φ x₁ - Real.pi * dist x₁ x₂ ≤ c_half (x₂, y) - ψ y := by
        intro y
        have h1 : φ x₁ ≤ c_half (x₁, y) - ψ y := by dsimp only [c_half]; linarith [hfeas x₁ y]
        have hd1 : dist x₁ y ≤ Real.pi := by
          simpa using RoundSphere.dist_le_pi_mul_radius zero_le_one x₁ y
        have hd2 : dist x₂ y ≤ Real.pi := by
          simpa using RoundSphere.dist_le_pi_mul_radius zero_le_one x₂ y
        have htri : dist x₁ y - dist x₂ y ≤ dist x₁ x₂ :=
          sub_le_iff_le_add.mpr (dist_triangle x₁ x₂ y)
        have hsq_diff : dist x₁ y ^ 2 / 2 - dist x₂ y ^ 2 / 2 ≤ Real.pi * dist x₁ x₂ := by
          have hsum : 0 ≤ dist x₁ y + dist x₂ y ∧ dist x₁ y + dist x₂ y ≤ 2 * Real.pi :=
            ⟨add_nonneg dist_nonneg dist_nonneg, by linarith⟩
          have hprod : (dist x₁ y - dist x₂ y) * (dist x₁ y + dist x₂ y) ≤
              dist x₁ x₂ * (2 * Real.pi) := by
            rcases le_or_gt 0 (dist x₁ y - dist x₂ y) with hnn | hneg
            · exact mul_le_mul htri hsum.2 hsum.1 dist_nonneg
            · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg.le hsum.1) (by positivity)
          linarith [show dist x₁ y ^ 2 / 2 - dist x₂ y ^ 2 / 2 =
            (dist x₁ y - dist x₂ y) * (dist x₁ y + dist x₂ y) / 2 by ring]
        dsimp only [c_half] at h1 ⊢
        linarith
      linarith [hφ_eq x₂ ▸ le_ciInf hle_y]
    intro x₁ x₂
    exact abs_sub_le_iff.mpr ⟨hle x₁ x₂, dist_comm x₁ x₂ ▸ hle x₂ x₁⟩
  let u : ℝ → ℝ := fun θ ↦ θ ^ 2 / 2 - φ (circleParam θ)
  let v_conj : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - ψ (circleParam s)
  have huv_le : ∀ θ s : ℝ, θ * s - v_conj s ≤ u θ := by
    intro θ s
    have hf := hfeas (circleParam θ) (circleParam s)
    have hd : dist (circleParam θ) (circleParam s) ^ 2 ≤ (θ - s) ^ 2 := by
      have h1 := dist_circleParam_le_abs θ s
      have h2 := pow_le_pow_left₀ dist_nonneg h1 2
      rwa [sq_abs] at h2
    dsimp only [u, v_conj]
    linarith
  have hu_conv : ConvexOn ℝ univ u := by
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
    set θ := a * θ₁ + b * θ₂
    suffices hgoal : θ ^ 2 / 2 - (a * u θ₁ + b * u θ₂) ≤ φ (circleParam θ) by
      simp only [smul_eq_mul]
      dsimp only [u, θ] at hgoal ⊢
      linarith
    rw [hφ_eq (circleParam θ)]
    refine le_ciInf fun y ↦ ?_
    set s := circleUnwrap (θ - Real.pi) y
    have hsI := circleUnwrap_mem_Ico (θ - Real.pi) y
    have hs_abs : |θ - s| ≤ Real.pi := abs_le.mpr ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
    have hy_eq : circleParam s = y := circleParam_circleUnwrap (θ - Real.pi) y
    have hd_eq : dist (circleParam θ) y ^ 2 = (θ - s) ^ 2 := by
      rw [← hy_eq, dist_circleParam_eq_abs hs_abs, sq_abs]
    have h1 := mul_le_mul_of_nonneg_left (huv_le θ₁ s) ha
    have h2 := mul_le_mul_of_nonneg_left (huv_le θ₂ s) hb
    have hb_eq : b = 1 - a := by linarith
    have hcomb : θ * s - v_conj s = a * (θ₁ * s - v_conj s) + b * (θ₂ * s - v_conj s) := by
      dsimp only [θ]; rw [hb_eq]; ring
    dsimp only [c_half]
    rw [hd_eq, ← hy_eq]
    dsimp only [v_conj] at h1 h2 hcomb
    linarith
  let f_ereal : ℝ → EReal := fun θ ↦ (u θ : EReal)
  have hf_epi : Convex ℝ {p : ℝ × ℝ | f_ereal p.1 ≤ (p.2 : EReal)} := by
    simpa [f_ereal] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hu_conv
  have hf_bot : ∀ θ, f_ereal θ ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hf_toReal : (fun θ' ↦ (f_ereal θ').toReal) = u := by ext θ'; simp [f_ereal]
  have hu_shift : ∀ θ : ℝ, u (θ + 2 * Real.pi) = u θ + 2 * Real.pi * θ + 2 * Real.pi ^ 2 := by
    intro θ
    dsimp only [u]
    rw [circleParam_add_two_pi]
    ring
  -- Step 3: Regularity properties at differentiability points of `u`.
  have hgrad_disp : ∀ {θ : ℝ}, DifferentiableAt ℝ u θ → |(∇ u) θ - θ| ≤ Real.pi := by
    intro θ hd
    obtain ⟨_, hgrad_eq⟩ := gradient_eq_deriv_real hd
    have hφ_diff : HasDerivAt (fun z ↦ φ (circleParam z)) (θ - deriv u θ) θ := by
      have hid : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) θ θ := by
        simpa using ((hasDerivAt_pow 2 θ).div_const 2)
      have hsub := hid.sub hd.hasDerivAt
      refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      dsimp only [Pi.sub_apply, u]
      ring
    have hlim := hφ_diff.tendsto_slope_zero_right.norm
    have hle_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖h⁻¹ • (φ (circleParam (θ + h)) - φ (circleParam θ))‖ ≤ Real.pi := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hh,
        inv_mul_le_iff₀ hh]
      calc |φ (circleParam (θ + h)) - φ (circleParam θ)|
          ≤ Real.pi * dist (circleParam (θ + h)) (circleParam θ) := hφ_lip _ _
        _ ≤ Real.pi * |(θ + h) - θ| :=
            mul_le_mul_of_nonneg_left (dist_circleParam_le_abs _ _) Real.pi_pos.le
        _ = h * Real.pi := by rw [add_sub_cancel_left, abs_of_pos hh, mul_comm]
    have hnorm := le_of_tendsto hlim hle_ev
    rw [Real.norm_eq_abs, abs_sub_comm] at hnorm
    rwa [← hgrad_eq] at hnorm
  have hgrad_shift : ∀ {θ : ℝ}, DifferentiableAt ℝ u θ →
      DifferentiableAt ℝ u (θ + 2 * Real.pi) ∧ (∇ u) (θ + 2 * Real.pi) = (∇ u) θ + 2 * Real.pi := by
    intro θ hd
    have hd_sh : HasDerivAt u (deriv u θ + 2 * Real.pi) (θ + 2 * Real.pi) := by
      have htr : HasDerivAt (fun z : ℝ ↦ z - 2 * Real.pi) 1 (θ + 2 * Real.pi) :=
        (hasDerivAt_id' (θ + 2 * Real.pi)).sub_const (2 * Real.pi)
      have hu_at : HasDerivAt u (deriv u θ) (θ + 2 * Real.pi - 2 * Real.pi) := by
        have heq_pt : θ + 2 * Real.pi - 2 * Real.pi = θ := by ring
        rw [heq_pt]
        exact hd.hasDerivAt
      have hu_comp := hu_at.comp (θ + 2 * Real.pi) htr
      have hlin : HasDerivAt (fun z ↦ 2 * Real.pi * (z - 2 * Real.pi)) (2 * Real.pi * 1)
          (θ + 2 * Real.pi) := htr.const_mul (2 * Real.pi)
      have hbase : HasDerivAt _ (deriv u θ + 2 * Real.pi) (θ + 2 * Real.pi) :=
        ((hu_comp.add hlin).add_const (2 * Real.pi ^ 2)).congr_deriv (by ring)
      refine hbase.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      dsimp only [Pi.add_apply, Function.comp_apply]
      have hsh := hu_shift (z - 2 * Real.pi)
      have hz : z - 2 * Real.pi + 2 * Real.pi = z := by ring
      rw [hz] at hsh
      exact hsh
    refine ⟨hd_sh.differentiableAt, ?_⟩
    rw [(gradient_eq_deriv_real hd_sh.differentiableAt).2, hd_sh.deriv,
      (gradient_eq_deriv_real hd).2]
  have hcontact_grad : ∀ {θ : ℝ} {y : RoundSphere 1 0 1}, DifferentiableAt ℝ u θ →
      (circleParam θ, y) ∈ TauCeti.dualContactSet (fun z ↦ ENNReal.ofReal (c_half z)) φ ψ →
      circleParam ((∇ u) θ) = y := by
    intro θ y hd hcont
    have hceq : c_half (circleParam θ, y) = φ (circleParam θ) + ψ y := by
      have h1 := TauCeti.toReal_eq_of_mem_dualContactSet hcont
      rwa [ENNReal.toReal_ofReal (hc_nn _)] at h1
    set s := circleUnwrap (θ - Real.pi) y
    have hsI := circleUnwrap_mem_Ico (θ - Real.pi) y
    have hs_abs : |θ - s| ≤ Real.pi := abs_le.mpr ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
    have hy_eq : circleParam s = y := circleParam_circleUnwrap (θ - Real.pi) y
    have hd_eq : dist (circleParam θ) y ^ 2 = (θ - s) ^ 2 := by
      rw [← hy_eq, dist_circleParam_eq_abs hs_abs, sq_abs]
    dsimp only [c_half] at hceq
    rw [hd_eq, ← hy_eq] at hceq
    have huv_eq : u θ + v_conj s = θ * s := by
      dsimp only [u, v_conj]; linarith
    have hs_sub : s ∈ TauCeti.subdifferential (innerₗ ℝ) f_ereal θ := by
      refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) hf_bot
        (EReal.coe_ne_top _)).mpr fun z _ ↦ ?_
      simp only [f_ereal, EReal.toReal_coe, innerₗ_apply_apply, RCLike.inner_apply,
        RCLike.conj_to_real]
      linarith [huv_le z s]
    have hgrad_s : (∇ u) θ = s := by
      have h := TauCeti.gradient_toReal_eq_of_mem_subdifferential hs_sub
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) (hf_toReal.symm ▸ hd)
      rwa [hf_toReal] at h
    rw [hgrad_s, hy_eq]
  -- Step 4: Choose a differentiability point `θ₀` of `u` and unwrap `ν₀` onto `[θ₀, θ₀ + 2π)`.
  have hae_diff_vol : ∀ᵐ θ : ℝ ∂volume, DifferentiableAt ℝ u θ := by
    filter_upwards [TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal (μ := volume)
      hf_epi hf_bot] with θ hθ
    have hd := (hθ (EReal.coe_ne_top _)).2
    rwa [hf_toReal] at hd
  obtain ⟨θ₀, hθ₀_diff⟩ := hae_diff_vol.exists
  set I₀ := Ico θ₀ (θ₀ + 2 * Real.pi)
  set μ0_real : Measure ℝ := ν₀.map (circleUnwrap θ₀)
  have : IsProbabilityMeasure μ0_real :=
    ⟨by rw [Measure.map_apply (measurable_circleUnwrap θ₀) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hμ0_Ico : μ0_real I₀ᶜ = 0 := by
    rw [Measure.map_apply (measurable_circleUnwrap θ₀) measurableSet_Ico.compl]
    have hempty : circleUnwrap θ₀ ⁻¹' I₀ᶜ = ∅ := by
      ext x; simp [I₀, circleUnwrap_mem_Ico θ₀ x]
    rw [hempty, measure_empty]
  have hμ0_map : μ0_real.map circleParam = ν₀ := by
    rw [Measure.map_map continuous_circleParam.measurable (measurable_circleUnwrap θ₀)]
    have hid : circleParam ∘ circleUnwrap θ₀ = id := funext (circleParam_circleUnwrap θ₀)
    rw [hid, Measure.map_id]
  have hμ0_ac : μ0_real ≪ volume :=
    absCont_of_map_circleParam_absCont θ₀ (hμ0_map ▸ hac₀) hμ0_Ico
  have hμ0_θ₀ : μ0_real {θ₀} = 0 := hμ0_ac (by simp)
  have hμ0_Ioo : ∀ᵐ θ ∂μ0_real, θ ∈ Ioo θ₀ (θ₀ + 2 * Real.pi) := by
    have hcompl : μ0_real (Ioo θ₀ (θ₀ + 2 * Real.pi))ᶜ = 0 := by
      have hsub : (Ioo θ₀ (θ₀ + 2 * Real.pi))ᶜ ⊆ I₀ᶜ ∪ {θ₀} := by
        intro θ hθ
        by_cases hI : θ ∈ I₀
        · right
          rw [mem_singleton_iff]
          by_contra hne
          exact hθ ⟨lt_of_le_of_ne hI.1 (Ne.symm hne), hI.2⟩
        · left; exact hI
      exact measure_mono_null hsub (measure_union_null hμ0_Ico hμ0_θ₀)
    exact ae_iff.mpr (by simpa only [compl_def] using hcompl)
  have hae_diff_μ0 : ∀ᵐ θ ∂μ0_real, DifferentiableAt ℝ u θ := hμ0_ac.ae_le hae_diff_vol
  -- Identify `q`-a.e. second coordinate and prove `ν₁ = (μ0_real.map (∇ u)).map circleParam`.
  have hq_fst : q.map Prod.fst = ν₀ := by rw [← hcert.toIsCoupling.fst_eq, Measure.fst]
  have hq_snd : q.map Prod.snd = ν₁ := by rw [← hcert.toIsCoupling.snd_eq, Measure.snd]
  have hae_diff_ν₀ : ∀ᵐ x ∂ν₀, DifferentiableAt ℝ u (circleUnwrap θ₀ x) := by
    have h1 : ∀ᵐ θ ∂(ν₀.map (circleUnwrap θ₀)), DifferentiableAt ℝ u θ := hae_diff_μ0
    exact ae_of_ae_map (measurable_circleUnwrap θ₀).aemeasurable h1
  have hae_q_graph : ∀ᵐ z ∂q, z.2 = circleParam ((∇ u) (circleUnwrap θ₀ z.1)) := by
    have hae_z_diff : ∀ᵐ z ∂q, DifferentiableAt ℝ u (circleUnwrap θ₀ z.1) :=
      ae_of_ae_map measurable_fst.aemeasurable (by rwa [hq_fst])
    filter_upwards [hae_z_diff, hcert.ae_mem_dualContactSet] with z hdz hcont
    have hz1 : circleParam (circleUnwrap θ₀ z.1) = z.1 := circleParam_circleUnwrap θ₀ z.1
    exact (hcontact_grad hdz (by rwa [hz1])).symm
  have hmG : Measurable (∇ u) := TauCeti.measurable_gradient u
  have hν₁_eq : ν₁ = (μ0_real.map (∇ u)).map circleParam := by
    ext B hB
    rw [← hq_snd, Measure.map_apply measurable_snd hB]
    have hcongr : q (Prod.snd ⁻¹' B) =
        q ((fun z : RoundSphere 1 0 1 × RoundSphere 1 0 1 ↦
          circleParam ((∇ u) (circleUnwrap θ₀ z.1))) ⁻¹' B) := by
      refine measure_congr (hae_q_graph.mono fun z hz ↦ ?_)
      simp [hz]
    rw [hcongr]
    have hpre_fst : (fun z : RoundSphere 1 0 1 × RoundSphere 1 0 1 ↦
        circleParam ((∇ u) (circleUnwrap θ₀ z.1))) ⁻¹' B =
        Prod.fst ⁻¹' ((circleParam ∘ (∇ u) ∘ circleUnwrap θ₀) ⁻¹' B) := rfl
    rw [hpre_fst, ← Measure.map_apply measurable_fst
      (hB.preimage (continuous_circleParam.measurable.comp
        (hmG.comp (measurable_circleUnwrap θ₀)))),
      hq_fst, Measure.map_map continuous_circleParam.measurable hmG,
      Measure.map_map (continuous_circleParam.measurable.comp hmG) (measurable_circleUnwrap θ₀),
      Measure.map_apply ((continuous_circleParam.measurable.comp hmG).comp
        (measurable_circleUnwrap θ₀)) hB]
    rfl
  -- Step 5: Construct the lifted geodesic dynamic plan `η` on `RoundSphere 1 0 1`.
  let pairToPath : C(ℝ × ℝ, C(I, RoundSphere 1 0 1)) :=
    ContinuousMap.curry ⟨fun p : (ℝ × ℝ) × I ↦
      circleParam ((1 - (p.2 : ℝ)) * p.1.1 + (p.2 : ℝ) * p.1.2),
      continuous_circleParam.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
            (continuous_fst.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_snd).mul
            (continuous_snd.comp continuous_fst)))⟩
  let pathOf : ℝ → C(I, RoundSphere 1 0 1) := fun θ ↦ pairToPath (θ, (∇ u) θ)
  have hm_pathOf : Measurable pathOf :=
    pairToPath.continuous.measurable.comp (measurable_id.prodMk hmG)
  set η : Measure C(I, RoundSphere 1 0 1) := μ0_real.map pathOf
  have hη_geod : ∀ᵐ γ ∂η, γ ∈ TauCeti.geodesicPaths (RoundSphere 1 0 1) := by
    refine (ae_map_iff (p := fun γ ↦ γ ∈ TauCeti.geodesicPaths (RoundSphere 1 0 1))
      hm_pathOf.aemeasurable TauCeti.isClosed_geodesicPaths.measurableSet).mpr ?_
    filter_upwards [hae_diff_μ0] with θ hθ
    have hdisp := hgrad_disp hθ
    rw [TauCeti.mem_geodesicPaths_iff]
    intro s t
    have hst_le : |(s : ℝ) - t| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
    have heval (r : I) : pathOf θ r = circleParam ((1 - (r : ℝ)) * θ + (r : ℝ) * (∇ u) θ) := rfl
    rw [heval s, heval t]
    have hdiff_ang : ((1 - (s : ℝ)) * θ + (s : ℝ) * (∇ u) θ) -
        ((1 - (t : ℝ)) * θ + (t : ℝ) * (∇ u) θ) = ((s : ℝ) - t) * ((∇ u) θ - θ) := by ring
    have habs_le : |((1 - (s : ℝ)) * θ + (s : ℝ) * (∇ u) θ) -
        ((1 - (t : ℝ)) * θ + (t : ℝ) * (∇ u) θ)| ≤ Real.pi := by
      rw [hdiff_ang, abs_mul]
      exact (mul_le_mul hst_le hdisp (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hd01 : dist (pathOf θ 0) (pathOf θ 1) = |(∇ u) θ - θ| := by
      rw [heval 0, heval 1]
      simp only [Icc.coe_zero, Icc.coe_one, sub_zero, one_mul, zero_mul, add_zero, sub_self,
        zero_add]
      rw [dist_circleParam_eq_abs (by rwa [abs_sub_comm]), abs_sub_comm]
    rw [dist_circleParam_eq_abs habs_le, hdiff_ang, abs_mul, hd01]
  have hη_marg (t : I) : η.timeMarginal t =
      (μ0_real.map fun θ ↦ (1 - (t : ℝ)) • θ + (t : ℝ) • (∇ u) θ).map circleParam := by
    have hm_lin : Measurable fun θ : ℝ ↦ (1 - (t : ℝ)) • θ + (t : ℝ) • (∇ u) θ :=
      (measurable_id.const_smul (1 - (t : ℝ))).add (hmG.const_smul (t : ℝ))
    have hcomp_eq : ((fun γ : C(I, RoundSphere 1 0 1) ↦ γ t) ∘ pathOf) =
        circleParam ∘ fun θ : ℝ ↦ (1 - (t : ℝ)) • θ + (t : ℝ) • (∇ u) θ := by
      ext θ; simp [pathOf, pairToPath, smul_eq_mul]
    rw [Measure.timeMarginal_def, Measure.map_map (ContinuousMap.measurable_eval t) hm_pathOf,
      hcomp_eq, ← Measure.map_map continuous_circleParam.measurable hm_lin]
  have hη_0 : η.timeMarginal 0 = ν₀ := by
    rw [hη_marg 0]; simp [Measure.map_id', hμ0_map]
  have hη_1 : η.timeMarginal 1 = ν₁ := by
    rw [hη_marg 1]; simp [hν₁_eq]
  have hη_opt : eLpNorm (fun z : RoundSphere 1 0 1 × RoundSphere 1 0 1 ↦ edist z.1 z.2) 2
      η.endpointLaw = TauCeti.wassersteinEDist 2 ν₀ ν₁ := by
    have hcoup_end : TauCeti.IsCoupling η.endpointLaw ν₀ ν₁ := by
      rw [Measure.endpointLaw_def, ← hη_0, ← hη_1]
      exact η.isCoupling_map_timeMarginal 0 1
    have hlint_end : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂η.endpointLaw =
        TauCeti.transportCost (fun z : RoundSphere 1 0 1 × RoundSphere 1 0 1 ↦
          edist z.1 z.2 ^ (2 : ℝ)) ν₀ ν₁ := by
      rw [← hq_opt.lintegral_eq, Measure.endpointLaw_def,
        Measure.map_map ContinuousMap.measurable_endpoints hm_pathOf,
        lintegral_map (measurable_edist.pow_const _)
          (ContinuousMap.measurable_endpoints.comp hm_pathOf)]
      have hpath_end (θ : ℝ) :
          edist (pathOf θ 0) (pathOf θ 1) ^ (2 : ℝ) =
            edist (circleParam θ) (circleParam ((∇ u) θ)) ^ (2 : ℝ) := by
        simp [pathOf, pairToPath]
      dsimp only [Function.comp_apply]
      simp_rw [hpath_end]
      have hm_ed1 : Measurable fun a : ℝ ↦
          edist (circleParam a) (circleParam ((∇ u) a)) ^ (2 : ℝ) :=
        ((measurable_edist.comp
            (continuous_circleParam.measurable.prodMk
              (continuous_circleParam.measurable.comp hmG))).pow_const _)
      have hm_ed2 : Measurable fun x : RoundSphere 1 0 1 ↦
          edist (circleParam (circleUnwrap θ₀ x))
            (circleParam ((∇ u) (circleUnwrap θ₀ x))) ^ (2 : ℝ) :=
        hm_ed1.comp (measurable_circleUnwrap θ₀)
      dsimp only [μ0_real]
      rw [lintegral_map hm_ed1 (measurable_circleUnwrap θ₀)]
      have hq_lint : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂q =
          ∫⁻ z, edist (circleParam (circleUnwrap θ₀ z.1))
            (circleParam ((∇ u) (circleUnwrap θ₀ z.1))) ^ (2 : ℝ) ∂q := by
        refine lintegral_congr_ae (hae_q_graph.mono fun z hz ↦ ?_)
        dsimp only
        rw [hz, circleParam_circleUnwrap]
      rw [hq_lint, ← lintegral_map hm_ed2 measurable_fst, hq_fst]
    exact ((TauCeti.isOptimalCoupling_edist_rpow_iff (p := 2) measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top).mp
        ⟨hcoup_end, by simpa only [ENNReal.toReal_ofNat] using hlint_end⟩).2
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  obtain ⟨γ, hγ, hγ_marg⟩ :=
    TauCeti.WassersteinSpace.exists_isGeodesicSegment_timeMarginal hη_geod hη_0 hη_1 hη_opt
  -- Step 6: Fundamental-domain confinement, absolute continuity, and Rényi entropy convexity.
  have hae_G_Ico : ∀ᵐ θ ∂μ0_real, (∇ u) θ ∈ Ico ((∇ u) θ₀) ((∇ u) θ₀ + 2 * Real.pi) := by
    have hnull_top : μ0_real {θ | (∇ u) θ = (∇ u) θ₀ + 2 * Real.pi} = 0 := by
      have hν₁_pt : ν₁ {circleParam ((∇ u) θ₀)} = 0 :=
        hac₁ (roundSphereMeasure_one_singleton _)
      rw [hν₁_eq, Measure.map_map continuous_circleParam.measurable hmG,
        Measure.map_apply (continuous_circleParam.measurable.comp hmG)
          (measurableSet_singleton _)] at hν₁_pt
      refine measure_mono_null (fun θ hθ ↦ ?_) hν₁_pt
      have hθ' : (∇ u) θ = (∇ u) θ₀ + 2 * Real.pi := hθ
      change circleParam ((∇ u) θ) = circleParam ((∇ u) θ₀)
      rw [hθ', circleParam_add_two_pi]
    have hae_ne : ∀ᵐ θ ∂μ0_real, (∇ u) θ ≠ (∇ u) θ₀ + 2 * Real.pi :=
      ae_iff.mpr (by simpa only [not_ne_iff] using hnull_top)
    obtain ⟨hd_θ₀_2pi, hG_θ₀_2pi⟩ := hgrad_shift hθ₀_diff
    have hsub_0 : (∇ u) θ₀ ∈ TauCeti.subdifferential (innerₗ ℝ) f_ereal θ₀ := by
      simpa only [hf_toReal] using TauCeti.gradient_toReal_mem_subdifferential hf_epi hf_bot
        (EReal.coe_ne_top _) (hf_toReal.symm ▸ hθ₀_diff)
    have hsub_2pi : (∇ u) θ₀ + 2 * Real.pi ∈
        TauCeti.subdifferential (innerₗ ℝ) f_ereal (θ₀ + 2 * Real.pi) := by
      rw [← hG_θ₀_2pi]
      simpa only [hf_toReal] using TauCeti.gradient_toReal_mem_subdifferential hf_epi hf_bot
        (EReal.coe_ne_top _) (hf_toReal.symm ▸ hd_θ₀_2pi)
    filter_upwards [hμ0_Ioo, hae_diff_μ0, hae_ne] with θ hθI hθd hθne
    have hsub_θ : (∇ u) θ ∈ TauCeti.subdifferential (innerₗ ℝ) f_ereal θ := by
      simpa only [hf_toReal] using TauCeti.gradient_toReal_mem_subdifferential hf_epi hf_bot
        (EReal.coe_ne_top _) (hf_toReal.symm ▸ hθd)
    exact ⟨subgradient_mono_real hθI.1 hsub_0 hsub_θ,
      lt_of_le_of_ne (subgradient_mono_real hθI.2 hsub_θ hsub_2pi) hθne⟩
  refine ⟨q, hq_opt, γ, hγ, fun t ht ↦ ?_⟩
  let y_t : ℝ := (1 - t) * θ₀ + t * (∇ u) θ₀
  let T_t : ℝ → ℝ := fun θ ↦ (1 - t) • θ + t • (∇ u) θ
  have hm_Tt : Measurable T_t :=
    (measurable_id.const_smul (1 - t)).add (hmG.const_smul t)
  set μt_real : Measure ℝ := μ0_real.map T_t
  have : IsProbabilityMeasure μt_real :=
    ⟨by rw [Measure.map_apply hm_Tt MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hγt_eq : ((γ t : ProbabilityMeasure (RoundSphere 1 0 1)) : Measure (RoundSphere 1 0 1)) =
      μt_real.map circleParam := by
    rw [hγ_marg ⟨t, ht⟩, hη_marg ⟨t, ht⟩]
  have hμt_supp : μt_real (Ico y_t (y_t + 2 * Real.pi))ᶜ = 0 := by
    rw [Measure.map_apply hm_Tt measurableSet_Ico.compl]
    have hae_in : ∀ᵐ θ ∂μ0_real, T_t θ ∈ Ico y_t (y_t + 2 * Real.pi) := by
      filter_upwards [hμ0_Ioo, hae_G_Ico] with θ hθI hGI
      dsimp only [T_t, y_t, smul_eq_mul]
      have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      constructor
      · nlinarith [hθI.1, hGI.1, ht.1, h1mt]
      · rcases ht.2.eq_or_lt with rfl | ht_lt1
        · simp [hGI.2]
        · have hpos : 0 < 1 - t := sub_pos.mpr ht_lt1
          have h1 := mul_lt_mul_of_pos_left hθI.2 hpos
          have h2 := mul_le_mul_of_nonneg_left hGI.2.le ht.1
          linarith
    exact ae_iff.mp hae_in
  have hμt_ac : μt_real ≪ volume := by
    rcases ht.2.eq_or_lt with rfl | ht_lt1
    · have heq1 : μt_real = μ0_real.map (∇ u) := by
        dsimp only [μt_real, T_t]
        congr 1; ext θ; simp
      rw [heq1]
      exact absCont_of_map_circleParam_absCont y_t (hν₁_eq ▸ hac₁) (heq1 ▸ hμt_supp)
    · have hac_in := TauCeti.map_smul_add_smul_gradient_absolutelyContinuous volume hf_epi hf_bot
        hμ0_ac (ae_of_all _ fun _ ↦ by simp [f_ereal]) ht.1 ht_lt1
      simpa only [hf_toReal] using hac_in
  have hac_γt : ((γ t : ProbabilityMeasure (RoundSphere 1 0 1)) : Measure (RoundSphere 1 0 1)) ≪
      (SphereMMS 1 0 1 one_pos).reference := by
    rw [SphereMMS_reference, hγt_eq]
    exact map_circleParam_absCont_of_absCont y_t hμt_ac hμt_supp
  have hb_γt : Bornology.IsBounded
      ((γ t : ProbabilityMeasure (RoundSphere 1 0 1)) : Measure (RoundSphere 1 0 1)).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  refine ⟨hac_γt, hb_γt, fun N' hN' ↦ ?_⟩
  have hN'0 : 0 < N' := zero_lt_one.trans_le hN'
  rw [SphereMMS_reference, hγt_eq, renyiEntropy_map_circleParam y_t hN'0 hμt_ac hμt_supp]
  -- Evaluate the flat (`K = 0`) distorted Rényi entropy on the right-hand side.
  have hS₀_eq : TauCeti.renyiEntropy N' volume μ0_real = TauCeti.renyiEntropy N' m_sph ν₀ := by
    rw [← hμ0_map, renyiEntropy_map_circleParam θ₀ hN'0 hμ0_ac hμ0_Ico]
  set μ1_real : Measure ℝ := μ0_real.map (∇ u)
  have : IsProbabilityMeasure μ1_real :=
    ⟨by rw [Measure.map_apply hmG MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμ1_supp : μ1_real (Ico ((∇ u) θ₀) ((∇ u) θ₀ + 2 * Real.pi))ᶜ = 0 := by
    rw [Measure.map_apply hmG measurableSet_Ico.compl]
    exact ae_iff.mp hae_G_Ico
  have hμ1_ac : μ1_real ≪ volume :=
    absCont_of_map_circleParam_absCont ((∇ u) θ₀) (hν₁_eq ▸ hac₁) hμ1_supp
  have hS₁_eq : TauCeti.renyiEntropy N' volume μ1_real = TauCeti.renyiEntropy N' m_sph ν₁ := by
    rw [hν₁_eq, renyiEntropy_map_circleParam ((∇ u) θ₀) hN'0 hμ1_ac hμ1_supp]
  have hbot₀ : TauCeti.renyiEntropy N' volume μ0_real ≠ ⊥ := by
    rw [hS₀_eq]; exact TauCeti.renyiEntropy_ne_bot hN'
  have hbot₁ : TauCeti.renyiEntropy N' volume μ1_real ≠ ⊥ := by
    rw [hS₁_eq]; exact TauCeti.renyiEntropy_ne_bot hN'
  -- Apply 1D displacement convexity of Rényi internal energy on `ℝ`.
  have hmccann := TauCeti.internalEnergy_map_smul_add_smul_gradient_le (E := ℝ) (ρ := volume)
    (U := fun r ↦ -(r * r ^ (-N'⁻¹))) (by simp)
    (TauCeti.convexOn_pow_mul_neg_mul_rpow_neg (by simpa [Module.finrank_self] using hN'))
    (TauCeti.antitoneOn_pow_mul_neg_mul_rpow_neg hN'0.le)
    hf_epi hf_bot hμ0_ac (ae_of_all _ fun _ ↦ by simp [f_ereal])
    (by rwa [← TauCeti.renyiEntropy_def])
    (by simpa only [hf_toReal, ← TauCeti.renyiEntropy_def] using hbot₁) ht
  simp only [hf_toReal, ← TauCeti.renyiEntropy_def] at hmccann
  rw [hS₀_eq, hS₁_eq] at hmccann
  -- Identify the `K = 0` distorted Rényi integral with `(1 - t) S_{N'}(ν₀ | m) + t S_{N'}(ν₁ | m)`.
  refine hmccann.trans_eq ?_
  simp_rw [TauCeti.distortionTau_zero_left]
  have hm_r0 : Measurable fun z : RoundSphere 1 0 1 × RoundSphere 1 0 1 ↦
      (ν₀.rnDeriv m_sph z.1) ^ (-N'⁻¹) :=
    ((Measure.measurable_rnDeriv ν₀ m_sph).comp measurable_fst).pow_const _
  have hm_r1 : Measurable fun z : RoundSphere 1 0 1 × RoundSphere 1 0 1 ↦
      (ν₁.rnDeriv m_sph z.2) ^ (-N'⁻¹) :=
    ((Measure.measurable_rnDeriv ν₁ m_sph).comp measurable_snd).pow_const _
  rw [lintegral_add_left (hm_r0.const_mul _), lintegral_const_mul _ hm_r0,
    lintegral_const_mul _ hm_r1]
  set f_rn0 : RoundSphere 1 0 1 → ℝ≥0∞ := fun x ↦ (ν₀.rnDeriv m_sph x) ^ (-N'⁻¹)
  set f_rn1 : RoundSphere 1 0 1 → ℝ≥0∞ := fun y ↦ (ν₁.rnDeriv m_sph y) ^ (-N'⁻¹)
  have hm_f0 : Measurable f_rn0 := (Measure.measurable_rnDeriv ν₀ m_sph).pow_const _
  have hm_f1 : Measurable f_rn1 := (Measure.measurable_rnDeriv ν₁ m_sph).pow_const _
  have hf0 : ∫⁻ z, f_rn0 z.1 ∂q = ∫⁻ x, f_rn0 x ∂ν₀ := by
    rw [← hq_fst, lintegral_map hm_f0 measurable_fst]
  have hf1 : ∫⁻ z, f_rn1 z.2 ∂q = ∫⁻ y, f_rn1 y ∂ν₁ := by
    rw [← hq_snd, lintegral_map hm_f1 measurable_snd]
  rw [hf0, hf1, TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₀,
    TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₁]
  set A₀ := ∫⁻ x, (ν₀.rnDeriv m_sph x) ^ (-N'⁻¹) ∂ν₀
  set A₁ := ∫⁻ y, (ν₁.rnDeriv m_sph y) ^ (-N'⁻¹) ∂ν₁
  have hA₀_fin : A₀ ≠ ∞ := by
    have hb := TauCeti.renyiEntropy_ne_bot (m := m_sph) (μ := ν₀) hN'
    rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₀] at hb
    intro htop; exact hb (by simp [A₀, htop])
  have hA₁_fin : A₁ ≠ ∞ := by
    have hb := TauCeti.renyiEntropy_ne_bot (m := m_sph) (μ := ν₁) hN'
    rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₁] at hb
    intro htop; exact hb (by simp [A₁, htop])
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [← ENNReal.ofReal_toReal hA₀_fin, ← ENNReal.ofReal_toReal hA₁_fin,
    ← ENNReal.ofReal_mul h1mt, ← ENNReal.ofReal_mul ht.1,
    ← ENNReal.ofReal_add (mul_nonneg h1mt ENNReal.toReal_nonneg)
      (mul_nonneg ht.1 ENNReal.toReal_nonneg),
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, max_eq_left ENNReal.toReal_nonneg,
    max_eq_left (add_nonneg (mul_nonneg h1mt ENNReal.toReal_nonneg)
      (mul_nonneg ht.1 ENNReal.toReal_nonneg))]
  norm_cast
  ring

end RoughRicciPolytopes

end
