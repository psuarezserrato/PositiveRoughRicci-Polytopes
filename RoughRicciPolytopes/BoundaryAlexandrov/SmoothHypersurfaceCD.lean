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

public import RoughRicciPolytopes.BoundaryAlexandrov.SmoothApproximation
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.IsManifold.Basic
public import RoughRicciPolytopes.SphereCD.SphericalMetricMeasure
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.Dynamic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Polish
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Flow.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Existence
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Flow
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Rademacher
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Data.EReal.Operations
import TauCeti.Geometry.Manifold.Sard.EqualDimension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.MeasureTheory.Measure.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.OptimalTransport.Duality.Attainment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
import TauCeti.Topology.VectorBundle.Radius

/-!
# Unconditional `CD(0, d - 1)` and `CD(0, ∞)` on Smooth Strictly Convex Hypersurfaces (`M3b`)

For every full-dimensional compact convex $d$-polytope $P \subset \mathbb{R}^d$ ($d \ge 3$) and
regularization parameter $\beta > \beta_0(P)$, `SmoothApproximation.lean` constructs the closed
smooth strictly convex hypersurface metric-measure space $(M_\beta, d_{M_\beta}, \mu_\beta)$
(`SmoothBoundaryMMS P hd β hβ`) with $\operatorname{Ric}_{M_\beta} > 0$ everywhere.

This module proves **unconditionally** (without any external geometric typeclasses):

* `riemannianVolume_curvatureDimension_zero`: on any compact boundaryless $n$-dimensional smooth
  Riemannian manifold $M$ ($n \ge 2$) with $\operatorname{Ric}_M \ge 0$, the Riemannian volume
  metric-measure space satisfies Sturm's `CurvatureDimension 0 n`.
* `smoothBoundary_curvatureDimension_zero`:
  `(SmoothBoundaryMMS P hd β hβ).CurvatureDimension 0 ((d : ℝ) - 1)` for `3 ≤ d` and
  `smoothBetaThreshold P < β`.
* `smoothBoundary_curvatureDimensionInfinity_zero`:
  `(SmoothBoundaryMMS P hd β hβ).CurvatureDimensionInfinity 0` for `3 ≤ d` and
  `smoothBetaThreshold P < β`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Module Bundle CovariantDerivative Asymptotics
open scoped Classical ENNReal NNReal BigOperators Topology RealInnerProductSpace Manifold ContDiff
open scoped Gradient Matrix

namespace RoughRicciPolytopes

/-- Reducible alias for `EuclideanSpace ℝ (Fin n)` unifying with `𝓡 n`. -/
abbrev EucN (n : ℕ) := EuclideanSpace ℝ (Fin n)

local instance {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)

local instance {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    IsContMDiffRiemannianBundle (𝓡 n) 1 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    IsContMDiffRiemannianBundle (𝓡 n) 2 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    IsContMDiffRiemannianBundle (𝓡 n) 3 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] :
    IsManifold (𝓡 n) 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] :
    IsManifold (𝓡 n) 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] :
    IsManifold (𝓡 n) ((∞ : ℕ∞ω) + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-! ### 1. Second Variation of `exponentialVariation` Energy and Two-Piece Energy Bound -/

section SecondVariationAndEnergy

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsRiemannianManifold (𝓡 n) M]

omit [CompactSpace M] [RiemannianBundle fun x : M ↦ TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) fun x : M ↦ TangentSpace (𝓡 n) x]
  [IsRiemannianManifold (𝓡 n) M] in
private theorem alongCurve_eq_of_curve_eq {γ₁ γ₂ : ℝ → M} (h : γ₁ = γ₂)
    (cov : CovariantDerivative (𝓡 n) (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x))
    (V₁ : ∀ r, TangentSpace (𝓡 n) (γ₁ r)) (V₂ : ∀ r, TangentSpace (𝓡 n) (γ₂ r))
    (hV : ∀ r, HEq (V₁ r) (V₂ r)) (t : ℝ) :
    HEq (alongCurve cov γ₁ V₁ t) (alongCurve cov γ₂ V₂ t) := by
  subst h
  have hV_eq : V₁ = V₂ := funext fun r ↦ eq_of_heq (hV r)
  subst hV_eq
  exact HEq.rfl

omit [CompactSpace M] [IsManifold (𝓡 n) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsRiemannianManifold (𝓡 n) M] in
private theorem inner_alongCurve_curve_eq
    {γ₁ γ₂ : ℝ → M} (h : γ₁ = γ₂) {t : ℝ}
    {X₁ : TangentSpace (𝓡 n) (γ₁ t)} {X₂ : TangentSpace (𝓡 n) (γ₂ t)} (hX : HEq X₁ X₂) :
    ⟪X₁, TauCeti.Manifold.curveVelocity (𝓡 n) γ₁ t⟫ =
      ⟪X₂, TauCeti.Manifold.curveVelocity (𝓡 n) γ₂ t⟫ := by
  subst h
  cases hX
  rfl

private theorem expDomain_eq_univ_compact (p : M) :
    TauCeti.Manifold.expDomain (𝓡 n) M p = univ := by
  have : IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  exact TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := 𝓡 n) p

private theorem geodesicInterval_eq_univ_compact (p : M) (v : TangentSpace (𝓡 n) p) :
    TauCeti.Manifold.geodesicInterval (𝓡 n) M p v = univ := by
  rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_compact p,
    preimage_univ]

private theorem contMDiff_maximalGeodesic_compact (p : M) (v : TangentSpace (𝓡 n) p) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v) := fun t ↦ by
  have heq : TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v =
      fun s ↦ TauCeti.Manifold.riemannianExp (𝓡 n) M p (s • v) :=
    funext fun s ↦ (TauCeti.Manifold.riemannianExp_smul p v s).symm
  rw [heq]
  exact (TauCeti.Manifold.contMDiffAt_riemannianExp
    (by simp [expDomain_eq_univ_compact])).comp t
    (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt

omit [CompactSpace M] in
/-- Cauchy–Schwarz bound between Riemannian distance and curve energy on `[a, b]` (`a ≤ b`). -/
private theorem dist_sq_le_two_mul_sub_mul_energy {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c) {a b : ℝ} (hab : a ≤ b) :
    dist (c a) (c b) ^ 2 ≤ 2 * (b - a) * TauCeti.Manifold.energy (𝓡 n) c a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hc1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 c (Icc a b) := hc.contMDiffOn.of_le (by simp)
  have hed : edist (c a) (c b) ≤ Manifold.pathELength (𝓡 n) c a b :=
    TauCeti.IsRiemannianManifold.edist_le_pathELength (I := 𝓡 n) hc1 hlt.le
  let spd : ℝ → ℝ := fun t ↦ ‖TauCeti.Manifold.curveVelocity (𝓡 n) c t‖
  have hspd_cont : Continuous spd :=
    continuousOn_univ.mp
      ((hc.contMDiffOn.of_le (by simp)).continuousOn_norm_curveVelocity isOpen_univ)
  have hlen_eq : Manifold.pathELength (𝓡 n) c a b =
      ENNReal.ofReal (∫ t in a..b, spd t) := by
    have hint : IntegrableOn spd (Ioo a b) volume :=
      hspd_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc Manifold.pathELength (𝓡 n) c a b
        = ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ) (𝓡 n) c t (1 : ℝ)‖ₑ :=
          Manifold.pathELength_eq_lintegral_mfderiv_Ioo (I := 𝓡 n)
      _ = ∫⁻ t in Ioo a b, ENNReal.ofReal (spd t) :=
          setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
            simp [spd, TauCeti.Manifold.curveVelocity_apply, ofReal_norm]
      _ = ENNReal.ofReal (∫ t in a..b, spd t) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _),
            intervalIntegral.integral_of_le hlt.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hlen_eq] at hed
  have hint_nonneg : 0 ≤ ∫ t in a..b, spd t :=
    intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ norm_nonneg _
  have hdist_le : dist (c a) (c b) ≤ ∫ t in a..b, spd t := by
    rw [dist_edist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
      (ENNReal.toReal_ofReal hint_nonneg)
  have hba_pos : 0 < b - a := sub_pos.mpr hlt
  set L := ∫ t in a..b, spd t
  set μ_avg := L / (b - a)
  have hint_sq : IntervalIntegrable (fun t ↦ spd t ^ 2) volume a b :=
    (hspd_cont.pow 2).intervalIntegrable a b
  have hint_1 : IntervalIntegrable spd volume a b := hspd_cont.intervalIntegrable a b
  have hcs : 0 ≤ ∫ t in a..b, (spd t - μ_avg) ^ 2 :=
    intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ sq_nonneg _
  have hexp_int : ∫ t in a..b, (spd t - μ_avg) ^ 2 =
      (∫ t in a..b, spd t ^ 2) - L ^ 2 / (b - a) := by
    have hfn : (fun t ↦ (spd t - μ_avg) ^ 2) =
        fun t ↦ (spd t ^ 2 - 2 * μ_avg * spd t) + μ_avg ^ 2 :=
      funext fun t ↦ by ring
    rw [hfn, intervalIntegral.integral_add (hint_sq.sub (hint_1.const_mul _))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hint_sq (hint_1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [μ_avg]
    field_simp [hba_pos.ne']
    ring
  rw [hexp_int] at hcs
  have hL_sq : L ^ 2 ≤ 2 * (b - a) * TauCeti.Manifold.energy (𝓡 n) c a b := by
    rw [TauCeti.Manifold.energy_def]
    have hdiv : L ^ 2 / (b - a) ≤ ∫ t in a..b, spd t ^ 2 := sub_nonneg.mp hcs
    have hmul := (div_le_iff₀ hba_pos).mp hdiv
    dsimp only [spd] at hmul
    linarith
  exact (pow_le_pow_left₀ dist_nonneg hdist_le 2).trans hL_sq

/-- First and second variation of `energy` along `exponentialVariation` for a smooth geodesic `γ`
and arbitrary smooth vector field `W` along `γ` (no endpoint vanishing required). -/
private theorem hasDerivAt2_energy_exponentialVariation {γ : ℝ → M}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 n) γ univ)
    {W : ∀ t, TangentSpace (𝓡 n) (γ t)}
    (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (W t)))
    (a b : ℝ) :
    let F := TauCeti.Manifold.exponentialVariation (𝓡 n) γ W
    HasDerivAt (fun s ↦ TauCeti.Manifold.energy (𝓡 n) (F s) a b)
      (⟪W b, TauCeti.Manifold.curveVelocity (𝓡 n) γ b⟫ -
        ⟪W a, TauCeti.Manifold.curveVelocity (𝓡 n) γ a⟫) 0 ∧
    HasDerivAt (deriv fun s ↦ TauCeti.Manifold.energy (𝓡 n) (F s) a b)
      (TauCeti.Manifold.indexForm (𝓡 n) γ W W a b) 0 := by
  dsimp only
  obtain ⟨F, hF_def⟩ : ∃ F : ℝ → ℝ → M,
      F = TauCeti.Manifold.exponentialVariation (𝓡 n) γ W := ⟨_, rfl⟩
  have hF0 : F 0 = γ := by rw [hF_def]; exact TauCeti.Manifold.exponentialVariation_zero γ W
  have hF_cmd : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) := fun z ↦ by
    rw [hF_def]
    exact TauCeti.Manifold.contMDiffAt_exponentialVariation γ W (hW z.2)
      (by simp [geodesicInterval_eq_univ_compact])
  have hfirst_raw := TauCeti.Manifold.hasDerivAt_energy (I := 𝓡 n) (F := F) (a := a) (b := b)
    fun t _ ↦ (hF_cmd (0, t)).of_le (by simp)
  have hacc_zero : ∀ t : ℝ,
      acceleration (leviCivitaConnection (𝓡 n) M) γ t = 0 := fun t ↦ by
    rw [← accelerationWithin_univ]
    exact hγ.accelerationWithin_eq_zero t (mem_univ t)
  have hV0_heq : ∀ r, HEq (TauCeti.Manifold.variationField (𝓡 n) F r) (W r) := fun r ↦ by
    rw [hF_def, TauCeti.Manifold.variationField_exponentialVariation]
    exact HEq.rfl
  have hfirst : HasDerivAt (fun s ↦ TauCeti.Manifold.energy (𝓡 n) (F s) a b)
      (⟪W b, TauCeti.Manifold.curveVelocity (𝓡 n) γ b⟫ -
        ⟪W a, TauCeti.Manifold.curveVelocity (𝓡 n) γ a⟫) 0 := by
    refine hfirst_raw.congr_deriv ?_
    have hint0 : ∫ t in a..b, ⟪TauCeti.Manifold.variationField (𝓡 n) F t,
        acceleration (leviCivitaConnection (𝓡 n) M) (F 0) t⟫ = 0 := by
      have hfn0 : (fun t ↦ ⟪TauCeti.Manifold.variationField (𝓡 n) F t,
          acceleration (leviCivitaConnection (𝓡 n) M) (F 0) t⟫) = fun _ ↦ 0 := funext fun t ↦ by
        have ha0 : HEq (acceleration (leviCivitaConnection (𝓡 n) M) (F 0) t)
            (acceleration (leviCivitaConnection (𝓡 n) M) γ t) := by rw [hF0]
        have hz : acceleration (leviCivitaConnection (𝓡 n) M) (F 0) t = 0 := by
          clear * - hF0 hacc_zero ha0
          revert ha0
          generalize F 0 = γ₀ at *
          subst hF0
          intro _; exact hacc_zero t
        rw [hz, inner_zero_right]
      rw [hfn0, intervalIntegral.integral_zero]
    rw [hint0, sub_zero, inner_alongCurve_curve_eq hF0 (hV0_heq b),
      inner_alongCurve_curve_eq hF0 (hV0_heq a)]
  obtain ⟨G, hG_def⟩ : ∃ G : ℝ × ℝ → ℝ, G = fun z ↦
      ⟪mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun w : ℝ × ℝ ↦ F w.1 w.2) z ((0 : ℝ), (1 : ℝ)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun w : ℝ × ℝ ↦ F w.1 w.2) z ((0 : ℝ), (1 : ℝ))⟫ / 2 :=
    ⟨_, rfl⟩
  have hG_cd : ContDiff ℝ ∞ G := by
    rw [hG_def]
    exact contDiffOn_univ.mp
      ((hF_cmd.contMDiffOn.contDiffOn_inner_mfderiv (by simp) isOpen_univ _ _).div_const 2)
  let G₁ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ G z ((1 : ℝ), (0 : ℝ))
  have hG₁_cd : ContDiff ℝ ∞ G₁ :=
    (hG_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let G₂ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ G₁ z ((1 : ℝ), (0 : ℝ))
  have henergy_eq : ∀ s : ℝ,
      TauCeti.Manifold.energy (𝓡 n) (F s) a b = ∫ t in a..b, G (s, t) := fun s ↦ by
    rw [TauCeti.Manifold.energy_def, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hG_def]
    dsimp only
    rw [← real_inner_self_eq_norm_sq,
      TauCeti.Manifold.curveVelocity_eq_mfderiv_snd ((hF_cmd (s, t)).mdifferentiableAt (by simp))]
  have hderiv_energy_eq : (deriv fun s ↦ TauCeti.Manifold.energy (𝓡 n) (F s) a b) =
      fun s ↦ ∫ t in a..b, G₁ (s, t) := by
    funext s
    have hd_s := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
      (hG_cd.contDiffOn.of_le (by simp)) (subset_univ ({s} ×ˢ uIcc a b))).2
    rw [funext henergy_eq]
    exact hd_s.deriv
  have hd2_raw := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    (hG₁_cd.contDiffOn.of_le (by simp)) (subset_univ ({(0 : ℝ)} ×ˢ uIcc a b))).2
  rw [← hderiv_energy_eq] at hd2_raw
  rw [← hF_def]
  refine ⟨hfirst, hd2_raw.congr_deriv ?_⟩
  rw [TauCeti.Manifold.indexForm_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  set cov := leviCivitaConnection (𝓡 n) M
  have hm := isMetricCompatible_leviCivitaConnection (I := 𝓡 n) (M := M)
  let c_t : ℝ → M := fun s ↦ F s t
  let U_t : ∀ s, TangentSpace (𝓡 n) (c_t s) :=
    fun s ↦ TauCeti.Manifold.curveVelocity (𝓡 n) (F s) t
  let V_surf : ∀ s r, TangentSpace (𝓡 n) (F s r) :=
    fun s r ↦ TauCeti.Manifold.curveVelocity (𝓡 n) (fun q ↦ F q r) s
  have hV_surf_cmd : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' (EucN n) (F z.1 z.2) (V_surf z.1 z.2)) :=
    fun z ↦ (hF_cmd z).contMDiffAt_curveVelocity_fst (f := F) (by simp)
  have hU_surf_cmd : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z : ℝ × ℝ ↦
        TotalSpace.mk' (EucN n) (F z.1 z.2)
          (TauCeti.Manifold.curveVelocity (𝓡 n) (F z.1) z.2)) :=
    fun z ↦ (hF_cmd z).contMDiffAt_curveVelocity_snd (f := F) (by simp)
  have hU_t_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun s ↦ TotalSpace.mk' (EucN n) (c_t s) (U_t s)) :=
    hU_surf_cmd.comp (contDiff_prodMk_left t).contMDiff
  have hc_t_md (s : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) c_t s :=
    ((hF_cmd.comp (contDiff_prodMk_left t).contMDiff) s).mdifferentiableAt (by simp)
  have hG₁_pt : ∀ s : ℝ, G₁ (s, t) = ⟪alongCurve cov c_t U_t s, U_t s⟫ := fun s ↦ by
    have hd_left : HasDerivAt (fun q ↦ G (q, t)) (G₁ (s, t)) s :=
      show HasDerivAt (G ∘ fun q ↦ (q, t)) ((fderiv ℝ G (s, t)) ((1 : ℝ), (0 : ℝ))) s from
        ((hG_cd.differentiable (by simp) (s, t)).hasFDerivAt).comp_hasDerivAt s
          ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
    have hcoord := TauCeti.Manifold.differentiableAt_sectionCoord c_t U_t
      ((hU_t_cmd s).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt (EucN n) (TangentSpace (𝓡 n)) (c_t s))
    have hd_inner := hm.hasDerivWithinAt_inner_alongCurveWithin
      (s := univ) (hc_t_md s).mdifferentiableWithinAt hcoord.differentiableWithinAt
      hcoord.differentiableWithinAt
    rw [hasDerivWithinAt_univ, alongCurveWithin_univ] at hd_inner
    have hd_half : HasDerivAt (fun q ↦ ⟪U_t q, U_t q⟫ / 2)
        ⟪alongCurve cov c_t U_t s, U_t s⟫ s := by
      refine (hd_inner.div_const 2).congr_deriv ?_
      rw [real_inner_comm (U_t s)]
      ring
    have hfun_eq : (fun q ↦ G (q, t)) = fun q ↦ ⟪U_t q, U_t q⟫ / 2 := funext fun q ↦ by
      rw [hG_def]
      dsimp only [U_t]
      rw [TauCeti.Manifold.curveVelocity_eq_mfderiv_snd ((hF_cmd (q, t)).mdifferentiableAt
        (by simp))]
    rw [hfun_eq] at hd_left
    exact hd_left.unique hd_half
  have hd_G₂_left : HasDerivAt (fun s ↦ G₁ (s, t)) (G₂ ((0 : ℝ), t)) (0 : ℝ) :=
    show HasDerivAt (G₁ ∘ fun s ↦ (s, t))
        ((fderiv ℝ G₁ ((0 : ℝ), t)) ((1 : ℝ), (0 : ℝ))) (0 : ℝ) from
      ((hG₁_cd.differentiable (by simp) ((0 : ℝ), t)).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
  have hDU_cmd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun s ↦ TotalSpace.mk' (EucN n) (c_t s) (alongCurve cov c_t U_t s)) univ :=
    (TauCeti.Manifold.contMDiff_alongCurve_leviCivitaConnection (I := 𝓡 n) (M := M)
      (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hU_t_cmd).contMDiffOn
  have hcoord_DU := TauCeti.Manifold.differentiableAt_sectionCoord c_t (alongCurve cov c_t U_t)
    ((hDU_cmd.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt (EucN n) (TangentSpace (𝓡 n)) (c_t 0))
  have hcoord_U0 := TauCeti.Manifold.differentiableAt_sectionCoord c_t U_t
    ((hU_t_cmd 0).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt (EucN n) (TangentSpace (𝓡 n)) (c_t 0))
  have hd_G₂_right := hm.hasDerivWithinAt_inner_alongCurveWithin (s := univ)
    (hc_t_md 0).mdifferentiableWithinAt hcoord_DU.differentiableWithinAt
    hcoord_U0.differentiableWithinAt
  rw [hasDerivWithinAt_univ, alongCurveWithin_univ, alongCurveWithin_univ] at hd_G₂_right
  rw [funext hG₁_pt] at hd_G₂_left
  have hG₂_eq : G₂ (0, t) =
      ⟪alongCurve cov c_t (alongCurve cov c_t U_t) 0, U_t 0⟫ +
        ⟪alongCurve cov c_t U_t 0, alongCurve cov c_t U_t 0⟫ :=
    hd_G₂_left.unique hd_G₂_right
  have htf : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).mpr (torsion_leviCivitaConnection_eq_zero (𝓡 n))
  have _ : IsManifold (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp)
  have hcomm_s : ∀ s : ℝ,
      alongCurve cov c_t U_t s = alongCurve cov (F s) (V_surf s) t := fun s ↦
    (alongCurve_curveVelocity_comm cov htf
      ((hF_cmd (s, t)).of_le (by rw [minSmoothness_of_isRCLikeNormedField]; simp))).symm
  have hV_surf0_heq : ∀ r, HEq (V_surf 0 r) (W r) := fun r ↦ by
    dsimp only [V_surf]
    rw [← TauCeti.Manifold.variationField_apply]
    exact hV0_heq r
  have hDU_0_heq : HEq (alongCurve cov c_t U_t 0) (alongCurve cov γ W t) := by
    rw [hcomm_s 0]
    exact alongCurve_eq_of_curve_eq hF0 cov (V_surf 0) W hV_surf0_heq t
  have hDDU_0_heq : HEq (alongCurve cov c_t (alongCurve cov c_t U_t) 0)
      (cov.curvatureTensor (γ t) (W t) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t) (W t)) := by
    have hcongr : alongCurve cov c_t (alongCurve cov c_t U_t) 0 =
        alongCurve cov c_t (fun s ↦ alongCurve cov (F s) (V_surf s) t) 0 :=
      alongCurve_congr cov c_t _ (Eventually.of_forall hcomm_s)
    rw [hcongr]
    have hsurf_comm := alongCurve_alongCurve_sub_alongCurve_alongCurve cov (f := F) (W := V_surf)
      (u := 0) (v := t) ((hV_surf_cmd (0, t)).of_le (by simp))
    have htrans_geod : ∀ r : ℝ,
        alongCurve cov (fun q ↦ F q r) (fun q ↦ V_surf q r) 0 = 0 := fun r ↦ by
      dsimp only [V_surf, cov]
      rw [hF_def]
      have hg_r := TauCeti.Manifold.isGeodesicCurveOnFrom_exponentialVariation (I := 𝓡 n) γ W r
      rw [geodesicInterval_eq_univ_compact] at hg_r
      have hacc := hg_r.isGeodesicCurveOn.accelerationWithin_eq_zero 0 (mem_univ 0)
      rwa [accelerationWithin_univ, acceleration_def] at hacc
    have hzero_term : alongCurve cov (F 0)
        (fun r ↦ alongCurve cov (fun q ↦ F q r) (fun q ↦ V_surf q r) 0) t = 0 := by
      rw [funext htrans_geod, ← alongCurveWithin_univ, alongCurveWithin_zero]
    rw [hzero_term, sub_zero] at hsurf_comm
    have hcurv_eq : HEq
        (cov.curvatureTensor (F 0 t) (TauCeti.Manifold.curveVelocity (𝓡 n) c_t 0)
          (TauCeti.Manifold.curveVelocity (𝓡 n) (F 0) t) (V_surf 0 t))
        (cov.curvatureTensor (γ t) (W t)
          (TauCeti.Manifold.curveVelocity (𝓡 n) γ t) (W t)) := by
      have hc_heq : HEq (TauCeti.Manifold.curveVelocity (𝓡 n) c_t 0) (W t) := hV_surf0_heq t
      have hv_heq := hV_surf0_heq t
      dsimp only [c_t] at hc_heq ⊢
      clear * - hF0 hc_heq hv_heq
      revert hc_heq hv_heq
      generalize F 0 = γ₀ at *
      subst hF0
      intro hc_heq hv_heq
      rw [eq_of_heq hc_heq, eq_of_heq hv_heq]
    exact (heq_of_eq hsurf_comm).trans hcurv_eq
  have hinner1 : ⟪alongCurve cov c_t (alongCurve cov c_t U_t) 0, U_t 0⟫ =
      -⟪cov.curvatureTensor (γ t) (W t) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t)
          (TauCeti.Manifold.curveVelocity (𝓡 n) γ t), W t⟫ := by
    have h1 : ⟪alongCurve cov c_t (alongCurve cov c_t U_t) 0, U_t 0⟫ =
        ⟪cov.curvatureTensor (γ t) (W t) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t) (W t),
          TauCeti.Manifold.curveVelocity (𝓡 n) γ t⟫ :=
      inner_alongCurve_curve_eq hF0 hDDU_0_heq
    rw [h1, hm.inner_curvatureTensor_eq_neg, real_inner_comm]
  have hinner2 : ⟪alongCurve cov c_t U_t 0, alongCurve cov c_t U_t 0⟫ =
      ⟪alongCurve cov γ W t, alongCurve cov γ W t⟫ := by
    clear * - hF0 hDU_0_heq
    generalize hX : alongCurve cov c_t U_t 0 = X at *
    have hp : c_t 0 = γ t := congrFun hF0 t
    clear * - hp hDU_0_heq
    revert X
    rw [hp]
    intro X hX
    cases hX
    rfl
  change G₂ ((0 : ℝ), t) = _
  rw [hG₂_eq, hinner1, hinner2, TauCeti.Manifold.indexFormIntegrand_def]
  ring

/-- Corner-free two-piece broken geodesic energy upper bound along a minimizing geodesic `γ`:
given smooth vector fields `W₁, W₂` along `γ` agreeing at `t₀ ∈ (0, 1)` with `W₂ 1 = 0`, the sum of
smooth energies on `[0, t₀]` and `[t₀, 1]` bounds `dist (exp_x (s • W₁ 0)) y ^ 2 / 2` from above
for all `s : ℝ` with equality at `s = 0`. -/
private theorem two_piece_broken_energy_bound {x : M} {v₀ : TangentSpace (𝓡 n) x}
    (hmin : dist x (TauCeti.Manifold.riemannianExp (𝓡 n) M x v₀) = ‖v₀‖)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    {W₁ W₂ : ∀ t, TangentSpace (𝓡 n) (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v₀ t)}
    (hW₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n) (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v₀ t) (W₁ t)))
    (hW₂ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n) (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v₀ t) (W₂ t)))
    (hjoin : W₁ t₀ = W₂ t₀) (hW₂_one : W₂ 1 = 0) :
    let γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v₀
    let y := TauCeti.Manifold.riemannianExp (𝓡 n) M x v₀
    let E_tot : ℝ → ℝ := fun s ↦
      TauCeti.Manifold.energy (𝓡 n) (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₁ s) 0 t₀ +
        TauCeti.Manifold.energy (𝓡 n) (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₂ s) t₀ 1
    E_tot 0 = dist x y ^ 2 / 2 ∧
    (∀ s : ℝ,
      dist (TauCeti.Manifold.riemannianExp (𝓡 n) M (γ 0) (s • W₁ 0)) y ^ 2 / 2 ≤ E_tot s) ∧
    HasDerivAt E_tot (-⟪W₁ 0, TauCeti.Manifold.curveVelocity (𝓡 n) γ 0⟫) 0 ∧
    HasDerivAt (deriv E_tot)
      (TauCeti.Manifold.indexForm (𝓡 n) γ W₁ W₁ 0 t₀ +
        TauCeti.Manifold.indexForm (𝓡 n) γ W₂ W₂ t₀ 1) 0 := by
  dsimp only
  let γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v₀
  let y := TauCeti.Manifold.riemannianExp (𝓡 n) M x v₀
  let E_tot : ℝ → ℝ := fun s ↦
    TauCeti.Manifold.energy (𝓡 n) (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₁ s) 0 t₀ +
      TauCeti.Manifold.energy (𝓡 n) (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₂ s) t₀ 1
  have hJ : TauCeti.Manifold.geodesicInterval (𝓡 n) M x v₀ = univ :=
    geodesicInterval_eq_univ_compact x v₀
  have hγ_geod : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 n) γ univ := by
    have h := (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := 𝓡 n) (M := M) x v₀)
      |>.isGeodesicCurveOn
    rwa [hJ] at h
  have hE0 : E_tot 0 = dist x y ^ 2 / 2 := by
    dsimp only [E_tot, γ, y]
    rw [TauCeti.Manifold.exponentialVariation_zero, TauCeti.Manifold.exponentialVariation_zero,
      TauCeti.Manifold.energy_maximalGeodesic (hJ ▸ mem_univ 0) (hJ ▸ mem_univ t₀),
      TauCeti.Manifold.energy_maximalGeodesic (hJ ▸ mem_univ t₀) (hJ ▸ mem_univ 1), hmin]
    ring
  have hub : ∀ s : ℝ,
      dist (TauCeti.Manifold.riemannianExp (𝓡 n) M (γ 0) (s • W₁ 0)) y ^ 2 / 2 ≤ E_tot s := by
    intro s
    let F₁ := TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₁ s
    let F₂ := TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₂ s
    have hF₁_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ F₁ := fun t ↦
      (TauCeti.Manifold.contMDiffAt_exponentialVariation γ W₁ (hW₁ t)
        (by simp [expDomain_eq_univ_compact])).comp t
          (contDiff_prodMk_right s).contMDiff.contMDiffAt
    have hF₂_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ F₂ := fun t ↦
      (TauCeti.Manifold.contMDiffAt_exponentialVariation γ W₂ (hW₂ t)
        (by simp [expDomain_eq_univ_compact])).comp t
          (contDiff_prodMk_right s).contMDiff.contMDiffAt
    have hcs₁ := dist_sq_le_two_mul_sub_mul_energy hF₁_cmd ht₀.1.le
    have hcs₂ := dist_sq_le_two_mul_sub_mul_energy hF₂_cmd ht₀.2.le
    rw [sub_zero] at hcs₁
    have hmid_eq : F₁ t₀ = F₂ t₀ := by simp [F₁, F₂, hjoin]
    have hend_eq : F₂ 1 = y := by
      simp [F₂, TauCeti.Manifold.exponentialVariation_apply, hW₂_one, γ, y,
        TauCeti.Manifold.riemannianExp_def]
    set d₁ := dist (F₁ 0) (F₁ t₀)
    set d₂ := dist (F₂ t₀) (F₂ 1)
    have htri : dist (F₁ 0) y ≤ d₁ + d₂ := by
      rw [← hend_eq]
      exact (dist_triangle (F₁ 0) (F₁ t₀) (F₂ 1)).trans_eq (by dsimp only [d₁, d₂]; rw [hmid_eq])
    have ht0_pos : 0 < t₀ := ht₀.1
    have h1mt0_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
    have halg : (d₁ + d₂) ^ 2 / 2 ≤ d₁ ^ 2 / (2 * t₀) + d₂ ^ 2 / (2 * (1 - t₀)) := by
      have hdiff : d₁ ^ 2 / (2 * t₀) + d₂ ^ 2 / (2 * (1 - t₀)) - (d₁ + d₂) ^ 2 / 2 =
          ((1 - t₀) * d₁ - t₀ * d₂) ^ 2 / (2 * t₀ * (1 - t₀)) := by
        field_simp [ht0_pos.ne', h1mt0_pos.ne']
        ring
      have hnn : 0 ≤ ((1 - t₀) * d₁ - t₀ * d₂) ^ 2 / (2 * t₀ * (1 - t₀)) := by positivity
      linarith
    have he₁ : d₁ ^ 2 / (2 * t₀) ≤ TauCeti.Manifold.energy (𝓡 n) F₁ 0 t₀ :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have he₂ : d₂ ^ 2 / (2 * (1 - t₀)) ≤ TauCeti.Manifold.energy (𝓡 n) F₂ t₀ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hsq_tri : dist (F₁ 0) y ^ 2 / 2 ≤ (d₁ + d₂) ^ 2 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg htri 2) zero_le_two
    have hF₁0 : F₁ 0 = TauCeti.Manifold.riemannianExp (𝓡 n) M (γ 0) (s • W₁ 0) := by
      simp [F₁, TauCeti.Manifold.exponentialVariation_apply]
    dsimp only [E_tot]
    rw [← hF₁0]
    exact hsq_tri.trans (halg.trans (add_le_add he₁ he₂))
  obtain ⟨hd₁_1, hd₁_2⟩ := hasDerivAt2_energy_exponentialVariation hγ_geod hW₁ 0 t₀
  obtain ⟨hd₂_1, hd₂_2⟩ := hasDerivAt2_energy_exponentialVariation hγ_geod hW₂ t₀ 1
  have hd_sum1 : HasDerivAt E_tot (-⟪W₁ 0, TauCeti.Manifold.curveVelocity (𝓡 n) γ 0⟫) 0 := by
    refine ((hd₁_1.add hd₂_1).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    rw [hjoin, hW₂_one, inner_zero_left]
    ring
  have hev_diff₁ : ∀ᶠ s in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ
        (fun q ↦ TauCeti.Manifold.energy (𝓡 n)
          (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₁ q) 0 t₀) s :=
    TauCeti.Manifold.eventually_differentiableAt_energy fun t _ ↦
      TauCeti.Manifold.contMDiffAt_exponentialVariation_zero γ W₁ ((hW₁ t).of_le (by simp))
  have hev_diff₂ : ∀ᶠ s in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ
        (fun q ↦ TauCeti.Manifold.energy (𝓡 n)
          (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₂ q) t₀ 1) s :=
    TauCeti.Manifold.eventually_differentiableAt_energy fun t _ ↦
      TauCeti.Manifold.contMDiffAt_exponentialVariation_zero γ W₂ ((hW₂ t).of_le (by simp))
  have hderiv_ev : deriv E_tot =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ deriv (fun q ↦ TauCeti.Manifold.energy (𝓡 n)
          (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₁ q) 0 t₀) s +
        deriv (fun q ↦ TauCeti.Manifold.energy (𝓡 n)
          (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₂ q) t₀ 1) s := by
    filter_upwards [hev_diff₁, hev_diff₂] with s hs₁ hs₂
    exact (hs₁.hasDerivAt.add hs₂.hasDerivAt).deriv
  exact ⟨hE0, hub, hd_sum1, (hd₁_2.add hd₂_2).congr_of_eventuallyEq hderiv_ev⟩

end SecondVariationAndEnergy

/-! ### 2. Uniform Semiconcavity of Kantorovich Potentials in Normal Coordinates -/

section NormalSemiconcavity

/-- Elementary 1D upper-support convexity criterion: if `h` is continuous on `[a, b]` and at every
interior point `t ∈ (a, b)` admits a `C²` local upper support `q` (`q t = h t`, `h ≤ᶠ[𝓝 t] q`,
`deriv (deriv q) t ≤ C`), then `t ↦ C * t ^ 2 / 2 - h t` is convex on `[a, b]`. -/
private theorem convexOn_sub_of_local_upper_support {a b C : ℝ} {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Icc a b))
    (hsupp : ∀ t ∈ Ioo a b, ∃ q : ℝ → ℝ,
      q t = h t ∧ (∀ᶠ s in 𝓝 t, h s ≤ q s) ∧ ContDiffAt ℝ 2 q t ∧ deriv (deriv q) t ≤ C) :
    ConvexOn ℝ (Icc a b) (fun t ↦ C * t ^ 2 / 2 - h t) := by
  have hkey : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x < y → ∀ {u v : ℝ},
      0 ≤ u → 0 ≤ v → u + v = 1 →
      C * (u * x + v * y) ^ 2 / 2 - h (u * x + v * y) ≤
        u * (C * x ^ 2 / 2 - h x) + v * (C * y ^ 2 / 2 - h y) := by
    intro x y hx hy hlt u v hu hv huv
    suffices ∀ ε : ℝ, 0 < ε →
        (C * (u * x + v * y) ^ 2 / 2 - h (u * x + v * y)) + ε * (u * x + v * y) ^ 2 ≤
          u * ((C * x ^ 2 / 2 - h x) + ε * x ^ 2) +
            v * ((C * y ^ 2 / 2 - h y) + ε * y ^ 2) by
      have hε0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hlim_l : Tendsto (fun ε : ℝ ↦
          (C * (u * x + v * y) ^ 2 / 2 - h (u * x + v * y)) + ε * (u * x + v * y) ^ 2)
          (𝓝[>] 0) (𝓝 (C * (u * x + v * y) ^ 2 / 2 - h (u * x + v * y))) := by
        simpa using tendsto_const_nhds.add (hε0.mul_const ((u * x + v * y) ^ 2))
      have hlim_r : Tendsto (fun ε : ℝ ↦
          u * ((C * x ^ 2 / 2 - h x) + ε * x ^ 2) +
            v * ((C * y ^ 2 / 2 - h y) + ε * y ^ 2))
          (𝓝[>] 0)
          (𝓝 (u * (C * x ^ 2 / 2 - h x) + v * (C * y ^ 2 / 2 - h y))) := by
        have h1 : Tendsto (fun ε : ℝ ↦ u * ((C * x ^ 2 / 2 - h x) + ε * x ^ 2))
            (𝓝[>] 0) (𝓝 (u * (C * x ^ 2 / 2 - h x))) := by
          simpa using (tendsto_const_nhds.add (hε0.mul_const (x ^ 2))).const_mul u
        have h2 : Tendsto (fun ε : ℝ ↦ v * ((C * y ^ 2 / 2 - h y) + ε * y ^ 2))
            (𝓝[>] 0) (𝓝 (v * (C * y ^ 2 / 2 - h y))) := by
          simpa using (tendsto_const_nhds.add (hε0.mul_const (y ^ 2))).const_mul v
        exact h1.add h2
      exact le_of_tendsto_of_tendsto hlim_l hlim_r (eventually_nhdsWithin_of_forall this)
    intro ε hε
    let g : ℝ → ℝ := fun t ↦ (C * t ^ 2 / 2 - h t) + ε * t ^ 2
    let ell : ℝ → ℝ := fun t ↦ g x + ((g y - g x) / (y - x)) * (t - x)
    let diff : ℝ → ℝ := fun t ↦ g t - ell t
    have hdiff_cont : ContinuousOn diff (Icc x y) := by
      have hg_cont : ContinuousOn g (Icc x y) :=
        (((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 2).sub
          (hcont.mono (Icc_subset_Icc hx.1 hy.2))).add
          (continuousOn_const.mul (continuousOn_id.pow 2))
      exact hg_cont.sub (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    obtain ⟨t_m, ht_m_mem, ht_m_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le) hdiff_cont
    have hdiff_x : diff x = 0 := by simp [diff, ell]
    have hdiff_y : diff y = 0 := by
      dsimp only [diff, ell]
      field_simp [(sub_pos.mpr hlt).ne']
      ring
    have hmax_le_zero : diff t_m ≤ 0 := by
      by_cases htx : t_m = x
      · rw [htx, hdiff_x]
      by_cases hty : t_m = y
      · rw [hty, hdiff_y]
      exfalso
      have ht_int : t_m ∈ Ioo a b :=
        ⟨hx.1.trans_lt (lt_of_le_of_ne ht_m_mem.1 (Ne.symm htx)),
          (lt_of_le_of_ne ht_m_mem.2 hty).trans_le hy.2⟩
      have ht_xy : Icc x y ∈ 𝓝 t_m :=
        Icc_mem_nhds (lt_of_le_of_ne ht_m_mem.1 (Ne.symm htx)) (lt_of_le_of_ne ht_m_mem.2 hty)
      obtain ⟨q, hqt, hle_q, hq_cd, hq''_le⟩ := hsupp t_m ht_int
      let φ_loc : ℝ → ℝ := fun s ↦ (C * s ^ 2 / 2 - q s) + ε * s ^ 2 - ell s
      have hφ_max : IsLocalMax φ_loc t_m := by
        filter_upwards [hle_q, ht_xy] with s hs_q hs_xy
        have h1 : φ_loc s ≤ diff s := by dsimp only [φ_loc, diff, g]; linarith
        have h2 : diff t_m = φ_loc t_m := by dsimp only [φ_loc, diff, g]; rw [hqt]
        exact h1.trans ((ht_m_max hs_xy).trans_eq h2)
      have hφ_cd : ContDiffAt ℝ 2 φ_loc t_m :=
        (((contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const 2).sub hq_cd).add
          (contDiffAt_const.mul (contDiffAt_id.pow 2)) |>.sub
            (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)))
      have hev_diff1 : ∀ᶠ s in 𝓝 t_m, DifferentiableAt ℝ φ_loc s :=
        (hφ_cd.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by simp)
      have hderiv0 : deriv φ_loc t_m = 0 := hφ_max.deriv_eq_zero
      set m_sl := (g y - g x) / (y - x)
      have hev_q1 : ∀ᶠ s in 𝓝 t_m, DifferentiableAt ℝ q s :=
        (hq_cd.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by simp)
      have hderiv_φ_ev : deriv φ_loc =ᶠ[𝓝 t_m]
          fun s ↦ C * s - deriv q s + 2 * ε * s - m_sl := by
        filter_upwards [hev_q1] with s hs_q
        have hd_s : HasDerivAt φ_loc (C * s - deriv q s + 2 * ε * s - m_sl) s := by
          have hd1 : HasDerivAt (fun r ↦ C * r ^ 2 / 2) (C * s) s :=
            (((hasDerivAt_pow 2 s).const_mul C).div_const 2).congr_deriv (by ring)
          have hd2 : HasDerivAt (fun r ↦ ε * r ^ 2) (2 * ε * s) s :=
            ((hasDerivAt_pow 2 s).const_mul ε).congr_deriv (by ring)
          have hd3 : HasDerivAt ell m_sl s :=
            ((hasDerivAt_const s (g x)).add
              (((hasDerivAt_id' s).sub_const x).const_mul m_sl)).congr_deriv (by ring)
          exact ((hd1.sub hs_q.hasDerivAt).add hd2).sub hd3
        exact hd_s.deriv
      have hd_q2 : HasDerivAt (deriv q) (deriv (deriv q) t_m) t_m :=
        ((hq_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
      have hd_φ2 : HasDerivAt (deriv φ_loc) (C - deriv (deriv q) t_m + 2 * ε) t_m := by
        have hd_rhs : HasDerivAt (fun s ↦ C * s - deriv q s + 2 * ε * s - m_sl)
            (C - deriv (deriv q) t_m + 2 * ε) t_m :=
          ((((hasDerivAt_id' t_m).const_mul C).sub hd_q2).add
            ((hasDerivAt_id' t_m).const_mul (2 * ε))).sub (hasDerivAt_const t_m m_sl)
            |>.congr_deriv (by ring)
        exact hd_rhs.congr_of_eventuallyEq hderiv_φ_ev
      set L := C - deriv (deriv q) t_m + 2 * ε
      have hL_pos : 0 < L := by dsimp only [L]; linarith
      have ho := (hasDerivAt_iff_isLittleO.mp hd_φ2).bound (half_pos hL_pos)
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
        (hev_diff1.and (hφ_max.and ho))
      let s_test := t_m + r / 2
      have hstrict : StrictMonoOn φ_loc (Icc t_m s_test) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc t_m s_test) ?_ fun s hs ↦ ?_
        · intro s hs
          have hmem : s ∈ ball t_m r := by
            rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            dsimp only [s_test] at hs
            linarith [hs.2]
          exact (hr_ball hmem).1.continuousAt.continuousWithinAt
        · rw [interior_Icc] at hs
          have hmem : s ∈ ball t_m r := by
            rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
            dsimp only [s_test] at hs
            linarith [hs.2]
          have hbound := (hr_ball hmem).2.2
          rw [hderiv0, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (sub_pos.mpr hs.1)] at hbound
          have hlow := (abs_le.mp hbound).1
          nlinarith [sub_pos.mpr hs.1]
      have hlt_val := hstrict ⟨le_rfl, by dsimp [s_test]; linarith⟩
        ⟨by dsimp [s_test]; linarith, le_rfl⟩ (by dsimp [s_test]; linarith)
      have hs_mem : s_test ∈ ball t_m r := by
        rw [mem_ball, Real.dist_eq]
        dsimp only [s_test]
        rw [add_sub_cancel_left, abs_of_pos (half_pos hr_pos)]
        linarith
      linarith [(hr_ball hs_mem).2.1]
    have hpt_mem : u * x + v * y ∈ Icc x y := by
      refine ⟨?_, ?_⟩
      · calc x = (u + v) * x := by rw [huv, one_mul]
          _ ≤ u * x + v * y := by nlinarith [hlt.le]
      · calc u * x + v * y ≤ (u + v) * y := by nlinarith [hlt.le]
          _ = y := by rw [huv, one_mul]
    have hle_tm : diff (u * x + v * y) ≤ 0 := (ht_m_max hpt_mem).trans hmax_le_zero
    have hu_eq : u = 1 - v := eq_sub_of_add_eq huv
    have hell_comb : ell (u * x + v * y) = u * g x + v * g y := by
      dsimp only [ell]
      have hux : u * x + v * y - x = v * (y - x) := by
        rw [hu_eq]
        ring
      have hmul : (g y - g x) / (y - x) * (v * (y - x)) = (g y - g x) * v := by
        field_simp [(sub_pos.mpr hlt).ne']
      rw [hux, hmul, hu_eq]
      ring
    have hdiff_pt : g (u * x + v * y) ≤ u * g x + v * g y := by
      dsimp only [diff] at hle_tm
      linarith [hell_comb]
    exact hdiff_pt
  refine ⟨convex_Icc a b, fun x hx y hy u v hu hv huv ↦ ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · simpa [smul_eq_mul] using hkey hx hy hlt hu hv huv
  · have hcomb : u • x + v • x = x := by rw [← add_smul, huv, one_smul]
    rw [hcomb]
    simp only [smul_eq_mul]
    have hrhs : u * (C * x ^ 2 / 2 - h x) + v * (C * x ^ 2 / 2 - h x) =
        C * x ^ 2 / 2 - h x := by
      calc u * (C * x ^ 2 / 2 - h x) + v * (C * x ^ 2 / 2 - h x)
          = (u + v) * (C * x ^ 2 / 2 - h x) := by ring
        _ = C * x ^ 2 / 2 - h x := by rw [huv, one_mul]
    exact hrhs.ge
  · have hswap := hkey hy hx hgt hv hu (by linarith)
    simpa [smul_eq_mul, add_comm] using hswap

/-- Second directional derivative of a smooth function `F : EucN n × EucN n → ℝ` along an affine
line `s ↦ (u₁ + s • w, v₀)` inside an open set `U`. Kept free of manifold typeclasses so `whnf`
never unfolds Riemannian bundle instances. -/
private theorem hasDerivAt2_comp_affine_line {n : ℕ} {F : EucN n × EucN n → ℝ}
    {U : Set (EucN n × EucN n)} (hU_open : IsOpen U) (hF_cd : ContDiffOn ℝ ∞ F U)
    (u₁ w v₀ : EucN n) {t₀ : ℝ} (ht₀_mem : (u₁ + t₀ • w, v₀) ∈ U) :
    let line : ℝ → EucN n × EucN n := fun s ↦ (u₁ + s • w, v₀)
    ContDiffAt ℝ 2 (F ∘ line) t₀ ∧
    HasDerivAt (F ∘ line) (fderiv ℝ F (u₁ + t₀ • w, v₀) (w, 0)) t₀ ∧
    HasDerivAt (deriv (F ∘ line))
      (fderiv ℝ (fderiv ℝ F) (u₁ + t₀ • w, v₀) (w, 0) (w, 0)) t₀ := by
  dsimp only
  set line : ℝ → EucN n × EucN n := fun s ↦ (u₁ + s • w, v₀)
  have hline_cd : ContDiff ℝ ∞ line :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const
  have hU_nhds : U ∈ 𝓝 (line t₀) := hU_open.mem_nhds ht₀_mem
  have hcd2 : ContDiffAt ℝ 2 (F ∘ line) t₀ :=
    ((hF_cd.contDiffAt hU_nhds).of_le (by simp)).comp t₀ (hline_cd.contDiffAt.of_le (by simp))
  have hd_line : ∀ s : ℝ, HasDerivAt line (w, 0) s := fun s ↦
    (((hasDerivAt_const s u₁).add ((hasDerivAt_id' s).smul_const w)).congr_deriv
      (by rw [one_smul, zero_add])).prodMk (hasDerivAt_const s v₀)
  have hd1_at : ∀ {s : ℝ}, line s ∈ U →
      HasDerivAt (F ∘ line) (fderiv ℝ F (line s) (w, 0)) s := fun {s} hs ↦
    ((hF_cd.contDiffAt (hU_open.mem_nhds hs)).differentiableAt (by simp)
      |>.hasFDerivAt).comp_hasDerivAt s (hd_line s)
  have hev_U : ∀ᶠ s in 𝓝 t₀, line s ∈ U :=
    hline_cd.continuous.continuousAt.preimage_mem_nhds hU_nhds
  have hderiv1_ev : deriv (F ∘ line) =ᶠ[𝓝 t₀] fun s ↦ fderiv ℝ F (line s) (w, 0) :=
    hev_U.mono fun _ hs ↦ (hd1_at hs).deriv
  have hd2_F := ((hF_cd.fderiv_of_isOpen hU_open (m := ∞) (by simp)).contDiffAt
    hU_nhds).differentiableAt (by simp) |>.hasFDerivAt
  have hd2_raw := (hd2_F.comp_hasDerivAt t₀ (hd_line t₀)).clm_apply (hasDerivAt_const t₀ (w, 0))
  have hd2 : HasDerivAt (deriv (F ∘ line))
      (fderiv ℝ (fderiv ℝ F) (u₁ + t₀ • w, v₀) (w, 0) (w, 0)) t₀ :=
    (hd2_raw.congr_deriv (by simp [line])).congr_of_eventuallyEq hderiv1_ev
  exact ⟨hcd2, hd1_at ht₀_mem, hd2⟩

/-- Pure metric/Euclidean semiconcavity assembly for `NormalSemiconcaveChart`: kept completely free
of manifold/bundle typeclasses so `linarith` and `nlinarith` run instantaneously. -/
private theorem semiconcave_of_c2_bounds {n : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M]
    (p : M) {δ : ℝ} (hδ_pos : 0 < δ)
    (Φ : EucN n → M) (hΦ_cont : Continuous Φ)
    (hΦ_image : ∀ r : ℝ, 0 < r → r ≤ 4 * δ → Φ '' ball 0 r = ball p r)
    (hmid : ∀ x₀ y : M, 2 * δ < dist x₀ y →
      ∃ z_mid : M, dist x₀ z_mid = δ ∧ dist z_mid y = dist x₀ y - δ)
    (D_sq D_dist : EucN n × EucN n → ℝ)
    (hD_sq_def : ∀ z, D_sq z = dist (Φ z.1) (Φ z.2) ^ 2 / 2)
    (hD_dist_eq : ∀ z, D_dist z = dist (Φ z.1) (Φ z.2))
    (hD_sq_cd : ContDiffOn ℝ ∞ D_sq (ball 0 (4 * δ) ×ˢ ball 0 (4 * δ)))
    (hD_dist_cd : ContDiffOn ℝ ∞ D_dist
      ((ball 0 (4 * δ) ×ˢ ball 0 (4 * δ)) ∩ D_sq ⁻¹' Ioi 0))
    {M₁ L_far M₂ C_p : ℝ}
    (hM₁_bound : ∀ z ∈ closedBall (0 : EucN n) (δ / 2) ×ˢ closedBall (0 : EucN n) (3 * δ),
      ‖fderiv ℝ (fderiv ℝ D_sq) z‖ ≤ M₁)
    (hL_far_bound : ∀ z ∈ {z ∈ closedBall (0 : EucN n) (δ / 2) ×ˢ closedBall (0 : EucN n) (3 * δ) |
        δ / 2 ≤ dist (Φ z.1) (Φ z.2)},
      ‖fderiv ℝ D_dist z‖ ≤ L_far)
    (hM₂_bound : ∀ z ∈ {z ∈ closedBall (0 : EucN n) (δ / 2) ×ˢ closedBall (0 : EucN n) (3 * δ) |
        δ / 2 ≤ dist (Φ z.1) (Φ z.2)},
      ‖fderiv ℝ (fderiv ℝ D_dist) z‖ ≤ M₂)
    (hCp_ge : max M₁ 0 + (max L_far 0) ^ 2 +
        (max (Metric.diam (univ : Set M)) 0 + 1) * max M₂ 0 + 1 ≤ C_p)
    (ψ : M → ℝ) (hψ_bdd : BddAbove (range ψ)) :
    ConvexOn ℝ (ball (0 : EucN n) (δ / 2))
      (fun u ↦ C_p * ‖u‖ ^ 2 / 2 - ⨅ y : M, (dist (Φ u) y ^ 2 / 2 - ψ y)) := by
  let U_pair : Set (EucN n × EucN n) := ball 0 (4 * δ) ×ˢ ball 0 (4 * δ)
  have hU_pair_open : IsOpen U_pair := isOpen_ball.prod isOpen_ball
  let K₁ : Set (EucN n × EucN n) := closedBall 0 (δ / 2) ×ˢ closedBall 0 (3 * δ)
  have hK₁_sub : K₁ ⊆ U_pair := prod_mono (closedBall_subset_ball (by linarith))
    (closedBall_subset_ball (by linarith))
  let U_far : Set (EucN n × EucN n) := U_pair ∩ D_sq ⁻¹' Ioi 0
  have hU_far_open : IsOpen U_far :=
    (hD_sq_cd.continuousOn).isOpen_inter_preimage hU_pair_open isOpen_Ioi
  let K₂ : Set (EucN n × EucN n) := {z ∈ K₁ | δ / 2 ≤ dist (Φ z.1) (Φ z.2)}
  have hK₂_sub : K₂ ⊆ U_far := fun z ⟨hzK₁, hz_ge⟩ ↦
    ⟨hK₁_sub hzK₁, by
      rw [mem_preimage, mem_Ioi, hD_sq_def]
      have hpos : 0 < dist (Φ z.1) (Φ z.2) := lt_of_lt_of_le (half_pos hδ_pos) hz_ge
      positivity⟩
  have hsingle_y : ∀ y : M, ConvexOn ℝ (ball (0 : EucN n) (δ / 2))
      (fun u ↦ C_p * ‖u‖ ^ 2 / 2 - (dist (Φ u) y ^ 2 / 2 - ψ y)) := by
    intro y
    refine ⟨convex_ball 0 (δ / 2), fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
    set w : EucN n := u₂ - u₁
    have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, u₁ + t • w ∈ ball (0 : EucN n) (δ / 2) := fun t ht ↦ by
      have hconv : u₁ + t • w = (1 - t) • u₁ + t • u₂ := by dsimp only [w]; module
      rw [hconv]
      exact (convex_ball 0 (δ / 2)) hu₁ hu₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    let h_1d : ℝ → ℝ := fun t ↦ dist (Φ (u₁ + t • w)) y ^ 2 / 2
    have hh_cont : ContinuousOn h_1d (Icc 0 1) :=
      ((((hΦ_cont.comp (continuous_const.add
        (continuous_id.smul continuous_const))).dist continuous_const).pow 2).div_const
          2).continuousOn
    have h1d_conv : ConvexOn ℝ (Icc (0 : ℝ) 1)
        (fun t ↦ (C_p * ‖w‖ ^ 2) * t ^ 2 / 2 - h_1d t) := by
      refine convexOn_sub_of_local_upper_support hh_cont fun t₀ ht₀ ↦ ?_
      set u₀ := u₁ + t₀ • w
      have hu₀_ball : u₀ ∈ ball (0 : EucN n) (δ / 2) := hseg_mem t₀ (Ioo_subset_Icc_self ht₀)
      set x₀ := Φ u₀
      have hx₀_ball : x₀ ∈ ball p (δ / 2) :=
        hΦ_image (δ / 2) (half_pos hδ_pos) (by linarith) ▸ ⟨u₀, hu₀_ball, rfl⟩
      by_cases hnear : dist x₀ y ≤ 2 * δ
      · have hy_ball : y ∈ ball p (3 * δ) := by
          rw [mem_ball, dist_comm]
          have hx₀p : dist p x₀ < δ / 2 := by rwa [mem_ball, dist_comm] at hx₀_ball
          linarith [dist_triangle p x₀ y]
        rw [← hΦ_image (3 * δ) (by positivity) (by linarith)] at hy_ball
        obtain ⟨v_y, hv_y_ball, rfl⟩ := hy_ball
        have hz_K₁ : (u₀, v_y) ∈ K₁ :=
          ⟨ball_subset_closedBall hu₀_ball, ball_subset_closedBall hv_y_ball⟩
        obtain ⟨hq_cd, _, hd2_q⟩ :=
          hasDerivAt2_comp_affine_line hU_pair_open hD_sq_cd u₁ w v_y (hK₁_sub hz_K₁)
        let q : ℝ → ℝ := D_sq ∘ fun s ↦ (u₁ + s • w, v_y)
        have hq''_bound : deriv (deriv q) t₀ ≤ C_p * ‖w‖ ^ 2 := by
          rw [hd2_q.deriv]
          have hnorm_w0 : ‖(w, (0 : EucN n))‖ = ‖w‖ := by simp
          have hb1 := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ D_sq) (u₀, v_y))
            (w, 0) (w, 0)
          have hb2 := hM₁_bound (u₀, v_y) hz_K₁
          have hle_M1 : fderiv ℝ (fderiv ℝ D_sq) (u₀, v_y) (w, 0) (w, 0) ≤
              max M₁ 0 * ‖w‖ ^ 2 := by
            calc fderiv ℝ (fderiv ℝ D_sq) (u₀, v_y) (w, 0) (w, 0)
                ≤ ‖fderiv ℝ (fderiv ℝ D_sq) (u₀, v_y) (w, 0) (w, 0)‖ := le_abs_self _
              _ ≤ ‖fderiv ℝ (fderiv ℝ D_sq) (u₀, v_y)‖ * ‖(w, (0 : EucN n))‖ *
                    ‖(w, (0 : EucN n))‖ := hb1
              _ = ‖fderiv ℝ (fderiv ℝ D_sq) (u₀, v_y)‖ * ‖w‖ ^ 2 := by rw [hnorm_w0]; ring
              _ ≤ max M₁ 0 * ‖w‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (hb2.trans (le_max_left _ _)) (sq_nonneg _)
          have hrest : 0 ≤ ((max L_far 0) ^ 2 +
              (max (Metric.diam (univ : Set M)) 0 + 1) * max M₂ 0 + 1) * ‖w‖ ^ 2 := by positivity
          have hcp_mul : (max M₁ 0 + (max L_far 0) ^ 2 +
              (max (Metric.diam (univ : Set M)) 0 + 1) * max M₂ 0 + 1) * ‖w‖ ^ 2 ≤
              C_p * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hCp_ge (sq_nonneg _)
          linarith only [hle_M1, hrest, hcp_mul]
        have hq_eq_h1d : q = h_1d := funext fun s ↦ hD_sq_def _
        exact ⟨q, congrFun hq_eq_h1d t₀, Eventually.of_forall fun s ↦ (congrFun hq_eq_h1d s).ge,
          hq_cd, hq''_bound⟩
      · push Not at hnear
        obtain ⟨z_mid, hdist_x₀_z, hdist_z_y⟩ := hmid x₀ y hnear
        have hz_ball : z_mid ∈ ball p (3 * δ) := by
          rw [mem_ball, dist_comm]
          have hx₀p : dist p x₀ < δ / 2 := by rwa [mem_ball, dist_comm] at hx₀_ball
          linarith [dist_triangle p x₀ z_mid]
        rw [← hΦ_image (3 * δ) (by positivity) (by linarith)] at hz_ball
        obtain ⟨v_z, hv_z_ball, rfl⟩ := hz_ball
        have hz_K₂ : (u₀, v_z) ∈ K₂ :=
          ⟨⟨ball_subset_closedBall hu₀_ball, ball_subset_closedBall hv_z_ball⟩,
            by rw [hdist_x₀_z]; linarith⟩
        obtain ⟨hρ_cd2, hd_ρ1, hd2_ρ⟩ :=
          hasDerivAt2_comp_affine_line hU_far_open hD_dist_cd u₁ w v_z (hK₂_sub hz_K₂)
        let ρ_fn : ℝ → ℝ := D_dist ∘ fun s ↦ (u₁ + s • w, v_z)
        let d_rem : ℝ := dist (Φ v_z) y
        let q : ℝ → ℝ := fun s ↦ (ρ_fn s + d_rem) ^ 2 / 2
        have hqt : q t₀ = h_1d t₀ := by
          dsimp only [q, ρ_fn, Function.comp_apply, d_rem, h_1d]
          rw [hD_dist_eq]
          change (dist x₀ (Φ v_z) + dist (Φ v_z) y) ^ 2 / 2 = dist x₀ y ^ 2 / 2
          rw [hdist_x₀_z, hdist_z_y]
          ring
        have hle_q : ∀ᶠ s in 𝓝 t₀, h_1d s ≤ q s := Eventually.of_forall fun s ↦ by
          dsimp only [q, ρ_fn, Function.comp_apply, d_rem, h_1d]
          rw [hD_dist_eq]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) 2) zero_le_two
        have hq_cd : ContDiffAt ℝ 2 q t₀ :=
          ((hρ_cd2.add contDiffAt_const).pow 2).div_const 2
        have hderiv_q_ev : deriv q =ᶠ[𝓝 t₀] fun s ↦ (ρ_fn s + d_rem) * deriv ρ_fn s := by
          have hev_ρ_diff : ∀ᶠ s in 𝓝 t₀, DifferentiableAt ℝ ρ_fn s :=
            (hρ_cd2.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by simp)
          filter_upwards [hev_ρ_diff] with s hs_ρ
          exact ((((hs_ρ.hasDerivAt.add_const d_rem).pow 2).div_const
            2).congr_deriv (by ring)).deriv
        have hd2_q : HasDerivAt (deriv q)
            ((fderiv ℝ D_dist (u₀, v_z) (w, 0)) ^ 2 +
              (ρ_fn t₀ + d_rem) * fderiv ℝ (fderiv ℝ D_dist) (u₀, v_z) (w, 0) (w, 0)) t₀ :=
          (((hd_ρ1.add_const d_rem).mul hd2_ρ).congr_deriv (by
            rw [hd_ρ1.deriv]; dsimp only [u₀]; ring)).congr_of_eventuallyEq hderiv_q_ev
        have hq''_bound : deriv (deriv q) t₀ ≤ C_p * ‖w‖ ^ 2 := by
          rw [hd2_q.deriv]
          have hnorm_w0 : ‖(w, (0 : EucN n))‖ = ‖w‖ := by simp
          have hb_L := hL_far_bound (u₀, v_z) hz_K₂
          have h1_le : |fderiv ℝ D_dist (u₀, v_z) (w, 0)| ≤ max L_far 0 * ‖w‖ := by
            calc |fderiv ℝ D_dist (u₀, v_z) (w, 0)|
                = ‖fderiv ℝ D_dist (u₀, v_z) (w, 0)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ D_dist (u₀, v_z)‖ * ‖(w, (0 : EucN n))‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ = ‖fderiv ℝ D_dist (u₀, v_z)‖ * ‖w‖ := by rw [hnorm_w0]
              _ ≤ max L_far 0 * ‖w‖ :=
                  mul_le_mul_of_nonneg_right (hb_L.trans (le_max_left _ _)) (norm_nonneg _)
          have hsq1 : (fderiv ℝ D_dist (u₀, v_z) (w, 0)) ^ 2 ≤ (max L_far 0) ^ 2 * ‖w‖ ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) h1_le 2
            rwa [sq_abs, mul_pow] at this
          have hb_M2 := hM₂_bound (u₀, v_z) hz_K₂
          have h2_le : fderiv ℝ (fderiv ℝ D_dist) (u₀, v_z) (w, 0) (w, 0) ≤
              max M₂ 0 * ‖w‖ ^ 2 := by
            calc fderiv ℝ (fderiv ℝ D_dist) (u₀, v_z) (w, 0) (w, 0)
                ≤ ‖fderiv ℝ (fderiv ℝ D_dist) (u₀, v_z) (w, 0) (w, 0)‖ := le_abs_self _
              _ ≤ ‖fderiv ℝ (fderiv ℝ D_dist) (u₀, v_z)‖ * ‖(w, (0 : EucN n))‖ *
                    ‖(w, (0 : EucN n))‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
              _ = ‖fderiv ℝ (fderiv ℝ D_dist) (u₀, v_z)‖ * ‖w‖ ^ 2 := by rw [hnorm_w0]; ring
              _ ≤ max M₂ 0 * ‖w‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (hb_M2.trans (le_max_left _ _)) (sq_nonneg _)
          have hsum_dist : ρ_fn t₀ + d_rem = dist x₀ y := by
            dsimp only [ρ_fn, Function.comp_apply, d_rem]
            rw [hD_dist_eq]
            change dist x₀ (Φ v_z) + dist (Φ v_z) y = dist x₀ y
            rw [hdist_x₀_z, hdist_z_y]
            ring
          have hdiam_le : dist x₀ y ≤ max (Metric.diam (univ : Set M)) 0 + 1 := by
            have hd_univ : dist x₀ y ≤ Metric.diam (univ : Set M) :=
              Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x₀) (mem_univ y)
            linarith [le_max_left (Metric.diam (univ : Set M)) 0]
          have hprod2 : (ρ_fn t₀ + d_rem) * fderiv ℝ (fderiv ℝ D_dist) (u₀, v_z) (w, 0) (w, 0) ≤
              (max (Metric.diam (univ : Set M)) 0 + 1) * (max M₂ 0 * ‖w‖ ^ 2) := by
            rw [hsum_dist]
            exact le_trans (mul_le_mul_of_nonneg_left h2_le dist_nonneg)
              (mul_le_mul_of_nonneg_right hdiam_le (by positivity))
          have hrest : 0 ≤ (max M₁ 0 + 1) * ‖w‖ ^ 2 := by positivity
          have hcp_mul : (max M₁ 0 + (max L_far 0) ^ 2 +
              (max (Metric.diam (univ : Set M)) 0 + 1) * max M₂ 0 + 1) * ‖w‖ ^ 2 ≤
              C_p * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hCp_ge (sq_nonneg _)
          linarith only [hsq1, hprod2, hrest, hcp_mul]
        exact ⟨q, hqt, hle_q, hq_cd, hq''_bound⟩
    have h1d_ineq := h1d_conv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      ha hb hab
    have hcomb : u₁ + (a • (0 : ℝ) + b • (1 : ℝ)) • w = a • u₁ + b • u₂ := by
      have ha_eq : a = 1 - b := by linarith only [hab]
      dsimp only [w]
      rw [smul_zero, zero_add, smul_eq_mul, mul_one, ha_eq]
      module
    have h0_pt : u₁ + (0 : ℝ) • w = u₁ := by rw [zero_smul, add_zero]
    have h1_pt : u₁ + (1 : ℝ) • w = u₂ := by dsimp only [w]; rw [one_smul, add_sub_cancel]
    have hnorm_id : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - ‖a • u₁ + b • u₂‖ ^ 2 =
        a * b * ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb, real_inner_smul_left, inner_smul_right]
      have hw_sq : ‖w‖ ^ 2 = ‖u₁‖ ^ 2 - 2 * ⟪u₁, u₂⟫ + ‖u₂‖ ^ 2 := by
        dsimp only [w]
        rw [norm_sub_sq_real, real_inner_comm u₁ u₂]
        ring
      have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
      rw [hw_sq, ha_eq]
      ring
    have hb_sq : (a • (0 : ℝ) + b • (1 : ℝ)) ^ 2 = b ^ 2 := by simp
    have hb_lin : b - b ^ 2 = a * b := by
      have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
      rw [ha_eq]
      ring
    dsimp only [h_1d] at h1d_ineq
    rw [hcomb, h0_pt, h1_pt, hb_sq] at h1d_ineq
    simp only [smul_eq_mul] at h1d_ineq ⊢
    have hquad_eq : a * (C_p * ‖u₁‖ ^ 2 / 2) + b * (C_p * ‖u₂‖ ^ 2 / 2) -
        C_p * ‖a • u₁ + b • u₂‖ ^ 2 / 2 =
        b * (C_p * ‖w‖ ^ 2 * 1 ^ 2 / 2) - C_p * ‖w‖ ^ 2 * b ^ 2 / 2 := by
      calc a * (C_p * ‖u₁‖ ^ 2 / 2) + b * (C_p * ‖u₂‖ ^ 2 / 2) -
              C_p * ‖a • u₁ + b • u₂‖ ^ 2 / 2
          = C_p / 2 * (a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - ‖a • u₁ + b • u₂‖ ^ 2) := by ring
        _ = C_p / 2 * (a * b * ‖w‖ ^ 2) := by rw [hnorm_id]
        _ = C_p / 2 * ((b - b ^ 2) * ‖w‖ ^ 2) := by rw [hb_lin]
        _ = b * (C_p * ‖w‖ ^ 2 * 1 ^ 2 / 2) - C_p * ‖w‖ ^ 2 * b ^ 2 / 2 := by ring
    have hψ_comb : a * ψ y + b * ψ y = ψ y := by rw [← add_mul, hab, one_mul]
    linarith only [h1d_ineq, hquad_eq, hψ_comb]
  have _ : Nonempty M := ⟨p⟩
  obtain ⟨B_ψ, hB_ψ⟩ := hψ_bdd
  have hbdd_above_all : ∀ u : EucN n, BddAbove
      (range fun y : M ↦ C_p * ‖u‖ ^ 2 / 2 - (dist (Φ u) y ^ 2 / 2 - ψ y)) := by
    intro u
    refine ⟨C_p * ‖u‖ ^ 2 / 2 + B_ψ, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy_le : ψ y ≤ B_ψ := hB_ψ ⟨y, rfl⟩
    have hdsq : 0 ≤ dist (Φ u) y ^ 2 / 2 := by positivity
    linarith only [hy_le, hdsq]
  have hbdd_above : ∀ u ∈ ball (0 : EucN n) (δ / 2), BddAbove
      (range fun y : M ↦ C_p * ‖u‖ ^ 2 / 2 - (dist (Φ u) y ^ 2 / 2 - ψ y)) :=
    fun u _ ↦ hbdd_above_all u
  have hfn_eq : (fun u ↦ C_p * ‖u‖ ^ 2 / 2 - ⨅ y : M, (dist (Φ u) y ^ 2 / 2 - ψ y)) =
      fun u ↦ ⨆ y : M, (C_p * ‖u‖ ^ 2 / 2 - (dist (Φ u) y ^ 2 / 2 - ψ y)) := by
    funext u
    have hbdd_below : BddBelow (range fun y : M ↦ dist (Φ u) y ^ 2 / 2 - ψ y) := by
      refine ⟨-B_ψ, ?_⟩
      rintro _ ⟨y, rfl⟩
      have hy_le : ψ y ≤ B_ψ := hB_ψ ⟨y, rfl⟩
      have hdsq : 0 ≤ dist (Φ u) y ^ 2 / 2 := by positivity
      linarith only [hy_le, hdsq]
    apply le_antisymm
    · suffices C_p * ‖u‖ ^ 2 / 2 -
          (⨆ y : M, (C_p * ‖u‖ ^ 2 / 2 - (dist (Φ u) y ^ 2 / 2 - ψ y))) ≤
          ⨅ y : M, (dist (Φ u) y ^ 2 / 2 - ψ y) by linarith
      refine le_ciInf fun y ↦ ?_
      have hle := le_ciSup (hbdd_above_all u) y
      linarith
    · refine ciSup_le fun y ↦ ?_
      have hle := ciInf_le hbdd_below y
      linarith
  rw [hfn_eq]
  refine ⟨convex_ball 0 (δ / 2), fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  refine ciSup_le fun y ↦ ?_
  calc (C_p * ‖(a • u₁ + b • u₂)‖ ^ 2 / 2 - (dist (Φ (a • u₁ + b • u₂)) y ^ 2 / 2 - ψ y))
      ≤ a • (C_p * ‖u₁‖ ^ 2 / 2 - (dist (Φ u₁) y ^ 2 / 2 - ψ y)) +
          b • (C_p * ‖u₂‖ ^ 2 / 2 - (dist (Φ u₂) y ^ 2 / 2 - ψ y)) :=
        (hsingle_y y).2 hu₁ hu₂ ha hb hab
    _ ≤ a • (⨆ y' : M, (C_p * ‖u₁‖ ^ 2 / 2 - (dist (Φ u₁) y' ^ 2 / 2 - ψ y'))) +
          b • (⨆ y' : M, (C_p * ‖u₂‖ ^ 2 / 2 - (dist (Φ u₂) y' ^ 2 / 2 - ψ y'))) :=
        add_le_add (smul_le_smul_of_nonneg_left (le_ciSup (hbdd_above u₁ hu₁) y) ha)
          (smul_le_smul_of_nonneg_left (le_ciSup (hbdd_above u₂ hu₂) y) hb)

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsRiemannianManifold (𝓡 n) M]

/-- Packaged normal-coordinate chart around a point `p ∈ M` on which every `c`-concave Kantorovich
potential `φ(x) = ⨅ y, (dist x y ^ 2 / 2 - ψ y)` is `C`-semiconcave on `ball 0 (δ / 2)`. -/
private structure NormalSemiconcaveChart (M : Type*) [MetricSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] where
  center : M
  δ : ℝ
  hδ_pos : 0 < δ
  C : ℝ
  hC_pos : 0 < C
  Φ : EucN n → M
  Φ_inv : M → EucN n
  hΦ_cmd : ContMDiff 𝓘(ℝ, EucN n) (𝓡 n) ∞ Φ
  hΦ_inv_cmd : ContMDiffOn (𝓡 n) 𝓘(ℝ, EucN n) ∞ Φ_inv (ball center (4 * δ))
  hΦ_zero : Φ 0 = center
  hΦ_image : ∀ r : ℝ, 0 < r → r ≤ 4 * δ → Φ '' ball 0 r = ball center r
  hΦ_left_inv : ∀ u ∈ ball (0 : EucN n) (4 * δ), Φ_inv (Φ u) = u
  hΦ_right_inv : ∀ x ∈ ball center (4 * δ), Φ (Φ_inv x) = x
  hΦ_diffeo : ∀ u ∈ ball (0 : EucN n) (4 * δ),
    IsLocalDiffeomorphAt 𝓘(ℝ, EucN n) (𝓡 n) ∞ Φ u
  semiconcave : ∀ (ψ : M → ℝ), BddAbove (range ψ) →
    ConvexOn ℝ (ball (0 : EucN n) (δ / 2))
      (fun u ↦ C * ‖u‖ ^ 2 / 2 - ⨅ y : M, (dist (Φ u) y ^ 2 / 2 - ψ y))

private theorem exists_normalSemiconcaveChart (p : M) :
    ∃ ch : NormalSemiconcaveChart (n := n) M, ch.center = p := by
  have : IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  let F_exp : TangentBundle (𝓡 n) M → M × M :=
    fun z ↦ (z.proj, TauCeti.Manifold.riemannianExp (𝓡 n) M z.proj z.2)
  have hloc := TauCeti.Manifold.isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection
    (I := 𝓡 n) (M := M) p
  obtain ⟨r₀, hr₀_pos, W₀, hW₀_nhds, hW₀_norm⟩ :=
    TauCeti.Manifold.exists_mem_nhds_forall_isNormalDomain_ball (I := 𝓡 n) (M := M) p
  have hp_ltgt : zeroSection (EucN n) (TangentSpace (𝓡 n)) p ∈ hloc.localInverse.target :=
    hloc.localInverse_mem_target
  obtain ⟨r₁, hr₁_pos, hball_ltgt⟩ :=
    hloc.localInverse.open_target.exists_pos_forall_norm_le_subset_bundle hp_ltgt
  obtain ⟨A, hA_ball, hA_open, hpA⟩ := _root_.eventually_nhds_iff.mp hball_ltgt
  have hFp : F_exp (zeroSection (EucN n) (TangentSpace (𝓡 n)) p) = (p, p) := by
    simp [F_exp, zeroSection]
  have hp_lsrc : (p, p) ∈ hloc.localInverse.source := hFp ▸ hloc.localInverse_mem_source
  obtain ⟨W_s1, hWs1, W_s2, hWs2, hWs_prod⟩ :=
    mem_nhds_prod_iff.mp (hloc.localInverse.open_source.mem_nhds hp_lsrc)
  obtain ⟨ρ_w, hρ_w_pos, hball_W⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hW₀_nhds (Filter.inter_mem (hA_open.mem_nhds hpA)
      (Filter.inter_mem hWs1 hWs2)))
  let δ : ℝ := min (ρ_w / 8) (min (r₀ / 16) (r₁ / 16))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h4δ_lt_ρ : 4 * δ < ρ_w := by
    have : δ ≤ ρ_w / 8 := min_le_left _ _
    linarith
  have h8δ_lt_r₀ : 8 * δ < r₀ := by
    have : δ ≤ r₀ / 16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h8δ_lt_r₁ : 8 * δ < r₁ := by
    have : δ ≤ r₁ / 16 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hdim_p : Module.finrank ℝ (TangentSpace (𝓡 n) p) = n :=
    (TauCeti.finrank_tangentSpace (I := 𝓡 n) (x := p)).trans finrank_euclideanSpace_fin
  let ι_p : EucN n ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p :=
    ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).reindex (finCongr hdim_p)).repr.symm
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : EucN n → M,
      Φ = fun u ↦ TauCeti.Manifold.riemannianExp (𝓡 n) M p (ι_p u) := ⟨_, rfl⟩
  have hnd_p : TauCeti.Manifold.IsNormalDomain (𝓡 n) M p (ball 0 r₀) :=
    (hW₀_norm p (hball_W (mem_ball_self hρ_w_pos)).1).1
  have hnd_4δ : TauCeti.Manifold.IsNormalDomain (𝓡 n) M p (ball 0 (4 * δ)) :=
    hnd_p.ball (ball_subset_ball (by linarith)) (by positivity)
  obtain ⟨Φ_inv, hΦ_inv_def⟩ : ∃ Φ_inv : M → EucN n,
      Φ_inv = fun x ↦ ι_p.symm (TauCeti.Manifold.riemannianLog (𝓡 n) M p (ball 0 (4 * δ)) x) :=
    ⟨_, rfl⟩
  have hΦ_cmd : ContMDiff 𝓘(ℝ, EucN n) (𝓡 n) ∞ Φ := by
    rw [hΦ_def]
    intro u
    exact (TauCeti.Manifold.contMDiffAt_riemannianExp
      (by simp [expDomain_eq_univ_compact])).comp u
      ι_p.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt
  have hΦ_image : ∀ r : ℝ, 0 < r → r ≤ 4 * δ → Φ '' ball 0 r = ball p r := by
    intro r _ hr4
    have hι_ball : ι_p '' ball (0 : EucN n) r = ball (0 : TangentSpace (𝓡 n) p) r := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [mem_ball_zero_iff] using hu
      · intro hv
        exact ⟨ι_p.symm v, by simpa [mem_ball_zero_iff] using hv, ι_p.apply_symm_apply v⟩
    rw [hΦ_def]
    change (TauCeti.Manifold.riemannianExp (𝓡 n) M p ∘ ι_p) '' ball 0 r = ball p r
    rw [image_comp, hι_ball]
    exact hnd_4δ.image_riemannianExp_ball_eq_ball (ball_subset_ball hr4)
  have hΦ_inv_cmd : ContMDiffOn (𝓡 n) 𝓘(ℝ, EucN n) ∞ Φ_inv (ball p (4 * δ)) := by
    rw [hΦ_inv_def]
    have himg_eq : TauCeti.Manifold.riemannianExp (𝓡 n) M p '' ball 0 (4 * δ) = ball p (4 * δ) :=
      hnd_4δ.image_riemannianExp_ball_eq_ball subset_rfl
    exact ι_p.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
      (himg_eq ▸ hnd_4δ.contMDiffOn_riemannianLog)
  have hΦ_left_inv : ∀ u ∈ ball (0 : EucN n) (4 * δ), Φ_inv (Φ u) = u := by
    intro u hu
    have hmem : ι_p u ∈ ball (0 : TangentSpace (𝓡 n) p) (4 * δ) := by
      simpa [mem_ball_zero_iff] using hu
    rw [hΦ_inv_def, hΦ_def]
    dsimp only
    rw [hnd_4δ.riemannianLog_riemannianExp hmem, ι_p.symm_apply_apply]
  have hΦ_right_inv : ∀ x ∈ ball p (4 * δ), Φ (Φ_inv x) = x := by
    intro x hx
    rw [← hΦ_image (4 * δ) (by positivity) le_rfl] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [hΦ_left_inv u hu]
  have hΦ_diffeo : ∀ u ∈ ball (0 : EucN n) (4 * δ),
      IsLocalDiffeomorphAt 𝓘(ℝ, EucN n) (𝓡 n) ∞ Φ u := by
    intro u hu
    have hΦu_ball : Φ u ∈ ball p (4 * δ) :=
      hΦ_image (4 * δ) (by positivity) le_rfl ▸ ⟨u, hu, rfl⟩
    have hinv_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EucN n) Φ_inv (Φ u) :=
      (hΦ_inv_cmd.contMDiffAt (isOpen_ball.mem_nhds hΦu_ball)).mdifferentiableAt (by simp)
    have hΦ_md : MDifferentiableAt 𝓘(ℝ, EucN n) (𝓡 n) Φ u :=
      (hΦ_cmd u).mdifferentiableAt (by simp)
    have hev_id : (Φ_inv ∘ Φ) =ᶠ[𝓝 u] id := by
      filter_upwards [isOpen_ball.mem_nhds hu] with w hw
      exact hΦ_left_inv w hw
    have hmfd_comp : (mfderiv (𝓡 n) 𝓘(ℝ, EucN n) Φ_inv (Φ u)).comp
        (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) Φ u) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EucN n) u) :=
      ((hinv_md.hasMFDerivAt.comp u hΦ_md.hasMFDerivAt).mfderiv).symm.trans
        (hev_id.mfderiv_eq.trans mfderiv_id)
    have hinj_Φ : Function.Injective (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) Φ u) :=
      Function.LeftInverse.injective fun v ↦
        congrArg (fun (L : TangentSpace 𝓘(ℝ, EucN n) u →L[ℝ] TangentSpace 𝓘(ℝ, EucN n) u) ↦
          L v) hmfd_comp
    exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hΦ_cmd.contMDiffOn isOpen_univ
      (mem_univ u) (BoundarylessManifold.isInteriorPoint' u) (by simp) hinj_Φ rfl
  let U_pair : Set (EucN n × EucN n) := ball 0 (4 * δ) ×ˢ ball 0 (4 * δ)
  have hU_pair_open : IsOpen U_pair := isOpen_ball.prod isOpen_ball
  obtain ⟨D_sq, hD_sq_def⟩ : ∃ D_sq : EucN n × EucN n → ℝ,
      D_sq = fun z ↦ dist (Φ z.1) (Φ z.2) ^ 2 / 2 := ⟨_, rfl⟩
  have hD_sq_eq : EqOn D_sq
      (fun z : EucN n × EucN n ↦ ‖(hloc.localInverse (Φ z.1, Φ z.2)).2‖ ^ 2 / 2) U_pair := by
    intro ⟨u, v⟩ ⟨hu, hv⟩
    have hq_ball : Φ u ∈ ball p (4 * δ) := hΦ_image (4 * δ) (by positivity) le_rfl ▸ ⟨u, hu, rfl⟩
    have hz_ball : Φ v ∈ ball p (4 * δ) := hΦ_image (4 * δ) (by positivity) le_rfl ▸ ⟨v, hv, rfl⟩
    have hq_W := hball_W (ball_subset_ball h4δ_lt_ρ.le hq_ball)
    have hz_W := hball_W (ball_subset_ball h4δ_lt_ρ.le hz_ball)
    have hnd_q : TauCeti.Manifold.IsNormalDomain (𝓡 n) M (Φ u) (ball 0 r₀) :=
      (hW₀_norm (Φ u) hq_W.1).1
    have hdist_lt : dist (Φ u) (Φ v) < 8 * δ := by
      have h1 : dist (Φ u) p < 4 * δ := mem_ball.mp hq_ball
      have h2 : dist p (Φ v) < 4 * δ := by rw [dist_comm]; exact mem_ball.mp hz_ball
      calc dist (Φ u) (Φ v) ≤ dist (Φ u) p + dist p (Φ v) := dist_triangle _ _ _
        _ < 4 * δ + 4 * δ := add_lt_add h1 h2
        _ = 8 * δ := by ring
    obtain ⟨w, hw_ball, hw_exp⟩ := hnd_q.mem_image_riemannianExp_ball subset_rfl
      (hdist_lt.trans h8δ_lt_r₀)
    have hdist_eq : dist (Φ u) (Φ v) = ‖w‖ := by
      rw [← hw_exp]
      have h := hnd_q.edist_riemannianExp_eq_of_mem_ball subset_rfl hw_ball
      rw [dist_edist, h, toReal_eNorm]
    have hw_norm_le : ‖w‖ ≤ r₁ := (hdist_eq ▸ hdist_lt.trans h8δ_lt_r₁).le
    have hmem_tgt : TotalSpace.mk' (EucN n) (Φ u) w ∈ hloc.localInverse.target :=
      hA_ball (Φ u) hq_W.2.1 w hw_norm_le
    have hlinv : hloc.localInverse (Φ u, Φ v) = TotalSpace.mk' (EucN n) (Φ u) w := by
      have hf : F_exp (TotalSpace.mk' (EucN n) (Φ u) w) = (Φ u, Φ v) := Prod.ext rfl hw_exp
      rw [← hf]
      exact hloc.localInverse_left_inv hmem_tgt
    rw [hD_sq_def]
    dsimp only
    rw [hlinv, hdist_eq]
  have hD_sq_cd : ContDiffOn ℝ ∞ D_sq U_pair := by
    have hmap_src : MapsTo (fun z : EucN n × EucN n ↦ (Φ z.1, Φ z.2)) U_pair
        hloc.localInverse.source := by
      intro ⟨u, v⟩ ⟨hu, hv⟩
      have hq_ball : Φ u ∈ ball p (4 * δ) := hΦ_image (4 * δ) (by positivity) le_rfl ▸ ⟨u, hu, rfl⟩
      have hz_ball : Φ v ∈ ball p (4 * δ) := hΦ_image (4 * δ) (by positivity) le_rfl ▸ ⟨v, hv, rfl⟩
      have hq_W := hball_W (ball_subset_ball h4δ_lt_ρ.le hq_ball)
      have hz_W := hball_W (ball_subset_ball h4δ_lt_ρ.le hz_ball)
      exact hWs_prod ⟨hq_W.2.2.1, hz_W.2.2.2⟩
    have hpair_cmd : ContMDiffOn 𝓘(ℝ, EucN n × EucN n) ((𝓡 n).prod (𝓡 n)) ∞
        (fun z : EucN n × EucN n ↦ (Φ z.1, Φ z.2)) U_pair :=
      ((hΦ_cmd.comp contDiff_fst.contMDiff).prodMk
        (hΦ_cmd.comp contDiff_snd.contMDiff)).contMDiffOn
    have hlinv_cmd : ContMDiffOn 𝓘(ℝ, EucN n × EucN n) (𝓡 n).tangent ∞
        (fun z : EucN n × EucN n ↦ hloc.localInverse (Φ z.1, Φ z.2)) U_pair :=
      hloc.localInverse.contMDiffOn_toFun.comp hpair_cmd hmap_src
    have hnsq_cmd : ContMDiffOn 𝓘(ℝ, EucN n × EucN n) 𝓘(ℝ) ∞
        (fun z : EucN n × EucN n ↦ ‖(hloc.localInverse (Φ z.1, Φ z.2)).2‖ ^ 2 / 2) U_pair := by
      have hin := ContMDiffOn.inner_bundle (IB := 𝓡 n) (F := EucN n)
        (E := fun x : M ↦ TangentSpace (𝓡 n) x)
        (b := fun z : EucN n × EucN n ↦ (hloc.localInverse (Φ z.1, Φ z.2)).proj)
        hlinv_cmd hlinv_cmd
      exact (hin.congr fun z _ ↦ (real_inner_self_eq_norm_sq _).symm).div_const 2
    exact (contMDiffOn_iff_contDiffOn.mp hnsq_cmd).congr hD_sq_eq
  let K₁ : Set (EucN n × EucN n) := closedBall 0 (δ / 2) ×ˢ closedBall 0 (3 * δ)
  have hK₁_compact : IsCompact K₁ := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK₁_sub : K₁ ⊆ U_pair := prod_mono (closedBall_subset_ball (by linarith only [hδ_pos]))
    (closedBall_subset_ball (by linarith only [hδ_pos]))
  have hD_sq_c2_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ D_sq) z‖) U_pair := by
    have h1 := hD_sq_cd.fderiv_of_isOpen hU_pair_open (m := ∞) (by simp)
    exact (h1.continuousOn_fderiv_of_isOpen hU_pair_open (by simp)).norm
  obtain ⟨M₁, hM₁_raw⟩ := hK₁_compact.exists_bound_of_continuousOn (hD_sq_c2_cont.mono hK₁_sub)
  have hM₁_bound : ∀ z ∈ K₁, ‖fderiv ℝ (fderiv ℝ D_sq) z‖ ≤ M₁ := fun z hz ↦ by
    have h := hM₁_raw z hz
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  let U_far : Set (EucN n × EucN n) := U_pair ∩ D_sq ⁻¹' Ioi 0
  have hU_far_open : IsOpen U_far :=
    (hD_sq_cd.continuousOn).isOpen_inter_preimage hU_pair_open isOpen_Ioi
  obtain ⟨D_dist, hD_dist_def⟩ : ∃ D_dist : EucN n × EucN n → ℝ,
      D_dist = fun z ↦ Real.sqrt (2 * D_sq z) := ⟨_, rfl⟩
  have hD_dist_eq : ∀ z, D_dist z = dist (Φ z.1) (Φ z.2) := fun z ↦ by
    rw [hD_dist_def, hD_sq_def]
    dsimp only
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq dist_nonneg]
  have hD_dist_cd : ContDiffOn ℝ ∞ D_dist U_far := by
    rw [hD_dist_def]
    intro z hz
    have hpos : 2 * D_sq z ≠ 0 := (mul_pos two_pos hz.2).ne'
    have h2D : ContDiffAt ℝ ∞ (fun w ↦ 2 * D_sq w) z :=
      contDiffAt_const.mul (hD_sq_cd.contDiffAt (hU_pair_open.mem_nhds hz.1))
    exact ((Real.contDiffAt_sqrt hpos).comp z h2D).contDiffWithinAt
  let K₂ : Set (EucN n × EucN n) := {z ∈ K₁ | δ / 2 ≤ dist (Φ z.1) (Φ z.2)}
  have hK₂_compact : IsCompact K₂ :=
    hK₁_compact.inter_right (isClosed_le continuous_const
      ((hΦ_cmd.continuous.comp continuous_fst).dist (hΦ_cmd.continuous.comp continuous_snd)))
  have hK₂_sub : K₂ ⊆ U_far := fun z ⟨hzK₁, hz_ge⟩ ↦
    ⟨hK₁_sub hzK₁, by
      rw [mem_preimage, mem_Ioi, hD_sq_def]
      dsimp only
      have hpos : 0 < dist (Φ z.1) (Φ z.2) := lt_of_lt_of_le (half_pos hδ_pos) hz_ge
      positivity⟩
  obtain ⟨L_far, hL_far_raw⟩ := hK₂_compact.exists_bound_of_continuousOn
    (((hD_dist_cd.continuousOn_fderiv_of_isOpen hU_far_open (by simp)).norm).mono hK₂_sub)
  have hL_far_bound : ∀ z ∈ K₂, ‖fderiv ℝ D_dist z‖ ≤ L_far := fun z hz ↦ by
    have h := hL_far_raw z hz
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  obtain ⟨M₂, hM₂_raw⟩ := hK₂_compact.exists_bound_of_continuousOn
    ((((hD_dist_cd.fderiv_of_isOpen hU_far_open (m := ∞) (by simp)).continuousOn_fderiv_of_isOpen
      hU_far_open (by simp)).norm).mono hK₂_sub)
  have hM₂_bound : ∀ z ∈ K₂, ‖fderiv ℝ (fderiv ℝ D_dist) z‖ ≤ M₂ := fun z hz ↦ by
    have h := hM₂_raw z hz
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hmid : ∀ x₀ y : M, 2 * δ < dist x₀ y →
      ∃ z_mid : M, dist x₀ z_mid = δ ∧ dist z_mid y = dist x₀ y - δ := by
    intro x₀ y hnear
    obtain ⟨v_min, hv_exp, hv_norm⟩ :=
      TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist (I := 𝓡 n)
        (expDomain_eq_univ_compact x₀) y
    have hv_min : dist x₀ (TauCeti.Manifold.riemannianExp (𝓡 n) M x₀ v_min) = ‖v_min‖ := by
      rw [hv_exp, hv_norm]
    have hd_pos : 0 < dist x₀ y := lt_trans (by positivity) hnear
    let τ : ℝ := δ / dist x₀ y
    have hτ_mem : τ ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hd_pos).mpr (by linarith only [hδ_pos, hnear])⟩
    refine ⟨TauCeti.Manifold.riemannianExp (𝓡 n) M x₀ (τ • v_min), ?_, ?_⟩
    · have h := TauCeti.Manifold.dist_riemannianExp_smul_eq_norm hv_min hτ_mem
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ_pos hd_pos), hv_norm,
        div_mul_cancel₀ _ hd_pos.ne'] at h
      exact h
    · have h := TauCeti.Manifold.dist_riemannianExp_smul_riemannianExp_smul hv_min.ge
        hτ_mem (right_mem_Icc.mpr zero_le_one)
      rw [one_smul, hv_exp, hv_norm, abs_of_nonpos (sub_nonpos.mpr hτ_mem.2), neg_sub,
        sub_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne'] at h
      exact h
  let C_p : ℝ := max M₁ 0 + (max L_far 0) ^ 2 +
    (max (Metric.diam (univ : Set M)) 0 + 1) * max M₂ 0 + 1
  have hCp_pos : 0 < C_p := by dsimp only [C_p]; positivity
  refine ⟨{
    center := p
    δ := δ
    hδ_pos := hδ_pos
    C := C_p
    hC_pos := hCp_pos
    Φ := Φ
    Φ_inv := Φ_inv
    hΦ_cmd := hΦ_cmd
    hΦ_inv_cmd := hΦ_inv_cmd
    hΦ_zero := by simp [hΦ_def, TauCeti.Manifold.riemannianExp_zero]
    hΦ_image := hΦ_image
    hΦ_left_inv := hΦ_left_inv
    hΦ_right_inv := hΦ_right_inv
    hΦ_diffeo := hΦ_diffeo
    semiconcave := fun ψ hψ_bdd ↦ semiconcave_of_c2_bounds p hδ_pos Φ hΦ_cmd.continuous
      hΦ_image hmid D_sq D_dist (fun z ↦ by rw [hD_sq_def]) hD_dist_eq hD_sq_cd hD_dist_cd
      hM₁_bound hL_far_bound hM₂_bound le_rfl ψ hψ_bdd
  }, rfl⟩

/-- Compactness of `M` yields a finite cover by balls `Φ_k '' ball 0 (δ_k / 4)` of
`NormalSemiconcaveChart`s. -/
private theorem exists_finite_normalSemiconcaveChart_cover [Nonempty M] :
    ∃ (K : ℕ) (charts : Fin K → NormalSemiconcaveChart (n := n) M),
      (⋃ k : Fin K, (charts k).Φ '' ball 0 ((charts k).δ / 4)) = univ := by
  choose ch hch_center using exists_normalSemiconcaveChart (n := n) (M := M)
  have hopen : ∀ p : M, IsOpen ((ch p).Φ '' ball 0 ((ch p).δ / 4)) := fun p ↦ by
    rw [(ch p).hΦ_image ((ch p).δ / 4) (by linarith [(ch p).hδ_pos]) (by linarith [(ch p).hδ_pos])]
    exact isOpen_ball
  have hmem : ∀ p : M, p ∈ (ch p).Φ '' ball 0 ((ch p).δ / 4) := fun p ↦ by
    rw [(ch p).hΦ_image ((ch p).δ / 4) (by linarith [(ch p).hδ_pos]) (by linarith [(ch p).hδ_pos]),
      hch_center p]
    exact mem_ball_self (by linarith [(ch p).hδ_pos])
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M ↦ (ch p).Φ '' ball 0 ((ch p).δ / 4)) hopen (fun p _ ↦ mem_iUnion.mpr ⟨p, hmem p⟩)
  let e := s.equivFin
  refine ⟨s.card, fun k ↦ ch (e.symm k).1, eq_univ_of_univ_subset ?_⟩
  refine hs_cov.trans fun x hx ↦ ?_
  obtain ⟨p, hp_s, hxp⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion.mpr ⟨e ⟨p, hp_s⟩, by simpa using hxp⟩

end NormalSemiconcavity

/-! ### 3. McCann Contact, Reversible Injectivity, and Resolvent–Jacobi Differential -/

section McCannAndResolvent

/-- Every `c`-concave Kantorovich potential `φ(x) = ⨅ y, (dist x y ^ 2 / 2 - ψ y)` on compact `M`
is `(diam univ)`-Lipschitz and bounded. -/
private theorem lipschitz_and_bdd_of_cConcave {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {φ ψ : M → ℝ}
    (hfeas : ∀ x y : M, φ x + ψ y ≤ dist x y ^ 2 / 2)
    (hφ_eq : ∀ x : M, φ x = ⨅ y : M, (dist x y ^ 2 / 2 - ψ y)) :
    let D_lip : ℝ≥0 := ⟨max (Metric.diam (univ : Set M)) 0, le_max_right _ _⟩
    LipschitzWith D_lip φ ∧ BddAbove (range φ) := by
  intro D_lip
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hψ_bdd : BddAbove (range ψ) := by
    refine ⟨|φ x₀| + (Metric.diam (univ : Set M)) ^ 2, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hf := hfeas x₀ y
    have hd : dist x₀ y ≤ Metric.diam (univ : Set M) :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x₀) (mem_univ y)
    have hd2 : dist x₀ y ^ 2 ≤ (Metric.diam (univ : Set M)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hd 2
    have hd2_nn : 0 ≤ (Metric.diam (univ : Set M)) ^ 2 := sq_nonneg _
    have hφ_ge : -|φ x₀| ≤ φ x₀ := neg_abs_le _
    linarith
  obtain ⟨B_ψ, hB_ψ⟩ := hψ_bdd
  have hbdd_below : ∀ x : M, BddBelow (range fun y : M ↦ dist x y ^ 2 / 2 - ψ y) := fun x ↦ by
    refine ⟨-B_ψ, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy : ψ y ≤ B_ψ := hB_ψ ⟨y, rfl⟩
    have hd : 0 ≤ dist x y ^ 2 / 2 := by positivity
    linarith
  have hstep : ∀ x₁ x₂ : M, φ x₁ - φ x₂ ≤ (D_lip : ℝ) * dist x₁ x₂ := fun x₁ x₂ ↦ by
    suffices φ x₁ - (D_lip : ℝ) * dist x₁ x₂ ≤ φ x₂ by linarith
    rw [hφ_eq x₂]
    refine le_ciInf fun y ↦ ?_
    have hφ1_le : φ x₁ ≤ dist x₁ y ^ 2 / 2 - ψ y := by
      rw [hφ_eq x₁]
      exact ciInf_le (hbdd_below x₁) y
    have hd1 : dist x₁ y ≤ (D_lip : ℝ) :=
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x₁) (mem_univ y)).trans
        (le_max_left _ _)
    have hd2 : dist x₂ y ≤ (D_lip : ℝ) :=
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x₂) (mem_univ y)).trans
        (le_max_left _ _)
    have htri : dist x₁ y - dist x₂ y ≤ dist x₁ x₂ := by
      linarith [dist_triangle x₁ x₂ y]
    have hdiff_sq : (dist x₁ y ^ 2 / 2 - ψ y) - (dist x₂ y ^ 2 / 2 - ψ y) ≤
        (D_lip : ℝ) * dist x₁ x₂ := by
      have heq : (dist x₁ y ^ 2 / 2 - ψ y) - (dist x₂ y ^ 2 / 2 - ψ y) =
          ((dist x₁ y + dist x₂ y) / 2) * (dist x₁ y - dist x₂ y) := by ring
      rw [heq]
      rcases le_or_gt (dist x₁ y - dist x₂ y) 0 with hnp | hp
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp) (by positivity)
      · calc ((dist x₁ y + dist x₂ y) / 2) * (dist x₁ y - dist x₂ y)
            ≤ (D_lip : ℝ) * (dist x₁ y - dist x₂ y) :=
              mul_le_mul_of_nonneg_right (by linarith) hp.le
          _ ≤ (D_lip : ℝ) * dist x₁ x₂ :=
              mul_le_mul_of_nonneg_left htri D_lip.coe_nonneg
    linarith
  have hlip : LipschitzWith D_lip φ := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [Real.dist_eq, abs_le]
    have h21 := hstep x₂ x₁
    rw [dist_comm] at h21
    exact ⟨by linarith, hstep x₁ x₂⟩
  refine ⟨hlip, ?_⟩
  exact (isCompact_univ.image hlip.continuous).bddAbove.mono (image_univ ▸ Subset.rfl)

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
  [Nonempty M] [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M] [BorelSpace M]

/-- McCann Riemannian exponential transport map `T_t(x) := exp_x (-t • ∇φ(x))`. -/
private def mccannRiemMap (n : ℕ) {M : Type*} [MetricSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (φ : M → ℝ) (t : ℝ) (x : M) : M :=
  TauCeti.Manifold.riemannianExp (𝓡 n) M x (-(t • TauCeti.Manifold.mgradient (𝓡 n) φ x))

omit [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- **McCann First-Order Contact Theorem on Closed Riemannian Manifolds**: at any differentiability
point `x` of `φ`, any dual-contact target `y` (`φ x + ψ y = dist x y ^ 2 / 2`) equals
`exp_x (-∇φ(x))` with `dist x y = ‖∇φ(x)‖`. -/
private theorem mccann_contact_riemannian {φ ψ : M → ℝ}
    (hfeas : ∀ x' y' : M, φ x' + ψ y' ≤ dist x' y' ^ 2 / 2)
    {x y : M} (hdiff : MDifferentiableAt (𝓡 n) 𝓘(ℝ) φ x)
    (hceq : φ x + ψ y = dist x y ^ 2 / 2) :
    y = TauCeti.Manifold.riemannianExp (𝓡 n) M x (-TauCeti.Manifold.mgradient (𝓡 n) φ x) ∧
      dist x y = ‖TauCeti.Manifold.mgradient (𝓡 n) φ x‖ := by
  have : IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  have : IsContMDiffRiemannianBundle (𝓡 n) 1 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  obtain ⟨v₀, hv₀_exp, hv₀_norm⟩ :=
    TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist (I := 𝓡 n)
      (expDomain_eq_univ_compact x) y
  suffices hv_eq : TauCeti.Manifold.mgradient (𝓡 n) φ x = -v₀ by
    rw [hv_eq, neg_neg, norm_neg]
    exact ⟨hv₀_exp.symm, hv₀_norm.symm⟩
  apply ext_inner_right ℝ
  intro w
  let γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v₀
  have hγ0 : γ 0 = x := TauCeti.Manifold.maximalGeodesic_zero x v₀
  have hJ : TauCeti.Manifold.geodesicInterval (𝓡 n) M x v₀ = univ :=
    geodesicInterval_eq_univ_compact x v₀
  have hγ_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ := contMDiff_maximalGeodesic_compact x v₀
  obtain ⟨X_glob, hX_cmd, hX_x⟩ :=
    FiberBundle.exists_contMDiff_section_eq (𝓡 n) (EucN n) ∞ w
  let W : ∀ t, TangentSpace (𝓡 n) (γ t) := fun t ↦ (1 - t) • X_glob (γ t)
  have hW_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (W t)) :=
    (contDiff_const.sub contDiff_id).contMDiff.smul_totalSpace (hX_cmd.comp hγ_cmd)
  have hW0 : W 0 = tangentSpaceCast (𝓡 n) x (γ 0) w := by
    dsimp only [W]
    rw [sub_zero, one_smul]
    revert hX_x
    generalize hγ0_eq : γ 0 = z₀
    rw [hγ0] at hγ0_eq
    subst hγ0_eq
    intro h; exact h
  have hW1 : W 1 = 0 := by simp [W]
  have hmin_v₀ : dist x (TauCeti.Manifold.riemannianExp (𝓡 n) M x v₀) = ‖v₀‖ := by
    rw [hv₀_exp, hv₀_norm]
  obtain ⟨hE0, hub, hdE1, _⟩ := two_piece_broken_energy_bound hmin_v₀
    (t₀ := 1 / 2) ⟨by norm_num, by norm_num⟩ hW_cmd hW_cmd rfl hW1
  set E_tot : ℝ → ℝ := fun s ↦
    TauCeti.Manifold.energy (𝓡 n) (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W s) 0 (1 / 2) +
      TauCeti.Manifold.energy (𝓡 n) (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W s) (1 / 2) 1
  rw [hv₀_exp] at hE0 hub
  let g_gap : ℝ → ℝ := fun s ↦
    E_tot s - (φ (TauCeti.Manifold.riemannianExp (𝓡 n) M (γ 0) (s • W 0)) + ψ y)
  have hg_nonneg : ∀ s : ℝ, 0 ≤ g_gap s := fun s ↦ by
    have hb := hub s
    have hf := hfeas (TauCeti.Manifold.riemannianExp (𝓡 n) M (γ 0) (s • W 0)) y
    dsimp only [g_gap]
    linarith only [hb, hf]
  have hg0 : g_gap (0 : ℝ) = 0 := by
    dsimp only [g_gap]
    rw [zero_smul, TauCeti.Manifold.riemannianExp_zero, hγ0, hE0, hceq, sub_self]
  have hg_min : IsLocalMin g_gap (0 : ℝ) :=
    Eventually.of_forall fun s ↦ by rw [hg0]; exact hg_nonneg s
  have hd_φ : HasDerivAt
      (fun s ↦ φ (TauCeti.Manifold.riemannianExp (𝓡 n) M (γ 0) (s • W 0)))
      ⟪TauCeti.Manifold.mgradient (𝓡 n) φ (γ 0), W 0⟫ (0 : ℝ) := by
    have hdiff0 : MDifferentiableAt (𝓡 n) 𝓘(ℝ) φ (γ 0) := hγ0 ▸ hdiff
    have hraw := TauCeti.Manifold.hasDerivAt_comp_exponentialVariation_zero γ W hdiff0
    refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv
      (TauCeti.Manifold.inner_mgradient (W 0)).symm
    show φ (TauCeti.Manifold.riemannianExp (𝓡 n) M (γ 0) (s • W 0)) =
      φ (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W s 0)
    rw [TauCeti.Manifold.exponentialVariation_apply]
  have hd_gap : HasDerivAt g_gap
      (-⟪W 0, TauCeti.Manifold.curveVelocity (𝓡 n) γ 0⟫ -
        ⟪TauCeti.Manifold.mgradient (𝓡 n) φ (γ 0), W 0⟫) (0 : ℝ) :=
    hdE1.sub ((hd_φ.add (hasDerivAt_const (0 : ℝ) (ψ y))).congr_deriv (add_zero _))
  have hzero := hg_min.hasDerivAt_eq_zero hd_gap
  have hvel0 : TauCeti.Manifold.curveVelocity (𝓡 n) γ 0 =
      tangentSpaceCast (𝓡 n) x (γ 0) v₀ := by
    have h := (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic x v₀).velocity_heq
    rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds
      (TauCeti.Manifold.isOpen_geodesicInterval.mem_nhds
        TauCeti.Manifold.zero_mem_geodesicInterval)] at h
    revert h
    generalize hγ0_eq : γ 0 = z₀
    rw [hγ0] at hγ0_eq
    subst hγ0_eq
    intro h
    exact eq_of_heq h
  have hin1 : ⟪W 0, TauCeti.Manifold.curveVelocity (𝓡 n) γ 0⟫ = ⟪w, v₀⟫ := by
    rw [hW0, hvel0]
    generalize hγ0_eq : γ 0 = z₀
    rw [hγ0] at hγ0_eq
    subst hγ0_eq
    rfl
  have hin2 : ⟪TauCeti.Manifold.mgradient (𝓡 n) φ (γ 0), W 0⟫ =
      ⟪TauCeti.Manifold.mgradient (𝓡 n) φ x, w⟫ := by
    rw [hW0]
    generalize hγ0_eq : γ 0 = z₀
    rw [hγ0] at hγ0_eq
    subst hγ0_eq
    rfl
  rw [hin1, hin2] at hzero
  rw [inner_neg_left, real_inner_comm w v₀]
  linarith

/-- Borel measurability of the Riemannian gradient section of any continuous function on `M`. -/
private theorem measurable_mgradient_of_continuous
    [MeasurableSpace (TangentBundle (𝓡 n) M)] [BorelSpace (TangentBundle (𝓡 n) M)]
    {φ : M → ℝ} (_hφ : Continuous φ) :
    Measurable fun x : M ↦
      TotalSpace.mk' (EucN n) x (TauCeti.Manifold.mgradient (𝓡 n) φ x) := by
  obtain ⟨K, charts, hcov⟩ := exists_finite_normalSemiconcaveChart_cover (n := n) (M := M)
  let U_k : Fin K → Set M := fun k ↦ ball (charts k).center ((charts k).δ / 4)
  have hU_eq : ∀ k : Fin K, (charts k).Φ '' ball 0 ((charts k).δ / 4) = U_k k := fun k ↦
    (charts k).hΦ_image ((charts k).δ / 4) (by linarith [(charts k).hδ_pos])
      (by linarith [(charts k).hδ_pos])
  have hU_open : ∀ k : Fin K, IsOpen (U_k k) := fun _ ↦ isOpen_ball
  -- Express on each open ball `U_k` via `fderiv ℝ (φ ∘ Φ_k)` and `mfderiv Φ_inv_k`:
  have hmeas_on : ∀ k : Fin K,
      Measurable fun x : U_k k ↦
        TotalSpace.mk' (EucN n) x.1 (TauCeti.Manifold.mgradient (𝓡 n) φ x.1) := by
    intro k
    set ch := charts k
    let g_k : EucN n → EucN n →L[ℝ] ℝ := fderiv ℝ (φ ∘ ch.Φ)
    have hg_meas : Measurable g_k := measurable_fderiv ℝ (φ ∘ ch.Φ)
    have hsub_4δ : U_k k ⊆ ball ch.center (4 * ch.δ) :=
      ball_subset_ball (by linarith [ch.hδ_pos])
    let lift_k : U_k k → TangentBundle (𝓡 n) M := fun x ↦
      let α_cov : TangentSpace (𝓡 n) x.1 →L[ℝ] ℝ :=
        (g_k (ch.Φ_inv x.1)).comp (mvfderiv (𝓡 n) ch.Φ_inv x.1)
      TotalSpace.mk' (EucN n) x.1 (Riemannian.Tensor.rieszDual x.1 α_cov)
    -- Show `lift_k x` equals `(x.1, mgradient φ x.1)` for all `x : U_k k`:
    have heq_k : ∀ x : U_k k,
        lift_k x = TotalSpace.mk' (EucN n) x.1 (TauCeti.Manifold.mgradient (𝓡 n) φ x.1) := by
      intro x
      dsimp only [lift_k]
      rw [TauCeti.Manifold.mgradient_def]
      congr 1
      set u := ch.Φ_inv x.1
      have hu_ball : u ∈ ball (0 : EucN n) (4 * ch.δ) := by
        have hx4 : x.1 ∈ ball ch.center (4 * ch.δ) := hsub_4δ x.2
        rw [← ch.hΦ_image (4 * ch.δ) (by linarith [ch.hδ_pos]) le_rfl] at hx4
        obtain ⟨u', hu', hΦu'⟩ := hx4
        dsimp only [u]
        rwa [← hΦu', ch.hΦ_left_inv u' hu']
      have hΦu : ch.Φ u = x.1 := ch.hΦ_right_inv x.1 (hsub_4δ x.2)
      have hinv_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EucN n) ch.Φ_inv x.1 :=
        (ch.hΦ_inv_cmd.contMDiffAt (isOpen_ball.mem_nhds (hsub_4δ x.2))).mdifferentiableAt
          (by simp)
      have hΦ_md : MDifferentiableAt 𝓘(ℝ, EucN n) (𝓡 n) ch.Φ u :=
        (ch.hΦ_cmd u).mdifferentiableAt (by simp)
      by_cases hd_φ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) φ x.1
      · have hd_comp : DifferentiableAt ℝ (φ ∘ ch.Φ) u :=
          mdifferentiableAt_iff_differentiableAt.mp ((hΦu ▸ hd_φ).comp u hΦ_md)
        have hfev : φ =ᶠ[𝓝 x.1] (φ ∘ ch.Φ) ∘ ch.Φ_inv := by
          filter_upwards [isOpen_ball.mem_nhds (hsub_4δ x.2)] with y hy
          simp [ch.hΦ_right_inv y hy]
        have hchain : mvfderiv (𝓡 n) ((φ ∘ ch.Φ) ∘ ch.Φ_inv) x.1 =
            (g_k (ch.Φ_inv x.1)).comp (mvfderiv (𝓡 n) ch.Φ_inv x.1) := by
          ext v
          exact TauCeti.mvfderiv_comp_apply_of_differentiableAt hd_comp hinv_md v
        have hmv_eq : mvfderiv (𝓡 n) φ x.1 = mvfderiv (𝓡 n) ((φ ∘ ch.Φ) ∘ ch.Φ_inv) x.1 := by
          unfold mvfderiv
          exact hfev.mfderiv_eq
        rw [hmv_eq, hchain]
      · have hd_not : ¬ DifferentiableAt ℝ (φ ∘ ch.Φ) u := by
          intro hd_comp
          apply hd_φ
          have hcomp_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ) ((φ ∘ ch.Φ) ∘ ch.Φ_inv) x.1 :=
            (mdifferentiableAt_iff_differentiableAt.mpr hd_comp).comp x.1 hinv_md
          have hfev : ((φ ∘ ch.Φ) ∘ ch.Φ_inv) =ᶠ[𝓝 x.1] φ := by
            filter_upwards [isOpen_ball.mem_nhds (hsub_4δ x.2)] with y hy
            simp [ch.hΦ_right_inv y hy]
          exact hcomp_md.congr_of_eventuallyEq hfev.symm
        have hg0 : g_k u = 0 := fderiv_zero_of_not_differentiableAt hd_not
        have hm0 : mvfderiv (𝓡 n) φ x.1 = 0 := by
          unfold mvfderiv
          exact mfderiv_zero_of_not_mdifferentiableAt hd_φ
        rw [hg0, hm0, ContinuousLinearMap.zero_comp]
    -- Measurability of `lift_k` via smooth coordinate-gradient expansion on `ball center (4 * δ)`:
    let M_open : Set M := ball ch.center (4 * ch.δ)
    let b_euc := EuclideanSpace.basisFun (Fin n) ℝ
    let coord_i : Fin n → M → ℝ := fun i y ↦ (ch.Φ_inv y) i
    have : IsManifold (𝓡 n) ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    have hVi_cmd : ∀ i : Fin n, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
        (fun y ↦ TotalSpace.mk' (EucN n) y (TauCeti.Manifold.mgradient (𝓡 n) (coord_i i) y))
        M_open := fun i y hy ↦ by
      have hci : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (coord_i i) y :=
        (EuclideanSpace.proj i).contDiff.contMDiff.contMDiffAt.comp y
          (ch.hΦ_inv_cmd.contMDiffAt (isOpen_ball.mem_nhds hy))
      exact (TauCeti.Manifold.contMDiffAt_mgradient (n := (∞ : ℕ∞ω))
        (hci.of_le (by simp))).contMDiffWithinAt
    have hfst_prod : ContMDiff ((𝓡 n).prod 𝓘(ℝ, EucN n →L[ℝ] ℝ)) (𝓡 n) ∞
        (Prod.fst : M × (EucN n →L[ℝ] ℝ) → M) := contMDiff_fst
    have hsnd_prod : ContMDiff ((𝓡 n).prod 𝓘(ℝ, EucN n →L[ℝ] ℝ)) 𝓘(ℝ, EucN n →L[ℝ] ℝ) ∞
        (Prod.snd : M × (EucN n →L[ℝ] ℝ) → (EucN n →L[ℝ] ℝ)) := contMDiff_snd
    have hsum_cmd : ∀ s : Finset (Fin n),
        ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, EucN n →L[ℝ] ℝ)) (𝓡 n).tangent ∞
          (fun q : M × (EucN n →L[ℝ] ℝ) ↦ TotalSpace.mk' (EucN n) q.1
            (∑ i ∈ s, (q.2 (b_euc i)) • TauCeti.Manifold.mgradient (𝓡 n) (coord_i i) q.1))
          (M_open ×ˢ univ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact (((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 n))).comp
          hfst_prod).contMDiffOn).congr fun q _ ↦ by simp; rfl
      | @insert a s ha ih =>
        have hterm : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, EucN n →L[ℝ] ℝ)) (𝓡 n).tangent ∞
            (fun q : M × (EucN n →L[ℝ] ℝ) ↦ TotalSpace.mk' (EucN n) q.1
              ((q.2 (b_euc a)) • TauCeti.Manifold.mgradient (𝓡 n) (coord_i a) q.1))
            (M_open ×ˢ univ) := by
          have hcoef : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, EucN n →L[ℝ] ℝ)) 𝓘(ℝ) ∞
              (fun q : M × (EucN n →L[ℝ] ℝ) ↦ q.2 (b_euc a)) (M_open ×ˢ univ) :=
            ((ContinuousLinearMap.apply ℝ ℝ (b_euc a)).contDiff.contMDiff.comp
              hsnd_prod).contMDiffOn
          have hsec : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, EucN n →L[ℝ] ℝ)) (𝓡 n).tangent ∞
              (fun q : M × (EucN n →L[ℝ] ℝ) ↦ TotalSpace.mk' (EucN n) q.1
                (TauCeti.Manifold.mgradient (𝓡 n) (coord_i a) q.1)) (M_open ×ˢ univ) :=
            (hVi_cmd a).comp hfst_prod.contMDiffOn fun _ hq ↦ hq.1
          exact hcoef.smul_totalSpace hsec
        exact (hterm.add_sectionAlong ih).congr fun q _ ↦ by simp [Finset.sum_insert ha]
    let pair_map : U_k k × (EucN n →L[ℝ] ℝ) → TangentBundle (𝓡 n) M := fun p ↦
      TotalSpace.mk' (EucN n) p.1.1
        (∑ i : Fin n, (p.2 (b_euc i)) • TauCeti.Manifold.mgradient (𝓡 n) (coord_i i) p.1.1)
    have hpair_cont : Continuous pair_map :=
      continuousOn_univ.mp ((hsum_cmd Finset.univ).continuousOn.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p _ ↦ ⟨hsub_4δ p.1.2, trivial⟩)
    have hpair_eq : ∀ x : U_k k, pair_map (x, g_k (ch.Φ_inv x.1)) = lift_k x := fun x ↦ by
      dsimp only [pair_map, lift_k]
      congr 1
      apply ext_inner_right ℝ
      intro v
      rw [sum_inner, Riemannian.Tensor.inner_rieszDual, ContinuousLinearMap.comp_apply]
      simp only [real_inner_smul_left, TauCeti.Manifold.inner_mgradient]
      have hinv_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EucN n) ch.Φ_inv x.1 :=
        (ch.hΦ_inv_cmd.contMDiffAt (isOpen_ball.mem_nhds (hsub_4δ x.2))).mdifferentiableAt (by simp)
      have hcoord_mv : ∀ i : Fin n,
          mvfderiv (𝓡 n) (coord_i i) x.1 v = (mvfderiv (𝓡 n) ch.Φ_inv x.1 v) i := fun i ↦ by
        let proj_i : EucN n →L[ℝ] ℝ := EuclideanSpace.proj i
        exact (TauCeti.mvfderiv_comp_apply_of_differentiableAt proj_i.differentiableAt hinv_md v)
          |>.trans (by rw [proj_i.fderiv]; rfl)
      simp_rw [hcoord_mv]
      set w := mvfderiv (𝓡 n) ch.Φ_inv x.1 v
      have hw_sum : w = ∑ i : Fin n, w i • b_euc i := by
        ext j
        simp [b_euc, EuclideanSpace.basisFun_apply, Pi.single_apply]
      conv_rhs => rw [hw_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
    have hinv_cont : Continuous fun x : U_k k ↦ ch.Φ_inv x.1 :=
      ch.hΦ_inv_cmd.continuousOn.comp_continuous continuous_subtype_val fun x ↦ hsub_4δ x.2
    have hlift_meas : Measurable lift_k := by
      have hm : Measurable fun x : U_k k ↦ pair_map (x, g_k (ch.Φ_inv x.1)) :=
        hpair_cont.measurable.comp (measurable_id.prodMk (hg_meas.comp hinv_cont.measurable))
      rwa [funext hpair_eq] at hm
    rwa [funext heq_k] at hlift_meas
  -- Glue measurability across the finite open cover `U_k`:
  let F_grad : M → TangentBundle (𝓡 n) M := fun x ↦
    TotalSpace.mk' (EucN n) x (TauCeti.Manifold.mgradient (𝓡 n) φ x)
  have hU_cov : (⋃ k : Fin K, U_k k) = univ := by
    simpa only [hU_eq] using hcov
  intro A hA
  have hpre : F_grad ⁻¹' A =
      ⋃ k : Fin K, Subtype.val '' ((fun x : U_k k ↦ F_grad x.1) ⁻¹' A) := by
    ext x
    constructor
    · intro hx
      have hx_univ : x ∈ ⋃ k : Fin K, U_k k := hU_cov.symm ▸ mem_univ x
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hx_univ
      exact mem_iUnion.mpr ⟨k, ⟨x, hxk⟩, hx, rfl⟩
    · intro hx
      obtain ⟨k, ⟨y, hyA, rfl⟩⟩ := mem_iUnion.mp hx
      exact hyA
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (MeasurableEmbedding.subtype_coe (hU_open k).measurableSet).measurableSet_image.mpr
      (hmeas_on k hA)

omit [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem contMDiff_riemannianExp_tangentBundle_compact :
    ContMDiff (𝓡 n).tangent (𝓡 n) ∞
      (fun z : TangentBundle (𝓡 n) M ↦ TauCeti.Manifold.riemannianExp (𝓡 n) M z.proj z.2) := by
  have hdom : {z : TangentBundle (𝓡 n) M |
      z.2 ∈ TauCeti.Manifold.expDomain (𝓡 n) M z.proj} = univ := by
    ext z
    simp [expDomain_eq_univ_compact]
  exact contMDiffOn_univ.mp (hdom ▸ TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle)

private theorem measurable_mccannRiemMap {φ : M → ℝ} (hφ : Continuous φ) (t : ℝ) :
    Measurable (mccannRiemMap n φ t) := by
  let _ : MeasurableSpace (TangentBundle (𝓡 n) M) := borel _
  have _ : BorelSpace (TangentBundle (𝓡 n) M) := ⟨rfl⟩
  have hsmul : ContMDiff (𝓡 n).tangent (𝓡 n).tangent ∞
      (fun z : TangentBundle (𝓡 n) M ↦ TotalSpace.mk' (EucN n) z.proj ((-t) • z.2)) :=
    contMDiff_const.smul_totalSpace contMDiff_id
  have hexp_meas : Measurable
      (fun z : TangentBundle (𝓡 n) M ↦
        TauCeti.Manifold.riemannianExp (𝓡 n) M z.proj ((-t) • z.2)) :=
    (contMDiff_riemannianExp_tangentBundle_compact.comp hsmul).continuous.measurable
  have hfn : mccannRiemMap n φ t =
      (fun z : TangentBundle (𝓡 n) M ↦
        TauCeti.Manifold.riemannianExp (𝓡 n) M z.proj ((-t) • z.2)) ∘
      (fun x : M ↦ TotalSpace.mk' (EucN n) x (TauCeti.Manifold.mgradient (𝓡 n) φ x)) :=
    funext fun x ↦ by simp [mccannRiemMap, neg_smul]
  rw [hfn]
  exact hexp_meas.comp (measurable_mgradient_of_continuous hφ)

omit [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- **Reversible Injectivity of McCann Interpolants `T_t` (`t ∈ (0, 1]`)**:
on the dual-reversible differentiability locus `S_inv`, `mccannRiemMap n φ t` is injective for
every `t ∈ (0, 1]`. -/
private theorem mccann_injOn_riemannian {φ ψ : M → ℝ}
    (hfeas : ∀ x y : M, φ x + ψ y ≤ dist x y ^ 2 / 2)
    {S_inv : Set M}
    (hS_φ : ∀ x ∈ S_inv, MDifferentiableAt (𝓡 n) 𝓘(ℝ) φ x)
    (hS_ψ : ∀ x ∈ S_inv, MDifferentiableAt (𝓡 n) 𝓘(ℝ) ψ (mccannRiemMap n φ 1 x))
    (hS_contact : ∀ x ∈ S_inv,
      φ x + ψ (mccannRiemMap n φ 1 x) = dist x (mccannRiemMap n φ 1 x) ^ 2 / 2)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    InjOn (mccannRiemMap n φ t) S_inv := by
  have : IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  have : IsContMDiffRiemannianBundle (𝓡 n) 1 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hfeas_symm : ∀ y x : M, ψ y + φ x ≤ dist y x ^ 2 / 2 := fun y x ↦ by
    rw [dist_comm, add_comm]
    exact hfeas x y
  rcases ht.2.eq_or_lt with rfl | ht1
  · have hleft_inv : ∀ x ∈ S_inv, mccannRiemMap n ψ 1 (mccannRiemMap n φ 1 x) = x := fun x hx ↦ by
      have hceq_symm : ψ (mccannRiemMap n φ 1 x) + φ x =
          dist (mccannRiemMap n φ 1 x) x ^ 2 / 2 := by
        rw [dist_comm, add_comm]
        exact hS_contact x hx
      obtain ⟨hx_eq, _⟩ := mccann_contact_riemannian hfeas_symm (hS_ψ x hx) hceq_symm
      change TauCeti.Manifold.riemannianExp (𝓡 n) M (mccannRiemMap n φ 1 x)
        (-(1 • TauCeti.Manifold.mgradient (𝓡 n) ψ (mccannRiemMap n φ 1 x))) = x
      rw [one_smul]
      exact hx_eq.symm
    intro x₁ hx₁ x₂ hx₂ heq
    calc x₁ = mccannRiemMap n ψ 1 (mccannRiemMap n φ 1 x₁) := (hleft_inv x₁ hx₁).symm
      _ = mccannRiemMap n ψ 1 (mccannRiemMap n φ 1 x₂) := by rw [heq]
      _ = x₂ := hleft_inv x₂ hx₂
  · have ht0 : 0 < t := ht.1
    intro x₁ hx₁ x₂ hx₂ hz_eq
    set v₁ : TangentSpace (𝓡 n) x₁ := -TauCeti.Manifold.mgradient (𝓡 n) φ x₁
    set v₂ : TangentSpace (𝓡 n) x₂ := -TauCeti.Manifold.mgradient (𝓡 n) φ x₂
    set y₁ : M := mccannRiemMap n φ 1 x₁
    set y₂ : M := mccannRiemMap n φ 1 x₂
    have hexp₁ : y₁ = TauCeti.Manifold.riemannianExp (𝓡 n) M x₁ v₁ := by
      dsimp only [y₁, v₁, mccannRiemMap]
      rw [one_smul]
    have hexp₂ : y₂ = TauCeti.Manifold.riemannianExp (𝓡 n) M x₂ v₂ := by
      dsimp only [y₂, v₂, mccannRiemMap]
      rw [one_smul]
    obtain ⟨_, hd₁_grad⟩ := mccann_contact_riemannian hfeas (hS_φ x₁ hx₁) (hS_contact x₁ hx₁)
    obtain ⟨_, hd₂_grad⟩ := mccann_contact_riemannian hfeas (hS_φ x₂ hx₂) (hS_contact x₂ hx₂)
    have hd₁ : dist x₁ (TauCeti.Manifold.riemannianExp (𝓡 n) M x₁ v₁) = ‖v₁‖ := by
      rw [← hexp₁]; dsimp only [y₁, v₁]; rw [hd₁_grad, norm_neg]
    have hd₂ : dist x₂ (TauCeti.Manifold.riemannianExp (𝓡 n) M x₂ v₂) = ‖v₂‖ := by
      rw [← hexp₂]; dsimp only [y₂, v₂]; rw [hd₂_grad, norm_neg]
    set z : M := mccannRiemMap n φ t x₁
    have hz₁ : z = TauCeti.Manifold.riemannianExp (𝓡 n) M x₁ (t • v₁) := by
      dsimp only [z, v₁, mccannRiemMap]
      rw [smul_neg]
    have hz₂ : z = TauCeti.Manifold.riemannianExp (𝓡 n) M x₂ (t • v₂) := by
      rw [show z = mccannRiemMap n φ t x₂ from hz_eq]
      dsimp only [v₂, mccannRiemMap]
      rw [smul_neg]
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
    have hdx₁z : dist x₁ z = t * ‖v₁‖ := by
      rw [hz₁]
      have h := TauCeti.Manifold.dist_riemannianExp_smul_eq_norm hd₁ ht_Icc
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at h
    have hdzy₁ : dist z y₁ = (1 - t) * ‖v₁‖ := by
      rw [hz₁, hexp₁]
      have h := TauCeti.Manifold.dist_riemannianExp_smul_riemannianExp_smul hd₁.ge ht_Icc
        (right_mem_Icc.mpr zero_le_one)
      rwa [one_smul, abs_sub_comm, abs_of_pos (sub_pos.mpr ht1)] at h
    have hdx₂z : dist x₂ z = t * ‖v₂‖ := by
      rw [hz₂]
      have h := TauCeti.Manifold.dist_riemannianExp_smul_eq_norm hd₂ ht_Icc
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at h
    have hdzy₂ : dist z y₂ = (1 - t) * ‖v₂‖ := by
      rw [hz₂, hexp₂]
      have h := TauCeti.Manifold.dist_riemannianExp_smul_riemannianExp_smul hd₂.ge ht_Icc
        (right_mem_Icc.mpr zero_le_one)
      rwa [one_smul, abs_sub_comm, abs_of_pos (sub_pos.mpr ht1)] at h
    have htri₁ : dist x₁ y₂ ≤ t * ‖v₁‖ + (1 - t) * ‖v₂‖ :=
      (dist_triangle x₁ z y₂).trans_eq (by rw [hdx₁z, hdzy₂])
    have htri₂ : dist x₂ y₁ ≤ t * ‖v₂‖ + (1 - t) * ‖v₁‖ :=
      (dist_triangle x₂ z y₁).trans_eq (by rw [hdx₂z, hdzy₁])
    have hsq₁ : dist x₁ y₂ ^ 2 ≤ (t * ‖v₁‖ + (1 - t) * ‖v₂‖) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri₁ 2
    have hsq₂ : dist x₂ y₁ ^ 2 ≤ (t * ‖v₂‖ + (1 - t) * ‖v₁‖) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri₂ 2
    have hcyc : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 ≤ dist x₁ y₂ ^ 2 + dist x₂ y₁ ^ 2 := by
      have hc₁ : φ x₁ + ψ y₁ = dist x₁ y₁ ^ 2 / 2 := hS_contact x₁ hx₁
      have hc₂ : φ x₂ + ψ y₂ = dist x₂ y₂ ^ 2 / 2 := hS_contact x₂ hx₂
      have hf1 := hfeas x₁ y₂
      have hf2 := hfeas x₂ y₁
      have hdy₁ : dist x₁ y₁ = ‖v₁‖ := hexp₁ ▸ hd₁
      have hdy₂ : dist x₂ y₂ = ‖v₂‖ := hexp₂ ▸ hd₂
      rw [hdy₁] at hc₁
      rw [hdy₂] at hc₂
      linarith only [hc₁, hc₂, hf1, hf2]
    have halg : (t * ‖v₁‖ + (1 - t) * ‖v₂‖) ^ 2 + (t * ‖v₂‖ + (1 - t) * ‖v₁‖) ^ 2 =
        ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 - 2 * t * (1 - t) * (‖v₁‖ - ‖v₂‖) ^ 2 := by ring
    have ht_pos : 0 < 2 * t * (1 - t) := by nlinarith
    have hnorm_eq : ‖v₁‖ = ‖v₂‖ := by
      have hdiff_nonpos : 2 * t * (1 - t) * (‖v₁‖ - ‖v₂‖) ^ 2 ≤ 0 := by linarith
      have hsq_le : (‖v₁‖ - ‖v₂‖) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hdiff_nonpos ht_pos
      have hsq_eq : (‖v₁‖ - ‖v₂‖) ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)
    rcases (norm_nonneg v₁).eq_or_lt with hv₁_zero | hv₁_pos
    · have hv₁0 : v₁ = 0 := norm_eq_zero.mp hv₁_zero.symm
      have hv₂0 : v₂ = 0 := norm_eq_zero.mp (hnorm_eq.symm.trans hv₁_zero.symm)
      have hx₁z : z = x₁ := by rw [hz₁, hv₁0, smul_zero, TauCeti.Manifold.riemannianExp_zero]
      have hx₂z : z = x₂ := by rw [hz₂, hv₂0, smul_zero, TauCeti.Manifold.riemannianExp_zero]
      exact hx₁z.symm.trans hx₂z
    · have htri₁_eq : dist x₁ y₂ = t * ‖v₁‖ + (1 - t) * ‖v₂‖ := by
        have halg0 : (t * ‖v₁‖ + (1 - t) * ‖v₂‖) ^ 2 + (t * ‖v₂‖ + (1 - t) * ‖v₁‖) ^ 2 =
            ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by rw [halg, hnorm_eq]; ring
        have hsq₁_eq : dist x₁ y₂ ^ 2 = (t * ‖v₁‖ + (1 - t) * ‖v₂‖) ^ 2 := by linarith
        exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq₁_eq
      -- Restart both geodesics at their common interior point `z = γ₁ t = γ₂ t`:
      let γ₁ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₁ v₁
      let γ₂ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₂ v₂
      have hγ₁_t : γ₁ t = z := by rw [hz₁]; exact (TauCeti.Manifold.riemannianExp_smul x₁ v₁ t).symm
      have hγ₂_t : γ₂ t = z := by rw [hz₂]; exact (TauCeti.Manifold.riemannianExp_smul x₂ v₂ t).symm
      have hJ₁ := geodesicInterval_eq_univ_compact x₁ v₁
      have hJ₂ := geodesicInterval_eq_univ_compact x₂ v₂
      have hgeo₁_Ioo : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 n) γ₁ (Ioo (-2) 2) :=
        (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic x₁ v₁).isGeodesicCurveOn.mono
          (uniqueDiffOn_Ioo _ _) (by simp [hJ₁])
      have hgeo₂_Ioo : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 n) γ₂ (Ioo (-2) 2) :=
        (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic x₂ v₂).isGeodesicCurveOn.mono
          (uniqueDiffOn_Ioo _ _) (by simp [hJ₂])
      have ht_Ioo : t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
      let w₁ : TangentSpace (𝓡 n) (γ₁ t) := TauCeti.Manifold.curveVelocity (𝓡 n) γ₁ t
      let w₂ : TangentSpace (𝓡 n) (γ₂ t) := TauCeti.Manifold.curveVelocity (𝓡 n) γ₂ t
      have hrestart₁ := (hgeo₁_Ioo.isGeodesicCurveOnFrom_comp_add_const ht_Ioo).eqOn_maximalGeodesic
        (⟨by linarith, by linarith⟩ : (-t) ∈ Ioo (-2 - t) (2 - t))
      have hrestart₂ := (hgeo₂_Ioo.isGeodesicCurveOnFrom_comp_add_const ht_Ioo).eqOn_maximalGeodesic
        (⟨by linarith, by linarith⟩ : (1 - t) ∈ Ioo (-2 - t) (2 - t))
      have hexp_w₁ : TauCeti.Manifold.riemannianExp (𝓡 n) M (γ₁ t) ((-t) • w₁) = x₁ := by
        rw [TauCeti.Manifold.riemannianExp_smul, hrestart₁]
        simp [γ₁, TauCeti.Manifold.maximalGeodesic_zero]
      have hexp_w₂ : TauCeti.Manifold.riemannianExp (𝓡 n) M (γ₂ t) ((1 - t) • w₂) = y₂ := by
        rw [TauCeti.Manifold.riemannianExp_smul, hrestart₂]
        simpa [γ₂, sub_add_cancel, hexp₂] using (TauCeti.Manifold.riemannianExp_def x₂ v₂).symm
      have hnw₁ : ‖w₁‖ = ‖v₁‖ :=
        TauCeti.Manifold.norm_curveVelocity_maximalGeodesic (by simp [hJ₁])
      have hnw₂ : ‖w₂‖ = ‖v₂‖ :=
        TauCeti.Manifold.norm_curveVelocity_maximalGeodesic (by simp [hJ₂])
      -- Transport `w₁, w₂` to `TangentSpace (𝓡 n) z`:
      let u₁ : TangentSpace (𝓡 n) z := tangentSpaceCast (𝓡 n) (γ₁ t) z w₁
      let u₂ : TangentSpace (𝓡 n) z := tangentSpaceCast (𝓡 n) (γ₂ t) z w₂
      have hexp_u₁ : ∀ s : ℝ,
          TauCeti.Manifold.riemannianExp (𝓡 n) M z (s • u₁) =
            TauCeti.Manifold.riemannianExp (𝓡 n) M (γ₁ t) (s • w₁) := fun s ↦ by
        dsimp only [u₁]
        generalize h1 : γ₁ t = p₁
        rw [hγ₁_t] at h1
        subst h1
        rfl
      have hexp_u₂ : ∀ s : ℝ,
          TauCeti.Manifold.riemannianExp (𝓡 n) M z (s • u₂) =
            TauCeti.Manifold.riemannianExp (𝓡 n) M (γ₂ t) (s • w₂) := fun s ↦ by
        dsimp only [u₂]
        generalize h2 : γ₂ t = p₂
        rw [hγ₂_t] at h2
        subst h2
        rfl
      have hnu₁ : ‖u₁‖ = ‖v₁‖ := by
        rw [← hnw₁]
        dsimp only [u₁]
        generalize h1 : γ₁ t = p₁
        rw [hγ₁_t] at h1
        subst h1
        rfl
      have hnu₂ : ‖u₂‖ = ‖v₂‖ := by
        rw [← hnw₂]
        dsimp only [u₂]
        generalize h2 : γ₂ t = p₂
        rw [hγ₂_t] at h2
        subst h2
        rfl
      have hray : SameRay ℝ ((-t) • u₁) (-((1 - t) • u₂)) := by
        by_contra hnot
        have hlt := TauCeti.Manifold.dist_riemannianExp_lt_norm_add_norm
          (by simp [expDomain_eq_univ_compact] : (-t) • u₁ ∈ _)
          (by simp [expDomain_eq_univ_compact] : (1 - t) • u₂ ∈ _) hnot
        rw [hexp_u₁ (-t), hexp_w₁, hexp_u₂ (1 - t), hexp_w₂, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (neg_neg_of_pos ht0), neg_neg,
          abs_of_pos (sub_pos.mpr ht1), hnu₁, hnu₂] at hlt
        linarith only [hlt, htri₁_eq]
      have hray_neg : SameRay ℝ (-u₁) (-u₂) := by
        have hrw : SameRay ℝ (t • (-u₁)) ((1 - t) • (-u₂)) := by
          simpa [smul_neg, neg_smul] using hray
        have h1 := hrw.pos_smul_left (inv_pos.mpr ht0)
        rw [inv_smul_smul₀ ht0.ne'] at h1
        have h2 := h1.symm.pos_smul_left (inv_pos.mpr (sub_pos.mpr ht1))
        rw [inv_smul_smul₀ (sub_pos.mpr ht1).ne'] at h2
        exact h2.symm
      have hneg_eq : -u₁ = -u₂ := hray_neg.eq_of_norm_eq (by
        rw [norm_neg, norm_neg, hnu₁, hnu₂, hnorm_eq])
      have hu_eq : u₁ = u₂ := neg_inj.mp hneg_eq
      have hrestart₂_back :=
        (hgeo₂_Ioo.isGeodesicCurveOnFrom_comp_add_const ht_Ioo).eqOn_maximalGeodesic
          (⟨by linarith, by linarith⟩ : (-t) ∈ Ioo (-2 - t) (2 - t))
      have hexp_w₂_back : TauCeti.Manifold.riemannianExp (𝓡 n) M (γ₂ t) ((-t) • w₂) = x₂ := by
        rw [TauCeti.Manifold.riemannianExp_smul, hrestart₂_back]
        simp [γ₂, TauCeti.Manifold.maximalGeodesic_zero]
      calc x₁ = TauCeti.Manifold.riemannianExp (𝓡 n) M z ((-t) • u₁) := by
            rw [hexp_u₁ (-t), hexp_w₁]
        _ = TauCeti.Manifold.riemannianExp (𝓡 n) M z ((-t) • u₂) := by rw [hu_eq]
        _ = x₂ := by rw [hexp_u₂ (-t), hexp_w₂_back]

/-- Subdifferential expansion by inverting the derivative `L` of the proximal resolvent `g`. -/
private theorem subdifferential_expansion_of_resolvent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {g : E → E} {L : E ≃L[ℝ] E} {x y : E}
    (hy : y ∈ TauCeti.subdifferential (innerₗ E) f x)
    (hg : HasFDerivAt g (L : E →L[ℝ] E) (x + y))
    (hgx : ∀ x' y', y' ∈ TauCeti.subdifferential (innerₗ E) f x' → g (x' + y') = x')
    (hcont : ∀ δ > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ TauCeti.subdifferential (innerₗ E) f x', ‖y' - y‖ ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x' in 𝓝 x, ∀ y' ∈ TauCeti.subdifferential (innerₗ E) f x',
      ‖y' - y - ((L.symm : E →L[ℝ] E) - 1) (x' - x)‖ ≤ ε * ‖x' - x‖ := by
  set M_op := ‖(L.symm : E →L[ℝ] E)‖
  set η := min (1 / (2 * (M_op + 1))) (ε / (2 * (M_op + 1) ^ 2))
  have hη : 0 < η := by positivity
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hg.isLittleO.def hη)
  filter_upwards [ball_mem_nhds x (half_pos hρ), hcont (ρ / 2) (half_pos hρ)] with x' hx' hy'
  intro y' hy'm
  set w := x' + y' - (x + y)
  have hw : w = (x' - x) + (y' - y) := by simp only [w]; abel
  have hz : dist (x' + y') (x + y) < ρ := by
    rw [dist_eq_norm, ← add_halves ρ]
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (mem_ball_iff_norm.1 hx')
      (hy' y' hy'm)) |>.trans_eq' (by rw [← hw])
  have hb := hball hz
  rw [hgx x' y' hy'm, hgx x y hy] at hb
  set e := x' - x - L w
  have he : ‖e‖ ≤ η * ‖w‖ := hb
  have hLe : L.symm (x' - x) = w + L.symm e := by
    simp only [e, map_sub, ContinuousLinearEquiv.symm_apply_apply]
    abel
  have hMe : ‖L.symm e‖ ≤ M_op * (η * ‖w‖) :=
    ((L.symm : E →L[ℝ] E).le_opNorm e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have hMη : M_op * η ≤ 1 / 2 := by
    calc M_op * η ≤ M_op * (1 / (2 * (M_op + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg (L.symm : E →L[ℝ] E)]
  have hwle : ‖w‖ ≤ 2 * M_op * ‖x' - x‖ := by
    have h₁ : ‖w‖ ≤ M_op * ‖x' - x‖ + M_op * (η * ‖w‖) := by
      calc ‖w‖ = ‖L.symm (x' - x) - L.symm e‖ := by rw [hLe, add_sub_cancel_right]
        _ ≤ ‖L.symm (x' - x)‖ + ‖L.symm e‖ := norm_sub_le _ _
        _ ≤ M_op * ‖x' - x‖ + M_op * (η * ‖w‖) :=
          add_le_add ((L.symm : E →L[ℝ] E).le_opNorm _) hMe
    nlinarith [norm_nonneg w]
  have hkey : y' - y - ((L.symm : E →L[ℝ] E) - 1) (x' - x) = -L.symm e := by
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearEquiv.coe_coe, hLe,
      ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id', id_eq, hw]
    abel
  rw [hkey, norm_neg]
  calc ‖L.symm e‖ ≤ M_op * (η * ‖w‖) := hMe
    _ ≤ M_op * (η * (2 * M_op * ‖x' - x‖)) := by gcongr
    _ = 2 * M_op ^ 2 * η * ‖x' - x‖ := by ring
    _ ≤ ε * ‖x' - x‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc 2 * M_op ^ 2 * η ≤ 2 * (M_op + 1) ^ 2 * (ε / (2 * (M_op + 1) ^ 2)) := by
            gcongr
            · nlinarith [norm_nonneg (L.symm : E →L[ℝ] E)]
            · exact min_le_right _ _
        _ = ε := by
          have : M_op + 1 ≠ 0 := by positivity
          field_simp

/-- If `f(0) = 0`, `HasDerivAt f 0 0`, `HasDerivAt (deriv f) f'' 0`, and `f(s) ≥ -r(s)` with
`r(s) = o(s^2)`, then `0 ≤ f''`. -/
private theorem nonneg_deriv2_of_ge_neg_isLittleO_sq {f r : ℝ → ℝ} {f'' : ℝ}
    (hf0 : f 0 = 0) (hf1 : HasDerivAt f 0 0) (hf2 : HasDerivAt (deriv f) f'' 0)
    (hr : r =o[𝓝 0] fun s : ℝ ↦ s ^ 2) (hge : ∀ᶠ s : ℝ in 𝓝 0, -r s ≤ f s) :
    0 ≤ f'' := by
  by_contra hneg
  push Not at hneg
  set ε := -f'' / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  -- L'Hôpital or Taylor 2nd order via `deriv f s = f'' * s + o(s)` and MVT:
  have hd_littleO := hf2.isLittleO.def hε
  simp only [hf1.deriv, sub_zero, smul_eq_mul] at hd_littleO
  have hf_diff : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ f s := by
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hd_littleO
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun s hs ↦ ?_⟩
    by_contra hnd
    have hd0 : deriv f s = 0 := deriv_zero_of_not_differentiableAt hnd
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hnd hf1.differentiableAt
    · have hbs := hb hs
      rw [hd0, zero_sub, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul,
        abs_of_neg hneg] at hbs
      have hs_pos : 0 < |s| := abs_pos.mpr hs0
      have hle_eps : -f'' ≤ ε := le_of_mul_le_mul_right (by linarith) hs_pos
      dsimp only [ε] at hle_eps
      linarith
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    (hf_diff.and (hd_littleO.and ((hr.def hε).and hge)))
  set s₀ := δ / 2
  have hs₀_pos : 0 < s₀ := half_pos hδ_pos
  have hs₀_sub : ∀ s ∈ Icc 0 s₀, dist s 0 < δ := fun s hs ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    have hs2 := hs.2
    dsimp only [s₀] at hs2
    linarith
  have hderiv_3 : ∀ s ∈ Icc 0 s₀, deriv f s + 3 * ε * s ≤ 0 := fun s hs ↦ by
    have hb := (hball (hs₀_sub s hs)).2.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at hb
    have hup := (abs_le.mp hb).2
    dsimp only [ε] at hup ⊢
    nlinarith [hs.1]
  have haux_3 : ∀ s ∈ Icc 0 s₀,
      HasDerivAt (fun t ↦ f t + (3 / 2 * ε) * t ^ 2) (deriv f s + 3 * ε * s) s := fun s hs ↦ by
    have h1 := (hball (hs₀_sub s hs)).1.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ (3 / 2 * ε) * t ^ 2) (3 * ε * s) s :=
      ((hasDerivAt_pow 2 s).const_mul (3 / 2 * ε)).congr_deriv (by ring)
    exact h1.add h2
  have hanti_3 : AntitoneOn (fun t ↦ f t + (3 / 2 * ε) * t ^ 2) (Icc 0 s₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s₀)
      (fun t ht ↦ (haux_3 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (haux_3 t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hderiv_3 t (interior_subset ht))
  have hle_3 : f s₀ + (3 / 2 * ε) * s₀ ^ 2 ≤ 0 := by
    have h := hanti_3 ⟨le_rfl, hs₀_pos.le⟩ ⟨hs₀_pos.le, le_rfl⟩ hs₀_pos.le
    simpa [hf0] using h
  have hrs₀ := (hball (hs₀_sub s₀ ⟨hs₀_pos.le, le_rfl⟩)).2.2.1
  have hf_ge := (hball (hs₀_sub s₀ ⟨hs₀_pos.le, le_rfl⟩)).2.2.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq] at hrs₀
  have hrs₀_low : -r s₀ ≥ -ε * s₀ ^ 2 := by linarith [(abs_le.mp hrs₀).2]
  have hs₀_sq_pos : 0 < s₀ ^ 2 := sq_pos_of_pos hs₀_pos
  nlinarith

private theorem posDef_gram_iff_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {v : Fin m → E} :
    (Matrix.gram ℝ v).PosDef ↔ LinearIndependent ℝ v := by
  have hquad : ∀ x : Fin m → ℝ,
      star x ⬝ᵥ (Matrix.gram ℝ v *ᵥ x) = ‖∑ i : Fin m, x i • v i‖ ^ 2 := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.gram_apply, inner_sum,
      real_inner_smul_left, inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  constructor
  · intro hpd
    rw [Fintype.linearIndependent_iff]
    intro x hx
    by_contra hx_ne
    have hx_ne' : x ≠ 0 := fun h0 ↦ hx_ne fun i ↦ congrFun h0 i
    have hpos := hpd.dotProduct_mulVec_pos hx_ne'
    rw [hquad x, hx, norm_zero, sq, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hv
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_gram ℝ v) fun x hx ↦ ?_
    rw [hquad x]
    have hsum_ne : ∑ i : Fin m, x i • v i ≠ 0 := fun h0 ↦
      hx (funext fun i ↦ Fintype.linearIndependent_iff.mp hv x h0 i)
    exact sq_pos_of_pos (norm_pos_iff.mpr hsum_ne)

private theorem det_gram_pos_of_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {v : Fin m → E} (hv : LinearIndependent ℝ v) :
    0 < (Matrix.gram ℝ v).det :=
  (posDef_gram_iff_linearIndependent.mpr hv).det_pos

private theorem hasFDerivAt_const_mul_norm_sq_div_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (u : E) :
    HasFDerivAt (fun w : E ↦ c * ‖w‖ ^ 2 / 2) (c • innerSL ℝ u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : E ↦ c * ‖u + h‖ ^ 2 / 2 - c * ‖u‖ ^ 2 / 2 - (c • innerSL ℝ u) h) =
      fun h : E ↦ (c / 2) * ‖h‖ ^ 2 := funext fun h ↦ by
    rw [norm_add_sq_real, smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [heq]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound |c / 2| (Eventually.of_forall fun h ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖h‖), le_rfl]

private theorem hasFDerivAt_symm_quad_div_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : E →L[ℝ] E} (hA : A.IsSymmetric) (u u' : E) :
    HasFDerivAt (fun w : E ↦ ⟪A (w - u), w - u⟫ / 2) (innerSL ℝ (A (u' - u))) u' := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : E ↦
      ⟪A ((u' + h) - u), (u' + h) - u⟫ / 2 - ⟪A (u' - u), u' - u⟫ / 2 -
        (innerSL ℝ (A (u' - u))) h) = fun h : E ↦ ⟪A h, h⟫ / 2 := funext fun h ↦ by
    have hsplit : (u' + h) - u = (u' - u) + h := by abel
    rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right, innerSL_apply_apply]
    have hsymm : ⟪A h, u' - u⟫ = ⟪A (u' - u), h⟫ :=
      (hA h (u' - u)).trans (real_inner_comm _ _)
    linarith only [hsymm]
  rw [heq]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (‖A‖ / 2) (Eventually.of_forall fun h ↦ ?_)
  simp only [Real.norm_eq_abs, abs_div, Nat.abs_ofNat, abs_of_nonneg (sq_nonneg ‖h‖)]
  have hb : |⟪A h, h⟫| ≤ ‖A‖ * ‖h‖ ^ 2 := by
    calc |⟪A h, h⟫| ≤ ‖A h‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (A.le_opNorm h) (norm_nonneg _)
      _ = ‖A‖ * ‖h‖ ^ 2 := by ring
  linarith only [hb]

omit [CompactSpace M] [Nonempty M] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Smoothness and left-invertibility of `ch.Φ` on `ball 0 (4 * ch.δ)` force `mfderiv ch.Φ u`
to be injective. -/
private theorem injective_mfderiv_Φ (ch : NormalSemiconcaveChart (n := n) M)
    {u : EucN n} (hu : u ∈ ball 0 (4 * ch.δ)) :
    Function.Injective (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) ch.Φ u) := by
  have hx_open : ch.Φ u ∈ ball ch.center (4 * ch.δ) := by
    rw [← ch.hΦ_image (4 * ch.δ) (by linarith [ch.hδ_pos]) le_rfl]
    exact ⟨u, hu, rfl⟩
  have hΦ_md : MDifferentiableAt 𝓘(ℝ, EucN n) (𝓡 n) ch.Φ u :=
    (ch.hΦ_cmd u).mdifferentiableAt (by simp)
  have hinv_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EucN n) ch.Φ_inv (ch.Φ u) :=
    (ch.hΦ_inv_cmd.contMDiffAt (isOpen_ball.mem_nhds hx_open)).mdifferentiableAt (by simp)
  have hev : (ch.Φ_inv ∘ ch.Φ) =ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_ball.mem_nhds hu] with w hw
    exact ch.hΦ_left_inv w hw
  have hcomp : (mfderiv (𝓡 n) 𝓘(ℝ, EucN n) ch.Φ_inv (ch.Φ u)).comp
      (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) ch.Φ u) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EucN n) u) :=
    ((hinv_md.hasMFDerivAt.comp u hΦ_md.hasMFDerivAt).mfderiv).symm.trans
      (hev.mfderiv_eq.trans mfderiv_id)
  exact Function.LeftInverse.injective fun v ↦
    congrArg (fun (T : TangentSpace 𝓘(ℝ, EucN n) u →L[ℝ] TangentSpace 𝓘(ℝ, EucN n) u) ↦
      T v) hcomp

omit [CompactSpace M] [Nonempty M] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M] in
private def chartQuadRay (ch : NormalSemiconcaveChart (n := n) M) (Q_u : M → ℝ) (u : EucN n)
    (L : EucN n ≃L[ℝ] EucN n) (w : EucN n) (q : ℝ) : TangentBundle (𝓡 n) M :=
  TotalSpace.mk' (EucN n) (ch.Φ (u + q • L w))
    (-TauCeti.Manifold.mgradient (𝓡 n) Q_u (ch.Φ (u + q • L w)))

omit [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private def chartQuadGeoVar (ch : NormalSemiconcaveChart (n := n) M) (Q_u : M → ℝ) (u : EucN n)
    (L : EucN n ≃L[ℝ] EucN n) (w : EucN n) (q t : ℝ) : M :=
  TauCeti.Manifold.maximalGeodesic (𝓡 n) M (chartQuadRay ch Q_u u L w q).proj
    (chartQuadRay ch Q_u u L w q).2 t

private theorem inner_tangentSpace_of_heq {k : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EucN k) N] [RiemannianBundle (fun x : N ↦ TangentSpace (𝓡 k) x)]
    {p₁ p₂ : N} (hp : p₁ = p₂)
    {u₁ v₁ : TangentSpace (𝓡 k) p₁} {u₂ v₂ : TangentSpace (𝓡 k) p₂}
    (hu : HEq u₁ u₂) (hv : HEq v₁ v₂) :
    ⟪u₁, v₁⟫ = ⟪u₂, v₂⟫ := by
  subst hp
  cases hu
  cases hv
  rfl

private theorem totalSpace_tangentSpaceCast_variationField_eq {k : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EucN k) N] {F_var : ℝ → ℝ → N} {γ : ℝ → N}
    (h : F_var 0 = γ) (r : ℝ) :
    TotalSpace.mk' (EucN k) (γ r)
      (tangentSpaceCast (𝓡 k) (F_var 0 r) (γ r)
        (TauCeti.Manifold.variationField (𝓡 k) F_var r)) =
    TotalSpace.mk' (EucN k) (F_var 0 r)
      (TauCeti.Manifold.curveVelocity (𝓡 k) (fun b ↦ F_var b r) 0) := by
  subst h
  rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl _), TauCeti.Manifold.variationField_apply]

private theorem isJacobiFieldOn_of_curve_eq {k : ℕ} {N : Type*} [MetricSpace N]
    [ChartedSpace (EucN k) N] [IsManifold (𝓡 k) ∞ N]
    [RiemannianBundle (fun x : N ↦ TangentSpace (𝓡 k) x)]
    [IsContMDiffRiemannianBundle (𝓡 k) ∞ (EucN k) (fun x : N ↦ TangentSpace (𝓡 k) x)]
    [IsRiemannianManifold (𝓡 k) N]
    {γ₁ γ₂ : ℝ → N} (h : γ₁ = γ₂) (V : ∀ t, TangentSpace (𝓡 k) (γ₁ t))
    (hJ : TauCeti.Manifold.IsJacobiFieldOn (𝓡 k) γ₁ V univ) :
    TauCeti.Manifold.IsJacobiFieldOn (𝓡 k) γ₂
      (fun t ↦ tangentSpaceCast (𝓡 k) (γ₁ t) (γ₂ t) (V t)) univ := by
  subst h
  have hcast : (fun t ↦ tangentSpaceCast (𝓡 k) (γ₁ t) (γ₁ t) (V t)) = V :=
    funext fun t ↦ eq_of_heq (TauCeti.heq_tangentSpaceCast rfl _)
  rwa [hcast]

omit [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private def chartQuadJacobi (ch : NormalSemiconcaveChart (n := n) M) (Q_u : M → ℝ)
    (γ : ℝ → M) (u : EucN n) (L : EucN n ≃L[ℝ] EucN n) (w : EucN n) (t : ℝ) :
    TangentSpace (𝓡 n) (γ t) :=
  tangentSpaceCast (𝓡 n) (chartQuadGeoVar ch Q_u u L w 0 t) (γ t)
    (TauCeti.Manifold.variationField (𝓡 n) (chartQuadGeoVar ch Q_u u L w) t)

omit [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- Jacobi-field family along `t ↦ maximalGeodesic x (-mgradient φ x) t` generated by a local `C^∞`
quadratic model `Q_u` matching `∇φ(x)` at `x = Ψ 0 z = ch.Φ u`. Extracted as an opaque helper so
`whnf` never unfolds chart resolvent definitions. -/
private theorem chart_jacobi_family_of_quadratic_model
    (ch : NormalSemiconcaveChart (n := n) M)
    {φ Q_u : M → ℝ} {Ψ Φ_Qt : ℝ → EucN n → M} {z u : EucN n}
    (L : EucN n ≃L[ℝ] EucN n)
    (hu_4δ : u ∈ ball (0 : EucN n) (4 * ch.δ))
    (hx_eq : Ψ 0 z = ch.Φ u)
    (hQ_u_cmd : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ Q_u (ball ch.center (4 * ch.δ)))
    (hΦ_Qt_cmd : ∀ t : ℝ, ContMDiffOn 𝓘(ℝ, EucN n) (𝓡 n) ∞ (Φ_Qt t) (ball 0 (4 * ch.δ)))
    (hΨ_pt_eq : ∀ t : ℝ, Ψ t z = Φ_Qt t u)
    (hΨ_mfderiv_eq : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t) z
      ((mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Φ_Qt t) u).comp (L : EucN n →L[ℝ] EucN n)))
    (hΦ_Qt_eq_exp : ∀ (t : ℝ), ∀ u' ∈ ball (0 : EucN n) (4 * ch.δ),
      Φ_Qt t u' = TauCeti.Manifold.riemannianExp (𝓡 n) M (ch.Φ u')
        (-(t • TauCeti.Manifold.mgradient (𝓡 n) Q_u (ch.Φ u'))))
    (hgrad_Q_x : TauCeti.Manifold.mgradient (𝓡 n) Q_u (Ψ 0 z) =
      TauCeti.Manifold.mgradient (𝓡 n) φ (Ψ 0 z)) :
    let x := Ψ 0 z
    let v₀ := -TauCeti.Manifold.mgradient (𝓡 n) φ x
    let γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v₀
    let cov := leviCivitaConnection (𝓡 n) M
    ∃ J : EucN n → ∀ t : ℝ, TangentSpace (𝓡 n) (γ t),
      (∀ w : EucN n, TauCeti.Manifold.IsJacobiFieldOn (𝓡 n) γ (J w) univ) ∧
      (∀ w : EucN n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
        (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (J w t))) ∧
      (∀ w : EucN n,
        J w 0 = tangentSpaceCast (𝓡 n) x (γ 0) (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z w) ∧
          alongCurve cov γ (J w) 0 =
            tangentSpaceCast (𝓡 n) x (γ 0)
              (-(cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) x
                (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z w)))) ∧
      (∀ w₁ w₂ : EucN n,
        ⟪alongCurve cov γ (J w₁) 0, J w₂ 0⟫ = ⟪J w₁ 0, alongCurve cov γ (J w₂) 0⟫) ∧
      (∀ (t : ℝ) (w₁ w₂ : EucN n),
        ⟪J w₁ t, J w₂ t⟫ =
          ⟪mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t) z w₁, mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t) z w₂⟫) := by
  intro x v₀ γ cov
  have hx_open : x ∈ ball ch.center (4 * ch.δ) := by
    dsimp only [x]
    rw [hx_eq, ← ch.hΦ_image (4 * ch.δ) (by linarith [ch.hδ_pos]) le_rfl]
    exact ⟨u, hu_4δ, rfl⟩
  have hF_var_0 : ∀ w : EucN n, chartQuadGeoVar ch Q_u u L w 0 = γ := fun w ↦ by
    funext t
    change TauCeti.Manifold.maximalGeodesic (𝓡 n) M (ch.Φ (u + (0 : ℝ) • L w))
      (-TauCeti.Manifold.mgradient (𝓡 n) Q_u (ch.Φ (u + (0 : ℝ) • L w))) t = γ t
    have h0 : ch.Φ (u + (0 : ℝ) • L w) = x := by
      dsimp only [x]
      rw [zero_smul, add_zero, hx_eq]
    revert h0
    generalize ch.Φ (u + (0 : ℝ) • L w) = p₀
    rintro rfl
    dsimp only [γ, v₀, x]
    rw [hgrad_Q_x]
  have hG_cmd : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun y : M ↦ TotalSpace.mk' (EucN n) y (-TauCeti.Manifold.mgradient (𝓡 n) Q_u y))
      (ball ch.center (4 * ch.δ)) := by
    have hpos : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
        (fun y : M ↦ TotalSpace.mk' (EucN n) y (TauCeti.Manifold.mgradient (𝓡 n) Q_u y))
        (ball ch.center (4 * ch.δ)) := fun y hy ↦
      (TauCeti.Manifold.contMDiffAt_mgradient (n := (∞ : ℕ∞ω))
        ((hQ_u_cmd.contMDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp))).contMDiffWithinAt
    exact ((contMDiffOn_const (c := (-1 : ℝ))).smul_totalSpace hpos).congr fun y _ ↦ by
      simp
  have hσ_cmd_nhds : ∀ w : EucN n, ∀ᶠ q : ℝ in 𝓝 0,
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (chartQuadRay ch Q_u u L w) q := fun w ↦ by
    have hc_line : Continuous (fun q : ℝ ↦ u + q • L w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev_ball : ∀ᶠ q : ℝ in 𝓝 0, u + q • L w ∈ ball (0 : EucN n) (4 * ch.δ) :=
      hc_line.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hu_4δ)
    filter_upwards [hev_ball] with q hq
    have hbase_open : ch.Φ (u + q • L w) ∈ ball ch.center (4 * ch.δ) := by
      rw [← ch.hΦ_image (4 * ch.δ) (by linarith [ch.hδ_pos]) le_rfl]
      exact ⟨u + q • L w, hq, rfl⟩
    have hgrad_neg : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
        (fun y : M ↦ TotalSpace.mk' (EucN n) y (-TauCeti.Manifold.mgradient (𝓡 n) Q_u y))
        (ch.Φ (u + q • L w)) :=
      hG_cmd.contMDiffAt (isOpen_ball.mem_nhds hbase_open)
    have hline_cmd : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun r : ℝ ↦ ch.Φ (u + r • L w)) q :=
      (ch.hΦ_cmd _).comp q
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt
    exact hgrad_neg.comp q hline_cmd
  have hJ_jacobi : ∀ w : EucN n,
      TauCeti.Manifold.IsJacobiFieldOn (𝓡 n) γ (chartQuadJacobi ch Q_u γ u L w) univ :=
    fun w ↦ by
      have hσ0_cmd : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent 3 (chartQuadRay ch Q_u u L w) 0 :=
        (hσ_cmd_nhds w).self_of_nhds.of_le (by simp)
      have hjac_raw := TauCeti.Manifold.isJacobiFieldOn_variationField_maximalGeodesic hσ0_cmd
      rw [geodesicInterval_eq_univ_compact] at hjac_raw
      have hjac_raw' : TauCeti.Manifold.IsJacobiFieldOn (𝓡 n)
          (chartQuadGeoVar ch Q_u u L w 0)
          (TauCeti.Manifold.variationField (𝓡 n) (chartQuadGeoVar ch Q_u u L w)) univ :=
        hjac_raw
      exact isJacobiFieldOn_of_curve_eq (hF_var_0 w) _ hjac_raw'
  have hexp_all : ContMDiff ((𝓡 n).tangent.prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞
      (fun q : TangentBundle (𝓡 n) M × ℝ ↦
        TauCeti.Manifold.riemannianExp (𝓡 n) M q.1.proj (q.2 • q.1.2)) :=
    contMDiff_riemannianExp_tangentBundle_compact.comp
      (contMDiff_snd.smul_totalSpace contMDiff_fst)
  have hJ_cmd : ∀ w : EucN n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (chartQuadJacobi ch Q_u γ u L w t)) := fun w t ↦ by
    have hσ0_cmd := (hσ_cmd_nhds w).self_of_nhds
    have hσ_snd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
        (fun p : ℝ × ℝ ↦ chartQuadRay ch Q_u u L w p.2) (t, (0 : ℝ)) :=
      hσ0_cmd.comp (t, (0 : ℝ))
        (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ)).contMDiff.contMDiffAt
    have hfst_cmd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ ↦ p.1) (t, (0 : ℝ)) :=
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ)).contMDiff.contMDiffAt
    have hsurf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
        (fun p : ℝ × ℝ ↦ chartQuadGeoVar ch Q_u u L w p.2 p.1) (t, (0 : ℝ)) :=
      (hexp_all.contMDiffAt.comp (t, (0 : ℝ)) (hσ_snd.prodMk hfst_cmd)).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦
          (TauCeti.Manifold.riemannianExp_smul
            (chartQuadRay ch Q_u u L w p.2).proj (chartQuadRay ch Q_u u L w p.2).2 p.1).symm)
    have hvel := (hsurf.contMDiffAt_curveVelocity_snd
      (f := fun a b ↦ chartQuadGeoVar ch Q_u u L w b a)
      (m := ∞) (by simp)).comp t (contDiff_prodMk_left (n := ∞) (0 : ℝ)).contMDiff.contMDiffAt
    exact hvel.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
      totalSpace_tangentSpaceCast_variationField_eq (k := n) (hF_var_0 w) r)
  have hJ_eq_mfderiv : ∀ (t : ℝ) (w : EucN n),
      HEq (chartQuadJacobi ch Q_u γ u L w t) (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t) z w) := by
    intro t w
    have hc_line : Continuous (fun q : ℝ ↦ u + q • L w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev_ball : ∀ᶠ q : ℝ in 𝓝 0, u + q • L w ∈ ball (0 : EucN n) (4 * ch.δ) :=
      hc_line.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hu_4δ)
    have hFeq : (fun q ↦ chartQuadGeoVar ch Q_u u L w q t) =ᶠ[𝓝 0]
        (fun q ↦ Φ_Qt t (u + q • L w)) := by
      filter_upwards [hev_ball] with q hq
      dsimp only [chartQuadGeoVar, chartQuadRay]
      rw [← TauCeti.Manifold.riemannianExp_smul, hΦ_Qt_eq_exp t (u + q • L w) hq, smul_neg]
    have hline_hd : HasDerivAt (fun q : ℝ ↦ u + q • L w) (L w) 0 :=
      (((hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id' (0 : ℝ)).smul_const (L w))).congr_deriv
        (by rw [one_smul, zero_add]))
    have hu0_eq : u + (0 : ℝ) • L w = u := by rw [zero_smul, add_zero]
    have hΦ_Qt_md0 : MDifferentiableAt 𝓘(ℝ, EucN n) (𝓡 n) (Φ_Qt t) (u + (0 : ℝ) • L w) :=
      hu0_eq.symm ▸ ((hΦ_Qt_cmd t).contMDiffAt (isOpen_ball.mem_nhds hu_4δ)).mdifferentiableAt
        (by simp)
    have hvel_eq : TauCeti.Manifold.curveVelocity (𝓡 n) (fun q ↦ Φ_Qt t (u + q • L w)) 0 =
        tangentSpaceCast (𝓡 n) (Φ_Qt t u) (Φ_Qt t (u + (0 : ℝ) • L w))
          (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Φ_Qt t) u (L w)) := by
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EucN n)) (I'' := 𝓡 n) (0 : ℝ)
        hΦ_Qt_md0 hline_hd.differentiableAt.mdifferentiableAt
      rw [TauCeti.Manifold.curveVelocity_apply]
      have happ := congrArg (fun M_lin ↦ M_lin (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) hcomp
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EucN n) (fun q : ℝ ↦ u + q • L w) 0
          (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = L w := by
        rw [mfderiv_eq_fderiv, hline_hd.hasFDerivAt.fderiv]
        exact one_smul ℝ (L w)
      have happ' : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun q ↦ Φ_Qt t (u + q • L w)) 0
          (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
          mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Φ_Qt t) (u + (0 : ℝ) • L w) (L w) :=
        happ.trans (by rw [ContinuousLinearMap.comp_apply, h1])
      change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun q ↦ Φ_Qt t (u + q • L w)) 0
          (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = _
      rw [happ']
      revert hu0_eq
      generalize u + (0 : ℝ) • L w = u₀
      rintro rfl
      exact (eq_of_heq (TauCeti.heq_tangentSpaceCast rfl _)).symm
    have hvar_eq : HEq (TauCeti.Manifold.variationField (𝓡 n) (chartQuadGeoVar ch Q_u u L w) t)
        (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Φ_Qt t) u (L w)) := by
      rw [TauCeti.Manifold.variationField_apply]
      have hcv_heq :
          HEq (TauCeti.Manifold.curveVelocity (𝓡 n) (fun q ↦ chartQuadGeoVar ch Q_u u L w q t) 0)
            (TauCeti.Manifold.curveVelocity (𝓡 n) (fun q ↦ Φ_Qt t (u + q • L w)) 0) := by
        rw [TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply]
        change HEq (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun q ↦ chartQuadGeoVar ch Q_u u L w q t) 0
            (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun q ↦ Φ_Qt t (u + q • L w)) 0
            (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)))
        rw [Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) hFeq,
          ContinuousLinearMap.comp_apply]
        exact TauCeti.heq_tangentSpaceCast hFeq.eq_of_nhds.symm _
      refine hcv_heq.trans ?_
      rw [hvel_eq]
      exact TauCeti.heq_tangentSpaceCast (by rw [hu0_eq]) _
    have hcast_heq : HEq (chartQuadJacobi ch Q_u γ u L w t)
        (TauCeti.Manifold.variationField (𝓡 n) (chartQuadGeoVar ch Q_u u L w) t) :=
      TauCeti.heq_tangentSpaceCast (congrFun (hF_var_0 w) t) _
    have hmfd_t := congrArg (fun M_lin ↦ M_lin w) (hΨ_mfderiv_eq t).mfderiv
    have hpt_eq : Ψ t z = Φ_Qt t u := hΨ_pt_eq t
    refine (hcast_heq.trans hvar_eq).trans ?_
    revert hmfd_t
    generalize hp_lhs : Ψ t z = p_lhs
    rw [hpt_eq] at hp_lhs
    subst hp_lhs
    intro hmfd_t
    exact hmfd_t.symm.heq
  have hJ_inner_eq : ∀ (t : ℝ) (w₁ w₂ : EucN n),
      ⟪chartQuadJacobi ch Q_u γ u L w₁ t, chartQuadJacobi ch Q_u γ u L w₂ t⟫ =
        ⟪mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t) z w₁, mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t) z w₂⟫ := by
    intro t w₁ w₂
    have hpt : γ t = Ψ t z := by
      rw [← congrFun (hF_var_0 0) t]
      dsimp only [chartQuadGeoVar, chartQuadRay]
      rw [zero_smul, add_zero, ← TauCeti.Manifold.riemannianExp_smul, smul_neg,
        ← hΦ_Qt_eq_exp t u hu_4δ, hΨ_pt_eq t]
    exact inner_tangentSpace_of_heq hpt (hJ_eq_mfderiv t w₁) (hJ_eq_mfderiv t w₂)
  have hγ0_x : γ 0 = x := TauCeti.Manifold.maximalGeodesic_zero x v₀
  have hJ_init : ∀ w : EucN n,
      chartQuadJacobi ch Q_u γ u L w 0 =
        tangentSpaceCast (𝓡 n) x (γ 0) (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z w) ∧
        alongCurve cov γ (chartQuadJacobi ch Q_u γ u L w) 0 =
          tangentSpaceCast (𝓡 n) x (γ 0)
            (-(cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) x
              (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z w))) := by
    intro w
    have h1 : chartQuadJacobi ch Q_u γ u L w 0 = tangentSpaceCast (𝓡 n) x (γ 0)
        (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z w) := by
      apply eq_of_heq
      exact (hJ_eq_mfderiv 0 w).trans (TauCeti.heq_tangentSpaceCast hγ0_x.symm _).symm
    refine ⟨h1, ?_⟩
    have hσ0_cmd2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent 2 (chartQuadRay ch Q_u u L w) 0 :=
      (hσ_cmd_nhds w).self_of_nhds.of_le (by simp)
    have hD0 := TauCeti.Manifold.alongCurveWithin_variationField_maximalGeodesic_zero hσ0_cmd2
    rw [geodesicInterval_eq_univ_compact, alongCurveWithin_univ] at hD0
    have hG_pos_md : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
        (fun y : M ↦ TotalSpace.mk' (EucN n) y (TauCeti.Manifold.mgradient (𝓡 n) Q_u y)) x :=
      (TauCeti.Manifold.contMDiffAt_mgradient (n := (∞ : ℕ∞ω))
        ((hQ_u_cmd.contMDiffAt (isOpen_ball.mem_nhds hx_open)).of_le (by simp))).mdifferentiableAt
        (by simp)
    let c_base : ℝ → M := fun q ↦ ch.Φ (u + q • L w)
    have hc0 : c_base 0 = x := by simp [c_base, x, hx_eq]
    have hc_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) c_base 0 :=
      ((ch.hΦ_cmd _).comp 0
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt)
        |>.mdifferentiableAt (by simp)
    have halong_pos :
        alongCurve cov c_base (fun q ↦ TauCeti.Manifold.mgradient (𝓡 n) Q_u (c_base q)) 0 =
          cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) (c_base 0)
            (TauCeti.Manifold.curveVelocity (𝓡 n) c_base 0) :=
      cov.alongCurve_pullback c_base (TauCeti.Manifold.mgradient (𝓡 n) Q_u)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hc_md) (by rw [hc0]; exact hG_pos_md)
    have halong_comp :
        alongCurve cov c_base (fun q ↦ (-TauCeti.Manifold.mgradient (𝓡 n) Q_u) (c_base q)) 0 =
          -(cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) (c_base 0)
            (TauCeti.Manifold.curveVelocity (𝓡 n) c_base 0)) := by
      have hneg_fn : (fun q ↦ (-TauCeti.Manifold.mgradient (𝓡 n) Q_u) (c_base q)) =
          fun q ↦ (-1 : ℝ) • TauCeti.Manifold.mgradient (𝓡 n) Q_u (c_base q) :=
        funext fun q ↦ by simp
      rw [hneg_fn, alongCurve_const_smul, halong_pos, neg_one_smul]
    have hvel_c : TauCeti.Manifold.curveVelocity (𝓡 n) c_base 0 =
        tangentSpaceCast (𝓡 n) x (c_base 0) (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z w) := by
      have hF0_eq : (fun q ↦ chartQuadGeoVar ch Q_u u L w q 0) = c_base := funext fun q ↦
        TauCeti.Manifold.maximalGeodesic_zero _ _
      have hvar0 := hJ_eq_mfderiv 0 w
      dsimp only [chartQuadJacobi] at hvar0
      have hv0 : HEq (TauCeti.Manifold.curveVelocity (𝓡 n) c_base 0)
          (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z w) := by
        rw [← hF0_eq, ← TauCeti.Manifold.variationField_apply]
        exact (TauCeti.heq_tangentSpaceCast (congrFun (hF_var_0 w) 0) _).symm.trans hvar0
      apply eq_of_heq
      exact hv0.trans (TauCeti.heq_tangentSpaceCast hc0.symm _).symm
    apply eq_of_heq
    refine HEq.trans ?_ (TauCeti.heq_tangentSpaceCast hγ0_x.symm _).symm
    have halong_heq : HEq (alongCurve cov γ (chartQuadJacobi ch Q_u γ u L w) 0)
        (alongCurve cov (chartQuadGeoVar ch Q_u u L w 0)
          (TauCeti.Manifold.variationField (𝓡 n) (chartQuadGeoVar ch Q_u u L w)) 0) :=
      alongCurve_eq_of_curve_eq (hF_var_0 w).symm cov _ _ (fun r ↦ by
        dsimp only [chartQuadJacobi]
        exact TauCeti.heq_tangentSpaceCast (congrFun (hF_var_0 w) r) _) 0
    refine halong_heq.trans ?_
    have hD0' : alongCurve cov (chartQuadGeoVar ch Q_u u L w 0)
        (TauCeti.Manifold.variationField (𝓡 n) (chartQuadGeoVar ch Q_u u L w)) 0 =
        alongCurve cov c_base (fun q ↦ (-TauCeti.Manifold.mgradient (𝓡 n) Q_u) (c_base q)) 0 :=
      hD0
    rw [hD0', halong_comp, hvel_c]
    generalize hcb0 : c_base 0 = p₀
    rw [hc0] at hcb0
    subst hcb0
    rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl _)]
    rfl
  have hwronsk_0 : ∀ w₁ w₂ : EucN n,
      ⟪alongCurve cov γ (chartQuadJacobi ch Q_u γ u L w₁) 0,
        chartQuadJacobi ch Q_u γ u L w₂ 0⟫ =
        ⟪chartQuadJacobi ch Q_u γ u L w₁ 0,
          alongCurve cov γ (chartQuadJacobi ch Q_u γ u L w₂) 0⟫ := by
    intro w₁ w₂
    obtain ⟨hJ1, hD1⟩ := hJ_init w₁
    obtain ⟨hJ2, hD2⟩ := hJ_init w₂
    rw [hJ1, hD1, hJ2, hD2]
    let v₁ : TangentSpace (𝓡 n) x := mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z w₁
    let v₂ : TangentSpace (𝓡 n) x := mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z w₂
    have hQ_at2 : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2 Q_u x :=
      (hQ_u_cmd.contMDiffAt (isOpen_ball.mem_nhds hx_open)).of_le (by simp)
    have hsymm := TauCeti.Manifold.hessian_symm x hQ_at2 v₁ v₂
    rw [TauCeti.Manifold.hessian_def, TauCeti.Manifold.hessian_def] at hsymm
    have h1_in := inner_tangentSpace_of_heq hγ0_x
      (TauCeti.heq_tangentSpaceCast hγ0_x.symm (-(cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) x v₁)))
      (TauCeti.heq_tangentSpaceCast hγ0_x.symm v₂)
    have h2_in := inner_tangentSpace_of_heq hγ0_x
      (TauCeti.heq_tangentSpaceCast hγ0_x.symm v₁)
      (TauCeti.heq_tangentSpaceCast hγ0_x.symm (-(cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) x v₂)))
    rw [h1_in, h2_in, inner_neg_left, inner_neg_right]
    linarith [hsymm,
      real_inner_comm v₁ (cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) x v₂),
      real_inner_comm v₂ (cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) x v₁)]
  exact ⟨chartQuadJacobi ch Q_u γ u L, hJ_jacobi, hJ_cmd, hJ_init, hwronsk_0, hJ_inner_eq⟩

omit [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- Interior Jacobi nondegeneracy on `Ioo 0 1` via corner-smoothed `two_piece_broken_energy_bound`
against a second-order quadratic contact model `Q_u`. Extracted with opaque parameters so `whnf`
never unfolds chart resolvent definitions. -/
private theorem chart_interior_jac_pos_of_quadratic_contact
    {φ Q_u : M → ℝ} {Ψ : ℝ → EucN n → M} {z : EucN n}
    {M_open : Set M} (hM_open : IsOpen M_open) (hx_open : Ψ 0 z ∈ M_open)
    (hφ_mdiff : MDifferentiableAt (𝓡 n) 𝓘(ℝ) φ (Ψ 0 z))
    (hinj_Ψ0 : Function.Injective (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z))
    (hQ_u_cmd : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ Q_u M_open)
    (hQ_x_eq : Q_u (Ψ 0 z) = φ (Ψ 0 z))
    (hgrad_Q_x : TauCeti.Manifold.mgradient (𝓡 n) Q_u (Ψ 0 z) =
      TauCeti.Manifold.mgradient (𝓡 n) φ (Ψ 0 z))
    (hQ_sub_φ_ray : ∀ v_w : TangentSpace (𝓡 n) (Ψ 0 z),
      (fun s : ℝ ↦ Q_u (TauCeti.Manifold.maximalGeodesic (𝓡 n) M (Ψ 0 z) v_w s) -
        φ (TauCeti.Manifold.maximalGeodesic (𝓡 n) M (Ψ 0 z) v_w s)) =o[𝓝 0] fun s : ℝ ↦ s ^ 2)
    (J_fam : EucN n → ∀ t : ℝ, TangentSpace (𝓡 n)
      (TauCeti.Manifold.maximalGeodesic (𝓡 n) M (Ψ 0 z)
        (-TauCeti.Manifold.mgradient (𝓡 n) φ (Ψ 0 z)) t))
    (hJ_jacobi : ∀ w : EucN n, TauCeti.Manifold.IsJacobiFieldOn (𝓡 n)
      (TauCeti.Manifold.maximalGeodesic (𝓡 n) M (Ψ 0 z)
        (-TauCeti.Manifold.mgradient (𝓡 n) φ (Ψ 0 z))) (J_fam w) univ)
    (hJ_cmd : ∀ w : EucN n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n)
        (TauCeti.Manifold.maximalGeodesic (𝓡 n) M (Ψ 0 z)
          (-TauCeti.Manifold.mgradient (𝓡 n) φ (Ψ 0 z)) t) (J_fam w t)))
    (hJ_init : ∀ w : EucN n,
      let x := Ψ 0 z
      let γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x (-TauCeti.Manifold.mgradient (𝓡 n) φ x)
      let cov := leviCivitaConnection (𝓡 n) M
      J_fam w 0 = tangentSpaceCast (𝓡 n) x (γ 0) (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z w) ∧
        alongCurve cov γ (J_fam w) 0 =
          tangentSpaceCast (𝓡 n) x (γ 0)
            (-(cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) x
              (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z w))))
    (hJ_inner_eq : ∀ (t : ℝ) (w₁ w₂ : EucN n),
      ⟪J_fam w₁ t, J_fam w₂ t⟫ =
        ⟪mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t) z w₁, mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t) z w₂⟫)
    {ψ : M → ℝ} (hfeas : ∀ x' y' : M, φ x' + ψ y' ≤ dist x' y' ^ 2 / 2)
    (hceq : φ (Ψ 0 z) + ψ (mccannRiemMap n φ 1 (Ψ 0 z)) =
      dist (Ψ 0 z) (mccannRiemMap n φ 1 (Ψ 0 z)) ^ 2 / 2)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    0 < TauCeti.riemannianJacobian (I := 𝓡 n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Ψ t₀) z := by
  have : IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  have : IsContMDiffRiemannianBundle (𝓡 n) 1 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have : IsContMDiffRiemannianBundle (𝓡 n) 2 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have : IsManifold (𝓡 n) ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let b_onb := EuclideanSpace.basisFun (Fin n) ℝ
  let x := Ψ 0 z
  let v₀ : TangentSpace (𝓡 n) x := -TauCeti.Manifold.mgradient (𝓡 n) φ x
  let γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v₀
  let cov := leviCivitaConnection (𝓡 n) M
  have hγ0_x : γ 0 = x := TauCeti.Manifold.maximalGeodesic_zero x v₀
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, Real.sqrt_pos]
  refine det_gram_pos_of_linearIndependent ?_
  suffices hinj_t₀ : ∀ w : EucN n, J_fam w t₀ = 0 → w = 0 by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hsum_J : J_fam (∑ j ∈ s, c j • b_onb j) t₀ = 0 := by
      let mfd_lin : EucN n →L[ℝ] TangentSpace (𝓡 n) (Ψ t₀ z) :=
        mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t₀) z
      have hn0 : ‖J_fam (∑ j ∈ s, c j • b_onb j) t₀‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hJ_inner_eq]
        change ⟪mfd_lin (∑ j ∈ s, c j • b_onb j), mfd_lin (∑ j ∈ s, c j • b_onb j)⟫ = 0
        rw [map_sum]
        have hsum_mfd : ∑ j ∈ s, mfd_lin (c j • b_onb j) = 0 := by
          dsimp only [mfd_lin]
          exact (Finset.sum_congr rfl fun j _ ↦
            (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t₀) z).map_smul (c j) (b_onb j)).trans hc
        rw [hsum_mfd, inner_zero_left]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)
    exact linearIndependent_iff'.mp b_onb.toBasis.linearIndependent s c (hinj_t₀ _ hsum_J) i hi
  intro w hJwt₀
  by_contra hw_ne
  let v_w : TangentSpace (𝓡 n) x := mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ 0) z w
  have hvw_ne : v_w ≠ 0 := fun hv0 ↦
    hw_ne (hinj_Ψ0 (hv0.trans (map_zero _).symm))
  have hJw0_ne : J_fam w 0 ≠ 0 := by
    rw [(hJ_init w).1]
    generalize hg0 : γ 0 = p₀
    rw [hγ0_x] at hg0
    subst hg0
    simpa [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v_w)] using hvw_ne
  have hDJ_ne : alongCurve cov γ (J_fam w) t₀ ≠ 0 := by
    intro hDJ0
    apply hJw0_ne
    exact (hJ_jacobi w).eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero isPreconnected_univ
      (mem_univ t₀) hJwt₀ (by rwa [alongCurveWithin_univ]) (mem_univ 0)
  let δ_ray : ℝ → M := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v_w
  have hδ0_x : δ_ray 0 = x := TauCeti.Manifold.maximalGeodesic_zero x v_w
  have hδ_exp : ∀ s : ℝ, δ_ray s = TauCeti.Manifold.riemannianExp (𝓡 n) M x (s • v_w) :=
    fun s ↦ (TauCeti.Manifold.riemannianExp_smul x v_w s).symm
  have hφ_sub_Qu : (fun s : ℝ ↦ Q_u (δ_ray s) - φ (δ_ray s)) =o[𝓝 0] fun s : ℝ ↦ s ^ 2 :=
    hQ_sub_φ_ray v_w
  have hQ_ray_derivs :
      HasDerivAt (Q_u ∘ δ_ray) ⟪TauCeti.Manifold.mgradient (𝓡 n) Q_u x, v_w⟫ 0 ∧
        HasDerivAt (deriv (Q_u ∘ δ_ray))
          ⟪cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) x v_w, v_w⟫ 0 := by
    have hδ_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ δ_ray := contMDiff_maximalGeodesic_compact x v_w
    have hev_open : ∀ᶠ s : ℝ in 𝓝 0, δ_ray s ∈ M_open :=
      hδ_cmd.continuous.continuousAt.preimage_mem_nhds
        (hδ0_x.symm ▸ hM_open.mem_nhds hx_open)
    have h1_ev : ∀ᶠ s : ℝ in 𝓝 0,
        HasDerivAt (Q_u ∘ δ_ray)
          ⟪TauCeti.Manifold.mgradient (𝓡 n) Q_u (δ_ray s),
            TauCeti.Manifold.curveVelocity (𝓡 n) δ_ray s⟫ s := by
      filter_upwards [hev_open] with s hs
      have hQ_md := (hQ_u_cmd.contMDiffAt (hM_open.mem_nhds hs)).mdifferentiableAt (by simp)
      have hd := TauCeti.Manifold.hasDerivAt_comp_curve hQ_md
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity ((hδ_cmd s).mdifferentiableAt (by simp)))
      rwa [← TauCeti.Manifold.inner_mgradient] at hd
    have hvel_δ0 : TauCeti.Manifold.curveVelocity (𝓡 n) δ_ray 0 =
        tangentSpaceCast (𝓡 n) x (δ_ray 0) v_w := by
      have hv := (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic x v_w).velocity_heq
      rw [geodesicInterval_eq_univ_compact, TauCeti.Manifold.curveVelocityWithin_univ] at hv
      apply eq_of_heq
      exact hv.trans (TauCeti.heq_tangentSpaceCast hδ0_x.symm v_w).symm
    have hd0 : HasDerivAt (Q_u ∘ δ_ray) ⟪TauCeti.Manifold.mgradient (𝓡 n) Q_u x, v_w⟫ 0 := by
      refine h1_ev.self_of_nhds.congr_deriv ?_
      rw [hvel_δ0]
      generalize hd0_eq : δ_ray 0 = p₀
      rw [hδ0_x] at hd0_eq
      subst hd0_eq
      rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v_w)]
    have hm := isMetricCompatible_leviCivitaConnection (I := 𝓡 n) (M := M)
    have hG_lift : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent 1
        (fun s ↦ TotalSpace.mk' (EucN n) (δ_ray s)
          (TauCeti.Manifold.mgradient (𝓡 n) Q_u (δ_ray s))) 0 := by
      have hQ_d0 : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ Q_u (δ_ray 0) :=
        hδ0_x.symm ▸ hQ_u_cmd.contMDiffAt (hM_open.mem_nhds hx_open)
      have hQ_at := TauCeti.Manifold.contMDiffAt_mgradient (n := (∞ : ℕ∞ω))
        (hQ_d0.of_le (by simp))
      exact (hQ_at.comp 0 (hδ_cmd 0)).of_le (by simp)
    have hδ_geod : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 n) δ_ray univ := by
      have hg := (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic x v_w).isGeodesicCurveOn
      rwa [geodesicInterval_eq_univ_compact] at hg
    have hvel_lift : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
        (fun s ↦ TotalSpace.mk' (EucN n) (δ_ray s)
          (TauCeti.Manifold.curveVelocity (𝓡 n) δ_ray s)) := fun s ↦
      ((contMDiffOn_univ.mp hδ_geod.contMDiffOn_curveVelocityLiftWithin_infty)
        s).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
          rw [TauCeti.Manifold.curveVelocityLiftWithin_univ,
            TauCeti.Manifold.curveVelocityLift_apply])
    have hd_inner := hm.hasDerivWithinAt_inner_alongCurveWithin (s := univ)
      ((hδ_cmd 0).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (TauCeti.Manifold.differentiableWithinAt_sectionCoord δ_ray _
        (hG_lift.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt
        (FiberBundle.mem_baseSet_trivializationAt _ _ _))
      (TauCeti.Manifold.differentiableWithinAt_sectionCoord δ_ray _
        ((hvel_lift 0).mdifferentiableAt (by simp)).mdifferentiableWithinAt
        (FiberBundle.mem_baseSet_trivializationAt _ _ _))
    rw [hasDerivWithinAt_univ, alongCurveWithin_univ, alongCurveWithin_univ] at hd_inner
    have hacc0 : alongCurve cov δ_ray (TauCeti.Manifold.curveVelocity (𝓡 n) δ_ray) 0 = 0 := by
      have hg_univ := hδ_geod.accelerationWithin_eq_zero 0 (mem_univ 0)
      rwa [accelerationWithin_def, TauCeti.Manifold.curveVelocityWithin_univ,
        alongCurveWithin_univ] at hg_univ
    have halong_G : alongCurve cov δ_ray
        (fun s ↦ TauCeti.Manifold.mgradient (𝓡 n) Q_u (δ_ray s)) 0 =
        cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) (δ_ray 0)
          (TauCeti.Manifold.curveVelocity (𝓡 n) δ_ray 0) := by
      have hQ_d0 : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ Q_u (δ_ray 0) :=
        hδ0_x.symm ▸ hQ_u_cmd.contMDiffAt (hM_open.mem_nhds hx_open)
      have hG_md : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
          (fun y ↦ TotalSpace.mk' (EucN n) y (TauCeti.Manifold.mgradient (𝓡 n) Q_u y))
          (δ_ray 0) :=
        (TauCeti.Manifold.contMDiffAt_mgradient (n := (∞ : ℕ∞ω))
          (hQ_d0.of_le (by simp))).mdifferentiableAt (by simp)
      exact cov.alongCurve_pullback δ_ray (TauCeti.Manifold.mgradient (𝓡 n) Q_u)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity ((hδ_cmd 0).mdifferentiableAt (by simp)))
        hG_md
    have hd_inner' : HasDerivAt
        (fun s ↦ ⟪TauCeti.Manifold.mgradient (𝓡 n) Q_u (δ_ray s),
          TauCeti.Manifold.curveVelocity (𝓡 n) δ_ray s⟫)
        ⟪cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) x v_w, v_w⟫ 0 := by
      refine hd_inner.congr_deriv ?_
      rw [hacc0, inner_zero_right, add_zero, halong_G, hvel_δ0]
      generalize hd0_eq : δ_ray 0 = p₀
      rw [hδ0_x] at hd0_eq
      subst hd0_eq
      rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v_w)]
    exact ⟨hd0, hd_inner'.congr_of_eventuallyEq (h1_ev.mono fun s hs ↦ hs.deriv)⟩
  obtain ⟨X_glob, hX_cmd, hX_t₀⟩ :=
    FiberBundle.exists_contMDiff_section_eq (𝓡 n) (EucN n) ∞ (-alongCurve cov γ (J_fam w) t₀)
  have hγ_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ := contMDiff_maximalGeodesic_compact x v₀
  let Y : ∀ t : ℝ, TangentSpace (𝓡 n) (γ t) :=
    fun t ↦ (t * (1 - t) / (t₀ * (1 - t₀))) • X_glob (γ t)
  have hY_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (Y t)) :=
    ((contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const _).contMDiff.smul_totalSpace
      (hX_cmd.comp hγ_cmd)
  have hY0 : Y 0 = 0 := by simp [Y]
  have hY1 : Y 1 = 0 := by simp [Y]
  have hYt₀ : Y t₀ = -alongCurve cov γ (J_fam w) t₀ := by
    dsimp only [Y]
    have hne_den : t₀ * (1 - t₀) ≠ 0 := mul_ne_zero ht₀.1.ne' (sub_pos.mpr ht₀.2).ne'
    rw [div_self hne_den, one_smul, hX_t₀]
  obtain ⟨_, hd_v₀_grad⟩ := mccann_contact_riemannian hfeas hφ_mdiff hceq
  have hγ1_eq : γ 1 = mccannRiemMap n φ 1 x := by
    dsimp only [γ]
    rw [← TauCeti.Manifold.riemannianExp_def]
    simp [v₀, mccannRiemMap]
  have hexp_v₀_eq : TauCeti.Manifold.riemannianExp (𝓡 n) M x v₀ = mccannRiemMap n φ 1 x := by
    simp [v₀, mccannRiemMap]
  have hmin_v₀ : dist x (TauCeti.Manifold.riemannianExp (𝓡 n) M x v₀) = ‖v₀‖ := by
    simpa [v₀, mccannRiemMap, neg_smul] using hd_v₀_grad
  let C_Y : ℝ := TauCeti.Manifold.indexForm (𝓡 n) γ Y Y 0 t₀ +
    TauCeti.Manifold.indexForm (𝓡 n) γ Y Y t₀ 1
  have hη_ineq : ∀ η : ℝ, 0 < η →
      0 ≤ -2 * η * ‖alongCurve cov γ (J_fam w) t₀‖ ^ 2 + η ^ 2 * C_Y := by
    intro η _hη
    let W₁ : ∀ t, TangentSpace (𝓡 n) (γ t) := fun t ↦ J_fam w t + η • Y t
    let W₂ : ∀ t, TangentSpace (𝓡 n) (γ t) := fun t ↦ η • Y t
    have hW₂_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
        (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (W₂ t)) :=
      (contMDiff_const (c := η)).smul_totalSpace hY_cmd
    have hW₁_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
        (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (W₁ t)) :=
      (hJ_cmd w).add_sectionAlong hW₂_cmd
    have hjoin : W₁ t₀ = W₂ t₀ := by simp [W₁, W₂, hJwt₀]
    have hW₂_1 : W₂ 1 = 0 := by simp [W₂, hY1]
    obtain ⟨hE0, hub, hdE1, hdE2⟩ := two_piece_broken_energy_bound hmin_v₀ ht₀
      hW₁_cmd hW₂_cmd hjoin hW₂_1
    set E_tot : ℝ → ℝ := fun s ↦
      TauCeti.Manifold.energy (𝓡 n) (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₁ s) 0 t₀ +
        TauCeti.Manifold.energy (𝓡 n) (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₂ s) t₀ 1
    let f_gap : ℝ → ℝ := fun s ↦ E_tot s - (Q_u (δ_ray s) + ψ (γ 1))
    have hfg0 : f_gap 0 = 0 := by
      dsimp only [f_gap]
      rw [hδ0_x, hE0, hexp_v₀_eq, hγ1_eq, hQ_x_eq, hceq, sub_self]
    have hW₁0 : W₁ 0 = tangentSpaceCast (𝓡 n) x (γ 0) v_w := by
      dsimp only [W₁]
      rw [hY0, smul_zero, add_zero, (hJ_init w).1]
    have hexp_W₁ : ∀ s : ℝ,
        TauCeti.Manifold.riemannianExp (𝓡 n) M (γ 0) (s • W₁ 0) = δ_ray s := fun s ↦ by
      rw [hW₁0, hδ_exp]
      generalize hg0 : γ 0 = p₀
      rw [hγ0_x] at hg0
      subst hg0
      rfl
    have hfg_ge : ∀ s : ℝ, -(Q_u (δ_ray s) - φ (δ_ray s)) ≤ f_gap s := fun s ↦ by
      have hb := hub s
      rw [hexp_W₁ s, hexp_v₀_eq, ← hγ1_eq] at hb
      have hf := hfeas (δ_ray s) (γ 1)
      dsimp only [f_gap]
      linarith
    have hvel_γ0 : TauCeti.Manifold.curveVelocity (𝓡 n) γ 0 =
        tangentSpaceCast (𝓡 n) x (γ 0) v₀ := by
      have hv := (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic x v₀).velocity_heq
      rw [geodesicInterval_eq_univ_compact, TauCeti.Manifold.curveVelocityWithin_univ] at hv
      apply eq_of_heq
      exact hv.trans (TauCeti.heq_tangentSpaceCast hγ0_x.symm v₀).symm
    have hd1_zero : -⟪W₁ 0, TauCeti.Manifold.curveVelocity (𝓡 n) γ 0⟫ -
        ⟪TauCeti.Manifold.mgradient (𝓡 n) Q_u x, v_w⟫ = 0 := by
      rw [hW₁0, hvel_γ0, hgrad_Q_x]
      generalize hg0 : γ 0 = p₀
      rw [hγ0_x] at hg0
      subst hg0
      dsimp only [v₀]
      rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl _),
        eq_of_heq (TauCeti.heq_tangentSpaceCast rfl _),
        inner_neg_right, neg_neg, real_inner_comm, sub_self]
    have hfg1 : HasDerivAt f_gap 0 0 :=
      (hdE1.sub (hQ_ray_derivs.1.add_const _)).congr_deriv hd1_zero
    have hfg2 : HasDerivAt (deriv f_gap)
        ((TauCeti.Manifold.indexForm (𝓡 n) γ W₁ W₁ 0 t₀ +
          TauCeti.Manifold.indexForm (𝓡 n) γ W₂ W₂ t₀ 1) -
          ⟪cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) x v_w, v_w⟫) 0 := by
      have hev_E : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ E_tot s := by
        have h1 := TauCeti.Manifold.eventually_differentiableAt_energy (I := 𝓡 n)
          (a := 0) (b := t₀) (u := 0)
          (F := TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₁)
          (fun t _ ↦ TauCeti.Manifold.contMDiffAt_exponentialVariation_zero γ W₁
            ((hW₁_cmd t).of_le (by simp)))
        have h2 := TauCeti.Manifold.eventually_differentiableAt_energy (I := 𝓡 n)
          (a := t₀) (b := 1) (u := 0)
          (F := TauCeti.Manifold.exponentialVariation (𝓡 n) γ W₂)
          (fun t _ ↦ TauCeti.Manifold.contMDiffAt_exponentialVariation_zero γ W₂
            ((hW₂_cmd t).of_le (by simp)))
        exact (h1.and h2).mono fun s ⟨hs1, hs2⟩ ↦ hs1.add hs2
      have hδ_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ δ_ray :=
        contMDiff_maximalGeodesic_compact x v_w
      have hev_Q : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ (Q_u ∘ δ_ray) s := by
        have hev_open : ∀ᶠ s : ℝ in 𝓝 0, δ_ray s ∈ M_open :=
          hδ_cmd.continuous.continuousAt.preimage_mem_nhds
            (hδ0_x.symm ▸ hM_open.mem_nhds hx_open)
        exact hev_open.mono fun s hs ↦
          (((hQ_u_cmd.contMDiffAt (hM_open.mem_nhds hs)).comp s (hδ_cmd s))
            |>.mdifferentiableAt (by simp)) |> mdifferentiableAt_iff_differentiableAt.mp
      have hderiv_ev : deriv f_gap =ᶠ[𝓝 0] fun s ↦ deriv E_tot s - deriv (Q_u ∘ δ_ray) s := by
        filter_upwards [hev_E, hev_Q] with s hsE hsQ
        exact (hsE.hasDerivAt.sub (hsQ.hasDerivAt.add_const (ψ (γ 1)))).deriv
      exact (hdE2.sub hQ_ray_derivs.2).congr_of_eventuallyEq hderiv_ev
    have hnn := nonneg_deriv2_of_ge_neg_isLittleO_sq hfg0 hfg1 hfg2 hφ_sub_Qu
      (Eventually.of_forall hfg_ge)
    have hI_JJ : TauCeti.Manifold.indexForm (𝓡 n) γ (J_fam w) (J_fam w) 0 t₀ =
        ⟪cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) x v_w, v_w⟫ := by
      have hJ0_eq : J_fam w 0 = tangentSpaceCast (𝓡 n) x (γ 0) v_w := (hJ_init w).1
      have hDJ0_eq : alongCurve cov γ (J_fam w) 0 =
          tangentSpaceCast (𝓡 n) x (γ 0)
            (-(cov (TauCeti.Manifold.mgradient (𝓡 n) Q_u) x v_w)) := (hJ_init w).2
      have hibp := (hJ_jacobi w).indexForm_eq_inner_sub_inner (a := 0) (b := t₀)
        ((hJ_cmd w).contMDiffOn.of_le (by simp)) (subset_univ _)
      rw [alongCurveWithin_univ, alongCurveWithin_univ, hJwt₀, inner_zero_right, zero_sub] at hibp
      change TauCeti.Manifold.indexForm (𝓡 n) γ (J_fam w) (J_fam w) 0 t₀ =
        -⟪alongCurve cov γ (J_fam w) 0, J_fam w 0⟫ at hibp
      rw [hJ0_eq, hDJ0_eq] at hibp
      rw [hibp]
      generalize hg0 : γ 0 = p₀
      rw [hγ0_x] at hg0
      subst hg0
      rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl _),
        eq_of_heq (TauCeti.heq_tangentSpaceCast rfl _), inner_neg_left, neg_neg]
    have hI_JY : TauCeti.Manifold.indexForm (𝓡 n) γ (J_fam w) Y 0 t₀ =
        -‖alongCurve cov γ (J_fam w) t₀‖ ^ 2 := by
      have hibp := (hJ_jacobi w).indexForm_eq_inner_sub_inner (a := 0) (b := t₀)
        (hY_cmd.contMDiffOn.of_le (by simp)) (subset_univ _)
      rw [alongCurveWithin_univ, hY0, inner_zero_right, sub_zero, hYt₀, inner_neg_right,
        real_inner_self_eq_norm_sq] at hibp
      exact hibp
    have hI_W₁ : TauCeti.Manifold.indexForm (𝓡 n) γ W₁ W₁ 0 t₀ =
        TauCeti.Manifold.indexForm (𝓡 n) γ (J_fam w) (J_fam w) 0 t₀ +
          2 * η * TauCeti.Manifold.indexForm (𝓡 n) γ (J_fam w) Y 0 t₀ +
          η ^ 2 * TauCeti.Manifold.indexForm (𝓡 n) γ Y Y 0 t₀ := by
      have hJW_c1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent 1
          (fun r ↦ TotalSpace.mk' (EucN n) (γ r) (J_fam w r)) (uIcc 0 t₀) :=
        (hJ_cmd w).contMDiffOn.of_le (by simp)
      have hηY_c1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent 1
          (fun r ↦ TotalSpace.mk' (EucN n) (γ r) ((η • Y) r)) (uIcc 0 t₀) :=
        hW₂_cmd.contMDiffOn.of_le (by simp)
      have hW₁_c1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent 1
          (fun r ↦ TotalSpace.mk' (EucN n) (γ r) ((J_fam w + η • Y) r)) (uIcc 0 t₀) :=
        hW₁_cmd.contMDiffOn.of_le (by simp)
      change TauCeti.Manifold.indexForm (𝓡 n) γ (J_fam w + η • Y) (J_fam w + η • Y) 0 t₀ = _
      rw [TauCeti.Manifold.indexForm_add_left hJW_c1 hηY_c1 hW₁_c1,
        TauCeti.Manifold.indexForm_add_right hJW_c1 hJW_c1 hηY_c1,
        TauCeti.Manifold.indexForm_add_right hηY_c1 hJW_c1 hηY_c1,
        TauCeti.Manifold.indexForm_comm (V := η • Y) (W := J_fam w),
        TauCeti.Manifold.indexForm_const_smul_right,
        TauCeti.Manifold.indexForm_const_smul_left,
        TauCeti.Manifold.indexForm_const_smul_right]
      ring
    have hI_W₂ : TauCeti.Manifold.indexForm (𝓡 n) γ W₂ W₂ t₀ 1 =
        η ^ 2 * TauCeti.Manifold.indexForm (𝓡 n) γ Y Y t₀ 1 := by
      change TauCeti.Manifold.indexForm (𝓡 n) γ (η • Y) (η • Y) t₀ 1 = _
      rw [TauCeti.Manifold.indexForm_const_smul_left,
        TauCeti.Manifold.indexForm_const_smul_right]
      ring
    rw [hI_W₁, hI_W₂, hI_JJ, hI_JY] at hnn
    dsimp only [C_Y]
    linarith
  set D_sq := ‖alongCurve cov γ (J_fam w) t₀‖ ^ 2
  have hD_pos : 0 < D_sq := sq_pos_of_pos (norm_pos_iff.mpr hDJ_ne)
  set η₀ := D_sq / (|C_Y| + 1)
  have hη₀_pos : 0 < η₀ := by positivity
  have hb := hη_ineq η₀ hη₀_pos
  have hCY_le : η₀ * C_Y ≤ D_sq := by
    calc η₀ * C_Y ≤ η₀ * |C_Y| := mul_le_mul_of_nonneg_left (le_abs_self C_Y) hη₀_pos.le
      _ ≤ η₀ * (|C_Y| + 1) := by linarith
      _ = D_sq := div_mul_cancel₀ _ (by positivity)
  nlinarith

/-- Packaged chart-level proximal resolvent and Jacobi-field parametrization for `φ` on a single
`NormalSemiconcaveChart` `ch`. -/
private structure ChartResolventData (ch : NormalSemiconcaveChart (n := n) M)
    (φ : M → ℝ) where
  Z_good : Set (EucN n)
  U_good : Set (EucN n)
  Ψ : ℝ → EucN n → M
  z_inv : M → EucN n
  hZ_meas : MeasurableSet Z_good
  hU_meas : MeasurableSet U_good
  hU_sub : U_good ⊆ ball 0 (ch.δ / 4)
  hnull_compl : TauCeti.riemannianVolume (𝓡 n) M
    ((ch.Φ '' ball 0 (ch.δ / 4)) \ (ch.Φ '' U_good)) = 0
  hΨ0_cont : Continuous (Ψ 0)
  hΨ0_image : Ψ 0 '' Z_good = ch.Φ '' U_good
  hΨ0_inj : InjOn (Ψ 0) Z_good
  hz_inv_meas : Measurable ((Ψ 0 '' Z_good).domRestrict z_inv)
  hz_inv_left : ∀ z ∈ Z_good, z_inv (Ψ 0 z) = z
  hΨ_eq_mccann : ∀ (t : ℝ), ∀ z ∈ Z_good, Ψ t z = mccannRiemMap n φ t (Ψ 0 z)
  hφ_mdiff : ∀ z ∈ Z_good, MDifferentiableAt (𝓡 n) 𝓘(ℝ) φ (Ψ 0 z)
  hΨ_mdiff : ∀ (t : ℝ), ∀ z ∈ Z_good, MDifferentiableAt 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t) z
  hΨ0_jac_pos : ∀ z ∈ Z_good,
    0 < TauCeti.riemannianJacobian (I := 𝓡 n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Ψ 0) z
  /-- For every `z ∈ Z_good` and `w : EucN n`, `t ↦ mfderiv (Ψ t) z w` is a smooth Jacobi field
  along `t ↦ maximalGeodesic (Ψ 0 z) (-mgradient φ (Ψ 0 z)) t` with symmetric Wronskian, and if
  `Ψ 0 z` has a dual-contact target `y` then `mfderiv (Ψ t) z` is nondegenerate for `t ∈ (0, 1)`. -/
  hjacobi_data : ∀ z ∈ Z_good,
    let x := Ψ 0 z
    let v₀ := -TauCeti.Manifold.mgradient (𝓡 n) φ x
    let γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v₀
    ∃ J : EucN n → ∀ t : ℝ, TangentSpace (𝓡 n) (γ t),
      (∀ w : EucN n, TauCeti.Manifold.IsJacobiFieldOn (𝓡 n) γ (J w) univ) ∧
      (∀ w : EucN n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
        (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (J w t))) ∧
      (∀ w₁ w₂ : EucN n,
        ⟪alongCurve (leviCivitaConnection (𝓡 n) M) γ (J w₁) 0, J w₂ 0⟫ =
          ⟪J w₁ 0, alongCurve (leviCivitaConnection (𝓡 n) M) γ (J w₂) 0⟫) ∧
      (∀ (t : ℝ) (w₁ w₂ : EucN n),
        ⟪J w₁ t, J w₂ t⟫ =
          ⟪mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t) z w₁, mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (Ψ t) z w₂⟫) ∧
      (∀ {ψ : M → ℝ}, (∀ x' y' : M, φ x' + ψ y' ≤ dist x' y' ^ 2 / 2) →
        φ x + ψ (mccannRiemMap n φ 1 x) = dist x (mccannRiemMap n φ 1 x) ^ 2 / 2 →
        ∀ t ∈ Ioo (0 : ℝ) 1,
          0 < TauCeti.riemannianJacobian (I := 𝓡 n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
            (Ψ t) z)

omit [CompactSpace M] [Nonempty M] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M] in
private def chartCoord (ch : NormalSemiconcaveChart (n := n) M) (i : Fin n) (y : M) : ℝ :=
  (ch.Φ_inv y) i

omit [CompactSpace M] [Nonempty M] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M] in
private def chartVecField (ch : NormalSemiconcaveChart (n := n) M) (u' y' : EucN n) :
    TangentSpace (𝓡 n) (ch.Φ u') :=
  ∑ i : Fin n,
    (ch.C * u' i - y' i) • TauCeti.Manifold.mgradient (𝓡 n) (chartCoord ch i) (ch.Φ u')

omit [CompactSpace M] [Nonempty M] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M] in
private def chartExpFlow (ch : NormalSemiconcaveChart (n := n) M)
    (t : ℝ) (p : EucN n × EucN n) : M :=
  TauCeti.Manifold.riemannianExp (𝓡 n) M (ch.Φ p.1) (-(t • chartVecField ch p.1 p.2))

omit [CompactSpace M] [Nonempty M] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M] in
private def chartPsi (ch : NormalSemiconcaveChart (n := n) M) (g : EucN n → EucN n)
    (t : ℝ) (z : EucN n) : M :=
  chartExpFlow ch t (g z, z - g z)

omit [CompactSpace M] [Nonempty M] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M] in
private def chartConvexPotential (ch : NormalSemiconcaveChart (n := n) M) (φ : M → ℝ)
    (u : EucN n) : ℝ :=
  ch.C * ‖u‖ ^ 2 / 2 - φ (ch.Φ u)

omit [CompactSpace M] [Nonempty M] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M] in
private def chartZInv (ch : NormalSemiconcaveChart (n := n) M) (F : EucN n → ℝ)
    (x : M) : EucN n :=
  ch.Φ_inv x + gradient F (ch.Φ_inv x)

omit [CompactSpace M] [Nonempty M] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M] in
private def chartQuadModelFn (ch : NormalSemiconcaveChart (n := n) M)
    (F_u : ℝ) (grad_u u : EucN n) (A_u : EucN n →L[ℝ] EucN n) (u' : EucN n) : ℝ :=
  ch.C * ‖u'‖ ^ 2 / 2 - (F_u + ⟪grad_u, u' - u⟫ + ⟪A_u (u' - u), u' - u⟫ / 2)

omit [CompactSpace M] [Nonempty M] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M] in
private def chartQuadModel (ch : NormalSemiconcaveChart (n := n) M)
    (F_u : ℝ) (grad_u u : EucN n) (A_u : EucN n →L[ℝ] EucN n) (x' : M) : ℝ :=
  chartQuadModelFn ch F_u grad_u u A_u (ch.Φ_inv x')

omit [CompactSpace M] [Nonempty M] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M] in
private def chartQuadFlow (ch : NormalSemiconcaveChart (n := n) M)
    (grad_u u : EucN n) (A_u : EucN n →L[ℝ] EucN n) (t : ℝ) (u' : EucN n) : M :=
  chartExpFlow ch t (u', grad_u + A_u (u' - u))

omit [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem chartPsi_pointwise_props (ch : NormalSemiconcaveChart (n := n) M)
    {φ : M → ℝ} {f_ext : EucN n → EReal} {g : EucN n → EucN n}
    (hf_ext_eq : ∀ u' ∈ ball (0 : EucN n) (ch.δ / 2),
      f_ext u' = (chartConvexPotential ch φ u' : EReal))
    (hf_epi : Convex ℝ {p : EucN n × ℝ | f_ext p.1 ≤ p.2})
    (hf_bot : ∀ u' : EucN n, f_ext u' ≠ ⊥)
    (hgx : ∀ u' y', y' ∈ TauCeti.subdifferential (innerₗ (EucN n)) f_ext u' → g (u' + y') = u')
    (hΞ_cmd : ∀ t : ℝ, ContMDiffOn 𝓘(ℝ, EucN n × EucN n) (𝓡 n) ∞ (chartExpFlow ch t)
      (ball (0 : EucN n) (4 * ch.δ) ×ˢ univ))
    (hV_ch_eq_mgradient : ∀ {h : M → ℝ} {u' y' : EucN n},
      u' ∈ ball (0 : EucN n) (4 * ch.δ) →
      HasFDerivAt (h ∘ ch.Φ) (ch.C • innerSL ℝ u' - innerSL ℝ y') u' →
      MDifferentiableAt (𝓡 n) 𝓘(ℝ) h (ch.Φ u') ∧
        TauCeti.Manifold.mgradient (𝓡 n) h (ch.Φ u') = chartVecField ch u' y')
    {z : EucN n}
    (hu_qtr : g z ∈ ball (0 : EucN n) (ch.δ / 4))
    (hdF : DifferentiableAt ℝ (chartConvexPotential ch φ) (g z))
    (hdz_g : DifferentiableAt ℝ g z)
    (hsurj_g : Function.Surjective (fderiv ℝ g z))
    (hsub_u : gradient (chartConvexPotential ch φ) (g z) ∈
      TauCeti.subdifferential (innerₗ (EucN n)) f_ext (g z))
    (hz_eq : g z + gradient (chartConvexPotential ch φ) (g z) = z)
    (hφ_fderiv_u : HasFDerivAt (φ ∘ ch.Φ)
      (ch.C • innerSL ℝ (g z) - innerSL ℝ (gradient (chartConvexPotential ch φ) (g z))) (g z))
    (hφ_mdiff_z : MDifferentiableAt (𝓡 n) 𝓘(ℝ) φ (chartPsi ch g 0 z)) :
    (∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, EucN n) (𝓡 n) (chartPsi ch g t) z) ∧
    0 < TauCeti.riemannianJacobian (I := 𝓡 n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (chartPsi ch g 0) z ∧
    (let x := chartPsi ch g 0 z
     let v₀ := -TauCeti.Manifold.mgradient (𝓡 n) φ x
     let γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v₀
     ∃ J : EucN n → ∀ t : ℝ, TangentSpace (𝓡 n) (γ t),
       (∀ w : EucN n, TauCeti.Manifold.IsJacobiFieldOn (𝓡 n) γ (J w) univ) ∧
       (∀ w : EucN n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
         (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (J w t))) ∧
       (∀ w₁ w₂ : EucN n,
         ⟪alongCurve (leviCivitaConnection (𝓡 n) M) γ (J w₁) 0, J w₂ 0⟫ =
           ⟪J w₁ 0, alongCurve (leviCivitaConnection (𝓡 n) M) γ (J w₂) 0⟫) ∧
       (∀ (t : ℝ) (w₁ w₂ : EucN n),
         ⟪J w₁ t, J w₂ t⟫ =
           ⟪mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (chartPsi ch g t) z w₁,
             mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (chartPsi ch g t) z w₂⟫) ∧
       (∀ {ψ : M → ℝ}, (∀ x' y' : M, φ x' + ψ y' ≤ dist x' y' ^ 2 / 2) →
         φ x + ψ (mccannRiemMap n φ 1 x) = dist x (mccannRiemMap n φ 1 x) ^ 2 / 2 →
         ∀ t ∈ Ioo (0 : ℝ) 1,
           0 < TauCeti.riemannianJacobian (I := 𝓡 n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
             (chartPsi ch g t) z)) := by
  set F := chartConvexPotential ch φ
  set u := g z
  have hu_half : u ∈ ball (0 : EucN n) (ch.δ / 2) :=
    ball_subset_ball (by linarith [ch.hδ_pos]) hu_qtr
  have hu_4δ : u ∈ ball (0 : EucN n) (4 * ch.δ) :=
    ball_subset_ball (by linarith [ch.hδ_pos]) hu_qtr
  have hzu : z = u + gradient F u := hz_eq.symm
  let L : EucN n ≃L[ℝ] EucN n := ContinuousLinearEquiv.ofBijective (fderiv ℝ g z)
    (LinearMap.ker_eq_bot.2 (LinearMap.injective_iff_surjective.2 hsurj_g))
    (LinearMap.range_eq_top.2 hsurj_g)
  have hL_fd : HasFDerivAt g (L : EucN n →L[ℝ] EucN n) z := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hdz_g.hasFDerivAt
  let A_u : EucN n →L[ℝ] EucN n := (L.symm : EucN n →L[ℝ] EucN n) - 1
  have hdom_u : ∀ᶠ u' in 𝓝 u, f_ext u' ≠ ⊤ := by
    filter_upwards [isOpen_ball.mem_nhds hu_half] with u' hu'
    rw [hf_ext_eq u' hu']
    exact EReal.coe_ne_top _
  have hfeq_u : (fun u' ↦ (f_ext u').toReal) =ᶠ[𝓝 u] F := by
    filter_upwards [isOpen_ball.mem_nhds hu_half] with u' hu'
    rw [hf_ext_eq u' hu']
    simp
  have hd_toReal : HasGradientAt (fun u' ↦ (f_ext u').toReal) (gradient F u) u :=
    (hdF.hasGradientAt).congr_of_eventuallyEq hfeq_u
  have hexp_u : ∀ ε > 0, ∀ᶠ u' in 𝓝 u,
      ∀ y' ∈ TauCeti.subdifferential (innerₗ (EucN n)) f_ext u',
        ‖y' - gradient F u - A_u (u' - u)‖ ≤ ε * ‖u' - u‖ := fun ε hε ↦
    subdifferential_expansion_of_resolvent hsub_u (hzu ▸ hL_fd) hgx
      (fun δ hδ ↦ TauCeti.eventually_forall_mem_subdifferential_norm_sub_le hdom_u hd_toReal hδ)
      hε
  have hne_sub : ∀ᶠ u' in 𝓝 u,
      (TauCeti.subdifferential (innerₗ (EucN n)) f_ext u').Nonempty :=
    TauCeti.eventually_nonempty_subdifferential hf_epi hf_bot hdom_u
  have hAu_pos : A_u.IsPositive :=
    TauCeti.isPositive_of_forall_mem_subdifferential_norm_sub_le hne_sub hexp_u
  have hAu_symm : A_u.IsSymmetric := hAu_pos.isSymmetric
  have hF_taylor :
      (fun u' ↦ F u' - F u - ⟪gradient F u, u' - u⟫ - ⟪A_u (u' - u), u' - u⟫ / 2)
        =o[𝓝 u] fun u' ↦ ‖u' - u‖ ^ 2 := by
    have hT := TauCeti.isLittleO_of_forall_mem_subdifferential_norm_sub_le hne_sub hexp_u
    refine hT.congr' ?_ EventuallyEq.rfl
    filter_upwards [hfeq_u] with u' hu'
    rw [hu', hfeq_u.eq_of_nhds]
  have hq_u_cd : ContDiff ℝ ∞ (chartQuadModelFn ch (F u) (gradient F u) u A_u) := by
    have h1 : ContDiff ℝ ∞ (fun u' : EucN n ↦ ch.C * ‖u'‖ ^ 2 / 2) :=
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const 2)
    have h2 : ContDiff ℝ ∞ (fun u' : EucN n ↦ ⟪gradient F u, u' - u⟫) :=
      contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
    have h3 : ContDiff ℝ ∞ (fun u' : EucN n ↦ ⟪A_u (u' - u), u' - u⟫ / 2) :=
      ((A_u.contDiff.comp (contDiff_id.sub contDiff_const)).inner ℝ
        (contDiff_id.sub contDiff_const)).div_const 2
    exact h1.sub ((contDiff_const.add h2).add h3)
  have hQ_u_cmd : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (chartQuadModel ch (F u) (gradient F u) u A_u)
      (ball ch.center (4 * ch.δ)) :=
    hq_u_cd.contMDiff.comp_contMDiffOn ch.hΦ_inv_cmd
  have hQ_u_fderiv : ∀ u' ∈ ball (0 : EucN n) (4 * ch.δ),
      HasFDerivAt (chartQuadModel ch (F u) (gradient F u) u A_u ∘ ch.Φ)
        (ch.C • innerSL ℝ u' - innerSL ℝ (gradient F u + A_u (u' - u))) u' := by
    intro u' hu'
    have hnorm_fd := hasFDerivAt_const_mul_norm_sq_div_two ch.C u'
    have hd_sub : HasFDerivAt (fun w : EucN n ↦ w - u) (ContinuousLinearMap.id ℝ (EucN n)) u' :=
      (hasFDerivAt_id u').sub_const u
    have hlin_fd : HasFDerivAt (fun w : EucN n ↦ ⟪gradient F u, w - u⟫)
        (innerSL ℝ (gradient F u)) u' :=
      ((innerSL ℝ (gradient F u)).hasFDerivAt.comp u' hd_sub).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    have hquad_fd := hasFDerivAt_symm_quad_div_two hAu_symm u u'
    have hq_fd : HasFDerivAt (chartQuadModelFn ch (F u) (gradient F u) u A_u)
        (ch.C • innerSL ℝ u' - innerSL ℝ (gradient F u + A_u (u' - u))) u' := by
      have hsum := ((hasFDerivAt_const (F u) u').add hlin_fd).add hquad_fd
      refine (hnorm_fd.sub hsum).congr_fderiv ?_
      ext v
      simp only [sub_apply, add_apply, zero_add, innerSL_apply_apply, inner_add_left]
    refine hq_fd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hu'] with w hw
    simp [chartQuadModel, ch.hΦ_left_inv w hw]
  have hmap_z_at : (g z, z - g z) = (u, gradient F u) := by
    dsimp only [u]
    rw [(eq_sub_of_add_eq' hz_eq).symm]
  have hAu_Lw : ∀ w : EucN n, w - L w = A_u (L w) := fun w ↦ by
    simp [A_u, ContinuousLinearEquiv.symm_apply_apply]
  have hmap_z_fd : HasFDerivAt (fun z' : EucN n ↦ (g z', z' - g z'))
      ((L : EucN n →L[ℝ] EucN n).prod (A_u.comp (L : EucN n →L[ℝ] EucN n))) z := by
    have hd2 : HasFDerivAt (fun z' : EucN n ↦ z' - g z')
        (A_u.comp (L : EucN n →L[ℝ] EucN n)) z :=
      ((hasFDerivAt_id z).sub hL_fd).congr_fderiv (by ext w; simp [hAu_Lw w])
    exact hL_fd.prodMk hd2
  have hmap_u_cd : ContDiff ℝ ∞ (fun u' : EucN n ↦ (u', gradient F u + A_u (u' - u))) :=
    contDiff_id.prodMk (contDiff_const.add (A_u.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hmap_u_fd : HasFDerivAt (fun u' : EucN n ↦ (u', gradient F u + A_u (u' - u)))
      ((ContinuousLinearMap.id ℝ (EucN n)).prod A_u) u := by
    have hd2 : HasFDerivAt (fun u' : EucN n ↦ gradient F u + A_u (u' - u)) A_u u := by
      have := (hasFDerivAt_const (gradient F u) u).add
        (A_u.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const u))
      exact this.congr_fderiv (by ext v; simp)
    exact (hasFDerivAt_id u).prodMk hd2
  have hΦ_Qt_cmd : ∀ t : ℝ, ContMDiffOn 𝓘(ℝ, EucN n) (𝓡 n) ∞
      (chartQuadFlow ch (gradient F u) u A_u t) (ball 0 (4 * ch.δ)) := fun t ↦
    (hΞ_cmd t).comp hmap_u_cd.contMDiff.contMDiffOn fun u' hu' ↦ ⟨hu', trivial⟩
  have hΨ_pt_eq : ∀ t : ℝ, chartPsi ch g t z = chartQuadFlow ch (gradient F u) u A_u t u :=
    fun t ↦ by
      dsimp only [chartPsi, chartQuadFlow]
      rw [hmap_z_at]
      simp
  have hΨ_mfderiv_eq : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, EucN n) (𝓡 n) (chartPsi ch g t) z
      ((mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (chartQuadFlow ch (gradient F u) u A_u t) u).comp
        (L : EucN n →L[ℝ] EucN n)) := by
    intro t
    have hp_mem : (u, gradient F u) ∈ ball (0 : EucN n) (4 * ch.δ) ×ˢ (univ : Set (EucN n)) :=
      ⟨hu_4δ, trivial⟩
    have hΞ_at : ContMDiffAt 𝓘(ℝ, EucN n × EucN n) (𝓡 n) ∞ (chartExpFlow ch t) (u, gradient F u) :=
      (hΞ_cmd t).contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hp_mem)
    have h1 : HasMFDerivAt 𝓘(ℝ, EucN n) (𝓡 n) (chartPsi ch g t) z
        ((mfderiv 𝓘(ℝ, EucN n × EucN n) (𝓡 n) (chartExpFlow ch t) (u, gradient F u)).comp
          ((L : EucN n →L[ℝ] EucN n).prod (A_u.comp (L : EucN n →L[ℝ] EucN n)))) := by
      have hΞ_mfd := (hΞ_at.mdifferentiableAt (by simp)).hasMFDerivAt
      rw [← hmap_z_at] at hΞ_mfd
      have hc := hΞ_mfd.comp z hmap_z_fd.hasMFDerivAt
      rw [hmap_z_at] at hc
      exact hc
    have hmap_u_at : (u, gradient F u + A_u (u - u)) = (u, gradient F u) := by simp
    have h2 : mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (chartQuadFlow ch (gradient F u) u A_u t) u =
        (mfderiv 𝓘(ℝ, EucN n × EucN n) (𝓡 n) (chartExpFlow ch t) (u, gradient F u)).comp
          ((ContinuousLinearMap.id ℝ (EucN n)).prod A_u) := by
      have hΞ_mfd := (hΞ_at.mdifferentiableAt (by simp)).hasMFDerivAt
      rw [← hmap_u_at] at hΞ_mfd
      have hc := (hΞ_mfd.comp u hmap_u_fd.hasMFDerivAt).mfderiv
      rw [hmap_u_at] at hc
      exact hc
    exact h1.congr_mfderiv (by rw [h2]; ext w; rfl)
  have hΨ_md : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, EucN n) (𝓡 n) (chartPsi ch g t) z :=
    fun t ↦ (hΨ_mfderiv_eq t).mdifferentiableAt
  have hΦ_Qt0 : chartQuadFlow ch (gradient F u) u A_u 0 = ch.Φ := funext fun u' ↦ by
    dsimp only [chartQuadFlow, chartExpFlow]
    simp [TauCeti.Manifold.riemannianExp_zero]
  have hinj_Ψ0 : Function.Injective (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (chartPsi ch g 0) z) := by
    have hmfd0 : mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (chartPsi ch g 0) z =
        (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) ch.Φ u).comp (L : EucN n →L[ℝ] EucN n) := by
      rw [(hΨ_mfderiv_eq 0).mfderiv, hΦ_Qt0]
      rfl
    rw [hmfd0]
    exact (injective_mfderiv_Φ ch hu_4δ).comp L.injective
  have hΨ0_jac_pos :
      0 < TauCeti.riemannianJacobian (I := 𝓡 n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (chartPsi ch g 0) z := by
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, Real.sqrt_pos]
    exact det_gram_pos_of_linearIndependent
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.map'
        (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (chartPsi ch g 0) z).toLinearMap
        (LinearMap.ker_eq_bot.mpr hinj_Ψ0))
  have hx_eq : chartPsi ch g 0 z = ch.Φ u := by
    dsimp only [chartPsi, chartExpFlow, u]
    simp [TauCeti.Manifold.riemannianExp_zero]
  have hx_open : chartPsi ch g 0 z ∈ ball ch.center (4 * ch.δ) := by
    rw [hx_eq, ← ch.hΦ_image (4 * ch.δ) (by linarith [ch.hδ_pos]) le_rfl]
    exact ⟨u, hu_4δ, rfl⟩
  have hgrad_Q_eq_V : ∀ u' ∈ ball (0 : EucN n) (4 * ch.δ),
      TauCeti.Manifold.mgradient (𝓡 n) (chartQuadModel ch (F u) (gradient F u) u A_u) (ch.Φ u') =
        chartVecField ch u' (gradient F u + A_u (u' - u)) := fun u' hu' ↦
    (hV_ch_eq_mgradient hu' (hQ_u_fderiv u' hu')).2
  have hΦ_Qt_eq_exp : ∀ (t : ℝ), ∀ u' ∈ ball (0 : EucN n) (4 * ch.δ),
      chartQuadFlow ch (gradient F u) u A_u t u' =
        TauCeti.Manifold.riemannianExp (𝓡 n) M (ch.Φ u')
          (-(t • TauCeti.Manifold.mgradient (𝓡 n)
            (chartQuadModel ch (F u) (gradient F u) u A_u) (ch.Φ u'))) := fun t u' hu' ↦ by
    dsimp only [chartQuadFlow, chartExpFlow]
    rw [hgrad_Q_eq_V u' hu']
  have hgrad_Q_x :
      TauCeti.Manifold.mgradient (𝓡 n) (chartQuadModel ch (F u) (gradient F u) u A_u)
        (chartPsi ch g 0 z) =
        TauCeti.Manifold.mgradient (𝓡 n) φ (chartPsi ch g 0 z) := by
    rw [hx_eq]
    have h1 := hgrad_Q_eq_V u hu_4δ
    simp only [sub_self, map_zero, add_zero] at h1
    exact h1.trans (hV_ch_eq_mgradient hu_4δ hφ_fderiv_u).2.symm
  have hQ_x_eq : chartQuadModel ch (F u) (gradient F u) u A_u (chartPsi ch g 0 z) =
      φ (chartPsi ch g 0 z) := by
    dsimp only [chartQuadModel, chartQuadModelFn, F, chartConvexPotential]
    rw [hx_eq, ch.hΦ_left_inv u hu_4δ]
    simp
  have hQ_sub_φ_ray : ∀ v_w : TangentSpace (𝓡 n) (chartPsi ch g 0 z),
      (fun s : ℝ ↦
        chartQuadModel ch (F u) (gradient F u) u A_u
          (TauCeti.Manifold.maximalGeodesic (𝓡 n) M (chartPsi ch g 0 z) v_w s) -
          φ (TauCeti.Manifold.maximalGeodesic (𝓡 n) M (chartPsi ch g 0 z) v_w s)) =o[𝓝 0]
        fun s : ℝ ↦ s ^ 2 := fun v_w ↦ by
    let δ_ray : ℝ → M := TauCeti.Manifold.maximalGeodesic (𝓡 n) M (chartPsi ch g 0 z) v_w
    have hδ0 : δ_ray 0 = chartPsi ch g 0 z :=
      TauCeti.Manifold.maximalGeodesic_zero (chartPsi ch g 0 z) v_w
    have hδ_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ δ_ray :=
      contMDiff_maximalGeodesic_compact (chartPsi ch g 0 z) v_w
    let u_ray : ℝ → EucN n := ch.Φ_inv ∘ δ_ray
    have hu_ray0 : u_ray 0 = u := by
      dsimp only [u_ray, Function.comp_apply]
      rw [hδ0, hx_eq, ch.hΦ_left_inv u hu_4δ]
    have hu_ray_cd : ContDiffAt ℝ 1 u_ray 0 := by
      have hm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EucN n) ∞ u_ray 0 :=
        (ch.hΦ_inv_cmd.contMDiffAt (hδ0.symm ▸ isOpen_ball.mem_nhds hx_open)).comp 0
          (hδ_cmd 0)
      exact (contMDiffAt_iff_contDiffAt.mp hm).of_le (by simp)
    have hu_ray_bigO : (fun s : ℝ ↦ u_ray s - u) =O[𝓝 0] fun s : ℝ ↦ s := by
      simpa [hu_ray0] using (hu_ray_cd.differentiableAt one_ne_zero).hasDerivAt.isBigO_sub
    have hu_ray_tendsto : Tendsto u_ray (𝓝 0) (𝓝 u) := hu_ray0 ▸ hu_ray_cd.continuousAt
    have hcomp_o : (fun s : ℝ ↦ F (u_ray s) - F u - ⟪gradient F u, u_ray s - u⟫ -
        ⟪A_u (u_ray s - u), u_ray s - u⟫ / 2) =o[𝓝 0] fun s : ℝ ↦ s ^ 2 :=
      (hF_taylor.comp_tendsto hu_ray_tendsto).trans_isBigO (hu_ray_bigO.norm_left.pow 2)
    refine hcomp_o.congr' ?_ EventuallyEq.rfl
    have hev_open : ∀ᶠ s : ℝ in 𝓝 0, δ_ray s ∈ ball ch.center (4 * ch.δ) :=
      hδ_cmd.continuous.continuousAt.preimage_mem_nhds
        (hδ0.symm ▸ isOpen_ball.mem_nhds hx_open)
    filter_upwards [hev_open] with s hs
    have hΦ_u : ch.Φ (ch.Φ_inv (δ_ray s)) = δ_ray s := ch.hΦ_right_inv (δ_ray s) hs
    dsimp only [chartQuadModel, chartQuadModelFn, F, chartConvexPotential, u_ray,
      Function.comp_apply]
    rw [hΦ_u]
    ring
  obtain ⟨J, hJ_jacobi, hJ_cmd, hJ_init, hwronsk_0, hJ_inner_eq⟩ :=
    chart_jacobi_family_of_quadratic_model ch L hu_4δ hx_eq hQ_u_cmd hΦ_Qt_cmd
      hΨ_pt_eq hΨ_mfderiv_eq hΦ_Qt_eq_exp hgrad_Q_x
  exact ⟨hΨ_md, hΨ0_jac_pos, J, hJ_jacobi, hJ_cmd, hwronsk_0, hJ_inner_eq,
    fun hfeas hceq _ ht₀ ↦ chart_interior_jac_pos_of_quadratic_contact isOpen_ball hx_open
      hφ_mdiff_z hinj_Ψ0 hQ_u_cmd hQ_x_eq hgrad_Q_x hQ_sub_φ_ray
      J hJ_jacobi hJ_cmd hJ_init hJ_inner_eq hfeas hceq ht₀⟩

private theorem exists_chartResolventData (ch : NormalSemiconcaveChart (n := n) M)
    {φ ψ₀ : M → ℝ} (hfeas₀ : ∀ x y : M, φ x + ψ₀ y ≤ dist x y ^ 2 / 2)
    (hφ_eq : ∀ x : M, φ x = ⨅ y : M, (dist x y ^ 2 / 2 - ψ₀ y)) :
    Nonempty (ChartResolventData ch φ) := by
  obtain ⟨x₀_base⟩ := (inferInstance : Nonempty M)
  have hψ₀_bdd : BddAbove (range ψ₀) := by
    refine ⟨|φ x₀_base| + (Metric.diam (univ : Set M)) ^ 2, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hf := hfeas₀ x₀_base y
    have hd : dist x₀_base y ≤ Metric.diam (univ : Set M) :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x₀_base) (mem_univ y)
    have hd2 : dist x₀_base y ^ 2 ≤ (Metric.diam (univ : Set M)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hd 2
    have hd2_nn : 0 ≤ (Metric.diam (univ : Set M)) ^ 2 := sq_nonneg _
    have hφ_ge : -|φ x₀_base| ≤ φ x₀_base := neg_abs_le _
    linarith only [hf, hd2, hd2_nn, hφ_ge]
  set F := chartConvexPotential ch φ
  have hF_conv : ConvexOn ℝ (ball 0 (ch.δ / 2)) F := by
    have hsc := ch.semiconcave ψ₀ hψ₀_bdd
    refine hsc.congr fun u _ ↦ ?_
    simp [F, chartConvexPotential, hφ_eq (ch.Φ u)]
  let f_ext : EucN n → EReal :=
    fun u ↦ if u ∈ ball (0 : EucN n) (ch.δ / 2) then (F u : EReal) else ⊤
  have hf_epi : Convex ℝ {p : EucN n × ℝ | f_ext p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.1 hF_conv
  have hf_bot : ∀ u : EucN n, f_ext u ≠ ⊥ := TauCeti.ite_ne_bot
  have hR_ex : ∀ z : EucN n, ∃ u : EucN n,
      (∃ u', z - u' ∈ TauCeti.subdifferential (innerₗ (EucN n)) f_ext u') →
        z - u ∈ TauCeti.subdifferential (innerₗ (EucN n)) f_ext u := fun z ↦ by
    by_cases h : ∃ u', z - u' ∈ TauCeti.subdifferential (innerₗ (EucN n)) f_ext u'
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose R_raw hR_raw using hR_ex
  have hRx : ∀ u y, y ∈ TauCeti.subdifferential (innerₗ (EucN n)) f_ext u → R_raw (u + y) = u :=
    fun u y hy ↦ by
      have h := TauCeti.norm_sub_le_norm_add_sub_add_of_mem_subdifferential
        (hR_raw (u + y) ⟨u, by rwa [add_sub_cancel_left]⟩) hy
      rwa [add_sub_cancel, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
  have hR_lip : LipschitzOnWith 1 R_raw
      {z : EucN n | ∃ u, z - u ∈ TauCeti.subdifferential (innerₗ (EucN n)) f_ext u} :=
    LipschitzOnWith.of_dist_le_mul fun z₁ h₁ z₂ h₂ ↦ by
      have h := TauCeti.norm_sub_le_norm_add_sub_add_of_mem_subdifferential
        (hR_raw z₁ h₁) (hR_raw z₂ h₂)
      rw [add_sub_cancel, add_sub_cancel] at h
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h
  obtain ⟨g, hg_lip, hg_R⟩ := hR_lip.extend_finite_dimension
  have hgx : ∀ u y, y ∈ TauCeti.subdifferential (innerₗ (EucN n)) f_ext u → g (u + y) = u :=
    fun u y hy ↦ by rw [← hg_R ⟨u, by rwa [add_sub_cancel_left]⟩, hRx u y hy]
  let N_diff : Set (EucN n) := {u ∈ ball (0 : EucN n) (ch.δ / 4) | ¬ DifferentiableAt ℝ F u}
  let N_g1 : Set (EucN n) := g '' {z : EucN n | ¬ DifferentiableAt ℝ g z}
  let N_g2 : Set (EucN n) :=
    g '' {z : EucN n | DifferentiableAt ℝ g z ∧ ¬ Function.Surjective (fderiv ℝ g z)}
  have hN_diff_zero : (volume : Measure (EucN n)) N_diff = 0 := by
    have hae := hF_conv.ae_differentiableAt_of_mem (μ := volume)
    refine measure_mono_null (fun u hu ↦ ?_) (ae_iff.mp hae)
    have hu_half : u ∈ ball (0 : EucN n) (ch.δ / 2) :=
      ball_subset_ball (by linarith [ch.hδ_pos]) hu.1
    exact fun h ↦ hu.2 (h hu_half)
  have hN_g1_zero : (volume : Measure (EucN n)) N_g1 = 0 :=
    hg_lip.lipschitzOnWith.addHaar_image_eq_zero volume volume le_rfl
      (measure_eq_zero_iff_ae_notMem.2 (hg_lip.ae_differentiableAt.mono fun _ h h' ↦ h' h))
  have hN_g2_zero : (volume : Measure (EucN n)) N_g2 = 0 :=
    TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin volume rfl
      (fun z hz ↦ hz.1.hasFDerivAt.hasFDerivWithinAt) fun z hz ↦ hz.2
  let N_raw : Set (EucN n) := N_diff ∪ N_g1 ∪ N_g2
  have hN_raw_zero : (volume : Measure (EucN n)) N_raw = 0 :=
    measure_union_null (measure_union_null hN_diff_zero hN_g1_zero) hN_g2_zero
  let N_tot : Set (EucN n) := toMeasurable volume N_raw ∩ ball 0 (ch.δ / 4)
  have hN_tot_meas : MeasurableSet N_tot :=
    (measurableSet_toMeasurable _ _).inter isOpen_ball.measurableSet
  have hN_tot_zero : (volume : Measure (EucN n)) N_tot = 0 :=
    measure_mono_null inter_subset_left (by rwa [measure_toMeasurable])
  let U_good : Set (EucN n) := ball 0 (ch.δ / 4) \ N_tot
  have hU_meas : MeasurableSet U_good := isOpen_ball.measurableSet.diff hN_tot_meas
  have hU_sub : U_good ⊆ ball 0 (ch.δ / 4) := sdiff_subset
  have hΦ_inj_4δ : InjOn ch.Φ (ball 0 (4 * ch.δ)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    rw [← ch.hΦ_left_inv u₁ hu₁, ← ch.hΦ_left_inv u₂ hu₂, heq]
  have hqtr_sub_4δ : ball (0 : EucN n) (ch.δ / 4) ⊆ ball 0 (4 * ch.δ) :=
    ball_subset_ball (by linarith [ch.hδ_pos])
  have hnull_compl : TauCeti.riemannianVolume (𝓡 n) M
      ((ch.Φ '' ball 0 (ch.δ / 4)) \ (ch.Φ '' U_good)) = 0 := by
    have hsub_img : (ch.Φ '' ball 0 (ch.δ / 4)) \ (ch.Φ '' U_good) ⊆ ch.Φ '' N_tot := by
      rintro x ⟨⟨u, hu_qtr, rfl⟩, hnot⟩
      refine ⟨u, ?_, rfl⟩
      by_contra hu_not
      exact hnot ⟨u, ⟨hu_qtr, hu_not⟩, rfl⟩
    have himg_zero : TauCeti.riemannianVolume (𝓡 n) M (ch.Φ '' N_tot) = 0 := by
      have hcov := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        |>.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 n) rfl
        hN_tot_meas (hΦ_inj_4δ.mono (inter_subset_right.trans hqtr_sub_4δ))
        (fun u _ ↦ (ch.hΦ_cmd u).mdifferentiableAt (by simp)) (fun _ ↦ 1)
      simp only [lintegral_one, Measure.restrict_apply_univ, mul_one,
        (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume] at hcov
      rw [hcov, Measure.restrict_zero_set hN_tot_zero, lintegral_zero_measure]
    exact measure_mono_null hsub_img himg_zero
  have hgradF_meas : Measurable (gradient F) :=
    (InnerProductSpace.toDual ℝ (EucN n)).symm.continuous.measurable.comp (measurable_fderiv ℝ F)
  let Z_good : Set (EucN n) := g ⁻¹' U_good ∩ {z : EucN n | g z + gradient F (g z) = z}
  have hZ_meas : MeasurableSet Z_good :=
    (hU_meas.preimage hg_lip.continuous.measurable).inter
      (measurableSet_eq_fun
        (hg_lip.continuous.measurable.add (hgradF_meas.comp hg_lip.continuous.measurable))
        measurable_id)
  have hU_props : ∀ u ∈ U_good,
      u ∈ ball (0 : EucN n) (ch.δ / 4) ∧ DifferentiableAt ℝ F u ∧ u ∉ N_g1 ∧ u ∉ N_g2 ∧
        gradient F u ∈ TauCeti.subdifferential (innerₗ (EucN n)) f_ext u := by
    intro u ⟨hu_qtr, hu_not⟩
    have hu_raw : u ∉ N_raw := fun h ↦ hu_not ⟨subset_toMeasurable _ _ h, hu_qtr⟩
    have hdF : DifferentiableAt ℝ F u := by
      by_contra hnd
      exact hu_raw (Or.inl (Or.inl ⟨hu_qtr, hnd⟩))
    have hn1 : u ∉ N_g1 := fun h ↦ hu_raw (Or.inl (Or.inr h))
    have hn2 : u ∉ N_g2 := fun h ↦ hu_raw (Or.inr h)
    have hu_half : u ∈ ball (0 : EucN n) (ch.δ / 2) :=
      ball_subset_ball (by linarith [ch.hδ_pos]) hu_qtr
    have hfeq : (fun u' ↦ (f_ext u').toReal) =ᶠ[𝓝 u] F := by
      filter_upwards [isOpen_ball.mem_nhds hu_half] with u' hu'
      dsimp only [f_ext]
      rw [ite_eq_left hu']
      simp
    have hdf_toReal : DifferentiableAt ℝ (fun u' ↦ (f_ext u').toReal) u :=
      hdF.congr_of_eventuallyEq hfeq
    have hgrad_eq : gradient (fun u' ↦ (f_ext u').toReal) u = gradient F u := hfeq.gradient_eq
    have hmem_sub : gradient F u ∈ TauCeti.subdifferential (innerₗ (EucN n)) f_ext u := by
      rw [← hgrad_eq]
      exact TauCeti.gradient_toReal_mem_subdifferential hf_epi hf_bot
        (by dsimp only [f_ext]; rw [ite_eq_left hu_half]; exact EReal.coe_ne_top _)
        hdf_toReal
    exact ⟨hu_qtr, hdF, hn1, hn2, hmem_sub⟩
  have hg_bij_Z : g '' Z_good = U_good ∧ InjOn g Z_good := by
    refine ⟨?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩
    · ext u
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz.1
      · intro hu
        obtain ⟨_, _, _, _, hsub⟩ := hU_props u hu
        have hgu : g (u + gradient F u) = u := hgx u (gradient F u) hsub
        refine ⟨u + gradient F u, ⟨?_, ?_⟩, hgu⟩
        · show g (u + gradient F u) ∈ U_good
          rwa [hgu]
        · show g (u + gradient F u) + gradient F (g (u + gradient F u)) = u + gradient F u
          rw [hgu]
    · rw [← hz₁.2, ← hz₂.2, heq]
  have hVi_cmd : ∀ i : Fin n, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun y ↦ TotalSpace.mk' (EucN n) y (TauCeti.Manifold.mgradient (𝓡 n) (chartCoord ch i) y))
      (ball ch.center (4 * ch.δ)) := fun i y hy ↦ by
    have hci : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (chartCoord ch i) y :=
      (EuclideanSpace.proj i).contDiff.contMDiff.contMDiffAt.comp y
        (ch.hΦ_inv_cmd.contMDiffAt (isOpen_ball.mem_nhds hy))
    exact (TauCeti.Manifold.contMDiffAt_mgradient (n := (∞ : ℕ∞ω))
      (hci.of_le (by simp))).contMDiffWithinAt
  have hΨ0_eq : chartPsi ch g 0 = ch.Φ ∘ g := by
    funext z
    simp [chartPsi, chartExpFlow]
  have hΨ0_cont : Continuous (chartPsi ch g 0) := by
    rw [hΨ0_eq]
    exact ch.hΦ_cmd.continuous.comp hg_lip.continuous
  have hΨ0_image : chartPsi ch g 0 '' Z_good = ch.Φ '' U_good := by
    rw [hΨ0_eq, image_comp, hg_bij_Z.1]
  have hΨ0_inj : InjOn (chartPsi ch g 0) Z_good := by
    rw [hΨ0_eq]
    exact (hΦ_inj_4δ.mono (hU_sub.trans hqtr_sub_4δ)).comp hg_bij_Z.2 fun z hz ↦ hz.1
  have hz_inv_left : ∀ z ∈ Z_good, chartZInv ch F (chartPsi ch g 0 z) = z := fun z hz ↦ by
    dsimp only [chartZInv]
    rw [hΨ0_eq, Function.comp_apply, ch.hΦ_left_inv (g z) (hqtr_sub_4δ (hU_sub hz.1)), hz.2]
  have hz_inv_meas : Measurable ((chartPsi ch g 0 '' Z_good).domRestrict (chartZInv ch F)) := by
    have hsub_Mopen : chartPsi ch g 0 '' Z_good ⊆ ball ch.center (4 * ch.δ) := by
      rw [hΨ0_image, ← ch.hΦ_image (4 * ch.δ) (by linarith [ch.hδ_pos]) le_rfl]
      exact image_mono (hU_sub.trans hqtr_sub_4δ)
    have hinv_cont : Continuous ((chartPsi ch g 0 '' Z_good).domRestrict ch.Φ_inv) :=
      ch.hΦ_inv_cmd.continuousOn.comp_continuous continuous_subtype_val fun x ↦ hsub_Mopen x.2
    exact hinv_cont.measurable.add (hgradF_meas.comp hinv_cont.measurable)
  have hV_ch_cmd : ContMDiffOn 𝓘(ℝ, EucN n × EucN n) (𝓡 n).tangent ∞
      (fun p : EucN n × EucN n ↦ TotalSpace.mk' (EucN n) (ch.Φ p.1) (chartVecField ch p.1 p.2))
      (ball (0 : EucN n) (4 * ch.δ) ×ˢ univ) := by
    have hsum : ∀ s : Finset (Fin n), ContMDiffOn 𝓘(ℝ, EucN n × EucN n) (𝓡 n).tangent ∞
        (fun p : EucN n × EucN n ↦ TotalSpace.mk' (EucN n) (ch.Φ p.1)
          (∑ i ∈ s, (ch.C * p.1 i - p.2 i) •
            TauCeti.Manifold.mgradient (𝓡 n) (chartCoord ch i) (ch.Φ p.1)))
        (ball (0 : EucN n) (4 * ch.δ) ×ˢ univ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have hfst : ContMDiff 𝓘(ℝ, EucN n × EucN n) 𝓘(ℝ, EucN n) ∞ Prod.fst :=
          contDiff_fst.contMDiff
        exact (((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 n))).comp
          (ch.hΦ_cmd.comp hfst)).contMDiffOn).congr fun p _ ↦ by simp; rfl
      | @insert a s ha ih =>
        have hcoef : ContMDiffOn 𝓘(ℝ, EucN n × EucN n) 𝓘(ℝ) ∞
            (fun p : EucN n × EucN n ↦ ch.C * p.1 a - p.2 a)
            (ball (0 : EucN n) (4 * ch.δ) ×ˢ univ) := by
          have hp1 : ContDiff ℝ ∞ (fun p : EucN n × EucN n ↦ p.1 a) :=
            (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp contDiff_fst
          have hp2 : ContDiff ℝ ∞ (fun p : EucN n × EucN n ↦ p.2 a) :=
            (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp contDiff_snd
          exact ((contDiff_const.mul hp1).sub hp2).contMDiff.contMDiffOn
        have hsec : ContMDiffOn 𝓘(ℝ, EucN n × EucN n) (𝓡 n).tangent ∞
            (fun p : EucN n × EucN n ↦ TotalSpace.mk' (EucN n) (ch.Φ p.1)
              (TauCeti.Manifold.mgradient (𝓡 n) (chartCoord ch a) (ch.Φ p.1)))
            (ball (0 : EucN n) (4 * ch.δ) ×ˢ univ) :=
          (hVi_cmd a).comp (ch.hΦ_cmd.comp contDiff_fst.contMDiff).contMDiffOn fun p hp ↦ by
            rw [← ch.hΦ_image (4 * ch.δ) (by linarith [ch.hδ_pos]) le_rfl]
            exact ⟨p.1, hp.1, rfl⟩
        exact ((hcoef.smul_totalSpace hsec).add_sectionAlong ih).congr fun p _ ↦ by
          simp [Finset.sum_insert ha]
    exact hsum Finset.univ
  have hΞ_cmd : ∀ t : ℝ, ContMDiffOn 𝓘(ℝ, EucN n × EucN n) (𝓡 n) ∞ (chartExpFlow ch t)
      (ball (0 : EucN n) (4 * ch.δ) ×ˢ univ) := fun t ↦ by
    have hsmul : ContMDiffOn 𝓘(ℝ, EucN n × EucN n) (𝓡 n).tangent ∞
        (fun p : EucN n × EucN n ↦
          TotalSpace.mk' (EucN n) (ch.Φ p.1) ((-t) • chartVecField ch p.1 p.2))
        (ball (0 : EucN n) (4 * ch.δ) ×ˢ univ) :=
      contMDiffOn_const.smul_totalSpace hV_ch_cmd
    exact (contMDiff_riemannianExp_tangentBundle_compact.comp_contMDiffOn hsmul).congr
      fun p _ ↦ by simp [chartExpFlow, neg_smul]
  have hV_ch_eq_mgradient : ∀ {h : M → ℝ} {u' y' : EucN n},
      u' ∈ ball (0 : EucN n) (4 * ch.δ) →
      HasFDerivAt (h ∘ ch.Φ) (ch.C • innerSL ℝ u' - innerSL ℝ y') u' →
      MDifferentiableAt (𝓡 n) 𝓘(ℝ) h (ch.Φ u') ∧
        TauCeti.Manifold.mgradient (𝓡 n) h (ch.Φ u') = chartVecField ch u' y' := by
    intro h u' y' hu' hfd
    have hx_open : ch.Φ u' ∈ ball ch.center (4 * ch.δ) := by
      rw [← ch.hΦ_image (4 * ch.δ) (by linarith [ch.hδ_pos]) le_rfl]
      exact ⟨u', hu', rfl⟩
    have hinv_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EucN n) ch.Φ_inv (ch.Φ u') :=
      (ch.hΦ_inv_cmd.contMDiffAt (isOpen_ball.mem_nhds hx_open)).mdifferentiableAt (by simp)
    have hinv_u : ch.Φ_inv (ch.Φ u') = u' := ch.hΦ_left_inv u' hu'
    have hcomp_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ) ((h ∘ ch.Φ) ∘ ch.Φ_inv) (ch.Φ u') :=
      (mdifferentiableAt_iff_differentiableAt.mpr (hinv_u.symm ▸ hfd.differentiableAt)).comp
        (ch.Φ u') hinv_md
    have hfev : ((h ∘ ch.Φ) ∘ ch.Φ_inv) =ᶠ[𝓝 (ch.Φ u')] h := by
      filter_upwards [isOpen_ball.mem_nhds hx_open] with w hw
      simp [ch.hΦ_right_inv w hw]
    have hh_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ) h (ch.Φ u') :=
      hcomp_md.congr_of_eventuallyEq hfev.symm
    refine ⟨hh_md, ?_⟩
    apply ext_inner_right ℝ
    intro v
    rw [TauCeti.Manifold.inner_mgradient, chartVecField, sum_inner]
    have hmv_eq : mvfderiv (𝓡 n) h (ch.Φ u') =
        mvfderiv (𝓡 n) ((h ∘ ch.Φ) ∘ ch.Φ_inv) (ch.Φ u') := by
      unfold mvfderiv
      exact hfev.symm.mfderiv_eq
    have hchain := TauCeti.mvfderiv_comp_apply_of_differentiableAt (g := ch.Φ_inv) (φ := h ∘ ch.Φ)
      (hinv_u.symm ▸ hfd.differentiableAt) hinv_md v
    rw [congrArg (fun L ↦ L v) hmv_eq, hchain, hinv_u, hfd.fderiv]
    have hcoord_mv : ∀ i : Fin n,
        mvfderiv (𝓡 n) (chartCoord ch i) (ch.Φ u') v = (mvfderiv (𝓡 n) ch.Φ_inv (ch.Φ u') v) i :=
      fun i ↦ by
        let proj_i : EucN n →L[ℝ] ℝ := EuclideanSpace.proj i
        exact (TauCeti.mvfderiv_comp_apply_of_differentiableAt proj_i.differentiableAt hinv_md v)
          |>.trans (by rw [proj_i.fderiv]; rfl)
    simp only [real_inner_smul_left, TauCeti.Manifold.inner_mgradient, hcoord_mv,
      sub_apply, smul_apply, innerSL_apply_apply]
    set w := mvfderiv (𝓡 n) ch.Φ_inv (ch.Φ u') v
    have hw_u : ⟪u', w⟫ = ∑ i : Fin n, u' i * w i := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hw_y : ⟪y', w⟫ = ∑ i : Fin n, y' i * w i := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hw_u, hw_y, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hφ_fderiv_on_U : ∀ u ∈ U_good,
      HasFDerivAt (φ ∘ ch.Φ) (ch.C • innerSL ℝ u - innerSL ℝ (gradient F u)) u := by
    intro u hu
    obtain ⟨_, hdF, _, _, _⟩ := hU_props u hu
    have hnorm_fd := hasFDerivAt_const_mul_norm_sq_div_two ch.C u
    have hF_fd : HasFDerivAt F (innerSL ℝ (gradient F u)) u := by
      refine hdF.hasGradientAt.hasFDerivAt.congr_fderiv ?_
      ext v
      exact InnerProductSpace.toDual_apply_apply
    refine (hnorm_fd.sub hF_fd).congr_of_eventuallyEq (Eventually.of_forall fun u' ↦ ?_)
    dsimp only [F, chartConvexPotential, Function.comp_apply, Pi.sub_apply]
    ring
  have hφ_mdiff : ∀ z ∈ Z_good, MDifferentiableAt (𝓡 n) 𝓘(ℝ) φ (chartPsi ch g 0 z) :=
    fun z hz ↦ by
      rw [hΨ0_eq]
      exact (hV_ch_eq_mgradient (hqtr_sub_4δ (hU_sub hz.1)) (hφ_fderiv_on_U (g z) hz.1)).1
  have hΨ_eq_mccann : ∀ (t : ℝ), ∀ z ∈ Z_good,
      chartPsi ch g t z = mccannRiemMap n φ t (chartPsi ch g 0 z) :=
    fun t z hz ↦ by
      have hy_eq : z - g z = gradient F (g z) := (eq_sub_of_add_eq' hz.2).symm
      obtain ⟨_, hgrad⟩ := hV_ch_eq_mgradient (hqtr_sub_4δ (hU_sub hz.1))
        (hφ_fderiv_on_U (g z) hz.1)
      have h0z : chartPsi ch g 0 z = ch.Φ (g z) := congrFun hΨ0_eq z
      rw [mccannRiemMap, h0z]
      dsimp only [chartPsi, chartExpFlow]
      rw [hy_eq, hgrad]
  have hf_ext_eq : ∀ u' ∈ ball (0 : EucN n) (ch.δ / 2), f_ext u' = (F u' : EReal) :=
    fun u' hu' ↦ ite_eq_left hu'
  have hΨ_all : ∀ z ∈ Z_good,
      (∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, EucN n) (𝓡 n) (chartPsi ch g t) z) ∧
      0 < TauCeti.riemannianJacobian (I := 𝓡 n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (chartPsi ch g 0) z ∧
      (let x := chartPsi ch g 0 z
       let v₀ := -TauCeti.Manifold.mgradient (𝓡 n) φ x
       let γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v₀
       ∃ J : EucN n → ∀ t : ℝ, TangentSpace (𝓡 n) (γ t),
         (∀ w : EucN n, TauCeti.Manifold.IsJacobiFieldOn (𝓡 n) γ (J w) univ) ∧
         (∀ w : EucN n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
           (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (J w t))) ∧
         (∀ w₁ w₂ : EucN n,
           ⟪alongCurve (leviCivitaConnection (𝓡 n) M) γ (J w₁) 0, J w₂ 0⟫ =
             ⟪J w₁ 0, alongCurve (leviCivitaConnection (𝓡 n) M) γ (J w₂) 0⟫) ∧
         (∀ (t : ℝ) (w₁ w₂ : EucN n),
           ⟪J w₁ t, J w₂ t⟫ =
             ⟪mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (chartPsi ch g t) z w₁,
               mfderiv 𝓘(ℝ, EucN n) (𝓡 n) (chartPsi ch g t) z w₂⟫) ∧
         (∀ {ψ : M → ℝ}, (∀ x' y' : M, φ x' + ψ y' ≤ dist x' y' ^ 2 / 2) →
           φ x + ψ (mccannRiemMap n φ 1 x) = dist x (mccannRiemMap n φ 1 x) ^ 2 / 2 →
           ∀ t ∈ Ioo (0 : ℝ) 1,
             0 < TauCeti.riemannianJacobian (I := 𝓡 n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
               (chartPsi ch g t) z)) := fun z hz ↦ by
    obtain ⟨hu_qtr, hdF, hn1, hn2, hsub_u⟩ := hU_props (g z) hz.1
    have hdz_g : DifferentiableAt ℝ g z := by
      by_contra hnd
      exact hn1 ⟨z, hnd, rfl⟩
    have hsurj_g : Function.Surjective (fderiv ℝ g z) := by
      by_contra hns
      exact hn2 ⟨z, ⟨hdz_g, hns⟩, rfl⟩
    exact chartPsi_pointwise_props ch hf_ext_eq hf_epi hf_bot hgx hΞ_cmd hV_ch_eq_mgradient
      hu_qtr hdF hdz_g hsurj_g hsub_u hz.2 (hφ_fderiv_on_U (g z) hz.1) (hφ_mdiff z hz)
  exact ⟨{
    Z_good := Z_good
    U_good := U_good
    Ψ := chartPsi ch g
    z_inv := chartZInv ch F
    hZ_meas := hZ_meas
    hU_meas := hU_meas
    hU_sub := hU_sub
    hnull_compl := hnull_compl
    hΨ0_cont := hΨ0_cont
    hΨ0_image := hΨ0_image
    hΨ0_inj := hΨ0_inj
    hz_inv_meas := hz_inv_meas
    hz_inv_left := hz_inv_left
    hΨ_eq_mccann := hΨ_eq_mccann
    hφ_mdiff := hφ_mdiff
    hΨ_mdiff := fun t z hz ↦ (hΨ_all z hz).1 t
    hΨ0_jac_pos := fun z hz ↦ (hΨ_all z hz).2.1
    hjacobi_data := fun z hz ↦ (hΨ_all z hz).2.2
  }⟩

end McCannAndResolvent

/-! ### 4. Jacobi Determinant `N'⁻¹`-Power Concavity under `Ric_M ≥ 0` -/

section RiccatiConcavity

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsRiemannianManifold (𝓡 n) M]

/-- If `u, R : ℝ → ℝ` are `C^2` at `t₀` with `u t₀ = 0`, `deriv u t₀ = 0`, and `R t₀ = 0`, then
`u * R` has zero first and second derivatives at `t₀`. -/
private theorem deriv_and_deriv2_mul_eq_zero_of_double_zero {u R : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u t₀) (hR : ContDiffAt ℝ 2 R t₀)
    (hu0 : u t₀ = 0) (hu1 : deriv u t₀ = 0) (hR0 : R t₀ = 0) :
    deriv (fun t ↦ u t * R t) t₀ = 0 ∧ deriv (deriv fun t ↦ u t * R t) t₀ = 0 := by
  have h1_ev : deriv (fun t ↦ u t * R t) =ᶠ[𝓝 t₀]
      fun t ↦ deriv u t * R t + u t * deriv R t := by
    have hev_u : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ u t :=
      (hu.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by simp)
    have hev_R : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ R t :=
      (hR.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by simp)
    filter_upwards [hev_u, hev_R] with t hut hRt
    exact (hut.hasDerivAt.mul hRt.hasDerivAt).deriv
  have hd1 : deriv (fun t ↦ u t * R t) t₀ = 0 := by
    rw [h1_ev.eq_of_nhds, hu1, hu0, zero_mul, zero_mul, add_zero]
  have hdu_cd : ContDiffAt ℝ 1 (deriv u) t₀ := hu.derivWithin (m := 1) le_rfl
  have hdR_cd : ContDiffAt ℝ 1 (deriv R) t₀ := hR.derivWithin (m := 1) le_rfl
  have hdu_hd : HasDerivAt (deriv u) (deriv (deriv u) t₀) t₀ :=
    (hdu_cd.differentiableAt one_ne_zero).hasDerivAt
  have hdR_hd : HasDerivAt (deriv R) (deriv (deriv R) t₀) t₀ :=
    (hdR_cd.differentiableAt one_ne_zero).hasDerivAt
  have hu_hd : HasDerivAt u (deriv u t₀) t₀ :=
    ((hu.of_le (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have hR_hd : HasDerivAt R (deriv R t₀) t₀ :=
    ((hR.of_le (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have hsum_hd := (hdu_hd.mul hR_hd).add (hu_hd.mul hdR_hd)
  have h2 := hsum_hd.congr_of_eventuallyEq h1_ev
  refine ⟨hd1, ?_⟩
  rw [h2.deriv, hR0, hu0, hu1]
  ring

omit [CompactSpace M] [IsRiemannianManifold (𝓡 n) M] in
/-- **Riemannian `Ric ≥ 0` Jacobi Determinant Concavity**:
for any `n`-tuple of smooth Jacobi fields `J : Fin n → ∀ t, TangentSpace (𝓡 n) (γ t)` with
symmetric Wronskian at `t = 0` whose Gram matrix `G t` has positive determinant on `Icc 0 1`,
`t ↦ (Real.sqrt (G t).det) ^ (N'⁻¹)` is concave on `Icc 0 1` for every `(n : ℝ) ≤ N'` (`1 ≤ n`). -/
private theorem concaveOn_sqrt_det_gram_jacobi_rpow (hn : 1 ≤ n)
    (hric : ∀ (p : M) (v : TangentSpace (𝓡 n) p),
      0 ≤ (leviCivitaConnection (𝓡 n) M).ricciTensor p v v)
    {γ : ℝ → M} {J : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (γ t)}
    (hJ : ∀ i : Fin n, TauCeti.Manifold.IsJacobiFieldOn (𝓡 n) γ (J i) univ)
    (hJ_cmd : ∀ i : Fin n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (J i t)))
    (hwronsk0 : ∀ i j : Fin n,
      ⟪alongCurve (leviCivitaConnection (𝓡 n) M) γ (J i) 0, J j 0⟫ =
        ⟪J i 0, alongCurve (leviCivitaConnection (𝓡 n) M) γ (J j) 0⟫)
    (hdet_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (Matrix.gram ℝ (fun i ↦ J i t)).det)
    {N' : ℝ} (hN' : (n : ℝ) ≤ N') :
    ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t ↦ (Real.sqrt (Matrix.gram ℝ (fun i ↦ J i t)).det) ^ (N'⁻¹)) := by
  have : IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  have : IsContMDiffRiemannianBundle (𝓡 n) 1 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have : IsContMDiffRiemannianBundle (𝓡 n) 2 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have : NeZero n := ⟨by omega⟩
  have hN'_pos : 0 < N' := lt_of_lt_of_le hn_pos hN'
  set cov := leviCivitaConnection (𝓡 n) M
  -- Conserved Wronskian symmetry at all `t : ℝ`:
  have hwronsk : ∀ (t : ℝ) (i j : Fin n),
      ⟪alongCurve cov γ (J i) t, J j t⟫ = ⟪J i t, alongCurve cov γ (J j) t⟫ := by
    intro t i j
    have hw := (hJ i).wronskian_eq (hJ j) isPreconnected_univ (mem_univ 0) (mem_univ t)
    simp only [alongCurveWithin_univ] at hw
    linarith [hwronsk0 i j, hw]
  -- Smoothness of `G_J t` and `f(t) = ((G_J t).det) ^ ((2 * N')⁻¹)` on a neighborhood of `Icc 0 1`:
  let G_J : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Matrix.gram ℝ (fun i ↦ J i t)
  have hG_entry_cd : ∀ i j : Fin n, ContDiff ℝ ∞ (fun t ↦ G_J t i j) := fun i j ↦
    contMDiff_iff_contDiff.mp
      (ContMDiff.inner_bundle (IB := 𝓡 n) (F := EucN n) (E := TangentSpace (𝓡 n)) (b := γ)
        (hJ_cmd i) (hJ_cmd j))
  have hdet_cd : ContDiff ℝ ∞ (fun t ↦ (G_J t).det) := by
    have hdet_eq : (fun t ↦ (G_J t).det) =
        fun t ↦ ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G_J t (σ i) i :=
      funext fun t ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    exact ContDiff.sum fun σ _ ↦
      contDiff_const.mul (contDiff_prod fun i _ ↦ hG_entry_cd (σ i) i)
  let α : ℝ := (2 * N')⁻¹
  let f : ℝ → ℝ := fun t ↦ ((G_J t).det) ^ α
  have hf_eq_on : Set.EqOn
      (fun t ↦ (Real.sqrt (G_J t).det) ^ (N'⁻¹)) f (Icc (0 : ℝ) 1) := fun t ht ↦ by
    have hd := (hdet_pos t ht).le
    dsimp only [f, α]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd]
    congr 1
    ring
  have hf_cd_at : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f t := fun t ht ↦
    show ContDiffAt ℝ ∞ ((fun x : ℝ ↦ x ^ α) ∘ fun r ↦ (G_J r).det) t from
      (Real.contDiffAt_rpow_const_of_ne (hdet_pos t ht).ne').comp t hdet_cd.contDiffAt
  have hf_diff1 : DifferentiableOn ℝ f (Icc (0 : ℝ) 1) := fun t ht ↦
    ((hf_cd_at t ht).differentiableAt (by simp)).differentiableWithinAt
  have hf_diff2 : DifferentiableOn ℝ (deriv f) (Icc (0 : ℝ) 1) := fun t ht ↦
    (((hf_cd_at t ht).derivWithin (m := 1) (by simp)).differentiableAt
      one_ne_zero).differentiableWithinAt
  refine (concaveOn_of_deriv2_nonpos' (convex_Icc 0 1) hf_diff1 hf_diff2 ?_).congr hf_eq_on.symm
  intro t₀ ht₀
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  -- Orthonormalize `{J i t₀}` in `TangentSpace (𝓡 n) (γ t₀)` and rotate by `U`'s eigenbasis:
  have hli_t₀ : LinearIndependent ℝ (fun i ↦ J i t₀) := by
    by_contra hnot
    have hdet0 : (G_J t₀).det = 0 := by
      rw [not_linearIndependent_iff] at hnot
      obtain ⟨s, c, hc_sum, i₀, hi₀_s, hci₀⟩ := hnot
      let v_c : Fin n → ℝ := fun j ↦ if j ∈ s then c j else 0
      have hmul0 : (G_J t₀).mulVec v_c = 0 := by
        ext k
        simp only [Matrix.mulVec, dotProduct, G_J, Matrix.gram_apply, Pi.zero_apply]
        have hsum_v : ∑ j : Fin n, v_c j • J j t₀ = 0 := by
          dsimp only [v_c]
          simpa [Finset.sum_ite_mem, Finset.univ_inter] using hc_sum
        calc ∑ j : Fin n, ⟪J k t₀, J j t₀⟫ * v_c j
            = ⟪J k t₀, ∑ j : Fin n, v_c j • J j t₀⟫ := by
              rw [inner_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, mul_comm]
          _ = 0 := by rw [hsum_v, inner_zero_right]
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v_c, fun h0 ↦ hci₀ (by
        simpa [v_c, hi₀_s] using congrFun h0 i₀), hmul0⟩
    linarith [hdet_pos t₀ ht₀]
  have hdim_t₀ : Module.finrank ℝ (TangentSpace (𝓡 n) (γ t₀)) = n :=
    (TauCeti.finrank_tangentSpace (I := 𝓡 n) (x := γ t₀)).trans finrank_euclideanSpace_fin
  let B_t₀ : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) (γ t₀)) :=
    basisOfLinearIndependentOfCardEqFinrank hli_t₀ (by simp [hdim_t₀])
  have hB_t₀_apply : ∀ i : Fin n, B_t₀ i = J i t₀ := fun i ↦ by simp [B_t₀]
  let E_onb : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) (γ t₀)) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) (γ t₀))).reindex (finCongr hdim_t₀)
  let C_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦ B_t₀.repr (E_onb k) j
  let K : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (γ t) :=
    fun k t ↦ ∑ j : Fin n, C_mat k j • J j t
  have hK_t₀ : ∀ k : Fin n, K k t₀ = E_onb k := fun k ↦ by
    dsimp only [K, C_mat, Matrix.of_apply]
    simp_rw [← hB_t₀_apply]
    exact B_t₀.sum_repr (E_onb k)
  -- Linear combinations of `{J j}` remain `C^∞` Jacobi fields with linear `alongCurve`:
  have hlin_jacobi : ∀ c : Fin n → ℝ,
      TauCeti.Manifold.IsJacobiFieldOn (𝓡 n) γ (fun t ↦ ∑ j : Fin n, c j • J j t) univ ∧
        ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
          (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (∑ j : Fin n, c j • J j t)) ∧
        ∀ t : ℝ, alongCurve cov γ (fun r ↦ ∑ j : Fin n, c j • J j r) t =
          ∑ j : Fin n, c j • alongCurve cov γ (J j) t := by
    intro c
    have hind : ∀ s : Finset (Fin n),
        TauCeti.Manifold.IsJacobiFieldOn (𝓡 n) γ (fun t ↦ ∑ j ∈ s, c j • J j t) univ ∧
          ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
            (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (∑ j ∈ s, c j • J j t)) ∧
          ∀ t : ℝ, alongCurve cov γ (fun r ↦ ∑ j ∈ s, c j • J j r) t =
            ∑ j ∈ s, c j • alongCurve cov γ (J j) t := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨?_, ?_, fun t ↦ by simp⟩
        · simpa using TauCeti.Manifold.isJacobiFieldOn_zero (hJ ⟨0, by omega⟩).isGeodesicCurveOn
        · have hγ_c : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ :=
            ((Bundle.contMDiff_proj (TangentSpace (𝓡 n)) (IB := 𝓡 n) (n := ∞)).comp
              (hJ_cmd ⟨0, by omega⟩))
          exact fun t ↦
            (((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 n))).comp hγ_c)
              t).congr_of_eventuallyEq
              (Eventually.of_forall fun r ↦ by simp [Bundle.zeroSection, TotalSpace.mk'])
      | @insert a s ha ih =>
        obtain ⟨hJs, hcs, hDs⟩ := ih
        have hJa := (hJ a).const_smul (c a)
        have hca := (contMDiff_const (c := c a)).smul_totalSpace (hJ_cmd a)
        refine ⟨(hJa.add hJs).congr (fun r _ ↦ by simp [Finset.sum_insert ha]),
          fun t ↦ ((hca.add_sectionAlong hcs) t).congr_of_eventuallyEq
            (Eventually.of_forall fun r ↦ by simp [Finset.sum_insert ha]),
          fun t ↦ ?_⟩
        have hadd := alongCurve_add cov γ (fun r ↦ c a • J a r) (fun r ↦ ∑ j ∈ s, c j • J j r)
          (TauCeti.Manifold.differentiableWithinAt_sectionCoord γ _
            ((hca t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
            (FiberBundle.mem_baseSet_trivializationAt _ _ _) |> differentiableWithinAt_univ.mp)
          (TauCeti.Manifold.differentiableWithinAt_sectionCoord γ _
            ((hcs t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
            (FiberBundle.mem_baseSet_trivializationAt _ _ _) |> differentiableWithinAt_univ.mp)
        have hcongr := alongCurve_congr cov γ (fun r ↦ ∑ j ∈ insert a s, c j • J j r) (t := t)
          (Eventually.of_forall fun r ↦ Finset.sum_insert ha (f := fun j ↦ c j • J j r))
        rw [hcongr, hadd, alongCurve_const_smul, hDs t, Finset.sum_insert ha]
    exact hind Finset.univ
  -- Symmetric operator matrix `U k l := ⟪D_t (K k) t₀, K l t₀⟫`:
  let U_mat : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun k l ↦ ⟪alongCurve cov γ (K k) t₀, K l t₀⟫
  have hU_entry : ∀ a b : Fin n, U_mat a b =
      ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        C_mat a j₁ * C_mat b j₂ * ⟪alongCurve cov γ (J j₁) t₀, J j₂ t₀⟫ := by
    intro a b
    obtain ⟨_, _, hDa⟩ := hlin_jacobi (fun j ↦ C_mat a j)
    dsimp only [U_mat, Matrix.of_apply]
    have hKa : alongCurve cov γ (K a) t₀ =
        ∑ j₁ : Fin n, C_mat a j₁ • alongCurve cov γ (J j₁) t₀ := hDa t₀
    have hKb : K b t₀ = ∑ j₂ : Fin n, C_mat b j₂ • J j₂ t₀ := rfl
    rw [hKa, hKb, sum_inner]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hU_herm : U_mat.IsHermitian := by
    ext k l
    simp only [Matrix.conjTranspose_apply, star_trivial]
    rw [hU_entry l k, hU_entry k l, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [hwronsk t₀ j₂ j₁, real_inner_comm (alongCurve cov γ (J j₁) t₀) (J j₂ t₀)]
    ring
  let E_eig : OrthonormalBasis (Fin n) ℝ (EucN n) := hU_herm.eigenvectorBasis
  let μ_eig : Fin n → ℝ := hU_herm.eigenvalues
  let M_tot : Matrix (Fin n) (Fin n) ℝ := (Matrix.of fun a k ↦ E_eig a k) * C_mat
  let K_rot : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (γ t) :=
    fun a t ↦ ∑ j : Fin n, M_tot a j • J j t
  have hK_rot_eq : ∀ (a : Fin n) (t : ℝ), K_rot a t = ∑ k : Fin n, E_eig a k • K k t := by
    intro a t
    dsimp only [K_rot, K, M_tot, Matrix.mul_apply, Matrix.of_apply]
    simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  have hK_rot_onb : Orthonormal ℝ (fun a ↦ K_rot a t₀) := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [hK_rot_eq a t₀, hK_rot_eq b t₀]
    simp_rw [hK_t₀]
    rw [sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp E_onb.orthonormal]
    have hcollapse : ∑ x : Fin n, ∑ y : Fin n, E_eig a x * (E_eig b y * if x = y then 1 else 0) =
        ⟪E_eig a, E_eig b⟫ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hcollapse, orthonormal_iff_ite.mp E_eig.orthonormal]
  let B_rot_onb : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) (γ t₀)) :=
    OrthonormalBasis.mk hK_rot_onb (by
      rw [← LinearIndependent.span_eq_top_of_card_eq_finrank hK_rot_onb.linearIndependent
        (by simp [hdim_t₀])])
  have hB_rot_apply : ∀ a : Fin n, B_rot_onb a = K_rot a t₀ := fun a ↦ by simp [B_rot_onb]
  -- Diagonal property `⟪D_t (K_rot a) t₀, K_rot b t₀⟫ = if a = b then μ_eig a else 0`:
  have hU_rot_diag : ∀ a b : Fin n,
      ⟪alongCurve cov γ (K_rot a) t₀, K_rot b t₀⟫ = if a = b then μ_eig a else 0 := by
    intro a b
    obtain ⟨_, _, hDa⟩ := hlin_jacobi (fun j ↦ M_tot a j)
    have hDa_K : alongCurve cov γ (K_rot a) t₀ =
        ∑ k : Fin n, E_eig a k • alongCurve cov γ (K k) t₀ := by
      dsimp only [K_rot]
      rw [hDa t₀]
      simp only [M_tot, Matrix.mul_apply, Matrix.of_apply, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.smul_sum]
      congr 1
      exact ((hlin_jacobi fun j ↦ C_mat k j).2.2 t₀).symm
    rw [hDa_K, hK_rot_eq b t₀, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
    have hmulVec := hU_herm.mulVec_eigenvectorBasis a
    have hdot : ∑ k : Fin n, ∑ l : Fin n,
        E_eig a k * (E_eig b l * U_mat k l) =
        ∑ l : Fin n, E_eig b l * (U_mat.mulVec (E_eig a).ofLp l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsymm : U_mat k l = U_mat l k := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hU_herm l) k
      rw [hsymm]
      ring
    change ∑ k : Fin n, ∑ l : Fin n, E_eig a k * (E_eig b l * U_mat k l) = _
    rw [hdot, hmulVec]
    have hin : ∑ l : Fin n, E_eig b l * (μ_eig a • (E_eig a).ofLp) l =
        μ_eig a * ⟪E_eig b, E_eig a⟫ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hin, orthonormal_iff_ite.mp E_eig.orthonormal]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]
  -- Parseval on `B_rot_onb` gives `‖D_t (K_rot i) t₀‖ ^ 2 = (μ_eig i) ^ 2`!
  have hnorm_DK_sq : ∀ i : Fin n, ‖alongCurve cov γ (K_rot i) t₀‖ ^ 2 = (μ_eig i) ^ 2 := by
    intro i
    rw [← B_rot_onb.sum_sq_inner_right (alongCurve cov γ (K_rot i) t₀)]
    have hterm : ∀ x : Fin n,
        ⟪B_rot_onb x, alongCurve cov γ (K_rot i) t₀⟫ ^ 2 =
          if i = x then (μ_eig i) ^ 2 else 0 := fun x ↦ by
      rw [real_inner_comm, hB_rot_apply, hU_rot_diag i x]
      by_cases hix : i = x <;> simp [hix]
    simp_rw [hterm]
    simp
  -- Gram matrix `G_rot t` relates to `G_J t` by `(G_rot t).det = (M_tot.det ^ 2) * (G_J t).det`:
  let G_rot : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Matrix.gram ℝ (fun a ↦ K_rot a t)
  have hG_rot_det : ∀ t : ℝ, (G_rot t).det = M_tot.det ^ 2 * (G_J t).det := fun t ↦ by
    have hmat : G_rot t = M_tot * G_J t * M_tot.transpose := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, G_rot, G_J, Matrix.gram_apply, K_rot]
      rw [sum_inner]
      have hlhs : ∑ j₁ : Fin n, ⟪M_tot a j₁ • J j₁ t, ∑ j₂ : Fin n, M_tot b j₂ • J j₂ t⟫ =
          ∑ j₁ : Fin n, ∑ j₂ : Fin n, M_tot a j₁ * ⟪J j₁ t, J j₂ t⟫ * M_tot b j₂ := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
      have hrhs : ∑ j₂ : Fin n, (∑ j₁ : Fin n, M_tot a j₁ * ⟪J j₁ t, J j₂ t⟫) * M_tot b j₂ =
          ∑ j₂ : Fin n, ∑ j₁ : Fin n, M_tot a j₁ * ⟪J j₁ t, J j₂ t⟫ * M_tot b j₂ :=
        Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_mul _ _ _
      exact (hlhs.trans Finset.sum_comm).trans hrhs.symm
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hG_rot_t₀ : G_rot t₀ = 1 := by
    ext a b
    simp [G_rot, Matrix.gram_apply, Matrix.one_apply, orthonormal_iff_ite.mp hK_rot_onb]
  have hM_det_inv : M_tot.det ^ 2 * (G_J t₀).det = 1 := by
    have h := hG_rot_det t₀
    rwa [hG_rot_t₀, Matrix.det_one, eq_comm] at h
  -- Reduce `deriv (deriv f) t₀ ≤ 0` to `deriv (deriv f_rot) t₀ ≤ 0` (`f_rot = det ^ α`):
  let f_rot : ℝ → ℝ := fun t ↦ ((G_rot t).det) ^ α
  have hf_scale : ∀ᶠ t : ℝ in 𝓝 t₀, f t = f t₀ * f_rot t := by
    have hev_pos : ∀ᶠ t : ℝ in 𝓝 t₀, 0 < (G_J t).det :=
      hdet_cd.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (hdet_pos t₀ ht₀))
    have hM_pos : 0 < M_tot.det ^ 2 := by nlinarith [hdet_pos t₀ ht₀, hM_det_inv]
    filter_upwards [hev_pos] with t ht_pos
    dsimp only [f, f_rot]
    rw [hG_rot_det t, Real.mul_rpow hM_pos.le ht_pos.le, ← mul_assoc,
      ← Real.mul_rpow (hdet_pos t₀ ht₀).le hM_pos.le, mul_comm (G_J t₀).det, hM_det_inv,
      Real.one_rpow, one_mul]
  have hf_rot_cd : ContDiffAt ℝ 2 f_rot t₀ := by
    have hdet_rot_cd : ContDiff ℝ ∞ (fun t ↦ (G_rot t).det) := by
      have hfn : (fun t ↦ (G_rot t).det) = fun t ↦ M_tot.det ^ 2 * (G_J t).det :=
        funext hG_rot_det
      rw [hfn]
      exact contDiff_const.mul hdet_cd
    have hdet_rot_t₀ : (G_rot t₀).det = 1 := by rw [hG_rot_t₀, Matrix.det_one]
    exact ((Real.contDiffAt_rpow_const_of_ne (by rw [hdet_rot_t₀]; exact one_ne_zero)).comp t₀
      hdet_rot_cd.contDiffAt).of_le (by simp)
  have hf_deriv2_eq : deriv (deriv f) t₀ = f t₀ * deriv (deriv f_rot) t₀ := by
    have h1 : deriv f =ᶠ[𝓝 t₀] fun t ↦ f t₀ * deriv f_rot t := by
      have hev_d : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ f_rot t :=
        (hf_rot_cd.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by simp)
      have hev_eq : ∀ᶠ t in 𝓝 t₀, f =ᶠ[𝓝 t] fun s ↦ f t₀ * f_rot s := hf_scale.eventually_nhds
      filter_upwards [hev_d, hev_eq] with t hdt heq
      rw [heq.deriv_eq, (hdt.hasDerivAt.const_mul (f t₀)).deriv]
    have hd_rot2 : DifferentiableAt ℝ (deriv f_rot) t₀ :=
      (hf_rot_cd.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [h1.deriv_eq, (hd_rot2.hasDerivAt.const_mul (f t₀)).deriv]
  rw [hf_deriv2_eq]
  refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (hdet_pos t₀ ht₀).le _) ?_
  -- Compare `(G_rot t).det` with the diagonal product `P_diag t := ∏ i, G_rot t i i` at `t₀`:
  let P_diag : ℝ → ℝ := fun t ↦ ∏ i : Fin n, G_rot t i i
  have hG_rot_entry_cd : ∀ a b : Fin n, ContDiff ℝ ∞ (fun t ↦ G_rot t a b) := fun a b ↦
    contMDiff_iff_contDiff.mp
      (ContMDiff.inner_bundle (IB := 𝓡 n) (F := EucN n) (E := TangentSpace (𝓡 n)) (b := γ)
        (hlin_jacobi fun j ↦ M_tot a j).2.1 (hlin_jacobi fun j ↦ M_tot b j).2.1)
  have hG_rot_entry_deriv : ∀ a b : Fin n,
      deriv (fun t ↦ G_rot t a b) t₀ = if a = b then 2 * μ_eig a else 0 := by
    intro a b
    have hm := isMetricCompatible_leviCivitaConnection (I := 𝓡 n) (M := M)
    have hca := (hlin_jacobi fun j ↦ M_tot a j).2.1
    have hcb := (hlin_jacobi fun j ↦ M_tot b j).2.1
    have hγ_md : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 n) γ univ t₀ :=
      (((Bundle.contMDiff_proj (TangentSpace (𝓡 n)) (IB := 𝓡 n) (n := ∞)).comp hca t₀)
        |>.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    have hd := hm.hasDerivWithinAt_inner_alongCurveWithin hγ_md
      (TauCeti.Manifold.differentiableWithinAt_sectionCoord γ _
        ((hca t₀).mdifferentiableAt (by simp)).mdifferentiableWithinAt
        (FiberBundle.mem_baseSet_trivializationAt _ _ _))
      (TauCeti.Manifold.differentiableWithinAt_sectionCoord γ _
        ((hcb t₀).mdifferentiableAt (by simp)).mdifferentiableWithinAt
        (FiberBundle.mem_baseSet_trivializationAt _ _ _))
    rw [hasDerivWithinAt_univ, alongCurveWithin_univ, alongCurveWithin_univ] at hd
    dsimp only [G_rot, Matrix.gram_apply]
    rw [hd.deriv, real_inner_comm (alongCurve cov γ (K_rot b) t₀) (K_rot a t₀),
      hU_rot_diag a b, hU_rot_diag b a]
    by_cases hab : a = b
    · subst hab; simp; ring
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]
  -- Every non-identity permutation in `det (G_rot t)` has zero 1st and 2nd derivative at `t₀`:
  let D_diff : ℝ → ℝ := fun t ↦ (G_rot t).det - P_diag t
  have hD_diff_zero : D_diff t₀ = 0 ∧ deriv D_diff t₀ = 0 ∧ deriv (deriv D_diff) t₀ = 0 := by
    have hperm_zero : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 →
        (fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G_rot t (σ i) i) t₀ = 0 ∧
        deriv (fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G_rot t (σ i) i) t₀ = 0 ∧
        deriv (deriv fun t ↦
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G_rot t (σ i) i) t₀ = 0 := by
      intro σ hσ
      have hex : ∃ i₀ : Fin n, σ i₀ ≠ i₀ := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.ext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      let i₁ : Fin n := σ.symm i₀
      have hi₁_ne_i₀ : i₁ ≠ i₀ := fun h ↦ hi₀ (by
        have h1 : σ i₁ = σ i₀ := congrArg σ h
        have h2 : σ i₁ = i₀ := Equiv.apply_symm_apply σ i₀
        exact h1.symm.trans h2)
      have hσ_i₁ : σ i₁ ≠ i₁ := fun h ↦ hi₁_ne_i₀ (by
        have h2 : σ i₁ = i₀ := Equiv.apply_symm_apply σ i₀
        exact h.symm.trans h2)
      let u_fn : ℝ → ℝ := fun t ↦ G_rot t (σ i₀) i₀
      let R_fn : ℝ → ℝ := fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i ∈ Finset.univ.erase i₀, G_rot t (σ i) i
      have hprod_eq :
          (fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G_rot t (σ i) i) =
            fun t ↦ u_fn t * R_fn t := by
        funext t
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ G_rot t (σ i) i) (Finset.mem_univ i₀)]
        dsimp only [u_fn, R_fn]
        ring
      have hu0 : u_fn t₀ = 0 := by simp [u_fn, hG_rot_t₀, hi₀]
      have hu1 : deriv u_fn t₀ = 0 := by simp [u_fn, hG_rot_entry_deriv (σ i₀) i₀, hi₀]
      have hR0 : R_fn t₀ = 0 := by
        dsimp only [R_fn]
        have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hi₁_ne_i₀, Finset.mem_univ _⟩
        rw [Finset.prod_eq_zero hi₁_mem (by simp [hG_rot_t₀, hσ_i₁]), mul_zero]
      have hR_cd : ContDiffAt ℝ 2 R_fn t₀ := by
        have hprod_cd : ContDiff ℝ ∞ (fun t ↦ ∏ i ∈ Finset.univ.erase i₀, G_rot t (σ i) i) :=
          contDiff_prod fun i _ ↦ hG_rot_entry_cd (σ i) i
        exact (contDiff_const.mul hprod_cd).contDiffAt.of_le (by simp)
      obtain ⟨hd1, hd2⟩ := deriv_and_deriv2_mul_eq_zero_of_double_zero
        ((hG_rot_entry_cd (σ i₀) i₀).contDiffAt.of_le (by simp)) hR_cd hu0 hu1 hR0
      rw [hprod_eq]
      exact ⟨by simp [hu0], hd1, hd2⟩
    have hD_eq : D_diff = fun t ↦ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G_rot t (σ i) i := by
      funext t
      dsimp only [D_diff, P_diag]
      rw [Matrix.det_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 1)]
      simp [Units.smul_def, zsmul_eq_mul]
    rw [hD_eq]
    have hsum_zero : ∀ s : Finset (Equiv.Perm (Fin n)),
        (1 : Equiv.Perm (Fin n)) ∉ s →
        let S_fn := fun t ↦ ∑ σ ∈ s,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G_rot t (σ i) i
        ContDiff ℝ ∞ S_fn ∧ S_fn t₀ = 0 ∧ deriv S_fn t₀ = 0 ∧ deriv (deriv S_fn) t₀ = 0 := by
      intro s hs1
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨contDiff_const, by simp, by simp, by simp⟩
      | @insert σ s hσs ih =>
        have hσ_ne1 : σ ≠ 1 := fun h ↦ hs1 (h ▸ Finset.mem_insert_self σ s)
        have hs1' : (1 : Equiv.Perm (Fin n)) ∉ s := fun h ↦ hs1 (Finset.mem_insert_of_mem h)
        obtain ⟨hS_cd, hS0, hS1, hS2⟩ := ih hs1'
        obtain ⟨h0, h1, h2⟩ := hperm_zero σ hσ_ne1
        let g_σ := fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G_rot t (σ i) i
        have hg_cd : ContDiff ℝ ∞ g_σ :=
          contDiff_const.mul (contDiff_prod fun i _ ↦ hG_rot_entry_cd (σ i) i)
        have hadd_eq : (fun t ↦ ∑ τ ∈ insert σ s,
            ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, G_rot t (τ i) i) =
            fun t ↦ g_σ t +
              ∑ τ ∈ s, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, G_rot t (τ i) i :=
          funext fun t ↦ Finset.sum_insert hσs
        rw [hadd_eq]
        have hd1_ev : deriv (fun t ↦ g_σ t +
            ∑ τ ∈ s, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, G_rot t (τ i) i) =
            fun t ↦ deriv g_σ t + deriv (fun r ↦
              ∑ τ ∈ s, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, G_rot r (τ i) i) t :=
          funext fun t ↦ ((hg_cd.differentiable (by simp) t).hasDerivAt.add
            (hS_cd.differentiable (by simp) t).hasDerivAt).deriv
        have hd2_at : deriv (fun t ↦ deriv g_σ t +
            deriv (fun r ↦ ∑ τ ∈ s,
              ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, G_rot r (τ i) i) t) t₀ =
            deriv (deriv g_σ) t₀ + deriv (deriv fun r ↦
              ∑ τ ∈ s, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, G_rot r (τ i) i) t₀ :=
          (((hg_cd.contDiffAt.derivWithin (m := 1) (by simp)).differentiableAt
            one_ne_zero).hasDerivAt.add
            ((hS_cd.contDiffAt.derivWithin (m := 1) (by simp)).differentiableAt
              one_ne_zero).hasDerivAt).deriv
        refine ⟨hg_cd.add hS_cd, by simp [g_σ, h0, hS0], ?_, ?_⟩
        · rw [congrFun hd1_ev t₀, h1, hS1, add_zero]
        · rw [hd1_ev, hd2_at, h2, hS2, add_zero]
    obtain ⟨_, h0, h1, h2⟩ := hsum_zero _ (Finset.notMem_erase 1 _)
    exact ⟨h0, h1, h2⟩
  -- Therefore `deriv (deriv f_rot) t₀ = deriv (deriv (fun t ↦ (P_diag t) ^ α)) t₀`!
  let f_diag : ℝ → ℝ := fun t ↦ (P_diag t) ^ α
  have hP_cd : ContDiff ℝ ∞ P_diag := contDiff_prod fun i _ ↦ hG_rot_entry_cd i i
  have hP_t₀ : P_diag t₀ = 1 := by simp [P_diag, hG_rot_t₀]
  have hdet_rot_cd : ContDiff ℝ ∞ (fun t ↦ (G_rot t).det) := by
    have hfn : (fun t ↦ (G_rot t).det) = fun t ↦ M_tot.det ^ 2 * (G_J t).det :=
      funext hG_rot_det
    rw [hfn]
    exact contDiff_const.mul hdet_cd
  have hdet_rot_t₀ : (G_rot t₀).det = 1 := by rw [hG_rot_t₀, Matrix.det_one]
  have hdet_eq_P : deriv (fun t ↦ (G_rot t).det) t₀ = deriv P_diag t₀ ∧
      deriv (deriv fun t ↦ (G_rot t).det) t₀ = deriv (deriv P_diag) t₀ := by
    have hsub1 : deriv D_diff = fun t ↦ deriv (fun r ↦ (G_rot r).det) t - deriv P_diag t :=
      funext fun t ↦ ((hdet_rot_cd.differentiable (by simp) t).hasDerivAt.sub
        (hP_cd.differentiable (by simp) t).hasDerivAt).deriv
    have hsub2 : deriv (deriv D_diff) t₀ =
        deriv (deriv fun r ↦ (G_rot r).det) t₀ - deriv (deriv P_diag) t₀ := by
      rw [hsub1]
      exact (((hdet_rot_cd.contDiffAt.derivWithin (m := 1) (by simp)).differentiableAt
        one_ne_zero).hasDerivAt.sub
        ((hP_cd.contDiffAt.derivWithin (m := 1) (by simp)).differentiableAt
          one_ne_zero).hasDerivAt).deriv
    have h1 := hD_diff_zero.2.1
    rw [congrFun hsub1 t₀] at h1
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp (hsub2 ▸ hD_diff_zero.2.2)⟩
  -- Chain-rule formula for `deriv (deriv (fun t ↦ u t ^ α)) t₀` when `u t₀ = 1`:
  have hrpow_deriv2 : ∀ {u : ℝ → ℝ}, ContDiff ℝ ∞ u → u t₀ = 1 →
      deriv (deriv fun t ↦ (u t) ^ α) t₀ =
        α * deriv (deriv u) t₀ + α * (α - 1) * (deriv u t₀) ^ 2 := by
    intro u hu hu1
    have hev_pos : ∀ᶠ t : ℝ in 𝓝 t₀, 0 < u t :=
      hu.continuous.continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by rw [hu1]; exact one_pos))
    have h1_ev : deriv (fun t ↦ (u t) ^ α) =ᶠ[𝓝 t₀]
        fun t ↦ α * (u t) ^ (α - 1) * deriv u t := by
      filter_upwards [hev_pos] with t ht
      exact ((hu.differentiable (by simp) t).hasDerivAt.rpow_const (Or.inl ht.ne')).deriv |>.trans
        (by ring)
    have hd_pow : HasDerivAt (fun t ↦ α * (u t) ^ (α - 1))
        (α * ((u t₀) ^ (α - 1 - 1) * (α - 1) * deriv u t₀)) t₀ :=
      (((hu.differentiable (by simp) t₀).hasDerivAt.rpow_const
        (Or.inl (by rw [hu1]; exact one_ne_zero))).const_mul α).congr_deriv (by ring)
    have hd_du : HasDerivAt (deriv u) (deriv (deriv u) t₀) t₀ :=
      ((hu.contDiffAt.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
    have hd_prod := (hd_pow.mul hd_du).congr_of_eventuallyEq h1_ev
    rw [hd_prod.deriv, hu1, Real.one_rpow, Real.one_rpow]
    ring
  rw [hrpow_deriv2 hdet_rot_cd hdet_rot_t₀, hdet_eq_P.1, hdet_eq_P.2, ← hrpow_deriv2 hP_cd hP_t₀]
  -- Now evaluate `deriv (deriv f_diag) t₀` via `f_diag t = exp (α * ∑ i, log (G_rot t i i))`:
  let L_sum : ℝ → ℝ := fun t ↦ ∑ i : Fin n, Real.log (G_rot t i i)
  have hev_Gpos : ∀ᶠ t : ℝ in 𝓝 t₀, ∀ i : Fin n, 0 < G_rot t i i := by
    rw [eventually_all]
    intro i
    exact (hG_rot_entry_cd i i).continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (by simp [hG_rot_t₀]))
  have hf_diag_exp : f_diag =ᶠ[𝓝 t₀] fun t ↦ Real.exp (α * L_sum t) := by
    filter_upwards [hev_Gpos] with t ht
    have hP_pos : 0 < P_diag t := Finset.prod_pos fun i _ ↦ ht i
    dsimp only [f_diag, P_diag, L_sum]
    rw [Real.rpow_def_of_pos hP_pos, Real.log_prod (fun i _ ↦ (ht i).ne'), mul_comm]
  have hL_i_cd : ∀ i : Fin n, ContDiffAt ℝ 2 (fun t ↦ Real.log (G_rot t i i)) t₀ := fun i ↦
    ((Real.contDiffAt_log.mpr (by simp [hG_rot_t₀])).comp t₀
      (hG_rot_entry_cd i i).contDiffAt).of_le (by simp)
  have hL_i_derivs : ∀ i : Fin n,
      deriv (fun t ↦ Real.log (G_rot t i i)) t₀ = 2 * μ_eig i ∧
      deriv (deriv fun t ↦ Real.log (G_rot t i i)) t₀ =
        -2 * (μ_eig i) ^ 2 -
          2 * ⟪cov.curvatureTensor (γ t₀) (K_rot i t₀)
            (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀)
            (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀), K_rot i t₀⟫ := by
    intro i
    have hJac_i := (hlin_jacobi fun j ↦ M_tot i j).1
    -- `G_rot t i i = ‖K_rot i t‖ ^ 2`:
    have hg_ii_eq : (fun t ↦ G_rot t i i) = fun t ↦ ‖K_rot i t‖ ^ 2 :=
      funext fun t ↦ by dsimp only [G_rot, Matrix.gram_apply]; exact real_inner_self_eq_norm_sq _
    have hg1_ev : ∀ t : ℝ, HasDerivAt (fun r ↦ G_rot r i i)
        (2 * ⟪alongCurve cov γ (K_rot i) t, K_rot i t⟫) t := fun t ↦ by
      rw [hg_ii_eq]
      simpa only [hasDerivWithinAt_univ, alongCurveWithin_univ] using
        hJac_i.hasDerivWithinAt_norm_sq (mem_univ t)
    have hg2 : HasDerivAt (deriv fun r ↦ G_rot r i i)
        (2 * (‖alongCurve cov γ (K_rot i) t₀‖ ^ 2 -
          ⟪cov.curvatureTensor (γ t₀) (K_rot i t₀)
            (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀)
            (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀), K_rot i t₀⟫)) t₀ := by
      have hd_pair := hJac_i.hasDerivWithinAt_inner_alongCurveWithin_self (mem_univ t₀)
      rw [hasDerivWithinAt_univ, alongCurveWithin_univ,
        TauCeti.Manifold.curveVelocityWithin_univ] at hd_pair
      exact (hd_pair.const_mul 2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp only
        rw [(hg1_ev t).deriv, ← alongCurveWithin_univ])
    have hg_t₀ : G_rot t₀ i i = 1 := by simp [hG_rot_t₀]
    have hg1_t₀ : deriv (fun r ↦ G_rot r i i) t₀ = 2 * μ_eig i :=
      (hG_rot_entry_deriv i i).trans (by simp)
    have hlog1_ev : deriv (fun t ↦ Real.log (G_rot t i i)) =ᶠ[𝓝 t₀]
        fun t ↦ deriv (fun r ↦ G_rot r i i) t * (G_rot t i i)⁻¹ := by
      filter_upwards [hev_Gpos] with t ht
      rw [((hg1_ev t).log (ht i).ne').deriv, ← (hg1_ev t).deriv, div_eq_mul_inv]
    have hd_inv : HasDerivAt (fun t ↦ (G_rot t i i)⁻¹)
        (-(deriv (fun r ↦ G_rot r i i) t₀) / (G_rot t₀ i i) ^ 2) t₀ :=
      (hg1_ev t₀).inv (by rw [hg_t₀]; exact one_ne_zero) |>.congr_deriv (by rw [(hg1_ev t₀).deriv])
    have hd_log2 := (hg2.mul hd_inv).congr_of_eventuallyEq hlog1_ev
    refine ⟨by rw [hlog1_ev.eq_of_nhds, hg1_t₀, hg_t₀, inv_one, mul_one], ?_⟩
    rw [hd_log2.deriv, hg_t₀, hg1_t₀, hnorm_DK_sq i]
    ring
  -- Sum over `i : Fin n` to get `deriv L_sum t₀` and `deriv (deriv L_sum) t₀`:
  have hL_sum_derivs : ContDiffAt ℝ 2 L_sum t₀ ∧ L_sum t₀ = 0 ∧
      deriv L_sum t₀ = 2 * ∑ i : Fin n, μ_eig i ∧
      deriv (deriv L_sum) t₀ =
        -2 * (∑ i : Fin n, (μ_eig i) ^ 2) -
          2 * cov.ricciTensor (γ t₀) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀)
            (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀) := by
    have hsum_ind : ∀ s : Finset (Fin n),
        let Ls := fun t ↦ ∑ i ∈ s, Real.log (G_rot t i i)
        ContDiffAt ℝ 2 Ls t₀ ∧ Ls t₀ = 0 ∧
          deriv Ls t₀ = ∑ i ∈ s, 2 * μ_eig i ∧
          deriv (deriv Ls) t₀ = ∑ i ∈ s,
            (-2 * (μ_eig i) ^ 2 -
              2 * ⟪cov.curvatureTensor (γ t₀) (K_rot i t₀)
                (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀)
                (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀), K_rot i t₀⟫) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨contDiffAt_const, by simp, by simp, by simp⟩
      | @insert a s ha ih =>
        obtain ⟨hcd_s, h0_s, h1_s, h2_s⟩ := ih
        have hcd_a := hL_i_cd a
        obtain ⟨h1_a, h2_a⟩ := hL_i_derivs a
        have h0_a : Real.log (G_rot t₀ a a) = 0 := by simp [hG_rot_t₀]
        have hfn_eq : (fun t ↦ ∑ i ∈ insert a s, Real.log (G_rot t i i)) =
            fun t ↦ Real.log (G_rot t a a) + ∑ i ∈ s, Real.log (G_rot t i i) :=
          funext fun t ↦ Finset.sum_insert ha
        rw [hfn_eq]
        have hd1_ev :
            deriv (fun t ↦ Real.log (G_rot t a a) + ∑ i ∈ s, Real.log (G_rot t i i)) =ᶠ[𝓝 t₀]
              fun t ↦ deriv (fun r ↦ Real.log (G_rot r a a)) t +
                deriv (fun r ↦ ∑ i ∈ s, Real.log (G_rot r i i)) t := by
          filter_upwards [(hcd_a.eventually (by simp)).mono fun _ ht ↦
              ht.differentiableAt (by simp),
            (hcd_s.eventually (by simp)).mono fun _ ht ↦
              ht.differentiableAt (by simp)] with t hta hts
          exact (hta.hasDerivAt.add hts.hasDerivAt).deriv
        have hd2_at : deriv (deriv fun t ↦ Real.log (G_rot t a a) +
            ∑ i ∈ s, Real.log (G_rot t i i)) t₀ =
            deriv (deriv fun r ↦ Real.log (G_rot r a a)) t₀ +
              deriv (deriv fun r ↦ ∑ i ∈ s, Real.log (G_rot r i i)) t₀ := by
          rw [hd1_ev.deriv_eq]
          exact (((hcd_a.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt.add
            ((hcd_s.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt).deriv
        refine ⟨hcd_a.add hcd_s, by simp [h0_a, h0_s], ?_, ?_⟩
        · rw [hd1_ev.eq_of_nhds, h1_a, h1_s, Finset.sum_insert ha]
        · rw [hd2_at, h2_a, h2_s, Finset.sum_insert ha]
    obtain ⟨hcd, h0, h1, h2⟩ := hsum_ind Finset.univ
    refine ⟨hcd, h0, h1.trans (Finset.mul_sum _ _ _).symm, ?_⟩
    rw [h2, cov.ricciTensor_eq_sum_inner (γ t₀) B_rot_onb]
    simp_rw [hB_rot_apply, real_inner_comm (K_rot _ t₀)]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  obtain ⟨hL_cd, hL0, hL1, hL2⟩ := hL_sum_derivs
  -- Differentiate `t ↦ Real.exp (α * L_sum t)` twice at `t₀`:
  have hexp_deriv2 : deriv (deriv f_diag) t₀ =
      α * deriv (deriv L_sum) t₀ + α ^ 2 * (deriv L_sum t₀) ^ 2 := by
    have h1_ev : deriv (fun t ↦ Real.exp (α * L_sum t)) =ᶠ[𝓝 t₀]
        fun t ↦ Real.exp (α * L_sum t) * (α * deriv L_sum t) := by
      filter_upwards [(hL_cd.eventually (by simp)).mono fun _ ht ↦
        ht.differentiableAt (by simp)] with t ht
      exact ((ht.hasDerivAt.const_mul α).exp).deriv
    have hd_exp1 : HasDerivAt (fun t ↦ Real.exp (α * L_sum t))
        (Real.exp (α * L_sum t₀) * (α * deriv L_sum t₀)) t₀ :=
      (((hL_cd.of_le (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt.const_mul α).exp
    have hd_dL : HasDerivAt (fun t ↦ α * deriv L_sum t)
        (α * deriv (deriv L_sum) t₀) t₀ :=
      (((hL_cd.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt).const_mul α
    have hd_prod := (hd_exp1.mul hd_dL).congr_of_eventuallyEq h1_ev
    have heq2 : deriv (deriv f_diag) t₀ =
        deriv (deriv fun t ↦ Real.exp (α * L_sum t)) t₀ := by
      have hd_ev : deriv f_diag =ᶠ[𝓝 t₀] deriv fun t ↦ Real.exp (α * L_sum t) :=
        hf_diag_exp.eventually_nhds.mono fun _ ht ↦ Filter.EventuallyEq.deriv_eq ht
      exact hd_ev.deriv_eq
    rw [heq2, hd_prod.deriv, hL0, mul_zero, Real.exp_zero]
    ring
  rw [hexp_deriv2, hL1, hL2]
  -- Conclude `≤ 0` from `hric ≥ 0`, Cauchy–Schwarz `(∑ μ_i)^2 ≤ n * ∑ μ_i^2`, and `n ≤ N'`:
  have hric_nn := hric (γ t₀) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀)
  have hcs : (∑ i : Fin n, μ_eig i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (μ_eig i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ)) μ_eig
    simpa using h
  have hN_inv : (N')⁻¹ * ((N')⁻¹ * (n : ℝ)) ≤ (N')⁻¹ := by
    have hdiv_le : (N')⁻¹ * (n : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hN'_pos, mul_one]
      exact hN'
    exact mul_le_of_le_one_right (inv_nonneg.mpr hN'_pos.le) hdiv_le
  dsimp only [α]
  have hrewrite : (2 * N')⁻¹ * (-2 * ∑ i : Fin n, μ_eig i ^ 2 -
        2 * cov.ricciTensor (γ t₀) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀)
          (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀)) +
      ((2 * N')⁻¹) ^ 2 * (2 * ∑ i : Fin n, μ_eig i) ^ 2 =
      -(N')⁻¹ * (∑ i : Fin n, μ_eig i ^ 2) -
        (N')⁻¹ * cov.ricciTensor (γ t₀) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀)
          (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀) +
        (N')⁻¹ * (N')⁻¹ * (∑ i : Fin n, μ_eig i) ^ 2 := by
    field_simp [hN'_pos.ne']
  rw [hrewrite]
  have hstep1 : (N')⁻¹ * (N')⁻¹ * (∑ i : Fin n, μ_eig i) ^ 2 ≤
      (N')⁻¹ * ((N')⁻¹ * (n : ℝ)) * ∑ i : Fin n, μ_eig i ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcs (mul_nonneg (inv_nonneg.mpr hN'_pos.le)
      (inv_nonneg.mpr hN'_pos.le))
    linarith
  have hstep2 : (N')⁻¹ * ((N')⁻¹ * (n : ℝ)) * ∑ i : Fin n, μ_eig i ^ 2 ≤
      (N')⁻¹ * ∑ i : Fin n, μ_eig i ^ 2 :=
    mul_le_mul_of_nonneg_right hN_inv (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hric_term : 0 ≤ (N')⁻¹ * cov.ricciTensor (γ t₀)
      (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t₀) :=
    mul_nonneg (inv_nonneg.mpr hN'_pos.le) hric_nn
  linarith

end RiccatiConcavity

/-! ### 5. Sard Nullity, Global Change of Variables, and Unconditional `CD(0, d - 1)` -/

section GlobalCDProof

/-- Pointwise `ℝ≥0∞` Rényi integrand bound at curvature `K = 0` from Jacobi concavity
`(1 - t) + t * j₁ ^ (N'⁻¹) ≤ j_t ^ (N'⁻¹)`. -/
private theorem ennreal_pointwise_renyi_zero_bound {N' t r₀ j_t j₁ : ℝ}
    (_hN'0 : 0 < N') (ht0 : 0 < t) (ht1 : t < 1)
    (hr₀ : 0 < r₀) (hjt : 0 < j_t) (hj₁ : 0 < j₁)
    (hconc : (1 - t) + t * j₁ ^ (N'⁻¹) ≤ j_t ^ (N'⁻¹)) :
    ENNReal.ofReal r₀ *
        (ENNReal.ofReal (1 - t) * ENNReal.ofReal r₀ ^ (-N'⁻¹) +
          ENNReal.ofReal t * (ENNReal.ofReal r₀ / ENNReal.ofReal j₁) ^ (-N'⁻¹)) ≤
      ENNReal.ofReal j_t *
        ((ENNReal.ofReal r₀ / ENNReal.ofReal j_t) *
          (ENNReal.ofReal r₀ / ENNReal.ofReal j_t) ^ (-N'⁻¹)) := by
  have ht1' : 0 < 1 - t := sub_pos.mpr ht1
  have hdiv_rpow : ∀ {j : ℝ}, 0 < j →
      (ENNReal.ofReal r₀ / ENNReal.ofReal j) ^ (-N'⁻¹) =
        ENNReal.ofReal (r₀ ^ (-N'⁻¹) * j ^ (N'⁻¹)) := by
    intro j hj
    rw [← ENNReal.ofReal_div_of_pos hj, ENNReal.ofReal_rpow_of_pos (div_pos hr₀ hj)]
    congr 1
    rw [div_eq_mul_inv, Real.mul_rpow hr₀.le (inv_nonneg.mpr hj.le), Real.inv_rpow hj.le,
      ← Real.rpow_neg hj.le, neg_neg]
  have hlhs : ENNReal.ofReal r₀ *
        (ENNReal.ofReal (1 - t) * ENNReal.ofReal r₀ ^ (-N'⁻¹) +
          ENNReal.ofReal t * (ENNReal.ofReal r₀ / ENNReal.ofReal j₁) ^ (-N'⁻¹)) =
      ENNReal.ofReal (r₀ * r₀ ^ (-N'⁻¹) * ((1 - t) + t * j₁ ^ (N'⁻¹))) := by
    rw [ENNReal.ofReal_rpow_of_pos hr₀, hdiv_rpow hj₁,
      ← ENNReal.ofReal_mul ht1'.le, ← ENNReal.ofReal_mul ht0.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hr₀.le]
    congr 1
    ring
  have hrhs : ENNReal.ofReal j_t *
        ((ENNReal.ofReal r₀ / ENNReal.ofReal j_t) *
          (ENNReal.ofReal r₀ / ENNReal.ofReal j_t) ^ (-N'⁻¹)) =
      ENNReal.ofReal (r₀ * r₀ ^ (-N'⁻¹) * j_t ^ (N'⁻¹)) := by
    rw [hdiv_rpow hjt, ← ENNReal.ofReal_div_of_pos hjt,
      ← ENNReal.ofReal_mul (div_nonneg hr₀.le hjt.le),
      ← ENNReal.ofReal_mul hjt.le]
    congr 1
    field_simp [hjt.ne']
  rw [hlhs, hrhs]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hconc (by positivity))

private theorem measurable_indicator_of_measurable_domRestrict {X : Type*} [MeasurableSpace X]
    {s : Set X} (hs : MeasurableSet s) {f : X → ℝ} (hf : Measurable (s.domRestrict f)) :
    Measurable (s.indicator f) := by
  intro A hA
  classical
  have hpre : s.indicator f ⁻¹' A =
      Subtype.val '' (s.domRestrict f ⁻¹' A) ∪ (if (0 : ℝ) ∈ A then sᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hpre]
  refine MeasurableSet.union
    ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr (hf hA)) ?_
  split_ifs
  · exact hs.compl
  · exact MeasurableSet.empty

section ManifoldCD

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
  [Nonempty M] [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Construction of the optimal dynamic plan `η` on `C(unitInterval, M)` from `mccannRiemMap`. -/
private theorem riemannian_dynamic_plan [SecondCountableTopology M]
    {φ : M → ℝ} (hφ : Continuous φ)
    {μ₀ μ₁ : ProbabilityMeasure M}
    {q : Measure (M × M)}
    (hq_opt : TauCeti.IsOptimalCoupling
      (fun z : M × M ↦ edist z.1 z.2 ^ (2 : ℝ))
      q (μ₀ : Measure M) (μ₁ : Measure M))
    (hq_eq_graph : q = (μ₀ : Measure M).map
      (fun x ↦ (x, mccannRiemMap n φ 1 x)))
    (_hν₁_eq_map : (μ₁ : Measure M) =
      (μ₀ : Measure M).map (mccannRiemMap n φ 1))
    {S_inv : Set M}
    (hν₀_Sinv_compl : (μ₀ : Measure M) S_invᶜ = 0)
    (hS_dist : ∀ x ∈ S_inv,
      dist x (mccannRiemMap n φ 1 x) = ‖TauCeti.Manifold.mgradient (𝓡 n) φ x‖) :
    ∃ η : Measure C(unitInterval, M),
      η.IsQuadraticOptimalDynamicPlan μ₀ μ₁ ∧
      η.endpointLaw = q ∧
      ∀ t : unitInterval, η.timeMarginal t = (μ₀ : Measure M).map (mccannRiemMap n φ (t : ℝ)) := by
  let _ : MeasurableSpace (TangentBundle (𝓡 n) M) := borel _
  have _ : BorelSpace (TangentBundle (𝓡 n) M) := ⟨rfl⟩
  set ν₀ : Measure M := (μ₀ : Measure M)
  set ν₁ : Measure M := (μ₁ : Measure M)
  have : IsProbabilityMeasure ν₀ := inferInstance
  have : IsProbabilityMeasure ν₁ := inferInstance
  -- Joint continuity of `(z, r) ↦ exp z.proj (-(r.1 • z.2))`:
  have hsmul_cmd : ContMDiff ((𝓡 n).tangent.prod 𝓘(ℝ, ℝ)) (𝓡 n).tangent ∞
      (fun p : TangentBundle (𝓡 n) M × ℝ ↦ TotalSpace.mk' (EucN n) p.1.proj ((-p.2) • p.1.2)) :=
    (contMDiff_snd.neg).smul_totalSpace contMDiff_fst
  have hin_prod : Continuous (fun p : TangentBundle (𝓡 n) M × unitInterval ↦
      (p.1, (p.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hexp_cont : Continuous (fun p : TangentBundle (𝓡 n) M × unitInterval ↦
      TauCeti.Manifold.riemannianExp (𝓡 n) M p.1.proj (-(p.2.1 • p.1.2))) := by
    have hc := (contMDiff_riemannianExp_tangentBundle_compact.comp hsmul_cmd).continuous.comp
      hin_prod
    exact hc.congr fun p ↦ by simp [neg_smul]
  let pairToPath : C(TangentBundle (𝓡 n) M, C(unitInterval, M)) :=
    ContinuousMap.curry ⟨_, hexp_cont⟩
  let pathOf : M → C(unitInterval, M) := fun x ↦
    pairToPath (TotalSpace.mk' (EucN n) x (TauCeti.Manifold.mgradient (𝓡 n) φ x))
  have hm_pathOf : Measurable pathOf :=
    pairToPath.continuous.measurable.comp (measurable_mgradient_of_continuous hφ)
  have hpathOf_apply : ∀ (x : M) (r : unitInterval), pathOf x r = mccannRiemMap n φ (r : ℝ) x :=
    fun _ _ ↦ rfl
  set η : Measure C(unitInterval, M) := ν₀.map pathOf
  have hη_geod : ∀ᵐ γ_p ∂η, γ_p ∈ TauCeti.geodesicPaths M := by
    refine (ae_map_iff (p := fun γ_p ↦ γ_p ∈ TauCeti.geodesicPaths M)
      hm_pathOf.aemeasurable TauCeti.isClosed_geodesicPaths.measurableSet).mpr ?_
    filter_upwards [ae_iff.mpr hν₀_Sinv_compl] with x hx
    rw [TauCeti.mem_geodesicPaths_iff]
    intro s t
    rw [hpathOf_apply x s, hpathOf_apply x t, hpathOf_apply x 0, hpathOf_apply x 1]
    set v₀ : TangentSpace (𝓡 n) x := -TauCeti.Manifold.mgradient (𝓡 n) φ x
    have hd_v₀ : dist x (TauCeti.Manifold.riemannianExp (𝓡 n) M x v₀) = ‖v₀‖ := by
      have hd := hS_dist x hx
      simpa [v₀, mccannRiemMap] using hd
    have h0 : mccannRiemMap n φ ((0 : unitInterval) : ℝ) x = x := by simp [mccannRiemMap]
    have h1 : mccannRiemMap n φ ((1 : unitInterval) : ℝ) x = mccannRiemMap n φ 1 x := by
      simp [mccannRiemMap]
    have hs_eq : mccannRiemMap n φ (s : ℝ) x =
        TauCeti.Manifold.riemannianExp (𝓡 n) M x ((s : ℝ) • v₀) := by
      simp [v₀, mccannRiemMap, smul_neg]
    have ht_eq : mccannRiemMap n φ (t : ℝ) x =
        TauCeti.Manifold.riemannianExp (𝓡 n) M x ((t : ℝ) • v₀) := by
      simp [v₀, mccannRiemMap, smul_neg]
    rw [h0, h1, hs_eq, ht_eq, hS_dist x hx, ← norm_neg,
      TauCeti.Manifold.dist_riemannianExp_smul_riemannianExp_smul hd_v₀.ge s.2 t.2]
  have hη_marg : ∀ t : unitInterval,
      η.timeMarginal t = ν₀.map (mccannRiemMap n φ (t : ℝ)) := fun t ↦ by
    have hcomp : ((fun γ_p : C(unitInterval, M) ↦ γ_p t) ∘ pathOf) = mccannRiemMap n φ (t : ℝ) :=
      funext fun x ↦ hpathOf_apply x t
    rw [Measure.timeMarginal_def, Measure.map_map (ContinuousMap.measurable_eval t) hm_pathOf,
      hcomp]
  have hT0_id : mccannRiemMap n φ 0 = id := funext fun x ↦ by simp [mccannRiemMap]
  have hend_eq_q : η.endpointLaw = q := by
    rw [Measure.endpointLaw_def,
      Measure.map_map ContinuousMap.measurable_endpoints hm_pathOf, hq_eq_graph]
    refine congrArg (fun f ↦ ν₀.map f) (funext fun x ↦ ?_)
    have h0 : pathOf x 0 = x := by
      rw [hpathOf_apply x 0]; dsimp only [Icc.coe_zero]; rw [hT0_id]; rfl
    have h1 : pathOf x 1 = mccannRiemMap n φ 1 x := hpathOf_apply x 1
    exact Prod.ext h0 h1
  exact ⟨η, ⟨hη_geod, hend_eq_q ▸ hq_opt⟩, hend_eq_q, hη_marg⟩

/-- Construction of the Wasserstein `W₂`-geodesic `t ↦ (T_t)_# μ₀` on compact `M`. -/
private theorem riemannian_w2_geodesic [SecondCountableTopology M]
    {φ : M → ℝ} (hφ : Continuous φ)
    {μ₀ μ₁ : TauCeti.WassersteinSpace 2 M}
    {q : Measure (M × M)}
    (hq_opt : TauCeti.IsOptimalCoupling
      (fun z : M × M ↦ edist z.1 z.2 ^ (2 : ℝ))
      q ((μ₀ : ProbabilityMeasure M) : Measure M)
      ((μ₁ : ProbabilityMeasure M) : Measure M))
    (hq_eq_graph : q = ((μ₀ : ProbabilityMeasure M) : Measure M).map
      (fun x ↦ (x, mccannRiemMap n φ 1 x)))
    (hν₁_eq_map : ((μ₁ : ProbabilityMeasure M) : Measure M) =
      ((μ₀ : ProbabilityMeasure M) : Measure M).map (mccannRiemMap n φ 1))
    {S_inv : Set M}
    (hν₀_Sinv_compl : ((μ₀ : ProbabilityMeasure M) : Measure M) S_invᶜ = 0)
    (hS_dist : ∀ x ∈ S_inv,
      dist x (mccannRiemMap n φ 1 x) = ‖TauCeti.Manifold.mgradient (𝓡 n) φ x‖) :
    ∃ γ : ℝ → TauCeti.WassersteinSpace 2 M,
      TauCeti.IsGeodesicSegment γ μ₀ μ₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ((γ t : ProbabilityMeasure M) : Measure M) =
          ((μ₀ : ProbabilityMeasure M) : Measure M).map (mccannRiemMap n φ t) := by
  obtain ⟨η, hη_plan, hend_eq_q, hη_marg⟩ :=
    riemannian_dynamic_plan hφ hq_opt hq_eq_graph hν₁_eq_map hν₀_Sinv_compl hS_dist
  have hη_opt : eLpNorm (fun z : M × M ↦ edist z.1 z.2) 2 η.endpointLaw =
      TauCeti.wassersteinEDist 2 ((μ₀ : ProbabilityMeasure M) : Measure M)
        ((μ₁ : ProbabilityMeasure M) : Measure M) := by
    refine ((TauCeti.isOptimalCoupling_edist_rpow_iff (p := 2) measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top).mp ⟨hη_plan.endpointLaw_isCoupling, ?_⟩).2
    simpa only [ENNReal.toReal_ofNat, hend_eq_q] using hq_opt.lintegral_eq
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  obtain ⟨γ, hγ, hγ_marg⟩ := TauCeti.WassersteinSpace.exists_isGeodesicSegment_timeMarginal
    hη_plan.ae_mem_geodesicPaths hη_plan.timeMarginal_zero hη_plan.timeMarginal_one hη_opt
  exact ⟨γ, hγ, fun t ht ↦ (hγ_marg ⟨t, ht⟩).trans (hη_marg ⟨t, ht⟩)⟩

/-- **Unconditional `CurvatureDimension 0 n` on Compact Smooth Riemannian Manifolds (`Ric ≥ 0`)**:
every compact boundaryless smooth Riemannian manifold `M` of dimension `n ≥ 1` with nonnegative
Ricci tensor satisfies Sturm's `CurvatureDimension 0 (n : ℝ)` with respect to `riemannianVolume`. -/
theorem riemannianVolume_curvatureDimension_zero [SecondCountableTopology M] (hn : 1 ≤ n)
    (hric : ∀ (p : M) (v : TangentSpace (𝓡 n) p),
      0 ≤ (leviCivitaConnection (𝓡 n) M).ricciTensor p v v) :
    (TauCeti.MetricMeasureSpace.ofFinite
      (TauCeti.riemannianVolume (𝓡 n) M)).CurvatureDimension 0 (n : ℝ) := by
  have : IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  set vol : Measure M := TauCeti.riemannianVolume (𝓡 n) M
  have : IsFiniteMeasure vol := inferInstance
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff]
  intro μ₀ μ₁ hac₀ hac₁ _ _
  set ν₀ : Measure M := ((μ₀ : ProbabilityMeasure M) : Measure M)
  set ν₁ : Measure M := ((μ₁ : ProbabilityMeasure M) : Measure M)
  have : IsProbabilityMeasure ν₀ := inferInstance
  have : IsProbabilityMeasure ν₁ := inferInstance
  have hac₀_vol : ν₀ ≪ vol := by
    rwa [TauCeti.MetricMeasureSpace.reference_ofFinite] at hac₀
  have hac₁_vol : ν₁ ≪ vol := by
    rwa [TauCeti.MetricMeasureSpace.reference_ofFinite] at hac₁
  -- Step 1: Dual certificate `(q, φ, ψ)` and Lipschitz continuity of `φ, ψ`:
  let c_half : M × M → ℝ := fun z ↦ dist z.1 z.2 ^ 2 / 2
  have hc_cont : Continuous c_half := ((continuous_fst.dist continuous_snd).pow 2).div_const 2
  have hc_nn : ∀ z : M × M, 0 ≤ c_half z := fun _ ↦ by dsimp only [c_half]; positivity
  have hc_bdd : BddAbove (range c_half) :=
    (isCompact_univ.image hc_cont).bddAbove.mono (image_univ ▸ Subset.rfl)
  obtain ⟨q, φ, ψ, hcert, hφ_eq, hψ_eq⟩ :=
    TauCeti.exists_isDualCertificate_of_continuous (μ := ν₀) (ν := ν₁) hc_cont hc_nn hc_bdd
  have : IsProbabilityMeasure q := hcert.toIsCoupling.isProbabilityMeasure
  have hfeas : ∀ x y : M, φ x + ψ y ≤ dist x y ^ 2 / 2 :=
    (TauCeti.dualFeasible_ofReal_iff hc_nn φ ψ).mp hcert.dualFeasible
  have hfeas_symm : ∀ y x : M, ψ y + φ x ≤ dist y x ^ 2 / 2 := fun y x ↦ by
    rw [dist_comm, add_comm]; exact hfeas x y
  have hψ_eq_symm : ∀ y : M, ψ y = ⨅ x : M, (dist y x ^ 2 / 2 - φ x) := fun y ↦ by
    rw [hψ_eq y]; congr 1; ext x; rw [dist_comm]
  have hq_opt : TauCeti.IsOptimalCoupling
      (fun z : M × M ↦ edist z.1 z.2 ^ (2 : ℝ)) q ν₀ ν₁ := by
    have hcost_two : ∀ z : M × M,
        edist z.1 z.2 ^ (2 : ℝ) = ENNReal.ofReal 2 * ENNReal.ofReal (c_half z) := fun z ↦ by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two,
        ← ENNReal.ofReal_mul zero_le_two]
      congr 1; dsimp only [c_half]; ring
    refine TauCeti.isOptimalCoupling_iff.mpr ⟨hcert.toIsCoupling, fun q' hq' ↦ ?_⟩
    simp_rw [hcost_two]
    have hm_c : Measurable fun z ↦ ENNReal.ofReal (c_half z) :=
      ENNReal.measurable_ofReal.comp hc_cont.measurable
    rw [lintegral_const_mul _ hm_c, lintegral_const_mul _ hm_c]
    exact mul_le_mul_right (hcert.isOptimalCoupling.lintegral_le hq') _
  have hφ_cont : Continuous φ := (lipschitz_and_bdd_of_cConcave hfeas hφ_eq).1.continuous
  have hψ_cont : Continuous ψ := (lipschitz_and_bdd_of_cConcave hfeas_symm hψ_eq_symm).1.continuous
  have hm_Tt : ∀ t : ℝ, Measurable (mccannRiemMap n φ t) := measurable_mccannRiemMap hφ_cont
  -- Step 2: Finite normal-chart cover and chartwise proximal resolvents for `φ` and `ψ`:
  obtain ⟨K, charts, hcov⟩ := exists_finite_normalSemiconcaveChart_cover (n := n) (M := M)
  have hD_ex : ∀ k : Fin K, Nonempty (ChartResolventData (charts k) φ) :=
    fun k ↦ exists_chartResolventData (charts k) hfeas hφ_eq
  have hE_ex : ∀ k : Fin K, Nonempty (ChartResolventData (charts k) ψ) :=
    fun k ↦ exists_chartResolventData (charts k) hfeas_symm hψ_eq_symm
  let D_res : ∀ k : Fin K, ChartResolventData (charts k) φ := fun k ↦ (hD_ex k).some
  let E_res : ∀ k : Fin K, ChartResolventData (charts k) ψ := fun k ↦ (hE_ex k).some
  -- Full-measure Borel differentiability loci `S₀_φ` and `S₀_ψ`:
  let S₀_φ : Set M := ⋃ k : Fin K, (D_res k).Ψ 0 '' (D_res k).Z_good
  let S₀_ψ : Set M := ⋃ k : Fin K, (E_res k).Ψ 0 '' (E_res k).Z_good
  have hS₀_φ_meas : MeasurableSet S₀_φ := MeasurableSet.iUnion fun k ↦
    (D_res k).hZ_meas.image_of_continuousOn_injOn_chartedSpace (EucN n) (EucN n)
      (D_res k).hΨ0_cont.continuousOn (D_res k).hΨ0_inj
  have hS₀_ψ_meas : MeasurableSet S₀_ψ := MeasurableSet.iUnion fun k ↦
    (E_res k).hZ_meas.image_of_continuousOn_injOn_chartedSpace (EucN n) (EucN n)
      (E_res k).hΨ0_cont.continuousOn (E_res k).hΨ0_inj
  have hS₀_φ_null : vol S₀_φᶜ = 0 := by
    have hsub : S₀_φᶜ ⊆ ⋃ k : Fin K,
        ((charts k).Φ '' ball 0 ((charts k).δ / 4)) \ ((D_res k).Ψ 0 '' (D_res k).Z_good) := by
      intro x hx
      have hx_u : x ∈ ⋃ k : Fin K, (charts k).Φ '' ball 0 ((charts k).δ / 4) :=
        hcov.symm ▸ mem_univ x
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hx_u
      exact mem_iUnion.mpr ⟨k, hxk, fun h ↦ hx (mem_iUnion.mpr ⟨k, h⟩)⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    rw [(D_res k).hΨ0_image]
    exact (D_res k).hnull_compl
  have hS₀_ψ_null : vol S₀_ψᶜ = 0 := by
    have hsub : S₀_ψᶜ ⊆ ⋃ k : Fin K,
        ((charts k).Φ '' ball 0 ((charts k).δ / 4)) \ ((E_res k).Ψ 0 '' (E_res k).Z_good) := by
      intro x hx
      have hx_u : x ∈ ⋃ k : Fin K, (charts k).Φ '' ball 0 ((charts k).δ / 4) :=
        hcov.symm ▸ mem_univ x
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hx_u
      exact mem_iUnion.mpr ⟨k, hxk, fun h ↦ hx (mem_iUnion.mpr ⟨k, h⟩)⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    rw [(E_res k).hΨ0_image]
    exact (E_res k).hnull_compl
  have hS₀_φ_mdiff : ∀ x ∈ S₀_φ, MDifferentiableAt (𝓡 n) 𝓘(ℝ) φ x := by
    intro x hx
    obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.mp hx
    exact (D_res k).hφ_mdiff z hz
  have hS₀_ψ_mdiff : ∀ y ∈ S₀_ψ, MDifferentiableAt (𝓡 n) 𝓘(ℝ) ψ y := by
    intro y hy
    obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.mp hy
    exact (E_res k).hφ_mdiff z hz
  -- Step 3: Reversible contact locus `S_inv`, optimal graph coupling, and `W₂`-geodesic:
  let S_inv : Set M := S₀_φ ∩ (mccannRiemMap n φ 1 ⁻¹' S₀_ψ) ∩
    {x : M | φ x + ψ (mccannRiemMap n φ 1 x) = dist x (mccannRiemMap n φ 1 x) ^ 2 / 2}
  have hS_inv_meas : MeasurableSet S_inv :=
    (hS₀_φ_meas.inter (hS₀_ψ_meas.preimage (hm_Tt 1))).inter
      (measurableSet_eq_fun (hφ_cont.measurable.add (hψ_cont.measurable.comp (hm_Tt 1)))
        (hc_cont.measurable.comp (measurable_id.prodMk (hm_Tt 1))))
  have hq_fst : q.map Prod.fst = ν₀ := by rw [← hcert.toIsCoupling.fst_eq, Measure.fst]
  have hq_snd : q.map Prod.snd = ν₁ := by rw [← hcert.toIsCoupling.snd_eq, Measure.snd]
  have hae_q_Sinv : ∀ᵐ z ∂q, z.1 ∈ S_inv ∧ z.2 = mccannRiemMap n φ 1 z.1 := by
    have hq_φ : ∀ᵐ z ∂q, z.1 ∈ S₀_φ := by
      have h0 : ν₀ S₀_φᶜ = 0 := hac₀_vol hS₀_φ_null
      rw [← hq_fst, Measure.map_apply measurable_fst hS₀_φ_meas.compl] at h0
      exact ae_iff.mpr h0
    have hq_ψ : ∀ᵐ z ∂q, z.2 ∈ S₀_ψ := by
      have h0 : ν₁ S₀_ψᶜ = 0 := hac₁_vol hS₀_ψ_null
      rw [← hq_snd, Measure.map_apply measurable_snd hS₀_ψ_meas.compl] at h0
      exact ae_iff.mpr h0
    filter_upwards [hq_φ, hq_ψ, hcert.ae_mem_dualContactSet] with z hz1 hz2 hcont
    have hceq : φ z.1 + ψ z.2 = dist z.1 z.2 ^ 2 / 2 := by
      have h1 := TauCeti.toReal_eq_of_mem_dualContactSet hcont
      rw [ENNReal.toReal_ofReal (hc_nn z)] at h1
      dsimp only [c_half] at h1
      linarith
    obtain ⟨hy_eq, _⟩ := mccann_contact_riemannian hfeas (hS₀_φ_mdiff z.1 hz1) hceq
    have hT1_eq : z.2 = mccannRiemMap n φ 1 z.1 := by simpa [mccannRiemMap] using hy_eq
    exact ⟨⟨⟨hz1, by simpa only [mem_preimage, ← hT1_eq] using hz2⟩,
      by simpa only [mem_ofPred_eq, ← hT1_eq] using hceq⟩, hT1_eq⟩
  have hν₀_Sinv_compl : ν₀ S_invᶜ = 0 := by
    rw [← hq_fst, Measure.map_apply measurable_fst hS_inv_meas.compl]
    exact ae_iff.mp (hae_q_Sinv.mono fun z hz ↦ hz.1)
  have hm_gr1 : Measurable (fun x : M ↦ (x, mccannRiemMap n φ 1 x)) :=
    measurable_id.prodMk (hm_Tt 1)
  have hq_eq_graph : q = ν₀.map (fun x ↦ (x, mccannRiemMap n φ 1 x)) := by
    ext E hE
    rw [Measure.map_apply hm_gr1 hE, ← hq_fst,
      Measure.map_apply measurable_fst (hE.preimage hm_gr1)]
    refine measure_congr (hae_q_Sinv.mono fun z ⟨_, hz2⟩ ↦ ?_)
    change (z ∈ E) ↔ ((z.1, mccannRiemMap n φ 1 z.1) ∈ E)
    conv_lhs => rw [← Prod.eta z, hz2]
  have hν₁_eq_map : ν₁ = ν₀.map (mccannRiemMap n φ 1) := by
    rw [← hq_snd, hq_eq_graph, Measure.map_map measurable_snd hm_gr1]
    rfl
  have hS_dist : ∀ x ∈ S_inv,
      dist x (mccannRiemMap n φ 1 x) = ‖TauCeti.Manifold.mgradient (𝓡 n) φ x‖ := by
    rintro x ⟨⟨hx1, _⟩, hx3⟩
    exact (mccann_contact_riemannian hfeas (hS₀_φ_mdiff x hx1) hx3).2
  have hinj_Tt : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → InjOn (mccannRiemMap n φ t) S_inv :=
    fun ht ↦ mccann_injOn_riemannian hfeas
      (by rintro x ⟨⟨hx1, _⟩, _⟩; exact hS₀_φ_mdiff x hx1)
      (by rintro x ⟨⟨_, hx2⟩, _⟩; exact hS₀_ψ_mdiff _ hx2)
      (by rintro x ⟨_, hx3⟩; exact hx3) ht
  obtain ⟨γ, hγ, hγ_marg⟩ := riemannian_w2_geodesic hφ_cont hq_opt hq_eq_graph hν₁_eq_map
    hν₀_Sinv_compl hS_dist
  -- Step 4: Remove `t = 1` critical points via Sard's theorem and disjointize chart pieces:
  let b_onb := EuclideanSpace.basisFun (Fin n) ℝ
  have hdim_euc : Module.finrank ℝ (EucN n) = Module.finrank ℝ (EucN n) := rfl
  let Z_inv : Fin K → Set (EucN n) := fun k ↦
    (D_res k).Z_good ∩ ((D_res k).Ψ 0 ⁻¹' S_inv)
  let Z_reg : Fin K → Set (EucN n) := fun k ↦
    {z ∈ Z_inv k |
      0 < TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 1) z}
  have hZ_inv_meas : ∀ k : Fin K, MeasurableSet (Z_inv k) := fun k ↦
    (D_res k).hZ_meas.inter (hS_inv_meas.preimage (D_res k).hΨ0_cont.measurable)
  have hZ_reg_meas : ∀ k : Fin K, MeasurableSet (Z_reg k) := fun k ↦ by
    have hm_dom := b_onb.toBasis.measurable_restrict_riemannianJacobian (I := 𝓡 n)
      (f := (D_res k).Ψ 1) (s := Z_inv k)
      (by rintro z ⟨hz_good, _⟩; exact ((D_res k).hΨ_mdiff 1 z hz_good).continuousAt)
    have hset : Z_reg k = Subtype.val '' ((Z_inv k).domRestrict
        (TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 1)) ⁻¹' Ioi 0) := by
      ext z
      constructor
      · rintro ⟨hz1, hz2⟩
        exact ⟨⟨z, hz1⟩, hz2, rfl⟩
      · rintro ⟨⟨z', hz'⟩, hpos, rfl⟩
        exact ⟨hz', hpos⟩
    rw [hset]
    exact (MeasurableEmbedding.subtype_coe (hZ_inv_meas k)).measurableSet_image.mpr
      (hm_dom isOpen_Ioi.measurableSet)
  -- Sard nullity of `Ψ_1 '' (Z_inv k \ Z_reg k)` and `ν₀`-nullity of `Ψ_0 '' (Z_inv k \ Z_reg k)`:
  have hν₀_crit_zero : ∀ k : Fin K,
      ν₀ ((D_res k).Ψ 0 '' (Z_inv k \ Z_reg k)) = 0 := by
    intro k
    let Z_crit := Z_inv k \ Z_reg k
    have hnot_reg : ∀ z ∈ Z_crit,
        ¬ TauCeti.IsRegularPoint 𝓘(ℝ, EucN n) (𝓡 n) ((D_res k).Ψ 1) z := by
      rintro z ⟨hz_inv, hz_nreg⟩ hreg
      apply hz_nreg
      refine ⟨hz_inv, ?_⟩
      rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, Real.sqrt_pos]
      refine det_gram_pos_of_linearIndependent ?_
      have hinj := (TauCeti.isRegularPoint_iff_injective_mfderiv
        (I := 𝓘(ℝ, EucN n)) (J := 𝓡 n) hdim_euc).mp hreg
      exact b_onb.toBasis.linearIndependent.map'
        (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) ((D_res k).Ψ 1) z).toLinearMap
        (LinearMap.ker_eq_bot.mpr hinj)
    have hsard : vol (((D_res k).Ψ 1) '' Z_crit) = 0 :=
      (TauCeti.isNullSet_image_of_not_isRegularPoint hdim_euc
        (by rintro z ⟨⟨hz_good, _⟩, _⟩; exact (D_res k).hΨ_mdiff 1 z hz_good)
        hnot_reg).riemannianVolume_eq_zero
    let B_crit := toMeasurable vol (((D_res k).Ψ 1) '' Z_crit)
    have hB_meas : MeasurableSet B_crit := measurableSet_toMeasurable _ _
    have hB_vol : vol B_crit = 0 := by rwa [measure_toMeasurable]
    have hB_ν₁ : ν₁ B_crit = 0 := hac₁_vol hB_vol
    rw [hν₁_eq_map, Measure.map_apply (hm_Tt 1) hB_meas] at hB_ν₁
    have hsub_pre : (D_res k).Ψ 0 '' Z_crit ⊆ mccannRiemMap n φ 1 ⁻¹' B_crit := by
      rintro x ⟨z, ⟨⟨hz_good, hz_sinv⟩, hz_nr⟩, rfl⟩
      show mccannRiemMap n φ 1 ((D_res k).Ψ 0 z) ∈ B_crit
      rw [← (D_res k).hΨ_eq_mccann 1 z hz_good]
      exact subset_toMeasurable _ _ ⟨z, ⟨⟨hz_good, hz_sinv⟩, hz_nr⟩, rfl⟩
    exact measure_mono_null hsub_pre hB_ν₁
  -- Disjointize `R_k := (D_res k).Ψ 0 '' (Z_reg k)` across `k : Fin K`:
  let R_k : Fin K → Set M := fun k ↦ (D_res k).Ψ 0 '' Z_reg k
  have hR_meas : ∀ k : Fin K, MeasurableSet (R_k k) := fun k ↦
    (hZ_reg_meas k).image_of_continuousOn_injOn_chartedSpace (EucN n) (EucN n)
      (D_res k).hΨ0_cont.continuousOn
      ((D_res k).hΨ0_inj.mono (by rintro _ ⟨⟨hz_good, _⟩, _⟩; exact hz_good))
  let S_piece : Fin K → Set M := fun k ↦ R_k k \ ⋃ j : {j : Fin K // j < k}, R_k j.1
  have hS_piece_meas : ∀ k : Fin K, MeasurableSet (S_piece k) := fun k ↦
    (hR_meas k).diff (MeasurableSet.iUnion fun j ↦ hR_meas j.1)
  have hS_piece_disj : Pairwise fun k₁ k₂ : Fin K ↦ Disjoint (S_piece k₁) (S_piece k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨hx₁, hnx₁⟩ ⟨hx₂, hnx₂⟩
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact hnx₂ (mem_iUnion.mpr ⟨⟨k₁, hlt⟩, hx₁⟩)
    · exact hne rfl
    · exact hnx₁ (mem_iUnion.mpr ⟨⟨k₂, hgt⟩, hx₂⟩)
  let S_reg : Set M := ⋃ k : Fin K, S_piece k
  have hS_reg_meas : MeasurableSet S_reg := MeasurableSet.iUnion hS_piece_meas
  have hS_reg_eq_R : S_reg = ⋃ k : Fin K, R_k k := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hxk, _⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨k, hxk⟩
    · intro hx
      have hne : ∃ k : Fin K, x ∈ R_k k := mem_iUnion.mp hx
      classical
      set k_min := Fin.find (fun k : Fin K ↦ x ∈ R_k k) hne
      refine mem_iUnion.mpr ⟨k_min, Fin.find_spec (p := fun k ↦ x ∈ R_k k) hne, fun hmem ↦ ?_⟩
      obtain ⟨⟨j, hj_lt⟩, hxj⟩ := mem_iUnion.mp hmem
      exact Fin.find_min hne hj_lt hxj
  have hS_reg_sub_inv : S_reg ⊆ S_inv := by
    rw [hS_reg_eq_R]
    intro x hx
    obtain ⟨k, z, ⟨⟨_, hz_sinv⟩, _⟩, rfl⟩ := mem_iUnion.mp hx
    exact hz_sinv
  have hν₀_Sreg_compl : ν₀ S_regᶜ = 0 := by
    rw [hS_reg_eq_R]
    have hsub : (⋃ k : Fin K, R_k k)ᶜ ⊆
        S_invᶜ ∪ ⋃ k : Fin K, (D_res k).Ψ 0 '' (Z_inv k \ Z_reg k) := by
      intro x hx
      by_cases hx_inv : x ∈ S_inv
      · refine Or.inr ?_
        have ⟨⟨hx_φ, _⟩, _⟩ := hx_inv
        obtain ⟨k, z, hz_good, rfl⟩ := mem_iUnion.mp hx_φ
        have hz_inv : z ∈ Z_inv k := ⟨hz_good, hx_inv⟩
        have hz_nreg : z ∉ Z_reg k := fun hzr ↦ hx (mem_iUnion.mpr ⟨k, z, hzr, rfl⟩)
        exact mem_iUnion.mpr ⟨k, z, ⟨hz_inv, hz_nreg⟩, rfl⟩
      · exact Or.inl hx_inv
    exact measure_mono_null hsub
      (measure_union_null hν₀_Sinv_compl (measure_iUnion_null hν₀_crit_zero))
  have hν₀_rest_Sreg : ν₀.restrict S_reg = ν₀ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν₀_Sreg_compl)
  -- Constructively Borel-measurable global Jacobian `J_real t : M → ℝ` and `J_map t : M → ℝ≥0∞`:
  let J_piece_real : Fin K → ℝ → M → ℝ := fun k t x ↦
    let z := (D_res k).z_inv x
    TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ t) z /
      TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 0) z
  let J_real : ℝ → M → ℝ := fun t x ↦ ∑ k : Fin K, (S_piece k).indicator (J_piece_real k t) x
  let J_map : ℝ → M → ℝ≥0∞ := fun t x ↦ ENNReal.ofReal (J_real t x)
  have hJ_real_on_piece : ∀ (k : Fin K) (t : ℝ), ∀ z ∈ Z_reg k,
      (D_res k).Ψ 0 z ∈ S_piece k →
        J_real t ((D_res k).Ψ 0 z) =
          TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ t) z /
            TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 0) z := by
    rintro k t z ⟨⟨hz_good, _⟩, _⟩ hx_piece
    dsimp only [J_real]
    rw [Finset.sum_eq_single k]
    · rw [Set.indicator_of_mem hx_piece]
      dsimp only [J_piece_real]
      rw [(D_res k).hz_inv_left z hz_good]
    · intro j _ hj_ne
      have hx_not : (D_res k).Ψ 0 z ∉ S_piece j :=
        Set.disjoint_left.mp (hS_piece_disj hj_ne.symm) hx_piece
      exact Set.indicator_of_notMem hx_not _
    · intro hk_abs
      exact absurd (Finset.mem_univ k) hk_abs
  have hJ_map_meas : ∀ t : ℝ, Measurable (J_map t) := fun t ↦ by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun k _ ↦ ?_)
    have hsub_Ψ0 : S_piece k ⊆ (D_res k).Ψ 0 '' (D_res k).Z_good :=
      sdiff_subset.trans (image_mono (by rintro _ ⟨⟨hz_good, _⟩, _⟩; exact hz_good))
    let z_map : S_piece k → (D_res k).Z_good := fun x ↦
      ⟨(D_res k).z_inv x.1, by
        obtain ⟨⟨z, ⟨⟨hz_good, _⟩, _⟩, hzx⟩, _⟩ := x.2
        rw [← hzx, (D_res k).hz_inv_left z hz_good]
        exact hz_good⟩
    have hinc_meas : Measurable (fun x : S_piece k ↦
        (⟨x.1, hsub_Ψ0 x.2⟩ : (D_res k).Ψ 0 '' (D_res k).Z_good)) :=
      measurable_subtype_coe.subtype_mk
    have hz_map_meas : Measurable z_map :=
      Measurable.subtype_mk ((D_res k).hz_inv_meas.comp hinc_meas)
    have hm_num := (b_onb.toBasis.measurable_restrict_riemannianJacobian (I := 𝓡 n)
      (f := (D_res k).Ψ t) (s := (D_res k).Z_good)
      (fun z hz ↦ ((D_res k).hΨ_mdiff t z hz).continuousAt)).comp hz_map_meas
    have hm_den := (b_onb.toBasis.measurable_restrict_riemannianJacobian (I := 𝓡 n)
      (f := (D_res k).Ψ 0) (s := (D_res k).Z_good)
      (fun z hz ↦ ((D_res k).hΨ_mdiff 0 z hz).continuousAt)).comp hz_map_meas
    exact measurable_indicator_of_measurable_domRestrict (hS_piece_meas k) (hm_num.div hm_den)
  -- Positivity and Riccati concavity of `J_real t x` on `S_reg`:
  have hJ_real_props : ∀ x ∈ S_reg,
      (∀ t ∈ Ioc (0 : ℝ) 1, 0 < J_real t x) ∧
      (∀ {N' : ℝ}, (n : ℝ) ≤ N' → ∀ t ∈ Ioo (0 : ℝ) 1,
        (1 - t) + t * (J_real 1 x) ^ (N'⁻¹) ≤ (J_real t x) ^ (N'⁻¹)) := by
    intro x hx
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    have ⟨⟨z, hz, hzx⟩, _⟩ := hxk
    subst hzx
    have ⟨⟨hz_good, ⟨_, hz_ceq⟩⟩, h1_pos⟩ := hz
    have h0_pos : 0 < TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 0) z :=
      (D_res k).hΨ0_jac_pos z hz_good
    obtain ⟨J_vec, hJ_jac, hJ_cmd, hJ_wr, hJ_in, hJ_int_pos⟩ :=
      (D_res k).hjacobi_data z hz_good
    have ht_pos_all : ∀ t ∈ Icc (0 : ℝ) 1,
        0 < TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ t) z := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht0
      · exact h0_pos
      rcases ht.2.eq_or_lt with rfl | ht1
      · exact h1_pos
      exact hJ_int_pos hfeas hz_ceq t ⟨ht0, ht1⟩
    refine ⟨fun t ht ↦ ?_, fun {N'} hN' t ht ↦ ?_⟩
    · rw [hJ_real_on_piece k t z hz hxk]
      exact div_pos (ht_pos_all t ⟨ht.1.le, ht.2⟩) h0_pos
    · have hgram_eq : ∀ s : ℝ,
          Matrix.gram ℝ (fun i ↦ J_vec (b_onb i) s) =
            Matrix.gram ℝ (fun i ↦
              mfderiv 𝓘(ℝ, EucN n) (𝓡 n) ((D_res k).Ψ s) z (b_onb.toBasis i)) := by
        intro s
        ext i j
        simp [hJ_in s]
      have hdet_pos : ∀ s ∈ Icc (0 : ℝ) 1,
          0 < (Matrix.gram ℝ (fun i ↦ J_vec (b_onb i) s)).det := by
        intro s hs
        rw [hgram_eq s]
        have hp := ht_pos_all s hs
        rwa [TauCeti.riemannianJacobian_eq_sqrt_det_gram, Real.sqrt_pos] at hp
      have hconc := concaveOn_sqrt_det_gram_jacobi_rpow hn hric
        (fun i ↦ hJ_jac (b_onb i)) (fun i ↦ hJ_cmd (b_onb i))
        (fun i j ↦ hJ_wr (b_onb i) (b_onb j)) hdet_pos hN'
      have hineq := hconc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have harg : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
      rw [harg] at hineq
      simp only [smul_eq_mul, hgram_eq, ← TauCeti.riemannianJacobian_eq_sqrt_det_gram] at hineq
      have hdiv := div_le_div_of_nonneg_right hineq (Real.rpow_pos_of_pos h0_pos (N'⁻¹)).le
      rw [hJ_real_on_piece k 1 z hz hxk, hJ_real_on_piece k t z hz hxk,
        Real.div_rpow (ht_pos_all t ⟨ht.1.le, ht.2.le⟩).le h0_pos.le,
        Real.div_rpow h1_pos.le h0_pos.le]
      have h0_rpow_ne : (TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis
          ((D_res k).Ψ 0) z) ^ (N'⁻¹) ≠ 0 := (Real.rpow_pos_of_pos h0_pos _).ne'
      calc (1 - t) + t *
            (TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 1) z ^ (N'⁻¹) /
              TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 0) z ^ (N'⁻¹))
          = ((1 - t) *
              TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 0) z ^ (N'⁻¹) +
              t * TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 1) z ^ (N'⁻¹)) /
              TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 0) z ^ (N'⁻¹) := by
            field_simp [h0_rpow_ne]
        _ ≤ _ := hdiv
  -- Global `withDensity` change-of-variables and measurable-image property on `S_reg`:
  have hcov_Sreg : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
      ∀ s : Set M, MeasurableSet s → s ⊆ S_reg →
        MeasurableSet (mccannRiemMap n φ t '' s) ∧
          ∀ g_wt : M → ℝ≥0∞,
            vol.withDensity g_wt (mccannRiemMap n φ t '' s) =
              ∫⁻ x in s, J_map t x * g_wt (mccannRiemMap n φ t x) ∂vol := by
    intro t ht s hs hs_sub
    let s_k : Fin K → Set M := fun k ↦ s ∩ S_piece k
    let sz_k : Fin K → Set (EucN n) := fun k ↦ (D_res k).Ψ 0 ⁻¹' s_k k ∩ Z_reg k
    have hsk_meas : ∀ k : Fin K, MeasurableSet (s_k k) := fun k ↦ hs.inter (hS_piece_meas k)
    have hsz_meas : ∀ k : Fin K, MeasurableSet (sz_k k) := fun k ↦
      ((hsk_meas k).preimage (D_res k).hΨ0_cont.measurable).inter (hZ_reg_meas k)
    have hΨ0_sz : ∀ k : Fin K, (D_res k).Ψ 0 '' sz_k k = s_k k := fun k ↦ by
      ext x
      constructor
      · rintro ⟨z, ⟨hx_sk, _⟩, rfl⟩
        exact hx_sk
      · rintro ⟨hx_s, ⟨⟨z, hz, rfl⟩, hnx⟩⟩
        exact ⟨z, ⟨⟨hx_s, ⟨⟨z, hz, rfl⟩, hnx⟩⟩, hz⟩, rfl⟩
    have hΨt_sz : ∀ k : Fin K, (D_res k).Ψ t '' sz_k k = mccannRiemMap n φ t '' s_k k := fun k ↦ by
      rw [← hΨ0_sz k, image_image]
      refine image_congr ?_
      rintro z ⟨_, ⟨⟨hz_good, _⟩, _⟩⟩
      exact (D_res k).hΨ_eq_mccann t z hz_good
    have hΨt_inj : ∀ k : Fin K, InjOn ((D_res k).Ψ t) (sz_k k) := by
      rintro k z₁ ⟨_, ⟨⟨hz₁_good, hz₁_sinv⟩, _⟩⟩ z₂ ⟨_, ⟨⟨hz₂_good, hz₂_sinv⟩, _⟩⟩ heq
      rw [(D_res k).hΨ_eq_mccann t z₁ hz₁_good,
        (D_res k).hΨ_eq_mccann t z₂ hz₂_good] at heq
      have hx_eq := hinj_Tt ht hz₁_sinv hz₂_sinv heq
      exact (D_res k).hΨ0_inj hz₁_good hz₂_good hx_eq
    have himg_k_meas : ∀ k : Fin K, MeasurableSet (mccannRiemMap n φ t '' s_k k) := fun k ↦ by
      rw [← hΨt_sz k]
      exact (hsz_meas k).image_of_continuousOn_injOn_chartedSpace (EucN n) (EucN n)
        (by rintro z ⟨_, ⟨⟨hz_good, _⟩, _⟩⟩
            exact ((D_res k).hΨ_mdiff t z hz_good).continuousAt.continuousWithinAt)
        (hΨt_inj k)
    have hs_union : (⋃ k : Fin K, s_k k) = s := by
      ext x
      simp only [mem_iUnion, s_k, mem_inter_iff]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx
        obtain ⟨k, hxk⟩ := mem_iUnion.mp (hs_sub hx)
        exact ⟨k, hx, hxk⟩
    have himg_meas : MeasurableSet (mccannRiemMap n φ t '' s) := by
      rw [← hs_union, image_iUnion]
      exact MeasurableSet.iUnion himg_k_meas
    refine ⟨himg_meas, fun g_wt ↦ ?_⟩
    have hsk_disj : Pairwise fun k₁ k₂ : Fin K ↦ Disjoint (s_k k₁) (s_k k₂) :=
      fun k₁ k₂ hne ↦ (hS_piece_disj hne).mono inter_subset_right inter_subset_right
    have himg_disj : Pairwise fun k₁ k₂ : Fin K ↦
        Disjoint (mccannRiemMap n φ t '' s_k k₁) (mccannRiemMap n φ t '' s_k k₂) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      rintro y ⟨x₁, ⟨hx₁_s, hx₁_p⟩, rfl⟩ ⟨x₂, ⟨hx₂_s, hx₂_p⟩, heq⟩
      have hx_eq := hinj_Tt ht (hS_reg_sub_inv (hs_sub hx₁_s))
        (hS_reg_sub_inv (hs_sub hx₂_s)) heq.symm
      exact Set.disjoint_left.mp (hsk_disj hne) ⟨hx₁_s, hx₁_p⟩ (hx_eq ▸ ⟨hx₂_s, hx₂_p⟩)
    have hpiece_eq : ∀ k : Fin K,
        vol.withDensity g_wt (mccannRiemMap n φ t '' s_k k) =
          ∫⁻ x in s_k k, J_map t x * g_wt (mccannRiemMap n φ t x) ∂vol := by
      intro k
      rw [withDensity_apply _ (himg_k_meas k), ← hΨt_sz k]
      have hcov_t := b_onb.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 n)
        hdim_euc (hsz_meas k) (hΨt_inj k)
        (by rintro z ⟨_, ⟨⟨hz_good, _⟩, _⟩⟩; exact (D_res k).hΨ_mdiff t z hz_good) g_wt
      have hcov_0 := b_onb.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 n)
        hdim_euc (hsz_meas k)
        ((D_res k).hΨ0_inj.mono (by rintro _ ⟨_, ⟨⟨hz_good, _⟩, _⟩⟩; exact hz_good))
        (by rintro z ⟨_, ⟨⟨hz_good, _⟩, _⟩⟩; exact (D_res k).hΨ_mdiff 0 z hz_good)
        (fun x ↦ J_map t x * g_wt (mccannRiemMap n φ t x))
      rw [hΨ0_sz k] at hcov_0
      rw [hcov_t, hcov_0]
      refine setLIntegral_congr_fun (hsz_meas k) ?_
      rintro z ⟨⟨_, hx_piece⟩, hz_reg⟩
      have ⟨⟨hz_good, _⟩, _⟩ := hz_reg
      have h0_pos := (D_res k).hΨ0_jac_pos z hz_good
      have hJ_eq := hJ_real_on_piece k t z hz_reg hx_piece
      dsimp only [J_map]
      rw [hJ_eq, (D_res k).hΨ_eq_mccann t z hz_good, ← mul_assoc,
        ← ENNReal.ofReal_mul h0_pos.le, mul_div_cancel₀ _ h0_pos.ne']
    rw [← hs_union, image_iUnion, measure_iUnion himg_disj himg_k_meas,
      lintegral_iUnion hsk_meas hsk_disj]
    exact tsum_congr hpiece_eq
  -- Endpoint Jacobian identity `ν₁.rnDeriv vol (T_1 x) = ν₀.rnDeriv vol x / J_map 1 x` on `S_reg`:
  have hJ1_pos_fin : ∀ x ∈ S_reg, J_map 1 x ≠ 0 ∧ J_map 1 x ≠ (∞ : ℝ≥0∞) := fun x hx ↦
    ⟨(ENNReal.ofReal_pos.mpr ((hJ_real_props x hx).1 1 ⟨zero_lt_one, le_rfl⟩)).ne',
      ENNReal.ofReal_ne_top⟩
  have hJac_endpoint : ∀ᵐ x ∂vol, x ∈ S_reg →
      ν₁.rnDeriv vol (mccannRiemMap n φ 1 x) = ν₀.rnDeriv vol x / J_map 1 x := by
    have hac_1 : (ν₀.restrict S_reg).map (mccannRiemMap n φ 1) ≪ vol := by
      rwa [hν₀_rest_Sreg, ← hν₁_eq_map]
    have h₁ := Measure.rnDeriv_restrict ν₀ vol hS_reg_meas
    rw [TauCeti.restrict_eq_withDensity_indicator_rnDeriv_map_restrict vol (hm_Tt 1)
      hS_reg_meas ((hinj_Tt ⟨zero_lt_one, le_rfl⟩).mono hS_reg_sub_inv)
      (fun s hs hsS ↦ (hcov_Sreg ⟨zero_lt_one, le_rfl⟩ s hs hsS).1)
      (fun s hs hsS ↦ (hcov_Sreg ⟨zero_lt_one, le_rfl⟩ s hs hsS).2) hac_1] at h₁
    have hm_ind : Measurable (S_reg.indicator fun x ↦
        J_map 1 x * (((ν₀.restrict S_reg).map (mccannRiemMap n φ 1)).rnDeriv vol
          (mccannRiemMap n φ 1 x))) :=
      ((hJ_map_meas 1).mul
        ((Measure.measurable_rnDeriv _ vol).comp (hm_Tt 1))).indicator hS_reg_meas
    filter_upwards [h₁.symm.trans (vol.rnDeriv_withDensity hm_ind)] with x hx hxS
    rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS, hν₀_rest_Sreg, ← hν₁_eq_map] at hx
    exact (ENNReal.eq_div_iff (hJ1_pos_fin x hxS).1 (hJ1_pos_fin x hxS).2).mpr hx.symm
  -- Step 5: Assemble `CurvatureDimension 0 (n : ℝ)` for all `t ∈ [0, 1]` and `N' ≥ n`:
  refine ⟨q, hq_opt, γ, hγ, fun t ht ↦ ?_⟩
  have hb_γt : Bornology.IsBounded
      ((γ t : ProbabilityMeasure M) : Measure M).support :=
    isCompact_univ.isBounded.subset (subset_univ _)
  have hγt_eq : ((γ t : ProbabilityMeasure M) : Measure M) =
      ν₀.map (mccannRiemMap n φ t) := hγ_marg t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · have hγ0_eq : ((γ 0 : ProbabilityMeasure M) : Measure M) = ν₀ := by rw [hγ.source]
    refine ⟨hγ0_eq ▸ hac₀, hb_γt, fun N' hN' ↦ ?_⟩
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN'0 : 0 < N' := lt_of_lt_of_le zero_lt_one (hn_real.trans hN')
    rw [hγ0_eq, TauCeti.MetricMeasureSpace.reference_ofFinite,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₀_vol,
      EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine le_of_eq ?_
    simp only [TauCeti.distortionTau_zero_left, sub_zero, ENNReal.ofReal_one, ENNReal.ofReal_zero,
      one_mul, zero_mul, add_zero]
    exact hcert.toIsCoupling.lintegral_comp_fst
      ((Measure.measurable_rnDeriv ν₀ vol).pow_const _).aemeasurable
  rcases ht.2.eq_or_lt with rfl | ht1
  · have hγ1_eq : ((γ 1 : ProbabilityMeasure M) : Measure M) = ν₁ := by rw [hγ.target]
    refine ⟨hγ1_eq ▸ hac₁, hb_γt, fun N' hN' ↦ ?_⟩
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN'0 : 0 < N' := lt_of_lt_of_le zero_lt_one (hn_real.trans hN')
    rw [hγ1_eq, TauCeti.MetricMeasureSpace.reference_ofFinite,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₁_vol,
      EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine le_of_eq ?_
    simp only [TauCeti.distortionTau_zero_left, sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_one,
      zero_mul, one_mul, zero_add]
    exact hcert.toIsCoupling.lintegral_comp_snd
      ((Measure.measurable_rnDeriv ν₁ vol).pow_const _).aemeasurable
  -- Interior time `t ∈ (0, 1)`:
  have hJt_pos_fin : ∀ x ∈ S_reg, J_map t x ≠ 0 ∧ J_map t x ≠ (∞ : ℝ≥0∞) := fun x hx ↦
    ⟨(ENNReal.ofReal_pos.mpr ((hJ_real_props x hx).1 t ⟨ht0, ht1.le⟩)).ne',
      ENNReal.ofReal_ne_top⟩
  have hac_t_raw : (ν₀.restrict S_reg).map (mccannRiemMap n φ t) ≪ vol :=
    TauCeti.map_restrict_absolutelyContinuous_of_withDensity_image_eq vol (hm_Tt t) hS_reg_meas
      (hJ_map_meas t) (fun x hx ↦ (hJt_pos_fin x hx).1)
      (fun s hs hsS ↦ (hcov_Sreg ⟨ht0, ht1.le⟩ s hs hsS).2) hac₀_vol
  have hac_t : ν₀.map (mccannRiemMap n φ t) ≪ vol := by rwa [hν₀_rest_Sreg] at hac_t_raw
  refine ⟨?_, hb_γt, fun N' hN' ↦ ?_⟩
  · rwa [TauCeti.MetricMeasureSpace.reference_ofFinite, hγt_eq]
  · have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN'0 : 0 < N' := lt_of_lt_of_le zero_lt_one (hn_real.trans hN')
    rw [TauCeti.MetricMeasureSpace.reference_ofFinite, hγt_eq,
      TauCeti.renyiEntropy_eq_neg_lintegral hN'0,
      EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    let Φ : ℝ≥0∞ → ℝ≥0∞ := fun u ↦ u * u ^ (-N'⁻¹)
    have hΦ0 : Φ 0 = 0 := by dsimp only [Φ]; rw [zero_mul]
    have hlint_t := TauCeti.lintegral_comp_rnDeriv_map_restrict vol (hm_Tt t) hS_reg_meas
      ((hinj_Tt ⟨ht0, ht1.le⟩).mono hS_reg_sub_inv)
      (fun s hs hsS ↦ (hcov_Sreg ⟨ht0, ht1.le⟩ s hs hsS).1)
      (hJ_map_meas t) hJt_pos_fin
      (fun s hs hsS ↦ (hcov_Sreg ⟨ht0, ht1.le⟩ s hs hsS).2) hac_t_raw hΦ0
    rw [hν₀_rest_Sreg] at hlint_t
    dsimp only [Φ] at hlint_t
    rw [hlint_t]
    -- Rewrite RHS integral over `q` as an integral over `S_reg` against `vol`:
    simp only [TauCeti.distortionTau_zero_left]
    let G_x : M → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (1 - t) * ν₀.rnDeriv vol x ^ (-N'⁻¹) +
        ENNReal.ofReal t * ν₁.rnDeriv vol (mccannRiemMap n φ 1 x) ^ (-N'⁻¹)
    have hm_q_int : Measurable fun z : M × M ↦
        ENNReal.ofReal (1 - t) * ν₀.rnDeriv vol z.1 ^ (-N'⁻¹) +
          ENNReal.ofReal t * ν₁.rnDeriv vol z.2 ^ (-N'⁻¹) :=
      (measurable_const.mul
        (((Measure.measurable_rnDeriv ν₀ vol).comp measurable_fst).pow_const _)).add
        (measurable_const.mul
          (((Measure.measurable_rnDeriv ν₁ vol).comp measurable_snd).pow_const _))
    have hm_Gx : Measurable G_x := hm_q_int.comp hm_gr1
    have hrhs_eq : ∫⁻ z, (ENNReal.ofReal (1 - t) * ν₀.rnDeriv vol z.1 ^ (-N'⁻¹) +
          ENNReal.ofReal t * ν₁.rnDeriv vol z.2 ^ (-N'⁻¹)) ∂q =
        ∫⁻ x in S_reg, ν₀.rnDeriv vol x * G_x x ∂vol := by
      have h1 : ∫⁻ z, (ENNReal.ofReal (1 - t) * ν₀.rnDeriv vol z.1 ^ (-N'⁻¹) +
            ENNReal.ofReal t * ν₁.rnDeriv vol z.2 ^ (-N'⁻¹)) ∂q = ∫⁻ x, G_x x ∂ν₀ := by
        rw [hq_eq_graph]
        exact lintegral_map hm_q_int hm_gr1
      have h2 : ∫⁻ x, G_x x ∂ν₀ = ∫⁻ x, G_x x ∂(ν₀.restrict S_reg) :=
        congrArg (fun μ : Measure M ↦ ∫⁻ x, G_x x ∂μ) hν₀_rest_Sreg.symm
      have hwd : ν₀.restrict S_reg = (vol.restrict S_reg).withDensity (ν₀.rnDeriv vol) := by
        conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν₀ vol hac₀_vol]
        exact restrict_withDensity hS_reg_meas _
      have h3 : ∫⁻ x, G_x x ∂(ν₀.restrict S_reg) =
          ∫⁻ x in S_reg, ν₀.rnDeriv vol x * G_x x ∂vol := by
        rw [hwd]
        exact lintegral_withDensity_eq_lintegral_mul₀
          (Measure.measurable_rnDeriv ν₀ vol).aemeasurable hm_Gx.aemeasurable
      exact (h1.trans h2).trans h3
    rw [hrhs_eq]
    refine lintegral_mono_ae ((ae_restrict_iff' hS_reg_meas).mpr ?_)
    filter_upwards [ν₀.rnDeriv_lt_top vol, hJac_endpoint] with x hrn_lt hJac1_x hxS
    by_cases hrn0 : ν₀.rnDeriv vol x = 0
    · rw [hrn0, zero_mul]; exact zero_le
    · set r₀ := (ν₀.rnDeriv vol x).toReal
      have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos hrn0 hrn_lt.ne
      have hrn_eq : ν₀.rnDeriv vol x = ENNReal.ofReal r₀ :=
        (ENNReal.ofReal_toReal hrn_lt.ne).symm
      have hjt_pos : 0 < J_real t x := (hJ_real_props x hxS).1 t ⟨ht0, ht1.le⟩
      have hj1_pos : 0 < J_real 1 x := (hJ_real_props x hxS).1 1 ⟨zero_lt_one, le_rfl⟩
      have hconc := (hJ_real_props x hxS).2 hN' t ⟨ht0, ht1⟩
      dsimp only [G_x]
      rw [hJac1_x hxS, hrn_eq]
      exact ennreal_pointwise_renyi_zero_bound hN'0 ht0 ht1 hr₀_pos hjt_pos hj1_pos hconc

/-- **Dynamic Optimal Plan + Rényi Convexity + Uniform Tail Bound on Compact `(M, Ric ≥ 0)`**:
packages the McCann dynamic plan `η` together with Rényi convexity for every positive scalar
multiple `ENNReal.ofReal a • riemannianVolume` (`0 < a`) and the uniform `2 ^ n` density tail
bound across all `t ∈ [0, 1]`. -/
theorem riemannianVolume_dynamic_plan_with_tail [SecondCountableTopology M] (hn : 1 ≤ n)
    (hric : ∀ (p : M) (v : TangentSpace (𝓡 n) p),
      0 ≤ (leviCivitaConnection (𝓡 n) M).ricciTensor p v v)
    {a : ℝ} (ha : 0 < a)
    {μ₀ μ₁ : ProbabilityMeasure M}
    (hac₀ : (μ₀ : Measure M) ≪ ENNReal.ofReal a • TauCeti.riemannianVolume (𝓡 n) M)
    (hac₁ : (μ₁ : Measure M) ≪ ENNReal.ofReal a • TauCeti.riemannianVolume (𝓡 n) M) :
    let m := ENNReal.ofReal a • TauCeti.riemannianVolume (𝓡 n) M
    ∃ η : Measure C(unitInterval, M),
      η.IsQuadraticOptimalDynamicPlan μ₀ μ₁ ∧
      (∀ t : unitInterval, η.timeMarginal t ≪ m) ∧
      (∀ (t : unitInterval) (N' : ℝ), (n : ℝ) ≤ N' →
        TauCeti.renyiEntropy N' m (η.timeMarginal t) ≤
          ((1 - (t : ℝ)) : EReal) * TauCeti.renyiEntropy N' m (μ₀ : Measure M) +
            ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m (μ₁ : Measure M)) ∧
      (∀ (B₀ B₁ : Set M) (C_dens : ℝ≥0∞),
        MeasurableSet B₀ → MeasurableSet B₁ →
        (∀ s, MeasurableSet s → s ⊆ B₀ → (μ₀ : Measure M) s ≤ C_dens * m s) →
        (∀ s, MeasurableSet s → s ⊆ B₁ → (μ₁ : Measure M) s ≤ C_dens * m s) →
        ∀ (t : unitInterval) (A : Set M), MeasurableSet A →
          η.timeMarginal t A ≤
            ((2 : ℝ≥0∞) ^ n * C_dens) * m A +
              (μ₀ : Measure M) B₀ᶜ + (μ₁ : Measure M) B₁ᶜ) := by
  intro m
  set vol : Measure M := TauCeti.riemannianVolume (𝓡 n) M
  have : IsFiniteMeasure vol := inferInstance
  have ha_pos_enn : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have : IsFiniteMeasure m := ⟨by
    dsimp only [m]
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top vol univ)⟩
  set ν₀ : Measure M := (μ₀ : Measure M)
  set ν₁ : Measure M := (μ₁ : Measure M)
  have : IsProbabilityMeasure ν₀ := inferInstance
  have : IsProbabilityMeasure ν₁ := inferInstance
  have hm_ac_vol : ∀ {ν : Measure M}, ν ≪ m ↔ ν ≪ vol := by
    intro ν
    constructor
    · intro h s hs
      exact h (by dsimp only [m]; rw [smul_apply, hs, smul_zero])
    · intro h s hs
      dsimp only [m] at hs
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hs
      exact h (hs.resolve_left ha_pos_enn)
  have hac₀_vol : ν₀ ≪ vol := hm_ac_vol.mp hac₀
  have hac₁_vol : ν₁ ≪ vol := hm_ac_vol.mp hac₁
  let c_half : M × M → ℝ := fun z ↦ dist z.1 z.2 ^ 2 / 2
  have hc_cont : Continuous c_half := ((continuous_fst.dist continuous_snd).pow 2).div_const 2
  have hc_nn : ∀ z : M × M, 0 ≤ c_half z := fun _ ↦ by dsimp only [c_half]; positivity
  have hc_bdd : BddAbove (range c_half) :=
    (isCompact_univ.image hc_cont).bddAbove.mono (image_univ ▸ Subset.rfl)
  obtain ⟨q, φ, ψ, hcert, hφ_eq, hψ_eq⟩ :=
    TauCeti.exists_isDualCertificate_of_continuous (μ := ν₀) (ν := ν₁) hc_cont hc_nn hc_bdd
  have : IsProbabilityMeasure q := hcert.toIsCoupling.isProbabilityMeasure
  have hfeas : ∀ x y : M, φ x + ψ y ≤ dist x y ^ 2 / 2 :=
    (TauCeti.dualFeasible_ofReal_iff hc_nn φ ψ).mp hcert.dualFeasible
  have hfeas_symm : ∀ y x : M, ψ y + φ x ≤ dist y x ^ 2 / 2 := fun y x ↦ by
    rw [dist_comm, add_comm]; exact hfeas x y
  have hψ_eq_symm : ∀ y : M, ψ y = ⨅ x : M, (dist y x ^ 2 / 2 - φ x) := fun y ↦ by
    rw [hψ_eq y]; congr 1; ext x; rw [dist_comm]
  have hq_opt : TauCeti.IsOptimalCoupling
      (fun z : M × M ↦ edist z.1 z.2 ^ (2 : ℝ)) q ν₀ ν₁ := by
    have hcost_two : ∀ z : M × M,
        edist z.1 z.2 ^ (2 : ℝ) = ENNReal.ofReal 2 * ENNReal.ofReal (c_half z) := fun z ↦ by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two,
        ← ENNReal.ofReal_mul zero_le_two]
      congr 1; dsimp only [c_half]; ring
    refine TauCeti.isOptimalCoupling_iff.mpr ⟨hcert.toIsCoupling, fun q' hq' ↦ ?_⟩
    simp_rw [hcost_two]
    have hm_c : Measurable fun z ↦ ENNReal.ofReal (c_half z) :=
      ENNReal.measurable_ofReal.comp hc_cont.measurable
    rw [lintegral_const_mul _ hm_c, lintegral_const_mul _ hm_c]
    exact mul_le_mul_right (hcert.isOptimalCoupling.lintegral_le hq') _
  have hφ_cont : Continuous φ := (lipschitz_and_bdd_of_cConcave hfeas hφ_eq).1.continuous
  have hψ_cont : Continuous ψ := (lipschitz_and_bdd_of_cConcave hfeas_symm hψ_eq_symm).1.continuous
  have hm_Tt : ∀ t : ℝ, Measurable (mccannRiemMap n φ t) := measurable_mccannRiemMap hφ_cont
  obtain ⟨K, charts, hcov⟩ := exists_finite_normalSemiconcaveChart_cover (n := n) (M := M)
  have hD_ex : ∀ k : Fin K, Nonempty (ChartResolventData (charts k) φ) :=
    fun k ↦ exists_chartResolventData (charts k) hfeas hφ_eq
  have hE_ex : ∀ k : Fin K, Nonempty (ChartResolventData (charts k) ψ) :=
    fun k ↦ exists_chartResolventData (charts k) hfeas_symm hψ_eq_symm
  let D_res : ∀ k : Fin K, ChartResolventData (charts k) φ := fun k ↦ (hD_ex k).some
  let E_res : ∀ k : Fin K, ChartResolventData (charts k) ψ := fun k ↦ (hE_ex k).some
  let S₀_φ : Set M := ⋃ k : Fin K, (D_res k).Ψ 0 '' (D_res k).Z_good
  let S₀_ψ : Set M := ⋃ k : Fin K, (E_res k).Ψ 0 '' (E_res k).Z_good
  have hS₀_φ_meas : MeasurableSet S₀_φ := MeasurableSet.iUnion fun k ↦
    (D_res k).hZ_meas.image_of_continuousOn_injOn_chartedSpace (EucN n) (EucN n)
      (D_res k).hΨ0_cont.continuousOn (D_res k).hΨ0_inj
  have hS₀_ψ_meas : MeasurableSet S₀_ψ := MeasurableSet.iUnion fun k ↦
    (E_res k).hZ_meas.image_of_continuousOn_injOn_chartedSpace (EucN n) (EucN n)
      (E_res k).hΨ0_cont.continuousOn (E_res k).hΨ0_inj
  have hS₀_φ_null : vol S₀_φᶜ = 0 := by
    have hsub : S₀_φᶜ ⊆ ⋃ k : Fin K,
        ((charts k).Φ '' ball 0 ((charts k).δ / 4)) \ ((D_res k).Ψ 0 '' (D_res k).Z_good) := by
      intro x hx
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨k, hxk, fun h ↦ hx (mem_iUnion.mpr ⟨k, h⟩)⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    rw [(D_res k).hΨ0_image]; exact (D_res k).hnull_compl
  have hS₀_ψ_null : vol S₀_ψᶜ = 0 := by
    have hsub : S₀_ψᶜ ⊆ ⋃ k : Fin K,
        ((charts k).Φ '' ball 0 ((charts k).δ / 4)) \ ((E_res k).Ψ 0 '' (E_res k).Z_good) := by
      intro x hx
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨k, hxk, fun h ↦ hx (mem_iUnion.mpr ⟨k, h⟩)⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    rw [(E_res k).hΨ0_image]; exact (E_res k).hnull_compl
  have hS₀_φ_mdiff : ∀ x ∈ S₀_φ, MDifferentiableAt (𝓡 n) 𝓘(ℝ) φ x := by
    intro x hx; obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.mp hx; exact (D_res k).hφ_mdiff z hz
  have hS₀_ψ_mdiff : ∀ y ∈ S₀_ψ, MDifferentiableAt (𝓡 n) 𝓘(ℝ) ψ y := by
    intro y hy; obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.mp hy; exact (E_res k).hφ_mdiff z hz
  let S_inv : Set M := S₀_φ ∩ (mccannRiemMap n φ 1 ⁻¹' S₀_ψ) ∩
    {x : M | φ x + ψ (mccannRiemMap n φ 1 x) = dist x (mccannRiemMap n φ 1 x) ^ 2 / 2}
  have hS_inv_meas : MeasurableSet S_inv :=
    (hS₀_φ_meas.inter (hS₀_ψ_meas.preimage (hm_Tt 1))).inter
      (measurableSet_eq_fun (hφ_cont.measurable.add (hψ_cont.measurable.comp (hm_Tt 1)))
        (hc_cont.measurable.comp (measurable_id.prodMk (hm_Tt 1))))
  have hq_fst : q.map Prod.fst = ν₀ := by rw [← hcert.toIsCoupling.fst_eq, Measure.fst]
  have hq_snd : q.map Prod.snd = ν₁ := by rw [← hcert.toIsCoupling.snd_eq, Measure.snd]
  have hae_q_Sinv : ∀ᵐ z ∂q, z.1 ∈ S_inv ∧ z.2 = mccannRiemMap n φ 1 z.1 := by
    have hq_φ : ∀ᵐ z ∂q, z.1 ∈ S₀_φ := by
      have h0 : ν₀ S₀_φᶜ = 0 := hac₀_vol hS₀_φ_null
      rw [← hq_fst, Measure.map_apply measurable_fst hS₀_φ_meas.compl] at h0
      exact ae_iff.mpr h0
    have hq_ψ : ∀ᵐ z ∂q, z.2 ∈ S₀_ψ := by
      have h0 : ν₁ S₀_ψᶜ = 0 := hac₁_vol hS₀_ψ_null
      rw [← hq_snd, Measure.map_apply measurable_snd hS₀_ψ_meas.compl] at h0
      exact ae_iff.mpr h0
    filter_upwards [hq_φ, hq_ψ, hcert.ae_mem_dualContactSet] with z hz1 hz2 hcont
    have hceq : φ z.1 + ψ z.2 = dist z.1 z.2 ^ 2 / 2 := by
      have h1 := TauCeti.toReal_eq_of_mem_dualContactSet hcont
      rw [ENNReal.toReal_ofReal (hc_nn z)] at h1; dsimp only [c_half] at h1; linarith
    obtain ⟨hy_eq, _⟩ := mccann_contact_riemannian hfeas (hS₀_φ_mdiff z.1 hz1) hceq
    have hT1_eq : z.2 = mccannRiemMap n φ 1 z.1 := by simpa [mccannRiemMap] using hy_eq
    exact ⟨⟨⟨hz1, by simpa only [mem_preimage, ← hT1_eq] using hz2⟩,
      by simpa only [mem_ofPred_eq, ← hT1_eq] using hceq⟩, hT1_eq⟩
  have hν₀_Sinv_compl : ν₀ S_invᶜ = 0 := by
    rw [← hq_fst, Measure.map_apply measurable_fst hS_inv_meas.compl]
    exact ae_iff.mp (hae_q_Sinv.mono fun z hz ↦ hz.1)
  have hm_gr1 : Measurable (fun x : M ↦ (x, mccannRiemMap n φ 1 x)) :=
    measurable_id.prodMk (hm_Tt 1)
  have hq_eq_graph : q = ν₀.map (fun x ↦ (x, mccannRiemMap n φ 1 x)) := by
    ext E hE
    rw [Measure.map_apply hm_gr1 hE, ← hq_fst,
      Measure.map_apply measurable_fst (hE.preimage hm_gr1)]
    refine measure_congr (hae_q_Sinv.mono fun z ⟨_, hz2⟩ ↦ ?_)
    change (z ∈ E) ↔ ((z.1, mccannRiemMap n φ 1 z.1) ∈ E)
    conv_lhs => rw [← Prod.eta z, hz2]
  have hν₁_eq_map : ν₁ = ν₀.map (mccannRiemMap n φ 1) := by
    rw [← hq_snd, hq_eq_graph, Measure.map_map measurable_snd hm_gr1]; rfl
  have hS_dist : ∀ x ∈ S_inv,
      dist x (mccannRiemMap n φ 1 x) = ‖TauCeti.Manifold.mgradient (𝓡 n) φ x‖ := by
    rintro x ⟨⟨hx1, _⟩, hx3⟩
    exact (mccann_contact_riemannian hfeas (hS₀_φ_mdiff x hx1) hx3).2
  have hinj_Tt : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → InjOn (mccannRiemMap n φ t) S_inv :=
    fun ht ↦ mccann_injOn_riemannian hfeas
      (by rintro x ⟨⟨hx1, _⟩, _⟩; exact hS₀_φ_mdiff x hx1)
      (by rintro x ⟨⟨_, hx2⟩, _⟩; exact hS₀_ψ_mdiff _ hx2)
      (by rintro x ⟨_, hx3⟩; exact hx3) ht
  obtain ⟨η, hη_plan, _, hη_marg⟩ := riemannian_dynamic_plan hφ_cont hq_opt hq_eq_graph hν₁_eq_map
    hν₀_Sinv_compl hS_dist
  let b_onb := EuclideanSpace.basisFun (Fin n) ℝ
  have hdim_euc : Module.finrank ℝ (EucN n) = Module.finrank ℝ (EucN n) := rfl
  let Z_inv : Fin K → Set (EucN n) := fun k ↦
    (D_res k).Z_good ∩ ((D_res k).Ψ 0 ⁻¹' S_inv)
  let Z_reg : Fin K → Set (EucN n) := fun k ↦
    {z ∈ Z_inv k |
      0 < TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 1) z}
  have hZ_inv_meas : ∀ k : Fin K, MeasurableSet (Z_inv k) := fun k ↦
    (D_res k).hZ_meas.inter (hS_inv_meas.preimage (D_res k).hΨ0_cont.measurable)
  have hZ_reg_meas : ∀ k : Fin K, MeasurableSet (Z_reg k) := fun k ↦ by
    have hm_dom := b_onb.toBasis.measurable_restrict_riemannianJacobian (I := 𝓡 n)
      (f := (D_res k).Ψ 1) (s := Z_inv k)
      (by rintro z ⟨hz_good, _⟩; exact ((D_res k).hΨ_mdiff 1 z hz_good).continuousAt)
    have hset : Z_reg k = Subtype.val '' ((Z_inv k).domRestrict
        (TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 1)) ⁻¹' Ioi 0) := by
      ext z; constructor
      · rintro ⟨hz1, hz2⟩; exact ⟨⟨z, hz1⟩, hz2, rfl⟩
      · rintro ⟨⟨z', hz'⟩, hpos, rfl⟩; exact ⟨hz', hpos⟩
    rw [hset]
    exact (MeasurableEmbedding.subtype_coe (hZ_inv_meas k)).measurableSet_image.mpr
      (hm_dom isOpen_Ioi.measurableSet)
  have hν₀_crit_zero : ∀ k : Fin K,
      ν₀ ((D_res k).Ψ 0 '' (Z_inv k \ Z_reg k)) = 0 := by
    intro k
    let Z_crit := Z_inv k \ Z_reg k
    have hnot_reg : ∀ z ∈ Z_crit,
        ¬ TauCeti.IsRegularPoint 𝓘(ℝ, EucN n) (𝓡 n) ((D_res k).Ψ 1) z := by
      rintro z ⟨hz_inv, hz_nreg⟩ hreg
      apply hz_nreg; refine ⟨hz_inv, ?_⟩
      rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, Real.sqrt_pos]
      refine det_gram_pos_of_linearIndependent ?_
      have hinj := (TauCeti.isRegularPoint_iff_injective_mfderiv
        (I := 𝓘(ℝ, EucN n)) (J := 𝓡 n) hdim_euc).mp hreg
      exact b_onb.toBasis.linearIndependent.map'
        (mfderiv 𝓘(ℝ, EucN n) (𝓡 n) ((D_res k).Ψ 1) z).toLinearMap
        (LinearMap.ker_eq_bot.mpr hinj)
    have hsard : vol (((D_res k).Ψ 1) '' Z_crit) = 0 :=
      (TauCeti.isNullSet_image_of_not_isRegularPoint hdim_euc
        (by rintro z ⟨⟨hz_good, _⟩, _⟩; exact (D_res k).hΨ_mdiff 1 z hz_good)
        hnot_reg).riemannianVolume_eq_zero
    let B_crit := toMeasurable vol (((D_res k).Ψ 1) '' Z_crit)
    have hB_ν₁ : ν₁ B_crit = 0 := hac₁_vol (by rwa [measure_toMeasurable])
    rw [hν₁_eq_map, Measure.map_apply (hm_Tt 1) (measurableSet_toMeasurable _ _)] at hB_ν₁
    refine measure_mono_null ?_ hB_ν₁
    rintro x ⟨z, ⟨⟨hz_good, hz_sinv⟩, hz_nr⟩, rfl⟩
    show mccannRiemMap n φ 1 ((D_res k).Ψ 0 z) ∈ B_crit
    rw [← (D_res k).hΨ_eq_mccann 1 z hz_good]
    exact subset_toMeasurable _ _ ⟨z, ⟨⟨hz_good, hz_sinv⟩, hz_nr⟩, rfl⟩
  let R_k : Fin K → Set M := fun k ↦ (D_res k).Ψ 0 '' Z_reg k
  have hR_meas : ∀ k : Fin K, MeasurableSet (R_k k) := fun k ↦
    (hZ_reg_meas k).image_of_continuousOn_injOn_chartedSpace (EucN n) (EucN n)
      (D_res k).hΨ0_cont.continuousOn
      ((D_res k).hΨ0_inj.mono (by rintro _ ⟨⟨hz_good, _⟩, _⟩; exact hz_good))
  let S_piece : Fin K → Set M := fun k ↦ R_k k \ ⋃ j : {j : Fin K // j < k}, R_k j.1
  have hS_piece_meas : ∀ k : Fin K, MeasurableSet (S_piece k) := fun k ↦
    (hR_meas k).diff (MeasurableSet.iUnion fun j ↦ hR_meas j.1)
  have hS_piece_disj : Pairwise fun k₁ k₂ : Fin K ↦ Disjoint (S_piece k₁) (S_piece k₂) := by
    intro k₁ k₂ hne; rw [Set.disjoint_left]; rintro x ⟨hx₁, hnx₁⟩ ⟨hx₂, hnx₂⟩
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact hnx₂ (mem_iUnion.mpr ⟨⟨k₁, hlt⟩, hx₁⟩)
    · exact hne rfl
    · exact hnx₁ (mem_iUnion.mpr ⟨⟨k₂, hgt⟩, hx₂⟩)
  let S_reg : Set M := ⋃ k : Fin K, S_piece k
  have hS_reg_meas : MeasurableSet S_reg := MeasurableSet.iUnion hS_piece_meas
  have hS_reg_eq_R : S_reg = ⋃ k : Fin K, R_k k := by
    ext x; constructor
    · intro hx; obtain ⟨k, hxk, _⟩ := mem_iUnion.mp hx; exact mem_iUnion.mpr ⟨k, hxk⟩
    · intro hx
      have hne : ∃ k : Fin K, x ∈ R_k k := mem_iUnion.mp hx
      classical
      set k_min := Fin.find (fun k : Fin K ↦ x ∈ R_k k) hne
      refine mem_iUnion.mpr ⟨k_min, Fin.find_spec (p := fun k : Fin K ↦ x ∈ R_k k) hne,
        fun hmem ↦ ?_⟩
      obtain ⟨⟨j, hj_lt⟩, hxj⟩ := mem_iUnion.mp hmem
      exact Fin.find_min hne hj_lt hxj
  have hS_reg_sub_inv : S_reg ⊆ S_inv := by
    rw [hS_reg_eq_R]; intro x hx
    obtain ⟨k, z, ⟨⟨_, hz_sinv⟩, _⟩, rfl⟩ := mem_iUnion.mp hx
    exact hz_sinv
  have hν₀_Sreg_compl : ν₀ S_regᶜ = 0 := by
    rw [hS_reg_eq_R]
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null hν₀_Sinv_compl (measure_iUnion_null hν₀_crit_zero))
    by_cases hx_inv : x ∈ S_inv
    · refine Or.inr ?_
      have ⟨⟨hx_φ, _⟩, _⟩ := hx_inv
      obtain ⟨k, z, hz_good, rfl⟩ := mem_iUnion.mp hx_φ
      exact mem_iUnion.mpr ⟨k, z, ⟨⟨hz_good, hx_inv⟩, fun hzr ↦
        hx (mem_iUnion.mpr ⟨k, z, hzr, rfl⟩)⟩, rfl⟩
    · exact Or.inl hx_inv
  have hν₀_rest_Sreg : ν₀.restrict S_reg = ν₀ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν₀_Sreg_compl)
  let J_piece_real : Fin K → ℝ → M → ℝ := fun k t x ↦
    let z := (D_res k).z_inv x
    TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ t) z /
      TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 0) z
  let J_real : ℝ → M → ℝ := fun t x ↦ ∑ k : Fin K, (S_piece k).indicator (J_piece_real k t) x
  let J_map : ℝ → M → ℝ≥0∞ := fun t x ↦ ENNReal.ofReal (J_real t x)
  have hJ_real_on_piece : ∀ (k : Fin K) (t : ℝ), ∀ z ∈ Z_reg k,
      (D_res k).Ψ 0 z ∈ S_piece k →
        J_real t ((D_res k).Ψ 0 z) =
          TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ t) z /
            TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ 0) z := by
    rintro k t z ⟨⟨hz_good, _⟩, _⟩ hx_piece
    dsimp only [J_real]
    rw [Finset.sum_eq_single k]
    · rw [Set.indicator_of_mem hx_piece]; dsimp only [J_piece_real]
      rw [(D_res k).hz_inv_left z hz_good]
    · intro j _ hj_ne
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (hS_piece_disj hj_ne.symm) hx_piece) _
    · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs
  have hJ_map_meas : ∀ t : ℝ, Measurable (J_map t) := fun t ↦ by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun k _ ↦ ?_)
    have hsub_Ψ0 : S_piece k ⊆ (D_res k).Ψ 0 '' (D_res k).Z_good :=
      sdiff_subset.trans (image_mono (by rintro _ ⟨⟨hz_good, _⟩, _⟩; exact hz_good))
    let z_map : S_piece k → (D_res k).Z_good := fun x ↦
      ⟨(D_res k).z_inv x.1, by
        obtain ⟨⟨z, ⟨⟨hz_good, _⟩, _⟩, hzx⟩, _⟩ := x.2
        rw [← hzx, (D_res k).hz_inv_left z hz_good]; exact hz_good⟩
    have hinc_meas : Measurable (fun x : S_piece k ↦
        (⟨x.1, hsub_Ψ0 x.2⟩ : (D_res k).Ψ 0 '' (D_res k).Z_good)) :=
      measurable_subtype_coe.subtype_mk
    have hz_map_meas : Measurable z_map :=
      Measurable.subtype_mk ((D_res k).hz_inv_meas.comp hinc_meas)
    have hm_num := (b_onb.toBasis.measurable_restrict_riemannianJacobian (I := 𝓡 n)
      (f := (D_res k).Ψ t) (s := (D_res k).Z_good)
      (fun z hz ↦ ((D_res k).hΨ_mdiff t z hz).continuousAt)).comp hz_map_meas
    have hm_den := (b_onb.toBasis.measurable_restrict_riemannianJacobian (I := 𝓡 n)
      (f := (D_res k).Ψ 0) (s := (D_res k).Z_good)
      (fun z hz ↦ ((D_res k).hΨ_mdiff 0 z hz).continuousAt)).comp hz_map_meas
    exact measurable_indicator_of_measurable_domRestrict (hS_piece_meas k) (hm_num.div hm_den)
  have hJ_real_props : ∀ x ∈ S_reg,
      (∀ t ∈ Ioc (0 : ℝ) 1, 0 < J_real t x) ∧
      (∀ {N' : ℝ}, (n : ℝ) ≤ N' → ∀ t ∈ Ioo (0 : ℝ) 1,
        (1 - t) + t * (J_real 1 x) ^ (N'⁻¹) ≤ (J_real t x) ^ (N'⁻¹)) := by
    intro x hx
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    have ⟨⟨z, hz, hzx⟩, _⟩ := hxk; subst hzx
    have ⟨⟨hz_good, ⟨_, hz_ceq⟩⟩, h1_pos⟩ := hz
    have h0_pos := (D_res k).hΨ0_jac_pos z hz_good
    obtain ⟨J_vec, hJ_jac, hJ_cmd, hJ_wr, hJ_in, hJ_int_pos⟩ :=
      (D_res k).hjacobi_data z hz_good
    have ht_pos_all : ∀ t ∈ Icc (0 : ℝ) 1,
        0 < TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis ((D_res k).Ψ t) z := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht0; · exact h0_pos
      rcases ht.2.eq_or_lt with rfl | ht1; · exact h1_pos
      exact hJ_int_pos hfeas hz_ceq t ⟨ht0, ht1⟩
    refine ⟨fun t ht ↦ ?_, fun {N'} hN' t ht ↦ ?_⟩
    · rw [hJ_real_on_piece k t z hz hxk]
      exact div_pos (ht_pos_all t ⟨ht.1.le, ht.2⟩) h0_pos
    · have hgram_eq : ∀ s : ℝ, Matrix.gram ℝ (fun i ↦ J_vec (b_onb i) s) =
          Matrix.gram ℝ (fun i ↦
            mfderiv 𝓘(ℝ, EucN n) (𝓡 n) ((D_res k).Ψ s) z (b_onb.toBasis i)) :=
        fun s ↦ Matrix.ext fun i j ↦ by simp [hJ_in s]
      have hdet_pos : ∀ s ∈ Icc (0 : ℝ) 1,
          0 < (Matrix.gram ℝ (fun i ↦ J_vec (b_onb i) s)).det := fun s hs ↦ by
        rw [hgram_eq s]
        have hp := ht_pos_all s hs
        rwa [TauCeti.riemannianJacobian_eq_sqrt_det_gram, Real.sqrt_pos] at hp
      have hconc := concaveOn_sqrt_det_gram_jacobi_rpow hn hric
        (fun i ↦ hJ_jac (b_onb i)) (fun i ↦ hJ_cmd (b_onb i))
        (fun i j ↦ hJ_wr (b_onb i) (b_onb j)) hdet_pos hN'
      have hineq := hconc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have harg : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
      rw [harg] at hineq
      simp only [smul_eq_mul, hgram_eq, ← TauCeti.riemannianJacobian_eq_sqrt_det_gram] at hineq
      have hdiv := div_le_div_of_nonneg_right hineq (Real.rpow_pos_of_pos h0_pos (N'⁻¹)).le
      rw [hJ_real_on_piece k 1 z hz hxk, hJ_real_on_piece k t z hz hxk,
        Real.div_rpow (ht_pos_all t ⟨ht.1.le, ht.2.le⟩).le h0_pos.le,
        Real.div_rpow h1_pos.le h0_pos.le]
      have h0_rpow_ne : (TauCeti.riemannianJacobian (I := 𝓡 n) b_onb.toBasis
          ((D_res k).Ψ 0) z) ^ (N'⁻¹) ≠ 0 := (Real.rpow_pos_of_pos h0_pos _).ne'
      refine le_trans (le_of_eq ?_) hdiv
      field_simp [h0_rpow_ne]
      ring
  have hcov_Sreg : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
      ∀ s : Set M, MeasurableSet s → s ⊆ S_reg →
        MeasurableSet (mccannRiemMap n φ t '' s) ∧
          ∀ g_wt : M → ℝ≥0∞,
            vol.withDensity g_wt (mccannRiemMap n φ t '' s) =
              ∫⁻ x in s, J_map t x * g_wt (mccannRiemMap n φ t x) ∂vol := by
    intro t ht s hs hs_sub
    let s_k : Fin K → Set M := fun k ↦ s ∩ S_piece k
    let sz_k : Fin K → Set (EucN n) := fun k ↦ (D_res k).Ψ 0 ⁻¹' s_k k ∩ Z_reg k
    have hsk_meas : ∀ k : Fin K, MeasurableSet (s_k k) := fun k ↦ hs.inter (hS_piece_meas k)
    have hsz_meas : ∀ k : Fin K, MeasurableSet (sz_k k) := fun k ↦
      ((hsk_meas k).preimage (D_res k).hΨ0_cont.measurable).inter (hZ_reg_meas k)
    have hΨ0_sz : ∀ k : Fin K, (D_res k).Ψ 0 '' sz_k k = s_k k := fun k ↦ by
      ext x; constructor
      · rintro ⟨z, ⟨hx_sk, _⟩, rfl⟩; exact hx_sk
      · rintro ⟨hx_s, ⟨⟨z, hz, rfl⟩, hnx⟩⟩
        exact ⟨z, ⟨⟨hx_s, ⟨⟨z, hz, rfl⟩, hnx⟩⟩, hz⟩, rfl⟩
    have hΨt_sz : ∀ k : Fin K,
        (D_res k).Ψ t '' sz_k k = mccannRiemMap n φ t '' s_k k := fun k ↦ by
      rw [← hΨ0_sz k, image_image]
      refine image_congr ?_
      rintro z ⟨_, ⟨⟨hz_good, _⟩, _⟩⟩
      exact (D_res k).hΨ_eq_mccann t z hz_good
    have hΨt_inj : ∀ k : Fin K, InjOn ((D_res k).Ψ t) (sz_k k) := by
      rintro k z₁ ⟨_, ⟨⟨hz₁_good, hz₁_sinv⟩, _⟩⟩ z₂ ⟨_, ⟨⟨hz₂_good, hz₂_sinv⟩, _⟩⟩ heq
      rw [(D_res k).hΨ_eq_mccann t z₁ hz₁_good, (D_res k).hΨ_eq_mccann t z₂ hz₂_good] at heq
      exact (D_res k).hΨ0_inj hz₁_good hz₂_good (hinj_Tt ht hz₁_sinv hz₂_sinv heq)
    have himg_k_meas : ∀ k : Fin K, MeasurableSet (mccannRiemMap n φ t '' s_k k) := fun k ↦ by
      rw [← hΨt_sz k]
      exact (hsz_meas k).image_of_continuousOn_injOn_chartedSpace (EucN n) (EucN n)
        (by rintro z ⟨_, ⟨⟨hz_good, _⟩, _⟩⟩
            exact ((D_res k).hΨ_mdiff t z hz_good).continuousAt.continuousWithinAt) (hΨt_inj k)
    have hs_union : (⋃ k : Fin K, s_k k) = s := by
      ext x; simp only [mem_iUnion, s_k, mem_inter_iff]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx
        obtain ⟨k, hxk⟩ := mem_iUnion.mp (hs_sub hx)
        exact ⟨k, hx, hxk⟩
    have himg_meas : MeasurableSet (mccannRiemMap n φ t '' s) := by
      rw [← hs_union, image_iUnion]; exact MeasurableSet.iUnion himg_k_meas
    refine ⟨himg_meas, fun g_wt ↦ ?_⟩
    have hsk_disj : Pairwise fun k₁ k₂ : Fin K ↦ Disjoint (s_k k₁) (s_k k₂) :=
      fun k₁ k₂ hne ↦ (hS_piece_disj hne).mono inter_subset_right inter_subset_right
    have himg_disj : Pairwise fun k₁ k₂ : Fin K ↦
        Disjoint (mccannRiemMap n φ t '' s_k k₁) (mccannRiemMap n φ t '' s_k k₂) := by
      intro k₁ k₂ hne; rw [Set.disjoint_left]
      rintro y ⟨x₁, ⟨hx₁_s, hx₁_p⟩, rfl⟩ ⟨x₂, ⟨hx₂_s, hx₂_p⟩, heq⟩
      have hx_eq := hinj_Tt ht (hS_reg_sub_inv (hs_sub hx₁_s))
        (hS_reg_sub_inv (hs_sub hx₂_s)) heq.symm
      exact Set.disjoint_left.mp (hsk_disj hne) ⟨hx₁_s, hx₁_p⟩ (hx_eq ▸ ⟨hx₂_s, hx₂_p⟩)
    have hpiece_eq : ∀ k : Fin K,
        vol.withDensity g_wt (mccannRiemMap n φ t '' s_k k) =
          ∫⁻ x in s_k k, J_map t x * g_wt (mccannRiemMap n φ t x) ∂vol := by
      intro k
      rw [withDensity_apply _ (himg_k_meas k), ← hΨt_sz k]
      have hcov_t := b_onb.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 n)
        hdim_euc (hsz_meas k) (hΨt_inj k)
        (by rintro z ⟨_, ⟨⟨hz_good, _⟩, _⟩⟩; exact (D_res k).hΨ_mdiff t z hz_good) g_wt
      have hcov_0 := b_onb.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 n)
        hdim_euc (hsz_meas k)
        ((D_res k).hΨ0_inj.mono (by rintro _ ⟨_, ⟨⟨hz_good, _⟩, _⟩⟩; exact hz_good))
        (by rintro z ⟨_, ⟨⟨hz_good, _⟩, _⟩⟩; exact (D_res k).hΨ_mdiff 0 z hz_good)
        (fun x ↦ J_map t x * g_wt (mccannRiemMap n φ t x))
      rw [hΨ0_sz k] at hcov_0; rw [hcov_t, hcov_0]
      refine setLIntegral_congr_fun (hsz_meas k) ?_
      rintro z ⟨⟨_, hx_piece⟩, hz_reg⟩
      have ⟨⟨hz_good, _⟩, _⟩ := hz_reg
      have h0_pos := (D_res k).hΨ0_jac_pos z hz_good
      dsimp only [J_map]
      rw [hJ_real_on_piece k t z hz_reg hx_piece, (D_res k).hΨ_eq_mccann t z hz_good, ← mul_assoc,
        ← ENNReal.ofReal_mul h0_pos.le, mul_div_cancel₀ _ h0_pos.ne']
    rw [← hs_union, image_iUnion, measure_iUnion himg_disj himg_k_meas,
      lintegral_iUnion hsk_meas hsk_disj]
    exact tsum_congr hpiece_eq
  have hrenyi_scale : ∀ {ν : Measure M} [IsFiniteMeasure ν], ν ≪ vol →
      ∀ {N' : ℝ}, 0 < N' →
        TauCeti.renyiEntropy N' m ν =
          -((ENNReal.ofReal (a ^ (N'⁻¹)) *
              ∫⁻ x, ν.rnDeriv vol x * ν.rnDeriv vol x ^ (-N'⁻¹) ∂vol : ℝ≥0∞) : EReal) := by
    intro ν _ hν_ac N' hN'0
    let f_m : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal a⁻¹ * ν.rnDeriv vol x
    have hf_meas : Measurable f_m := measurable_const.mul (Measure.measurable_rnDeriv ν vol)
    have hwd_m : m.withDensity f_m = ν := by
      ext s hs
      rw [withDensity_apply _ hs]
      dsimp only [m, f_m]
      rw [Measure.restrict_smul, lintegral_smul_measure,
        lintegral_const_mul _ (Measure.measurable_rnDeriv ν vol), ← withDensity_apply _ hs,
        Measure.withDensity_rnDeriv_eq ν vol hν_ac, smul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
    conv_lhs => rw [← hwd_m]
    rw [TauCeti.renyiEntropy_withDensity hf_meas.aemeasurable (Or.inl hN'0)]
    congr 2
    dsimp only [m]
    rw [lintegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul (ENNReal.ofReal (a ^ (N'⁻¹)))
        (f := fun x ↦ ν.rnDeriv vol x * ν.rnDeriv vol x ^ (-N'⁻¹))
        ((Measure.measurable_rnDeriv ν vol).mul ((Measure.measurable_rnDeriv ν vol).pow_const _)),
      ← lintegral_const_mul (ENNReal.ofReal a) (f := fun x ↦ f_m x * f_m x ^ (-N'⁻¹))
        (hf_meas.mul (hf_meas.pow_const _))]
    refine lintegral_congr_ae ((ν.rnDeriv_lt_top vol).mono fun x hrn_lt ↦ ?_)
    dsimp only [f_m]
    by_cases hrn0 : ν.rnDeriv vol x = 0
    · simp [hrn0]
    · rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hrn_lt.ne,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr ha)]
      have hconst : ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * ENNReal.ofReal ((a⁻¹) ^ (-N'⁻¹))) =
          ENNReal.ofReal (a ^ (N'⁻¹)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), ← ENNReal.ofReal_mul ha.le]
        congr 1
        rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, Real.inv_rpow ha.le,
          ← Real.rpow_neg ha.le, neg_neg]
      calc ENNReal.ofReal a * ((ENNReal.ofReal a⁻¹ * ν.rnDeriv vol x) *
              (ENNReal.ofReal ((a⁻¹) ^ (-N'⁻¹)) * ν.rnDeriv vol x ^ (-N'⁻¹)))
          = (ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * ENNReal.ofReal ((a⁻¹) ^ (-N'⁻¹)))) *
              (ν.rnDeriv vol x * ν.rnDeriv vol x ^ (-N'⁻¹)) := by ring
        _ = ENNReal.ofReal (a ^ (N'⁻¹)) * (ν.rnDeriv vol x * ν.rnDeriv vol x ^ (-N'⁻¹)) := by
          rw [hconst]
  have hac_all : ∀ t : unitInterval, η.timeMarginal t ≪ vol := fun t ↦ by
    rw [hη_marg t]
    rcases t.2.1.eq_or_lt with ht0 | ht0
    · have h0 : mccannRiemMap n φ (t : ℝ) = id := by
        rw [← ht0]; exact funext fun x ↦ by simp [mccannRiemMap]
      rwa [h0, Measure.map_id]
    · have hJt_nz : ∀ x ∈ S_reg, J_map (t : ℝ) x ≠ 0 := fun x hx ↦
        (ENNReal.ofReal_pos.mpr ((hJ_real_props x hx).1 (t : ℝ) ⟨ht0, t.2.2⟩)).ne'
      have hac_raw := TauCeti.map_restrict_absolutelyContinuous_of_withDensity_image_eq vol
        (hm_Tt (t : ℝ)) hS_reg_meas (hJ_map_meas (t : ℝ)) hJt_nz
        (fun s hs hsS ↦ (hcov_Sreg ⟨ht0, t.2.2⟩ s hs hsS).2) hac₀_vol
      rwa [hν₀_rest_Sreg] at hac_raw
  have hJ1_pos_fin : ∀ x ∈ S_reg, J_map 1 x ≠ 0 ∧ J_map 1 x ≠ (∞ : ℝ≥0∞) := fun x hx ↦
    ⟨(ENNReal.ofReal_pos.mpr ((hJ_real_props x hx).1 1 ⟨zero_lt_one, le_rfl⟩)).ne',
      ENNReal.ofReal_ne_top⟩
  have hJac_endpoint : ∀ᵐ x ∂vol, x ∈ S_reg →
      ν₁.rnDeriv vol (mccannRiemMap n φ 1 x) = ν₀.rnDeriv vol x / J_map 1 x := by
    have hac_1 : (ν₀.restrict S_reg).map (mccannRiemMap n φ 1) ≪ vol := by
      rwa [hν₀_rest_Sreg, ← hν₁_eq_map]
    have h₁ := Measure.rnDeriv_restrict ν₀ vol hS_reg_meas
    rw [TauCeti.restrict_eq_withDensity_indicator_rnDeriv_map_restrict vol (hm_Tt 1)
      hS_reg_meas ((hinj_Tt ⟨zero_lt_one, le_rfl⟩).mono hS_reg_sub_inv)
      (fun s hs hsS ↦ (hcov_Sreg ⟨zero_lt_one, le_rfl⟩ s hs hsS).1)
      (fun s hs hsS ↦ (hcov_Sreg ⟨zero_lt_one, le_rfl⟩ s hs hsS).2) hac_1] at h₁
    have hm_ind : Measurable (S_reg.indicator fun x ↦
        J_map 1 x * (((ν₀.restrict S_reg).map (mccannRiemMap n φ 1)).rnDeriv vol
          (mccannRiemMap n φ 1 x))) :=
      ((hJ_map_meas 1).mul
        ((Measure.measurable_rnDeriv _ vol).comp (hm_Tt 1))).indicator hS_reg_meas
    filter_upwards [h₁.symm.trans (vol.rnDeriv_withDensity hm_ind)] with x hx hxS
    rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS, hν₀_rest_Sreg, ← hν₁_eq_map] at hx
    exact (ENNReal.eq_div_iff (hJ1_pos_fin x hxS).1 (hJ1_pos_fin x hxS).2).mpr hx.symm
  refine ⟨η, hη_plan, fun t ↦ hm_ac_vol.mpr (hac_all t), fun t N' hN' ↦ ?_,
    fun B₀ B₁ C_dens hB₀ hB₁ h₀ h₁ t A hA ↦ ?_⟩
  · have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN'0 : 0 < N' := lt_of_lt_of_le zero_lt_one (hn_real.trans hN')
    have : IsProbabilityMeasure η := hη_plan.isProbabilityMeasure
    have h1mt_cast : (1 : EReal) - ((t : ℝ) : EReal) = ((1 - (t : ℝ) : ℝ) : EReal) := by norm_cast
    rw [hrenyi_scale (hac_all t) hN'0, hrenyi_scale hac₀_vol hN'0, hrenyi_scale hac₁_vol hN'0,
      h1mt_cast, ← EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr t.2.2) t.2.1,
      EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    set k_scale : ℝ≥0∞ := ENNReal.ofReal (a ^ (N'⁻¹))
    set I₀ := ∫⁻ x, ν₀.rnDeriv vol x * ν₀.rnDeriv vol x ^ (-N'⁻¹) ∂vol
    set I₁ := ∫⁻ x, ν₁.rnDeriv vol x * ν₁.rnDeriv vol x ^ (-N'⁻¹) ∂vol
    set It := ∫⁻ x, (η.timeMarginal t).rnDeriv vol x *
      (η.timeMarginal t).rnDeriv vol x ^ (-N'⁻¹) ∂vol
    suffices hI_le : ENNReal.ofReal (1 - (t : ℝ)) * I₀ + ENNReal.ofReal (t : ℝ) * I₁ ≤ It by
      calc ENNReal.ofReal (1 - (t : ℝ)) * (k_scale * I₀) +
              ENNReal.ofReal (t : ℝ) * (k_scale * I₁)
          = k_scale * (ENNReal.ofReal (1 - (t : ℝ)) * I₀ + ENNReal.ofReal (t : ℝ) * I₁) := by ring
        _ ≤ k_scale * It := mul_le_mul_right hI_le k_scale
    rcases t.2.1.eq_or_lt with ht0 | ht0
    · have ht_zero : t = 0 := Subtype.ext ht0.symm
      subst ht_zero
      have hm0 : η.timeMarginal 0 = ν₀ := hη_plan.timeMarginal_zero
      simp [It, I₀, hm0]
    rcases t.2.2.eq_or_lt with ht1 | ht1
    · have ht_one : t = 1 := Subtype.ext ht1
      subst ht_one
      have hm1 : η.timeMarginal 1 = ν₁ := hη_plan.timeMarginal_one
      simp [It, I₁, hm1]
    have hJt_pos_fin : ∀ x ∈ S_reg,
        J_map (t : ℝ) x ≠ 0 ∧ J_map (t : ℝ) x ≠ (∞ : ℝ≥0∞) := fun x hx ↦
      ⟨(ENNReal.ofReal_pos.mpr ((hJ_real_props x hx).1 (t : ℝ) ⟨ht0, ht1.le⟩)).ne',
        ENNReal.ofReal_ne_top⟩
    have hac_t_raw : (ν₀.restrict S_reg).map (mccannRiemMap n φ (t : ℝ)) ≪ vol := by
      rw [hν₀_rest_Sreg, ← hη_marg t]; exact hac_all t
    let Φ_fn : ℝ≥0∞ → ℝ≥0∞ := fun u ↦ u * u ^ (-N'⁻¹)
    have hΦ0 : Φ_fn 0 = 0 := zero_mul _
    have hlint_t := TauCeti.lintegral_comp_rnDeriv_map_restrict vol (hm_Tt (t : ℝ)) hS_reg_meas
      ((hinj_Tt ⟨ht0, ht1.le⟩).mono hS_reg_sub_inv)
      (fun s hs hsS ↦ (hcov_Sreg ⟨ht0, ht1.le⟩ s hs hsS).1)
      (hJ_map_meas (t : ℝ)) hJt_pos_fin
      (fun s hs hsS ↦ (hcov_Sreg ⟨ht0, ht1.le⟩ s hs hsS).2) hac_t_raw hΦ0
    rw [hν₀_rest_Sreg, ← hη_marg t] at hlint_t
    dsimp only [It, Φ_fn] at hlint_t ⊢
    rw [hlint_t]
    have hI₀_eq : I₀ = ∫⁻ x in S_reg, ν₀.rnDeriv vol x * ν₀.rnDeriv vol x ^ (-N'⁻¹) ∂vol := by
      have h1 : I₀ = ∫⁻ x, ν₀.rnDeriv vol x ^ (-N'⁻¹) ∂ν₀ := by
        dsimp only [I₀]
        exact lintegral_rnDeriv_mul hac₀_vol
          ((Measure.measurable_rnDeriv ν₀ vol).pow_const (-N'⁻¹)).aemeasurable
      have h2 : ∫⁻ x, ν₀.rnDeriv vol x ^ (-N'⁻¹) ∂ν₀ =
          ∫⁻ x, ν₀.rnDeriv vol x ^ (-N'⁻¹) ∂(ν₀.restrict S_reg) :=
        congrArg (fun μ : Measure M ↦ ∫⁻ x, ν₀.rnDeriv vol x ^ (-N'⁻¹) ∂μ) hν₀_rest_Sreg.symm
      have hwd : ν₀.restrict S_reg = (vol.restrict S_reg).withDensity (ν₀.rnDeriv vol) := by
        conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν₀ vol hac₀_vol]
        exact restrict_withDensity hS_reg_meas _
      have h3 : ∫⁻ x, ν₀.rnDeriv vol x ^ (-N'⁻¹) ∂(ν₀.restrict S_reg) =
          ∫⁻ x in S_reg, ν₀.rnDeriv vol x * ν₀.rnDeriv vol x ^ (-N'⁻¹) ∂vol := by
        conv_lhs => rw [hwd]
        exact lintegral_withDensity_eq_lintegral_mul₀
          (Measure.measurable_rnDeriv ν₀ vol).aemeasurable
          ((Measure.measurable_rnDeriv ν₀ vol).pow_const (-N'⁻¹)).aemeasurable
      exact (h1.trans h2).trans h3
    have hI₁_eq : I₁ = ∫⁻ x in S_reg,
        ν₀.rnDeriv vol x * ν₁.rnDeriv vol (mccannRiemMap n φ 1 x) ^ (-N'⁻¹) ∂vol := by
      have h1 : I₁ = ∫⁻ y, ν₁.rnDeriv vol y ^ (-N'⁻¹) ∂ν₁ := by
        dsimp only [I₁]
        exact lintegral_rnDeriv_mul hac₁_vol
          ((Measure.measurable_rnDeriv ν₁ vol).pow_const (-N'⁻¹)).aemeasurable
      have h2 : ∫⁻ y, ν₁.rnDeriv vol y ^ (-N'⁻¹) ∂ν₁ =
          ∫⁻ x, ν₁.rnDeriv vol (mccannRiemMap n φ 1 x) ^ (-N'⁻¹) ∂(ν₀.restrict S_reg) := by
        have hmap : ∫⁻ y, ν₁.rnDeriv vol y ^ (-N'⁻¹) ∂ν₁ =
            ∫⁻ y, ν₁.rnDeriv vol y ^ (-N'⁻¹) ∂(ν₀.map (mccannRiemMap n φ 1)) :=
          congrArg (fun μ : Measure M ↦ ∫⁻ y, ν₁.rnDeriv vol y ^ (-N'⁻¹) ∂μ) hν₁_eq_map
        have hrest : ∫⁻ x, ν₁.rnDeriv vol (mccannRiemMap n φ 1 x) ^ (-N'⁻¹) ∂ν₀ =
            ∫⁻ x, ν₁.rnDeriv vol (mccannRiemMap n φ 1 x) ^ (-N'⁻¹) ∂(ν₀.restrict S_reg) :=
          congrArg (fun μ : Measure M ↦
            ∫⁻ x, ν₁.rnDeriv vol (mccannRiemMap n φ 1 x) ^ (-N'⁻¹) ∂μ) hν₀_rest_Sreg.symm
        exact hmap.trans ((lintegral_map ((Measure.measurable_rnDeriv ν₁ vol).pow_const (-N'⁻¹))
          (hm_Tt 1)).trans hrest)
      have hwd : ν₀.restrict S_reg = (vol.restrict S_reg).withDensity (ν₀.rnDeriv vol) := by
        conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν₀ vol hac₀_vol]
        exact restrict_withDensity hS_reg_meas _
      have h3 : ∫⁻ x, ν₁.rnDeriv vol (mccannRiemMap n φ 1 x) ^ (-N'⁻¹) ∂(ν₀.restrict S_reg) =
          ∫⁻ x in S_reg,
            ν₀.rnDeriv vol x * ν₁.rnDeriv vol (mccannRiemMap n φ 1 x) ^ (-N'⁻¹) ∂vol := by
        conv_lhs => rw [hwd]
        exact lintegral_withDensity_eq_lintegral_mul₀
          (Measure.measurable_rnDeriv ν₀ vol).aemeasurable
          (((Measure.measurable_rnDeriv ν₁ vol).pow_const (-N'⁻¹)).comp (hm_Tt 1)).aemeasurable
      exact (h1.trans h2).trans h3
    rw [hI₀_eq, hI₁_eq,
      ← lintegral_const_mul (ENNReal.ofReal (1 - (t : ℝ)))
        (f := fun x ↦ ν₀.rnDeriv vol x * ν₀.rnDeriv vol x ^ (-N'⁻¹))
        ((Measure.measurable_rnDeriv ν₀ vol).mul
          ((Measure.measurable_rnDeriv ν₀ vol).pow_const (-N'⁻¹))),
      ← lintegral_const_mul (ENNReal.ofReal (t : ℝ))
        (f := fun x ↦ ν₀.rnDeriv vol x * ν₁.rnDeriv vol (mccannRiemMap n φ 1 x) ^ (-N'⁻¹))
        ((Measure.measurable_rnDeriv ν₀ vol).mul
          (((Measure.measurable_rnDeriv ν₁ vol).pow_const (-N'⁻¹)).comp (hm_Tt 1))),
      ← lintegral_add_left
        (f := fun x ↦
          ENNReal.ofReal (1 - (t : ℝ)) * (ν₀.rnDeriv vol x * ν₀.rnDeriv vol x ^ (-N'⁻¹)))
        (measurable_const.mul ((Measure.measurable_rnDeriv ν₀ vol).mul
          ((Measure.measurable_rnDeriv ν₀ vol).pow_const (-N'⁻¹))))]
    refine lintegral_mono_ae ((ae_restrict_iff' hS_reg_meas).mpr ?_)
    filter_upwards [ν₀.rnDeriv_lt_top vol, hJac_endpoint] with x hrn_lt hJac1_x hxS
    by_cases hrn0 : ν₀.rnDeriv vol x = 0
    · simp [hrn0]
    · set r₀ := (ν₀.rnDeriv vol x).toReal
      have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos hrn0 hrn_lt.ne
      have hrn_eq : ν₀.rnDeriv vol x = ENNReal.ofReal r₀ := (ENNReal.ofReal_toReal hrn_lt.ne).symm
      have hjt_pos : 0 < J_real (t : ℝ) x := (hJ_real_props x hxS).1 (t : ℝ) ⟨ht0, ht1.le⟩
      have hj1_pos : 0 < J_real 1 x := (hJ_real_props x hxS).1 1 ⟨zero_lt_one, le_rfl⟩
      have hconc := (hJ_real_props x hxS).2 hN' (t : ℝ) ⟨ht0, ht1⟩
      have hpt := ennreal_pointwise_renyi_zero_bound hN'0 ht0 ht1 hr₀_pos hjt_pos hj1_pos hconc
      rw [hJac1_x hxS, hrn_eq]
      refine le_trans (le_of_eq ?_) hpt
      ring
  · let s : Set M := S_reg ∩ B₀ ∩ (mccannRiemMap n φ 1 ⁻¹' B₁) ∩
      (mccannRiemMap n φ (t : ℝ) ⁻¹' A)
    have hs_meas : MeasurableSet s :=
      ((hS_reg_meas.inter hB₀).inter (hB₁.preimage (hm_Tt 1))).inter
        (hA.preimage (hm_Tt (t : ℝ)))
    have hs_Sreg : s ⊆ S_reg := by rintro _ ⟨⟨⟨hxS, _⟩, _⟩, _⟩; exact hxS
    have hs_B₀ : s ⊆ B₀ := by rintro _ ⟨⟨⟨_, hx0⟩, _⟩, _⟩; exact hx0
    have hs_B₁ : mccannRiemMap n φ 1 '' s ⊆ B₁ := by rintro _ ⟨x, ⟨⟨_, hx1⟩, _⟩, rfl⟩; exact hx1
    have hs_A : mccannRiemMap n φ (t : ℝ) '' s ⊆ A := by rintro _ ⟨x, ⟨_, hxA⟩, rfl⟩; exact hxA
    have hpre_sub : mccannRiemMap n φ (t : ℝ) ⁻¹' A ⊆
        ((s ∪ S_regᶜ) ∪ B₀ᶜ) ∪ (mccannRiemMap n φ 1 ⁻¹' B₁ᶜ) := by
      intro x hxA
      by_cases hxS : x ∈ S_reg
      · by_cases hx0 : x ∈ B₀
        · by_cases hx1 : mccannRiemMap n φ 1 x ∈ B₁
          · exact Or.inl (Or.inl (Or.inl ⟨⟨⟨hxS, hx0⟩, hx1⟩, hxA⟩))
          · exact Or.inr hx1
        · exact Or.inl (Or.inr hx0)
      · exact Or.inl (Or.inl (Or.inr hxS))
    have hmarg_split : η.timeMarginal t A ≤ ν₀ s + ν₀ B₀ᶜ + ν₁ B₁ᶜ := by
      rw [hη_marg t, Measure.map_apply (hm_Tt (t : ℝ)) hA]
      calc ν₀ (mccannRiemMap n φ (t : ℝ) ⁻¹' A)
          ≤ ν₀ (((s ∪ S_regᶜ) ∪ B₀ᶜ) ∪ (mccannRiemMap n φ 1 ⁻¹' B₁ᶜ)) := measure_mono hpre_sub
        _ ≤ ν₀ ((s ∪ S_regᶜ) ∪ B₀ᶜ) + ν₀ (mccannRiemMap n φ 1 ⁻¹' B₁ᶜ) := measure_union_le _ _
        _ ≤ (ν₀ (s ∪ S_regᶜ) + ν₀ B₀ᶜ) + ν₀ (mccannRiemMap n φ 1 ⁻¹' B₁ᶜ) :=
            add_le_add_left (measure_union_le _ _) _
        _ ≤ ((ν₀ s + ν₀ S_regᶜ) + ν₀ B₀ᶜ) + ν₀ (mccannRiemMap n φ 1 ⁻¹' B₁ᶜ) :=
            add_le_add_left (add_le_add_left (measure_union_le _ _) _) _
        _ = ν₀ s + ν₀ B₀ᶜ + ν₁ B₁ᶜ := by
            rw [hν₀_Sreg_compl, add_zero, hν₁_eq_map, Measure.map_apply (hm_Tt 1) hB₁.compl]
    suffices hs_bound : ν₀ s ≤ ((2 : ℝ≥0∞) ^ n * C_dens) * m A by
      exact hmarg_split.trans (add_le_add_left (add_le_add_left hs_bound _) _)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h2n_ge1 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rcases t.2.1.eq_or_lt with ht0 | ht0
    · have h0_id : mccannRiemMap n φ (t : ℝ) = id := by
        rw [← ht0]; exact funext fun x ↦ by simp [mccannRiemMap]
      have hs_sub_A : s ⊆ A := by
        rintro x ⟨_, hxA⟩; rwa [mem_preimage, h0_id, id_eq] at hxA
      calc ν₀ s ≤ C_dens * m s := h₀ s hs_meas hs_B₀
        _ ≤ C_dens * m A := mul_le_mul_right (measure_mono hs_sub_A) C_dens
        _ = 1 * (C_dens * m A) := (one_mul _).symm
        _ ≤ (2 : ℝ≥0∞) ^ n * (C_dens * m A) := mul_le_mul_left h2n_ge1 _
        _ = ((2 : ℝ≥0∞) ^ n * C_dens) * m A := (mul_assoc _ _ _).symm
    rcases le_or_gt (t : ℝ) (1 / 2) with ht_half | ht_half
    · have ht1 : (t : ℝ) < 1 := by linarith
      have hvol_s : vol s ≤ (2 : ℝ≥0∞) ^ n * vol A := by
        have hpt : ∀ x ∈ s, (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ n * J_map (t : ℝ) x := by
          intro x hx
          have hxS := hs_Sreg hx
          have hjt_pos := (hJ_real_props x hxS).1 (t : ℝ) ⟨ht0, ht1.le⟩
          have hj1_pos := (hJ_real_props x hxS).1 1 ⟨zero_lt_one, le_rfl⟩
          have hconc := (hJ_real_props x hxS).2 (le_rfl : (n : ℝ) ≤ n) (t : ℝ) ⟨ht0, ht1⟩
          have hhalf_le : (1 / 2 : ℝ) ≤ (J_real (t : ℝ) x) ^ ((n : ℝ)⁻¹) := by
            have hnn : 0 ≤ (t : ℝ) * (J_real 1 x) ^ ((n : ℝ)⁻¹) :=
              mul_nonneg ht0.le (Real.rpow_nonneg hj1_pos.le _)
            linarith
          have hpow := pow_le_pow_left₀ (by positivity) hhalf_le n
          rw [← Real.rpow_natCast ((J_real (t : ℝ) x) ^ _),
            ← Real.rpow_mul hjt_pos.le, inv_mul_cancel₀ hn_ne, Real.rpow_one] at hpow
          have hmul2 : (1 : ℝ) ≤ (2 : ℝ) ^ n * J_real (t : ℝ) x := by
            have h1 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
              rw [← mul_pow, mul_one_div_cancel two_ne_zero, one_pow]
            calc (1 : ℝ) = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := h1.symm
              _ ≤ (2 : ℝ) ^ n * J_real (t : ℝ) x :=
                mul_le_mul_of_nonneg_left hpow (pow_nonneg zero_le_two n)
          have henn := ENNReal.ofReal_le_ofReal hmul2
          rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (pow_nonneg zero_le_two n),
            ENNReal.ofReal_pow zero_le_two n, ENNReal.ofReal_ofNat] at henn
          simpa [J_map] using henn
        have hcov_1 := (hcov_Sreg ⟨ht0, ht1.le⟩ s hs_meas hs_Sreg).2 (1 : M → ℝ≥0∞)
        simp only [withDensity_one, Pi.one_apply, mul_one] at hcov_1
        calc vol s = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂vol := by simp
          _ ≤ ∫⁻ x in s, (2 : ℝ≥0∞) ^ n * J_map (t : ℝ) x ∂vol :=
              setLIntegral_mono ((hJ_map_meas (t : ℝ)).const_mul _) hpt
          _ = (2 : ℝ≥0∞) ^ n * ∫⁻ x in s, J_map (t : ℝ) x ∂vol :=
              lintegral_const_mul _ (hJ_map_meas (t : ℝ))
          _ = (2 : ℝ≥0∞) ^ n * vol (mccannRiemMap n φ (t : ℝ) '' s) := by rw [← hcov_1]
          _ ≤ (2 : ℝ≥0∞) ^ n * vol A := mul_le_mul_right (measure_mono hs_A) _
      calc ν₀ s ≤ C_dens * m s := h₀ s hs_meas hs_B₀
        _ = C_dens * (ENNReal.ofReal a * vol s) := by
            dsimp only [m]; rw [smul_apply, smul_eq_mul]
        _ ≤ C_dens * (ENNReal.ofReal a * ((2 : ℝ≥0∞) ^ n * vol A)) :=
            mul_le_mul_right (mul_le_mul_right hvol_s _) _
        _ = ((2 : ℝ≥0∞) ^ n * C_dens) * m A := by
            dsimp only [m]; rw [smul_apply, smul_eq_mul]; ring
    · let img1 := mccannRiemMap n φ 1 '' s
      have himg1_meas : MeasurableSet img1 :=
        (hcov_Sreg ⟨zero_lt_one, le_rfl⟩ s hs_meas hs_Sreg).1
      have hν₀_le_ν₁ : ν₀ s ≤ ν₁ img1 := by
        rw [hν₁_eq_map, Measure.map_apply (hm_Tt 1) himg1_meas]
        exact measure_mono (subset_preimage_image _ _)
      have hvol_img1 : vol img1 ≤ (2 : ℝ≥0∞) ^ n * vol A := by
        have hcov_1 := (hcov_Sreg ⟨zero_lt_one, le_rfl⟩ s hs_meas hs_Sreg).2 (1 : M → ℝ≥0∞)
        have hcov_t := (hcov_Sreg ⟨ht0, t.2.2⟩ s hs_meas hs_Sreg).2 (1 : M → ℝ≥0∞)
        simp only [withDensity_one, Pi.one_apply, mul_one] at hcov_1 hcov_t
        have hpt : ∀ x ∈ s, J_map 1 x ≤ (2 : ℝ≥0∞) ^ n * J_map (t : ℝ) x := by
          intro x hx
          rcases t.2.2.eq_or_lt with ht1 | ht1
          · rw [ht1]
            exact le_mul_of_one_le_left' h2n_ge1
          · have hxS := hs_Sreg hx
            have hjt_pos := (hJ_real_props x hxS).1 (t : ℝ) ⟨ht0, ht1.le⟩
            have hj1_pos := (hJ_real_props x hxS).1 1 ⟨zero_lt_one, le_rfl⟩
            have hconc := (hJ_real_props x hxS).2 (le_rfl : (n : ℝ) ≤ n) (t : ℝ) ⟨ht0, ht1⟩
            have hhalf_le : (1 / 2 : ℝ) * (J_real 1 x) ^ ((n : ℝ)⁻¹) ≤
                (J_real (t : ℝ) x) ^ ((n : ℝ)⁻¹) := by
              have h1mt : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht1.le
              have hrp_nn : 0 ≤ (J_real 1 x) ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg hj1_pos.le _
              have hmul : (1 / 2 : ℝ) * (J_real 1 x) ^ ((n : ℝ)⁻¹) ≤
                  (t : ℝ) * (J_real 1 x) ^ ((n : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_right ht_half.le hrp_nn
              linarith
            have hpow := pow_le_pow_left₀ (by positivity) hhalf_le n
            rw [mul_pow, ← Real.rpow_natCast ((J_real 1 x) ^ _),
              ← Real.rpow_mul hj1_pos.le, ← Real.rpow_natCast ((J_real (t : ℝ) x) ^ _),
              ← Real.rpow_mul hjt_pos.le, inv_mul_cancel₀ hn_ne, Real.rpow_one,
              Real.rpow_one] at hpow
            have hmul2 : J_real 1 x ≤ (2 : ℝ) ^ n * J_real (t : ℝ) x := by
              have h1 : (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * J_real 1 x) = J_real 1 x := by
                rw [← mul_assoc, ← mul_pow, mul_one_div_cancel two_ne_zero, one_pow, one_mul]
              calc J_real 1 x = (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * J_real 1 x) := h1.symm
                _ ≤ (2 : ℝ) ^ n * J_real (t : ℝ) x :=
                  mul_le_mul_of_nonneg_left hpow (pow_nonneg zero_le_two n)
            have henn := ENNReal.ofReal_le_ofReal hmul2
            rw [ENNReal.ofReal_mul (pow_nonneg zero_le_two n),
              ENNReal.ofReal_pow zero_le_two n, ENNReal.ofReal_ofNat] at henn
            simpa [J_map] using henn
        calc vol img1 = ∫⁻ x in s, J_map 1 x ∂vol := hcov_1
          _ ≤ ∫⁻ x in s, (2 : ℝ≥0∞) ^ n * J_map (t : ℝ) x ∂vol :=
              setLIntegral_mono ((hJ_map_meas (t : ℝ)).const_mul _) hpt
          _ = (2 : ℝ≥0∞) ^ n * ∫⁻ x in s, J_map (t : ℝ) x ∂vol :=
              lintegral_const_mul _ (hJ_map_meas (t : ℝ))
          _ = (2 : ℝ≥0∞) ^ n * vol (mccannRiemMap n φ (t : ℝ) '' s) := by rw [← hcov_t]
          _ ≤ (2 : ℝ≥0∞) ^ n * vol A := mul_le_mul_right (measure_mono hs_A) _
      calc ν₀ s ≤ ν₁ img1 := hν₀_le_ν₁
        _ ≤ C_dens * m img1 := h₁ img1 himg1_meas hs_B₁
        _ = C_dens * (ENNReal.ofReal a * vol img1) := by
            dsimp only [m]; rw [smul_apply, smul_eq_mul]
        _ ≤ C_dens * (ENNReal.ofReal a * ((2 : ℝ≥0∞) ^ n * vol A)) :=
            mul_le_mul_right (mul_le_mul_right hvol_img1 _) _
        _ = ((2 : ℝ≥0∞) ^ n * C_dens) * m A := by
            dsimp only [m]; rw [smul_apply, smul_eq_mul]; ring

end ManifoldCD

/-! ### 6. Specialization to Smooth Strictly Convex Hypersurfaces `SmoothBoundaryMMS P hd β hβ` -/

section SmoothBoundarySpecialization

variable {d : ℕ} (P : ConvexPolytope d)

/-- **Unconditional `CurvatureDimension 0 (d - 1)` on Smooth Strictly Convex Hypersurfaces**:
for every full-dimensional compact convex `d`-polytope `P` (`3 ≤ d`) and
`smoothBetaThreshold P < β`, `SmoothBoundaryMMS P hd β hβ` satisfies Sturm's
`CurvatureDimension 0 ((d : ℝ) - 1)`. -/
theorem smoothBoundary_curvatureDimension_zero (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) :
    (SmoothBoundaryMMS P hd β hβ).CurvatureDimension 0 ((d : ℝ) - 1) := by
  have hd_sub : 1 ≤ d - 1 := by omega
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hCD_vol : (TauCeti.MetricMeasureSpace.ofFinite
      (TauCeti.riemannianVolume (𝓡 (d - 1)) (SmoothBoundary P hd β hβ))).CurvatureDimension
      0 ((d : ℝ) - 1) := by
    rw [← hd_cast]
    exact riemannianVolume_curvatureDimension_zero hd_sub
      (smoothBoundary_ricciTensor_nonneg P (hd := hd) (β := β) (hβ := hβ))
  -- Scale `riemannianVolume` by `(smoothArea P hd β hβ)⁻¹ > 0` via `HomotheticMMSEquiv`:
  let hA_pos := smoothArea_pos P hd β hβ
  let E_scale : HomotheticMMSEquiv
      (TauCeti.MetricMeasureSpace.ofFinite
        (TauCeti.riemannianVolume (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)))
      (SmoothBoundaryMMS P hd β hβ) 1 (smoothArea P hd β hβ)⁻¹ := {
    equiv := Equiv.refl _
    hr := one_pos
    hc := inv_pos.mpr hA_pos
    dist_map := fun x₁ x₂ ↦ (one_mul _).symm
    reference_eq := by
      rw [reference_smoothBoundaryMMS, TauCeti.MetricMeasureSpace.reference_ofFinite,
        Equiv.coe_refl, Measure.map_id, smoothBoundaryMeasure, ENNReal.ofReal_inv_of_pos hA_pos]
  }
  have hN_ge : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  simpa [zero_div] using E_scale.curvatureDimension hN_ge hCD_vol

/-- **Unconditional `CurvatureDimensionInfinity 0` on Smooth Strictly Convex Hypersurfaces**:
for every full-dimensional compact convex `d`-polytope `P` (`3 ≤ d`) and
`smoothBetaThreshold P < β`, `SmoothBoundaryMMS P hd β hβ` satisfies Lott–Sturm–Villani
`CurvatureDimensionInfinity 0`. -/
theorem smoothBoundary_curvatureDimensionInfinity_zero (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) :
    (SmoothBoundaryMMS P hd β hβ).CurvatureDimensionInfinity 0 := by
  have hN_ge : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have : IsFiniteMeasure (SmoothBoundaryMMS P hd β hβ).reference := by
    rw [reference_smoothBoundaryMMS]
    infer_instance
  exact curvatureDimensionInfinity_of_curvatureDimension (SmoothBoundaryMMS P hd β hβ)
    (support_smoothBoundaryMMS_eq_univ P hd β hβ) hN_ge
    (smoothBoundary_curvatureDimension_zero P hd hβ)

/-- **Dynamic Optimal Plan + Rényi Convexity + Uniform `2 ^ (d - 1)` Tail Bound on `M_β`**:
for every full-dimensional compact convex `d`-polytope `P` (`3 ≤ d`) and
`smoothBetaThreshold P < β`, any two absolutely continuous probability measures `μ₀, μ₁` on
`SmoothBoundary P hd β hβ` admit a quadratic optimal dynamic plan `η` whose time marginals are
absolutely continuous, satisfy flat Rényi displacement convexity for all `N' ≥ d - 1`, and obey
the uniform `2 ^ (d - 1)` density tail bound. -/
theorem smoothBoundary_dynamic_plan_zero_with_tail (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β)
    {μ₀ μ₁ : ProbabilityMeasure (SmoothBoundary P hd β hβ)}
    (hac₀ : (μ₀ : Measure (SmoothBoundary P hd β hβ)) ≪ smoothBoundaryMeasure P hd β hβ)
    (hac₁ : (μ₁ : Measure (SmoothBoundary P hd β hβ)) ≪ smoothBoundaryMeasure P hd β hβ) :
    let m := smoothBoundaryMeasure P hd β hβ
    ∃ η : Measure C(unitInterval, SmoothBoundary P hd β hβ),
      η.IsQuadraticOptimalDynamicPlan μ₀ μ₁ ∧
      (∀ t : unitInterval, η.timeMarginal t ≪ m) ∧
      (∀ (t : unitInterval) (N' : ℝ), (d : ℝ) - 1 ≤ N' →
        TauCeti.renyiEntropy N' m (η.timeMarginal t) ≤
          ((1 - (t : ℝ)) : EReal) *
              TauCeti.renyiEntropy N' m (μ₀ : Measure (SmoothBoundary P hd β hβ)) +
            ((t : ℝ) : EReal) *
              TauCeti.renyiEntropy N' m (μ₁ : Measure (SmoothBoundary P hd β hβ))) ∧
      (∀ (B₀ B₁ : Set (SmoothBoundary P hd β hβ)) (C_dens : ℝ≥0∞),
        MeasurableSet B₀ → MeasurableSet B₁ →
        (∀ s, MeasurableSet s → s ⊆ B₀ →
          (μ₀ : Measure (SmoothBoundary P hd β hβ)) s ≤ C_dens * m s) →
        (∀ s, MeasurableSet s → s ⊆ B₁ →
          (μ₁ : Measure (SmoothBoundary P hd β hβ)) s ≤ C_dens * m s) →
        ∀ (t : unitInterval) (A : Set (SmoothBoundary P hd β hβ)), MeasurableSet A →
          η.timeMarginal t A ≤
            ((2 : ℝ≥0∞) ^ (d - 1) * C_dens) * m A +
              (μ₀ : Measure (SmoothBoundary P hd β hβ)) B₀ᶜ +
              (μ₁ : Measure (SmoothBoundary P hd β hβ)) B₁ᶜ) := by
  have hd_sub : 1 ≤ d - 1 := by omega
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hA_inv : 0 < (smoothArea P hd β hβ)⁻¹ := inv_pos.mpr (smoothArea_pos P hd β hβ)
  have hm_eq : smoothBoundaryMeasure P hd β hβ =
      ENNReal.ofReal (smoothArea P hd β hβ)⁻¹ •
        TauCeti.riemannianVolume (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) := by
    rw [smoothBoundaryMeasure, ENNReal.ofReal_inv_of_pos (smoothArea_pos P hd β hβ)]
  intro m
  dsimp only [m]
  rw [hm_eq] at hac₀ hac₁ ⊢
  rw [← hd_cast]
  exact riemannianVolume_dynamic_plan_with_tail hd_sub
    (smoothBoundary_ricciTensor_nonneg P (hd := hd) (β := β) (hβ := hβ)) hA_inv hac₀ hac₁

/-- **Unconditional `DynamicCurvatureDimension 0 (d - 1)` on Smooth Strictly Convex Hypersurfaces**:
for every full-dimensional compact convex `d`-polytope `P` (`3 ≤ d`) and
`smoothBetaThreshold P < β`, `SmoothBoundaryMMS P hd β hβ` satisfies Sturm's dynamic
`DynamicCurvatureDimension 0 ((d : ℝ) - 1)`. -/
theorem smoothBoundary_dynamicCurvatureDimension_zero (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) :
    (SmoothBoundaryMMS P hd β hβ).DynamicCurvatureDimension 0 ((d : ℝ) - 1) := by
  have hN_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [TauCeti.MetricMeasureSpace.dynamicCurvatureDimension_zero_iff hN_pos]
  refine ⟨support_smoothBoundaryMMS_eq_univ P hd β hβ, fun μ₀ μ₁ hac₀ hac₁ _ _ ↦ ?_⟩
  rw [reference_smoothBoundaryMMS] at hac₀ hac₁ ⊢
  obtain ⟨η, hη, _, hrenyi, _⟩ :=
    smoothBoundary_dynamic_plan_zero_with_tail P hd hβ hac₀ hac₁
  exact ⟨η, hη, hrenyi⟩

end SmoothBoundarySpecialization

end GlobalCDProof

end RoughRicciPolytopes

end



