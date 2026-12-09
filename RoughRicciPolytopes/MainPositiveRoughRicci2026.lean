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

public import RoughRicciPolytopes.Polytopes.RadialBiLipschitz
public import RoughRicciPolytopes.BoundaryAlexandrov.BoundaryCDAndRCD
public import RoughRicciPolytopes.Polytopes.SkeletonPathStretch
public import RoughRicciPolytopes.SphereCD.SpindleSharpness
public import RoughRicciPolytopes.RoughTransport.SharpCalibration
public import RoughRicciPolytopes.Midsphere3.CanonicalI1Witness
public import RoughRicciPolytopes.Midsphere3.CanonicalI2I3Witness
public import RoughRicciPolytopes.Midsphere3.SphericalRingLemma
public import RoughRicciPolytopes.BoundaryRoughCD.BonnetMyersNoGo
public import RoughRicciPolytopes.BoundaryRoughCD.IcosahedronAndNets
public import RoughRicciPolytopes.Families.NonVacuousBenchmarksV7
public import RoughRicciPolytopes.Families.RegularDiametersAndV7Refinements
public import RoughRicciPolytopes.BoundaryRoughCD.DimensionOptimality
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Positive Rough Ricci Curvature on Polytopal Boundaries (2026)

Master re-export module for Pablo Suárez-Serrato, *"Positive rough Ricci curvature on
polytopal boundaries and their 1-skeletons"* (`PositiveRoughRicciPolytopes-2026.tex`, 2026),
built unconditionally in Lean 4 (`v4.36.0`) with zero `sorry`, zero custom axioms, zero
`native_decide`, and zero hidden geometric typeclasses.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

namespace RoughRicciPolytopes

/-- Bundled Alexandrov-Lott-Sturm-Villani boundary geometry for `3 ≤ d`: `CBB(0)`, non-branching
geodesics, `CD(0, d - 1)`, `CD(0, ∞)`, and `RCD(0, d - 1)`. -/
-- tier: T1
theorem thm_boundary_alexandrov_cd_2026 {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    TauCeti.IsCBBZeroSpace (BoundaryPoint P) ∧
    (TauCeti.geodesicPaths (BoundaryPoint P)).IsNonbranchingGeodesics ∧
    (BoundaryPolytopeMMS P).CurvatureDimension 0 ((d : ℝ) - 1) ∧
    (BoundaryPolytopeMMS P).CurvatureDimensionInfinity 0 ∧
    RCD (BoundaryPolytopeMMS P) 0 ((d : ℝ) - 1) := by
  have hCD := thm_boundary_alexandrov_cd (P := P) hd
  exact ⟨thm_boundary_isCBBZeroSpace P hd, thm_boundary_isNonbranchingGeodesics P hd,
    hCD.2.2.2.2.1, hCD.2.2.2.2.2.1, hCD.2.2.2.2.2.2.2.1⟩

/-- Extended spurious-threshold characterization (`thm:sharp-vacuity-calibration`): bundles
`thm_sharp_vacuity_calibration` with `RoughLambdaCurv M Λ h 0` for all `Λ ≥ 1` and
`h ≥ diam(supp[m]) / (4 * Λ)`. -/
-- tier: T1
theorem prop_spurious_thresholds {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X)
    (hbdd : Bornology.IsBounded M.support)
    (hpos : ∃ x y : X, x ∈ M.support ∧ y ∈ M.support ∧ x ≠ y) :
    let D := Metric.diam M.support
    (∀ {Λ h N : ℝ}, 1 ≤ Λ → 1 ≤ N → D / (4 * Λ) ≤ h →
      RoughLambdaCD M Λ h N ∧ RoughLambdaCurv M Λ h 0) ∧
    (∀ {h N : ℝ}, 1 ≤ N → D / 4 ≤ h → RoughCD M h 0 N ∧ RoughCurv M h 0) ∧
    (∀ {h N : ℝ}, 1 ≤ N → D / 2 ≤ h → RoughCDs M h 0 N) := by
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := hpos
  have hD_pos : 0 < Metric.diam M.support :=
    (dist_pos.mpr hxy₀).trans_le (Metric.dist_le_diam_of_mem hbdd hx₀ hy₀)
  have _ := thm_sharp_vacuity_calibration M hbdd hD_pos
  have hzero := sharp_vacuity_zero_thresholds M hbdd
  refine ⟨fun {Λ h N} hΛ hN hh ↦ ⟨hzero.1 hΛ hN hh, ?_⟩, hzero.2.1, hzero.2.2⟩
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ hEnt₀ hEnt₁ t ht
  set D := Metric.diam M.support
  set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
  set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
  set m := M.reference
  have hfin : IsFiniteMeasure m := ⟨by
    have huniv : (Set.univ : Set X) = M.support ∪ M.supportᶜ := (Set.union_compl_self _).symm
    refine lt_of_le_of_lt ?_ (M.finite_bounded M.support hbdd)
    calc m Set.univ = M.reference (M.support ∪ M.supportᶜ) := by rw [← huniv]
      _ ≤ M.reference M.support + M.reference M.supportᶜ := measure_union_le _ _
      _ = M.reference M.support := by rw [M.measure_compl_support, add_zero]⟩
  set η_m : Measure X := ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁
  have hprob_η : IsProbabilityMeasure η_m := by
    refine ⟨?_⟩
    simp only [η_m, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
  have hac_η : η_m ≪ m :=
    (hac₀.smul_left (ENNReal.ofReal (1 - t))).add_left (hac₁.smul_left (ENNReal.ofReal t))
  have hae_η : ∀ᵐ x ∂η_m, x ∈ M.support := mem_ae_iff.mpr (hac_η M.measure_compl_support)
  have hsupp_η : η_m.support ⊆ M.support :=
    Measure.support_subset_of_isClosed M.isClosed_support hae_η
  let η : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk η_m.toProbabilityMeasure
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hbdd (by simpa using hae_η))
  have hη_coe : ((η : ProbabilityMeasure X) : Measure X) = η_m := by simp [η]
  have hbη : Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support :=
    hbdd.subset (hη_coe ▸ hsupp_η)
  have hd01 : dist μ₀ μ₁ ≤ D := by
    have hq : TauCeti.IsCoupling (ν₀.prod ν₁) ν₀ ν₁ := TauCeti.isCoupling_prod ν₀ ν₁
    have : IsProbabilityMeasure (ν₀.prod ν₁) := hq.isProbabilityMeasure
    have hae0 : ∀ᵐ z ∂(ν₀.prod ν₁), z.1 ∈ M.support :=
      hq.measurePreserving_fst.quasiMeasurePreserving.ae
        (mem_ae_iff.mpr (hac₀ M.measure_compl_support))
    have hae1 : ∀ᵐ z ∂(ν₀.prod ν₁), z.2 ∈ M.support :=
      hq.measurePreserving_snd.quasiMeasurePreserving.ae
        (mem_ae_iff.mpr (hac₁ M.measure_compl_support))
    have hed : TauCeti.wassersteinEDist 2 ν₀ ν₁ ≤ ENNReal.ofReal D := by
      calc TauCeti.wassersteinEDist 2 ν₀ ν₁
          ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 (ν₀.prod ν₁) :=
            TauCeti.wassersteinEDist_le hq 2
        _ ≤ ENNReal.ofReal D • (ν₀.prod ν₁) Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ := by
            refine eLpNorm_le_of_ae_eNorm_bound measurable_edist.aestronglyMeasurable ?_
            filter_upwards [hae0, hae1] with z hz₀ hz₁
            rw [eNorm_eq_self, edist_dist]
            exact ENNReal.ofReal_le_ofReal (Metric.dist_le_diam_of_mem hbdd hz₀ hz₁)
        _ = ENNReal.ofReal D := by simp
    rw [TauCeti.WassersteinSpace.dist_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
      (ENNReal.toReal_ofReal Metric.diam_nonneg)
  have hab : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
  have hmix_couple : dist μ₀ η ^ 2 ≤ t * dist μ₀ μ₁ ^ 2 ∧
      dist η μ₁ ^ 2 ≤ (1 - t) * dist μ₀ μ₁ ^ 2 := by
    constructor
    · have hmix :=
        TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := 2) measurable_edist hab ν₀ ν₀ ν₁
      simp only [ENNReal.toReal_ofNat, TauCeti.wassersteinEDist_self,
        ENNReal.zero_rpow_of_pos two_pos, mul_zero, zero_add] at hmix
      have hW_fin : TauCeti.wassersteinEDist 2 ν₀ ν₁ ≠ ∞ :=
        TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
      have hrhs_fin : ENNReal.ofReal t * TauCeti.wassersteinEDist 2 ν₀ ν₁ ^ (2 : ℝ) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two hW_fin)
      have hreal := ENNReal.toReal_mono hrhs_fin hmix
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1, ← ENNReal.toReal_rpow,
        ← ENNReal.toReal_rpow, Real.rpow_two, Real.rpow_two] at hreal
      simpa only [TauCeti.WassersteinSpace.dist_def, hη_coe, η_m] using hreal
    · have hab' : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by rw [add_comm]; exact hab
      have hmix :=
        TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := 2) measurable_edist hab' ν₁ ν₁ ν₀
      simp only [ENNReal.toReal_ofNat, TauCeti.wassersteinEDist_self,
        ENNReal.zero_rpow_of_pos two_pos, mul_zero, zero_add] at hmix
      have hW_fin : TauCeti.wassersteinEDist 2 ν₁ ν₀ ≠ ∞ :=
        TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₁ μ₀
      have hrhs_fin : ENNReal.ofReal (1 - t) * TauCeti.wassersteinEDist 2 ν₁ ν₀ ^ (2 : ℝ) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two hW_fin)
      have hreal := ENNReal.toReal_mono hrhs_fin hmix
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),
        ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, Real.rpow_two, Real.rpow_two] at hreal
      have hη_swap : ((η : ProbabilityMeasure X) : Measure X) =
          ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₀ := by
        rw [hη_coe, add_comm]
      have hreal' : dist μ₁ η ^ 2 ≤ (1 - t) * dist μ₁ μ₀ ^ 2 := by
        simpa only [TauCeti.WassersteinSpace.dist_def, hη_swap] using hreal
      rwa [dist_comm μ₁ η, dist_comm μ₁ μ₀] at hreal'
  set W := dist μ₀ μ₁
  have hW_nn : 0 ≤ W := dist_nonneg
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hleft_le : dist μ₀ η ≤ t * Λ * W + h := by
    have hd_sqrt : dist μ₀ η ≤ Real.sqrt t * W := by
      have hsq : (Real.sqrt t * W) ^ 2 = t * W ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.1]
      nlinarith [dist_nonneg (x := μ₀) (y := η), mul_nonneg (Real.sqrt_nonneg t) hW_nn,
        hmix_couple.1]
    have hdiff : (Real.sqrt t - Λ * t) * W ≤ W / (4 * Λ) := by
      have h1 := mul_le_mul_of_nonneg_right (v3_sqrt_sub_lambda_mul_le hΛ ht.1) hW_nn
      linarith [show 1 / (4 * Λ) * W = W / (4 * Λ) by ring]
    have hWD : W / (4 * Λ) ≤ D / (4 * Λ) := div_le_div_of_nonneg_right hd01 (by positivity)
    linarith
  have hright_le : dist η μ₁ ≤ (1 - t) * Λ * W + h := by
    have hd_sqrt : dist η μ₁ ≤ Real.sqrt (1 - t) * W := by
      have hsq : (Real.sqrt (1 - t) * W) ^ 2 = (1 - t) * W ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht.2)]
      nlinarith [dist_nonneg (x := η) (y := μ₁),
        mul_nonneg (Real.sqrt_nonneg (1 - t)) hW_nn, hmix_couple.2]
    have hdiff : (Real.sqrt (1 - t) - Λ * (1 - t)) * W ≤ W / (4 * Λ) := by
      have h1 := mul_le_mul_of_nonneg_right
        (v3_sqrt_sub_lambda_mul_le hΛ (sub_nonneg.mpr ht.2)) hW_nn
      linarith [show 1 / (4 * Λ) * W = W / (4 * Λ) by ring]
    have hWD : W / (4 * Λ) ≤ D / (4 * Λ) := div_le_div_of_nonneg_right hd01 (by positivity)
    linarith
  refine ⟨η, hη_coe ▸ hac_η, hbη, ⟨hleft_le, hright_le⟩, ?_⟩
  simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero]
  have hint₀ : Integrable (fun x ↦ (ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal) m :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac₀).mpr
      ⟨hEnt₀, TauCeti.boltzmannEntropy_ne_bot⟩
  have hint₁ : Integrable (fun x ↦ (ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal) m :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac₁).mpr
      ⟨hEnt₁, TauCeti.boltzmannEntropy_ne_bot⟩
  let f_nn : X → ℝ≥0 := fun x ↦
    (1 - t).toNNReal * (ν₀.rnDeriv m x).toNNReal + t.toNNReal * (ν₁.rnDeriv m x).toNNReal
  have hf_meas : Measurable f_nn := by
    have h0 : Measurable fun x ↦ (ν₀.rnDeriv m x).toNNReal :=
      (Measure.measurable_rnDeriv ν₀ m).ennreal_toNNReal
    have h1 : Measurable fun x ↦ (ν₁.rnDeriv m x).toNNReal :=
      (Measure.measurable_rnDeriv ν₁ m).ennreal_toNNReal
    fun_prop
  have hf_coe (x : X) : (f_nn x : ℝ) =
      (1 - t) * (ν₀.rnDeriv m x).toReal + t * (ν₁.rnDeriv m x).toReal := by
    simp only [f_nn, NNReal.coe_add, NNReal.coe_mul,
      Real.coe_toNNReal _ (sub_nonneg.mpr ht.2), Real.coe_toNNReal _ ht.1,
      ENNReal.coe_toNNReal_eq_toReal]
  have hsmul (c : ℝ≥0∞) (ν : Measure X) (hac : ν ≪ m) [IsFiniteMeasure ν] :
      c • ν = m.withDensity (fun x ↦ c * ν.rnDeriv m x) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν m hac]
    ext s hs
    rw [smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
      ← lintegral_const_mul c (Measure.measurable_rnDeriv ν m)]
  have hmix_eq : ((η : ProbabilityMeasure X) : Measure X) =
      m.withDensity (fun x ↦ (f_nn x : ℝ≥0∞)) := by
    have hm0 : Measurable (fun x ↦ ENNReal.ofReal (1 - t) * ν₀.rnDeriv m x) :=
      measurable_const.mul (Measure.measurable_rnDeriv ν₀ m)
    rw [hη_coe]
    dsimp only [η_m]
    rw [hsmul (ENNReal.ofReal (1 - t)) ν₀ hac₀, hsmul (ENNReal.ofReal t) ν₁ hac₁,
      ← withDensity_add_left hm0]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top ν₀ m, Measure.rnDeriv_lt_top ν₁ m] with x hx₀ hx₁
    simp only [f_nn, Pi.add_apply, ENNReal.coe_add, ENNReal.coe_mul,
      ENNReal.coe_toNNReal hx₀.ne, ENNReal.coe_toNNReal hx₁.ne, ENNReal.ofReal]
  have hpoint (x : X) : (f_nn x : ℝ) * Real.log (f_nn x : ℝ) ≤
      (1 - t) * ((ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal) +
        t * ((ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal) := by
    rw [hf_coe x]
    simpa only [smul_eq_mul] using
      Real.convexOn_mul_log.2 (mem_Ici.mpr ENNReal.toReal_nonneg)
        (mem_Ici.mpr ENNReal.toReal_nonneg) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hdom_int : Integrable (fun x ↦
      (1 - t) * ((ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal) +
        t * ((ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal)) m :=
    (hint₀.const_mul (1 - t)).add (hint₁.const_mul t)
  have hflog_meas : Measurable fun x ↦ (f_nn x : ℝ) * Real.log (f_nn x : ℝ) :=
    (NNReal.continuous_coe.measurable.comp hf_meas).mul
      (Real.measurable_log.comp (NNReal.continuous_coe.measurable.comp hf_meas))
  have hflog_int : Integrable (fun x ↦ (f_nn x : ℝ) * Real.log (f_nn x : ℝ)) m := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hdom_int.norm)
      hflog_meas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
    have hle := hpoint x
    have hge := real_mul_log_ge_neg_one (NNReal.coe_nonneg (f_nn x))
    have hnn := abs_nonneg
      ((1 - t) * ((ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal) +
        t * ((ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal))
    have hle_norm := le_abs_self
      ((1 - t) * ((ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal) +
        t * ((ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal))
    constructor <;> linarith
  rw [hmix_eq, TauCeti.boltzmannEntropy_withDensity hf_meas.aemeasurable,
    TauCeti.potentialEnergy_of_integrable hflog_int,
    TauCeti.boltzmannEntropy_of_integrable hac₀ hint₀,
    TauCeti.boltzmannEntropy_of_integrable hac₁ hint₁]
  norm_cast
  calc ∫ x, (f_nn x : ℝ) * Real.log (f_nn x : ℝ) ∂m
      ≤ ∫ x, ((1 - t) * ((ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal) +
          t * ((ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal)) ∂m :=
        integral_mono hflog_int hdom_int hpoint
    _ = (1 - t) * ∫ x, (ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal ∂m +
          t * ∫ x, (ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal ∂m := by
        rw [integral_add (hint₀.const_mul _) (hint₁.const_mul _),
          integral_const_mul, integral_const_mul]

/-- Paper 2 Lemma 3: explicit radial bi-Lipschitz boundary-to-sphere equivalence. -/
abbrev mainRadialBiLipschitz := @lem_radial_bilipschitz

/-- Paper 2 Theorem 4 (Cauchy planar-slice boundary diameter bound `D_∂P ≤ π R_out`). -/
abbrev mainPlanarSliceDiameter := @lem_cauchy_planar_slice_diam

/-- Paper 2 Theorem 5 (`thm:boundary-alexandrov-cd`, Buyalo `CBB(0)`, non-branching, `CD`/`RCD`). -/
abbrev mainBoundaryAlexandrovCD := @thm_boundary_alexandrov_cd_2026

/-- Paper 2 Theorem 6 (`thm:BS-B-positive-consequences`, five quantitative consequences). -/
abbrev mainLambdaPosConsequences := @thm_BS_B_positive_consequences_lambda

/-- Paper 2 Theorem 7 (`thm:weak-lambda-bonnet-myers`, arbitrary metric-measure Bonnet–Myers). -/
abbrev mainWeakLambdaBonnetMyers := @thm_weak_lambda_bonnet_myers

/-- Paper 2 Theorem 7 finite `arcsin` sharpening (`thm_weak_lambda_bonnet_myers_finite_arcsin`). -/
abbrev mainFiniteArcsinBonnetMyers := @thm_weak_lambda_bonnet_myers_finite_arcsin

/-- Paper 2 Remark 2 (`rem:locally-finite-bm-counterexample`, infinite-mass counterexample). -/
abbrev mainLocallyFiniteBMCounterexample := @rem_locally_finite_bm_counterexample

/-- Paper 2 Theorem 8 (`thm:logarithmic-bonnet-myers`, `O(√log(1/m_min))` bound & crossover). -/
abbrev mainLogarithmicBonnetMyers := @thm_logarithmic_bonnet_myers

/-- Paper 2 Proposition 9 (`thm:spindle-bonnet-myers-sharpness`, sharp `arcsin(m_min)` spindle). -/
abbrev mainSpindleBonnetMyersSharpness := @thm_spindle_bonnet_myers_sharpness

/-- Paper 2 Theorem 10 (`thm:sharp-vacuity-calibration`, spurious thresholds). -/
abbrev mainSpuriousThresholds := @prop_spurious_thresholds

/-- Paper 2 Proposition 11 (`prop:bounded-ratio-calibration`, unit-ratio `ρ_vol = 1` brooms). -/
abbrev mainBoundedRatioCalibration := @prop_bounded_ratio_calibration

/-- Paper 2 Proposition 12 (`prop:canonical-I1-witness`, exact `P_can(I_1)` witness). -/
abbrev mainCanonicalI1Witness := @prop_canonical_I1_witness

/-- Paper 2 Proposition 13 (`prop:canonical-I2-I3-interval`, Banach–Krawczyk `P_can(I_2), I_3`). -/
abbrev mainCanonicalI2I3Interval := @prop_canonical_I2_I3_interval

/-- Paper 2 Theorem 14 (`prop:pos-roughBS-3polyhedra`, canonical midsphere rough curvature). -/
abbrev mainPosRoughBS3Polyhedra := @prop_pos_roughBS_3polyhedra_v7

/-- Paper 2 Corollary 14 (`cor:pos-roughBS-consequences`, midsphere consequences + arcsin). -/
abbrev mainPosRoughBSConsequences2026 := @cor_pos_roughBS_consequences_2026

/-- Paper 2 Lemma 15 (`lem:jung-voronoi-radius`, intrinsic Voronoi radius vs facet circumradius). -/
abbrev mainVoronoiRadiusFacet := @lem_jung_voronoi_radius

/-- Paper 2 Lemma 16 (`lem:spherical-jung-voronoi-radius`, spherical Jung bound). -/
abbrev mainSphericalJungVoronoi := @lem_spherical_jung_voronoi_radius

/-- Paper 2 Theorem 17 (`thm:calibrated-rough-curvature`, calibrated `K = 0` & `K_S > 0`). -/
abbrev mainCalibratedRoughCurvature := @thm_calibrated_rough_curvature_v7

/-- Paper 2 Corollary 18 (`cor:combinatorial-nonvacuity`, combinatorial non-spuriousness). -/
abbrev mainCombinatorialNonspurious := @cor_combinatorial_nonvacuity

/-- Paper 2 Remark 3 (`rem:pushforward-vs-rough-cd`, direct `2 R_S` pushforward comparison). -/
abbrev mainPushforwardVsRoughCD := @rem_pushforward_vs_rough_cd

/-- Paper 2 Theorem 19 (`thm:graph-positive-rough-cd`, positive rough curvature on `G(P)`). -/
abbrev mainGraphPositiveRoughCD2026 := @thm_graph_positive_rough_cd_2026

/-- Paper 2 Corollary 20 (`cor:spherical-and-graph-consequences`,
spherical & graph consequences). -/
abbrev mainSphericalAndGraphConsequences2026 := @cor_spherical_and_graph_consequences_2026

/-- Paper 2 Theorem 21(1) (`thm:gnomonic-hemisphere-boundary-cd`, inradius-free Alexandrov CD). -/
abbrev mainGnomonicBoundaryCD := @thm_gnomonic_hemisphere_boundary_cd

/-- Paper 2 Theorem 21(2)–(3) (`thm:gnomonic-hemisphere-rough-cd`,
inradius-free `G(P)` rough CD). -/
abbrev mainGnomonicHemisphereRoughCD := @thm_gnomonic_hemisphere_rough_cd

/-- Paper 2 Remark 4 (`rem:transfer-bonnet-myers-nogo`,
transfer Bonnet–Myers no-go & support ODE). -/
abbrev mainTransferBonnetMyersNoGo := @rem_transfer_bonnet_myers_nogo

/-- Paper 2 Remark 5 (`rem:local-to-global-nogo`, local-to-global & `Λ h < 1` phase transition). -/
abbrev mainLocalToGlobalNoGo := @rem_local_to_global_nogo

/-- Paper 2 Lemma 22 (`lem:geodesic-icosahedron-acuteness`, `cos θ > 1/12` on `I_k`). -/
abbrev mainGeodesicIcosahedronAcuteness := @lem_geodesic_icosahedron_acuteness

/-- Paper 2 Lemma 23 (`lem:geodesic-octahedron-acuteness`, acuteness on `O_k`). -/
abbrev mainGeodesicOctahedronAcuteness := @lem_geodesic_octahedron_acuteness

/-- Paper 2 Remark 6 (`rem:octahedron-subdivision-degeneration`, `O_k` corner angle → `90°`). -/
abbrev mainOctahedronSubdivisionDegeneration2026 := @rem_octahedron_subdivision_degeneration

namespace PositiveRoughRicci2026

/-- Alias of `rem_octahedron_subdivision_degeneration` scoped under `PositiveRoughRicci2026`. -/
abbrev mainOctahedronSubdivisionDegeneration := @rem_octahedron_subdivision_degeneration

end PositiveRoughRicci2026

/-- Paper 2 Proposition 24 (`prop:asymptotic-vanishing`, `ε_n → 0` and `I_k` vanishing). -/
abbrev mainAsymptoticVanishing := @prop_asymptotic_vanishing

/-- Paper 2 Proposition 25 (`prop:dimension-optimality-nets`, lower bound `N ≥ d - 1`). -/
abbrev mainDimensionOptimalityNets := @prop_dimension_optimality_nets

/-- Paper 2 Theorem 26 (`thm:I32-dimension-optimality-witness`, unconditional `I_32` refutation). -/
abbrev mainI32DimensionOptimalityWitness := @thm_I32_dimension_optimality_witness

end RoughRicciPolytopes

end
