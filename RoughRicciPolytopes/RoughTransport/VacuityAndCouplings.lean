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

public import RoughRicciPolytopes.RoughTransport.DiscretizationStability
public import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Scale Vacuity Threshold, Optimal-Coupling Equivalence, and Sharp $\mathbb{D}$-Discretization

This module implements Milestone `M1` of `RoughRicciAlexPolyGraph-2026.tex` (§2.1–§2.2):

1. **Optimal-Coupling Rough Curvature-Dimension (`RoughCDOpt`, `RoughCDsOpt`)**: matching
   `def:h-CD-KN` with `TauCeti.IsOptimalCoupling`, together with one-way implications
   `RoughCDOpt.toRoughCD` / `RoughCDsOpt.toRoughCDs`, monotonicity in `h`, bounded-diameter
   weak-to-strong transfer, and the exact $K = 0$ equivalences `roughCDOpt_iff_roughCD_of_zero`
   and `roughCDsOpt_iff_roughCDs_of_zero`.
2. **Sharp Standard-Discretization Sturm $\mathbb{D}$-Bound (`sturmEDist_standardDiscretization_le`,
   `sturmDist_standardDiscretization_le`)**: $\mathbb{D}((M_h, d, m_h), (M, d, m)) \le R$ for
   normalized reference spaces (`IsProbabilityMeasure M.reference`).
3. **Dimensionless Scale Ratio & Non-Vacuity (`roughScaleRatio`, `IsNonVacuousRoughScale`)**.
4. **Proposition 2.1 (`prop_vacuity_threshold`, `prop_vacuity_threshold_opt`)**: whenever
   `Bornology.IsBounded M.support` and `Metric.diam M.support ≤ h`, every $K \ge 0$ and $N \ge 1$
   satisfies `RoughCD`, `RoughCDs`, `RoughCDOpt`, `RoughCDsOpt`, and `RoughCurv`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal BigOperators Function

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem roughScaleRatio_lt_one_iff {h D : ℝ} (hD : 0 < D) :
    h / D < 1 ↔ h < D :=
  div_lt_one hD

-- tier: T0
theorem vacuity_strong_rough_bound {a b d D h t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hd₀ : 0 ≤ d) (hdD : d ≤ D) (hDh : D ≤ h)
    (ha : a ^ 2 ≤ t * d ^ 2) (hb : b ^ 2 ≤ (1 - t) * d ^ 2) :
    (1 - t) * a ^ 2 + t * b ^ 2 ≤ t * (1 - t) * d ^ 2 + h ^ 2 := by
  have ht' : 0 ≤ 1 - t := by linarith
  have h1 : (1 - t) * a ^ 2 ≤ (1 - t) * (t * d ^ 2) := mul_le_mul_of_nonneg_left ha ht'
  have h2 : t * b ^ 2 ≤ t * ((1 - t) * d ^ 2) := mul_le_mul_of_nonneg_left hb ht₀
  have htd : t * (1 - t) ≤ 1 := by nlinarith
  have hd_le_h : d ≤ h := hdD.trans hDh
  have hsq : d ^ 2 ≤ h ^ 2 := by nlinarith
  nlinarith [sq_nonneg d]

-- tier: T0
theorem vacuity_weak_rough_bound {a d D h s : ℝ}
    (hd₀ : 0 ≤ d) (hs₀ : 0 ≤ s) (hDh : D ≤ h) (haD : a ≤ D) :
    a ≤ s * d + h := by
  have hsd : 0 ≤ s * d := mul_nonneg hs₀ hd₀
  linarith

-- tier: T0
theorem vacuity_roughTheta_eq_zero {K h d : ℝ} (hK : 0 ≤ K) (hdh : d ≤ h) :
    roughTheta K h d = 0 := by
  rw [roughTheta_of_nonneg hK]
  exact max_eq_right (by linarith)

/-! ### 2. Dimensionless Scale Ratio and Non-Vacuity Threshold -/

/-- Dimensionless roughness scale ratio $\kappa(h) := h / D$. -/
def roughScaleRatio (h D : ℝ) : ℝ :=
  h / D

/-- Non-vacuity condition for rough curvature bounds with $K \ge 0$: positive support diameter
$D > 0$ and roughness scale strictly below diameter ($h < D$, equivalently $\kappa(h) < 1$). -/
def IsNonVacuousRoughScale (h D : ℝ) : Prop :=
  0 < D ∧ h < D

theorem isNonVacuousRoughScale_iff_ratio_lt_one {h D : ℝ} (hD : 0 < D) :
    IsNonVacuousRoughScale h D ↔ roughScaleRatio h D < 1 := by
  unfold IsNonVacuousRoughScale roughScaleRatio
  rw [and_iff_right hD]
  exact (roughScaleRatio_lt_one_iff hD).symm

/-! ### 3. Optimal-Coupling Rough Curvature-Dimension (`RoughCDOpt`, `RoughCDsOpt`) -/

section OptimalCouplingRoughCD

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- Weak rough curvature-dimension condition $h\text{-}\mathsf{CD}(K, N)$ quantifying over
quadratically optimal couplings $q \in \Pi_{\mathrm{opt}}(\nu_0, \nu_1)$ (`def:h-CD-KN`). -/
def RoughCDOpt (M : TauCeti.MetricMeasureSpace X) (h K N : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    ∃ q : Measure (X × X),
      TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ (2 : ℝ)) q
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 X,
          ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
          Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
          IsRoughIntermediate h μ₀ μ₁ t η ∧
          ∀ N' ≥ N,
            TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
              -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
                  ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1
                    ^ (-N'⁻¹) +
                TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
                  ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2
                    ^ (-N'⁻¹))
                  ∂q : ℝ≥0∞) : EReal)

/-- Strong rough curvature-dimension condition $h\text{-}\mathsf{CD}^s(K, N)$ quantifying over
quadratically optimal couplings $q \in \Pi_{\mathrm{opt}}(\nu_0, \nu_1)$ (`def:h-CD-KN`). -/
def RoughCDsOpt (M : TauCeti.MetricMeasureSpace X) (h K N : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    ∃ q : Measure (X × X),
      TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ (2 : ℝ)) q
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 X,
          ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
          Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
          IsStrongRoughIntermediate h μ₀ μ₁ t η ∧
          ∀ N' ≥ N,
            TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
              -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
                  ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1
                    ^ (-N'⁻¹) +
                TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
                  ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2
                    ^ (-N'⁻¹))
                  ∂q : ℝ≥0∞) : EReal)

/-- Every optimal-coupling weak `RoughCDOpt` witness yields a general-coupling `RoughCD` witness. -/
theorem RoughCDOpt.toRoughCD {M : TauCeti.MetricMeasureSpace X} {h K N : ℝ}
    (hCD : RoughCDOpt M h K N) : RoughCD M h K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  exact ⟨q, hq.toIsCoupling, hall⟩

/-- Every optimal-coupling strong `RoughCDsOpt` witness yields a general-coupling `RoughCDs`
witness. -/
theorem RoughCDsOpt.toRoughCDs {M : TauCeti.MetricMeasureSpace X} {h K N : ℝ}
    (hCDs : RoughCDsOpt M h K N) : RoughCDs M h K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, hall⟩ := hCDs hac₀ hac₁ hb₀ hb₁
  exact ⟨q, hq.toIsCoupling, hall⟩

/-- Monotonicity of `RoughCDOpt` in the roughness parameter `0 ≤ h₁ ≤ h₂` (`1 ≤ N`). -/
theorem RoughCDOpt.mono_h {M : TauCeti.MetricMeasureSpace X} {h₁ h₂ K N : ℝ}
    (hN : 1 ≤ N) (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂) (hCD : RoughCDOpt M h₁ K N) :
    RoughCDOpt M h₂ K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq, fun t ht ↦ ?_⟩
  obtain ⟨η, hacη, hbη, hrough, hS⟩ := hall t ht
  refine ⟨η, hacη, hbη, hrough.mono hh, fun N' hN' ↦ (hS N' hN').trans ?_⟩
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hN1 : 1 ≤ N' := hN.trans hN'
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine lintegral_mono fun z ↦ add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_left ?_ _)
  · rcases le_or_gt 0 K with hK | hK
    · exact distortionTau_mono_theta hK hN1 ht'
        (roughTheta_nonneg (hh₁.trans hh) dist_nonneg) (roughTheta_anti_h_of_nonneg hK hh)
    · exact distortionTau_anti_theta_of_nonpos hK.le hN1 ht'
        (roughTheta_nonneg hh₁ dist_nonneg) (roughTheta_mono_h_of_neg hK hh)
  · rcases le_or_gt 0 K with hK | hK
    · exact distortionTau_mono_theta hK hN1 ht
        (roughTheta_nonneg (hh₁.trans hh) dist_nonneg) (roughTheta_anti_h_of_nonneg hK hh)
    · exact distortionTau_anti_theta_of_nonpos hK.le hN1 ht
        (roughTheta_nonneg hh₁ dist_nonneg) (roughTheta_mono_h_of_neg hK hh)

/-- Monotonicity of `RoughCDsOpt` in the roughness parameter `0 ≤ h₁ ≤ h₂` (`1 ≤ N`). -/
theorem RoughCDsOpt.mono_h {M : TauCeti.MetricMeasureSpace X} {h₁ h₂ K N : ℝ}
    (hN : 1 ≤ N) (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂) (hCDs : RoughCDsOpt M h₁ K N) :
    RoughCDsOpt M h₂ K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, hall⟩ := hCDs hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq, fun t ht ↦ ?_⟩
  obtain ⟨η, hacη, hbη, hstrong, hS⟩ := hall t ht
  refine ⟨η, hacη, hbη, hstrong.mono hh₁ hh, fun N' hN' ↦ (hS N' hN').trans ?_⟩
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hN1 : 1 ≤ N' := hN.trans hN'
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine lintegral_mono fun z ↦ add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_left ?_ _)
  · rcases le_or_gt 0 K with hK | hK
    · exact distortionTau_mono_theta hK hN1 ht'
        (roughTheta_nonneg (hh₁.trans hh) dist_nonneg) (roughTheta_anti_h_of_nonneg hK hh)
    · exact distortionTau_anti_theta_of_nonpos hK.le hN1 ht'
        (roughTheta_nonneg hh₁ dist_nonneg) (roughTheta_mono_h_of_neg hK hh)
  · rcases le_or_gt 0 K with hK | hK
    · exact distortionTau_mono_theta hK hN1 ht
        (roughTheta_nonneg (hh₁.trans hh) dist_nonneg) (roughTheta_anti_h_of_nonneg hK hh)
    · exact distortionTau_anti_theta_of_nonpos hK.le hN1 ht
        (roughTheta_nonneg hh₁ dist_nonneg) (roughTheta_mono_h_of_neg hK hh)

omit [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- At $K = 0$, the distorted Rényi integral depends only on the marginals `ν₀, ν₁` and is
identical for every coupling `q ∈ Π(ν₀, ν₁)`. -/
theorem lintegral_distortionTau_zero_eq {m ν₀ ν₁ : Measure X} {q : Measure (X × X)}
    (hq : TauCeti.IsCoupling q ν₀ ν₁) (h N' t : ℝ) :
    ∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (roughTheta 0 h (dist z.1 z.2)) *
        ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
      TauCeti.distortionTau 0 N' t (roughTheta 0 h (dist z.1 z.2)) *
        ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q =
      ENNReal.ofReal (1 - t) * ∫⁻ x, ν₀.rnDeriv m x ^ (-N'⁻¹) ∂ν₀ +
        ENNReal.ofReal t * ∫⁻ x, ν₁.rnDeriv m x ^ (-N'⁻¹) ∂ν₁ := by
  simp_rw [TauCeti.distortionTau_zero_left]
  have hf₀ : Measurable fun x : X ↦ ν₀.rnDeriv m x ^ (-N'⁻¹) :=
    (Measure.measurable_rnDeriv ν₀ m).pow_const _
  have hf₁ : Measurable fun x : X ↦ ν₁.rnDeriv m x ^ (-N'⁻¹) :=
    (Measure.measurable_rnDeriv ν₁ m).pow_const _
  have hg₀ : Measurable fun z : X × X ↦
      ENNReal.ofReal (1 - t) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) :=
    measurable_const.mul (hf₀.comp measurable_fst)
  have hg₁ : Measurable fun z : X × X ↦ ν₀.rnDeriv m z.1 ^ (-N'⁻¹) :=
    hf₀.comp measurable_fst
  have hg₂ : Measurable fun z : X × X ↦ ν₁.rnDeriv m z.2 ^ (-N'⁻¹) :=
    hf₁.comp measurable_snd
  rw [lintegral_add_left hg₀, lintegral_const_mul _ hg₁, lintegral_const_mul _ hg₂,
    hq.lintegral_comp_fst hf₀.aemeasurable, hq.lintegral_comp_snd hf₁.aemeasurable]

/-- **Exact $K = 0$ Coupling Equivalence (Weak)**: on every complete separable metric-measure
space, `RoughCDOpt M h 0 N` and `RoughCD M h 0 N` are logically equivalent. -/
theorem roughCDOpt_iff_roughCD_of_zero (M : TauCeti.MetricMeasureSpace X) (h N : ℝ) :
    RoughCDOpt M h 0 N ↔ RoughCD M h 0 N := by
  refine ⟨RoughCDOpt.toRoughCD, fun hCD μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ ↦ ?_⟩
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  obtain ⟨q_opt, hq_opt⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
    ((μ₀ : ProbabilityMeasure X) : Measure X)
    ((μ₁ : ProbabilityMeasure X) : Measure X) (2 : ℝ)
  refine ⟨q_opt, hq_opt, fun t ht ↦ ?_⟩
  obtain ⟨η, hacη, hbη, hrough, hS⟩ := hall t ht
  refine ⟨η, hacη, hbη, hrough, fun N' hN' ↦ ?_⟩
  have heq :
      ∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (roughTheta 0 h (dist z.1 z.2)) *
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (roughTheta 0 h (dist z.1 z.2)) *
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹))
        ∂q_opt =
      ∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (roughTheta 0 h (dist z.1 z.2)) *
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (roughTheta 0 h (dist z.1 z.2)) *
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹))
        ∂q := by
    rw [lintegral_distortionTau_zero_eq hq_opt.toIsCoupling,
      lintegral_distortionTau_zero_eq hq]
  rw [heq]
  exact hS N' hN'

/-- **Exact $K = 0$ Coupling Equivalence (Strong)**: on every complete separable metric-measure
space, `RoughCDsOpt M h 0 N` and `RoughCDs M h 0 N` are logically equivalent. -/
theorem roughCDsOpt_iff_roughCDs_of_zero (M : TauCeti.MetricMeasureSpace X) (h N : ℝ) :
    RoughCDsOpt M h 0 N ↔ RoughCDs M h 0 N := by
  refine ⟨RoughCDsOpt.toRoughCDs, fun hCDs μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ ↦ ?_⟩
  obtain ⟨q, hq, hall⟩ := hCDs hac₀ hac₁ hb₀ hb₁
  obtain ⟨q_opt, hq_opt⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
    ((μ₀ : ProbabilityMeasure X) : Measure X)
    ((μ₁ : ProbabilityMeasure X) : Measure X) (2 : ℝ)
  refine ⟨q_opt, hq_opt, fun t ht ↦ ?_⟩
  obtain ⟨η, hacη, hbη, hstrong, hS⟩ := hall t ht
  refine ⟨η, hacη, hbη, hstrong, fun N' hN' ↦ ?_⟩
  have heq :
      ∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (roughTheta 0 h (dist z.1 z.2)) *
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (roughTheta 0 h (dist z.1 z.2)) *
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹))
        ∂q_opt =
      ∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (roughTheta 0 h (dist z.1 z.2)) *
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (roughTheta 0 h (dist z.1 z.2)) *
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹))
        ∂q := by
    rw [lintegral_distortionTau_zero_eq hq_opt.toIsCoupling,
      lintegral_distortionTau_zero_eq hq]
  rw [heq]
  exact hS N' hN'

/-- Bounded-diameter weak-to-strong bridge for `RoughCDOpt → RoughCDsOpt` at `K = 0`. -/
theorem roughCDsOpt_of_roughCDOpt_of_diam_le_zero [BoundedSpace X]
    {M : TauCeti.MetricMeasureSpace X} {D h₀ N : ℝ}
    (hD : 0 ≤ D) (hh₀ : 0 ≤ h₀) (hN : 1 ≤ N)
    (hdiam : Metric.diam (Set.univ : Set X) ≤ D)
    (hCD : RoughCDOpt M h₀ 0 N) :
    RoughCDsOpt M (Real.sqrt (2 * D * h₀)) 0 N :=
  (roughCDsOpt_iff_roughCDs_of_zero M _ N).mpr
    (roughCDs_of_roughCD_of_diam_le hD hh₀ le_rfl hN hdiam hCD.toRoughCD)

end OptimalCouplingRoughCD

/-! ### 4. Sharp Standard-Discretization Sturm $\mathbb{D}$-Bound ($\mathbb{D} \le R$) -/

section SharpSturmDiscretization

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- Sharp extended-real Sturm $\mathbb{D}$-distance bound between a Voronoi standard discretization
and the continuum probability space: $\mathbb{D}((M_h, d, m_h), (M, d, m)) \le R$. -/
theorem sturmEDist_standardDiscretization_le
    {M : TauCeti.MetricMeasureSpace X} [IsProbabilityMeasure M.reference]
    (D : VoronoiDiscretization M) :
    TauCeti.sturmEDist 2 D.discreteMeasure M.reference ≤ ENNReal.ofReal D.radius := by
  rw [TauCeti.sturmEDist_comm]
  exact sturmEDist_voronoiDiscretization_le D

/-- Sharp real-valued Sturm $\mathbb{D}$-distance bound for any Voronoi standard discretization of
a probability metric-measure space: $\mathbb{D}((M_h, d, m_h), (M, d, m)) \le R$. -/
theorem sturmDist_standardDiscretization_le
    {M : TauCeti.MetricMeasureSpace X} [IsProbabilityMeasure M.reference]
    (D : VoronoiDiscretization M) :
    (TauCeti.sturmEDist 2 D.discreteMeasure M.reference).toReal ≤ D.radius :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (sturmEDist_standardDiscretization_le D)).trans_eq
    (ENNReal.toReal_ofReal D.radius_nonneg)

/-- General sharp Sturm $\mathbb{D}$-bound for any standard finite Borel partition discretization
$\{A_y\}_{y \in Y}$ of a probability space $(X, d, m)$ with isometrically embedded centers
$\iota : Y \to X$ satisfying $d(\iota(y), x) \le R$ on $A_y$. -/
theorem sturmEDist_partitionDiscretization_le {Y : Type*}
    [Fintype Y] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {M : TauCeti.MetricMeasureSpace X} [IsProbabilityMeasure M.reference]
    {ι : Y → X} (hι : Isometry ι)
    {A : Y → Set X} (hAm : ∀ y, MeasurableSet (A y))
    (hAd : Pairwise (Disjoint on A)) (hAu : (⋃ y, A y) = Set.univ)
    {R : ℝ} (hR : ∀ y, ∀ x ∈ A y, dist (ι y) x ≤ R) :
    TauCeti.sturmEDist 2 (∑ y : Y, M.reference (A y) • Measure.dirac y) M.reference ≤
      ENNReal.ofReal R := by
  rw [TauCeti.sturmEDist_comm]
  have hf : TauCeti.IsMetricCoupling (fun x (y : Y) ↦ edist x (ι y)) :=
    TauCeti.IsMetricCoupling.of_isometry isometry_id hι
  set Φ := partProj A hAu
  have hΦ : Measurable Φ := measurable_partProj hAm hAd hAu
  have hmap : M.reference.map Φ = ∑ y : Y, M.reference (A y) • Measure.dirac y :=
    map_partProj_eq_sum_smul_dirac M.reference hAm hAd hAu
  have hπ : TauCeti.IsCoupling (M.reference.map fun x ↦ (x, Φ x))
      M.reference (∑ y : Y, M.reference (A y) • Measure.dirac y) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable aemeasurable_id hΦ.aemeasurable
      Measure.map_id hmap
  calc TauCeti.sturmEDist 2 M.reference (∑ y : Y, M.reference (A y) • Measure.dirac y)
      ≤ eLpNorm (fun z : X × Y ↦ edist z.1 (ι z.2)) 2 (M.reference.map fun x ↦ (x, Φ x)) :=
        TauCeti.sturmEDist_le hf hπ 2
    _ = eLpNorm (fun x : X ↦ edist x (ι (Φ x))) 2 M.reference := by
        rw [eLpNorm_map_measure hf.continuous.aestronglyMeasurable
          (Measurable.prodMk measurable_id' hΦ).aemeasurable]
        rfl
    _ ≤ ENNReal.ofReal R • M.reference Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ := by
        refine eLpNorm_le_of_ae_eNorm_bound
          (hf.continuous.measurable.comp
            (Measurable.prodMk measurable_id' hΦ)).aestronglyMeasurable
          (.of_forall fun x ↦ ?_)
        rw [eNorm_eq_self, edist_comm, edist_dist]
        exact ENNReal.ofReal_le_ofReal (hR (Φ x) x (partProj_mem hAu x))
    _ = ENNReal.ofReal R := by simp

end SharpSturmDiscretization

/-! ### 5. Scale Vacuity Threshold (Proposition 2.1, `prop:vacuity-threshold`) -/

section VacuityThreshold

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

private theorem isFiniteMeasure_of_isBounded_support (M : TauCeti.MetricMeasureSpace X)
    (hbdd : Bornology.IsBounded M.support) : IsFiniteMeasure M.reference := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set X) = M.support ∪ M.supportᶜ := (Set.union_compl_self _).symm
  calc M.reference Set.univ
      ≤ M.reference M.support + M.reference M.supportᶜ := by
        rw [huniv]
        exact measure_union_le _ _
    _ = M.reference M.support := by rw [M.measure_compl_support, add_zero]
    _ < ∞ := M.finite_bounded M.support hbdd

private theorem ae_mem_support_of_ac {M : TauCeti.MetricMeasureSpace X} {ν : Measure X}
    (hac : ν ≪ M.reference) : ∀ᵐ x ∂ν, x ∈ M.support :=
  mem_ae_iff.mpr (hac M.measure_compl_support)

private theorem ae_dist_le_diam_support_of_isCoupling {M : TauCeti.MetricMeasureSpace X}
    (hbdd : Bornology.IsBounded M.support) {ν₀ ν₁ : Measure X}
    (hac₀ : ν₀ ≪ M.reference) (hac₁ : ν₁ ≪ M.reference)
    {q : Measure (X × X)} (hq : TauCeti.IsCoupling q ν₀ ν₁) :
    ∀ᵐ z ∂q, dist z.1 z.2 ≤ Metric.diam M.support := by
  have h1 : ∀ᵐ z ∂q, z.1 ∈ M.support :=
    hq.measurePreserving_fst.quasiMeasurePreserving.ae (ae_mem_support_of_ac hac₀)
  have h2 : ∀ᵐ z ∂q, z.2 ∈ M.support :=
    hq.measurePreserving_snd.quasiMeasurePreserving.ae (ae_mem_support_of_ac hac₁)
  filter_upwards [h1, h2] with z hz₁ hz₂
  exact Metric.dist_le_diam_of_mem hbdd hz₁ hz₂

private theorem wassersteinSpace_dist_le_diam_support {M : TauCeti.MetricMeasureSpace X}
    (hbdd : Bornology.IsBounded M.support) {μ₀ μ₁ : TauCeti.WassersteinSpace 2 X}
    (hac₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference)
    (hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference) :
    dist μ₀ μ₁ ≤ Metric.diam M.support := by
  set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
  set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
  have hq : TauCeti.IsCoupling (ν₀.prod ν₁) ν₀ ν₁ := TauCeti.isCoupling_prod ν₀ ν₁
  have : IsProbabilityMeasure (ν₀.prod ν₁) := hq.isProbabilityMeasure
  have hed : TauCeti.wassersteinEDist 2 ν₀ ν₁ ≤ ENNReal.ofReal (Metric.diam M.support) := by
    calc TauCeti.wassersteinEDist 2 ν₀ ν₁
        ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 (ν₀.prod ν₁) :=
          TauCeti.wassersteinEDist_le hq 2
      _ ≤ ENNReal.ofReal (Metric.diam M.support) •
            (ν₀.prod ν₁) Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ := by
          refine eLpNorm_le_of_ae_eNorm_bound measurable_edist.aestronglyMeasurable ?_
          filter_upwards [ae_dist_le_diam_support_of_isCoupling hbdd hac₀ hac₁ hq] with z hz
          rw [eNorm_eq_self, edist_dist]
          exact ENNReal.ofReal_le_ofReal hz
      _ = ENNReal.ofReal (Metric.diam M.support) := by simp
  rw [TauCeti.WassersteinSpace.dist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
    (ENNReal.toReal_ofReal Metric.diam_nonneg)

private theorem perturbedWassersteinPlus_eq_zero_of_diam_support_le
    {M : TauCeti.MetricMeasureSpace X} (hbdd : Bornology.IsBounded M.support)
    {h : ℝ} (hh : Metric.diam M.support ≤ h) {ν₀ ν₁ : Measure X}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hac₀ : ν₀ ≪ M.reference) (hac₁ : ν₁ ≪ M.reference) :
    perturbedWassersteinPlus h ν₀ ν₁ = 0 := by
  have hq : TauCeti.IsCoupling (ν₀.prod ν₁) ν₀ ν₁ := TauCeti.isCoupling_prod ν₀ ν₁
  have hed0 : perturbedWassersteinEDistPlus h ν₀ ν₁ = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    unfold perturbedWassersteinEDistPlus
    refine (iInf₂_le (ν₀.prod ν₁) hq).trans ?_
    have hzero :
        ∫⁻ p, ENNReal.ofReal ((max (dist p.1 p.2 - h) 0) ^ 2) ∂(ν₀.prod ν₁) = 0 := by
      have hae :
          (fun p : X × X ↦ ENNReal.ofReal ((max (dist p.1 p.2 - h) 0) ^ 2))
            =ᵐ[ν₀.prod ν₁] 0 := by
        filter_upwards [ae_dist_le_diam_support_of_isCoupling hbdd hac₀ hac₁ hq] with p hp
        have hsub : dist p.1 p.2 - h ≤ 0 := by linarith
        simp [max_eq_right hsub]
      rw [lintegral_congr_ae hae]
      simp
    rw [hzero, ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [perturbedWassersteinPlus, hed0, ENNReal.toReal_zero]

omit [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem convex_mixture_isProbability {ν₀ ν₁ : Measure X}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]

private theorem dist_sq_mixture_left_le {μ₀ μ₁ η : TauCeti.WassersteinSpace 2 X}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hη : ((η : ProbabilityMeasure X) : Measure X) =
      ENNReal.ofReal (1 - t) • ((μ₀ : ProbabilityMeasure X) : Measure X) +
        ENNReal.ofReal t • ((μ₁ : ProbabilityMeasure X) : Measure X)) :
    dist μ₀ η ^ 2 ≤ t * dist μ₀ μ₁ ^ 2 := by
  set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
  set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
  have hab : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
  have hmix :=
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
  simpa only [TauCeti.WassersteinSpace.dist_def, hη] using hreal

private theorem dist_sq_mixture_right_le {μ₀ μ₁ η : TauCeti.WassersteinSpace 2 X}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hη : ((η : ProbabilityMeasure X) : Measure X) =
      ENNReal.ofReal (1 - t) • ((μ₀ : ProbabilityMeasure X) : Measure X) +
        ENNReal.ofReal t • ((μ₁ : ProbabilityMeasure X) : Measure X)) :
    dist η μ₁ ^ 2 ≤ (1 - t) * dist μ₀ μ₁ ^ 2 := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hη' : ((η : ProbabilityMeasure X) : Measure X) =
      ENNReal.ofReal (1 - (1 - t)) • ((μ₁ : ProbabilityMeasure X) : Measure X) +
        ENNReal.ofReal (1 - t) • ((μ₀ : ProbabilityMeasure X) : Measure X) := by
    rw [sub_sub_cancel, add_comm, hη]
  have h := dist_sq_mixture_left_le (μ₀ := μ₁) (μ₁ := μ₀) (η := η) ht' hη'
  rwa [dist_comm μ₁ η, dist_comm μ₁ μ₀] at h

private theorem renyi_integrand_concave_ennreal {N' t : ℝ} (hN' : 1 ≤ N')
    (ht : t ∈ Icc (0 : ℝ) 1) {r₀ r₁ : ℝ≥0∞} (hr₀ : r₀ ≠ ∞)
    (hr₁ : r₁ ≠ ∞) :
    ENNReal.ofReal (1 - t) * (r₀ * r₀ ^ (-N'⁻¹)) +
        ENNReal.ofReal t * (r₁ * r₁ ^ (-N'⁻¹)) ≤
      (ENNReal.ofReal (1 - t) * r₀ + ENNReal.ofReal t * r₁) *
        (ENNReal.ofReal (1 - t) * r₀ + ENNReal.ofReal t * r₁) ^ (-N'⁻¹) := by
  set a := ENNReal.ofReal (1 - t)
  set b := ENNReal.ofReal t
  have ha_fin : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hb_fin : b ≠ ∞ := ENNReal.ofReal_ne_top
  have hmix_fin : a * r₀ + b * r₁ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ha_fin hr₀, ENNReal.mul_ne_top hb_fin hr₁⟩
  have hab : a + b = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
  rcases hN'.eq_or_lt with rfl | hN'1
  · -- Case `N' = 1`: `x * x⁻¹ = 1` for `0 < x < ∞`, and `0` at `x = 0`.
    have hmul_inv (x : ℝ≥0∞) (hx : x ≠ ∞) :
        x * x ^ (-(1 : ℝ)⁻¹) = if x = 0 then 0 else 1 := by
      rw [inv_one, ENNReal.rpow_neg_one]
      split_ifs with h0
      · subst h0; simp
      · exact ENNReal.mul_inv_cancel h0 hx
    rw [hmul_inv r₀ hr₀, hmul_inv r₁ hr₁, hmul_inv (a * r₀ + b * r₁) hmix_fin]
    by_cases h01 : a * r₀ + b * r₁ = 0
    · rw [ite_eq_left h01]
      simp only [add_eq_zero, mul_eq_zero] at h01
      rcases h01.1 with ha0 | hr0 <;> rcases h01.2 with hb0 | hr1
      · rw [ha0, hb0, zero_add] at hab; exact absurd hab zero_ne_one
      · simp [ha0, hr1]
      · simp [hr0, hb0]
      · simp [hr0, hr1]
    · rw [ite_eq_right h01]
      have hle0 : (if r₀ = 0 then (0 : ℝ≥0∞) else 1) ≤ 1 := by split_ifs <;> simp
      have hle1 : (if r₁ = 0 then (0 : ℝ≥0∞) else 1) ≤ 1 := by split_ifs <;> simp
      calc a * (if r₀ = 0 then 0 else 1) + b * (if r₁ = 0 then 0 else 1)
          ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_right hle0 a) (mul_le_mul_right hle1 b)
        _ = 1 := by simpa [mul_one] using hab
  · -- Case `1 < N'`: `x * x ^ (-N'⁻¹) = x ^ (1 - N'⁻¹)`, concave on `[0, ∞)`.
    set p : ℝ := 1 - N'⁻¹
    have hp0 : 0 < p := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'1)
    have hp1 : p ≤ 1 := sub_le_self 1 (inv_nonneg.mpr (zero_le_one.trans hN'1.le))
    have hmul_rpow (x : ℝ≥0∞) (hx : x ≠ ∞) : x * x ^ (-N'⁻¹) = x ^ p := by
      rcases eq_or_ne x 0 with rfl | hx0
      · simp [ENNReal.zero_rpow_of_pos hp0]
      · rw [show p = 1 + (-N'⁻¹) by ring, ENNReal.rpow_add _ _ hx0 hx, ENNReal.rpow_one]
    rw [hmul_rpow r₀ hr₀, hmul_rpow r₁ hr₁, hmul_rpow (a * r₀ + b * r₁) hmix_fin]
    have hreal :
        (1 - t) * r₀.toReal ^ p + t * r₁.toReal ^ p ≤
          ((1 - t) * r₀.toReal + t * r₁.toReal) ^ p := by
      simpa only [smul_eq_mul] using
        (Real.concaveOn_rpow hp0.le hp1).2 (mem_Ici.mpr ENNReal.toReal_nonneg)
          (mem_Ici.mpr ENNReal.toReal_nonneg) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hr0_eq : ENNReal.ofReal r₀.toReal = r₀ := ENNReal.ofReal_toReal hr₀
    have hr1_eq : ENNReal.ofReal r₁.toReal = r₁ := ENNReal.ofReal_toReal hr₁
    have h0_nn : 0 ≤ (1 - t) * r₀.toReal ^ p :=
      mul_nonneg (sub_nonneg.mpr ht.2) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    have h1_nn : 0 ≤ t * r₁.toReal ^ p :=
      mul_nonneg ht.1 (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    have hmix_nn : 0 ≤ (1 - t) * r₀.toReal + t * r₁.toReal :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ENNReal.toReal_nonneg)
        (mul_nonneg ht.1 ENNReal.toReal_nonneg)
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_add h0_nn h1_nn,
      ENNReal.ofReal_mul (sub_nonneg.mpr ht.2), ENNReal.ofReal_mul ht.1,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
      ← ENNReal.ofReal_rpow_of_nonneg hmix_nn hp0.le,
      ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht.2) ENNReal.toReal_nonneg)
        (mul_nonneg ht.1 ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (sub_nonneg.mpr ht.2), ENNReal.ofReal_mul ht.1,
      hr0_eq, hr1_eq] at hof
    exact hof

omit [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem smul_withDensity_eq_mul (m : Measure X) (c : ℝ≥0∞) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    c • m.withDensity f = m.withDensity (fun x ↦ c * f x) := by
  ext s hs
  rw [smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_const_mul c hf]

omit [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem mixture_eq_withDensity {m ν₀ ν₁ : Measure X}
    [IsFiniteMeasure m] [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁]
    (hac₀ : ν₀ ≪ m) (hac₁ : ν₁ ≪ m) (a b : ℝ≥0∞) :
    a • ν₀ + b • ν₁ =
      m.withDensity (fun x ↦ a * ν₀.rnDeriv m x + b * ν₁.rnDeriv m x) := by
  have h0 : a • ν₀ = m.withDensity (fun x ↦ a * ν₀.rnDeriv m x) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν₀ m hac₀]
    exact smul_withDensity_eq_mul m a (Measure.measurable_rnDeriv ν₀ m)
  have h1 : b • ν₁ = m.withDensity (fun x ↦ b * ν₁.rnDeriv m x) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν₁ m hac₁]
    exact smul_withDensity_eq_mul m b (Measure.measurable_rnDeriv ν₁ m)
  rw [h0, h1]
  have hf0 : Measurable fun x ↦ a * ν₀.rnDeriv m x :=
    measurable_const.mul (Measure.measurable_rnDeriv ν₀ m)
  exact (withDensity_add_left hf0 (fun x ↦ b * ν₁.rnDeriv m x)).symm

omit [CompleteSpace X] [BorelSpace X] in
private theorem boltzmannEntropy_mixture_le {m ν₀ ν₁ : Measure X}
    [IsFiniteMeasure m] [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hac₀ : ν₀ ≪ m) (hac₁ : ν₁ ≪ m)
    (hEnt₀ : TauCeti.boltzmannEntropy m ν₀ ≠ ⊤)
    (hEnt₁ : TauCeti.boltzmannEntropy m ν₁ ≠ ⊤)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.boltzmannEntropy m (ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁) ≤
      ((1 - t : ℝ) : EReal) * TauCeti.boltzmannEntropy m ν₀ +
        ((t : ℝ) : EReal) * TauCeti.boltzmannEntropy m ν₁ := by
  have hint₀ :
      Integrable (fun x ↦ (ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal) m :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac₀).mpr
      ⟨hEnt₀, TauCeti.boltzmannEntropy_ne_bot⟩
  have hint₁ :
      Integrable (fun x ↦ (ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal) m :=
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
    simp only [f_nn, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.mpr ht.2),
      Real.coe_toNNReal _ ht.1, ENNReal.coe_toNNReal_eq_toReal]
  have hmix_eq : ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁ =
      m.withDensity (fun x ↦ (f_nn x : ℝ≥0∞)) := by
    rw [mixture_eq_withDensity hac₀ hac₁]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top ν₀ m, Measure.rnDeriv_lt_top ν₁ m] with
      x hx₀ hx₁
    simp only [f_nn, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_toNNReal hx₀.ne,
      ENNReal.coe_toNNReal hx₁.ne, ENNReal.ofReal]
  have hpoint (x : X) :
      (f_nn x : ℝ) * Real.log (f_nn x : ℝ) ≤
        (1 - t) * ((ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal) +
          t * ((ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal) := by
    rw [hf_coe x]
    simpa only [smul_eq_mul] using
      Real.convexOn_mul_log.2 (mem_Ici.mpr ENNReal.toReal_nonneg)
        (mem_Ici.mpr ENNReal.toReal_nonneg) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hlow (x : X) : (-1 : ℝ) ≤ (f_nn x : ℝ) * Real.log (f_nn x : ℝ) := by
    have h1 := Real.self_sub_one_le_mul_log (NNReal.coe_nonneg (f_nn x))
    linarith [NNReal.coe_nonneg (f_nn x)]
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
    have hge := hlow x
    have hnn : 0 ≤ |(1 - t) * ((ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal) +
        t * ((ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal)| := abs_nonneg _
    have hle_norm : (1 - t) * ((ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal) +
        t * ((ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal) ≤
        |(1 - t) * ((ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal) +
          t * ((ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal)| :=
      le_abs_self _
    constructor <;> linarith
  rw [hmix_eq, TauCeti.boltzmannEntropy_withDensity hf_meas.aemeasurable,
    TauCeti.potentialEnergy_of_integrable hflog_int,
    TauCeti.boltzmannEntropy_of_integrable hac₀ hint₀,
    TauCeti.boltzmannEntropy_of_integrable hac₁ hint₁,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  calc ∫ x, (f_nn x : ℝ) * Real.log (f_nn x : ℝ) ∂m
      ≤ ∫ x, ((1 - t) * ((ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal) +
          t * ((ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal)) ∂m :=
        integral_mono hflog_int hdom_int hpoint
    _ = (1 - t) * ∫ x, (ν₀.rnDeriv m x).toReal * Real.log (ν₀.rnDeriv m x).toReal ∂m +
          t * ∫ x, (ν₁.rnDeriv m x).toReal * Real.log (ν₁.rnDeriv m x).toReal ∂m := by
        rw [integral_add (hint₀.const_mul _) (hint₁.const_mul _),
          integral_const_mul, integral_const_mul]

/-- **Proposition 2.1 (`prop:vacuity-threshold`, optimal-coupling & full version)**:
if `M.support` is bounded with diameter `D := Metric.diam M.support` and `D ≤ h`, then for every
`0 ≤ K` and every `1 ≤ N`, `M` simultaneously satisfies `RoughCD`, `RoughCDs`, `RoughCDOpt`,
`RoughCDsOpt`, and `RoughCurv`. -/
theorem prop_vacuity_threshold_opt (M : TauCeti.MetricMeasureSpace X)
    (hbdd : Bornology.IsBounded M.support) {h K N : ℝ}
    (hh : Metric.diam M.support ≤ h) (hK : 0 ≤ K) (hN : 1 ≤ N) :
    RoughCD M h K N ∧ RoughCDs M h K N ∧ RoughCDOpt M h K N ∧ RoughCDsOpt M h K N ∧
      RoughCurv M h K := by
  have : IsFiniteMeasure M.reference := isFiniteMeasure_of_isBounded_support M hbdd
  -- Shared mixture constructor for any pair of `P_∞(M)` endpoints and `t ∈ [0, 1]`.
  have mk_mixture : ∀ (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X),
      ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 X,
          ((η : ProbabilityMeasure X) : Measure X) =
            ENNReal.ofReal (1 - t) • ((μ₀ : ProbabilityMeasure X) : Measure X) +
              ENNReal.ofReal t • ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
          ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
          Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
          IsRoughIntermediate h μ₀ μ₁ t η ∧
          IsStrongRoughIntermediate h μ₀ μ₁ t η := by
    intro μ₀ μ₁ hac₀ hac₁ t ht
    set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
    set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
    set η_m : Measure X := ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁
    have : IsProbabilityMeasure η_m := convex_mixture_isProbability ht
    have hac_η : η_m ≪ M.reference :=
      (hac₀.smul_left (ENNReal.ofReal (1 - t))).add_left (hac₁.smul_left (ENNReal.ofReal t))
    have hsupp_η : η_m.support ⊆ M.support :=
      Measure.support_subset_of_isClosed M.isClosed_support (ae_mem_support_of_ac hac_η)
    have hne_supp : M.support.Nonempty := by
      have hpos : ν₀ M.support ≠ 0 := by
        have hc : ν₀ M.supportᶜ = 0 := hac₀ M.measure_compl_support
        have hsum : ν₀ M.support + ν₀ M.supportᶜ = 1 := by
          rw [measure_add_measure_compl M.isClosed_support.measurableSet, measure_univ]
        rw [hc, add_zero] at hsum
        exact hsum ▸ one_ne_zero
      exact nonempty_of_measure_ne_zero hpos
    obtain ⟨x₀, _⟩ := hne_supp
    let p_η : ProbabilityMeasure X := η_m.toProbabilityMeasure
    let η : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk p_η
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hbdd (by
        simpa [p_η] using ae_mem_support_of_ac hac_η))
    have hη_coe : ((η : ProbabilityMeasure X) : Measure X) = η_m := by simp [η, p_η]
    have hd01 : dist μ₀ μ₁ ≤ Metric.diam M.support :=
      wassersteinSpace_dist_le_diam_support hbdd hac₀ hac₁
    have hd0η : dist μ₀ η ≤ Metric.diam M.support :=
      wassersteinSpace_dist_le_diam_support hbdd hac₀ (hη_coe ▸ hac_η)
    have hdη1 : dist η μ₁ ≤ Metric.diam M.support :=
      wassersteinSpace_dist_le_diam_support hbdd (hη_coe ▸ hac_η) hac₁
    have hweak : IsRoughIntermediate h μ₀ μ₁ t η :=
      ⟨vacuity_weak_rough_bound dist_nonneg ht.1 hh hd0η,
        vacuity_weak_rough_bound dist_nonneg (sub_nonneg.mpr ht.2) hh hdη1⟩
    have hstrong : IsStrongRoughIntermediate h μ₀ μ₁ t η :=
      vacuity_strong_rough_bound ht.1 ht.2 dist_nonneg hd01 hh
        (dist_sq_mixture_left_le ht hη_coe) (dist_sq_mixture_right_le ht hη_coe)
    exact ⟨η, hη_coe, hη_coe ▸ hac_η, hη_coe ▸ hbdd.subset hsupp_η, hweak, hstrong⟩
  -- Shared Rényi convexity bound for the mixture against any optimal coupling `q`.
  have hRenyi : ∀ (μ₀ μ₁ η : TauCeti.WassersteinSpace 2 X)
      (hac₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference)
      (hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference)
      (q : Measure (X × X))
      (hq : TauCeti.IsCoupling q ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X))
      {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      (hη : ((η : ProbabilityMeasure X) : Measure X) =
        ENNReal.ofReal (1 - t) • ((μ₀ : ProbabilityMeasure X) : Measure X) +
          ENNReal.ofReal t • ((μ₁ : ProbabilityMeasure X) : Measure X))
      {N' : ℝ} (hN' : N ≤ N'),
      TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
        -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
            ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
            ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹))
            ∂q : ℝ≥0∞) : EReal) := by
    intro μ₀ μ₁ η hac₀ hac₁ q hq t ht hη N' hN'
    set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
    set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
    set m := M.reference
    have hN'1 : 1 ≤ N' := hN.trans hN'
    have hN'0 : 0 < N' := one_pos.trans_le hN'1
    have hη_wd : ((η : ProbabilityMeasure X) : Measure X) =
        m.withDensity (fun x ↦
          ENNReal.ofReal (1 - t) * ν₀.rnDeriv m x + ENNReal.ofReal t * ν₁.rnDeriv m x) := by
      rw [hη]
      exact mixture_eq_withDensity hac₀ hac₁ _ _
    have hdens_meas : Measurable fun x ↦
        ENNReal.ofReal (1 - t) * ν₀.rnDeriv m x + ENNReal.ofReal t * ν₁.rnDeriv m x :=
      (measurable_const.mul (Measure.measurable_rnDeriv ν₀ m)).add
        (measurable_const.mul (Measure.measurable_rnDeriv ν₁ m))
    rw [hη_wd, TauCeti.renyiEntropy_withDensity hdens_meas.aemeasurable (Or.inl hN'0),
      EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    -- Simplify the RHS integral using `dist z.1 z.2 ≤ D ≤ h` `q`-a.e.
    have hrhs_eq :
        ∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q =
          ∫⁻ x, (ENNReal.ofReal (1 - t) * (ν₀.rnDeriv m x * ν₀.rnDeriv m x ^ (-N'⁻¹)) +
            ENNReal.ofReal t * (ν₁.rnDeriv m x * ν₁.rnDeriv m x ^ (-N'⁻¹))) ∂m := by
      have hae_q :
          (fun z : X × X ↦
            TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
              ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
            TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
              ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) =ᵐ[q]
          (fun z : X × X ↦
            ENNReal.ofReal (1 - t) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
            ENNReal.ofReal t * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) := by
        filter_upwards [ae_dist_le_diam_support_of_isCoupling hbdd hac₀ hac₁ hq] with z hz
        rw [vacuity_roughTheta_eq_zero hK (hz.trans hh),
          TauCeti.distortionTau_zero_right, TauCeti.distortionTau_zero_right]
      have hf₀ : Measurable fun x : X ↦ ν₀.rnDeriv m x ^ (-N'⁻¹) :=
        (Measure.measurable_rnDeriv ν₀ m).pow_const _
      have hf₁ : Measurable fun x : X ↦ ν₁.rnDeriv m x ^ (-N'⁻¹) :=
        (Measure.measurable_rnDeriv ν₁ m).pow_const _
      have hq₀ : Measurable fun z : X × X ↦
          ENNReal.ofReal (1 - t) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) :=
        measurable_const.mul (hf₀.comp measurable_fst)
      have hq₁ : Measurable fun z : X × X ↦ ν₀.rnDeriv m z.1 ^ (-N'⁻¹) :=
        hf₀.comp measurable_fst
      have hq₂ : Measurable fun z : X × X ↦ ν₁.rnDeriv m z.2 ^ (-N'⁻¹) :=
        hf₁.comp measurable_snd
      have hm₀ : Measurable fun x : X ↦ ν₀.rnDeriv m x * ν₀.rnDeriv m x ^ (-N'⁻¹) :=
        (Measure.measurable_rnDeriv ν₀ m).mul hf₀
      have hm₁ : Measurable fun x : X ↦ ν₁.rnDeriv m x * ν₁.rnDeriv m x ^ (-N'⁻¹) :=
        (Measure.measurable_rnDeriv ν₁ m).mul hf₁
      have hm₀c : Measurable fun x : X ↦
          ENNReal.ofReal (1 - t) * (ν₀.rnDeriv m x * ν₀.rnDeriv m x ^ (-N'⁻¹)) :=
        measurable_const.mul hm₀
      rw [lintegral_congr_ae hae_q, lintegral_add_left hq₀,
        lintegral_const_mul _ hq₁, lintegral_const_mul _ hq₂,
        hq.lintegral_comp_fst hf₀.aemeasurable, hq.lintegral_comp_snd hf₁.aemeasurable,
        ← lintegral_rnDeriv_mul hac₀ hf₀.aemeasurable,
        ← lintegral_rnDeriv_mul hac₁ hf₁.aemeasurable,
        ← lintegral_const_mul _ hm₀, ← lintegral_const_mul _ hm₁,
        ← lintegral_add_left hm₀c]
    rw [hrhs_eq]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top ν₀ m, Measure.rnDeriv_lt_top ν₁ m] with
      x hx₀ hx₁
    exact renyi_integrand_concave_ennreal hN'1 ht hx₀.ne hx₁.ne
  -- Assemble all five curvature conditions.
  have hCDOpt : RoughCDOpt M h K N := by
    intro μ₀ μ₁ hac₀ hac₁ _ _
    obtain ⟨q_opt, hq_opt⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) (2 : ℝ)
    refine ⟨q_opt, hq_opt, fun t ht ↦ ?_⟩
    obtain ⟨η, hη, hacη, hbη, hweak, _⟩ := mk_mixture μ₀ μ₁ hac₀ hac₁ t ht
    exact ⟨η, hacη, hbη, hweak, fun N' hN' ↦
      hRenyi μ₀ μ₁ η hac₀ hac₁ q_opt hq_opt.toIsCoupling ht hη hN'⟩
  have hCDsOpt : RoughCDsOpt M h K N := by
    intro μ₀ μ₁ hac₀ hac₁ _ _
    obtain ⟨q_opt, hq_opt⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) (2 : ℝ)
    refine ⟨q_opt, hq_opt, fun t ht ↦ ?_⟩
    obtain ⟨η, hη, hacη, hbη, _, hstrong⟩ := mk_mixture μ₀ μ₁ hac₀ hac₁ t ht
    exact ⟨η, hacη, hbη, hstrong, fun N' hN' ↦
      hRenyi μ₀ μ₁ η hac₀ hac₁ q_opt hq_opt.toIsCoupling ht hη hN'⟩
  have hCurv : RoughCurv M h K := by
    intro μ₀ μ₁ hac₀ hac₁ _ _ hEnt₀ hEnt₁ t ht
    obtain ⟨η, hη, hacη, hbη, hweak, _⟩ := mk_mixture μ₀ μ₁ hac₀ hac₁ t ht
    refine ⟨η, hacη, hbη, hweak, ?_⟩
    have hW0 : perturbedWassersteinSigned K h
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) = 0 := by
      rw [perturbedWassersteinSigned, ite_eq_left hK]
      exact perturbedWassersteinPlus_eq_zero_of_diam_support_le hbdd hh hac₀ hac₁
    rw [hW0, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, sub_zero, hη]
    exact boltzmannEntropy_mixture_le hac₀ hac₁ hEnt₀ hEnt₁ ht
  exact ⟨hCDOpt.toRoughCD, hCDsOpt.toRoughCDs, hCDOpt, hCDsOpt, hCurv⟩

/-- **Proposition 2.1 (`prop:vacuity-threshold`)**: scale vacuity threshold for weak/strong
`RoughCD`/`RoughCDs` and `RoughCurv` once $h \ge \mathrm{diam}(\mathrm{supp}[m])$. -/
theorem prop_vacuity_threshold (M : TauCeti.MetricMeasureSpace X)
    (hbdd : Bornology.IsBounded M.support) {h K N : ℝ}
    (hh : Metric.diam M.support ≤ h) (hK : 0 ≤ K) (hN : 1 ≤ N) :
    RoughCD M h K N ∧ RoughCDs M h K N ∧ RoughCurv M h K := by
  obtain ⟨h1, h2, _, _, h5⟩ := prop_vacuity_threshold_opt M hbdd hh hK hN
  exact ⟨h1, h2, h5⟩

/-- Convenience specialization of Proposition 2.1 on any `[BoundedSpace X]` with
`Metric.diam (Set.univ : Set X) ≤ h`. -/
theorem prop_vacuity_threshold_of_boundedSpace [BoundedSpace X]
    (M : TauCeti.MetricMeasureSpace X) {h K N : ℝ}
    (hh : Metric.diam (Set.univ : Set X) ≤ h) (hK : 0 ≤ K) (hN : 1 ≤ N) :
    RoughCD M h K N ∧ RoughCDs M h K N ∧ RoughCDOpt M h K N ∧ RoughCDsOpt M h K N ∧
      RoughCurv M h K := by
  have hbdd : Bornology.IsBounded M.support := BoundedSpace.bounded_univ.subset (subset_univ _)
  have hdiam : Metric.diam M.support ≤ h :=
    (Metric.diam_mono (subset_univ _) BoundedSpace.bounded_univ).trans hh
  exact prop_vacuity_threshold_opt M hbdd hdiam hK hN

end VacuityThreshold

end RoughRicciPolytopes

end
