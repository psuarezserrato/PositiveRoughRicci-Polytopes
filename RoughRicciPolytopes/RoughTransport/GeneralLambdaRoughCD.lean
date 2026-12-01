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

public import RoughRicciPolytopes.BoundaryRoughCD.GraphTransfer
import TauCeti.Data.EReal.Operations

/-!
# General Multiplicative-Additive $(\Lambda, h)\text{-}\mathsf{CD}(K, N)$ (`V7-W1`)

This module formalizes Definition 6 (`def:lambda-h-CD`) and Lemma 5
(`lem:bilipschitz-rough-cd-transfer`) of `AlexandrovSpectralPolytopes-V7-2026.tex`
(L573–646) for arbitrary curvature parameters $K \in \mathbb{R}$:

1. **Definitions** `thetaLambda`, `RoughLambdaCDGen`, `RoughLambdaCDsGen`, using
   `TauCeti.IsCoupling` uniformly (Board `#99`, `ALERT-2`).
2. **Specializations**: exact equivalence with `RoughCD`/`RoughCDs` at $\Lambda = 1$, exact
   equivalence with `RoughLambdaCD`/`RoughLambdaCDs` at $K = 0$, the one-way implication
   `CurvatureDimension K N → RoughLambdaCDGen M 1 0 K N`, and same-scale strong-to-weak
   implications (exact at $\Lambda = 1$, with explicit additive defect
   $\tfrac12\sqrt{\Lambda^2 - 1}\,D$ for $\Lambda \ge 1$ on bounded supports).
3. **Lemma 5 (1)** `lem_bilipschitz_rough_cd_transfer_weak/strong`: on finite spaces, an
   $\alpha$/$\beta$ bi-Lipschitz weight-preserving bijection transports weak/strong
   $h\text{-}\mathsf{CD}(K, N)$ ($K \ge 0$) to weak/strong
   $(\beta/\alpha, \beta h)\text{-}\mathsf{CD}(K/\alpha^2, N)$.
4. **Lemma 5 (2)**: strict rough Bonnet–Myers bound
   $d(x_0, x_1) < \Lambda(\pi\sqrt{(N-1)/K} + h)$ between atoms, its finite-diameter corollary,
   and the uniform two-point failure clause.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem v7_lambda_theta_scale_le {α β h d₁ d₂ : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hh : 0 ≤ h)
    (hd₂ : d₂ ≤ β * d₁) :
    (β / α)⁻¹ * d₂ - β * h ≤ α * (d₁ - h) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have h1 : (β / α)⁻¹ * d₂ ≤ α * d₁ := by
    rw [inv_div]
    calc α / β * d₂ ≤ α / β * (β * d₁) :=
          mul_le_mul_of_nonneg_left hd₂ (div_nonneg hα.le hβ.le)
      _ = α * d₁ := by field_simp
  have h2 : α * h ≤ β * h := mul_le_mul_of_nonneg_right hαβ hh
  nlinarith

-- tier: T0
theorem v7_strong_bilip_sq_le {t a b w aY bY wY β α h : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hw : 0 ≤ w) (haY : 0 ≤ aY) (hbY : 0 ≤ bY)
    (haY_le : aY ≤ β * a) (hbY_le : bY ≤ β * b) (hw_le : w ≤ α⁻¹ * wY)
    (hstrong : (1 - t) * a ^ 2 + t * b ^ 2 ≤ t * (1 - t) * w ^ 2 + h ^ 2) :
    (1 - t) * aY ^ 2 + t * bY ^ 2 ≤ (β / α) ^ 2 * t * (1 - t) * wY ^ 2 + (β * h) ^ 2 := by
  have h1 : aY ^ 2 ≤ β ^ 2 * a ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ haY haY_le 2
  have h2 : bY ^ 2 ≤ β ^ 2 * b ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hbY hbY_le 2
  have h3 : w ^ 2 ≤ (α⁻¹ * wY) ^ 2 := pow_le_pow_left₀ hw hw_le 2
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have htt : 0 ≤ t * (1 - t) := mul_nonneg ht0 ht'
  calc (1 - t) * aY ^ 2 + t * bY ^ 2
      ≤ (1 - t) * (β ^ 2 * a ^ 2) + t * (β ^ 2 * b ^ 2) := by gcongr
    _ = β ^ 2 * ((1 - t) * a ^ 2 + t * b ^ 2) := by ring
    _ ≤ β ^ 2 * (t * (1 - t) * w ^ 2 + h ^ 2) := by gcongr
    _ ≤ β ^ 2 * (t * (1 - t) * (α⁻¹ * wY) ^ 2 + h ^ 2) := by gcongr
    _ = (β / α) ^ 2 * t * (1 - t) * wY ^ 2 + (β * h) ^ 2 := by ring

-- tier: T0
theorem v7_strong_to_weak_lambda_alg {t h w a b Λ : ℝ}
    (ht0 : 0 ≤ t) (hh : 0 ≤ h) (hΛ : 1 ≤ Λ) (hw : 0 ≤ w) (hab : |w - a| ≤ b)
    (hquad : (1 - t) * a ^ 2 + t * b ^ 2 ≤ Λ ^ 2 * t * (1 - t) * w ^ 2 + h ^ 2) :
    a ≤ t * Λ * w + (h + Real.sqrt (Λ ^ 2 - 1) / 2 * w) := by
  have hab_sq : (w - a) ^ 2 ≤ b ^ 2 := by
    have h1 := sq_abs (w - a)
    nlinarith [abs_nonneg (w - a)]
  have hkey : (a - t * w) ^ 2 ≤ (Λ ^ 2 - 1) * (t * (1 - t)) * w ^ 2 + h ^ 2 := by
    have hid : (a - t * w) ^ 2 + t * (1 - t) * w ^ 2 =
        (1 - t) * a ^ 2 + t * (w - a) ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hab_sq ht0]
  have htt : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hΛ1 : 0 ≤ Λ ^ 2 - 1 := by nlinarith
  set s := Real.sqrt (Λ ^ 2 - 1) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Λ ^ 2 - 1 := Real.sq_sqrt hΛ1
  have hbound : (a - t * w) ^ 2 ≤ (h + s / 2 * w) ^ 2 := by
    have : (Λ ^ 2 - 1) * (t * (1 - t)) * w ^ 2 ≤ (s / 2 * w) ^ 2 := by
      rw [← hs2]
      have := mul_le_mul_of_nonneg_left htt (mul_nonneg (sq_nonneg s) (sq_nonneg w))
      nlinarith
    nlinarith [mul_nonneg hh (mul_nonneg hs0 hw)]
  have habs : a - t * w ≤ h + s / 2 * w :=
    abs_le_of_sq_le_sq' hbound (by positivity) |>.2
  have htw : t * w ≤ t * Λ * w := by
    have := mul_le_mul_of_nonneg_left hΛ (mul_nonneg ht0 hw)
    nlinarith
  linarith

/-! ### 2. Rough Distance Shift $\theta_{\Lambda, h}$ -/

/-- Multiplicative-additive rough distance shift $\theta_{\Lambda, h}$ (`def:lambda-h-CD`,
L576–580): $(\Lambda^{-1} d - h)_+$ if $K \ge 0$, and $\Lambda d + h$ if $K < 0$. -/
def thetaLambda (K Λ h θ : ℝ) : ℝ :=
  if 0 ≤ K then max 0 (Λ⁻¹ * θ - h) else Λ * θ + h

theorem thetaLambda_of_nonneg {K Λ h θ : ℝ} (hK : 0 ≤ K) :
    thetaLambda K Λ h θ = max 0 (Λ⁻¹ * θ - h) :=
  ite_eq_left hK

theorem thetaLambda_of_neg {K Λ h θ : ℝ} (hK : K < 0) :
    thetaLambda K Λ h θ = Λ * θ + h :=
  ite_eq_right (not_le.mpr hK)

/-- At $\Lambda = 1$, `thetaLambda` coincides with Bonciocat's `roughTheta`. -/
-- tier: T0
theorem thetaLambda_one (K h θ : ℝ) : thetaLambda K 1 h θ = roughTheta K h θ := by
  unfold thetaLambda roughTheta
  split_ifs <;> simp [max_comm]

/-- At $(\Lambda, h) = (1, 0)$, `thetaLambda` is the identity on nonnegative distances. -/
-- tier: T0
theorem thetaLambda_one_zero (K : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) : thetaLambda K 1 0 θ = θ := by
  unfold thetaLambda
  split_ifs <;> simp [hθ]

/-! ### 3. General $(\Lambda, h)\text{-}\mathsf{CD}(K, N)$ Conditions -/

section LambdaGen

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **Weak $(\Lambda, h)\text{-}\mathsf{CD}(K, N)$** (`def:lambda-h-CD`, V7 L573–586), with
couplings `TauCeti.IsCoupling q ν₀ ν₁` uniformly (Board `#99`, `ALERT-2`). -/
def RoughLambdaCDGen (M : TauCeti.MetricMeasureSpace X) (Λ h K N : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    ∃ q : Measure (X × X),
      TauCeti.IsCoupling q
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 X,
          ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
          Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
          IsLambdaRoughIntermediate Λ h μ₀ μ₁ t η ∧
          ∀ N' ≥ N,
            TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
              -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (thetaLambda K Λ h (dist z.1 z.2)) *
                  ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
                TauCeti.distortionTau K N' t (thetaLambda K Λ h (dist z.1 z.2)) *
                  ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹))
                  ∂q : ℝ≥0∞) : EReal)

/-- **Strong $(\Lambda, h)\text{-}\mathsf{CD}^s(K, N)$** (`def:lambda-h-CD`, V7 L587–591). -/
def RoughLambdaCDsGen (M : TauCeti.MetricMeasureSpace X) (Λ h K N : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    ∃ q : Measure (X × X),
      TauCeti.IsCoupling q
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 X,
          ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
          Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
          IsStrongLambdaRoughIntermediate Λ h μ₀ μ₁ t η ∧
          ∀ N' ≥ N,
            TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
              -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (thetaLambda K Λ h (dist z.1 z.2)) *
                  ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
                TauCeti.distortionTau K N' t (thetaLambda K Λ h (dist z.1 z.2)) *
                  ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹))
                  ∂q : ℝ≥0∞) : EReal)

/-- At $\Lambda = 1$, `RoughLambdaCDGen M 1 h K N ↔ RoughCD M h K N` (`def:lambda-h-CD`, L592). -/
theorem roughLambdaCDGen_one_iff_roughCD (M : TauCeti.MetricMeasureSpace X) (h K N : ℝ) :
    RoughLambdaCDGen M 1 h K N ↔ RoughCD M h K N := by
  simp only [RoughLambdaCDGen, RoughCD, thetaLambda_one, isLambdaRoughIntermediate_one_iff]

/-- At $\Lambda = 1$, `RoughLambdaCDsGen M 1 h K N ↔ RoughCDs M h K N` (`def:lambda-h-CD`, L592). -/
theorem roughLambdaCDsGen_one_iff_roughCDs (M : TauCeti.MetricMeasureSpace X) (h K N : ℝ) :
    RoughLambdaCDsGen M 1 h K N ↔ RoughCDs M h K N := by
  simp only [RoughLambdaCDsGen, RoughCDs, thetaLambda_one, isStrongLambdaRoughIntermediate_one_iff]

private theorem renyi_convex_rhs_eq_thetaLambda_zero
    {M : TauCeti.MetricMeasureSpace X} {ν₀ ν₁ : Measure X}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hac₀ : ν₀ ≪ M.reference) (hac₁ : ν₁ ≪ M.reference)
    {q : Measure (X × X)} (hq : TauCeti.IsCoupling q ν₀ ν₁)
    {Λ h N' t : ℝ} (hN' : 0 < N') (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' M.reference ν₀ +
        ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' M.reference ν₁ =
      -((∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (thetaLambda 0 Λ h (dist z.1 z.2)) *
          ν₀.rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (thetaLambda 0 Λ h (dist z.1 z.2)) *
          ν₁.rnDeriv M.reference z.2 ^ (-N'⁻¹)) ∂q : ℝ≥0∞) : EReal) := by
  have : ν₀.HaveLebesgueDecomposition M.reference :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite ν₀ M.reference
  have : ν₁.HaveLebesgueDecomposition M.reference :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite ν₁ M.reference
  have hI : (∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (thetaLambda 0 Λ h (dist z.1 z.2)) *
          ν₀.rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (thetaLambda 0 Λ h (dist z.1 z.2)) *
          ν₁.rnDeriv M.reference z.2 ^ (-N'⁻¹)) ∂q) =
      ∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (roughTheta 0 h (dist z.1 z.2)) *
          ν₀.rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (roughTheta 0 h (dist z.1 z.2)) *
          ν₁.rnDeriv M.reference z.2 ^ (-N'⁻¹)) ∂q := by
    simp_rw [TauCeti.distortionTau_zero_left]
  rw [hI, TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN' hac₀,
    TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN' hac₁,
    lintegral_distortionTau_zero_eq hq h N' t,
    EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr ht.2) ht.1]

/-- At $K = 0$ (`1 ≤ N`), `RoughLambdaCDGen M Λ h 0 N ↔ RoughLambdaCD M Λ h N`
(`def:lambda-h-CD`, L593–597). -/
theorem roughLambdaCDGen_zero_iff_roughLambdaCD (M : TauCeti.MetricMeasureSpace X)
    {Λ h N : ℝ} (hN : 1 ≤ N) :
    RoughLambdaCDGen M Λ h 0 N ↔ RoughLambdaCD M Λ h N := by
  constructor
  · intro hG μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ t ht
    obtain ⟨q, hq, hall⟩ := hG hac₀ hac₁ hb₀ hb₁
    obtain ⟨η, hacη, hbη, hrough, hS⟩ := hall t ht
    refine ⟨η, hacη, hbη, hrough, fun N' hN' ↦ ?_⟩
    rw [renyi_convex_rhs_eq_thetaLambda_zero (Λ := Λ) (h := h) hac₀ hac₁ hq
      (zero_lt_one.trans_le (hN.trans hN')) ht]
    exact hS N' hN'
  · intro hL μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
    set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
    set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
    refine ⟨ν₀.prod ν₁, TauCeti.isCoupling_prod ν₀ ν₁, fun t ht ↦ ?_⟩
    obtain ⟨η, hacη, hbη, hrough, hS⟩ := hL hac₀ hac₁ hb₀ hb₁ t ht
    refine ⟨η, hacη, hbη, hrough, fun N' hN' ↦ ?_⟩
    rw [← renyi_convex_rhs_eq_thetaLambda_zero hac₀ hac₁ (TauCeti.isCoupling_prod ν₀ ν₁)
      (zero_lt_one.trans_le (hN.trans hN')) ht]
    exact hS N' hN'

/-- At $K = 0$ (`1 ≤ N`), `RoughLambdaCDsGen M Λ h 0 N ↔ RoughLambdaCDs M Λ h N`. -/
theorem roughLambdaCDsGen_zero_iff_roughLambdaCDs (M : TauCeti.MetricMeasureSpace X)
    {Λ h N : ℝ} (hN : 1 ≤ N) :
    RoughLambdaCDsGen M Λ h 0 N ↔ RoughLambdaCDs M Λ h N := by
  constructor
  · intro hG μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ t ht
    obtain ⟨q, hq, hall⟩ := hG hac₀ hac₁ hb₀ hb₁
    obtain ⟨η, hacη, hbη, hrough, hS⟩ := hall t ht
    refine ⟨η, hacη, hbη, hrough, fun N' hN' ↦ ?_⟩
    rw [renyi_convex_rhs_eq_thetaLambda_zero (Λ := Λ) (h := h) hac₀ hac₁ hq
      (zero_lt_one.trans_le (hN.trans hN')) ht]
    exact hS N' hN'
  · intro hL μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
    set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
    set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
    refine ⟨ν₀.prod ν₁, TauCeti.isCoupling_prod ν₀ ν₁, fun t ht ↦ ?_⟩
    obtain ⟨η, hacη, hbη, hrough, hS⟩ := hL hac₀ hac₁ hb₀ hb₁ t ht
    refine ⟨η, hacη, hbη, hrough, fun N' hN' ↦ ?_⟩
    rw [← renyi_convex_rhs_eq_thetaLambda_zero hac₀ hac₁ (TauCeti.isCoupling_prod ν₀ ν₁)
      (zero_lt_one.trans_le (hN.trans hN')) ht]
    exact hS N' hN'

/-- **One-way recovery of `CD(K, N)` at $(\Lambda, h) = (1, 0)$** (`ALERT-2`): every
`TauCeti.MetricMeasureSpace.CurvatureDimension K N` space satisfies `RoughLambdaCDGen M 1 0 K N`
(optimal couplings are couplings, and Wasserstein geodesic points are exact intermediate points). -/
theorem roughLambdaCDGen_of_curvatureDimension {M : TauCeti.MetricMeasureSpace X} {K N : ℝ}
    (hCD : M.CurvatureDimension K N) : RoughLambdaCDGen M 1 0 K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, γ, hγ, hall⟩ :=
    (TauCeti.MetricMeasureSpace.curvatureDimension_iff.mp hCD) hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq.toIsCoupling, fun t ht ↦ ?_⟩
  obtain ⟨hacγ, hbγ, hS⟩ := hall t ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd0 := hγ.dist_eq 0 h0 t ht
  have hd1 := hγ.dist_eq t ht 1 h1
  rw [hγ.source] at hd0
  rw [hγ.target] at hd1
  refine ⟨γ t, hacγ, hbγ, ⟨?_, ?_⟩, fun N' hN' ↦ ?_⟩
  · rw [hd0, zero_sub, abs_neg, abs_of_nonneg ht.1]
    linarith
  · rw [hd1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith
  · have hθ : ∀ z : X × X, thetaLambda K 1 0 (dist z.1 z.2) = dist z.1 z.2 :=
      fun z ↦ thetaLambda_one_zero K dist_nonneg
    simp_rw [hθ]
    exact hS N' hN'

/-- **One-way recovery of `CD(K, N)` (strong form)**: Wasserstein geodesic points are exact strong
intermediate points, so `CurvatureDimension K N → RoughLambdaCDsGen M 1 0 K N`. -/
theorem roughLambdaCDsGen_of_curvatureDimension {M : TauCeti.MetricMeasureSpace X} {K N : ℝ}
    (hCD : M.CurvatureDimension K N) : RoughLambdaCDsGen M 1 0 K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, γ, hγ, hall⟩ :=
    (TauCeti.MetricMeasureSpace.curvatureDimension_iff.mp hCD) hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq.toIsCoupling, fun t ht ↦ ?_⟩
  obtain ⟨hacγ, hbγ, hS⟩ := hall t ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd0 := hγ.dist_eq 0 h0 t ht
  have hd1 := hγ.dist_eq t ht 1 h1
  rw [hγ.source] at hd0
  rw [hγ.target] at hd1
  refine ⟨γ t, hacγ, hbγ, ?_, fun N' hN' ↦ ?_⟩
  · unfold IsStrongLambdaRoughIntermediate
    rw [hd0, hd1, zero_sub, abs_neg, abs_of_nonneg ht.1, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    apply le_of_eq
    ring
  · have hθ : ∀ z : X × X, thetaLambda K 1 0 (dist z.1 z.2) = dist z.1 z.2 :=
      fun z ↦ thetaLambda_one_zero K dist_nonneg
    simp_rw [hθ]
    exact hS N' hN'

/-- **Same-scale strong-to-weak implication at $\Lambda = 1$** (`0 ≤ h`):
`RoughLambdaCDsGen M 1 h K N → RoughLambdaCDGen M 1 h K N`. -/
theorem roughLambdaCDGen_of_roughLambdaCDsGen {M : TauCeti.MetricMeasureSpace X}
    {h K N : ℝ} (hh : 0 ≤ h) (hs : RoughLambdaCDsGen M 1 h K N) :
    RoughLambdaCDGen M 1 h K N := by
  rw [roughLambdaCDGen_one_iff_roughCD]
  rw [roughLambdaCDsGen_one_iff_roughCDs] at hs
  exact roughCDs_implies_roughCD_same_scale hh hs

/-- Alias for `roughLambdaCDGen_of_roughLambdaCDsGen` emphasizing $\Lambda = 1$. -/
theorem roughLambdaCDGen_of_roughLambdaCDsGen_one {M : TauCeti.MetricMeasureSpace X}
    {h K N : ℝ} (hh : 0 ≤ h) (hs : RoughLambdaCDsGen M 1 h K N) :
    RoughLambdaCDGen M 1 h K N :=
  roughLambdaCDGen_of_roughLambdaCDsGen hh hs

/-! ### 4. Lemma 5 (2): Strict Rough Bonnet–Myers Between Atoms -/

/-- **Strict Rough Bonnet–Myers between atoms** (Lemma 5 (2), V7 L609–644): under weak
`RoughLambdaCDGen M Λ h K N` with `0 < Λ`, `0 < K`, `1 < N`, any two atoms
`x₀, x₁` (`m {x₀} ≠ 0`, `m {x₁} ≠ 0`) satisfy
`dist x₀ x₁ < Λ * (π * √((N - 1) / K) + h)`. -/
theorem roughLambdaCDGen_dist_lt_of_atoms {M : TauCeti.MetricMeasureSpace X}
    {Λ h K N : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hN : 1 < N)
    (hCD : RoughLambdaCDGen M Λ h K N) {x₀ x₁ : X}
    (hx₀ : M.reference {x₀} ≠ 0) (hx₁ : M.reference {x₁} ≠ 0) :
    dist x₀ x₁ < Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h) := by
  by_contra! hge
  set B := Real.pi * Real.sqrt ((N - 1) / K) with hB
  set θ := thetaLambda K Λ h (dist x₀ x₁) with hθ_def
  have hθ : B ≤ θ := by
    rw [hθ_def, thetaLambda_of_nonneg hK.le]
    refine le_max_of_le_right ?_
    rw [le_sub_iff_add_le, inv_mul_eq_div, le_div_iff₀ hΛ]
    linarith
  have hB0 : 0 ≤ B := by positivity
  have hcrit : (N - 1) * Real.pi ^ 2 ≤ K * θ ^ 2 := by
    have h1 : B ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hB0 hθ 2
    have h2 : B ^ 2 = Real.pi ^ 2 * ((N - 1) / K) := by
      rw [hB, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hK.le)]
    have h3 : K * B ^ 2 = (N - 1) * Real.pi ^ 2 := by
      rw [h2]
      field_simp
    nlinarith
  have hfin (z : X) : M.reference {z} ≠ ∞ := (M.finite_bounded _ Bornology.isBounded_singleton).ne
  obtain ⟨μ₀, hμ₀, hb₀, hac₀⟩ :=
    TauCeti.WassersteinSpace.exists_coe_eq_cond (p := 2) (measurableSet_singleton x₀)
      Bornology.isBounded_singleton hx₀ (hfin x₀)
  obtain ⟨μ₁, hμ₁, hb₁, hac₁⟩ :=
    TauCeti.WassersteinSpace.exists_coe_eq_cond (p := 2) (measurableSet_singleton x₁)
      Bornology.isBounded_singleton hx₁ (hfin x₁)
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨η, -, hbη, -, hS⟩ := hall (1 / 2) ht
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  have hS_N := hS N le_rfl
  have hη_compl : ((η : ProbabilityMeasure X) : Measure X)
      (((η : ProbabilityMeasure X) : Measure X).support)ᶜ = 0 :=
    Measure.measure_compl_support
  have hm_supp : M.reference ((η : ProbabilityMeasure X) : Measure X).support ≠ ∞ :=
    (M.finite_bounded _ hbη).ne
  refine TauCeti.renyiEntropy_ne_bot_of_measure_compl_eq_zero hN.le hη_compl hm_supp
    (le_bot_iff.mp (hS_N.trans_eq ?_))
  rw [EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]
  have hae₀ : ∀ᵐ z ∂q, z.1 ∈ ({x₀} : Set X) ∧
      ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 < ∞ :=
    hq.measurePreserving_fst.quasiMeasurePreserving.ae
      ((hμ₀ ▸ ae_cond_mem (measurableSet_singleton x₀)).and
        (hac₀.ae_le (Measure.rnDeriv_lt_top _ _)))
  have hae₁ : ∀ᵐ z ∂q, z.2 ∈ ({x₁} : Set X) :=
    hq.measurePreserving_snd.quasiMeasurePreserving.ae
      (hμ₁ ▸ ae_cond_mem (measurableSet_singleton x₁))
  rw [lintegral_congr_ae (g := fun _ ↦ (∞ : ℝ≥0∞)) ?_, lintegral_const, measure_univ, mul_one]
  filter_upwards [hae₀, hae₁] with z ⟨hz₀, hρ⟩ hz₁
  rw [Set.mem_singleton_iff] at hz₀ hz₁
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hne : ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N⁻¹) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨-, hneg⟩ | ⟨htop, -⟩)
    · linarith [inv_pos.mpr hN0]
    · exact hρ.ne htop
  have hz : dist z.1 z.2 = dist x₀ x₁ := by rw [hz₀, hz₁]
  rw [hz, ← hθ_def, TauCeti.distortionTau_eq_top_of_le hN hcrit, ENNReal.top_mul hne, top_add]

/-- **Finite-space strict rough Bonnet–Myers diameter bound** (Lemma 5 (2), V7 L609–612). -/
theorem roughLambdaCDGen_diam_lt_of_fintype [Fintype X] [Nonempty X]
    {M : TauCeti.MetricMeasureSpace X} (hsupp : M.support = Set.univ)
    {Λ h K N : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hN : 1 < N)
    (hCD : RoughLambdaCDGen M Λ h K N) :
    Metric.diam (Set.univ : Set X) < Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h) := by
  have : DiscreteTopology X := Finite.instDiscreteTopology
  have hatom (x : X) : M.reference {x} ≠ 0 :=
    ((M.mem_support_iff x).mp (hsupp ▸ mem_univ x) {x}
      ((isOpen_discrete {x}).mem_nhds rfl)).ne'
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (X × X))
    (fun p ↦ dist p.1 p.2) Finset.univ_nonempty
  have hdiam : Metric.diam (Set.univ : Set X) ≤ dist p.1 p.2 :=
    Metric.diam_le_of_forall_dist_le dist_nonneg
      fun x _ y _ ↦ hp (x, y) (Finset.mem_univ _)
  exact hdiam.trans_lt
    (roughLambdaCDGen_dist_lt_of_atoms hΛ hK hN hCD (hatom p.1) (hatom p.2))

end LambdaGen

/-- **Uniform two-point failure clause** (Lemma 5 (2), V7 L607–608 & L645, `ALERT-2`): on the
uniform two-point space of diameter `D > Λ h`, weak `(Λ, h)-CD(K, N)` fails once
`K ≥ (N - 1) π² / (Λ⁻¹ D - h)²` (`1 < N`, `1 ≤ Λ`). -/
theorem symTwoPoint_not_roughLambdaCDGen {D Λ h K N : ℝ} (hD : 0 < D) (hΛ : 1 ≤ Λ)
    (hN : 1 < N) (hΛh : Λ * h < D)
    (hK : (N - 1) * Real.pi ^ 2 / (Λ⁻¹ * D - h) ^ 2 ≤ K) :
    ¬ RoughLambdaCDGen (symTwoPointMMS D) Λ h K N := by
  intro hCD
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hgap : 0 < Λ⁻¹ * D - h := by
    rw [sub_pos, inv_mul_eq_div, lt_div_iff₀ hΛ0]
    linarith
  have hN1 : 0 < N - 1 := sub_pos.mpr hN
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hatom (x : TwoPointSpace D) : (symTwoPointMMS D).reference {x} ≠ 0 := by
    rw [symTwoPointMMS, asymTwoPointMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact (asymTwoPointMeasure_pos D (1 / 2) x).ne'
  have hlt := roughLambdaCDGen_dist_lt_of_atoms hΛ0 hKpos hN hCD
    (hatom (twoPt₀ D)) (hatom (twoPt₁ D))
  rw [dist_twoPt₀_twoPt₁ hD] at hlt
  set g := Λ⁻¹ * D - h with hg
  have h1 : (N - 1) * Real.pi ^ 2 ≤ K * g ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at hK
  have h2 : (N - 1) / K ≤ (g / Real.pi) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hKpos (by positivity)]
    linarith
  have hsq : Real.sqrt ((N - 1) / K) ≤ g / Real.pi :=
    Real.sqrt_le_iff.mpr ⟨div_nonneg hgap.le Real.pi_pos.le, h2⟩
  have hπ : Real.pi * Real.sqrt ((N - 1) / K) ≤ g := (le_div_iff₀' Real.pi_pos).mp hsq
  have hle : Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h) ≤ D := by
    calc Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h) ≤ Λ * (g + h) :=
          mul_le_mul_of_nonneg_left (by linarith) hΛ0.le
      _ = D := by rw [hg, sub_add_cancel, mul_inv_cancel_left₀ hΛ0.ne']
  linarith

/-! ### 5. Lemma 5 (1): Finite Bi-Lipschitz Transfer for $K \ge 0$ -/

/-- The distortion coefficient `τ_{K, N}^{(t)}(θ)` (`1 ≤ N`, `t ∈ [0, 1]`) depends on `(K, θ)`
only through `K θ²`. -/
theorem distortionTau_congr_mul_sq {K K' N t θ θ' : ℝ} (hN : 1 ≤ N) (ht : t ∈ Icc (0 : ℝ) 1)
    (hKθ : K * θ ^ 2 = K' * θ' ^ 2) :
    TauCeti.distortionTau K N t θ = TauCeti.distortionTau K' N t θ' := by
  rcases lt_or_eq_of_le hN with hN1 | rfl
  · by_cases hc : (N - 1) * Real.pi ^ 2 ≤ K * θ ^ 2
    · have hc' : (N - 1) * Real.pi ^ 2 ≤ K' * θ' ^ 2 := hKθ ▸ hc
      rw [TauCeti.distortionTau_eq_top_of_le hN1 hc, TauCeti.distortionTau_eq_top_of_le hN1 hc']
    · push Not at hc
      have hc' : K' * θ' ^ 2 < (N - 1) * Real.pi ^ 2 := hKθ ▸ hc
      rw [TauCeti.distortionTau_of_one_lt hN1 hc, TauCeti.distortionTau_of_one_lt hN1 hc']
      have hσ : TauCeti.distortionSigma K (N - 1) t θ = TauCeti.distortionSigma K' (N - 1) t θ' :=
        le_antisymm (TauCeti.distortionSigma_mono ht.1 ht.2 (by rw [hKθ]))
          (TauCeti.distortionSigma_mono ht.1 ht.2 (by rw [hKθ]))
      rw [hσ]
  · by_cases hc : 0 < K * θ ^ 2
    · have hc' : 0 < K' * θ' ^ 2 := hKθ ▸ hc
      rw [TauCeti.distortionTau_one_eq_top_of_pos hc, TauCeti.distortionTau_one_eq_top_of_pos hc']
    · push Not at hc
      have hc' : K' * θ' ^ 2 ≤ 0 := hKθ ▸ hc
      rw [TauCeti.distortionTau_one_of_nonpos hc, TauCeti.distortionTau_one_of_nonpos hc']

/-- Exact curvature-distance scaling of the distortion coefficient:
`τ_{K/α², N}^{(s)}(α θ) = τ_{K, N}^{(s)}(θ)` for `α ≠ 0`, `1 ≤ N`, `s ∈ [0, 1]`. -/
theorem distortionTau_div_sq_mul_eq {K α N s θ : ℝ} (hα : α ≠ 0) (hN : 1 ≤ N)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.distortionTau (K / α ^ 2) N s (α * θ) = TauCeti.distortionTau K N s θ := by
  refine distortionTau_congr_mul_sq hN hs ?_
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hα)]
  ring

section FiniteTransfer

variable {X Y : Type*}
  [Nonempty X] [Fintype X] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [DiscreteMeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BoundedSpace X]
  [Nonempty Y] [Fintype Y] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [DiscreteMeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BoundedSpace Y]

omit [Nonempty X] [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [BoundedSpace X] [Nonempty Y] [MetricSpace Y] [BorelSpace Y] [CompleteSpace Y]
  [SecondCountableTopology Y] [BoundedSpace Y] in
private theorem rnDeriv_map_equiv_symm_apply (m_X : Measure X) (m_Y : Measure Y)
    [IsFiniteMeasure m_X] [IsFiniteMeasure m_Y]
    (hm_X : ∀ x : X, 0 < m_X {x}) (e : X ≃ Y) (he_mass : ∀ x : X, m_Y {e x} = m_X {x})
    (ν : Measure Y) [IsProbabilityMeasure ν] (x : X) :
    ν.rnDeriv m_Y (e x) = (ν.map e.symm).rnDeriv m_X x := by
  have hm_Y : ∀ y : Y, 0 < m_Y {y} := fun y ↦ by
    rw [← e.apply_symm_apply y, he_mass]
    exact hm_X (e.symm y)
  have hes : Measurable e.symm := measurable_of_countable e.symm
  have hpre : e.symm ⁻¹' ({x} : Set X) = {e x} := by
    ext y
    simp [Equiv.symm_apply_eq]
  rw [(finite_discrete_entropies m_Y ν hm_Y).2.1, (finite_discrete_entropies m_X _ hm_X).2.1,
    Measure.map_apply hes (measurableSet_singleton x), hpre, he_mass]

omit [Nonempty X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [BoundedSpace X] [Nonempty Y] [BorelSpace Y] [CompleteSpace Y]
  [SecondCountableTopology Y] [BoundedSpace Y] in
private theorem transfer_lintegral_le (m_X : Measure X) (m_Y : Measure Y)
    [IsFiniteMeasure m_X] [IsFiniteMeasure m_Y]
    (hm_X : ∀ x : X, 0 < m_X {x}) (e : X ≃ Y) (he_mass : ∀ x : X, m_Y {e x} = m_X {x})
    {α β h K N' t : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hh : 0 ≤ h) (hK : 0 ≤ K) (hN' : 1 ≤ N')
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hup : ∀ x₁ x₂ : X, dist (e x₁) (e x₂) ≤ β * dist x₁ x₂)
    (ν₀ ν₁ : Measure Y) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (q : Measure (X × X)) :
    ∫⁻ z, (TauCeti.distortionTau (K / α ^ 2) N' (1 - t)
          (thetaLambda (K / α ^ 2) (β / α) (β * h) (dist z.1 z.2)) *
          ν₀.rnDeriv m_Y z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau (K / α ^ 2) N' t
          (thetaLambda (K / α ^ 2) (β / α) (β * h) (dist z.1 z.2)) *
          ν₁.rnDeriv m_Y z.2 ^ (-N'⁻¹)) ∂(q.map (Prod.map e e)) ≤
      ∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
          (ν₀.map e.symm).rnDeriv m_X z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
          (ν₁.map e.symm).rnDeriv m_X z.2 ^ (-N'⁻¹)) ∂q := by
  have hK' : 0 ≤ K / α ^ 2 := div_nonneg hK (sq_nonneg α)
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  refine lintegral_mono fun z ↦ ?_
  simp only [Prod.map_fst, Prod.map_snd]
  rw [rnDeriv_map_equiv_symm_apply m_X m_Y hm_X e he_mass ν₀ z.1,
    rnDeriv_map_equiv_symm_apply m_X m_Y hm_X e he_mass ν₁ z.2]
  have hθ0 : 0 ≤ thetaLambda (K / α ^ 2) (β / α) (β * h) (dist (e z.1) (e z.2)) := by
    rw [thetaLambda_of_nonneg hK']
    exact le_max_left _ _
  have hθle : thetaLambda (K / α ^ 2) (β / α) (β * h) (dist (e z.1) (e z.2)) ≤
      α * roughTheta K h (dist z.1 z.2) := by
    rw [thetaLambda_of_nonneg hK', roughTheta_of_nonneg hK]
    refine max_le (mul_nonneg hα.le (le_max_right _ _)) ?_
    exact (v7_lambda_theta_scale_le hα hαβ hh (hup z.1 z.2)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hα.le)
  have hτ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      TauCeti.distortionTau (K / α ^ 2) N' s
          (thetaLambda (K / α ^ 2) (β / α) (β * h) (dist (e z.1) (e z.2))) ≤
        TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) := by
    calc TauCeti.distortionTau (K / α ^ 2) N' s
          (thetaLambda (K / α ^ 2) (β / α) (β * h) (dist (e z.1) (e z.2)))
        ≤ TauCeti.distortionTau (K / α ^ 2) N' s (α * roughTheta K h (dist z.1 z.2)) :=
          distortionTau_mono_theta hK' hN' hs hθ0 hθle
      _ = TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) :=
          distortionTau_div_sq_mul_eq hα.ne' hN' hs
  have hs₀ : (1 - t) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  gcongr
  · exact hτ _ hs₀
  · exact hτ _ ht

/-- **Lemma 5 (1), weak form** (`lem:bilipschitz-rough-cd-transfer`, V7 L604–605 & L616–638):
if `e : X ≃ Y` is a weight-preserving bijection between finite metric-measure spaces with
`α d_X ≤ d_Y ∘ e ≤ β d_X` (`0 < α ≤ β`), then weak `h-CD(K, N)` on `X` (`0 ≤ K`, `1 ≤ N`,
`0 ≤ h`) transfers to weak `(β / α, β h)-CD(K / α², N)` on `Y`. -/
theorem lem_bilipschitz_rough_cd_transfer_weak
    (M_X : TauCeti.MetricMeasureSpace X) (M_Y : TauCeti.MetricMeasureSpace Y)
    (hm_X : ∀ x : X, 0 < M_X.reference {x})
    (e : X ≃ Y) (he_mass : ∀ x : X, M_Y.reference {e x} = M_X.reference {x})
    {α β h K N : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hh : 0 ≤ h) (hK : 0 ≤ K) (hN : 1 ≤ N)
    (hlow : ∀ x₁ x₂ : X, α * dist x₁ x₂ ≤ dist (e x₁) (e x₂))
    (hup : ∀ x₁ x₂ : X, dist (e x₁) (e x₂) ≤ β * dist x₁ x₂)
    (hCD : RoughCD M_X h K N) :
    RoughLambdaCDGen M_Y (β / α) (β * h) (K / α ^ 2) N := by
  have : IsFiniteMeasure M_X.reference := ⟨M_X.finite_bounded _ BoundedSpace.bounded_univ⟩
  have : IsFiniteMeasure M_Y.reference := ⟨M_Y.finite_bounded _ BoundedSpace.bounded_univ⟩
  have hβ : 0 < β := hα.trans_le hαβ
  have hm_Y : ∀ y : Y, 0 < M_Y.reference {y} := fun y ↦ by
    rw [← e.apply_symm_apply y, he_mass]
    exact hm_X (e.symm y)
  have he : Measurable e := measurable_of_countable e
  have hes : Measurable e.symm := measurable_of_countable e.symm
  have hee : Measurable (Prod.map e e) := he.prodMap he
  have hmap_left_inv : ∀ μ : TauCeti.WassersteinSpace 2 Y,
      mapFiniteWasserstein e (mapFiniteWasserstein e.symm μ) = μ := by
    intro μ
    apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_mapFiniteWasserstein, coe_mapFiniteWasserstein, Measure.map_map he hes,
      e.self_comp_symm, Measure.map_id]
  have hdist_inv : ∀ y₁ y₂ : Y, dist (e.symm y₁) (e.symm y₂) ≤ α⁻¹ * dist y₁ y₂ := by
    intro y₁ y₂
    have h1 := hlow (e.symm y₁) (e.symm y₂)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    rw [inv_mul_eq_div, le_div_iff₀ hα]
    linarith
  intro μ₀ μ₁ _ _ _ _
  have hac₀_X := (finite_discrete_entropies M_X.reference
    ((mapFiniteWasserstein e.symm μ₀ : ProbabilityMeasure X) : Measure X) hm_X).1
  have hac₁_X := (finite_discrete_entropies M_X.reference
    ((mapFiniteWasserstein e.symm μ₁ : ProbabilityMeasure X) : Measure X) hm_X).1
  have hb₀_X : Bornology.IsBounded
      ((mapFiniteWasserstein e.symm μ₀ : ProbabilityMeasure X) : Measure X).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  have hb₁_X : Bornology.IsBounded
      ((mapFiniteWasserstein e.symm μ₁ : ProbabilityMeasure X) : Measure X).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  obtain ⟨q, hq, hall⟩ := hCD hac₀_X hac₁_X hb₀_X hb₁_X
  have hqY : TauCeti.IsCoupling (q.map (Prod.map e e))
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
    refine ⟨?_, ?_⟩
    · change (q.map (Prod.map e e)).map Prod.fst = _
      rw [Measure.map_map measurable_fst hee]
      have hcomp : Prod.fst ∘ Prod.map e e = e ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map he measurable_fst]
      change Measure.map e q.fst = _
      rw [hq.fst_eq, coe_mapFiniteWasserstein, Measure.map_map he hes, e.self_comp_symm,
        Measure.map_id]
    · change (q.map (Prod.map e e)).map Prod.snd = _
      rw [Measure.map_map measurable_snd hee]
      have hcomp : Prod.snd ∘ Prod.map e e = e ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map he measurable_snd]
      change Measure.map e q.snd = _
      rw [hq.snd_eq, coe_mapFiniteWasserstein, Measure.map_map he hes, e.self_comp_symm,
        Measure.map_id]
  refine ⟨q.map (Prod.map e e), hqY, fun t ht ↦ ?_⟩
  obtain ⟨η_X, -, -, hrough_X, hS_X⟩ := hall t ht
  have hd01_inv : dist (mapFiniteWasserstein e.symm μ₀) (mapFiniteWasserstein e.symm μ₁) ≤
      α⁻¹ * dist μ₀ μ₁ :=
    dist_mapFiniteWasserstein_le (inv_pos.mpr hα) hdist_inv μ₀ μ₁
  have hd_left : dist μ₀ (mapFiniteWasserstein e η_X) ≤
      t * (β / α) * dist μ₀ μ₁ + β * h := by
    calc dist μ₀ (mapFiniteWasserstein e η_X)
        = dist (mapFiniteWasserstein e (mapFiniteWasserstein e.symm μ₀))
            (mapFiniteWasserstein e η_X) := by rw [hmap_left_inv μ₀]
      _ ≤ β * dist (mapFiniteWasserstein e.symm μ₀) η_X :=
          dist_mapFiniteWasserstein_le hβ hup _ _
      _ ≤ β * (t * (α⁻¹ * dist μ₀ μ₁) + h) :=
          mul_le_mul_of_nonneg_left
            (by linarith [hrough_X.1, mul_le_mul_of_nonneg_left hd01_inv ht.1]) hβ.le
      _ = t * (β / α) * dist μ₀ μ₁ + β * h := by ring
  have hd_right : dist (mapFiniteWasserstein e η_X) μ₁ ≤
      (1 - t) * (β / α) * dist μ₀ μ₁ + β * h := by
    calc dist (mapFiniteWasserstein e η_X) μ₁
        = dist (mapFiniteWasserstein e η_X)
            (mapFiniteWasserstein e (mapFiniteWasserstein e.symm μ₁)) := by rw [hmap_left_inv μ₁]
      _ ≤ β * dist η_X (mapFiniteWasserstein e.symm μ₁) :=
          dist_mapFiniteWasserstein_le hβ hup _ _
      _ ≤ β * ((1 - t) * (α⁻¹ * dist μ₀ μ₁) + h) :=
          mul_le_mul_of_nonneg_left
            (by linarith [hrough_X.2,
              mul_le_mul_of_nonneg_left hd01_inv (sub_nonneg.mpr ht.2)]) hβ.le
      _ = (1 - t) * (β / α) * dist μ₀ μ₁ + β * h := by ring
  refine ⟨mapFiniteWasserstein e η_X, (finite_discrete_entropies M_Y.reference _ hm_Y).1,
    BoundedSpace.bounded_univ.subset (subset_univ _), ⟨hd_left, hd_right⟩, fun N' hN' ↦ ?_⟩
  have hN'0 : 0 < N' := zero_lt_one.trans_le (hN.trans hN')
  have hS_η : TauCeti.renyiEntropy N' M_Y.reference
      ((mapFiniteWasserstein e η_X : ProbabilityMeasure Y) : Measure Y) =
      TauCeti.renyiEntropy N' M_X.reference ((η_X : ProbabilityMeasure X) : Measure X) := by
    rw [coe_mapFiniteWasserstein]
    exact renyiEntropy_map_equiv_eq hm_X e he_mass _ hN'0
  rw [hS_η]
  have hS := hS_X N' hN'
  simp only [coe_mapFiniteWasserstein] at hS
  refine hS.trans ?_
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact transfer_lintegral_le M_X.reference M_Y.reference hm_X e he_mass hα hαβ hh hK
    (hN.trans hN') ht hup _ _ q

/-- **Lemma 5 (1), strong form** (`lem:bilipschitz-rough-cd-transfer`, V7 L606 & L626–630):
strong `h-CD^s(K, N)` on `X` transfers to strong `(β / α, β h)-CD^s(K / α², N)` on `Y`. -/
theorem lem_bilipschitz_rough_cd_transfer_strong
    (M_X : TauCeti.MetricMeasureSpace X) (M_Y : TauCeti.MetricMeasureSpace Y)
    (hm_X : ∀ x : X, 0 < M_X.reference {x})
    (e : X ≃ Y) (he_mass : ∀ x : X, M_Y.reference {e x} = M_X.reference {x})
    {α β h K N : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hh : 0 ≤ h) (hK : 0 ≤ K) (hN : 1 ≤ N)
    (hlow : ∀ x₁ x₂ : X, α * dist x₁ x₂ ≤ dist (e x₁) (e x₂))
    (hup : ∀ x₁ x₂ : X, dist (e x₁) (e x₂) ≤ β * dist x₁ x₂)
    (hCDs : RoughCDs M_X h K N) :
    RoughLambdaCDsGen M_Y (β / α) (β * h) (K / α ^ 2) N := by
  have : IsFiniteMeasure M_X.reference := ⟨M_X.finite_bounded _ BoundedSpace.bounded_univ⟩
  have : IsFiniteMeasure M_Y.reference := ⟨M_Y.finite_bounded _ BoundedSpace.bounded_univ⟩
  have hβ : 0 < β := hα.trans_le hαβ
  have hm_Y : ∀ y : Y, 0 < M_Y.reference {y} := fun y ↦ by
    rw [← e.apply_symm_apply y, he_mass]
    exact hm_X (e.symm y)
  have he : Measurable e := measurable_of_countable e
  have hes : Measurable e.symm := measurable_of_countable e.symm
  have hee : Measurable (Prod.map e e) := he.prodMap he
  have hmap_left_inv : ∀ μ : TauCeti.WassersteinSpace 2 Y,
      mapFiniteWasserstein e (mapFiniteWasserstein e.symm μ) = μ := by
    intro μ
    apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_mapFiniteWasserstein, coe_mapFiniteWasserstein, Measure.map_map he hes,
      e.self_comp_symm, Measure.map_id]
  have hdist_inv : ∀ y₁ y₂ : Y, dist (e.symm y₁) (e.symm y₂) ≤ α⁻¹ * dist y₁ y₂ := by
    intro y₁ y₂
    have h1 := hlow (e.symm y₁) (e.symm y₂)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    rw [inv_mul_eq_div, le_div_iff₀ hα]
    linarith
  intro μ₀ μ₁ _ _ _ _
  have hac₀_X := (finite_discrete_entropies M_X.reference
    ((mapFiniteWasserstein e.symm μ₀ : ProbabilityMeasure X) : Measure X) hm_X).1
  have hac₁_X := (finite_discrete_entropies M_X.reference
    ((mapFiniteWasserstein e.symm μ₁ : ProbabilityMeasure X) : Measure X) hm_X).1
  have hb₀_X : Bornology.IsBounded
      ((mapFiniteWasserstein e.symm μ₀ : ProbabilityMeasure X) : Measure X).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  have hb₁_X : Bornology.IsBounded
      ((mapFiniteWasserstein e.symm μ₁ : ProbabilityMeasure X) : Measure X).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  obtain ⟨q, hq, hall⟩ := hCDs hac₀_X hac₁_X hb₀_X hb₁_X
  have hqY : TauCeti.IsCoupling (q.map (Prod.map e e))
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
    refine ⟨?_, ?_⟩
    · change (q.map (Prod.map e e)).map Prod.fst = _
      rw [Measure.map_map measurable_fst hee]
      have hcomp : Prod.fst ∘ Prod.map e e = e ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map he measurable_fst]
      change Measure.map e q.fst = _
      rw [hq.fst_eq, coe_mapFiniteWasserstein, Measure.map_map he hes, e.self_comp_symm,
        Measure.map_id]
    · change (q.map (Prod.map e e)).map Prod.snd = _
      rw [Measure.map_map measurable_snd hee]
      have hcomp : Prod.snd ∘ Prod.map e e = e ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map he measurable_snd]
      change Measure.map e q.snd = _
      rw [hq.snd_eq, coe_mapFiniteWasserstein, Measure.map_map he hes, e.self_comp_symm,
        Measure.map_id]
  refine ⟨q.map (Prod.map e e), hqY, fun t ht ↦ ?_⟩
  obtain ⟨η_X, -, -, hrough_X, hS_X⟩ := hall t ht
  have hd01_inv : dist (mapFiniteWasserstein e.symm μ₀) (mapFiniteWasserstein e.symm μ₁) ≤
      α⁻¹ * dist μ₀ μ₁ :=
    dist_mapFiniteWasserstein_le (inv_pos.mpr hα) hdist_inv μ₀ μ₁
  have hd_left : dist μ₀ (mapFiniteWasserstein e η_X) ≤
      β * dist (mapFiniteWasserstein e.symm μ₀) η_X := by
    calc dist μ₀ (mapFiniteWasserstein e η_X)
        = dist (mapFiniteWasserstein e (mapFiniteWasserstein e.symm μ₀))
            (mapFiniteWasserstein e η_X) := by rw [hmap_left_inv μ₀]
      _ ≤ β * dist (mapFiniteWasserstein e.symm μ₀) η_X :=
          dist_mapFiniteWasserstein_le hβ hup _ _
  have hd_right : dist (mapFiniteWasserstein e η_X) μ₁ ≤
      β * dist η_X (mapFiniteWasserstein e.symm μ₁) := by
    calc dist (mapFiniteWasserstein e η_X) μ₁
        = dist (mapFiniteWasserstein e η_X)
            (mapFiniteWasserstein e (mapFiniteWasserstein e.symm μ₁)) := by rw [hmap_left_inv μ₁]
      _ ≤ β * dist η_X (mapFiniteWasserstein e.symm μ₁) :=
          dist_mapFiniteWasserstein_le hβ hup _ _
  have hstrong : IsStrongLambdaRoughIntermediate (β / α) (β * h) μ₀ μ₁ t
      (mapFiniteWasserstein e η_X) :=
    v7_strong_bilip_sq_le ht.1 ht.2 dist_nonneg dist_nonneg dist_nonneg
      hd_left hd_right hd01_inv hrough_X
  refine ⟨mapFiniteWasserstein e η_X, (finite_discrete_entropies M_Y.reference _ hm_Y).1,
    BoundedSpace.bounded_univ.subset (subset_univ _), hstrong, fun N' hN' ↦ ?_⟩
  have hN'0 : 0 < N' := zero_lt_one.trans_le (hN.trans hN')
  have hS_η : TauCeti.renyiEntropy N' M_Y.reference
      ((mapFiniteWasserstein e η_X : ProbabilityMeasure Y) : Measure Y) =
      TauCeti.renyiEntropy N' M_X.reference ((η_X : ProbabilityMeasure X) : Measure X) := by
    rw [coe_mapFiniteWasserstein]
    exact renyiEntropy_map_equiv_eq hm_X e he_mass _ hN'0
  rw [hS_η]
  have hS := hS_X N' hN'
  simp only [coe_mapFiniteWasserstein] at hS
  refine hS.trans ?_
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact transfer_lintegral_le M_X.reference M_Y.reference hm_X e he_mass hα hαβ hh hK
    (hN.trans hN') ht hup _ _ q

/-- **Lemma 5 (1), bundled form with pushforward reference measure**: if `supp m_X = X` and
`m_Y = e_* m_X`, then weak/strong `h-CD(K, N)` on `X` transfer to weak/strong
`(β / α, β h)-CD(K / α², N)` on `Y`. -/
theorem lem_bilipschitz_rough_cd_transfer
    (M_X : TauCeti.MetricMeasureSpace X) (M_Y : TauCeti.MetricMeasureSpace Y)
    (hsupp : M_X.support = Set.univ)
    (e : X ≃ Y) (hmap : M_Y.reference = M_X.reference.map e)
    {α β h K N : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hh : 0 ≤ h) (hK : 0 ≤ K) (hN : 1 ≤ N)
    (hlow : ∀ x₁ x₂ : X, α * dist x₁ x₂ ≤ dist (e x₁) (e x₂))
    (hup : ∀ x₁ x₂ : X, dist (e x₁) (e x₂) ≤ β * dist x₁ x₂) :
    (RoughCD M_X h K N → RoughLambdaCDGen M_Y (β / α) (β * h) (K / α ^ 2) N) ∧
      (RoughCDs M_X h K N → RoughLambdaCDsGen M_Y (β / α) (β * h) (K / α ^ 2) N) := by
  have : DiscreteTopology X := Finite.instDiscreteTopology
  have hm_X (x : X) : 0 < M_X.reference {x} :=
    (M_X.mem_support_iff x).mp (hsupp ▸ mem_univ x) {x} ((isOpen_discrete {x}).mem_nhds rfl)
  have he_mass (x : X) : M_Y.reference {e x} = M_X.reference {x} := by
    have hpre : e ⁻¹' ({e x} : Set Y) = {x} := by
      ext z
      simp [e.injective.eq_iff]
    rw [hmap, Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _), hpre]
  exact ⟨lem_bilipschitz_rough_cd_transfer_weak M_X M_Y hm_X e he_mass hα hαβ hh hK hN hlow hup,
    lem_bilipschitz_rough_cd_transfer_strong M_X M_Y hm_X e he_mass hα hαβ hh hK hN hlow hup⟩

end FiniteTransfer

end RoughRicciPolytopes

end
