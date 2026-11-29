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

public import RoughRicciPolytopes.RoughTransport.VacuityAndCouplings
public import RoughRicciPolytopes.RoughTransport.RoughBonnetMyers
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Sharp Calibration of Rough Curvature & Bounded-Ratio Broom Obstructions (`W3`)

This module formalizes Section 5.1 (`def:lambda-h-CD`, `thm:sharp-vacuity-calibration`,
`prop:bounded-ratio-calibration`, L1516–1817) of `AlexandrovSpectralPolytopes-2026.tex`:

1. **Multiplicative-Additive $(\Lambda, h)\text{-}\mathsf{CD}(0, N)$ Framework
   (`RoughLambdaCD`, `RoughLambdaCDs`, `roughLambdaCDs_implies_roughLambdaCD_same_scale`)**:
   * Weak and strong $(\Lambda, h)$-rough intermediate points (`IsLambdaRoughIntermediate`,
     `IsStrongLambdaRoughIntermediate`) and curvature-dimension conditions (`RoughLambdaCD`,
     `RoughLambdaCDs`, `def:lambda-h-CD`, L1597–1610).
   * Exact recovery of `RoughCD M h 0 N` and `RoughCDs M h 0 N` at $\Lambda = 1$.
   * Same-scale strong-to-weak implication at $\Lambda = 1$: $|a - t w| \le h$ from
     $(1 - t)a^2 + t b^2 \le t(1 - t)w^2 + h^2$ and $|w - a| \le b$ (L1516–1524), yielding both
     `roughCDs_implies_roughCD_same_scale` and `roughLambdaCDs_implies_roughLambdaCD_same_scale`.
2. **Sharp Vacuity Calibration (`thm_sharp_vacuity_calibration`, Parts 1–4, L1661–1678)**:
   * Part (1): Universal $K \ge 0$ vacuity at $h \ge D$ + exact $X_2$ converse over unfixed $K > 0$
     ($N = 1, K > 0$; $N > 1, K > (N - 1)\pi^2 / (D - h)^2$; Boltzmann $K > 8\log 2 / (D - h)^2$).
   * Part (2): Exact $K = 0$ vacuity thresholds $D / (4\Lambda)$ (weak $(\Lambda, h)\text{-}CD$),
     $D / 4$ (weak $h\text{-}CD(0, N)$ and $h\text{-}\mathrm{Curv} \ge 0$), and $D / 2$ (strong
     $h\text{-}CD^s(0, N)$).
   * Part (3): Strong $D / 2$ sharpness on symmetric two-point space $X_2$.
   * Part (4): Weak $D / (4\Lambda)$ and $D / 4$ sharpness on asymmetric two-point spaces
     $X_{2, \varepsilon}$ as $\varepsilon \downarrow 0$ (testing $t_* = 1 / (4\Lambda^2)$).
3. **Bounded-Mass-Ratio Calibration & Uniform Broom Graphs (`broomGraph`,
   `prop_bounded_ratio_calibration`, Parts 1–2, L1761–1817)**:
   * Part (1): Exact uniform two-point threshold $\kappa_{\mathrm{unif}}^{(2)} = (\sqrt{2} - 1) / 2$
     on $X_2$ ($\rho_{\mathrm{vol}} = 1$).
   * Part (2): Connected uniform-measure broom graphs $\mathrm{Br}_{2q, M}$ (`N_V = 2q + M`,
     `2q - 1` handle edges + `M` bristle edges of length $D / (2q)$, $\operatorname{diam} = D$,
     $\rho_{\mathrm{vol}} = 1$ identically), refuting both weak $h\text{-}\mathsf{CD}(0, N)$ and
     $h\text{-}\mathrm{Curv} \ge 0$ for every $h \in (0, D / 4)$ and all $M \ge M_0$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric Topology
open scoped ENNReal NNReal BigOperators Function

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem v3_sharp_calib_weak_quarter_le {D h : ℝ} (hh : D / 4 ≤ h) :
    0 ≤ h - D / 4 := by
  linarith

-- tier: T0
theorem v3_sharp_calib_strong_half_le {D h : ℝ} (hh : D / 2 ≤ h) :
    0 ≤ h - D / 2 := by
  linarith

-- tier: T0
theorem v3_broom_vertices_ge_three {q M : ℕ} (hq : 1 ≤ q) (hM : 1 ≤ M) :
    3 ≤ 2 * q + M := by
  omega

-- tier: T0
theorem v3_broom_pmax_lt_quarter {h D : ℝ} (hD : 0 < D) (hh0 : 0 ≤ h) (hh : h < D / 4) :
    (1 / 4 + h / D) ^ 2 < 1 / 4 := by
  have hdiv_lt : h / D < 1 / 4 := by
    rw [div_lt_iff₀ hD]
    linarith
  have hdiv_nn : 0 ≤ h / D := div_nonneg hh0 hD.le
  nlinarith

-- tier: T0
theorem v3_sqrt_sub_lambda_mul_le {Λ s : ℝ} (hΛ : 1 ≤ Λ) (hs : 0 ≤ s) :
    Real.sqrt s - Λ * s ≤ 1 / (4 * Λ) := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hsq : (Λ * Real.sqrt s) ^ 2 = Λ ^ 2 * s := by
    rw [mul_pow, Real.sq_sqrt hs]
  have hid : 1 / (4 * Λ) - (Real.sqrt s - Λ * s) =
      Λ * (Real.sqrt s - 1 / (2 * Λ)) ^ 2 := by
    field_simp [hΛ_pos.ne']
    nlinarith [hsq]
  have hnn : 0 ≤ Λ * (Real.sqrt s - 1 / (2 * Λ)) ^ 2 :=
    mul_nonneg hΛ_pos.le (sq_nonneg _)
  linarith

-- tier: T0
theorem v3_strong_to_weak_intermediate_alg {t h w a b : ℝ}
    (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) (hh : 0 ≤ h) (hab : |w - a| ≤ b)
    (hquad : (1 - t) * a ^ 2 + t * b ^ 2 ≤ t * (1 - t) * w ^ 2 + h ^ 2) :
    |a - t * w| ≤ h := by
  have hab_sq : (w - a) ^ 2 ≤ b ^ 2 := by
    have h1 := sq_abs (w - a)
    nlinarith [abs_nonneg (w - a)]
  have hstep : (a - t * w) ^ 2 + t * (1 - t) * w ^ 2 ≤
      (1 - t) * a ^ 2 + t * b ^ 2 := by
    have hid : (a - t * w) ^ 2 + t * (1 - t) * w ^ 2 =
        (1 - t) * a ^ 2 + t * (w - a) ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hab_sq ht0]
  have hle_sq : |a - t * w| ^ 2 ≤ h ^ 2 := by
    rw [sq_abs]
    linarith
  nlinarith [abs_nonneg (a - t * w)]

-- tier: T0
theorem v3_unif_two_pt_quadratic_eq :
    let κ : ℝ := (Real.sqrt 2 - 1) / 2
    4 * κ ^ 2 + 4 * κ = 1 := by
  dsimp only
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  nlinarith

-- tier: T0
theorem v3_unif_two_pt_quadratic_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    let κ : ℝ := (Real.sqrt 2 - 1) / 2
    0 ≤ -(w ^ 2) / 2 + 2 * κ * w + 2 * κ ^ 2 := by
  dsimp only
  set κ : ℝ := (Real.sqrt 2 - 1) / 2
  have hκ_eq : 4 * κ ^ 2 + 4 * κ = 1 := v3_unif_two_pt_quadratic_eq
  have hκ_nn : 0 ≤ κ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    dsimp only [κ]
    linarith
  have hrewrite : -(w ^ 2) / 2 + 2 * κ * w + 2 * κ ^ 2 =
      (1 - w ^ 2) / 2 + 2 * κ * (w - 1) + (4 * κ ^ 2 + 4 * κ - 1) / 2 := by ring
  rw [hrewrite, hκ_eq]
  have hfac : (1 - w ^ 2) / 2 + 2 * κ * (w - 1) + (1 - 1) / 2 =
      (1 - w) * ((1 + w) / 2 - 2 * κ) := by ring
  rw [hfac]
  have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hright : 0 ≤ (1 + w) / 2 - 2 * κ := by
    dsimp only [κ]
    linarith
  exact mul_nonneg (by linarith) hright

/-! ### 2. Multiplicative-Additive $(\Lambda, h)\text{-}\mathsf{CD}(0, N)$ & Same-Scale Bridge -/

/-- Weak $(\Lambda, h)$-rough $t$-intermediate point (`def:lambda-h-CD`, L1601–1602):
$d(x_0, x_t) \le t\,\Lambda\,d(x_0, x_1) + h$ and
$d(x_t, x_1) \le (1 - t)\,\Lambda\,d(x_0, x_1) + h$. -/
def IsLambdaRoughIntermediate {X : Type*} [PseudoMetricSpace X]
    (Λ h : ℝ) (x₀ x₁ : X) (t : ℝ) (xₜ : X) : Prop :=
  dist x₀ xₜ ≤ t * Λ * dist x₀ x₁ + h ∧
    dist xₜ x₁ ≤ (1 - t) * Λ * dist x₀ x₁ + h

/-- Strong $(\Lambda, h)$-rough $t$-intermediate point (`def:lambda-h-CD`, L1607):
$(1 - t)\,d(x_0, x_t)^2 + t\,d(x_t, x_1)^2 \le \Lambda^2\,t(1 - t)\,d(x_0, x_1)^2 + h^2$. -/
def IsStrongLambdaRoughIntermediate {X : Type*} [PseudoMetricSpace X]
    (Λ h : ℝ) (x₀ x₁ : X) (t : ℝ) (xₜ : X) : Prop :=
  (1 - t) * dist x₀ xₜ ^ 2 + t * dist xₜ x₁ ^ 2 ≤
    Λ ^ 2 * t * (1 - t) * dist x₀ x₁ ^ 2 + h ^ 2

theorem isLambdaRoughIntermediate_one_iff {X : Type*} [PseudoMetricSpace X]
    (h : ℝ) (x₀ x₁ : X) (t : ℝ) (xₜ : X) :
    IsLambdaRoughIntermediate 1 h x₀ x₁ t xₜ ↔ IsRoughIntermediate h x₀ x₁ t xₜ := by
  simp [IsLambdaRoughIntermediate, IsRoughIntermediate]

theorem isStrongLambdaRoughIntermediate_one_iff {X : Type*} [PseudoMetricSpace X]
    (h : ℝ) (x₀ x₁ : X) (t : ℝ) (xₜ : X) :
    IsStrongLambdaRoughIntermediate 1 h x₀ x₁ t xₜ ↔ IsStrongRoughIntermediate h x₀ x₁ t xₜ := by
  simp [IsStrongLambdaRoughIntermediate, IsStrongRoughIntermediate]

/-- **Same-Scale Strong-to-Weak Metric Inequality (`AlexandrovSpectralPolytopes-2026.tex`
L1516–1524)**: every strong $h$-rough $t$-intermediate point ($h \ge 0$, $t \in [0, 1]$) satisfies
$|d(x_0, x_t) - t\,d(x_0, x_1)| \le h$ and $|d(x_t, x_1) - (1 - t)\,d(x_0, x_1)| \le h$, and is
therefore a weak $h$-rough $t$-intermediate point at the exact same scale $h$. -/
theorem isStrongRoughIntermediate_abs_sub_le {X : Type*} [PseudoMetricSpace X]
    {h t : ℝ} (hh : 0 ≤ h) (ht : t ∈ Icc (0 : ℝ) 1) {x₀ x₁ xₜ : X}
    (hs : IsStrongRoughIntermediate h x₀ x₁ t xₜ) :
    |dist x₀ xₜ - t * dist x₀ x₁| ≤ h ∧
      |dist xₜ x₁ - (1 - t) * dist x₀ x₁| ≤ h := by
  have hab₁ : |dist x₀ x₁ - dist x₀ xₜ| ≤ dist xₜ x₁ := by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have htri := dist_triangle x₀ xₜ x₁
      linarith
    · have htri := dist_triangle x₀ x₁ xₜ
      rw [dist_comm x₁ xₜ] at htri
      linarith
  have h1 : |dist x₀ xₜ - t * dist x₀ x₁| ≤ h :=
    v3_strong_to_weak_intermediate_alg ht.1 ht.2 hh hab₁ hs
  have hs_sym : IsStrongRoughIntermediate h x₁ x₀ (1 - t) xₜ := by
    unfold IsStrongRoughIntermediate at hs ⊢
    rw [dist_comm x₁ xₜ, dist_comm xₜ x₀, dist_comm x₁ x₀]
    linarith
  have hab₂ : |dist x₁ x₀ - dist x₁ xₜ| ≤ dist xₜ x₀ := by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have htri := dist_triangle x₁ xₜ x₀
      linarith
    · have htri := dist_triangle x₁ x₀ xₜ
      rw [dist_comm x₀ xₜ] at htri
      linarith
  have h2 : |dist x₁ xₜ - (1 - t) * dist x₁ x₀| ≤ h :=
    v3_strong_to_weak_intermediate_alg (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1) hh hab₂ hs_sym
  rw [dist_comm x₁ xₜ, dist_comm x₁ x₀] at h2
  exact ⟨h1, h2⟩

theorem IsStrongRoughIntermediate.toIsRoughIntermediate {X : Type*} [PseudoMetricSpace X]
    {h t : ℝ} (hh : 0 ≤ h) (ht : t ∈ Icc (0 : ℝ) 1) {x₀ x₁ xₜ : X}
    (hs : IsStrongRoughIntermediate h x₀ x₁ t xₜ) :
    IsRoughIntermediate h x₀ x₁ t xₜ := by
  obtain ⟨h1, h2⟩ := isStrongRoughIntermediate_abs_sub_le hh ht hs
  exact ⟨sub_le_iff_le_add'.mp (abs_le.mp h1).2, sub_le_iff_le_add'.mp (abs_le.mp h2).2⟩

section LambdaRoughCD

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **Weak Multiplicative-Additive $(\Lambda, h)\text{-}\mathsf{CD}(0, N)$ Condition
(`def:lambda-h-CD`, `AlexandrovSpectralPolytopes-2026.tex` L1597–1604)**:
for all $\nu_0, \nu_1 \in \mathcal{P}_\infty(M, d, m)$ and $t \in [0, 1]$, there exists
$\eta_t \in \mathcal{P}_\infty(M, d, m)$ satisfying
$d_W(\nu_0, \eta_t) \le t\,\Lambda\,d_W(\nu_0, \nu_1) + h$,
$d_W(\eta_t, \nu_1) \le (1 - t)\,\Lambda\,d_W(\nu_0, \nu_1) + h$, and
$S_{N'}(\eta_t \mid m) \le (1 - t) S_{N'}(\nu_0 \mid m) + t S_{N'}(\nu_1 \mid m)$ for all
$N' \ge N$. -/
def RoughLambdaCD (M : TauCeti.MetricMeasureSpace X) (Λ h N : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ η : TauCeti.WassersteinSpace 2 X,
        ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
        Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
        IsLambdaRoughIntermediate Λ h μ₀ μ₁ t η ∧
        ∀ N' ≥ N,
          TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
            ((1 - t : ℝ) : EReal) *
              TauCeti.renyiEntropy N' M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) +
            ((t : ℝ) : EReal) *
              TauCeti.renyiEntropy N' M.reference ((μ₁ : ProbabilityMeasure X) : Measure X)

/-- **Strong Multiplicative-Additive $(\Lambda, h)\text{-}\mathsf{CD}^s(0, N)$ Condition
(`def:lambda-h-CD`, `AlexandrovSpectralPolytopes-2026.tex` L1605–1608)**. -/
def RoughLambdaCDs (M : TauCeti.MetricMeasureSpace X) (Λ h N : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ η : TauCeti.WassersteinSpace 2 X,
        ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
        Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
        IsStrongLambdaRoughIntermediate Λ h μ₀ μ₁ t η ∧
        ∀ N' ≥ N,
          TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
            ((1 - t : ℝ) : EReal) *
              TauCeti.renyiEntropy N' M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) +
            ((t : ℝ) : EReal) *
              TauCeti.renyiEntropy N' M.reference ((μ₁ : ProbabilityMeasure X) : Measure X)

private theorem renyi_convex_rhs_eq_distortionTau_zero
    {M : TauCeti.MetricMeasureSpace X} {ν₀ ν₁ : Measure X}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hac₀ : ν₀ ≪ M.reference) (hac₁ : ν₁ ≪ M.reference)
    {q : Measure (X × X)} (hq : TauCeti.IsCoupling q ν₀ ν₁)
    {h N' t : ℝ} (hN' : 0 < N') (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' M.reference ν₀ +
        ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' M.reference ν₁ =
      -((∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (roughTheta 0 h (dist z.1 z.2)) *
          ν₀.rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (roughTheta 0 h (dist z.1 z.2)) *
          ν₁.rnDeriv M.reference z.2 ^ (-N'⁻¹)) ∂q : ℝ≥0∞) : EReal) := by
  have : ν₀.HaveLebesgueDecomposition M.reference :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite ν₀ M.reference
  have : ν₁.HaveLebesgueDecomposition M.reference :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite ν₁ M.reference
  rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN' hac₀,
    TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN' hac₁,
    lintegral_distortionTau_zero_eq hq h N' t,
    EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr ht.2) ht.1]

/-- At $\Lambda = 1$ (`1 ≤ N`), `RoughLambdaCD M 1 h N` is logically equivalent to
`RoughCD M h 0 N` (`def:lambda-h-CD`, L1609). -/
theorem roughLambdaCD_one_iff_roughCD_zero (M : TauCeti.MetricMeasureSpace X)
    {h N : ℝ} (hN : 1 ≤ N) :
    RoughLambdaCD M 1 h N ↔ RoughCD M h 0 N := by
  constructor
  · intro hLCD μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
    set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
    set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
    refine ⟨ν₀.prod ν₁, TauCeti.isCoupling_prod ν₀ ν₁, fun t ht ↦ ?_⟩
    obtain ⟨η, hacη, hbη, hrough, hS⟩ := hLCD hac₀ hac₁ hb₀ hb₁ t ht
    refine ⟨η, hacη, hbη, (isLambdaRoughIntermediate_one_iff h μ₀ μ₁ t η).mp hrough,
      fun N' hN' ↦ ?_⟩
    rw [← renyi_convex_rhs_eq_distortionTau_zero hac₀ hac₁ (TauCeti.isCoupling_prod ν₀ ν₁)
      (zero_lt_one.trans_le (hN.trans hN')) ht]
    exact hS N' hN'
  · intro hCD μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ t ht
    obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
    obtain ⟨η, hacη, hbη, hrough, hS⟩ := hall t ht
    refine ⟨η, hacη, hbη, (isLambdaRoughIntermediate_one_iff h μ₀ μ₁ t η).mpr hrough,
      fun N' hN' ↦ ?_⟩
    rw [renyi_convex_rhs_eq_distortionTau_zero hac₀ hac₁ hq
      (zero_lt_one.trans_le (hN.trans hN')) ht]
    exact hS N' hN'

/-- At $\Lambda = 1$ (`1 ≤ N`), `RoughLambdaCDs M 1 h N` is logically equivalent to
`RoughCDs M h 0 N` (`def:lambda-h-CD`, L1609). -/
theorem roughLambdaCDs_one_iff_roughCDs_zero (M : TauCeti.MetricMeasureSpace X)
    {h N : ℝ} (hN : 1 ≤ N) :
    RoughLambdaCDs M 1 h N ↔ RoughCDs M h 0 N := by
  constructor
  · intro hLCDs μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
    set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
    set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
    refine ⟨ν₀.prod ν₁, TauCeti.isCoupling_prod ν₀ ν₁, fun t ht ↦ ?_⟩
    obtain ⟨η, hacη, hbη, hstrong, hS⟩ := hLCDs hac₀ hac₁ hb₀ hb₁ t ht
    refine ⟨η, hacη, hbη, (isStrongLambdaRoughIntermediate_one_iff h μ₀ μ₁ t η).mp hstrong,
      fun N' hN' ↦ ?_⟩
    rw [← renyi_convex_rhs_eq_distortionTau_zero hac₀ hac₁ (TauCeti.isCoupling_prod ν₀ ν₁)
      (zero_lt_one.trans_le (hN.trans hN')) ht]
    exact hS N' hN'
  · intro hCDs μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ t ht
    obtain ⟨q, hq, hall⟩ := hCDs hac₀ hac₁ hb₀ hb₁
    obtain ⟨η, hacη, hbη, hstrong, hS⟩ := hall t ht
    refine ⟨η, hacη, hbη, (isStrongLambdaRoughIntermediate_one_iff h μ₀ μ₁ t η).mpr hstrong,
      fun N' hN' ↦ ?_⟩
    rw [renyi_convex_rhs_eq_distortionTau_zero hac₀ hac₁ hq
      (zero_lt_one.trans_le (hN.trans hN')) ht]
    exact hS N' hN'

/-- **Same-Scale Strong-to-Weak Implication for `RoughCDs → RoughCD`** (`h ≥ 0`, arbitrary
`K, N ∈ ℝ`, `AlexandrovSpectralPolytopes-2026.tex` L1516–1524). -/
theorem roughCDs_implies_roughCD_same_scale {M : TauCeti.MetricMeasureSpace X}
    {h K N : ℝ} (hh : 0 ≤ h) (hCDs : RoughCDs M h K N) :
    RoughCD M h K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, hall⟩ := hCDs hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq, fun t ht ↦ ?_⟩
  obtain ⟨η, hacη, hbη, hstrong, hS⟩ := hall t ht
  exact ⟨η, hacη, hbη, hstrong.toIsRoughIntermediate hh ht, hS⟩

/-- **Same-Scale Strong-to-Weak Implication at $\Lambda = 1$
(`roughLambdaCDs_implies_roughLambdaCD_same_scale`, L1516–1524)**:
`RoughLambdaCDs M 1 h N → RoughLambdaCD M 1 h N` for every `0 ≤ h` and `N ∈ ℝ`. -/
theorem roughLambdaCDs_implies_roughLambdaCD_same_scale {M : TauCeti.MetricMeasureSpace X}
    {h N : ℝ} (hh : 0 ≤ h) (hCDs : RoughLambdaCDs M 1 h N) :
    RoughLambdaCD M 1 h N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ t ht
  obtain ⟨η, hacη, hbη, hstrong, hS⟩ := hCDs hac₀ hac₁ hb₀ hb₁ t ht
  have hs1 : IsStrongRoughIntermediate h μ₀ μ₁ t η :=
    (isStrongLambdaRoughIntermediate_one_iff h μ₀ μ₁ t η).mp hstrong
  have hw1 : IsLambdaRoughIntermediate 1 h μ₀ μ₁ t η :=
    (isLambdaRoughIntermediate_one_iff h μ₀ μ₁ t η).mpr (hs1.toIsRoughIntermediate hh ht)
  exact ⟨η, hacη, hbη, hw1, hS⟩

end LambdaRoughCD

/-! ### 3. General Finite-Space Wasserstein & Entropy Helpers -/

section FiniteWassersteinHelpers

/-- Point mass $\delta_x$ as an element of `TauCeti.WassersteinSpace 2 Y`. -/
def diracWasserstein {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (x : Y) : TauCeti.WassersteinSpace 2 Y :=
  TauCeti.WassersteinSpace.mk (Measure.dirac x).toProbabilityMeasure
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x
      (Metric.isBounded_closedBall (x := x) (r := 0))
      (by
        change ∀ᵐ y ∂(Measure.dirac x), y ∈ Metric.closedBall x (0 : ℝ)
        rw [ae_iff]
        change (Measure.dirac x) (Metric.closedBall x (0 : ℝ))ᶜ = 0
        rw [Measure.dirac_apply' x Metric.isClosed_closedBall.measurableSet.compl]
        simp))

@[simp]
theorem coe_diracWasserstein {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (x : Y) :
    ((diracWasserstein x : ProbabilityMeasure Y) : Measure Y) = Measure.dirac x := by
  simp [diracWasserstein]

/-- Squared $2$-Wasserstein distance from a Dirac mass $\delta_{x_0}$ to any probability law $\eta$
on a finite metric space equals $\sum_y \eta(\{y\})\,d(x_0, y)^2$. -/
theorem dist_sq_diracWasserstein_eq_sum {Y : Type*} [Fintype Y] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [DiscreteMeasurableSpace Y]
    (x₀ : Y) (η : TauCeti.WassersteinSpace 2 Y) :
    dist (diracWasserstein x₀) η ^ 2 =
      ∑ y : Y, (((η : ProbabilityMeasure Y) : Measure Y) {y}).toReal * dist x₀ y ^ 2 := by
  set ν := ((η : ProbabilityMeasure Y) : Measure Y)
  have hsum_lint : ∫⁻ y : Y, edist x₀ y ^ (2 : ℝ) ∂ν =
      ENNReal.ofReal (∑ y : Y, (ν {y}).toReal * dist x₀ y ^ 2) := by
    rw [lintegral_fintype]
    have hnn : ∀ y : Y, 0 ≤ (ν {y}).toReal * dist x₀ y ^ 2 :=
      fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top ν {y}),
      mul_comm]
  -- Every coupling `q` of `δ_{x₀}` and `ν` has `z.1 = x₀` `q`-a.e.:
  have hq_integral : ∀ (q : Measure (Y × Y)),
      TauCeti.IsCoupling q (Measure.dirac x₀) ν →
      ∫⁻ z : Y × Y, edist z.1 z.2 ^ (2 : ℝ) ∂q =
        ∫⁻ y : Y, edist x₀ y ^ (2 : ℝ) ∂ν := by
    intro q hq
    have hfst_compl : q ({x₀}ᶜ ×ˢ Set.univ) = 0 := by
      have hm : MeasurableSet ({x₀}ᶜ : Set Y) := MeasurableSet.of_discrete
      have hpre : Prod.fst ⁻¹' ({x₀}ᶜ : Set Y) = {x₀}ᶜ ×ˢ (Set.univ : Set Y) := by
        ext z; simp
      rw [← hpre, ← Measure.fst_apply hm, hq.fst_eq]
      simp [Measure.dirac_apply' x₀ hm]
    have hae_x₀ : ∀ᵐ z : Y × Y ∂q, z.1 = x₀ := by
      rw [ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hfst_compl
      exact ⟨hz, trivial⟩
    have hcongr : ∫⁻ z : Y × Y, edist z.1 z.2 ^ (2 : ℝ) ∂q =
        ∫⁻ z : Y × Y, edist x₀ z.2 ^ (2 : ℝ) ∂q :=
      lintegral_congr_ae (hae_x₀.mono fun z hz ↦ by dsimp only; rw [hz])
    have hf_meas : Measurable fun y : Y ↦ edist x₀ y ^ (2 : ℝ) := measurable_of_countable _
    rw [hcongr, hq.lintegral_comp_snd hf_meas.aemeasurable]
  -- Evaluate `wassersteinEDist 2 (Measure.dirac x₀) ν`:
  have hed_eq : TauCeti.wassersteinEDist 2 (Measure.dirac x₀) ν =
      ENNReal.ofReal (∑ y : Y, (ν {y}).toReal * dist x₀ y ^ 2) ^ (1 / 2 : ℝ) := by
    apply le_antisymm
    · have hprod : TauCeti.IsCoupling ((Measure.dirac x₀).prod ν) (Measure.dirac x₀) ν :=
        TauCeti.isCoupling_prod _ _
      calc TauCeti.wassersteinEDist 2 (Measure.dirac x₀) ν
          ≤ eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) 2 ((Measure.dirac x₀).prod ν) :=
            TauCeti.wassersteinEDist_le hprod 2
        _ = (∫⁻ z : Y × Y, edist z.1 z.2 ^ (2 : ℝ) ∂((Measure.dirac x₀).prod ν)) ^
              (1 / 2 : ℝ) := by
            rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
              measurable_edist.aemeasurable]
            simp [one_div]
        _ = ENNReal.ofReal (∑ y : Y, (ν {y}).toReal * dist x₀ y ^ 2) ^ (1 / 2 : ℝ) := by
            rw [hq_integral _ hprod, hsum_lint]
    · refine TauCeti.le_wassersteinEDist fun q hq ↦ ?_
      rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist.aemeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [hq_integral q hq, hsum_lint]
  have hsum_nn : 0 ≤ ∑ y : Y, (ν {y}).toReal * dist x₀ y ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [TauCeti.WassersteinSpace.dist_def, coe_diracWasserstein, hed_eq,
    ENNReal.ofReal_rpow_of_nonneg hsum_nn (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hsum_nn _),
    ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hsum_nn]
  norm_num

/-- Elementary real lower bound $x \log x \ge -1$ for all $x \ge 0$. -/
theorem real_mul_log_ge_neg_one {x : ℝ} (hx : 0 ≤ x) : -1 ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
    have hrhs : x * (x⁻¹ - 1) = 1 - x := by
      rw [mul_sub, mul_inv_cancel₀ hx_pos.ne', mul_one]
    linarith

/-- On any finite discrete space $Y$ with reference measure $m$ assigning positive finite mass to
every point, every probability measure $\nu$ satisfies $\nu \ll m$, has density
`rnDeriv ν m y = ν {y} / m {y}`, and has explicit finite Rényi and Boltzmann entropies. -/
theorem finite_discrete_entropies {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] (m ν : Measure Y) [IsFiniteMeasure m] [IsProbabilityMeasure ν]
    (hm_pos : ∀ y : Y, 0 < m {y}) :
    ν ≪ m ∧
    (∀ y : Y, ν.rnDeriv m y = ν {y} / m {y}) ∧
    (∀ {N' : ℝ}, 0 < N' →
      TauCeti.renyiEntropy N' m ν =
        -((ENNReal.ofReal
            (∑ y : Y, (ν {y}).toReal * ((ν {y}).toReal / (m {y}).toReal) ^ (-N'⁻¹)) :
          ℝ≥0∞) : EReal)) ∧
    TauCeti.boltzmannEntropy m ν =
      ((∑ y : Y, (m {y}).toReal *
          (((ν {y}).toReal / (m {y}).toReal) *
            Real.log ((ν {y}).toReal / (m {y}).toReal)) : ℝ) : EReal) := by
  classical
  have hac : ν ≪ m := by
    intro S hSm
    have hS_union : S = ⋃ y ∈ Finset.univ.filter (· ∈ S), ({y} : Set Y) := by ext z; simp
    rw [hS_union, measure_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a _ ↦ measurableSet_singleton a)]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hyS : ({y} : Set Y) ⊆ S := Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hy).2
    have hm0 : m {y} = 0 := nonpos_iff_eq_zero.mp ((measure_mono hyS).trans hSm.le)
    exact ((hm_pos y).ne' hm0).elim
  let f : Y → ℝ≥0∞ := fun y ↦ ν {y} / m {y}
  have hf_meas : Measurable f := measurable_of_countable _
  have hfm_cancel : ∀ y : Y, f y * m {y} = ν {y} := fun y ↦
    ENNReal.div_mul_cancel (hm_pos y).ne' (measure_ne_top m {y})
  have hν_wd : ν = m.withDensity f := by
    ext S _
    rw [withDensity_apply _ (DiscreteMeasurableSpace.forall_measurableSet S)]
    have hS_union : S = ⋃ y ∈ Finset.univ.filter (· ∈ S), ({y} : Set Y) := by ext z; simp
    have hrest : ∫⁻ y in S, f y ∂m = ∑ y ∈ Finset.univ.filter (· ∈ S), f y * m {y} := by
      rw [← lintegral_indicator (DiscreteMeasurableSpace.forall_measurableSet S),
        lintegral_fintype, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ S <;> simp [hy]
    rw [hrest]
    conv_lhs =>
      rw [hS_union, measure_biUnion_finset
        (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun a _ ↦ measurableSet_singleton a)]
    exact Finset.sum_congr rfl fun y _ ↦ (hfm_cancel y).symm
  have hrn : ∀ y : Y, ν.rnDeriv m y = ν {y} / m {y} := by
    intro y
    have hae := Measure.rnDeriv_withDensity m hf_meas
    rw [← hν_wd, Filter.EventuallyEq, ae_iff] at hae
    by_contra hne
    have hsub : ({y} : Set Y) ⊆ {z : Y | ¬ ν.rnDeriv m z = f z} :=
      Set.singleton_subset_iff.mpr hne
    have hm0 : m {y} = 0 := nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hae.le)
    exact (hm_pos y).ne' hm0
  refine ⟨hac, hrn, fun {N'} hN' ↦ ?_, ?_⟩
  · conv_lhs =>
      rw [hν_wd, TauCeti.renyiEntropy_withDensity hf_meas.aemeasurable (Or.inl hN'),
        lintegral_fintype]
    congr 2
    have hterm_nn : ∀ y : Y,
        0 ≤ (ν {y}).toReal * ((ν {y}).toReal / (m {y}).toReal) ^ (-N'⁻¹) :=
      fun y ↦ mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _)
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hterm_nn y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hm_fin : m {y} ≠ ∞ := measure_ne_top m {y}
    have hν_fin : ν {y} ≠ ∞ := measure_ne_top ν {y}
    have hf_fin : f y ≠ ∞ := ENNReal.div_ne_top hν_fin (hm_pos y).ne'
    have hf_toReal : (f y).toReal = (ν {y}).toReal / (m {y}).toReal :=
      ENNReal.toReal_div (ν {y}) (m {y})
    rcases eq_or_ne (ν {y}) 0 with h0 | h0
    · have hf0 : f y = 0 := by simp [f, h0]
      have h0_real : (ν {y}).toReal = 0 := by simp [h0]
      rw [hf0, zero_mul, zero_mul, h0_real, zero_mul, ENNReal.ofReal_zero]
    · have hf_pos : 0 < (f y).toReal :=
        ENNReal.toReal_pos (ENNReal.div_ne_zero.mpr ⟨h0, hm_fin⟩) hf_fin
      calc f y * f y ^ (-N'⁻¹) * m {y}
          = (f y * m {y}) * f y ^ (-N'⁻¹) := by ring
        _ = ν {y} * ENNReal.ofReal ((f y).toReal ^ (-N'⁻¹)) := by
            rw [hfm_cancel y, ← ENNReal.ofReal_rpow_of_pos hf_pos, ENNReal.ofReal_toReal hf_fin]
        _ = ENNReal.ofReal ((ν {y}).toReal *
              ((ν {y}).toReal / (m {y}).toReal) ^ (-N'⁻¹)) := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hν_fin, hf_toReal]
  · let f_nn : Y → ℝ≥0 := fun y ↦ (f y).toNNReal
    have hf_nn_meas : Measurable f_nn := measurable_of_countable _
    have hν_wd_nn : ν = m.withDensity (fun y ↦ (f_nn y : ℝ≥0∞)) := by
      rw [hν_wd]
      refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
      have hf_fin : f y ≠ ∞ := ENNReal.div_ne_top (measure_ne_top ν {y}) (hm_pos y).ne'
      simp [f_nn, ENNReal.coe_toNNReal hf_fin]
    let g : Y → ℝ := fun y ↦ (f_nn y : ℝ) * Real.log (f_nn y : ℝ)
    have hg_meas : Measurable g := measurable_of_countable _
    let B : ℝ := ∑ y : Y, |g y|
    have hg_int : Integrable g m := by
      refine Integrable.mono' (integrable_const B) hg_meas.aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun z _ ↦ abs_nonneg (g z)) (Finset.mem_univ y)
    conv_lhs =>
      rw [hν_wd_nn, TauCeti.boltzmannEntropy_withDensity hf_nn_meas.aemeasurable,
        TauCeti.potentialEnergy_of_integrable hg_int, integral_fintype hg_int]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [g, f_nn, f, Measure.real, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_div]

/-- For `1 < N'`, the finite Rényi sum can equivalently be written in terms of
`m {y} * (ν {y} / m {y}) ^ (1 - N'⁻¹)`. -/
theorem finite_discrete_renyi_sum_eq_one_sub_inv {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    (m ν : Measure Y) [IsFiniteMeasure m] [IsProbabilityMeasure ν]
    (hm_pos : ∀ y : Y, 0 < m {y}) {N' : ℝ} (hN' : 1 < N') :
    (∑ y : Y, (ν {y}).toReal * ((ν {y}).toReal / (m {y}).toReal) ^ (-N'⁻¹)) =
      ∑ y : Y, (m {y}).toReal * ((ν {y}).toReal / (m {y}).toReal) ^ (1 - N'⁻¹) := by
  have hp_pos : 0 < 1 - N'⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN')
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hm_real_pos : 0 < (m {y}).toReal :=
    ENNReal.toReal_pos (hm_pos y).ne' (measure_ne_top m {y})
  rcases eq_or_ne (ν {y}) 0 with h0 | h0
  · have h0r : (ν {y}).toReal = 0 := by simp [h0]
    rw [h0r, zero_mul, zero_div, Real.zero_rpow hp_pos.ne', mul_zero]
  · have hν_real_pos : 0 < (ν {y}).toReal :=
      ENNReal.toReal_pos h0 (measure_ne_top ν {y})
    have hq_pos : 0 < (ν {y}).toReal / (m {y}).toReal := div_pos hν_real_pos hm_real_pos
    calc (ν {y}).toReal * ((ν {y}).toReal / (m {y}).toReal) ^ (-N'⁻¹)
        = (m {y}).toReal * (((ν {y}).toReal / (m {y}).toReal) ^ (1 : ℝ) *
            ((ν {y}).toReal / (m {y}).toReal) ^ (-N'⁻¹)) := by
          rw [Real.rpow_one]
          field_simp [hm_real_pos.ne']
      _ = (m {y}).toReal * ((ν {y}).toReal / (m {y}).toReal) ^ (1 - N'⁻¹) := by
          rw [← Real.rpow_add hq_pos, sub_eq_add_neg]

end FiniteWassersteinHelpers

/-! ### 4. Two-Point Spaces $X_2$ and $X_{2, \varepsilon}$ -/

/-- Carrier of the two-point metric space $\{x_0, x_1\}$ at diameter scale $D$ (`D` guarded via
`if 0 < D then D else 1` so `MetricSpace` requires zero typeclass hypotheses). -/
structure TwoPointSpace (D : ℝ) where
  /-- Point index `0` or `1`. -/
  idx : Fin 2
  deriving DecidableEq

/-- Effective strictly positive distance scale on `TwoPointSpace D`: equals `D` whenever `0 < D`. -/
def twoPointScale (D : ℝ) : ℝ :=
  if 0 < D then D else 1

theorem twoPointScale_pos (D : ℝ) : 0 < twoPointScale D := by
  unfold twoPointScale
  by_cases hD : 0 < D
  · rw [ite_eq_left hD]; exact hD
  · rw [ite_eq_right hD]; exact zero_lt_one

theorem twoPointScale_of_pos {D : ℝ} (hD : 0 < D) : twoPointScale D = D :=
  ite_eq_left hD

/-- First point $x_0 \in X_2$. -/
def twoPt₀ (D : ℝ) : TwoPointSpace D := ⟨0⟩

/-- Second point $x_1 \in X_2$. -/
def twoPt₁ (D : ℝ) : TwoPointSpace D := ⟨1⟩

theorem twoPt₀_ne_twoPt₁ (D : ℝ) : twoPt₀ D ≠ twoPt₁ D := by
  intro h
  have hidx := congrArg TwoPointSpace.idx h
  exact Fin.zero_ne_one hidx

/-- Canonical bijection `TwoPointSpace D ≃ Fin 2`. -/
def twoPointEquivFin2 (D : ℝ) : TwoPointSpace D ≃ Fin 2 where
  toFun x := x.idx
  invFun i := ⟨i⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance instFintypeTwoPointSpace (D : ℝ) : Fintype (TwoPointSpace D) :=
  Fintype.ofEquiv (Fin 2) (twoPointEquivFin2 D).symm

theorem twoPointSpace_dichotomy {D : ℝ} (x : TwoPointSpace D) :
    x = twoPt₀ D ∨ x = twoPt₁ D := by
  rcases x with ⟨i⟩
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sum_twoPointSpace {D : ℝ} {M : Type*} [AddCommMonoid M] (f : TwoPointSpace D → M) :
    (∑ x : TwoPointSpace D, f x) = f (twoPt₀ D) + f (twoPt₁ D) := by
  rw [← (twoPointEquivFin2 D).symm.sum_comp, Fin.sum_univ_two]
  rfl

instance instMetricSpaceTwoPointSpace (D : ℝ) : MetricSpace (TwoPointSpace D) where
  dist x y := if x = y then 0 else twoPointScale D
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    have hs := (twoPointScale_pos D).le
    by_cases hxz : x = z
    · subst hxz
      simp only [ ↓reduceIte]
      positivity
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · by_cases hyz : y = z
        · subst hyz; simp [hxz]
        · simp [hxz, hxy, hyz]
          linarith [twoPointScale_pos D]
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    exact (twoPointScale_pos D).ne' h

instance instDiscreteTopologyTwoPointSpace (D : ℝ) : DiscreteTopology (TwoPointSpace D) :=
  Finite.instDiscreteTopology

instance instMeasurableSpaceTwoPointSpace (D : ℝ) : MeasurableSpace (TwoPointSpace D) :=
  borel (TwoPointSpace D)

instance instBorelSpaceTwoPointSpace (D : ℝ) : BorelSpace (TwoPointSpace D) :=
  ⟨rfl⟩

instance instDiscreteMeasurableSpaceTwoPointSpace (D : ℝ) :
    DiscreteMeasurableSpace (TwoPointSpace D) :=
  inferInstance

@[simp]
theorem dist_twoPt₀_twoPt₁ {D : ℝ} (hD : 0 < D) :
    dist (twoPt₀ D) (twoPt₁ D) = D := by
  change (if twoPt₀ D = twoPt₁ D then 0 else twoPointScale D) = D
  rw [ite_eq_right (twoPt₀_ne_twoPt₁ D), twoPointScale_of_pos hD]

@[simp]
theorem dist_twoPt₁_twoPt₀ {D : ℝ} (hD : 0 < D) :
    dist (twoPt₁ D) (twoPt₀ D) = D := by
  rw [dist_comm, dist_twoPt₀_twoPt₁ hD]

/-- Asymmetric reference measure $m_\varepsilon = \varepsilon \delta_{x_0} +
(1 - \varepsilon)\delta_{x_1}$ on `TwoPointSpace D` (clamped outside `(0, 1)` to `1/2` so it is
always a positive-mass probability measure). -/
def asymTwoPointMeasure (D ε : ℝ) : Measure (TwoPointSpace D) :=
  let w := if ε ∈ Ioo (0 : ℝ) 1 then ε else 1 / 2
  ENNReal.ofReal w • Measure.dirac (twoPt₀ D) +
    ENNReal.ofReal (1 - w) • Measure.dirac (twoPt₁ D)

theorem asymTwoPointWeight_mem_Ioo (ε : ℝ) :
    (if ε ∈ Ioo (0 : ℝ) 1 then ε else (1 / 2 : ℝ)) ∈ Ioo (0 : ℝ) 1 := by
  by_cases h : ε ∈ Ioo (0 : ℝ) 1
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]
    exact ⟨div_pos zero_lt_one zero_lt_two, (div_lt_one zero_lt_two).mpr one_lt_two⟩

theorem asymTwoPointMeasure_apply_twoPt₀ (D ε : ℝ) :
    asymTwoPointMeasure D ε {twoPt₀ D} =
      ENNReal.ofReal (if ε ∈ Ioo (0 : ℝ) 1 then ε else 1 / 2) := by
  simp [asymTwoPointMeasure, (twoPt₀_ne_twoPt₁ D).symm]

theorem asymTwoPointMeasure_apply_twoPt₁ (D ε : ℝ) :
    asymTwoPointMeasure D ε {twoPt₁ D} =
      ENNReal.ofReal (1 - if ε ∈ Ioo (0 : ℝ) 1 then ε else 1 / 2) := by
  simp [asymTwoPointMeasure, twoPt₀_ne_twoPt₁ D]

theorem asymTwoPointMeasure_pos (D ε : ℝ) (x : TwoPointSpace D) :
    0 < asymTwoPointMeasure D ε {x} := by
  have hw := asymTwoPointWeight_mem_Ioo ε
  rcases twoPointSpace_dichotomy x with rfl | rfl
  · rw [asymTwoPointMeasure_apply_twoPt₀]
    exact ENNReal.ofReal_pos.mpr hw.1
  · rw [asymTwoPointMeasure_apply_twoPt₁]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hw.2)

instance instIsProbabilityMeasureAsymTwoPoint (D ε : ℝ) :
    IsProbabilityMeasure (asymTwoPointMeasure D ε) := by
  have hw := asymTwoPointWeight_mem_Ioo ε
  refine ⟨?_⟩
  simp only [asymTwoPointMeasure, add_apply, smul_apply, MeasurableSet.univ,
    Measure.dirac_apply', indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hw.1.le (sub_nonneg.mpr hw.2.le), add_sub_cancel, ENNReal.ofReal_one]

/-- Bundled asymmetric two-point metric-measure space $X_{2, \varepsilon}$ (`L1675`). -/
def asymTwoPointMMS (D ε : ℝ) : TauCeti.MetricMeasureSpace (TwoPointSpace D) :=
  TauCeti.MetricMeasureSpace.ofFinite (asymTwoPointMeasure D ε)

/-- Bundled symmetric (uniform) two-point metric-measure space $X_2 = X_{2, 1/2}$ (`L1666`,
`L1766`). -/
def symTwoPointMMS (D : ℝ) : TauCeti.MetricMeasureSpace (TwoPointSpace D) :=
  asymTwoPointMMS D (1 / 2)

theorem support_asymTwoPointMMS_eq_univ (D ε : ℝ) :
    (asymTwoPointMMS D ε).support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def, asymTwoPointMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite]
  ext x
  simp only [mem_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU
  have hxU : ({x} : Set (TwoPointSpace D)) ⊆ U :=
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)
  exact (asymTwoPointMeasure_pos D ε x).trans_le (measure_mono hxU)

theorem diam_support_asymTwoPointMMS {D : ℝ} (hD : 0 < D) (ε : ℝ) :
    Metric.diam (asymTwoPointMMS D ε).support = D := by
  rw [support_asymTwoPointMMS_eq_univ]
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le hD.le fun x _ y _ ↦ ?_
    rcases twoPointSpace_dichotomy x with rfl | rfl <;>
      rcases twoPointSpace_dichotomy y with rfl | rfl <;>
      simp [hD, hD.le]
  · calc D = dist (twoPt₀ D) (twoPt₁ D) := (dist_twoPt₀_twoPt₁ hD).symm
      _ ≤ Metric.diam (Set.univ : Set (TwoPointSpace D)) :=
          Metric.dist_le_diam_of_mem
            (BoundedSpace.bounded_univ (α := TwoPointSpace D)) (mem_univ _) (mem_univ _)

theorem diam_support_symTwoPointMMS {D : ℝ} (hD : 0 < D) :
    Metric.diam (symTwoPointMMS D).support = D :=
  diam_support_asymTwoPointMMS hD (1 / 2)

/-- Parameterized probability law $\eta(p) = (1 - p)\delta_{x_0} + p\delta_{x_1}$ in
`WassersteinSpace 2 (TwoPointSpace D)` for $p \in [0, 1]$ (clamped to `[0, 1]`). -/
def twoPointWS (D p : ℝ) : TauCeti.WassersteinSpace 2 (TwoPointSpace D) :=
  let q := max 0 (min p 1)
  have hq0 : 0 ≤ q := le_max_left _ _
  have hq1 : q ≤ 1 := max_le zero_le_one (min_le_right _ _)
  let ν : Measure (TwoPointSpace D) :=
    ENNReal.ofReal (1 - q) • Measure.dirac (twoPt₀ D) +
      ENNReal.ofReal q • Measure.dirac (twoPt₁ D)
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, MeasurableSet.univ, Measure.dirac_apply',
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel, ENNReal.ofReal_one]
  TauCeti.WassersteinSpace.mk ν.toProbabilityMeasure
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (twoPt₀ D) BoundedSpace.bounded_univ
      (.of_forall fun _ ↦ mem_univ _))

theorem twoPointWS_apply_twoPt₁ {D p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (((twoPointWS D p : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
      {twoPt₁ D}).toReal = p := by
  have hq : max 0 (min p 1) = p := by
    rw [min_eq_left hp.2, max_eq_right hp.1]
  simp [twoPointWS, hq, twoPt₀_ne_twoPt₁ D, ENNReal.toReal_ofReal hp.1]

theorem twoPointWS_apply_twoPt₀ {D p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (((twoPointWS D p : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
      {twoPt₀ D}).toReal = 1 - p := by
  have hq : max 0 (min p 1) = p := by
    rw [min_eq_left hp.2, max_eq_right hp.1]
  simp [twoPointWS, hq, (twoPt₀_ne_twoPt₁ D).symm,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

/-- Every probability measure $\eta$ on `TwoPointSpace D` satisfies
$\eta(\{x_0\}) + \eta(\{x_1\}) = 1$ and agrees with `twoPointWS D (\eta(\{x_1\}))`. -/
theorem twoPoint_prob_masses {D : ℝ} (η : TauCeti.WassersteinSpace 2 (TwoPointSpace D)) :
    let ν := ((η : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
    (ν {twoPt₁ D}).toReal ∈ Icc (0 : ℝ) 1 ∧
      (ν {twoPt₀ D}).toReal = 1 - (ν {twoPt₁ D}).toReal ∧
      η = twoPointWS D (ν {twoPt₁ D}).toReal := by
  classical
  set ν := ((η : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
  have huniv : (Set.univ : Set (TwoPointSpace D)) = {twoPt₀ D} ∪ {twoPt₁ D} := by
    ext x
    rcases twoPointSpace_dichotomy x with rfl | rfl <;> simp
  have hsum_enn : ν {twoPt₀ D} + ν {twoPt₁ D} = 1 := by
    rw [← measure_union (Set.disjoint_singleton.mpr (twoPt₀_ne_twoPt₁ D))
      (measurableSet_singleton _), ← huniv, measure_univ]
  have hsum_real : (ν {twoPt₀ D}).toReal + (ν {twoPt₁ D}).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _), hsum_enn,
      ENNReal.toReal_one]
  have hp0 : 0 ≤ (ν {twoPt₁ D}).toReal := ENNReal.toReal_nonneg
  have hp1 : (ν {twoPt₁ D}).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := ν {twoPt₀ D})]
  refine ⟨⟨hp0, hp1⟩, by linarith, ?_⟩
  ext S _
  change ν S = ((twoPointWS D (ν {twoPt₁ D}).toReal :
    ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D)) S
  have hq : max 0 (min (ν {twoPt₁ D}).toReal 1) = (ν {twoPt₁ D}).toReal := by
    rw [min_eq_left hp1, max_eq_right hp0]
  have hν_eq : ν =
      ENNReal.ofReal (1 - (ν {twoPt₁ D}).toReal) • Measure.dirac (twoPt₀ D) +
        ENNReal.ofReal (ν {twoPt₁ D}).toReal • Measure.dirac (twoPt₁ D) := by
    ext T _
    have hT : T = ⋃ x ∈ Finset.univ.filter (· ∈ T), ({x} : Set (TwoPointSpace D)) := by
      ext z; simp
    conv_lhs =>
      rw [hT, measure_biUnion_finset
        (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun a _ ↦ measurableSet_singleton a)]
    rw [Finset.sum_filter, sum_twoPointSpace]
    have h0_eq : ENNReal.ofReal (1 - (ν {twoPt₁ D}).toReal) = ν {twoPt₀ D} := by
      have : 1 - (ν {twoPt₁ D}).toReal = (ν {twoPt₀ D}).toReal := by linarith
      rw [this, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    have h1_eq : ENNReal.ofReal (ν {twoPt₁ D}).toReal = ν {twoPt₁ D} :=
      ENNReal.ofReal_toReal (measure_ne_top ν _)
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ (isOpen_discrete _).measurableSet,
      smul_eq_mul, h0_eq, h1_eq]
    by_cases ht0 : twoPt₀ D ∈ T <;> by_cases ht1 : twoPt₁ D ∈ T <;> simp [ht0, ht1]
  have hws_coe : ((twoPointWS D (ν {twoPt₁ D}).toReal :
      ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D)) =
      ENNReal.ofReal (1 - max 0 (min (ν {twoPt₁ D}).toReal 1)) • Measure.dirac (twoPt₀ D) +
        ENNReal.ofReal (max 0 (min (ν {twoPt₁ D}).toReal 1)) • Measure.dirac (twoPt₁ D) := by
    simp [twoPointWS]
  rw [hws_coe, hq, ← hν_eq]

/-- Exact squared $2$-Wasserstein distance between any two probability laws on `TwoPointSpace D`
(`0 < D`): $d_W(\eta(p_0), \eta(p_1))^2 = |p_1 - p_0| D^2$. -/
theorem dist_sq_twoPointWS {D p₀ p₁ : ℝ} (hD : 0 < D)
    (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) :
    dist (twoPointWS D p₀) (twoPointWS D p₁) ^ 2 = |p₁ - p₀| * D ^ 2 := by
  suffices hmono : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      dist (twoPointWS D a) (twoPointWS D b) ^ 2 = (b - a) * D ^ 2 by
    rcases le_total p₀ p₁ with hle | hle
    · rw [hmono hp₀ hp₁ hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [dist_comm, hmono hp₁ hp₀ hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  intro a b ha hb hab
  set ν₀ := ((twoPointWS D a : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
  set ν₁ := ((twoPointWS D b : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
  have ha₁ : (ν₀ {twoPt₁ D}).toReal = a := twoPointWS_apply_twoPt₁ ha
  have ha₀ : (ν₀ {twoPt₀ D}).toReal = 1 - a := twoPointWS_apply_twoPt₀ ha
  have hb₁ : (ν₁ {twoPt₁ D}).toReal = b := twoPointWS_apply_twoPt₁ hb
  have hb₀ : (ν₁ {twoPt₀ D}).toReal = 1 - b := twoPointWS_apply_twoPt₀ hb
  -- Explicit monotone coupling `q_opt` on `TwoPointSpace D × TwoPointSpace D`:
  let q_opt : Measure (TwoPointSpace D × TwoPointSpace D) :=
    ENNReal.ofReal (1 - b) • Measure.dirac (twoPt₀ D, twoPt₀ D) +
      ENNReal.ofReal (b - a) • Measure.dirac (twoPt₀ D, twoPt₁ D) +
      ENNReal.ofReal a • Measure.dirac (twoPt₁ D, twoPt₁ D)
  have hq_opt : TauCeti.IsCoupling q_opt ν₀ ν₁ := by
    have hqa : max 0 (min a 1) = a := by rw [min_eq_left ha.2, max_eq_right ha.1]
    have hqb : max 0 (min b 1) = b := by rw [min_eq_left hb.2, max_eq_right hb.1]
    have hν₀_def : ν₀ = ENNReal.ofReal (1 - a) • Measure.dirac (twoPt₀ D) +
        ENNReal.ofReal a • Measure.dirac (twoPt₁ D) := by simp [ν₀, twoPointWS, hqa]
    have hν₁_def : ν₁ = ENNReal.ofReal (1 - b) • Measure.dirac (twoPt₀ D) +
        ENNReal.ofReal b • Measure.dirac (twoPt₁ D) := by simp [ν₁, twoPointWS, hqb]
    have hsum_fst : ENNReal.ofReal (1 - b) + ENNReal.ofReal (b - a) = ENNReal.ofReal (1 - a) := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hab), sub_add_sub_cancel]
    have hsum_snd : ENNReal.ofReal (b - a) + ENNReal.ofReal a = ENNReal.ofReal b := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hab) ha.1, sub_add_cancel]
    refine ⟨?_, ?_⟩
    · ext S hs
      rw [Measure.fst_apply hs, hν₀_def]
      by_cases h0 : twoPt₀ D ∈ S <;> by_cases h1 : twoPt₁ D ∈ S
      · simp [q_opt, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hs.preimage measurable_fst), h0, h1, hsum_fst]
      · simp [q_opt, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hs.preimage measurable_fst), h0, h1, hsum_fst]
      · simp [q_opt, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hs.preimage measurable_fst), h0, h1]
      · simp [q_opt, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hs.preimage measurable_fst), h0, h1]
    · ext S hs
      rw [Measure.snd_apply hs, hν₁_def]
      by_cases h0 : twoPt₀ D ∈ S <;> by_cases h1 : twoPt₁ D ∈ S
      · simp [q_opt, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hs.preimage measurable_snd), h0, h1, add_assoc, hsum_snd]
      · simp [q_opt, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hs.preimage measurable_snd), h0, h1]
      · simp [q_opt, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hs.preimage measurable_snd), h0, h1, hsum_snd]
      · simp [q_opt, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hs.preimage measurable_snd), h0, h1]
  have hed_eq : TauCeti.wassersteinEDist 2 ν₀ ν₁ =
      ENNReal.ofReal ((b - a) * D ^ 2) ^ (1 / 2 : ℝ) := by
    apply le_antisymm
    · calc TauCeti.wassersteinEDist 2 ν₀ ν₁
          ≤ eLpNorm (fun z : TwoPointSpace D × TwoPointSpace D ↦ edist z.1 z.2) 2 q_opt :=
            TauCeti.wassersteinEDist_le hq_opt 2
        _ = (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂q_opt) ^ (1 / 2 : ℝ) := by
            rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
              measurable_edist.aemeasurable]
            simp [one_div]
        _ = ENNReal.ofReal ((b - a) * D ^ 2) ^ (1 / 2 : ℝ) := by
            congr 1
            rw [lintegral_fintype, Fintype.sum_prod_type, sum_twoPointSpace,
              sum_twoPointSpace, sum_twoPointSpace]
            have h01 : edist (twoPt₀ D) (twoPt₁ D) ^ (2 : ℝ) = ENNReal.ofReal (D ^ 2) := by
              rw [edist_dist, dist_twoPt₀_twoPt₁ hD,
                ENNReal.ofReal_rpow_of_nonneg hD.le zero_le_two, Real.rpow_two]
            have h10 : edist (twoPt₁ D) (twoPt₀ D) ^ (2 : ℝ) = ENNReal.ofReal (D ^ 2) := by
              rw [edist_comm, h01]
            have hq01 : q_opt {(twoPt₀ D, twoPt₁ D)} = ENNReal.ofReal (b - a) := by
              simp [q_opt, Measure.dirac_apply' _ (measurableSet_singleton _),
                twoPt₀_ne_twoPt₁ D, (twoPt₀_ne_twoPt₁ D).symm]
            have hq10 : q_opt {(twoPt₁ D, twoPt₀ D)} = 0 := by
              simp [q_opt, Measure.dirac_apply' _ (measurableSet_singleton _),
                twoPt₀_ne_twoPt₁ D, (twoPt₀_ne_twoPt₁ D).symm]
            simp only [edist_self, ENNReal.zero_rpow_of_pos two_pos, zero_mul, zero_add,
              add_zero, h01, h10, hq01, hq10, mul_zero]
            rw [mul_comm, ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
    · refine TauCeti.le_wassersteinEDist fun q hq ↦ ?_
      have : IsProbabilityMeasure q := hq.isProbabilityMeasure
      rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist.aemeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      rw [lintegral_fintype, Fintype.sum_prod_type, sum_twoPointSpace,
        sum_twoPointSpace, sum_twoPointSpace]
      have h01 : edist (twoPt₀ D) (twoPt₁ D) ^ (2 : ℝ) = ENNReal.ofReal (D ^ 2) := by
        rw [edist_dist, dist_twoPt₀_twoPt₁ hD,
          ENNReal.ofReal_rpow_of_nonneg hD.le zero_le_two, Real.rpow_two]
      have h10 : edist (twoPt₁ D) (twoPt₀ D) ^ (2 : ℝ) = ENNReal.ofReal (D ^ 2) := by
        rw [edist_comm, h01]
      simp only [edist_self, ENNReal.zero_rpow_of_pos two_pos, zero_mul, zero_add, add_zero,
        h01, h10]
      -- Marginals at `twoPt₁ D` give `b - a ≤ q(x₀, x₁) + q(x₁, x₀)`:
      have hfst₁ : q ({twoPt₁ D} ×ˢ (Set.univ : Set (TwoPointSpace D))) = ν₀ {twoPt₁ D} := by
        have hpre : (Prod.fst : TwoPointSpace D × TwoPointSpace D → TwoPointSpace D) ⁻¹'
            ({twoPt₁ D} : Set (TwoPointSpace D)) =
            {twoPt₁ D} ×ˢ (Set.univ : Set (TwoPointSpace D)) := by ext z; simp
        rw [← hpre, ← Measure.fst_apply (measurableSet_singleton _), hq.fst_eq]
      have hsnd₁ : q ((Set.univ : Set (TwoPointSpace D)) ×ˢ {twoPt₁ D}) = ν₁ {twoPt₁ D} := by
        have hpre : (Prod.snd : TwoPointSpace D × TwoPointSpace D → TwoPointSpace D) ⁻¹'
            ({twoPt₁ D} : Set (TwoPointSpace D)) =
            (Set.univ : Set (TwoPointSpace D)) ×ˢ {twoPt₁ D} := by ext z; simp
        rw [← hpre, ← Measure.snd_apply (measurableSet_singleton _), hq.snd_eq]
      have hfst_decomp : ({twoPt₁ D} ×ˢ (Set.univ : Set (TwoPointSpace D))) =
          {(twoPt₁ D, twoPt₀ D)} ∪ {(twoPt₁ D, twoPt₁ D)} := by
        ext ⟨x, y⟩
        rcases twoPointSpace_dichotomy y with rfl | rfl <;>
          simp [twoPt₀_ne_twoPt₁ D, (twoPt₀_ne_twoPt₁ D).symm]
      have hsnd_decomp : ((Set.univ : Set (TwoPointSpace D)) ×ˢ {twoPt₁ D}) =
          {(twoPt₀ D, twoPt₁ D)} ∪ {(twoPt₁ D, twoPt₁ D)} := by
        ext ⟨x, y⟩
        rcases twoPointSpace_dichotomy x with rfl | rfl <;>
          simp [twoPt₀_ne_twoPt₁ D, (twoPt₀_ne_twoPt₁ D).symm]
      have hfst_sum : (q {(twoPt₁ D, twoPt₀ D)}).toReal +
          (q {(twoPt₁ D, twoPt₁ D)}).toReal = a := by
        rw [← ENNReal.toReal_add (measure_ne_top q _) (measure_ne_top q _),
          ← measure_union (Set.disjoint_singleton.mpr (by simp [twoPt₀_ne_twoPt₁ D]))
            (measurableSet_singleton _),
          ← hfst_decomp, hfst₁, ha₁]
      have hsnd_sum : (q {(twoPt₀ D, twoPt₁ D)}).toReal +
          (q {(twoPt₁ D, twoPt₁ D)}).toReal = b := by
        rw [← ENNReal.toReal_add (measure_ne_top q _) (measure_ne_top q _),
          ← measure_union (Set.disjoint_singleton.mpr (by simp [twoPt₀_ne_twoPt₁ D]))
            (measurableSet_singleton _),
          ← hsnd_decomp, hsnd₁, hb₁]
      have hba_le : b - a ≤ (q {(twoPt₀ D, twoPt₁ D)}).toReal +
          (q {(twoPt₁ D, twoPt₀ D)}).toReal := by
        linarith [ENNReal.toReal_nonneg (a := q {(twoPt₁ D, twoPt₀ D)})]
      calc ENNReal.ofReal ((b - a) * D ^ 2)
          ≤ ENNReal.ofReal (((q {(twoPt₀ D, twoPt₁ D)}).toReal +
              (q {(twoPt₁ D, twoPt₀ D)}).toReal) * D ^ 2) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hba_le (sq_nonneg D))
        _ = ENNReal.ofReal (D ^ 2) * q {(twoPt₀ D, twoPt₁ D)} +
              ENNReal.ofReal (D ^ 2) * q {(twoPt₁ D, twoPt₀ D)} := by
            rw [add_mul, ENNReal.ofReal_add
              (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg D))
              (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg D)),
              ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (measure_ne_top q _),
              ENNReal.ofReal_toReal (measure_ne_top q _), mul_comm,
              mul_comm (q {(twoPt₁ D, twoPt₀ D)})]
  have hnn : 0 ≤ (b - a) * D ^ 2 := mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg D)
  rw [TauCeti.WassersteinSpace.dist_def, hed_eq,
    ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
    ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hnn]
  norm_num

theorem dist_twoPointWS {D p₀ p₁ : ℝ} (hD : 0 < D)
    (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) :
    dist (twoPointWS D p₀) (twoPointWS D p₁) = Real.sqrt |p₁ - p₀| * D := by
  refine (sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hD.le)).mp ?_
  rw [dist_sq_twoPointWS hD hp₀ hp₁, mul_pow, Real.sq_sqrt (abs_nonneg _)]

theorem twoPointWS_zero_eq_dirac (D : ℝ) :
    twoPointWS D 0 = diracWasserstein (twoPt₀ D) := by
  ext S _
  simp [twoPointWS, diracWasserstein]

theorem twoPointWS_one_eq_dirac (D : ℝ) :
    twoPointWS D 1 = diracWasserstein (twoPt₁ D) := by
  ext S _
  simp [twoPointWS, diracWasserstein]

/-! ### 5. Sharp Vacuity Calibration (`thm_sharp_vacuity_calibration`, L1661–1678) -/

section SharpVacuityCalibration

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **Part 1(b) of `thm_sharp_vacuity_calibration` (Converse over unfixed $K > 0$ on $X_2$,
L1666–1667)**: for every $D > 0$, $h \in (0, D)$, and $N \ge 1$:
* both weak `RoughCD (symTwoPointMMS D) h K N` and strong `RoughCDs (symTwoPointMMS D) h K N`
  fail whenever $(N = 1 \wedge K > 0)$ or $(N > 1 \wedge K > (N - 1)\pi^2 / (D - h)^2)$;
* `RoughCurv (symTwoPointMMS D) h K` fails whenever $K > 8 \log 2 / (D - h)^2$. -/
theorem sharp_vacuity_converse_symTwoPoint {D h : ℝ} (hD : 0 < D) (hh : h ∈ Ioo 0 D) :
    (∀ {K N : ℝ}, 1 ≤ N →
      ((N = 1 ∧ 0 < K) ∨ (1 < N ∧ (N - 1) * Real.pi ^ 2 / (D - h) ^ 2 < K)) →
      ¬ RoughCD (symTwoPointMMS D) h K N ∧ ¬ RoughCDs (symTwoPointMMS D) h K N) ∧
    (∀ {K : ℝ}, 8 * Real.log 2 / (D - h) ^ 2 < K →
      ¬ RoughCurv (symTwoPointMMS D) h K) := by
  set M2 := symTwoPointMMS D
  have hm_ref : M2.reference = asymTwoPointMeasure D (1 / 2) :=
    TauCeti.MetricMeasureSpace.reference_ofFinite _
  have hm_pos : ∀ x : TwoPointSpace D, 0 < M2.reference {x} := by
    intro x; rw [hm_ref]; exact asymTwoPointMeasure_pos D (1 / 2) x
  have hm_half₀ : (M2.reference {twoPt₀ D}).toReal = 1 / 2 := by
    have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [hm_ref, asymTwoPointMeasure_apply_twoPt₀, ite_eq_left hmem,
      ENNReal.toReal_ofReal (by norm_num)]
  have hm_half₁ : (M2.reference {twoPt₁ D}).toReal = 1 / 2 := by
    have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [hm_ref, asymTwoPointMeasure_apply_twoPt₁, ite_eq_left hmem]
    norm_num
  set μ₀ := diracWasserstein (twoPt₀ D)
  set μ₁ := diracWasserstein (twoPt₁ D)
  set ν₀ := ((μ₀ : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
  set ν₁ := ((μ₁ : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
  have hν₀ : ν₀ = Measure.dirac (twoPt₀ D) := coe_diracWasserstein _
  have hν₁ : ν₁ = Measure.dirac (twoPt₁ D) := coe_diracWasserstein _
  obtain ⟨hac₀, hrn₀, _, hB₀⟩ := finite_discrete_entropies M2.reference ν₀ hm_pos
  obtain ⟨hac₁, hrn₁, _, hB₁⟩ := finite_discrete_entropies M2.reference ν₁ hm_pos
  have hb₀ : Bornology.IsBounded ν₀.support := BoundedSpace.bounded_univ.subset (subset_univ _)
  have hb₁ : Bornology.IsBounded ν₁.support := BoundedSpace.bounded_univ.subset (subset_univ _)
  -- Any coupling `q` of `δ_{x₀}` and `δ_{x₁}` puts mass `1` on `(x₀, x₁)`.
  have hq_atom : ∀ (q : Measure (TwoPointSpace D × TwoPointSpace D)),
      TauCeti.IsCoupling q ν₀ ν₁ → q {(twoPt₀ D, twoPt₁ D)} = 1 := by
    intro q hq
    have : IsProbabilityMeasure q := hq.isProbabilityMeasure
    have hfst_c : q ({twoPt₀ D}ᶜ ×ˢ (Set.univ : Set (TwoPointSpace D))) = 0 := by
      have hpre : (Prod.fst : TwoPointSpace D × TwoPointSpace D → TwoPointSpace D) ⁻¹'
          ({twoPt₀ D}ᶜ : Set (TwoPointSpace D)) =
          {twoPt₀ D}ᶜ ×ˢ (Set.univ : Set (TwoPointSpace D)) := by ext z; simp
      rw [← hpre, ← Measure.fst_apply (isOpen_discrete _).measurableSet,
        hq.fst_eq, hν₀]
      simp [Measure.dirac_apply' _ (isOpen_discrete _).measurableSet]
    have hsnd_c : q ((Set.univ : Set (TwoPointSpace D)) ×ˢ {twoPt₁ D}ᶜ) = 0 := by
      have hpre : (Prod.snd : TwoPointSpace D × TwoPointSpace D → TwoPointSpace D) ⁻¹'
          ({twoPt₁ D}ᶜ : Set (TwoPointSpace D)) =
          (Set.univ : Set (TwoPointSpace D)) ×ˢ {twoPt₁ D}ᶜ := by ext z; simp
      rw [← hpre, ← Measure.snd_apply (isOpen_discrete _).measurableSet,
        hq.snd_eq, hν₁]
      simp [Measure.dirac_apply' _ (isOpen_discrete _).measurableSet]
    have hcompl_zero : q ({(twoPt₀ D, twoPt₁ D)}ᶜ) = 0 := by
      refine nonpos_iff_eq_zero.mp ?_
      calc q ({(twoPt₀ D, twoPt₁ D)}ᶜ)
          ≤ q (({twoPt₀ D}ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ {twoPt₁ D}ᶜ)) := by
            refine measure_mono fun z hz ↦ ?_
            rcases z with ⟨z₁, z₂⟩
            by_cases hz1 : z₁ = twoPt₀ D
            · subst hz1
              have hz2 : z₂ ≠ twoPt₁ D := fun h2 ↦ hz (by simp [h2])
              exact Or.inr ⟨trivial, hz2⟩
            · exact Or.inl ⟨hz1, trivial⟩
        _ ≤ q ({twoPt₀ D}ᶜ ×ˢ Set.univ) + q (Set.univ ×ˢ {twoPt₁ D}ᶜ) := measure_union_le _ _
        _ = 0 := by rw [hfst_c, hsnd_c, add_zero]
    have htot := measure_add_measure_compl
      (μ := q) (s := {(twoPt₀ D, twoPt₁ D)}) (measurableSet_singleton _)
    rw [hcompl_zero, add_zero, measure_univ] at htot
    exact htot
  have hDh_pos : 0 < D - h := sub_pos.mpr hh.2
  refine ⟨fun {K N} hN hKN ↦ ?_, fun {K} hK hCurv ↦ ?_⟩
  · have hnotCD : ¬ RoughCD M2 h K N := by
      intro hCD
      obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
      have ht_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      obtain ⟨η, _, _, _, hS⟩ := hall (1 / 2) ht_mem
      have hSN := hS N le_rfl
      set νη := ((η : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
      obtain ⟨_, _, hRη, _⟩ := finite_discrete_entropies M2.reference νη hm_pos
      have hN_pos : 0 < N := zero_lt_one.trans_le hN
      -- `S_N(η | m) ≠ ⊥` since it is `-ENNReal.ofReal (...)`:
      have hSη_ne_bot : TauCeti.renyiEntropy N M2.reference νη ≠ ⊥ := by
        rw [hRη hN_pos]
        simp [EReal.neg_eq_bot_iff]
      -- Meanwhile the RHS integral equals `∞`, so `-((∞ : ℝ≥0∞) : EReal) = ⊥`:
      have hK_nn : 0 ≤ K := by
        rcases hKN with ⟨_, hK0⟩ | ⟨hN1, hKpi⟩
        · exact hK0.le
        · exact (div_pos (mul_pos (sub_pos.mpr hN1) (sq_pos_of_pos Real.pi_pos))
            (sq_pos_of_pos hDh_pos)).le.trans hKpi.le
      have htheta : roughTheta K h (dist (twoPt₀ D) (twoPt₁ D)) = D - h := by
        rw [dist_twoPt₀_twoPt₁ hD, roughTheta_of_nonneg hK_nn, max_eq_left hDh_pos.le]
      have htau_top : TauCeti.distortionTau K N (1 - 1 / 2) (D - h) = ∞ := by
        rcases hKN with ⟨rfl, hK0⟩ | ⟨hN1, hKpi⟩
        · exact TauCeti.distortionTau_one_eq_top_of_pos (mul_pos hK0 (sq_pos_of_pos hDh_pos))
        · exact TauCeti.distortionTau_eq_top_of_le hN1
            ((div_lt_iff₀ (sq_pos_of_pos hDh_pos)).mp hKpi).le
      have hrn₀_pos : ν₀.rnDeriv M2.reference (twoPt₀ D) ^ (-N⁻¹) ≠ 0 := by
        rw [hrn₀ (twoPt₀ D), hν₀]
        have h1 : (Measure.dirac (twoPt₀ D) : Measure (TwoPointSpace D)) {twoPt₀ D} = 1 := by
          simp
        rw [h1]
        have hdiv_ne_zero : (1 : ℝ≥0∞) / M2.reference {twoPt₀ D} ≠ 0 :=
          ENNReal.div_ne_zero.mpr ⟨one_ne_zero, measure_ne_top _ _⟩
        have hdiv_ne_top : (1 : ℝ≥0∞) / M2.reference {twoPt₀ D} ≠ ∞ :=
          ENNReal.div_ne_top ENNReal.one_ne_top (hm_pos _).ne'
        exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hdiv_ne_zero) hdiv_ne_top).ne'
      have hint_top :
          ∫⁻ z, (TauCeti.distortionTau K N (1 - 1 / 2) (roughTheta K h (dist z.1 z.2)) *
              ν₀.rnDeriv M2.reference z.1 ^ (-N⁻¹) +
            TauCeti.distortionTau K N (1 / 2) (roughTheta K h (dist z.1 z.2)) *
              ν₁.rnDeriv M2.reference z.2 ^ (-N⁻¹)) ∂q = ∞ := by
        rw [lintegral_fintype]
        refine top_unique ?_
        have hmem : ((twoPt₀ D, twoPt₁ D) : TwoPointSpace D × TwoPointSpace D) ∈ Finset.univ :=
          Finset.mem_univ _
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hmem)
        rw [hq_atom q hq, mul_one]
        dsimp only
        rw [htheta, htau_top, ENNReal.top_mul hrn₀_pos, top_add]
      rw [hint_top] at hSN
      exact hSη_ne_bot (le_bot_iff.mp hSN)
    exact ⟨hnotCD, fun hCDs ↦ hnotCD (roughCDs_implies_roughCD_same_scale hh.1.le hCDs)⟩
  · -- Boltzmann converse on `X_2`: `8 * log 2 / (D - h)^2 < K` refutes `RoughCurv`:
    have hK_pos : 0 < K :=
      (div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
        (sq_pos_of_pos hDh_pos)).trans hK
    have hEnt₀ : TauCeti.boltzmannEntropy M2.reference ν₀ = ((Real.log 2 : ℝ) : EReal) := by
      rw [hB₀, sum_twoPointSpace, hm_half₀, hm_half₁, hν₀]
      have h00 : (Measure.dirac (twoPt₀ D) : Measure (TwoPointSpace D)) {twoPt₀ D} = 1 := by simp
      have h01 : (Measure.dirac (twoPt₀ D) : Measure (TwoPointSpace D)) {twoPt₁ D} = 0 := by
        simp [Measure.dirac_apply' _ (measurableSet_singleton _), (twoPt₀_ne_twoPt₁ D).symm]
      rw [h00, h01, ENNReal.toReal_one, ENNReal.toReal_zero]
      congr 1
      norm_num
      ring
    have hEnt₁ : TauCeti.boltzmannEntropy M2.reference ν₁ = ((Real.log 2 : ℝ) : EReal) := by
      rw [hB₁, sum_twoPointSpace, hm_half₀, hm_half₁, hν₁]
      have h10 : (Measure.dirac (twoPt₁ D) : Measure (TwoPointSpace D)) {twoPt₀ D} = 0 := by
        simp [Measure.dirac_apply' _ (measurableSet_singleton _), twoPt₀_ne_twoPt₁ D]
      have h11 : (Measure.dirac (twoPt₁ D) : Measure (TwoPointSpace D)) {twoPt₁ D} = 1 := by simp
      rw [h10, h11, ENNReal.toReal_zero, ENNReal.toReal_one]
      congr 1
      norm_num
      ring
    have ht_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨η, _, _, _, hBineq⟩ := hCurv hac₀ hac₁ hb₀ hb₁
      (by rw [hEnt₀]; exact EReal.coe_ne_top _)
      (by rw [hEnt₁]; exact EReal.coe_ne_top _) (1 / 2) ht_mem
    -- `0 ≤ boltzmannEntropy M2.reference η` by `x * log x ≥ x - 1`:
    set νη := ((η : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
    obtain ⟨_, _, _, hBη⟩ := finite_discrete_entropies M2.reference νη hm_pos
    obtain ⟨hp_mem, hp₀_eq, _⟩ := twoPoint_prob_masses η
    set p := (νη {twoPt₁ D}).toReal
    have hEntη_nonneg : ((0 : ℝ) : EReal) ≤ TauCeti.boltzmannEntropy M2.reference νη := by
      rw [hBη, sum_twoPointSpace, hm_half₀, hm_half₁, hp₀_eq, EReal.coe_le_coe_iff]
      have h1 := Real.self_sub_one_le_mul_log (x := (1 - p) / (1 / 2)) (by linarith [hp_mem.2])
      have h2 := Real.self_sub_one_le_mul_log (x := p / (1 / 2)) (by linarith [hp_mem.1])
      linarith
    -- `perturbedWassersteinSigned K h ν₀ ν₁ = D - h`:
    have hdW_ge : D - h ≤ perturbedWassersteinSigned K h ν₀ ν₁ := by
      rw [perturbedWassersteinSigned, ite_eq_left hK_pos.le, perturbedWassersteinPlus]
      have hed_ge : ENNReal.ofReal (D - h) ≤ perturbedWassersteinEDistPlus h ν₀ ν₁ := by
        refine le_iInf₂ fun q hq ↦ ?_
        rw [lintegral_fintype]
        have hsingle : ENNReal.ofReal ((D - h) ^ 2) ≤
            ∑ z : TwoPointSpace D × TwoPointSpace D,
              ENNReal.ofReal ((max (dist z.1 z.2 - h) 0) ^ 2) * q {z} := by
          refine le_trans ?_
            (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ (twoPt₀ D, twoPt₁ D)))
          rw [hq_atom q hq, mul_one, dist_twoPt₀_twoPt₁ hD, max_eq_left hDh_pos.le]
        calc ENNReal.ofReal (D - h)
            = ENNReal.ofReal ((D - h) ^ 2) ^ (1 / 2 : ℝ) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
                ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hDh_pos.le]
              norm_num
          _ ≤ _ := ENNReal.rpow_le_rpow hsingle (by positivity)
      have hed_ne_top : perturbedWassersteinEDistPlus h ν₀ ν₁ ≠ ∞ := by
        have hprod : TauCeti.IsCoupling (ν₀.prod ν₁) ν₀ ν₁ := TauCeti.isCoupling_prod _ _
        refine ne_top_of_le_ne_top ?_ (iInf₂_le (ν₀.prod ν₁) hprod)
        rw [lintegral_fintype]
        exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
          (ENNReal.sum_lt_top.mpr fun z _ ↦
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne
      exact (ENNReal.toReal_ofReal hDh_pos.le).symm.trans_le
        (ENNReal.toReal_mono hed_ne_top hed_ge)
    -- Combine `0 ≤ Ent(η)` with `Ent(η) ≤ log 2 - K * (D - h)^2 / 8 < 0`:
    rw [hEnt₀, hEnt₁, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
      at hBineq
    have hreal_le : (0 : ℝ) ≤ (1 - 1 / 2) * Real.log 2 + 1 / 2 * Real.log 2 -
        K / 2 * (1 / 2) * (1 - 1 / 2) * (perturbedWassersteinSigned K h ν₀ ν₁) ^ 2 :=
      EReal.coe_le_coe_iff.mp (hEntη_nonneg.trans hBineq)
    have hsq_ge : (D - h) ^ 2 ≤ (perturbedWassersteinSigned K h ν₀ ν₁) ^ 2 :=
      pow_le_pow_left₀ hDh_pos.le hdW_ge 2
    have hK_mul : 8 * Real.log 2 < K * (D - h) ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hDh_pos)).mp hK
    nlinarith

/-- **Part 2 of `thm_sharp_vacuity_calibration` (Exact $K = 0$ vacuity thresholds, L1668–1670)**:
for any metric-measure space $M$ with bounded support of diameter
$D := \operatorname{diam}(\operatorname{supp}[m])$ and any $\Lambda \ge 1$, $N \ge 1$:
* `RoughLambdaCD M Λ h N` holds for all $h \ge D / (4\Lambda)$;
* `RoughCD M h 0 N` and `RoughCurv M h 0` hold for all $h \ge D / 4$;
* `RoughCDs M h 0 N` holds for all $h \ge D / 2$. -/
theorem sharp_vacuity_zero_thresholds (M : TauCeti.MetricMeasureSpace X)
    (hbdd : Bornology.IsBounded M.support) :
    let D := Metric.diam M.support
    (∀ {Λ h N : ℝ}, 1 ≤ Λ → 1 ≤ N → D / (4 * Λ) ≤ h → RoughLambdaCD M Λ h N) ∧
    (∀ {h N : ℝ}, 1 ≤ N → D / 4 ≤ h → RoughCD M h 0 N ∧ RoughCurv M h 0) ∧
    (∀ {h N : ℝ}, 1 ≤ N → D / 2 ≤ h → RoughCDs M h 0 N) := by
  dsimp only
  set D := Metric.diam M.support
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hfin : IsFiniteMeasure M.reference := by
    refine ⟨?_⟩
    have huniv : (Set.univ : Set X) = M.support ∪ M.supportᶜ := (Set.union_compl_self _).symm
    calc M.reference Set.univ
        ≤ M.reference M.support + M.reference M.supportᶜ := by
          rw [huniv]; exact measure_union_le _ _
      _ = M.reference M.support := by rw [M.measure_compl_support, add_zero]
      _ < ∞ := M.finite_bounded M.support hbdd
  have mk_mix : ∀ (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X),
      ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 X,
          ((η : ProbabilityMeasure X) : Measure X) =
            ENNReal.ofReal (1 - t) • ((μ₀ : ProbabilityMeasure X) : Measure X) +
              ENNReal.ofReal t • ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
          ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
          Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
          dist μ₀ μ₁ ≤ D ∧
          dist μ₀ η ^ 2 ≤ t * dist μ₀ μ₁ ^ 2 ∧
          dist η μ₁ ^ 2 ≤ (1 - t) * dist μ₀ μ₁ ^ 2 := by
    intro μ₀ μ₁ hac₀ hac₁ t ht
    set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
    set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
    set η_m : Measure X := ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁
    have hprob_η : IsProbabilityMeasure η_m := by
      refine ⟨?_⟩
      simp only [η_m, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
    have hac_η : η_m ≪ M.reference :=
      (hac₀.smul_left (ENNReal.ofReal (1 - t))).add_left (hac₁.smul_left (ENNReal.ofReal t))
    have hae_η : ∀ᵐ x ∂η_m, x ∈ M.support := mem_ae_iff.mpr (hac_η M.measure_compl_support)
    have hsupp_η : η_m.support ⊆ M.support :=
      Measure.support_subset_of_isClosed M.isClosed_support hae_η
    have hne_supp : M.support.Nonempty := by
      have hc : ν₀ M.supportᶜ = 0 := hac₀ M.measure_compl_support
      have hsum : ν₀ M.support + ν₀ M.supportᶜ = 1 := by
        rw [measure_add_measure_compl M.isClosed_support.measurableSet, measure_univ]
      rw [hc, add_zero] at hsum
      exact nonempty_of_measure_ne_zero (hsum ▸ one_ne_zero)
    obtain ⟨x₀, _⟩ := hne_supp
    let η : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk η_m.toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hbdd (by simpa using hae_η))
    have hη_coe : ((η : ProbabilityMeasure X) : Measure X) = η_m := by simp [η]
    -- `dist μ₀ μ₁ ≤ D`:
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
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal hD_nn)
    -- `dist μ₀ η ^ 2 ≤ t * dist μ₀ μ₁ ^ 2` and symmetric right bound:
    have hab : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
    have hd_left : dist μ₀ η ^ 2 ≤ t * dist μ₀ μ₁ ^ 2 := by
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
      simpa only [TauCeti.WassersteinSpace.dist_def, hη_coe, η_m] using hreal
    have hd_right : dist η μ₁ ^ 2 ≤ (1 - t) * dist μ₀ μ₁ ^ 2 := by
      have hab' : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by rw [add_comm]; exact hab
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
    exact ⟨η, hη_coe, hη_coe ▸ hac_η, hη_coe ▸ hbdd.subset hsupp_η, hd01, hd_left, hd_right⟩
  -- Rényi & Boltzmann convexity of the linear mixture `η_t` (obtained by evaluating
  -- `prop_vacuity_threshold` or directly from concavity of `r * r ^ (-N'⁻¹)` and `r * log r`):
  have hRenyi_mix : ∀ {μ₀ μ₁ η : TauCeti.WassersteinSpace 2 X}
      (hac₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference)
      (hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference)
      {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      (hη : ((η : ProbabilityMeasure X) : Measure X) =
        ENNReal.ofReal (1 - t) • ((μ₀ : ProbabilityMeasure X) : Measure X) +
          ENNReal.ofReal t • ((μ₁ : ProbabilityMeasure X) : Measure X))
      {N' : ℝ} (hN' : 1 ≤ N'),
      TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
        ((1 - t : ℝ) : EReal) *
          TauCeti.renyiEntropy N' M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) +
        ((t : ℝ) : EReal) *
          TauCeti.renyiEntropy N' M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) := by
    intro μ₀ μ₁ η hac₀ hac₁ t ht hη N' hN'
    set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
    set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
    set m := M.reference
    have hN'0 : 0 < N' := zero_lt_one.trans_le hN'
    rw [renyi_convex_rhs_eq_distortionTau_zero (h := 0) hac₀ hac₁
      (TauCeti.isCoupling_prod ν₀ ν₁) hN'0 ht]
    have hsmul (c : ℝ≥0∞) (ν : Measure X) (hac : ν ≪ m) [IsFiniteMeasure ν] :
        c • ν = m.withDensity (fun x ↦ c * ν.rnDeriv m x) := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν m hac]
      ext s hs
      rw [smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
        ← lintegral_const_mul c (Measure.measurable_rnDeriv ν m)]
    have hη_wd : ((η : ProbabilityMeasure X) : Measure X) =
        m.withDensity (fun x ↦
          ENNReal.ofReal (1 - t) * ν₀.rnDeriv m x + ENNReal.ofReal t * ν₁.rnDeriv m x) := by
      rw [hη, hsmul _ ν₀ hac₀, hsmul _ ν₁ hac₁]
      exact (withDensity_add_left
        (measurable_const.mul (Measure.measurable_rnDeriv ν₀ m)) _).symm
    have hdens_meas : Measurable fun x ↦
        ENNReal.ofReal (1 - t) * ν₀.rnDeriv m x + ENNReal.ofReal t * ν₁.rnDeriv m x :=
      (measurable_const.mul (Measure.measurable_rnDeriv ν₀ m)).add
        (measurable_const.mul (Measure.measurable_rnDeriv ν₁ m))
    rw [hη_wd, TauCeti.renyiEntropy_withDensity hdens_meas.aemeasurable (Or.inl hN'0),
      lintegral_distortionTau_zero_eq (TauCeti.isCoupling_prod ν₀ ν₁),
      EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    have hf₀ : Measurable fun x : X ↦ ν₀.rnDeriv m x ^ (-N'⁻¹) :=
      (Measure.measurable_rnDeriv ν₀ m).pow_const _
    have hf₁ : Measurable fun x : X ↦ ν₁.rnDeriv m x ^ (-N'⁻¹) :=
      (Measure.measurable_rnDeriv ν₁ m).pow_const _
    have hm₀ : Measurable fun x : X ↦ ν₀.rnDeriv m x * ν₀.rnDeriv m x ^ (-N'⁻¹) :=
      (Measure.measurable_rnDeriv ν₀ m).mul hf₀
    have hm₁ : Measurable fun x : X ↦ ν₁.rnDeriv m x * ν₁.rnDeriv m x ^ (-N'⁻¹) :=
      (Measure.measurable_rnDeriv ν₁ m).mul hf₁
    have hm₀c : Measurable fun x : X ↦
        ENNReal.ofReal (1 - t) * (ν₀.rnDeriv m x * ν₀.rnDeriv m x ^ (-N'⁻¹)) :=
      measurable_const.mul hm₀
    rw [← lintegral_rnDeriv_mul hac₀ hf₀.aemeasurable,
      ← lintegral_rnDeriv_mul hac₁ hf₁.aemeasurable,
      ← lintegral_const_mul _ hm₀, ← lintegral_const_mul _ hm₁,
      ← lintegral_add_left hm₀c]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top ν₀ m, Measure.rnDeriv_lt_top ν₁ m] with x hx₀ hx₁
    -- Pointwise concavity on `ℝ≥0∞`:
    set a := ENNReal.ofReal (1 - t)
    set b := ENNReal.ofReal t
    have hab : a + b = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
    have hmix_fin : a * ν₀.rnDeriv m x + b * ν₁.rnDeriv m x ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx₀.ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx₁.ne⟩
    rcases hN'.eq_or_lt with rfl | hN'1
    · have hmul_inv (z : ℝ≥0∞) (hz : z ≠ ∞) :
          z * z ^ (-(1 : ℝ)⁻¹) = if z = 0 then 0 else 1 := by
        rw [inv_one, ENNReal.rpow_neg_one]
        split_ifs with h0
        · subst h0; simp
        · exact ENNReal.mul_inv_cancel h0 hz
      rw [hmul_inv _ hx₀.ne, hmul_inv _ hx₁.ne, hmul_inv _ hmix_fin]
      by_cases h01 : a * ν₀.rnDeriv m x + b * ν₁.rnDeriv m x = 0
      · rw [ite_eq_left h01]
        simp only [add_eq_zero, mul_eq_zero] at h01
        rcases h01.1 with ha0 | hr0 <;> rcases h01.2 with hb0 | hr1
        · rw [ha0, hb0, zero_add] at hab; exact absurd hab zero_ne_one
        · simp [ha0, hr1]
        · simp [hr0, hb0]
        · simp [hr0, hr1]
      · rw [ite_eq_right h01]
        have hle0 : (if ν₀.rnDeriv m x = 0 then (0 : ℝ≥0∞) else 1) ≤ 1 := by split_ifs <;> simp
        have hle1 : (if ν₁.rnDeriv m x = 0 then (0 : ℝ≥0∞) else 1) ≤ 1 := by split_ifs <;> simp
        calc a * (if ν₀.rnDeriv m x = 0 then 0 else 1) +
              b * (if ν₁.rnDeriv m x = 0 then 0 else 1)
            ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_right hle0 a) (mul_le_mul_right hle1 b)
          _ = 1 := by simpa [mul_one] using hab
    · set p : ℝ := 1 - N'⁻¹
      have hp0 : 0 < p := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'1)
      have hp1 : p ≤ 1 := sub_le_self 1 (inv_nonneg.mpr (zero_le_one.trans hN'1.le))
      have hmul_rpow (z : ℝ≥0∞) (hz : z ≠ ∞) : z * z ^ (-N'⁻¹) = z ^ p := by
        rcases eq_or_ne z 0 with rfl | hz0
        · simp [ENNReal.zero_rpow_of_pos hp0]
        · rw [show p = 1 + (-N'⁻¹) by ring, ENNReal.rpow_add _ _ hz0 hz, ENNReal.rpow_one]
      rw [hmul_rpow _ hx₀.ne, hmul_rpow _ hx₁.ne, hmul_rpow _ hmix_fin]
      set r₀ := (ν₀.rnDeriv m x).toReal
      set r₁ := (ν₁.rnDeriv m x).toReal
      have hreal : (1 - t) * r₀ ^ p + t * r₁ ^ p ≤ ((1 - t) * r₀ + t * r₁) ^ p := by
        simpa only [smul_eq_mul] using
          (Real.concaveOn_rpow hp0.le hp1).2 (mem_Ici.mpr ENNReal.toReal_nonneg)
            (mem_Ici.mpr ENNReal.toReal_nonneg) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have hof := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht.2)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          (mul_nonneg ht.1 (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
        ENNReal.ofReal_mul (sub_nonneg.mpr ht.2), ENNReal.ofReal_mul ht.1,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ← ENNReal.ofReal_rpow_of_nonneg
          (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ENNReal.toReal_nonneg)
            (mul_nonneg ht.1 ENNReal.toReal_nonneg)) hp0.le,
        ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht.2) ENNReal.toReal_nonneg)
          (mul_nonneg ht.1 ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (sub_nonneg.mpr ht.2), ENNReal.ofReal_mul ht.1,
        ENNReal.ofReal_toReal hx₀.ne, ENNReal.ofReal_toReal hx₁.ne] at hof
      exact hof
  -- Now prove the three `K = 0` threshold statements:
  have hLambda : ∀ {Λ h N : ℝ}, 1 ≤ Λ → 1 ≤ N → D / (4 * Λ) ≤ h → RoughLambdaCD M Λ h N := by
    intro Λ h N hΛ hN hh μ₀ μ₁ hac₀ hac₁ _ _ t ht
    obtain ⟨η, hη, hacη, hbη, hd01, hd_left, hd_right⟩ := mk_mix μ₀ μ₁ hac₀ hac₁ t ht
    set W := dist μ₀ μ₁
    have hW_nn : 0 ≤ W := dist_nonneg
    have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
    have hleft_le : dist μ₀ η ≤ t * Λ * W + h := by
      have hd_sqrt : dist μ₀ η ≤ Real.sqrt t * W := by
        have hsq : (Real.sqrt t * W) ^ 2 = t * W ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ht.1]
        nlinarith [dist_nonneg (x := μ₀) (y := η), mul_nonneg (Real.sqrt_nonneg t) hW_nn]
      have hdiff : (Real.sqrt t - Λ * t) * W ≤ W / (4 * Λ) := by
        have h1 := mul_le_mul_of_nonneg_right (v3_sqrt_sub_lambda_mul_le hΛ ht.1) hW_nn
        linarith [show 1 / (4 * Λ) * W = W / (4 * Λ) by ring]
      have hWD : W / (4 * Λ) ≤ D / (4 * Λ) :=
        div_le_div_of_nonneg_right hd01 (by positivity)
      linarith
    have hright_le : dist η μ₁ ≤ (1 - t) * Λ * W + h := by
      have hd_sqrt : dist η μ₁ ≤ Real.sqrt (1 - t) * W := by
        have hsq : (Real.sqrt (1 - t) * W) ^ 2 = (1 - t) * W ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht.2)]
        nlinarith [dist_nonneg (x := η) (y := μ₁),
          mul_nonneg (Real.sqrt_nonneg (1 - t)) hW_nn]
      have hdiff : (Real.sqrt (1 - t) - Λ * (1 - t)) * W ≤ W / (4 * Λ) := by
        have h1 := mul_le_mul_of_nonneg_right
          (v3_sqrt_sub_lambda_mul_le hΛ (sub_nonneg.mpr ht.2)) hW_nn
        linarith [show 1 / (4 * Λ) * W = W / (4 * Λ) by ring]
      have hWD : W / (4 * Λ) ≤ D / (4 * Λ) :=
        div_le_div_of_nonneg_right hd01 (by positivity)
      linarith
    exact ⟨η, hacη, hbη, ⟨hleft_le, hright_le⟩,
      fun N' hN' ↦ hRenyi_mix hac₀ hac₁ ht hη (hN.trans hN')⟩
  refine ⟨hLambda, fun {h N} hN hh ↦ ?_, fun {h N} hN hh ↦ ?_⟩
  · have hCD : RoughCD M h 0 N :=
      (roughLambdaCD_one_iff_roughCD_zero M hN).mp
        (hLambda le_rfl hN (by simpa using hh))
    have hCurv : RoughCurv M h 0 := by
      intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ hEnt₀ hEnt₁ t ht
      obtain ⟨η, hη, hacη, hbη, hd01, hd_left, hd_right⟩ := mk_mix μ₀ μ₁ hac₀ hac₁ t ht
      set W := dist μ₀ μ₁
      have hW_nn : 0 ≤ W := dist_nonneg
      have hleft_le : dist μ₀ η ≤ t * W + h := by
        have hd_sqrt : dist μ₀ η ≤ Real.sqrt t * W := by
          have hsq : (Real.sqrt t * W) ^ 2 = t * W ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.1]
          nlinarith [dist_nonneg (x := μ₀) (y := η), mul_nonneg (Real.sqrt_nonneg t) hW_nn]
        have hdiff := mul_le_mul_of_nonneg_right
          (v3_sqrt_sub_lambda_mul_le (Λ := 1) le_rfl ht.1) hW_nn
        have hWD : W / 4 ≤ D / 4 := div_le_div_of_nonneg_right hd01 (by norm_num)
        linarith [v3_sharp_calib_weak_quarter_le hh]
      have hright_le : dist η μ₁ ≤ (1 - t) * W + h := by
        have hd_sqrt : dist η μ₁ ≤ Real.sqrt (1 - t) * W := by
          have hsq : (Real.sqrt (1 - t) * W) ^ 2 = (1 - t) * W ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht.2)]
          nlinarith [dist_nonneg (x := η) (y := μ₁),
            mul_nonneg (Real.sqrt_nonneg (1 - t)) hW_nn]
        have hdiff := mul_le_mul_of_nonneg_right
          (v3_sqrt_sub_lambda_mul_le (Λ := 1) le_rfl (sub_nonneg.mpr ht.2)) hW_nn
        have hWD : W / 4 ≤ D / 4 := div_le_div_of_nonneg_right hd01 (by norm_num)
        linarith [v3_sharp_calib_weak_quarter_le hh]
      refine ⟨η, hacη, hbη, ⟨hleft_le, hright_le⟩, ?_⟩
      simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero]
      -- Extract Boltzmann convexity of `(1 - t) ν₀ + t ν₁` directly via `Real.convexOn_mul_log`:
      set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
      set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
      set m := M.reference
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
        rw [hη, hsmul _ ν₀ hac₀, hsmul _ ν₁ hac₁, ← withDensity_add_left hm0]
        refine withDensity_congr_ae ?_
        filter_upwards [Measure.rnDeriv_lt_top ν₀ m, Measure.rnDeriv_lt_top ν₁ m] with x hx₀ hx₁
        simp only [f_nn, Pi.add_apply, ENNReal.coe_add, ENNReal.coe_mul,
          ENNReal.coe_toNNReal hx₀.ne, ENNReal.coe_toNNReal hx₁.ne, ENNReal.ofReal]
      have hpoint (x : X) :
          (f_nn x : ℝ) * Real.log (f_nn x : ℝ) ≤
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
    exact ⟨hCD, hCurv⟩
  · -- Strong `h ≥ D / 2 ⇒ RoughCDs M h 0 N`:
    rw [← roughLambdaCDs_one_iff_roughCDs_zero M hN]
    intro μ₀ μ₁ hac₀ hac₁ _ _ t ht
    obtain ⟨η, hη, hacη, hbη, hd01, hd_left, hd_right⟩ := mk_mix μ₀ μ₁ hac₀ hac₁ t ht
    refine ⟨η, hacη, hbη, ?_, fun N' hN' ↦ hRenyi_mix hac₀ hac₁ ht hη (hN.trans hN')⟩
    rw [isStrongLambdaRoughIntermediate_one_iff]
    unfold IsStrongRoughIntermediate
    have h1 := mul_le_mul_of_nonneg_left hd_left (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left hd_right ht.1
    have ht_quarter : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hW_sq : dist μ₀ μ₁ ^ 2 ≤ D ^ 2 := by nlinarith [dist_nonneg (x := μ₀) (y := μ₁)]
    have hh_nn : 0 ≤ h := by linarith [v3_sharp_calib_strong_half_le hh]
    have hh_sq : (D / 2) ^ 2 ≤ h ^ 2 := by nlinarith
    nlinarith [sq_nonneg (dist μ₀ μ₁)]

/-- **Part 3 of `thm_sharp_vacuity_calibration` (Strong $D / 2$ sharpness on $X_2$, L1671–1672)**:
for every $D > 0$, $h \in (0, D / 2)$, $K \in \mathbb{R}$, and $N \ge 1$, the symmetric two-point
space $X_2$ admits no strong $h$-rough $\frac{1}{2}$-intermediate point between $\delta_{x_0}$ and
$\delta_{x_1}$ in $\mathcal{P}_2(X_2, d)$, and hence fails `RoughCDs (symTwoPointMMS D) h K N`. -/
theorem sharp_vacuity_strong_half_sharp {D h : ℝ} (hD : 0 < D) (hh : h ∈ Ioo 0 (D / 2))
    (K : ℝ) {N : ℝ} (_hN : 1 ≤ N) :
    (¬ ∃ η : TauCeti.WassersteinSpace 2 (TwoPointSpace D),
        IsStrongRoughIntermediate h (diracWasserstein (twoPt₀ D))
          (diracWasserstein (twoPt₁ D)) (1 / 2) η) ∧
    ¬ RoughCDs (symTwoPointMMS D) h K N := by
  have hno_mid : ¬ ∃ η : TauCeti.WassersteinSpace 2 (TwoPointSpace D),
      IsStrongRoughIntermediate h (diracWasserstein (twoPt₀ D))
        (diracWasserstein (twoPt₁ D)) (1 / 2) η := by
    rintro ⟨η, hs⟩
    unfold IsStrongRoughIntermediate at hs
    obtain ⟨hp_mem, hp₀_eq, hη_eq⟩ := twoPoint_prob_masses η
    set p := (((η : ProbabilityMeasure (TwoPointSpace D)) :
      Measure (TwoPointSpace D)) {twoPt₁ D}).toReal
    have hd01 : dist (diracWasserstein (twoPt₀ D)) (diracWasserstein (twoPt₁ D)) ^ 2 = D ^ 2 := by
      rw [← twoPointWS_zero_eq_dirac, ← twoPointWS_one_eq_dirac,
        dist_sq_twoPointWS hD ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
      norm_num
    have hd0η : dist (diracWasserstein (twoPt₀ D)) η ^ 2 = p * D ^ 2 := by
      rw [hη_eq, ← twoPointWS_zero_eq_dirac, dist_sq_twoPointWS hD ⟨le_rfl, zero_le_one⟩ hp_mem,
        sub_zero, abs_of_nonneg hp_mem.1]
    have hdη1 : dist η (diracWasserstein (twoPt₁ D)) ^ 2 = (1 - p) * D ^ 2 := by
      rw [hη_eq, ← twoPointWS_one_eq_dirac, dist_sq_twoPointWS hD hp_mem ⟨zero_le_one, le_rfl⟩,
        abs_of_nonneg (sub_nonneg.mpr hp_mem.2)]
    rw [hd01, hd0η, hdη1] at hs
    have hh_sq : h ^ 2 < (D / 2) ^ 2 := by nlinarith [hh.1, hh.2]
    nlinarith
  refine ⟨hno_mid, fun hCDs ↦ hno_mid ?_⟩
  set M2 := symTwoPointMMS D
  have hm_pos : ∀ x : TwoPointSpace D, 0 < M2.reference {x} := by
    intro x
    change 0 < (asymTwoPointMMS D (1 / 2)).reference {x}
    rw [asymTwoPointMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact asymTwoPointMeasure_pos D (1 / 2) x
  obtain ⟨hac₀, _, _, _⟩ := finite_discrete_entropies M2.reference
    ((diracWasserstein (twoPt₀ D) : ProbabilityMeasure (TwoPointSpace D)) :
      Measure (TwoPointSpace D)) hm_pos
  obtain ⟨hac₁, _, _, _⟩ := finite_discrete_entropies M2.reference
    ((diracWasserstein (twoPt₁ D) : ProbabilityMeasure (TwoPointSpace D)) :
      Measure (TwoPointSpace D)) hm_pos
  obtain ⟨_, _, hall⟩ := hCDs hac₀ hac₁
    (BoundedSpace.bounded_univ.subset (subset_univ _))
    (BoundedSpace.bounded_univ.subset (subset_univ _))
  obtain ⟨η, _, _, hstrong, _⟩ := hall (1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨η, hstrong⟩

/-- **Part 4 of `thm_sharp_vacuity_calibration` (Weak $D / (4\Lambda)$ and $D / 4$ sharpness on
$X_{2, \varepsilon}$, L1673–1676)**:
* for every $\Lambda \ge 1$, $N \ge 1$, and $h \in [0, D / (4\Lambda))$, there exists
  $\varepsilon_0 \in (0, 1)$ such that for all $\varepsilon \in (0, \varepsilon_0)$,
  `¬ RoughLambdaCD (asymTwoPointMMS D ε) Λ h N`;
* when $\Lambda = 1$ and $h \in (0, D / 4)$, there exists $\varepsilon_0 \in (0, 1)$ such that for
  all $\varepsilon \in (0, \varepsilon_0)$,
  `¬ RoughCD (asymTwoPointMMS D ε) h 0 N ∧ ¬ RoughCurv (asymTwoPointMMS D ε) h 0`. -/
theorem sharp_vacuity_weak_asymmetric_sharp {D : ℝ} (hD : 0 < D) :
    (∀ {Λ h N : ℝ}, 1 ≤ Λ → 1 ≤ N → h ∈ Ico 0 (D / (4 * Λ)) →
      ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        ¬ RoughLambdaCD (asymTwoPointMMS D ε) Λ h N) ∧
    (∀ {h N : ℝ}, 1 ≤ N → h ∈ Ioo 0 (D / 4) →
      ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        ¬ RoughCD (asymTwoPointMMS D ε) h 0 N ∧ ¬ RoughCurv (asymTwoPointMMS D ε) h 0) := by
  have hpart1 : ∀ {Λ h N : ℝ}, 1 ≤ Λ → 1 ≤ N → h ∈ Ico 0 (D / (4 * Λ)) →
      ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        ¬ RoughLambdaCD (asymTwoPointMMS D ε) Λ h N := by
    intro Λ h N hΛ hN hh
    have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
    set t_star : ℝ := 1 / (4 * Λ ^ 2)
    have ht_pos : 0 < t_star := by positivity
    have ht_le_quarter : t_star ≤ 1 / 4 := by
      dsimp only [t_star]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
    have ht_mem : t_star ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le_quarter.trans (by norm_num)⟩
    set α : ℝ := 1 / (4 * Λ) + h / D
    have hα_pos : 0 < α := add_pos_of_pos_of_nonneg (by positivity) (div_nonneg hh.1 hD.le)
    have hα_lt : α < 1 / (2 * Λ) := by
      have hh_div : h / D < 1 / (4 * Λ) := by
        rw [div_lt_iff₀ hD]
        linarith [hh.2, show 1 / (4 * Λ) * D = D / (4 * Λ) by ring]
      have htwo : 1 / (4 * Λ) + 1 / (4 * Λ) = 1 / (2 * Λ) := by ring
      dsimp only [α]
      linarith
    set p_max : ℝ := α ^ 2
    have hpmax_pos : 0 < p_max := sq_pos_of_pos hα_pos
    have hpmax_lt : p_max < t_star := by
      have hsq : α ^ 2 < (1 / (2 * Λ)) ^ 2 := by nlinarith
      have heq : (1 / (2 * Λ)) ^ 2 = t_star := by
        dsimp only [t_star]
        ring
      rwa [heq] at hsq
    have hpmax_lt_one : p_max < 1 := hpmax_lt.trans_le ht_mem.2
    -- Choose `N' ≥ max N 2` large enough that `p_max ^ (1 - 1 / N') < t_star`:
    have htend_N : Tendsto (fun k : ℕ ↦ p_max ^ (1 - ((k : ℝ) + 2)⁻¹)) atTop (nhds p_max) := by
      conv in nhds p_max => rw [← Real.rpow_one p_max]
      refine (ContinuousAt.tendsto (Real.continuousAt_const_rpow hpmax_pos.ne')).comp ?_
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    obtain ⟨k₀, hk₀⟩ := (htend_N.eventually (gt_mem_nhds hpmax_lt)).exists_forall_of_atTop
    let k₁ : ℕ := max k₀ (Nat.ceil N)
    let N' : ℝ := (k₁ : ℝ) + 2
    have hN'_ge_N : N ≤ N' := by
      have hceil : N ≤ (Nat.ceil N : ℝ) := Nat.le_ceil N
      have hle : (Nat.ceil N : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hN'_gt_one : 1 < N' := by
      dsimp only [N']
      linarith [Nat.cast_nonneg (α := ℝ) k₁]
    have hN'_pos : 0 < N' := zero_lt_one.trans hN'_gt_one
    have hpmax_rpow_lt : p_max ^ (1 - N'⁻¹) < t_star := hk₀ k₁ (le_max_left _ _)
    -- As `ε → 0⁺`, `ε ^ (1/N') + p_max^(1 - 1/N') * (1 - ε)^(1/N')` tends to `p_max^(1 - 1/N')`,
    -- while `(1 - t_star) * ε^(1/N') + t_star * (1 - ε)^(1/N')` tends to `t_star`:
    let gap : ℝ → ℝ := fun ε ↦
      ((1 - t_star) * ε ^ (N'⁻¹) + t_star * (1 - ε) ^ (N'⁻¹)) -
        (ε ^ (N'⁻¹) + p_max ^ (1 - N'⁻¹) * (1 - ε) ^ (N'⁻¹))
    have hgap_cont : ContinuousAt gap 0 := by
      have hinv_nn : 0 ≤ N'⁻¹ := inv_nonneg.mpr hN'_pos.le
      have hc1 : ContinuousAt (fun ε : ℝ ↦ ε ^ (N'⁻¹)) 0 :=
        Real.continuous_rpow_const hinv_nn |>.continuousAt
      have hc2 : ContinuousAt (fun ε : ℝ ↦ (1 - ε) ^ (N'⁻¹)) 0 :=
        (Real.continuous_rpow_const hinv_nn).continuousAt.comp
          (continuousAt_const.sub continuousAt_id)
      exact ((continuousAt_const.mul hc1).add (continuousAt_const.mul hc2)).sub
        (hc1.add (continuousAt_const.mul hc2))
    have hgap0 : 0 < gap 0 := by
      have hinv_ne : N'⁻¹ ≠ 0 := inv_ne_zero hN'_pos.ne'
      simp only [gap, Real.zero_rpow hinv_ne, sub_zero, Real.one_rpow, mul_zero, zero_add, mul_one]
      linarith
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hgap_cont (gap 0 / 2) (by linarith)
    let ε₀ : ℝ := min (1 / 2) (δ / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by linarith)
    have hε₀_lt_one : ε₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨ε₀, ⟨hε₀_pos, hε₀_lt_one⟩, fun ε hε hLCD ↦ ?_⟩
    have hε_Ioo : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hε₀_lt_one⟩
    have hgap_pos : 0 < gap ε := by
      have hdist : dist ε 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
        exact hε.2.trans_le ((min_le_right _ _).trans (by linarith))
      have hball := hδ_ball hdist
      rw [Real.dist_eq] at hball
      linarith [(abs_lt.mp hball).1]
    set Mε := asymTwoPointMMS D ε
    have hm_ref : Mε.reference = asymTwoPointMeasure D ε :=
      TauCeti.MetricMeasureSpace.reference_ofFinite _
    have hm_pos : ∀ x : TwoPointSpace D, 0 < Mε.reference {x} := by
      intro x; rw [hm_ref]; exact asymTwoPointMeasure_pos D ε x
    have hm₀ : (Mε.reference {twoPt₀ D}).toReal = ε := by
      rw [hm_ref, asymTwoPointMeasure_apply_twoPt₀, ite_eq_left hε_Ioo,
        ENNReal.toReal_ofReal hε.1.le]
    have hm₁ : (Mε.reference {twoPt₁ D}).toReal = 1 - ε := by
      rw [hm_ref, asymTwoPointMeasure_apply_twoPt₁, ite_eq_left hε_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hε_Ioo.2.le)]
    set μ₀ := diracWasserstein (twoPt₀ D)
    set μ₁ := diracWasserstein (twoPt₁ D)
    set ν₀ := ((μ₀ : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
    set ν₁ := ((μ₁ : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
    obtain ⟨hac₀, _, hR₀, _⟩ := finite_discrete_entropies Mε.reference ν₀ hm_pos
    obtain ⟨hac₁, _, hR₁, _⟩ := finite_discrete_entropies Mε.reference ν₁ hm_pos
    obtain ⟨η, _, _, hrough, hS⟩ := hLCD hac₀ hac₁
      (BoundedSpace.bounded_univ.subset (subset_univ _))
      (BoundedSpace.bounded_univ.subset (subset_univ _)) t_star ht_mem
    set νη := ((η : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
    obtain ⟨hp_mem, hp₀_eq, hη_eq⟩ := twoPoint_prob_masses η
    set p := (νη {twoPt₁ D}).toReal
    -- Transport bound `dist μ₀ η ≤ t_star * Λ * D + h` forces `p ≤ p_max`:
    have hp_le_pmax : p ≤ p_max := by
      have hd01 : dist μ₀ μ₁ = D := by
        dsimp only [μ₀, μ₁]
        rw [← twoPointWS_zero_eq_dirac, ← twoPointWS_one_eq_dirac,
          dist_twoPointWS hD ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
        simp
      have hd0η : dist μ₀ η = Real.sqrt p * D := by
        dsimp only [μ₀]
        rw [hη_eq, ← twoPointWS_zero_eq_dirac, dist_twoPointWS hD ⟨le_rfl, zero_le_one⟩ hp_mem,
          sub_zero, abs_of_nonneg hp_mem.1]
      have h1 := hrough.1
      rw [hd01, hd0η] at h1
      have hsqrt_le : Real.sqrt p ≤ α := by
        have hmul : Real.sqrt p * D ≤ α * D := by
          have hrhs : t_star * Λ * D + h = α * D := by
            dsimp only [t_star, α]
            field_simp [hΛ_pos.ne', hD.ne']
          linarith
        exact le_of_mul_le_mul_right hmul hD
      have hsq : Real.sqrt p ^ 2 ≤ α ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg p) hsqrt_le 2
      rwa [Real.sq_sqrt hp_mem.1] at hsq
    -- Evaluate Rényi entropies at `N'` and derive contradiction with `0 < gap ε`:
    obtain ⟨_, _, hRη, _⟩ := finite_discrete_entropies Mε.reference νη hm_pos
    have hSN' := hS N' hN'_ge_N
    have hS₀_eq : TauCeti.renyiEntropy N' Mε.reference ν₀ =
        -((ENNReal.ofReal (ε ^ (N'⁻¹)) : ℝ≥0∞) : EReal) := by
      rw [hR₀ hN'_pos, finite_discrete_renyi_sum_eq_one_sub_inv _ _ hm_pos hN'_gt_one,
        sum_twoPointSpace, hm₀, hm₁]
      have h00 : ν₀ {twoPt₀ D} = 1 := by simp [ν₀, μ₀]
      have h01 : ν₀ {twoPt₁ D} = 0 := by
        simp [ν₀, μ₀, Measure.dirac_apply' _ (measurableSet_singleton _), (twoPt₀_ne_twoPt₁ D).symm]
      rw [h00, h01, ENNReal.toReal_one, ENNReal.toReal_zero, zero_div,
        Real.zero_rpow (sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'_gt_one)).ne', mul_zero, add_zero]
      have hexp : ε * (1 / ε) ^ (1 - N'⁻¹) = ε ^ (N'⁻¹) := by
        rw [one_div, Real.inv_rpow hε.1.le, ← Real.rpow_neg hε.1.le,
          ← Real.rpow_one_add' hε.1.le (by linarith [inv_pos.mpr hN'_pos])]
        ring_nf
      rw [hexp]
    have hS₁_eq : TauCeti.renyiEntropy N' Mε.reference ν₁ =
        -((ENNReal.ofReal ((1 - ε) ^ (N'⁻¹)) : ℝ≥0∞) : EReal) := by
      rw [hR₁ hN'_pos, finite_discrete_renyi_sum_eq_one_sub_inv _ _ hm_pos hN'_gt_one,
        sum_twoPointSpace, hm₀, hm₁]
      have h10 : ν₁ {twoPt₀ D} = 0 := by
        simp [ν₁, μ₁, Measure.dirac_apply' _ (measurableSet_singleton _), twoPt₀_ne_twoPt₁ D]
      have h11 : ν₁ {twoPt₁ D} = 1 := by simp [ν₁, μ₁]
      rw [h10, h11, ENNReal.toReal_zero, ENNReal.toReal_one, zero_div,
        Real.zero_rpow (sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'_gt_one)).ne', mul_zero, zero_add]
      have hexp : (1 - ε) * (1 / (1 - ε)) ^ (1 - N'⁻¹) = (1 - ε) ^ (N'⁻¹) := by
        have h1ε : 0 < 1 - ε := sub_pos.mpr hε_Ioo.2
        rw [one_div, Real.inv_rpow h1ε.le, ← Real.rpow_neg h1ε.le,
          ← Real.rpow_one_add' h1ε.le (by linarith [inv_pos.mpr hN'_pos])]
        ring_nf
      rw [hexp]
    have hSη_sum_le :
        (∑ y : TwoPointSpace D, (Mε.reference {y}).toReal *
            ((νη {y}).toReal / (Mε.reference {y}).toReal) ^ (1 - N'⁻¹)) ≤
          ε ^ (N'⁻¹) + p_max ^ (1 - N'⁻¹) * (1 - ε) ^ (N'⁻¹) := by
      rw [sum_twoPointSpace, hm₀, hm₁, hp₀_eq]
      have h1ε : 0 < 1 - ε := sub_pos.mpr hε_Ioo.2
      have hexp_pos : 0 < 1 - N'⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'_gt_one)
      have hterm0 : ε * ((1 - p) / ε) ^ (1 - N'⁻¹) ≤ ε ^ (N'⁻¹) := by
        rw [Real.div_rpow (sub_nonneg.mpr hp_mem.2) hε.1.le]
        have hle1 : (1 - p) ^ (1 - N'⁻¹) ≤ 1 :=
          Real.rpow_le_one (sub_nonneg.mpr hp_mem.2) (sub_le_self 1 hp_mem.1) hexp_pos.le
        have hε_eq : ε / ε ^ (1 - N'⁻¹) = ε ^ (N'⁻¹) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hε.1.le,
            ← Real.rpow_one_add' hε.1.le (by linarith [inv_pos.mpr hN'_pos])]
          ring_nf
        calc ε * ((1 - p) ^ (1 - N'⁻¹) / ε ^ (1 - N'⁻¹))
            = (1 - p) ^ (1 - N'⁻¹) * (ε / ε ^ (1 - N'⁻¹)) := by ring
          _ ≤ 1 * ε ^ (N'⁻¹) := by
              rw [hε_eq]
              exact mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hε.1.le _)
          _ = ε ^ (N'⁻¹) := one_mul _
      have hterm1 : (1 - ε) * (p / (1 - ε)) ^ (1 - N'⁻¹) ≤
          p_max ^ (1 - N'⁻¹) * (1 - ε) ^ (N'⁻¹) := by
        rw [Real.div_rpow hp_mem.1 h1ε.le]
        have hple : p ^ (1 - N'⁻¹) ≤ p_max ^ (1 - N'⁻¹) :=
          Real.rpow_le_rpow hp_mem.1 hp_le_pmax hexp_pos.le
        have h1ε_eq : (1 - ε) / (1 - ε) ^ (1 - N'⁻¹) = (1 - ε) ^ (N'⁻¹) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg h1ε.le,
            ← Real.rpow_one_add' h1ε.le (by linarith [inv_pos.mpr hN'_pos])]
          ring_nf
        calc (1 - ε) * (p ^ (1 - N'⁻¹) / (1 - ε) ^ (1 - N'⁻¹))
            = p ^ (1 - N'⁻¹) * ((1 - ε) / (1 - ε) ^ (1 - N'⁻¹)) := by ring
          _ ≤ p_max ^ (1 - N'⁻¹) * (1 - ε) ^ (N'⁻¹) := by
              rw [h1ε_eq]
              exact mul_le_mul_of_nonneg_right hple (Real.rpow_nonneg h1ε.le _)
      exact add_le_add hterm0 hterm1
    -- Extract the real inequality from `hSN'`:
    rw [hRη hN'_pos, finite_discrete_renyi_sum_eq_one_sub_inv _ _ hm_pos hN'_gt_one,
      hS₀_eq, hS₁_eq,
      ← EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr ht_mem.2) ht_mem.1,
      EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at hSN'
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr ht_mem.2), ← ENNReal.ofReal_mul ht_mem.1,
      ← ENNReal.ofReal_add
        (mul_nonneg (sub_nonneg.mpr ht_mem.2) (Real.rpow_nonneg hε.1.le _))
        (mul_nonneg ht_mem.1 (Real.rpow_nonneg (sub_pos.mpr hε_Ioo.2).le _)),
      ENNReal.ofReal_le_ofReal_iff
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _))] at hSN'
    have hcontra := hSN'.trans hSη_sum_le
    dsimp only [gap] at hgap_pos
    linarith
  refine ⟨hpart1, fun {h N} hN hh ↦ ?_⟩
  obtain ⟨ε₁, hε₁_mem, hε₁_notCD⟩ :=
    hpart1 (Λ := 1) le_rfl hN ⟨hh.1.le, by simpa using hh.2⟩
  -- For `RoughCurv (asymTwoPointMMS D ε) h 0` (`L1747–1755`):
  set p_max : ℝ := (1 / 4 + h / D) ^ 2
  have hpmax_lt : p_max < 1 / 4 := v3_broom_pmax_lt_quarter hD hh.1.le hh.2
  have hquarter_gap : 0 < 1 / 4 - p_max := sub_pos.mpr hpmax_lt
  -- Choose `ε₂ ∈ (0, 1/2)` small enough that `(1/4 - p_max) * log((1 - ε)/ε) > 2`!
  let R_exp : ℝ := Real.exp (3 / (1 / 4 - p_max))
  have hR_gt_one : 1 < R_exp := Real.one_lt_exp_iff.mpr (by positivity)
  let ε₂ : ℝ := min ε₁ (min (1 / 2) (1 / (R_exp + 1)))
  have hε₂_pos : 0 < ε₂ := lt_min hε₁_mem.1 (lt_min (by norm_num) (by positivity))
  have hε₂_lt_one : ε₂ < 1 := (min_le_left _ _).trans_lt hε₁_mem.2
  refine ⟨ε₂, ⟨hε₂_pos, hε₂_lt_one⟩, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · intro hCD
    exact hε₁_notCD ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
      ((roughLambdaCD_one_iff_roughCD_zero _ hN).mpr hCD)
  · intro hCurv
    have hε_lt_half : ε < 1 / 2 := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hε_Ioo : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith⟩
    have hε_le_R : ε < 1 / (R_exp + 1) :=
      hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hratio_gt : R_exp < (1 - ε) / ε := by
      rw [lt_div_iff₀ hε.1]
      have h1 : ε * (R_exp + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hε_le_R
      linarith
    have hlog_gt : 3 / (1 / 4 - p_max) < Real.log ((1 - ε) / ε) := by
      have h1 := Real.log_lt_log (by positivity) hratio_gt
      rwa [Real.log_exp] at h1
    have hprod_gt : 3 < (1 / 4 - p_max) * Real.log ((1 - ε) / ε) := by
      have := (div_lt_iff₀ hquarter_gap).mp hlog_gt
      linarith
    set Mε := asymTwoPointMMS D ε
    have hm_ref : Mε.reference = asymTwoPointMeasure D ε :=
      TauCeti.MetricMeasureSpace.reference_ofFinite _
    have hm_pos : ∀ x : TwoPointSpace D, 0 < Mε.reference {x} := by
      intro x; rw [hm_ref]; exact asymTwoPointMeasure_pos D ε x
    have hm₀ : (Mε.reference {twoPt₀ D}).toReal = ε := by
      rw [hm_ref, asymTwoPointMeasure_apply_twoPt₀, ite_eq_left hε_Ioo,
        ENNReal.toReal_ofReal hε.1.le]
    have hm₁ : (Mε.reference {twoPt₁ D}).toReal = 1 - ε := by
      rw [hm_ref, asymTwoPointMeasure_apply_twoPt₁, ite_eq_left hε_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hε_Ioo.2.le)]
    set μ₀ := diracWasserstein (twoPt₀ D)
    set μ₁ := diracWasserstein (twoPt₁ D)
    set ν₀ := ((μ₀ : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
    set ν₁ := ((μ₁ : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
    obtain ⟨hac₀, _, _, hB₀⟩ := finite_discrete_entropies Mε.reference ν₀ hm_pos
    obtain ⟨hac₁, _, _, hB₁⟩ := finite_discrete_entropies Mε.reference ν₁ hm_pos
    have hEnt₀ : TauCeti.boltzmannEntropy Mε.reference ν₀ =
        ((Real.log (1 / ε) : ℝ) : EReal) := by
      rw [hB₀, sum_twoPointSpace, hm₀, hm₁]
      have h00 : ν₀ {twoPt₀ D} = 1 := by simp [ν₀, μ₀]
      have h01 : ν₀ {twoPt₁ D} = 0 := by
        simp [ν₀, μ₀, Measure.dirac_apply' _ (measurableSet_singleton _), (twoPt₀_ne_twoPt₁ D).symm]
      rw [h00, h01, ENNReal.toReal_one, ENNReal.toReal_zero, zero_div, zero_mul, mul_zero, add_zero]
      congr 1
      field_simp [hε.1.ne']
    have hEnt₁ : TauCeti.boltzmannEntropy Mε.reference ν₁ =
        ((Real.log (1 / (1 - ε)) : ℝ) : EReal) := by
      rw [hB₁, sum_twoPointSpace, hm₀, hm₁]
      have h10 : ν₁ {twoPt₀ D} = 0 := by
        simp [ν₁, μ₁, Measure.dirac_apply' _ (measurableSet_singleton _), twoPt₀_ne_twoPt₁ D]
      have h11 : ν₁ {twoPt₁ D} = 1 := by simp [ν₁, μ₁]
      rw [h10, h11, ENNReal.toReal_zero, ENNReal.toReal_one, zero_div, zero_mul, mul_zero, zero_add]
      congr 1
      have h1ε : 1 - ε ≠ 0 := (sub_pos.mpr hε_Ioo.2).ne'
      field_simp [h1ε]
    obtain ⟨η, _, _, hrough, hBineq⟩ := hCurv hac₀ hac₁
      (BoundedSpace.bounded_univ.subset (subset_univ _))
      (BoundedSpace.bounded_univ.subset (subset_univ _))
      (by rw [hEnt₀]; exact EReal.coe_ne_top _)
      (by rw [hEnt₁]; exact EReal.coe_ne_top _) (1 / 4) ⟨by norm_num, by norm_num⟩
    set νη := ((η : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))
    obtain ⟨hp_mem, hp₀_eq, hη_eq⟩ := twoPoint_prob_masses η
    set p := (νη {twoPt₁ D}).toReal
    have hp_le_pmax : p ≤ p_max := by
      have hd01 : dist μ₀ μ₁ = D := by
        dsimp only [μ₀, μ₁]
        rw [← twoPointWS_zero_eq_dirac, ← twoPointWS_one_eq_dirac,
          dist_twoPointWS hD ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
        simp
      have hd0η : dist μ₀ η = Real.sqrt p * D := by
        dsimp only [μ₀]
        rw [hη_eq, ← twoPointWS_zero_eq_dirac, dist_twoPointWS hD ⟨le_rfl, zero_le_one⟩ hp_mem,
          sub_zero, abs_of_nonneg hp_mem.1]
      have h1 := hrough.1
      rw [hd01, hd0η] at h1
      have hsqrt_le : Real.sqrt p ≤ 1 / 4 + h / D := by
        have hmul : Real.sqrt p * D ≤ (1 / 4 + h / D) * D := by
          have hrhs : 1 / 4 * D + h = (1 / 4 + h / D) * D := by field_simp [hD.ne']
          linarith
        exact le_of_mul_le_mul_right hmul hD
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg p) hsqrt_le 2
      rwa [Real.sq_sqrt hp_mem.1] at hsq
    obtain ⟨_, _, _, hBη⟩ := finite_discrete_entropies Mε.reference νη hm_pos
    simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero] at hBineq
    rw [hBη, hEnt₀, hEnt₁, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff, sum_twoPointSpace, hm₀, hm₁, hp₀_eq] at hBineq
    -- Expand `ε * ((1-p)/ε * log((1-p)/ε)) + (1-ε) * (p/(1-ε) * log(p/(1-ε)))`:
    have hp_lt_one : p < 1 := hp_le_pmax.trans_lt (hpmax_lt.trans (by norm_num))
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_Ioo.2
    have hterm0 : ε * ((1 - p) / ε * Real.log ((1 - p) / ε)) =
        (1 - p) * Real.log (1 - p) - (1 - p) * Real.log ε := by
      rw [Real.log_div h1p_pos.ne' hε.1.ne']
      field_simp [hε.1.ne']
    have hterm1 : (1 - ε) * (p / (1 - ε) * Real.log (p / (1 - ε))) =
        p * Real.log p - p * Real.log (1 - ε) := by
      rcases hp_mem.1.eq_or_lt with hp0 | hp_pos
      · rw [← hp0]; simp
      · rw [Real.log_div hp_pos.ne' h1ε_pos.ne']
        field_simp [h1ε_pos.ne']
    have hrhs_log : (1 - 1 / 4) * Real.log (1 / ε) + 1 / 4 * Real.log (1 / (1 - ε)) =
        -(3 / 4) * Real.log ε - 1 / 4 * Real.log (1 - ε) := by
      rw [one_div ε, Real.log_inv, one_div (1 - ε), Real.log_inv]
      ring
    rw [hterm0, hterm1, hrhs_log] at hBineq
    have hdiff_id : ((1 - p) * Real.log (1 - p) - (1 - p) * Real.log ε +
        (p * Real.log p - p * Real.log (1 - ε))) -
        (-(3 / 4) * Real.log ε - 1 / 4 * Real.log (1 - ε)) =
        (1 / 4 - p) * Real.log ((1 - ε) / ε) + (1 - p) * Real.log (1 - p) + p * Real.log p := by
      rw [Real.log_div h1ε_pos.ne' hε.1.ne']
      ring
    have hlog_ratio_pos : 0 < Real.log ((1 - ε) / ε) :=
      Real.log_pos (by rw [one_lt_div hε.1]; linarith)
    have hmono_p : (1 / 4 - p_max) * Real.log ((1 - ε) / ε) ≤
        (1 / 4 - p) * Real.log ((1 - ε) / ε) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_ratio_pos.le
    have hlow1 := real_mul_log_ge_neg_one h1p_pos.le
    have hlow2 := real_mul_log_ge_neg_one hp_mem.1
    linarith

/-- **Theorem (`thm_sharp_vacuity_calibration`, `AlexandrovSpectralPolytopes-2026.tex`
L1661–1678)**: complete 4-part sharp vacuity calibration theorem for rough curvature-dimension
bounds on metric-measure spaces of finite positive support diameter
$D := \operatorname{diam}(\operatorname{supp}[m]) \in (0, \infty)$. -/
theorem thm_sharp_vacuity_calibration (M : TauCeti.MetricMeasureSpace X)
    (hbdd : Bornology.IsBounded M.support) (hD : 0 < Metric.diam M.support) :
    let D := Metric.diam M.support
    -- Part (1): Universal `K ≥ 0` vacuity at `h ≥ D` + exact `X_2` converse over unfixed `K > 0`
    ((∀ {h K N : ℝ}, D ≤ h → 0 ≤ K → 1 ≤ N →
        RoughCD M h K N ∧ RoughCDs M h K N ∧ RoughCurv M h K) ∧
      (∀ {h : ℝ}, h ∈ Ioo 0 D →
        (∀ {K N : ℝ}, 1 ≤ N →
          ((N = 1 ∧ 0 < K) ∨ (1 < N ∧ (N - 1) * Real.pi ^ 2 / (D - h) ^ 2 < K)) →
          ¬ RoughCD (symTwoPointMMS D) h K N ∧ ¬ RoughCDs (symTwoPointMMS D) h K N) ∧
        (∀ {K : ℝ}, 8 * Real.log 2 / (D - h) ^ 2 < K →
          ¬ RoughCurv (symTwoPointMMS D) h K))) ∧
    -- Part (2): Exact `K = 0` vacuity thresholds `D / (4Λ)`, `D / 4`, and `D / 2`
    ((∀ {Λ h N : ℝ}, 1 ≤ Λ → 1 ≤ N → D / (4 * Λ) ≤ h → RoughLambdaCD M Λ h N) ∧
      (∀ {h N : ℝ}, 1 ≤ N → D / 4 ≤ h → RoughCD M h 0 N ∧ RoughCurv M h 0) ∧
      (∀ {h N : ℝ}, 1 ≤ N → D / 2 ≤ h → RoughCDs M h 0 N)) ∧
    -- Part (3): Strong sharpness of `D / 2` on `X_2`
    (∀ {h : ℝ}, h ∈ Ioo 0 (D / 2) → ∀ (K : ℝ) {N : ℝ}, 1 ≤ N →
      (¬ ∃ η : TauCeti.WassersteinSpace 2 (TwoPointSpace D),
          IsStrongRoughIntermediate h (diracWasserstein (twoPt₀ D))
            (diracWasserstein (twoPt₁ D)) (1 / 2) η) ∧
      ¬ RoughCDs (symTwoPointMMS D) h K N) ∧
    -- Part (4): Weak sharpness of `D / (4Λ)` and `D / 4` on `X_{2, ε}`
    ((∀ {Λ h N : ℝ}, 1 ≤ Λ → 1 ≤ N → h ∈ Ico 0 (D / (4 * Λ)) →
        ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
          ¬ RoughLambdaCD (asymTwoPointMMS D ε) Λ h N) ∧
      (∀ {h N : ℝ}, 1 ≤ N → h ∈ Ioo 0 (D / 4) →
        ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
          ¬ RoughCD (asymTwoPointMMS D ε) h 0 N ∧ ¬ RoughCurv (asymTwoPointMMS D ε) h 0)) := by
  exact ⟨⟨fun hh hK hN ↦ prop_vacuity_threshold M hbdd hh hK hN,
      fun hh ↦ sharp_vacuity_converse_symTwoPoint hD hh⟩,
    sharp_vacuity_zero_thresholds M hbdd,
    fun hh K _ hN ↦ sharp_vacuity_strong_half_sharp hD hh K hN,
    sharp_vacuity_weak_asymmetric_sharp hD⟩

end SharpVacuityCalibration

/-! ### 6. Bounded-Mass-Ratio Calibration & Uniform Broom Graphs (`prop_bounded_ratio_calibration`,
L1761–1817) -/

/-- Exact dimensionless rough-scale threshold $\kappa_{\mathrm{unif}}^{(2)} := (\sqrt{2} - 1) / 2$
on the uniform two-point space $X_2$ (`prop:bounded-ratio-calibration`(1), L1765). -/
def uniformTwoPointThreshold : ℝ :=
  (Real.sqrt 2 - 1) / 2

theorem uniformTwoPointThreshold_pos : 0 < uniformTwoPointThreshold := by
  unfold uniformTwoPointThreshold
  refine div_pos (sub_pos.mpr ?_) zero_lt_two
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

/-- Clamped convex-symmetric interpolation lemma (`L1788–1799`): if
$f \colon \mathbb{R} \to \mathbb{R}$ is convex on $[0, 1]$ and satisfies $f(1 - r) = f(r)$
for all $r \in [0, 1]$, then for every
$0 \le p_0 \le p_1 \le 1$, $t \in [0, 1]$, and $\kappa \ge \kappa_{\mathrm{unif}}^{(2)}$, the
clamped weight $p := \min(\max((1-t)p_0 + t p_1, L), U)$ with $w = \sqrt{p_1 - p_0}$,
$L = p_1 - ((1-t)w + \kappa)^2$, and $U = p_0 + (t w + \kappa)^2$ satisfies
$p \in [L, U] \cap [p_0, p_1]$ and $f(p) \le (1-t)f(p_0) + t f(p_1)$. -/
private theorem uniform_two_point_clamped_convex_symm {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hsymm : ∀ r ∈ Icc (0 : ℝ) 1, f (1 - r) = f r)
    {p₀ p₁ t κ : ℝ} (hp₀ : 0 ≤ p₀) (hp₀₁ : p₀ ≤ p₁) (hp₁ : p₁ ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hκ : uniformTwoPointThreshold ≤ κ) :
    let w := Real.sqrt (p₁ - p₀)
    let L := p₁ - ((1 - t) * w + κ) ^ 2
    let U := p₀ + (t * w + κ) ^ 2
    let p_mix := (1 - t) * p₀ + t * p₁
    let p := min (max p_mix L) U
    p ∈ Icc p₀ p₁ ∧ p ∈ Icc L U ∧ f p ≤ (1 - t) * f p₀ + t * f p₁ := by
  -- Helper proving `U < p_mix ⇒ f U ≤ (1 - t) * f p₀ + t * f p₁` (`L1792–1798`):
  have hcase_upper : ∀ {q₀ q₁ s : ℝ}, 0 ≤ q₀ → q₀ ≤ q₁ → q₁ ≤ 1 → s ∈ Icc (0 : ℝ) 1 →
      q₀ + (s * Real.sqrt (q₁ - q₀) + κ) ^ 2 < (1 - s) * q₀ + s * q₁ →
      f (q₀ + (s * Real.sqrt (q₁ - q₀) + κ) ^ 2) ≤ (1 - s) * f q₀ + s * f q₁ := by
    intro q₀ q₁ s hq₀ hq₀₁ hq₁ hs hU_lt
    set w := Real.sqrt (q₁ - q₀)
    set U := q₀ + (s * w + κ) ^ 2
    set q_mix := (1 - s) * q₀ + s * q₁
    have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
    have hw_sq : w ^ 2 = q₁ - q₀ := Real.sq_sqrt (sub_nonneg.mpr hq₀₁)
    have hκ_pos : 0 < κ := uniformTwoPointThreshold_pos.trans_le hκ
    have hsq_lt : (s * w + κ) ^ 2 < s * w ^ 2 := by
      have hid : q_mix - q₀ = s * w ^ 2 := by rw [hw_sq]; ring
      linarith
    have hs_pos : 0 < s := by
      by_contra hs0
      have hs_eq : s = 0 := le_antisymm (not_lt.mp hs0) hs.1
      rw [hs_eq] at hsq_lt
      nlinarith [sq_pos_of_pos hκ_pos]
    have hsw_lt : s * w + κ < Real.sqrt s * w := by
      have hrhs_sq : (Real.sqrt s * w) ^ 2 = s * w ^ 2 := by rw [mul_pow, Real.sq_sqrt hs.1]
      nlinarith [mul_nonneg (Real.sqrt_nonneg s) hw_nn]
    have hκ_lt_quarter_w : κ < w / 4 := by
      have hsub := mul_le_mul_of_nonneg_right
        (v3_sqrt_sub_lambda_mul_le (Λ := 1) le_rfl hs.1) hw_nn
      linarith
    set κ₀ := uniformTwoPointThreshold
    have h4κ₀_eq : 4 * κ₀ ^ 2 + 4 * κ₀ = 1 := v3_unif_two_pt_quadratic_eq
    have h32κ₀ : 0 < 32 * κ₀ ^ 2 - 1 := by
      have hrew : 32 * κ₀ ^ 2 - 1 = 8 * (4 * κ₀ ^ 2 + 4 * κ₀) - 1 - 32 * κ₀ := by ring
      rw [hrew, h4κ₀_eq]
      dsimp only [κ₀, uniformTwoPointThreshold]
      have hsqrt_lt : 16 * Real.sqrt 2 < 23 := by
        have hsq : (16 * Real.sqrt 2) ^ 2 < 23 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    have hw_quad_pos : 0 < w ^ 2 + 4 * κ * w - 1 := by
      have hw_gt : 4 * κ₀ < w := by linarith
      have hκ₀_pos : 0 < κ₀ := uniformTwoPointThreshold_pos
      nlinarith
    have hsq_ge_4 : 4 * κ * s * w ≤ (s * w + κ) ^ 2 := by
      nlinarith [sq_nonneg (s * w - κ)]
    have hU_gt_sym : (1 - s) * q₀ + s * (1 - q₁) < U := by
      have h1 : s * (1 - w ^ 2) < 4 * κ * s * w := by nlinarith
      have h2 : s * (1 - q₀ - q₁) ≤ s * (1 - w ^ 2) := by
        rw [hw_sq]
        nlinarith
      dsimp only [U]
      linarith
    set q_sym := (1 - s) * q₀ + s * (1 - q₁)
    have hq_sym_mem : q_sym ∈ Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩ <;> nlinarith [hs.1, hs.2]
    have hq_mix_mem : q_mix ∈ Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩ <;> nlinarith [hs.1, hs.2]
    have hfq_mix : f q_mix ≤ (1 - s) * f q₀ + s * f q₁ := by
      simpa only [smul_eq_mul] using
        hconv.2 ⟨hq₀, hq₀₁.trans hq₁⟩ ⟨hq₀.trans hq₀₁, hq₁⟩
          (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have hfq_sym : f q_sym ≤ (1 - s) * f q₀ + s * f q₁ := by
      have h1 := hconv.2 ⟨hq₀, hq₀₁.trans hq₁⟩
        ⟨sub_nonneg.mpr hq₁, sub_le_self 1 (hq₀.trans hq₀₁)⟩
        (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
      simp only [smul_eq_mul] at h1
      have hsymm1 : f (1 - q₁) = f q₁ := hsymm q₁ ⟨hq₀.trans hq₀₁, hq₁⟩
      rw [hsymm1] at h1
      exact h1
    -- `U ∈ (q_sym, q_mix)` is a convex combination of `q_sym` and `q_mix`:
    let α := (q_mix - U) / (q_mix - q_sym)
    have hden_pos : 0 < q_mix - q_sym := by linarith
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hden_pos.le
    have hα1 : 0 ≤ 1 - α := by
      have : α ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      linarith
    have hU_comb : α * q_sym + (1 - α) * q_mix = U := by
      dsimp only [α]
      field_simp [hden_pos.ne']
      ring
    have hfU := hconv.2 hq_sym_mem hq_mix_mem hα0 hα1 (by ring)
    simp only [smul_eq_mul, hU_comb] at hfU
    nlinarith
  -- Main proof of `uniform_two_point_clamped_convex_symm`:
  dsimp only
  set w := Real.sqrt (p₁ - p₀)
  set L := p₁ - ((1 - t) * w + κ) ^ 2
  set U := p₀ + (t * w + κ) ^ 2
  set p_mix := (1 - t) * p₀ + t * p₁
  set p := min (max p_mix L) U
  have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
  have hw_le_one : w ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hw_sq : w ^ 2 = p₁ - p₀ := Real.sq_sqrt (sub_nonneg.mpr hp₀₁)
  have hκ_pos : 0 < κ := uniformTwoPointThreshold_pos.trans_le hκ
  -- `L ≤ U` (`L1785–1787`):
  have hLU : L ≤ U := by
    have hdiff : U - L = -2 * t * (1 - t) * w ^ 2 + 2 * κ * w + 2 * κ ^ 2 := by
      calc U - L
          = -(p₁ - p₀) + (t * w + κ) ^ 2 + ((1 - t) * w + κ) ^ 2 := by
            dsimp only [U, L]; ring
        _ = -2 * t * (1 - t) * w ^ 2 + 2 * κ * w + 2 * κ ^ 2 := by
            rw [← hw_sq]; ring
    have ht_q : 2 * t * (1 - t) ≤ 1 / 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
    set κ₀ := uniformTwoPointThreshold
    have hquad₀ : 0 ≤ -(w ^ 2) / 2 + 2 * κ₀ * w + 2 * κ₀ ^ 2 :=
      v3_unif_two_pt_quadratic_nonneg hw_nn hw_le_one
    have hmono_κ : -(w ^ 2) / 2 + 2 * κ₀ * w + 2 * κ₀ ^ 2 ≤
        -(w ^ 2) / 2 + 2 * κ * w + 2 * κ ^ 2 := by
      have hκ₀_pos : 0 < κ₀ := uniformTwoPointThreshold_pos
      nlinarith
    have h1 : -(w ^ 2) / 2 ≤ -2 * t * (1 - t) * w ^ 2 := by nlinarith [sq_nonneg w]
    linarith
  have hp_Icc_p : p ∈ Icc p₀ p₁ := by
    refine ⟨le_min (le_trans (by nlinarith [ht.1, ht.2]) (le_max_left _ _))
      (by dsimp only [U]; nlinarith [sq_nonneg (t * w + κ)]),
      (min_le_left _ _).trans (max_le (by nlinarith [ht.1, ht.2])
        (by dsimp only [L]; nlinarith [sq_nonneg ((1 - t) * w + κ)]))⟩
  have hp_Icc_LU : p ∈ Icc L U :=
    ⟨le_min (le_max_right _ _) hLU, min_le_right _ _⟩
  refine ⟨hp_Icc_p, hp_Icc_LU, ?_⟩
  rcases lt_or_ge U p_mix with hU_lt | hU_ge
  · -- Case `U < p_mix`: `p = U`
    have hp_eq : p = U := min_eq_right (hU_lt.le.trans (le_max_left _ _))
    rw [hp_eq]
    exact hcase_upper hp₀ hp₀₁ hp₁ ht hU_lt
  · rcases lt_or_ge p_mix L with hp_lt_L | hp_ge_L
    · -- Case `p_mix < L`: `p = L`, reflect via `r ↦ 1 - r` (`L1799`)
      have hp_eq : p = L := by
        dsimp only [p]
        rw [max_eq_right hp_lt_L.le, min_eq_left hLU]
      rw [hp_eq]
      let q₀ := 1 - p₁
      let q₁ := 1 - p₀
      let s := 1 - t
      have hq₀₁ : q₀ ≤ q₁ := by linarith
      have hw_eq : Real.sqrt (q₁ - q₀) = w := by
        dsimp only [q₀, q₁, w]
        congr 1
        ring
      have hUq_eq : q₀ + (s * Real.sqrt (q₁ - q₀) + κ) ^ 2 = 1 - L := by
        rw [hw_eq]
        dsimp only [q₀, s, L]
        ring
      have hqmix_eq : (1 - s) * q₀ + s * q₁ = 1 - p_mix := by
        dsimp only [q₀, q₁, s, p_mix]
        ring
      have hUq_lt : q₀ + (s * Real.sqrt (q₁ - q₀) + κ) ^ 2 < (1 - s) * q₀ + s * q₁ := by
        rw [hUq_eq, hqmix_eq]
        linarith
      have hf1L := hcase_upper (sub_nonneg.mpr hp₁) hq₀₁ (sub_le_self 1 hp₀)
        ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ hUq_lt
      have hL_mem : L ∈ Icc (0 : ℝ) 1 := by
        rw [← hp_eq]
        exact ⟨hp₀.trans hp_Icc_p.1, hp_Icc_p.2.trans hp₁⟩
      rw [hUq_eq, hsymm L hL_mem] at hf1L
      have hp₀_mem : p₀ ∈ Icc (0 : ℝ) 1 := ⟨hp₀, hp₀₁.trans hp₁⟩
      have hp₁_mem : p₁ ∈ Icc (0 : ℝ) 1 := ⟨hp₀.trans hp₀₁, hp₁⟩
      dsimp only [q₀, q₁, s] at hf1L
      rw [hsymm p₁ hp₁_mem, hsymm p₀ hp₀_mem] at hf1L
      linarith
    · -- Case `L ≤ p_mix ≤ U`: `p = p_mix`
      have hp_eq : p = p_mix := by
        dsimp only [p]
        rw [max_eq_left hp_ge_L, min_eq_left hU_ge]
      rw [hp_eq]
      simpa only [smul_eq_mul] using
        hconv.2 ⟨hp₀, hp₀₁.trans hp₁⟩ ⟨hp₀.trans hp₀₁, hp₁⟩
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- **Part 1 of `prop_bounded_ratio_calibration` (Exact uniform two-point threshold,
L1764–1767)**: on the uniform two-point space $X_2$ of diameter $D > 0$ ($\rho_{\mathrm{vol}} = 1$),
for every $N \ge 1$ and $h \in \mathbb{R}$:
$$\mathrm{RoughCD}(X_2, h, 0, N) \iff h \ge \kappa_{\mathrm{unif}}^{(2)} D
\iff \mathrm{RoughCurv}(X_2, h, 0).$$ -/
theorem prop_uniform_two_point_calibration {D h N : ℝ} (hD : 0 < D) (hN : 1 ≤ N) :
    (RoughCD (symTwoPointMMS D) h 0 N ↔ uniformTwoPointThreshold * D ≤ h) ∧
    (RoughCurv (symTwoPointMMS D) h 0 ↔ uniformTwoPointThreshold * D ≤ h) := by
  set M2 := symTwoPointMMS D
  have hm_ref : M2.reference = asymTwoPointMeasure D (1 / 2) :=
    TauCeti.MetricMeasureSpace.reference_ofFinite _
  have hm_pos : ∀ x : TwoPointSpace D, 0 < M2.reference {x} := by
    intro x; rw [hm_ref]; exact asymTwoPointMeasure_pos D (1 / 2) x
  have hm_half₀ : (M2.reference {twoPt₀ D}).toReal = 1 / 2 := by
    have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [hm_ref, asymTwoPointMeasure_apply_twoPt₀, ite_eq_left hmem,
      ENNReal.toReal_ofReal (by norm_num)]
  have hm_half₁ : (M2.reference {twoPt₁ D}).toReal = 1 / 2 := by
    have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [hm_ref, asymTwoPointMeasure_apply_twoPt₁, ite_eq_left hmem]
    norm_num
  -- Necessity (`h < κ_unif^{(2)} D ⇒ no weak h-rough 1/2-midpoint between δ_{x₀} and δ_{x₁}`):
  have hno_mid : h < uniformTwoPointThreshold * D →
      ¬ ∃ η : TauCeti.WassersteinSpace 2 (TwoPointSpace D),
        IsRoughIntermediate h (diracWasserstein (twoPt₀ D))
          (diracWasserstein (twoPt₁ D)) (1 / 2) η := by
    intro hh ⟨η, hrough⟩
    obtain ⟨hp_mem, _, hη_eq⟩ := twoPoint_prob_masses η
    set p := (((η : ProbabilityMeasure (TwoPointSpace D)) :
      Measure (TwoPointSpace D)) {twoPt₁ D}).toReal
    have hd01 : dist (diracWasserstein (twoPt₀ D)) (diracWasserstein (twoPt₁ D)) = D := by
      rw [← twoPointWS_zero_eq_dirac, ← twoPointWS_one_eq_dirac,
        dist_twoPointWS hD ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
      simp
    have hd0η : dist (diracWasserstein (twoPt₀ D)) η = Real.sqrt p * D := by
      rw [hη_eq, ← twoPointWS_zero_eq_dirac, dist_twoPointWS hD ⟨le_rfl, zero_le_one⟩ hp_mem,
        sub_zero, abs_of_nonneg hp_mem.1]
    have hdη1 : dist η (diracWasserstein (twoPt₁ D)) = Real.sqrt (1 - p) * D := by
      rw [hη_eq, ← twoPointWS_one_eq_dirac, dist_twoPointWS hD hp_mem ⟨zero_le_one, le_rfl⟩,
        abs_of_nonneg (sub_nonneg.mpr hp_mem.2)]
    have h1 := hrough.1
    have h2 := hrough.2
    rw [hd01, hd0η] at h1
    rw [hd01, hdη1] at h2
    -- Note `1 / 2 * D + h` must be `≥ 0` since `dist ≥ 0`:
    set κ := h / D
    have hκ_lt : κ < uniformTwoPointThreshold := (div_lt_iff₀ hD).mpr hh
    have h1_div : Real.sqrt p ≤ 1 / 2 + κ := by
      have hmul : Real.sqrt p * D ≤ (1 / 2 + κ) * D := by
        have : 1 / 2 * D + h = (1 / 2 + κ) * D := by dsimp only [κ]; field_simp [hD.ne']
        linarith
      exact le_of_mul_le_mul_right hmul hD
    have h2_div : Real.sqrt (1 - p) ≤ 1 / 2 + κ := by
      have hmul : Real.sqrt (1 - p) * D ≤ (1 / 2 + κ) * D := by
        have : (1 - 1 / 2) * D + h = (1 / 2 + κ) * D := by dsimp only [κ]; field_simp [hD.ne']; ring
        linarith
      exact le_of_mul_le_mul_right hmul hD
    have hp_le : p ≤ (1 / 2 + κ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg p) h1_div 2
      rwa [Real.sq_sqrt hp_mem.1] at hsq
    have h1p_le : 1 - p ≤ (1 / 2 + κ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (1 - p)) h2_div 2
      rwa [Real.sq_sqrt (sub_nonneg.mpr hp_mem.2)] at hsq
    have hhalf_κ_nn : 0 ≤ 1 / 2 + κ := (Real.sqrt_nonneg p).trans h1_div
    set κ₀ := uniformTwoPointThreshold
    have h4κ₀ : 4 * κ₀ ^ 2 + 4 * κ₀ = 1 := v3_unif_two_pt_quadratic_eq
    have hsq_lt_half : 2 * (1 / 2 + κ) ^ 2 < 1 := by
      have hrew : 2 * (1 / 2 + κ₀) ^ 2 = (1 + (4 * κ₀ ^ 2 + 4 * κ₀)) / 2 := by ring
      have h2eq : 2 * (1 / 2 + κ₀) ^ 2 = 1 := by rw [hrew, h4κ₀]; norm_num
      have hκ₀_pos : 0 < 1 / 2 + κ₀ := by linarith [uniformTwoPointThreshold_pos]
      nlinarith
    linarith
  -- Sufficiency (`uniformTwoPointThreshold * D ≤ h ⇒ RoughCD ∧ RoughCurv`):
  have hsuff : uniformTwoPointThreshold * D ≤ h →
      RoughCD M2 h 0 N ∧ RoughCurv M2 h 0 := by
    intro hh
    set κ := h / D
    have hκ : uniformTwoPointThreshold ≤ κ := (le_div_iff₀ hD).mpr hh
    have hκ_pos : 0 < κ := uniformTwoPointThreshold_pos.trans_le hκ
    -- Convexity and symmetry of the Rényi and Boltzmann profiles on `[0, 1]`:
    have hf_renyi_one : ConvexOn ℝ (Icc (0 : ℝ) 1)
        (fun r : ℝ ↦ if r = 0 ∨ r = 1 then (-1 / 2 : ℝ) else -1) ∧
        ∀ r ∈ Icc (0 : ℝ) 1,
          (if 1 - r = 0 ∨ 1 - r = 1 then (-1 / 2 : ℝ) else -1) =
            (if r = 0 ∨ r = 1 then (-1 / 2 : ℝ) else -1) := by
      refine ⟨⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun r _ ↦ ?_⟩
      · simp only [smul_eq_mul]
        by_cases hcomb : a * x + b * y = 0 ∨ a * x + b * y = 1
        · rcases hcomb with hc0 | hc1
          · rw [ite_eq_left (Or.inl hc0)]
            have hx0 : a = 0 ∨ x = 0 := by
              by_contra hnot
              push Not at hnot
              have hax : 0 < a * x := mul_pos (lt_of_le_of_ne ha hnot.1.symm)
                (lt_of_le_of_ne hx.1 hnot.2.symm)
              linarith [mul_nonneg hb hy.1]
            have hy0 : b = 0 ∨ y = 0 := by
              by_contra hnot
              push Not at hnot
              have hby : 0 < b * y := mul_pos (lt_of_le_of_ne hb hnot.1.symm)
                (lt_of_le_of_ne hy.1 hnot.2.symm)
              linarith [mul_nonneg ha hx.1]
            rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl
            · linarith
            · simp; linarith
            · simp; linarith
            · simp; linarith
          · rw [ite_eq_left (Or.inr hc1)]
            have hx1 : a = 0 ∨ x = 1 := by
              by_contra hnot
              push Not at hnot
              have hax : a * x < a := mul_lt_of_lt_one_right (lt_of_le_of_ne ha hnot.1.symm)
                (lt_of_le_of_ne hx.2 hnot.2)
              linarith [mul_le_of_le_one_right hb hy.2]
            have hy1 : b = 0 ∨ y = 1 := by
              by_contra hnot
              push Not at hnot
              have hby : b * y < b := mul_lt_of_lt_one_right (lt_of_le_of_ne hb hnot.1.symm)
                (lt_of_le_of_ne hy.2 hnot.2)
              linarith [mul_le_of_le_one_right ha hx.2]
            rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
            · linarith
            · simp; linarith
            · simp; linarith
            · simp; linarith
        · rw [ite_eq_right hcomb]
          have hfx : -1 ≤ (if x = 0 ∨ x = 1 then (-1 / 2 : ℝ) else -1) := by
            split_ifs <;> norm_num
          have hfy : -1 ≤ (if y = 0 ∨ y = 1 then (-1 / 2 : ℝ) else -1) := by
            split_ifs <;> norm_num
          nlinarith
      · have hiff : (1 - r = 0 ∨ 1 - r = 1) ↔ (r = 0 ∨ r = 1) := by
          constructor <;> rintro (h | h)
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        by_cases hr : r = 0 ∨ r = 1
        · rw [ite_eq_left (hiff.mpr hr), ite_eq_left hr]
        · rw [ite_eq_right (mt hiff.mp hr), ite_eq_right hr]
    have hf_renyi_gt : ∀ {N' : ℝ}, 1 < N' →
        let q := 1 - N'⁻¹
        let f := fun r : ℝ ↦
          -((1 / 2) * (2 * (1 - r)) ^ q + (1 / 2) * (2 * r) ^ q)
        ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ ∀ r ∈ Icc (0 : ℝ) 1, f (1 - r) = f r := by
      intro N' hN'
      set q := 1 - N'⁻¹
      have hq0 : 0 ≤ q := sub_nonneg.mpr (inv_le_one_of_one_le₀ hN'.le)
      have hq1 : q ≤ 1 := sub_le_self 1 (inv_nonneg.mpr (zero_le_one.trans hN'.le))
      have hconc_rpow := Real.concaveOn_rpow hq0 hq1
      have hc1 : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun r : ℝ ↦ (2 * (1 - r)) ^ q) := by
        refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have hstep := hconc_rpow.2 (x := 2 * (1 - x)) (by simp; linarith [hx.2])
          (y := 2 * (1 - y)) (by simp; linarith [hy.2]) ha hb hab
        simp only [smul_eq_mul] at hstep
        have heq : a * (2 * (1 - x)) + b * (2 * (1 - y)) = 2 * (1 - (a * x + b * y)) := by
          linear_combination 2 * hab
        rwa [heq] at hstep
      have hc2 : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun r : ℝ ↦ (2 * r) ^ q) := by
        refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have hstep := hconc_rpow.2 (x := 2 * x) (by simp; linarith [hx.1])
          (y := 2 * y) (by simp; linarith [hy.1]) ha hb hab
        simp only [smul_eq_mul] at hstep
        have heq : a * (2 * x) + b * (2 * y) = 2 * (a * x + b * y) := by ring
        rwa [heq] at hstep
      have hcsum := (hc1.smul (c := (1 / 2 : ℝ)) (by norm_num)).add
        (hc2.smul (c := (1 / 2 : ℝ)) (by norm_num))
      refine ⟨hcsum.neg, fun r _ ↦ ?_⟩
      simp only [sub_sub_cancel]
      ring
    have hf_boltz :
        let f := fun r : ℝ ↦
          (1 / 2) * ((2 * (1 - r)) * Real.log (2 * (1 - r))) +
            (1 / 2) * ((2 * r) * Real.log (2 * r))
        ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ ∀ r ∈ Icc (0 : ℝ) 1, f (1 - r) = f r := by
      have hc1 : ConvexOn ℝ (Icc (0 : ℝ) 1)
          (fun r : ℝ ↦ (2 * (1 - r)) * Real.log (2 * (1 - r))) := by
        refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have hstep := Real.convexOn_mul_log.2 (x := 2 * (1 - x)) (by simp; linarith [hx.2])
          (y := 2 * (1 - y)) (by simp; linarith [hy.2]) ha hb hab
        simp only [smul_eq_mul] at hstep
        have heq : a * (2 * (1 - x)) + b * (2 * (1 - y)) = 2 * (1 - (a * x + b * y)) := by
          linear_combination 2 * hab
        rwa [heq] at hstep
      have hc2 : ConvexOn ℝ (Icc (0 : ℝ) 1)
          (fun r : ℝ ↦ (2 * r) * Real.log (2 * r)) := by
        refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have hstep := Real.convexOn_mul_log.2 (x := 2 * x) (by simp; linarith [hx.1])
          (y := 2 * y) (by simp; linarith [hy.1]) ha hb hab
        simp only [smul_eq_mul] at hstep
        have heq : a * (2 * x) + b * (2 * y) = 2 * (a * x + b * y) := by ring
        rwa [heq] at hstep
      refine ⟨(hc1.smul (c := (1 / 2 : ℝ)) (by norm_num)).add
        (hc2.smul (c := (1 / 2 : ℝ)) (by norm_num)), fun r _ ↦ ?_⟩
      simp only [sub_sub_cancel]
      ring
    -- Helper evaluating `renyiEntropy N' M2.reference (twoPointWS D r)` (`1 ≤ N'`) and
    -- `boltzmannEntropy M2.reference (twoPointWS D r)`:
    have hrenyi_eval : ∀ {r N' : ℝ}, r ∈ Icc (0 : ℝ) 1 → 1 ≤ N' →
        TauCeti.renyiEntropy N' M2.reference
          ((twoPointWS D r : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D)) =
          ((if N' = 1 then (if r = 0 ∨ r = 1 then (-1 / 2 : ℝ) else -1)
            else -((1 / 2) * (2 * (1 - r)) ^ (1 - N'⁻¹) +
              (1 / 2) * (2 * r) ^ (1 - N'⁻¹)) : ℝ) : EReal) := by
      intro r N' hr hN'1
      obtain ⟨_, _, hR, _⟩ := finite_discrete_entropies M2.reference
        ((twoPointWS D r : ProbabilityMeasure (TwoPointSpace D)) :
          Measure (TwoPointSpace D)) hm_pos
      have hN'0 : 0 < N' := zero_lt_one.trans_le hN'1
      rcases hN'1.eq_or_lt with rfl | hN'gt
      · rw [ite_eq_left rfl, hR one_pos, sum_twoPointSpace, hm_half₀, hm_half₁,
          twoPointWS_apply_twoPt₀ hr, twoPointWS_apply_twoPt₁ hr]
        simp only [inv_one, Real.rpow_neg_one]
        by_cases hr01 : r = 0 ∨ r = 1
        · rcases hr01 with rfl | rfl
          · rw [ite_eq_left (Or.inl rfl)]
            have hval : (1 - (0 : ℝ)) * ((1 - 0) / (1 / 2))⁻¹ + 0 * (0 / (1 / 2))⁻¹ = 1 / 2 := by
              norm_num
            rw [hval, EReal.coe_ennreal_ofReal, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
              ← EReal.coe_neg]
            norm_num
          · rw [ite_eq_left (Or.inr rfl)]
            have hval : (1 - (1 : ℝ)) * ((1 - 1) / (1 / 2))⁻¹ + 1 * (1 / (1 / 2))⁻¹ = 1 / 2 := by
              norm_num
            rw [hval, EReal.coe_ennreal_ofReal, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
              ← EReal.coe_neg]
            norm_num
        · rw [ite_eq_right hr01]
          push Not at hr01
          have hr_pos : 0 < r := lt_of_le_of_ne hr.1 hr01.1.symm
          have h1r_pos : 0 < 1 - r := sub_pos.mpr (lt_of_le_of_ne hr.2 hr01.2)
          have hval : (1 - r) * ((1 - r) / (1 / 2))⁻¹ + r * (r / (1 / 2))⁻¹ = 1 := by
            field_simp [hr_pos.ne', h1r_pos.ne']
            ring
          rw [hval]
          simp
      · rw [ite_eq_right hN'gt.ne', hR hN'0,
          finite_discrete_renyi_sum_eq_one_sub_inv _ _ hm_pos hN'gt,
          sum_twoPointSpace, hm_half₀, hm_half₁,
          twoPointWS_apply_twoPt₀ hr, twoPointWS_apply_twoPt₁ hr]
        set S_val : ℝ := (1 / 2) * (2 * (1 - r)) ^ (1 - N'⁻¹) + (1 / 2) * (2 * r) ^ (1 - N'⁻¹)
        have hS_nn : 0 ≤ S_val := add_nonneg
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hr.2]) _))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hr.1]) _))
        have hrew : (1 / 2) * ((1 - r) / (1 / 2)) ^ (1 - N'⁻¹) +
            (1 / 2) * (r / (1 / 2)) ^ (1 - N'⁻¹) = S_val := by
          dsimp only [S_val]
          congr 2 <;> congr 1 <;> ring
        rw [hrew, EReal.coe_ennreal_ofReal, max_eq_left hS_nn, EReal.coe_neg]
    have hboltz_eval : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 →
        TauCeti.boltzmannEntropy M2.reference
          ((twoPointWS D r : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D)) =
          (((1 / 2) * ((2 * (1 - r)) * Real.log (2 * (1 - r))) +
            (1 / 2) * ((2 * r) * Real.log (2 * r)) : ℝ) : EReal) := by
      intro r hr
      obtain ⟨_, _, _, hB⟩ := finite_discrete_entropies M2.reference
        ((twoPointWS D r : ProbabilityMeasure (TwoPointSpace D)) :
          Measure (TwoPointSpace D)) hm_pos
      rw [hB, sum_twoPointSpace, hm_half₀, hm_half₁,
        twoPointWS_apply_twoPt₀ hr, twoPointWS_apply_twoPt₁ hr]
      congr 1
      have h1 : (1 - r) / (1 / 2) = 2 * (1 - r) := by ring
      have h2 : r / (1 / 2) = 2 * r := by ring
      rw [h1, h2]
    -- Shared midpoint construction for any `p₀ ≤ p₁` (and by symmetry, all `μ₀, μ₁`):
    have hexists_ordered : ∀ {p₀ p₁ : ℝ}, p₀ ∈ Icc (0 : ℝ) 1 → p₁ ∈ Icc (0 : ℝ) 1 → p₀ ≤ p₁ →
        ∀ t ∈ Icc (0 : ℝ) 1,
          ∃ p ∈ Icc (0 : ℝ) 1,
            IsRoughIntermediate h (twoPointWS D p₀) (twoPointWS D p₁) t (twoPointWS D p) ∧
            (∀ {N' : ℝ}, 1 ≤ N' →
              TauCeti.renyiEntropy N' M2.reference
                ((twoPointWS D p : ProbabilityMeasure (TwoPointSpace D)) :
                  Measure (TwoPointSpace D)) ≤
                ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' M2.reference
                  ((twoPointWS D p₀ : ProbabilityMeasure (TwoPointSpace D)) :
                    Measure (TwoPointSpace D)) +
                ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' M2.reference
                  ((twoPointWS D p₁ : ProbabilityMeasure (TwoPointSpace D)) :
                    Measure (TwoPointSpace D))) ∧
            TauCeti.boltzmannEntropy M2.reference
                ((twoPointWS D p : ProbabilityMeasure (TwoPointSpace D)) :
                  Measure (TwoPointSpace D)) ≤
              ((1 - t : ℝ) : EReal) * TauCeti.boltzmannEntropy M2.reference
                  ((twoPointWS D p₀ : ProbabilityMeasure (TwoPointSpace D)) :
                    Measure (TwoPointSpace D)) +
              ((t : ℝ) : EReal) * TauCeti.boltzmannEntropy M2.reference
                  ((twoPointWS D p₁ : ProbabilityMeasure (TwoPointSpace D)) :
                    Measure (TwoPointSpace D)) := by
      intro p₀ p₁ hp₀ hp₁ hp₀₁ t ht
      set w := Real.sqrt (p₁ - p₀)
      set L := p₁ - ((1 - t) * w + κ) ^ 2
      set U := p₀ + (t * w + κ) ^ 2
      set p := min (max ((1 - t) * p₀ + t * p₁) L) U
      obtain ⟨hp_p, hp_LU, hf_boltz_le⟩ :=
        uniform_two_point_clamped_convex_symm hf_boltz.1 hf_boltz.2 hp₀.1 hp₀₁ hp₁.2 ht hκ
      have hp_mem : p ∈ Icc (0 : ℝ) 1 := ⟨hp₀.1.trans hp_p.1, hp_p.2.trans hp₁.2⟩
      -- Metric bounds `IsRoughIntermediate`:
      have hrough :
          IsRoughIntermediate h (twoPointWS D p₀) (twoPointWS D p₁) t (twoPointWS D p) := by
        have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
        have hd01 : dist (twoPointWS D p₀) (twoPointWS D p₁) = w * D := by
          rw [dist_twoPointWS hD hp₀ hp₁, abs_of_nonneg (sub_nonneg.mpr hp₀₁)]
        have hd0p : dist (twoPointWS D p₀) (twoPointWS D p) = Real.sqrt (p - p₀) * D := by
          rw [dist_twoPointWS hD hp₀ hp_mem, abs_of_nonneg (sub_nonneg.mpr hp_p.1)]
        have hdp1 : dist (twoPointWS D p) (twoPointWS D p₁) = Real.sqrt (p₁ - p) * D := by
          rw [dist_twoPointWS hD hp_mem hp₁, abs_of_nonneg (sub_nonneg.mpr hp_p.2)]
        refine ⟨?_, ?_⟩
        · rw [hd01, hd0p]
          have hsub_le : p - p₀ ≤ (t * w + κ) ^ 2 := by linarith [hp_LU.2]
          have hsqrt_le : Real.sqrt (p - p₀) ≤ t * w + κ := by
            have h1 := Real.sqrt_le_sqrt hsub_le
            rwa [Real.sqrt_sq (add_nonneg (mul_nonneg ht.1 hw_nn) hκ_pos.le)] at h1
          have hmul := mul_le_mul_of_nonneg_right hsqrt_le hD.le
          have hrhs : (t * w + κ) * D = t * (w * D) + h := by
            dsimp only [κ]; field_simp [hD.ne']
          linarith
        · rw [hd01, hdp1]
          have hsub_le : p₁ - p ≤ ((1 - t) * w + κ) ^ 2 := by linarith [hp_LU.1]
          have hsqrt_le : Real.sqrt (p₁ - p) ≤ (1 - t) * w + κ := by
            have h1 := Real.sqrt_le_sqrt hsub_le
            rwa [Real.sqrt_sq (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hw_nn) hκ_pos.le)]
              at h1
          have hmul := mul_le_mul_of_nonneg_right hsqrt_le hD.le
          have hrhs : ((1 - t) * w + κ) * D = (1 - t) * (w * D) + h := by
            dsimp only [κ]; field_simp [hD.ne']
          linarith
      refine ⟨p, hp_mem, hrough, fun {N'} hN'1 ↦ ?_, ?_⟩
      · rw [hrenyi_eval hp_mem hN'1, hrenyi_eval hp₀ hN'1, hrenyi_eval hp₁ hN'1,
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
        rcases hN'1.eq_or_lt with rfl | hN'gt
        · simp only [↓reduceIte]
          exact (uniform_two_point_clamped_convex_symm hf_renyi_one.1 hf_renyi_one.2
            hp₀.1 hp₀₁ hp₁.2 ht hκ).2.2
        · simp only [hN'gt.ne', ↓reduceIte]
          have hfg := hf_renyi_gt hN'gt
          exact (uniform_two_point_clamped_convex_symm hfg.1 hfg.2 hp₀.1 hp₀₁ hp₁.2 ht hκ).2.2
      · rw [hboltz_eval hp_mem, hboltz_eval hp₀, hboltz_eval hp₁,
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact hf_boltz_le
    -- Lift `hexists_ordered` to arbitrary `μ₀, μ₁` via `(μ₁, μ₀, 1 - t)` symmetry when `p₁ < p₀`:
    have hexists_all : ∀ (μ₀ μ₁ : TauCeti.WassersteinSpace 2 (TwoPointSpace D)),
        ∀ t ∈ Icc (0 : ℝ) 1,
          ∃ η : TauCeti.WassersteinSpace 2 (TwoPointSpace D),
            ((η : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D)) ≪
              M2.reference ∧
            Bornology.IsBounded
              ((η : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D)).support ∧
            IsRoughIntermediate h μ₀ μ₁ t η ∧
            (∀ {N' : ℝ}, 1 ≤ N' →
              TauCeti.renyiEntropy N' M2.reference
                ((η : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D)) ≤
                ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' M2.reference
                  ((μ₀ : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D)) +
                ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' M2.reference
                  ((μ₁ : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D))) ∧
            TauCeti.boltzmannEntropy M2.reference
              ((η : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D)) ≤
              ((1 - t : ℝ) : EReal) * TauCeti.boltzmannEntropy M2.reference
                ((μ₀ : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D)) +
              ((t : ℝ) : EReal) * TauCeti.boltzmannEntropy M2.reference
                ((μ₁ : ProbabilityMeasure (TwoPointSpace D)) : Measure (TwoPointSpace D)) := by
      intro μ₀ μ₁ t ht
      obtain ⟨hp₀, _, hμ₀_eq⟩ := twoPoint_prob_masses μ₀
      obtain ⟨hp₁, _, hμ₁_eq⟩ := twoPoint_prob_masses μ₁
      set p₀ := (((μ₀ : ProbabilityMeasure (TwoPointSpace D)) :
        Measure (TwoPointSpace D)) {twoPt₁ D}).toReal
      set p₁ := (((μ₁ : ProbabilityMeasure (TwoPointSpace D)) :
        Measure (TwoPointSpace D)) {twoPt₁ D}).toReal
      rcases le_total p₀ p₁ with hle | hle
      · obtain ⟨p, hp, hrough, hR_le, hB_le⟩ := hexists_ordered hp₀ hp₁ hle t ht
        obtain ⟨hac_p, _, _, _⟩ := finite_discrete_entropies M2.reference
          ((twoPointWS D p : ProbabilityMeasure (TwoPointSpace D)) :
            Measure (TwoPointSpace D)) hm_pos
        rw [← hμ₀_eq, ← hμ₁_eq] at hrough
        refine ⟨twoPointWS D p, hac_p, BoundedSpace.bounded_univ.subset (subset_univ _),
          hrough, fun {N'} hN'1 ↦ ?_, ?_⟩
        · simpa only [← hμ₀_eq, ← hμ₁_eq] using hR_le hN'1
        · simpa only [← hμ₀_eq, ← hμ₁_eq] using hB_le
      · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
        obtain ⟨p, hp, hrough, hR_le, hB_le⟩ := hexists_ordered hp₁ hp₀ hle (1 - t) ht'
        obtain ⟨hac_p, _, _, _⟩ := finite_discrete_entropies M2.reference
          ((twoPointWS D p : ProbabilityMeasure (TwoPointSpace D)) :
            Measure (TwoPointSpace D)) hm_pos
        have hrough_swap : IsRoughIntermediate h μ₀ μ₁ t (twoPointWS D p) := by
          rw [hμ₀_eq, hμ₁_eq]
          obtain ⟨h1, h2⟩ := hrough
          rw [sub_sub_cancel] at h2
          refine ⟨?_, ?_⟩
          · rw [dist_comm (twoPointWS D p₀), dist_comm (twoPointWS D p₀)]; exact h2
          · rw [dist_comm _ (twoPointWS D p₁), dist_comm (twoPointWS D p₀)]; exact h1
        refine ⟨twoPointWS D p, hac_p, BoundedSpace.bounded_univ.subset (subset_univ _),
          hrough_swap, fun {N'} hN'1 ↦ ?_, ?_⟩
        · have h := hR_le hN'1
          rw [sub_sub_cancel, add_comm] at h
          simpa only [← hμ₀_eq, ← hμ₁_eq] using h
        · have h := hB_le
          rw [sub_sub_cancel, add_comm] at h
          simpa only [← hμ₀_eq, ← hμ₁_eq] using h
    refine ⟨?_, ?_⟩
    · rw [← roughLambdaCD_one_iff_roughCD_zero M2 hN]
      intro μ₀ μ₁ _ _ _ _ t ht
      obtain ⟨η, hacη, hbη, hrough, hR_le, _⟩ := hexists_all μ₀ μ₁ t ht
      exact ⟨η, hacη, hbη, (isLambdaRoughIntermediate_one_iff h μ₀ μ₁ t η).mpr hrough,
        fun N' hN' ↦ hR_le (hN.trans hN')⟩
    · intro μ₀ μ₁ _ _ _ _ _ _ t ht
      obtain ⟨η, hacη, hbη, hrough, _, hB_le⟩ := hexists_all μ₀ μ₁ t ht
      refine ⟨η, hacη, hbη, hrough, ?_⟩
      simpa only [zero_div, zero_mul, EReal.coe_zero, sub_zero] using hB_le
  -- Combine necessity and sufficiency:
  obtain ⟨hac₀, _, _, hB₀⟩ := finite_discrete_entropies M2.reference
    ((diracWasserstein (twoPt₀ D) : ProbabilityMeasure (TwoPointSpace D)) :
      Measure (TwoPointSpace D)) hm_pos
  obtain ⟨hac₁, _, _, hB₁⟩ := finite_discrete_entropies M2.reference
    ((diracWasserstein (twoPt₁ D) : ProbabilityMeasure (TwoPointSpace D)) :
      Measure (TwoPointSpace D)) hm_pos
  refine ⟨⟨fun hCD ↦ ?_, fun hh ↦ (hsuff hh).1⟩, ⟨fun hCurv ↦ ?_, fun hh ↦ (hsuff hh).2⟩⟩
  · by_contra hlt
    obtain ⟨_, _, hall⟩ := hCD hac₀ hac₁
      (BoundedSpace.bounded_univ.subset (subset_univ _))
      (BoundedSpace.bounded_univ.subset (subset_univ _))
    obtain ⟨η, _, _, hrough, _⟩ := hall (1 / 2) ⟨by norm_num, by norm_num⟩
    exact hno_mid (not_le.mp hlt) ⟨η, hrough⟩
  · by_contra hlt
    obtain ⟨η, _, _, hrough, _⟩ := hCurv hac₀ hac₁
      (BoundedSpace.bounded_univ.subset (subset_univ _))
      (BoundedSpace.bounded_univ.subset (subset_univ _))
      (by rw [hB₀]; exact EReal.coe_ne_top _)
      (by rw [hB₁]; exact EReal.coe_ne_top _) (1 / 2) ⟨by norm_num, by norm_num⟩
    exact hno_mid (not_le.mp hlt) ⟨η, hrough⟩

/-! ### 7. Connected Uniform-Measure Broom Graphs $\mathrm{Br}_{2q, M}$ (`L1769–1817`) -/

/-- Vertex set $V = \{u_0, \dots, u_{2q-1}\} \cup \{w_1, \dots, w_M\}$ of the broom graph
$\mathrm{Br}_{2q, M}$ (`N_V = 2q + M`, `AlexandrovSpectralPolytopes-2026.tex` L1769). -/
inductive BroomVertex (q M : ℕ) : Type
  | handle (i : Fin (2 * q))
  | bristle (j : Fin M)
  deriving DecidableEq

/-- Canonical bijection `BroomVertex q M ≃ Fin (2 * q) ⊕ Fin M`. -/
def broomVertexEquivSum (q M : ℕ) : BroomVertex q M ≃ Fin (2 * q) ⊕ Fin M where
  toFun
    | .handle i => Sum.inl i
    | .bristle j => Sum.inr j
  invFun
    | Sum.inl i => .handle i
    | Sum.inr j => .bristle j
  left_inv v := by cases v <;> rfl
  right_inv s := by cases s <;> rfl

instance instFintypeBroomVertex (q M : ℕ) : Fintype (BroomVertex q M) :=
  Fintype.ofEquiv (Fin (2 * q) ⊕ Fin M) (broomVertexEquivSum q M).symm

theorem card_broomVertex (q M : ℕ) : Fintype.card (BroomVertex q M) = 2 * q + M := by
  rw [Fintype.ofEquiv_card (broomVertexEquivSum q M).symm]
  simp

theorem card_broomVertex_ge_three {q M : ℕ} (hq : 1 ≤ q) (hM : 1 ≤ M) :
    3 ≤ Fintype.card (BroomVertex q M) := by
  rw [card_broomVertex]
  exact v3_broom_vertices_ge_three hq hM

theorem sum_broomVertex {q M : ℕ} {A : Type*} [AddCommMonoid A] (f : BroomVertex q M → A) :
    (∑ v : BroomVertex q M, f v) =
      (∑ i : Fin (2 * q), f (.handle i)) + ∑ j : Fin M, f (.bristle j) := by
  rw [← (broomVertexEquivSum q M).symm.sum_comp, Fintype.sum_sum_type]
  rfl

/-- **Broom Graph $\mathrm{Br}_{2q, M}$ (`broomGraph q M`, L1769)**:
`2q - 1` handle path edges $\{u_i, u_{i+1}\}$ ($0 \le i \le 2q - 2$) plus `M` bristle edges
$\{u_{2q-1}, w_j\}$ ($1 \le j \le M$). -/
def broomGraph (q M : ℕ) : SimpleGraph (BroomVertex q M) where
  Adj u v :=
    match u, v with
    | .handle i, .handle i' => i.1 + 1 = i'.1 ∨ i'.1 + 1 = i.1
    | .handle i, .bristle _ => i.1 + 1 = 2 * q
    | .bristle _, .handle i => i.1 + 1 = 2 * q
    | .bristle _, .bristle _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [or_comm]⟩
  loopless := ⟨fun v h ↦ by
    cases v with
    | handle i => simp at h
    | bristle _ => exact h⟩

/-- Closed-form combinatorial path distance on `broomGraph q M` (`1 ≤ q`). -/
def broomNatDist {q M : ℕ} : BroomVertex q M → BroomVertex q M → ℕ
  | .handle i, .handle i' => Int.natAbs ((i.1 : ℤ) - (i'.1 : ℤ))
  | .handle i, .bristle _ => 2 * q - i.1
  | .bristle _, .handle i => 2 * q - i.1
  | .bristle j, .bristle j' => if j = j' then 0 else 2

theorem broomNatDist_self {q M : ℕ} (u : BroomVertex q M) : broomNatDist u u = 0 := by
  cases u <;> simp [broomNatDist]

theorem broomNatDist_comm {q M : ℕ} (u v : BroomVertex q M) :
    broomNatDist u v = broomNatDist v u := by
  cases u with
  | handle i =>
    cases v with
    | handle i' => dsimp [broomNatDist]; rw [← Int.natAbs_neg, neg_sub]
    | bristle _ => rfl
  | bristle j =>
    cases v with
    | handle _ => rfl
    | bristle j' => simp [broomNatDist, eq_comm]

theorem broomNatDist_eq_zero_iff {q M : ℕ} {u v : BroomVertex q M} :
    broomNatDist u v = 0 ↔ u = v := by
  cases u with
  | handle i =>
    cases v with
    | handle i' =>
      simp only [broomNatDist, Int.natAbs_eq_zero, sub_eq_zero, Nat.cast_inj,
        BroomVertex.handle.injEq, Fin.ext_iff]
    | bristle j =>
      have hi := i.2
      simp only [broomNatDist, reduceCtorEq, iff_false]
      omega
  | bristle j =>
    cases v with
    | handle i =>
      have hi := i.2
      simp only [broomNatDist, reduceCtorEq, iff_false]
      omega
    | bristle j' =>
      by_cases h : j = j' <;> simp [broomNatDist, h]

theorem broomNatDist_triangle {q M : ℕ} (_hq : 1 ≤ q) (u v w : BroomVertex q M) :
    broomNatDist u w ≤ broomNatDist u v + broomNatDist v w := by
  cases u with
  | handle i =>
    have hi := i.2
    cases v with
    | handle i' =>
      have hi' := i'.2
      cases w with
      | handle i'' =>
        have hi'' := i''.2
        simp only [broomNatDist]
        omega
      | bristle j'' =>
        simp only [broomNatDist]
        omega
    | bristle j' =>
      cases w with
      | handle i'' =>
        have hi'' := i''.2
        simp only [broomNatDist]
        omega
      | bristle j'' =>
        by_cases h : j' = j'' <;> simp [broomNatDist, h]
  | bristle j =>
    cases v with
    | handle i' =>
      have hi' := i'.2
      cases w with
      | handle i'' =>
        have hi'' := i''.2
        simp only [broomNatDist]
        omega
      | bristle j'' =>
        by_cases h : j = j''
        · simp [broomNatDist, h]
        · simp [broomNatDist, h]; omega
    | bristle j' =>
      cases w with
      | handle i'' =>
        have hi'' := i''.2
        by_cases h : j = j' <;> simp [broomNatDist, h]
      | bristle j'' =>
        by_cases h1 : j = j' <;> by_cases h2 : j' = j'' <;> by_cases h3 : j = j'' <;>
          simp_all [broomNatDist]

theorem broomNatDist_le_two_mul_q {q M : ℕ} (hq : 1 ≤ q) (u v : BroomVertex q M) :
    broomNatDist u v ≤ 2 * q := by
  cases u with
  | handle i =>
    have hi := i.2
    cases v with
    | handle i' =>
      have hi' := i'.2
      simp only [broomNatDist]
      omega
    | bristle _ =>
      simp only [broomNatDist]
      omega
  | bristle j =>
    cases v with
    | handle i' =>
      have hi' := i'.2
      simp only [broomNatDist]
      omega
    | bristle j' =>
      by_cases h : j = j'
      · simp [broomNatDist, h]
      · simp [broomNatDist, h]; omega

theorem broomNatDist_adj_eq_one {q M : ℕ} {a b : BroomVertex q M}
    (hab : (broomGraph q M).Adj a b) : broomNatDist a b = 1 := by
  cases a with
  | handle i =>
    have hi := i.2
    cases b with
    | handle i' =>
      have hi' := i'.2
      change i.1 + 1 = i'.1 ∨ i'.1 + 1 = i.1 at hab
      simp only [broomNatDist]
      omega
    | bristle _ =>
      change i.1 + 1 = 2 * q at hab
      simp only [broomNatDist]
      omega
  | bristle _ =>
    cases b with
    | handle i' =>
      change i'.1 + 1 = 2 * q at hab
      simp only [broomNatDist]
      omega
    | bristle _ =>
      exact False.elim hab

/-- Existence of a walk of exact length `broomNatDist u v` in `broomGraph q M` (`1 ≤ q`). -/
theorem broomGraph_exists_walk_of_broomNatDist {q M : ℕ} (hq : 1 ≤ q)
    (u v : BroomVertex q M) :
    ∃ w : (broomGraph q M).Walk u v, w.length = broomNatDist u v := by
  -- Step 1: Handle-to-handle walks of length `|i - i'|`:
  have hhandle_up : ∀ (a d : ℕ) (had : a + d < 2 * q),
      ∃ w : (broomGraph q M).Walk (.handle ⟨a, by omega⟩) (.handle ⟨a + d, had⟩),
        w.length = d := by
    intro a d
    induction d with
    | zero =>
      intro had
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ d ih =>
      intro had
      obtain ⟨w₀, hw₀⟩ := ih (by omega)
      have hadj : (broomGraph q M).Adj (.handle ⟨a + d, by omega⟩)
          (.handle ⟨a + (d + 1), had⟩) := by
        show (a + d) + 1 = a + (d + 1) ∨ (a + (d + 1)) + 1 = a + d
        exact Or.inl (by omega)
      exact ⟨w₀.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), by simp [hw₀]⟩
  have hhandle : ∀ (i i' : Fin (2 * q)),
      ∃ w : (broomGraph q M).Walk (.handle i) (.handle i'),
        w.length = Int.natAbs ((i.1 : ℤ) - (i'.1 : ℤ)) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    dsimp only
    rcases le_total a b with hle | hle
    · obtain ⟨w, hw⟩ := hhandle_up a (b - a) (by omega)
      have heq_b : (⟨a + (b - a), by omega⟩ : Fin (2 * q)) = ⟨b, hb⟩ := by
        ext; dsimp only; omega
      refine ⟨w.copy rfl (congrArg BroomVertex.handle heq_b), ?_⟩
      rw [SimpleGraph.Walk.length_copy, hw]
      omega
    · obtain ⟨w, hw⟩ := hhandle_up b (a - b) (by omega)
      have heq_a : (⟨b + (a - b), by omega⟩ : Fin (2 * q)) = ⟨a, ha⟩ := by
        ext; dsimp only; omega
      refine ⟨(w.copy rfl (congrArg BroomVertex.handle heq_a)).reverse, ?_⟩
      rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy, hw]
      omega
  let hub : Fin (2 * q) := ⟨2 * q - 1, by omega⟩
  have hhub_val : hub.1 = 2 * q - 1 := rfl
  cases u with
  | handle i =>
    cases v with
    | handle i' => exact hhandle i i'
    | bristle j =>
      obtain ⟨w₁, hw₁⟩ := hhandle i hub
      have hadj : (broomGraph q M).Adj (.handle hub) (.bristle j) := by
        show hub.1 + 1 = 2 * q
        omega
      refine ⟨w₁.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, hw₁, hhub_val]
      simp only [broomNatDist]
      have hi := i.2
      omega
  | bristle j =>
    cases v with
    | handle i' =>
      obtain ⟨w₁, hw₁⟩ := hhandle hub i'
      have hadj : (broomGraph q M).Adj (.bristle j) (.handle hub) := by
        show hub.1 + 1 = 2 * q
        omega
      refine ⟨(SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).append w₁, ?_⟩
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, hw₁, hhub_val]
      simp only [broomNatDist]
      have hi' := i'.2
      omega
    | bristle j' =>
      by_cases hjj : j = j'
      · subst hjj
        exact ⟨SimpleGraph.Walk.nil, by simp [broomNatDist]⟩
      · have hadj₁ : (broomGraph q M).Adj (.bristle j) (.handle hub) := by
          show hub.1 + 1 = 2 * q
          omega
        have hadj₂ : (broomGraph q M).Adj (.handle hub) (.bristle j') := by
          show hub.1 + 1 = 2 * q
          omega
        exact ⟨SimpleGraph.Walk.cons hadj₁ (SimpleGraph.Walk.cons hadj₂ SimpleGraph.Walk.nil),
          by simp [broomNatDist, hjj]⟩

/-- For every `1 ≤ q`, `broomGraph q M` is connected (`L1769`). -/
theorem broomGraph_connected {q M : ℕ} (hq : 1 ≤ q) : (broomGraph q M).Connected := by
  have : Nonempty (BroomVertex q M) := ⟨.handle ⟨0, Nat.mul_pos zero_lt_two hq⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  obtain ⟨w, _⟩ := broomGraph_exists_walk_of_broomNatDist hq u v
  exact ⟨w⟩

/-- Exact combinatorial graph distance identity on `broomGraph q M` (`1 ≤ q`):
`(broomGraph q M).dist u v = broomNatDist u v`. -/
theorem broomGraph_dist_eq {q M : ℕ} (hq : 1 ≤ q) (u v : BroomVertex q M) :
    (broomGraph q M).dist u v = broomNatDist u v := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := broomGraph_exists_walk_of_broomNatDist hq u v
    exact (SimpleGraph.dist_le w).trans_eq hw
  · obtain ⟨w, hw⟩ := (broomGraph_connected hq).exists_walk_length_eq_dist u v
    rw [← hw]
    clear hw
    induction w with
    | nil => simp [broomNatDist_self]
    | @cons a b c hadj w_rest ih =>
      calc broomNatDist a c
          ≤ broomNatDist a b + broomNatDist b c := broomNatDist_triangle hq a b c
        _ = 1 + broomNatDist b c := by rw [broomNatDist_adj_eq_one hadj]
        _ ≤ 1 + w_rest.length := Nat.add_le_add_left ih 1
        _ = (SimpleGraph.Walk.cons hadj w_rest).length := by simp; omega

/-- Metric carrier for $\mathrm{Br}_{2q, M}$ at edge length $D / (2q)$ (guarded for `q = 0` or
`D ≤ 0` so `MetricSpace` requires zero typeclass hypotheses). -/
structure BroomSpace (q M : ℕ) (D : ℝ) where
  /-- Underlying broom vertex. -/
  vert : BroomVertex (max q 1) (max M 1)
  deriving DecidableEq

/-- Effective edge length $D / (2q) > 0$ on `BroomSpace q M D`. -/
def broomEdgeLen (q : ℕ) (D : ℝ) : ℝ :=
  twoPointScale D / (2 * ((max q 1 : ℕ) : ℝ))

theorem broomEdgeLen_pos (q : ℕ) (D : ℝ) : 0 < broomEdgeLen q D := by
  unfold broomEdgeLen
  have hq : (0 : ℝ) < 2 * ((max q 1 : ℕ) : ℝ) :=
    mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one (le_max_right q 1)))
  exact div_pos (twoPointScale_pos D) hq

theorem broomEdgeLen_of_pos {q : ℕ} {D : ℝ} (hq : 1 ≤ q) (hD : 0 < D) :
    broomEdgeLen q D = D / (2 * (q : ℝ)) := by
  unfold broomEdgeLen
  rw [twoPointScale_of_pos hD, Nat.max_eq_left hq]

/-- Bijection `BroomSpace q M D ≃ BroomVertex (max q 1) (max M 1)`. -/
def broomSpaceEquiv (q M : ℕ) (D : ℝ) :
    BroomSpace q M D ≃ BroomVertex (max q 1) (max M 1) where
  toFun x := x.vert
  invFun v := ⟨v⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance instFintypeBroomSpace (q M : ℕ) (D : ℝ) : Fintype (BroomSpace q M D) :=
  Fintype.ofEquiv _ (broomSpaceEquiv q M D).symm

instance instMetricSpaceBroomSpace (q M : ℕ) (D : ℝ) : MetricSpace (BroomSpace q M D) where
  dist x y := broomEdgeLen q D * (broomNatDist x.vert y.vert : ℝ)
  dist_self x := by simp [broomNatDist_self]
  dist_comm x y := by simp [broomNatDist_comm]
  dist_triangle x y z := by
    have hlen := (broomEdgeLen_pos q D).le
    have htri : (broomNatDist x.vert z.vert : ℝ) ≤
        (broomNatDist x.vert y.vert : ℝ) + (broomNatDist y.vert z.vert : ℝ) := by
      exact_mod_cast broomNatDist_triangle (le_max_right q 1) x.vert y.vert z.vert
    linarith [mul_le_mul_of_nonneg_left htri hlen]
  eq_of_dist_eq_zero {x y} h := by
    have hlen := (broomEdgeLen_pos q D).ne'
    have h0 : (broomNatDist x.vert y.vert : ℝ) = 0 := (mul_eq_zero.mp h).resolve_left hlen
    have hnat : broomNatDist x.vert y.vert = 0 := Nat.cast_eq_zero.mp h0
    cases x
    cases y
    congr
    exact broomNatDist_eq_zero_iff.mp hnat

instance instDiscreteTopologyBroomSpace (q M : ℕ) (D : ℝ) :
    DiscreteTopology (BroomSpace q M D) :=
  Finite.instDiscreteTopology

instance instMeasurableSpaceBroomSpace (q M : ℕ) (D : ℝ) :
    MeasurableSpace (BroomSpace q M D) :=
  borel (BroomSpace q M D)

instance instBorelSpaceBroomSpace (q M : ℕ) (D : ℝ) :
    BorelSpace (BroomSpace q M D) :=
  ⟨rfl⟩

instance instDiscreteMeasurableSpaceBroomSpace (q M : ℕ) (D : ℝ) :
    DiscreteMeasurableSpace (BroomSpace q M D) :=
  inferInstance

/-- Uniform probability measure $m_{\mathrm{unif}} := |V|^{-1} \sum_{v \in V} \delta_v$ on
`BroomSpace q M D` ($\rho_{\mathrm{vol}} = 1$, L1769). -/
def broomUniformMeasure (q M : ℕ) (D : ℝ) : Measure (BroomSpace q M D) :=
  ∑ v : BroomSpace q M D,
    (1 / (Fintype.card (BroomSpace q M D) : ℝ≥0∞)) • Measure.dirac v

theorem broomUniformMeasure_singleton (q M : ℕ) (D : ℝ) (v : BroomSpace q M D) :
    broomUniformMeasure q M D {v} = 1 / (Fintype.card (BroomSpace q M D) : ℝ≥0∞) := by
  rw [broomUniformMeasure, VoronoiDiscretization.measure_finset_sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv
    simp [huv.symm]
  · intro hv; exact (hv (Finset.mem_univ v)).elim

theorem broomUniformMeasure_singleton_pos (q M : ℕ) (D : ℝ) (v : BroomSpace q M D) :
    0 < broomUniformMeasure q M D {v} := by
  rw [broomUniformMeasure_singleton]
  exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)

instance instIsProbabilityMeasureBroomUniform (q M : ℕ) (D : ℝ) :
    IsProbabilityMeasure (broomUniformMeasure q M D) := by
  have hcard_pos : (Fintype.card (BroomSpace q M D) : ℝ≥0∞) ≠ 0 := by
    rw [Fintype.ofEquiv_card (broomSpaceEquiv q M D).symm, card_broomVertex]
    exact Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_⟩
  rw [broomUniformMeasure, VoronoiDiscretization.measure_finset_sum_apply]
  simp only [smul_apply, MeasurableSet.univ, Measure.dirac_apply', indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_div_cancel hcard_pos (ENNReal.natCast_ne_top _)

/-- Bundled connected uniform-measure broom metric-measure space
$(\mathrm{Br}_{2q, M}, d, m_{\mathrm{unif}})$ (`L1769`). -/
def broomMMS (q M : ℕ) (D : ℝ) : TauCeti.MetricMeasureSpace (BroomSpace q M D) :=
  TauCeti.MetricMeasureSpace.ofFinite (broomUniformMeasure q M D)

theorem support_broomMMS_eq_univ (q M : ℕ) (D : ℝ) :
    (broomMMS q M D).support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def, broomMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite]
  ext v
  simp only [mem_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU
  have hvU : ({v} : Set (BroomSpace q M D)) ⊆ U :=
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)
  exact (broomUniformMeasure_singleton_pos q M D v).trans_le (measure_mono hvU)

/-- Root handle vertex $u_0 \in \mathrm{Br}_{2q, M}$. -/
def broomRoot (q M : ℕ) (D : ℝ) : BroomSpace q M D :=
  ⟨.handle ⟨0, by omega⟩⟩

/-- $j$-th bristle leaf vertex $w_j \in \mathrm{Br}_{2q, M}$. -/
def broomBristle (q M : ℕ) (D : ℝ) (j : Fin (max M 1)) : BroomSpace q M D :=
  ⟨.bristle j⟩

theorem dist_broomRoot_broomBristle {q M : ℕ} {D : ℝ} (hq : 1 ≤ q) (hD : 0 < D)
    (j : Fin (max M 1)) :
    dist (broomRoot q M D) (broomBristle q M D j) = D := by
  change broomEdgeLen q D * (broomNatDist (.handle ⟨0, _⟩) (.bristle j) : ℝ) = D
  rw [broomEdgeLen_of_pos hq hD]
  simp only [broomNatDist, Nat.sub_zero, Nat.max_eq_left hq]
  have hq_ne : (2 * (q : ℝ)) ≠ 0 :=
    (mul_pos zero_lt_two (Nat.cast_pos.mpr hq)).ne'
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact div_mul_cancel₀ D hq_ne

theorem diam_support_broomMMS {q M : ℕ} {D : ℝ} (hq : 1 ≤ q) (_hM : 1 ≤ M) (hD : 0 < D) :
    Metric.diam (broomMMS q M D).support = D := by
  rw [support_broomMMS_eq_univ]
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le hD.le fun x _ y _ ↦ ?_
    change broomEdgeLen q D * (broomNatDist x.vert y.vert : ℝ) ≤ D
    rw [broomEdgeLen_of_pos hq hD]
    have hle : (broomNatDist x.vert y.vert : ℝ) ≤ 2 * (q : ℝ) := by
      have hnat := broomNatDist_le_two_mul_q (le_max_right q 1) x.vert y.vert
      have hmax : 2 * max q 1 = 2 * q := by rw [Nat.max_eq_left hq]
      have hnat' : broomNatDist x.vert y.vert ≤ 2 * q := hnat.trans_eq hmax
      exact_mod_cast hnat'
    have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
    calc D / (2 * (q : ℝ)) * (broomNatDist x.vert y.vert : ℝ)
        ≤ D / (2 * (q : ℝ)) * (2 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg hD.le h2q_pos.le)
      _ = D := div_mul_cancel₀ D h2q_pos.ne'
  · calc D = dist (broomRoot q M D) (broomBristle q M D ⟨0, by omega⟩) :=
          (dist_broomRoot_broomBristle (M := M) hq hD ⟨0, by omega⟩).symm
      _ ≤ Metric.diam (Set.univ : Set (BroomSpace q M D)) :=
          Metric.dist_le_diam_of_mem
            (BoundedSpace.bounded_univ (α := BroomSpace q M D)) (mem_univ _) (mem_univ _)

/-- Uniform mass ratio $\rho_{\mathrm{vol}}(\mathrm{Br}_{2q, M}) = 1$ (`L1770`): every pair of
vertices has identical reference mass. -/
theorem broomMMS_mass_ratio_eq_one (q M : ℕ) (D : ℝ) (u v : BroomSpace q M D) :
    ((broomMMS q M D).reference {u}).toReal / ((broomMMS q M D).reference {v}).toReal = 1 := by
  rw [broomMMS, TauCeti.MetricMeasureSpace.reference_ofFinite,
    broomUniformMeasure_singleton, broomUniformMeasure_singleton]
  have hpos : 0 < (1 / (Fintype.card (BroomSpace q M D) : ℝ≥0∞)).toReal :=
    ENNReal.toReal_pos
      (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.natCast_ne_top _⟩)
      (ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr (by
        rw [Fintype.ofEquiv_card (broomSpaceEquiv q M D).symm, card_broomVertex]; omega)))
  exact div_self hpos.ne'

private theorem broom_exists_not_roughCD {D h N : ℝ} (hD : 0 < D) (hN : 1 ≤ N)
    (q : ℕ) (hq : 1 ≤ q) (hh : h ∈ Ioo 0 (D / 4)) :
    ∃ M₁ : ℕ, 1 ≤ M₁ ∧ ∀ M ≥ M₁, ¬ RoughCD (broomMMS q M D) h 0 N := by
  set p_max : ℝ := (1 / 4 + h / D) ^ 2
  have hpmax_pos : 0 < p_max := by
    dsimp only [p_max]
    exact sq_pos_of_pos (add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg hh.1.le hD.le))
  have hpmax_lt : p_max < 1 / 4 := v3_broom_pmax_lt_quarter hD hh.1.le hh.2
  have htend_N : Tendsto (fun k : ℕ ↦ p_max ^ (1 - ((k : ℝ) + 2)⁻¹)) atTop (nhds p_max) := by
    conv in nhds p_max => rw [← Real.rpow_one p_max]
    refine (ContinuousAt.tendsto (Real.continuousAt_const_rpow hpmax_pos.ne')).comp ?_
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  obtain ⟨k₀, hk₀⟩ := (htend_N.eventually (gt_mem_nhds hpmax_lt)).exists_forall_of_atTop
  let k₁ : ℕ := max k₀ (Nat.ceil N)
  let N' : ℝ := (k₁ : ℝ) + 2
  have hN'_ge_N : N ≤ N' := by
    have hceil : N ≤ (Nat.ceil N : ℝ) := Nat.le_ceil N
    have hle : (Nat.ceil N : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    linarith
  have hN'_gt_one : 1 < N' := by
    dsimp only [N']
    linarith [Nat.cast_nonneg (α := ℝ) k₁]
  have hN'_pos : 0 < N' := zero_lt_one.trans hN'_gt_one
  have hpmax_rpow_lt : p_max ^ (1 - N'⁻¹) < 1 / 4 := hk₀ k₁ (le_max_left _ _)
  let gap_renyi : ℝ → ℝ := fun ε ↦
    ((3 / 4 : ℝ) * (ε / (2 * (q : ℝ))) ^ (N'⁻¹) + (1 / 4 : ℝ) * (1 - ε) ^ (N'⁻¹)) -
      (ε ^ (N'⁻¹) + p_max ^ (1 - N'⁻¹) * (1 - ε) ^ (N'⁻¹))
  have hgap_cont : ContinuousAt gap_renyi 0 := by
    have hinv_nn : 0 ≤ N'⁻¹ := inv_nonneg.mpr hN'_pos.le
    have hc0 : ContinuousAt (fun ε : ℝ ↦ (ε / (2 * (q : ℝ))) ^ (N'⁻¹)) 0 :=
      (Real.continuous_rpow_const hinv_nn).continuousAt.comp
        (continuousAt_id.div_const _)
    have hc1 : ContinuousAt (fun ε : ℝ ↦ ε ^ (N'⁻¹)) 0 :=
      (Real.continuous_rpow_const hinv_nn).continuousAt
    have hc2 : ContinuousAt (fun ε : ℝ ↦ (1 - ε) ^ (N'⁻¹)) 0 :=
      (Real.continuous_rpow_const hinv_nn).continuousAt.comp
        (continuousAt_const.sub continuousAt_id)
    exact ((continuousAt_const.mul hc0).add (continuousAt_const.mul hc2)).sub
      (hc1.add (continuousAt_const.mul hc2))
  have hgap0 : 0 < gap_renyi 0 := by
    have hinv_ne : N'⁻¹ ≠ 0 := inv_ne_zero hN'_pos.ne'
    simp only [gap_renyi, zero_div, Real.zero_rpow hinv_ne, sub_zero, Real.one_rpow,
      mul_zero, zero_add, mul_one]
    linarith
  obtain ⟨δ_R, hδ_R_pos, hδ_R_ball⟩ :=
    Metric.continuousAt_iff.mp hgap_cont (gap_renyi 0 / 2) (by linarith)
  let ε₀ : ℝ := min (1 / 2) (δ_R / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by linarith)
  let M₁ : ℕ := max 1 (Nat.ceil (2 * (q : ℝ) / ε₀) + 1)
  refine ⟨M₁, le_max_left _ _, fun M hM hCD ↦ ?_⟩
  have hM_ge_one : 1 ≤ M := (le_max_left 1 _).trans hM
  set MB := broomMMS q M D
  set NV : ℕ := 2 * q + M
  have hcard_eq : Fintype.card (BroomSpace q M D) = NV := by
    rw [Fintype.ofEquiv_card (broomSpaceEquiv q M D).symm, card_broomVertex,
      Nat.max_eq_left hq, Nat.max_eq_left hM_ge_one]
  have hNV_pos : (0 : ℝ) < (NV : ℝ) := by positivity
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set ε : ℝ := 2 * (q : ℝ) / (NV : ℝ)
  have hε_pos : 0 < ε := div_pos h2q_pos hNV_pos
  have hε_lt_ε₀ : ε < ε₀ := by
    have hceil_lt : 2 * (q : ℝ) / ε₀ < (M : ℝ) := by
      have h1 : 2 * (q : ℝ) / ε₀ ≤ (Nat.ceil (2 * (q : ℝ) / ε₀) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (2 * (q : ℝ) / ε₀) + 1 ≤ M := (le_max_right 1 _).trans hM
      have h2' : (Nat.ceil (2 * (q : ℝ) / ε₀) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2
      linarith
    have hmul : 2 * (q : ℝ) < ε₀ * (M : ℝ) := by linarith [(div_lt_iff₀ hε₀_pos).mp hceil_lt]
    have hNV_gt : 2 * (q : ℝ) < ε₀ * (NV : ℝ) := by
      have : (M : ℝ) ≤ (NV : ℝ) := by dsimp only [NV]; push_cast; linarith
      nlinarith
    exact (div_lt_iff₀ hNV_pos).mpr hNV_gt
  have hε_lt_half : ε < 1 / 2 := hε_lt_ε₀.trans_le (min_le_left _ _)
  have h1ε_eq : 1 - ε = (M : ℝ) / (NV : ℝ) := by
    dsimp only [ε, NV]; field_simp [hNV_pos.ne']; push_cast; ring
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hgap_pos : 0 < gap_renyi ε := by
    have hdist : dist ε 0 < δ_R := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact hε_lt_ε₀.trans_le ((min_le_right _ _).trans (by linarith))
    have hball := hδ_R_ball hdist
    rw [Real.dist_eq] at hball
    linarith [(abs_lt.mp hball).1]
  have hm_ref : MB.reference = broomUniformMeasure q M D :=
    TauCeti.MetricMeasureSpace.reference_ofFinite _
  have hm_pos : ∀ v : BroomSpace q M D, 0 < MB.reference {v} := by
    intro v; rw [hm_ref]; exact broomUniformMeasure_singleton_pos q M D v
  have hm_real : ∀ v : BroomSpace q M D, (MB.reference {v}).toReal = 1 / (NV : ℝ) := by
    intro v
    rw [hm_ref, broomUniformMeasure_singleton, hcard_eq, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast]
  set u₀ := broomRoot q M D
  set μ₀ := diracWasserstein u₀
  let ν₁_m : Measure (BroomSpace q M D) :=
    ∑ j : Fin (max M 1), (1 / (M : ℝ≥0∞)) • Measure.dirac (broomBristle q M D j)
  have hprob_ν₁ : IsProbabilityMeasure ν₁_m := by
    refine ⟨?_⟩
    rw [VoronoiDiscretization.measure_finset_sum_apply]
    simp only [smul_apply, MeasurableSet.univ, Measure.dirac_apply', indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.max_eq_left hM_ge_one, nsmul_eq_mul, one_div]
    exact ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le zero_lt_one hM_ge_one)))
      (ENNReal.natCast_ne_top M)
  let μ₁ : TauCeti.WassersteinSpace 2 (BroomSpace q M D) :=
    TauCeti.WassersteinSpace.mk ν₁_m.toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded u₀ BoundedSpace.bounded_univ
        (.of_forall fun _ ↦ mem_univ _))
  have hμ₁_coe :
      ((μ₁ : ProbabilityMeasure (BroomSpace q M D)) : Measure (BroomSpace q M D)) = ν₁_m := by
    simp [μ₁]
  have hν₁_handle : ∀ i : Fin (2 * max q 1), (ν₁_m {⟨.handle i⟩}).toReal = 0 := by
    intro i; rw [VoronoiDiscretization.measure_finset_sum_apply]; simp [broomBristle]
  have hν₁_bristle : ∀ j : Fin (max M 1), (ν₁_m {broomBristle q M D j}).toReal = 1 / (M : ℝ) := by
    intro j
    rw [VoronoiDiscretization.measure_finset_sum_apply]
    simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hjj'
      have hne : broomBristle q M D j ≠ broomBristle q M D j' := fun heq ↦
        hjj' (BroomVertex.bristle.inj (congrArg BroomSpace.vert heq)).symm
      simp [hne]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hd01 : dist μ₀ μ₁ = D := by
    have hsq := dist_sq_diracWasserstein_eq_sum u₀ μ₁
    rw [hμ₁_coe, ← (broomSpaceEquiv q M D).symm.sum_comp, sum_broomVertex] at hsq
    have hsum_h : (∑ i : Fin (2 * max q 1),
        (ν₁_m {(broomSpaceEquiv q M D).symm (.handle i)}).toReal *
          dist u₀ ((broomSpaceEquiv q M D).symm (.handle i)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [broomSpaceEquiv, hν₁_handle i]
    have hsum_b : (∑ j : Fin (max M 1),
        (ν₁_m {(broomSpaceEquiv q M D).symm (.bristle j)}).toReal *
          dist u₀ ((broomSpaceEquiv q M D).symm (.bristle j)) ^ 2) = D ^ 2 := by
      have heach : ∀ j : Fin (max M 1),
          (ν₁_m {(broomSpaceEquiv q M D).symm (.bristle j)}).toReal *
            dist u₀ ((broomSpaceEquiv q M D).symm (.bristle j)) ^ 2 =
          (1 / (M : ℝ)) * D ^ 2 := by
        intro j
        change (ν₁_m {broomBristle q M D j}).toReal * dist u₀ (broomBristle q M D j) ^ 2 = _
        rw [hν₁_bristle j, dist_broomRoot_broomBristle hq hD j]
      simp_rw [heach]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.max_eq_left hM_ge_one,
        nsmul_eq_mul]
      field_simp [hM_pos.ne']
    rw [hsum_h, zero_add, hsum_b] at hsq
    exact (sq_eq_sq₀ dist_nonneg hD.le).mp hsq
  have hLCD := (roughLambdaCD_one_iff_roughCD_zero MB hN).mpr hCD
  set ν₀_m := ((μ₀ : ProbabilityMeasure (BroomSpace q M D)) : Measure (BroomSpace q M D))
  obtain ⟨hac₀, _, hR₀, _⟩ := finite_discrete_entropies MB.reference ν₀_m hm_pos
  obtain ⟨hac₁, _, hR₁, _⟩ := finite_discrete_entropies MB.reference
    ((μ₁ : ProbabilityMeasure (BroomSpace q M D)) : Measure (BroomSpace q M D)) hm_pos
  obtain ⟨η, _, _, hrough, hS⟩ := hLCD hac₀ hac₁
    (BoundedSpace.bounded_univ.subset (subset_univ _))
    (BoundedSpace.bounded_univ.subset (subset_univ _)) (1 / 4) ⟨by norm_num, by norm_num⟩
  set ν_η := ((η : ProbabilityMeasure (BroomSpace q M D)) : Measure (BroomSpace q M D))
  set p_W : ℝ := ∑ j : Fin (max M 1), (ν_η {broomBristle q M D j}).toReal
  have hpW_nn : 0 ≤ p_W := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hpW_le_pmax : p_W ≤ p_max := by
    have hd_sq := dist_sq_diracWasserstein_eq_sum u₀ η
    rw [← (broomSpaceEquiv q M D).symm.sum_comp, sum_broomVertex] at hd_sq
    have hsum_h_nn : 0 ≤ ∑ i : Fin (2 * max q 1),
        (ν_η {(broomSpaceEquiv q M D).symm (.handle i)}).toReal *
          dist u₀ ((broomSpaceEquiv q M D).symm (.handle i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hsum_b_eq : (∑ j : Fin (max M 1),
        (ν_η {(broomSpaceEquiv q M D).symm (.bristle j)}).toReal *
          dist u₀ ((broomSpaceEquiv q M D).symm (.bristle j)) ^ 2) = p_W * D ^ 2 := by
      have heach : ∀ j : Fin (max M 1),
          (ν_η {(broomSpaceEquiv q M D).symm (.bristle j)}).toReal *
            dist u₀ ((broomSpaceEquiv q M D).symm (.bristle j)) ^ 2 =
          (ν_η {broomBristle q M D j}).toReal * D ^ 2 := by
        intro j
        change (ν_η {broomBristle q M D j}).toReal * dist u₀ (broomBristle q M D j) ^ 2 = _
        rw [dist_broomRoot_broomBristle hq hD j]
      simp_rw [heach, ← Finset.sum_mul]
      rfl
    have hpW_D2 : p_W * D ^ 2 ≤ dist μ₀ η ^ 2 := by linarith
    have h1 := hrough.1
    rw [mul_one, hd01] at h1
    have h1_sq : dist μ₀ η ^ 2 ≤ (1 / 4 * D + h) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h1 2
    have hrew : (1 / 4 * D + h) ^ 2 = p_max * D ^ 2 := by
      dsimp only [p_max]; field_simp [hD.ne']
    exact le_of_mul_le_mul_right (hpW_D2.trans (h1_sq.trans_eq hrew)) (sq_pos_of_pos hD)
  set p_H : ℝ := ∑ i : Fin (2 * max q 1), (ν_η {⟨.handle i⟩}).toReal
  have hpH_nn : 0 ≤ p_H := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hpHW_sum : p_H + p_W = 1 := by
    have huniv : ∑ v : BroomSpace q M D, (ν_η {v}).toReal = 1 := by
      have h1 : (∑ v : BroomSpace q M D, ν_η {v}) = ν_η Set.univ := by
        have hu : (Set.univ : Set (BroomSpace q M D)) = ⋃ v ∈ Finset.univ, ({v} : Set _) := by
          ext x; simp
        rw [hu, measure_biUnion_finset
          (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
          (fun a _ ↦ measurableSet_singleton a)]
      rw [measure_univ] at h1
      rw [← ENNReal.toReal_sum fun v _ ↦ measure_ne_top ν_η {v}, h1, ENNReal.toReal_one]
    rw [← (broomSpaceEquiv q M D).symm.sum_comp, sum_broomVertex] at huniv
    exact huniv
  have hjensen_rpow : ∀ {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ) (ha : ∀ k, 0 ≤ a k),
      let r := 1 - N'⁻¹
      (∑ k : Fin K, a k ^ r) ≤ (K : ℝ) ^ (N'⁻¹) * (∑ k : Fin K, a k) ^ r := by
    intro K hK a ha r
    have hr0 : 0 ≤ r := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'_gt_one)).le
    have hr1 : r ≤ 1 := sub_le_self 1 (inv_nonneg.mpr hN'_pos.le)
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hw_sum : ∑ _k : Fin K, (1 / (K : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hK_pos.ne']
    have hconc := (Real.concaveOn_rpow hr0 hr1).le_map_sum
      (t := Finset.univ) (w := fun _ ↦ 1 / (K : ℝ)) (p := a)
      (fun _ _ ↦ by positivity) hw_sum (fun k _ ↦ mem_Ici.mpr (ha k))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconc
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun k _ ↦ ha k),
      one_div, Real.inv_rpow hK_pos.le] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hK_pos.le
    have hK_exp : (K : ℝ) * ((K : ℝ) ^ r)⁻¹ = (K : ℝ) ^ (N'⁻¹) := by
      rw [← Real.rpow_neg hK_pos.le,
        ← Real.rpow_one_add' hK_pos.le (by dsimp only [r]; linarith [inv_pos.mpr hN'_pos])]
      dsimp only [r]
      ring_nf
    calc ∑ k : Fin K, a k ^ r
        = (K : ℝ) * ((K : ℝ)⁻¹ * ∑ k : Fin K, a k ^ r) := by field_simp [hK_pos.ne']
      _ ≤ (K : ℝ) * (((K : ℝ) ^ r)⁻¹ * (∑ k : Fin K, a k) ^ r) := hmul
      _ = (K : ℝ) ^ (N'⁻¹) * (∑ k : Fin K, a k) ^ r := by rw [← mul_assoc, hK_exp]
  obtain ⟨_, _, hRη, _⟩ := finite_discrete_entropies MB.reference ν_η hm_pos
  have hSη_sum_le :
      (∑ v : BroomSpace q M D, (MB.reference {v}).toReal *
          ((ν_η {v}).toReal / (MB.reference {v}).toReal) ^ (1 - N'⁻¹)) ≤
        ε ^ (N'⁻¹) + p_max ^ (1 - N'⁻¹) * (1 - ε) ^ (N'⁻¹) := by
    simp_rw [hm_real]
    have hrew_term : ∀ v : BroomSpace q M D,
        1 / (NV : ℝ) * ((ν_η {v}).toReal / (1 / (NV : ℝ))) ^ (1 - N'⁻¹) =
          (NV : ℝ) ^ (-N'⁻¹) * (ν_η {v}).toReal ^ (1 - N'⁻¹) := by
      intro v
      have hdiv : (ν_η {v}).toReal / (1 / (NV : ℝ)) = (NV : ℝ) * (ν_η {v}).toReal := by
        field_simp [hNV_pos.ne']
      rw [hdiv, Real.mul_rpow hNV_pos.le ENNReal.toReal_nonneg, ← mul_assoc]
      congr 1
      rw [one_div, ← Real.rpow_neg_one (NV : ℝ), ← Real.rpow_add hNV_pos]
      ring_nf
    simp_rw [hrew_term, ← Finset.mul_sum]
    rw [← (broomSpaceEquiv q M D).symm.sum_comp, sum_broomVertex]
    have hH_le := hjensen_rpow (K := 2 * max q 1) (by omega)
      (fun i ↦ (ν_η {⟨.handle i⟩}).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
    have hW_le := hjensen_rpow (K := max M 1) (by omega)
      (fun j ↦ (ν_η {broomBristle q M D j}).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
    have hexp_pos : 0 < 1 - N'⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'_gt_one)
    have hpH_rpow : p_H ^ (1 - N'⁻¹) ≤ 1 :=
      Real.rpow_le_one hpH_nn (by linarith) hexp_pos.le
    have hpW_rpow : p_W ^ (1 - N'⁻¹) ≤ p_max ^ (1 - N'⁻¹) :=
      Real.rpow_le_rpow hpW_nn hpW_le_pmax hexp_pos.le
    have hK_H : ((2 * max q 1 : ℕ) : ℝ) = 2 * (q : ℝ) := by
      rw [Nat.max_eq_left hq]; push_cast; rfl
    have hK_W : ((max M 1 : ℕ) : ℝ) = (M : ℝ) := by rw [Nat.max_eq_left hM_ge_one]
    have hNV_H : (NV : ℝ) ^ (-N'⁻¹) * (2 * (q : ℝ)) ^ (N'⁻¹) = ε ^ (N'⁻¹) := by
      dsimp only [ε]
      rw [Real.rpow_neg hNV_pos.le, inv_mul_eq_div, ← Real.div_rpow h2q_pos.le hNV_pos.le]
    have hNV_W : (NV : ℝ) ^ (-N'⁻¹) * (M : ℝ) ^ (N'⁻¹) = (1 - ε) ^ (N'⁻¹) := by
      rw [h1ε_eq, Real.rpow_neg hNV_pos.le, inv_mul_eq_div,
        ← Real.div_rpow hM_pos.le hNV_pos.le]
    calc (NV : ℝ) ^ (-N'⁻¹) *
          ((∑ i : Fin (2 * max q 1), (ν_η {⟨.handle i⟩}).toReal ^ (1 - N'⁻¹)) +
            ∑ j : Fin (max M 1), (ν_η {broomBristle q M D j}).toReal ^ (1 - N'⁻¹))
        ≤ (NV : ℝ) ^ (-N'⁻¹) *
            ((2 * (q : ℝ)) ^ (N'⁻¹) * 1 + (M : ℝ) ^ (N'⁻¹) * p_max ^ (1 - N'⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.rpow_nonneg hNV_pos.le _)
          · rw [← hK_H]
            exact hH_le.trans (mul_le_mul_of_nonneg_left hpH_rpow (by positivity))
          · rw [← hK_W]
            exact hW_le.trans (mul_le_mul_of_nonneg_left hpW_rpow (by positivity))
      _ = ε ^ (N'⁻¹) + p_max ^ (1 - N'⁻¹) * (1 - ε) ^ (N'⁻¹) := by
          rw [mul_one, mul_add, ← mul_assoc, hNV_H, hNV_W, mul_comm ((1 - ε) ^ _)]
  have hS₀_eq : TauCeti.renyiEntropy N' MB.reference ν₀_m =
      -((ENNReal.ofReal ((ε / (2 * (q : ℝ))) ^ (N'⁻¹)) : ℝ≥0∞) : EReal) := by
    rw [hR₀ hN'_pos]
    congr 2
    have heq_sum : (∑ y : BroomSpace q M D,
        (ν₀_m {y}).toReal *
          ((ν₀_m {y}).toReal /
            (MB.reference {y}).toReal) ^ (-N'⁻¹)) = (ε / (2 * (q : ℝ))) ^ (N'⁻¹) := by
      rw [Finset.sum_eq_single u₀]
      · have hu0 : ν₀_m {u₀} = 1 := by simp [ν₀_m, μ₀]
        rw [hu0, ENNReal.toReal_one, one_mul, hm_real]
        have h1 : (1 : ℝ) / (1 / (NV : ℝ)) = (NV : ℝ) := one_div_one_div _
        have h2 : ε / (2 * (q : ℝ)) = (NV : ℝ)⁻¹ := by
          dsimp only [ε]; field_simp [h2q_pos.ne', hNV_pos.ne']
        rw [h1, h2, Real.inv_rpow hNV_pos.le, Real.rpow_neg hNV_pos.le]
      · intro v _ hvu₀
        have : (ν₀_m {v}).toReal = 0 := by
          simp [ν₀_m, μ₀, Measure.dirac_apply' _ (measurableSet_singleton _), hvu₀.symm]
        rw [this, zero_mul]
      · intro hu₀; exact (hu₀ (Finset.mem_univ u₀)).elim
    rw [heq_sum]
  have hS₁_eq : TauCeti.renyiEntropy N' MB.reference
      ((μ₁ : ProbabilityMeasure (BroomSpace q M D)) : Measure (BroomSpace q M D)) =
      -((ENNReal.ofReal ((1 - ε) ^ (N'⁻¹)) : ℝ≥0∞) : EReal) := by
    rw [hR₁ hN'_pos, finite_discrete_renyi_sum_eq_one_sub_inv _ _ hm_pos hN'_gt_one, hμ₁_coe]
    congr 2
    have heq_sum : (∑ y : BroomSpace q M D,
        (MB.reference {y}).toReal *
          ((ν₁_m {y}).toReal / (MB.reference {y}).toReal) ^ (1 - N'⁻¹)) =
        (1 - ε) ^ (N'⁻¹) := by
      simp_rw [hm_real]
      rw [← (broomSpaceEquiv q M D).symm.sum_comp, sum_broomVertex]
      have hexp_pos : 0 < 1 - N'⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'_gt_one)
      have hH0 : (∑ i : Fin (2 * max q 1),
          1 / (NV : ℝ) * ((ν₁_m {⟨.handle i⟩}).toReal / (1 / (NV : ℝ))) ^ (1 - N'⁻¹)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [hν₁_handle i, zero_div, Real.zero_rpow hexp_pos.ne', mul_zero]
      have hW_val : (∑ j : Fin (max M 1),
          1 / (NV : ℝ) *
            ((ν₁_m {broomBristle q M D j}).toReal / (1 / (NV : ℝ))) ^ (1 - N'⁻¹)) =
          (1 - ε) ^ (N'⁻¹) := by
        have heach : ∀ j : Fin (max M 1),
            1 / (NV : ℝ) *
              ((ν₁_m {broomBristle q M D j}).toReal / (1 / (NV : ℝ))) ^ (1 - N'⁻¹) =
            (1 / (M : ℝ)) * ((M : ℝ) / (NV : ℝ)) ^ (N'⁻¹) := by
          intro j
          rw [hν₁_bristle j]
          have hdiv : (1 / (M : ℝ)) / (1 / (NV : ℝ)) = (NV : ℝ) / (M : ℝ) := by
            field_simp [hM_pos.ne', hNV_pos.ne']
          have hpos_ratio : 0 < (M : ℝ) / (NV : ℝ) := div_pos hM_pos hNV_pos
          have hinv_eq : ((NV : ℝ) / (M : ℝ)) ^ (1 - N'⁻¹) =
              ((M : ℝ) / (NV : ℝ)) ^ (N'⁻¹ - 1) := by
            have : (NV : ℝ) / (M : ℝ) = ((M : ℝ) / (NV : ℝ))⁻¹ := (inv_div _ _).symm
            rw [this, Real.inv_rpow hpos_ratio.le, ← Real.rpow_neg hpos_ratio.le]
            ring_nf
          rw [hdiv, hinv_eq,
            show N'⁻¹ - 1 = N'⁻¹ + (-1 : ℝ) by ring,
            Real.rpow_add hpos_ratio, Real.rpow_neg_one]
          field_simp [hM_pos.ne', hNV_pos.ne']
        simp_rw [heach]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.max_eq_left hM_ge_one,
          nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul, h1ε_eq]
      exact (add_eq_right.mpr hH0).trans hW_val
    rw [heq_sum]
  have hSN' := hS N' hN'_ge_N
  rw [hRη hN'_pos, finite_discrete_renyi_sum_eq_one_sub_inv _ _ hm_pos hN'_gt_one,
    hS₀_eq, hS₁_eq,
    ← EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul
      (by norm_num : (0 : ℝ) ≤ 1 - 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4),
    EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at hSN'
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (div_pos hε_pos h2q_pos).le _))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg h1ε_pos.le _)),
    ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _))] at hSN'
  have hcontra := hSN'.trans hSη_sum_le
  dsimp only [gap_renyi] at hgap_pos
  linarith

private theorem broom_exists_not_roughCurv {D h : ℝ} (hD : 0 < D)
    (q : ℕ) (hq : 1 ≤ q) (hh : h ∈ Ioo 0 (D / 4)) :
    ∃ M₂ : ℕ, 1 ≤ M₂ ∧ ∀ M ≥ M₂, ¬ RoughCurv (broomMMS q M D) h 0 := by
  set p_max : ℝ := (1 / 4 + h / D) ^ 2
  have hpmax_lt : p_max < 1 / 4 := v3_broom_pmax_lt_quarter hD hh.1.le hh.2
  have hquarter_gap : 0 < 1 / 4 - p_max := sub_pos.mpr hpmax_lt
  let C_boltz : ℝ := 2 + (3 / 4) * Real.log (2 * (q : ℝ)) + (1 / 4) * Real.log 2 -
    (1 - p_max) * Real.log (1 - p_max)
  let ε_B : ℝ := Real.exp (-((max C_boltz 1 + 1) / (1 / 4 - p_max)))
  let ε₀ : ℝ := min (1 / 2) ε_B
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (Real.exp_pos _)
  let M₂ : ℕ := max 1 (Nat.ceil (2 * (q : ℝ) / ε₀) + 1)
  refine ⟨M₂, le_max_left _ _, fun M hM hCurv ↦ ?_⟩
  have hM_ge_one : 1 ≤ M := (le_max_left 1 _).trans hM
  set MB := broomMMS q M D
  set NV : ℕ := 2 * q + M
  have hcard_eq : Fintype.card (BroomSpace q M D) = NV := by
    rw [Fintype.ofEquiv_card (broomSpaceEquiv q M D).symm, card_broomVertex,
      Nat.max_eq_left hq, Nat.max_eq_left hM_ge_one]
  have hNV_pos : (0 : ℝ) < (NV : ℝ) := by positivity
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set ε : ℝ := 2 * (q : ℝ) / (NV : ℝ)
  have hε_pos : 0 < ε := div_pos h2q_pos hNV_pos
  have hε_lt_ε₀ : ε < ε₀ := by
    have hceil_lt : 2 * (q : ℝ) / ε₀ < (M : ℝ) := by
      have h1 : 2 * (q : ℝ) / ε₀ ≤ (Nat.ceil (2 * (q : ℝ) / ε₀) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (2 * (q : ℝ) / ε₀) + 1 ≤ M := (le_max_right 1 _).trans hM
      have h2' : (Nat.ceil (2 * (q : ℝ) / ε₀) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2
      linarith
    have hmul : 2 * (q : ℝ) < ε₀ * (M : ℝ) := by linarith [(div_lt_iff₀ hε₀_pos).mp hceil_lt]
    have hNV_gt : 2 * (q : ℝ) < ε₀ * (NV : ℝ) := by
      have : (M : ℝ) ≤ (NV : ℝ) := by dsimp only [NV]; push_cast; linarith
      nlinarith
    exact (div_lt_iff₀ hNV_pos).mpr hNV_gt
  have hε_lt_half : ε < 1 / 2 := hε_lt_ε₀.trans_le (min_le_left _ _)
  have hε_lt_εB : ε < ε_B := hε_lt_ε₀.trans_le (min_le_right _ _)
  have h1ε_eq : 1 - ε = (M : ℝ) / (NV : ℝ) := by
    dsimp only [ε, NV]; field_simp [hNV_pos.ne']; push_cast; ring
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hm_ref : MB.reference = broomUniformMeasure q M D :=
    TauCeti.MetricMeasureSpace.reference_ofFinite _
  have hm_pos : ∀ v : BroomSpace q M D, 0 < MB.reference {v} := by
    intro v; rw [hm_ref]; exact broomUniformMeasure_singleton_pos q M D v
  have hm_real : ∀ v : BroomSpace q M D, (MB.reference {v}).toReal = 1 / (NV : ℝ) := by
    intro v
    rw [hm_ref, broomUniformMeasure_singleton, hcard_eq, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast]
  set u₀ := broomRoot q M D
  set μ₀ := diracWasserstein u₀
  let ν₁_m : Measure (BroomSpace q M D) :=
    ∑ j : Fin (max M 1), (1 / (M : ℝ≥0∞)) • Measure.dirac (broomBristle q M D j)
  have hprob_ν₁ : IsProbabilityMeasure ν₁_m := by
    refine ⟨?_⟩
    rw [VoronoiDiscretization.measure_finset_sum_apply]
    simp only [smul_apply, MeasurableSet.univ, Measure.dirac_apply', indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.max_eq_left hM_ge_one, nsmul_eq_mul, one_div]
    exact ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le zero_lt_one hM_ge_one)))
      (ENNReal.natCast_ne_top M)
  let μ₁ : TauCeti.WassersteinSpace 2 (BroomSpace q M D) :=
    TauCeti.WassersteinSpace.mk ν₁_m.toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded u₀ BoundedSpace.bounded_univ
        (.of_forall fun _ ↦ mem_univ _))
  have hμ₁_coe :
      ((μ₁ : ProbabilityMeasure (BroomSpace q M D)) : Measure (BroomSpace q M D)) = ν₁_m := by
    simp [μ₁]
  have hν₁_handle : ∀ i : Fin (2 * max q 1), (ν₁_m {⟨.handle i⟩}).toReal = 0 := by
    intro i; rw [VoronoiDiscretization.measure_finset_sum_apply]; simp [broomBristle]
  have hν₁_bristle : ∀ j : Fin (max M 1), (ν₁_m {broomBristle q M D j}).toReal = 1 / (M : ℝ) := by
    intro j
    rw [VoronoiDiscretization.measure_finset_sum_apply]
    simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hjj'
      have hne : broomBristle q M D j ≠ broomBristle q M D j' := fun heq ↦
        hjj' (BroomVertex.bristle.inj (congrArg BroomSpace.vert heq)).symm
      simp [hne]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hd01 : dist μ₀ μ₁ = D := by
    have hsq := dist_sq_diracWasserstein_eq_sum u₀ μ₁
    rw [hμ₁_coe, ← (broomSpaceEquiv q M D).symm.sum_comp, sum_broomVertex] at hsq
    have hsum_h : (∑ i : Fin (2 * max q 1),
        (ν₁_m {(broomSpaceEquiv q M D).symm (.handle i)}).toReal *
          dist u₀ ((broomSpaceEquiv q M D).symm (.handle i)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [broomSpaceEquiv, hν₁_handle i]
    have hsum_b : (∑ j : Fin (max M 1),
        (ν₁_m {(broomSpaceEquiv q M D).symm (.bristle j)}).toReal *
          dist u₀ ((broomSpaceEquiv q M D).symm (.bristle j)) ^ 2) = D ^ 2 := by
      have heach : ∀ j : Fin (max M 1),
          (ν₁_m {(broomSpaceEquiv q M D).symm (.bristle j)}).toReal *
            dist u₀ ((broomSpaceEquiv q M D).symm (.bristle j)) ^ 2 =
          (1 / (M : ℝ)) * D ^ 2 := by
        intro j
        change (ν₁_m {broomBristle q M D j}).toReal * dist u₀ (broomBristle q M D j) ^ 2 = _
        rw [hν₁_bristle j, dist_broomRoot_broomBristle hq hD j]
      simp_rw [heach]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.max_eq_left hM_ge_one,
        nsmul_eq_mul]
      field_simp [hM_pos.ne']
    rw [hsum_h, zero_add, hsum_b] at hsq
    exact (sq_eq_sq₀ dist_nonneg hD.le).mp hsq
  set ν₀_m := ((μ₀ : ProbabilityMeasure (BroomSpace q M D)) : Measure (BroomSpace q M D))
  obtain ⟨hac₀, _, _, hB₀⟩ := finite_discrete_entropies MB.reference ν₀_m hm_pos
  obtain ⟨hac₁, _, _, hB₁⟩ := finite_discrete_entropies MB.reference
    ((μ₁ : ProbabilityMeasure (BroomSpace q M D)) : Measure (BroomSpace q M D)) hm_pos
  have hEnt₀ : TauCeti.boltzmannEntropy MB.reference ν₀_m =
      ((Real.log (2 * (q : ℝ) / ε) : ℝ) : EReal) := by
    rw [hB₀]
    congr 1
    rw [Finset.sum_eq_single u₀]
    · have hu0 : ν₀_m {u₀} = 1 := by simp [ν₀_m, μ₀]
      rw [hu0, ENNReal.toReal_one, hm_real]
      have hNV_eq : 2 * (q : ℝ) / ε = (NV : ℝ) := by
        dsimp only [ε]; field_simp [h2q_pos.ne', hNV_pos.ne']
      rw [hNV_eq, one_div_one_div]
      field_simp [hNV_pos.ne']
    · intro v _ hvu₀
      have : (ν₀_m {v}).toReal = 0 := by
        simp [ν₀_m, μ₀, Measure.dirac_apply' _ (measurableSet_singleton _), hvu₀.symm]
      rw [this]; simp
    · intro hu₀; exact (hu₀ (Finset.mem_univ u₀)).elim
  have hEnt₁ : TauCeti.boltzmannEntropy MB.reference
      ((μ₁ : ProbabilityMeasure (BroomSpace q M D)) : Measure (BroomSpace q M D)) =
      ((Real.log (1 / (1 - ε)) : ℝ) : EReal) := by
    rw [hB₁, hμ₁_coe]
    congr 1
    simp_rw [hm_real]
    rw [← (broomSpaceEquiv q M D).symm.sum_comp, sum_broomVertex]
    have hH0 : (∑ i : Fin (2 * max q 1),
        1 / (NV : ℝ) * ((ν₁_m {⟨.handle i⟩}).toReal / (1 / (NV : ℝ)) *
          Real.log ((ν₁_m {⟨.handle i⟩}).toReal / (1 / (NV : ℝ))))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hν₁_handle i]
    have hW_val : (∑ j : Fin (max M 1),
        1 / (NV : ℝ) * ((ν₁_m {broomBristle q M D j}).toReal / (1 / (NV : ℝ)) *
          Real.log ((ν₁_m {broomBristle q M D j}).toReal / (1 / (NV : ℝ))))) =
        Real.log (1 / (1 - ε)) := by
      have heach : ∀ j : Fin (max M 1),
          1 / (NV : ℝ) * ((ν₁_m {broomBristle q M D j}).toReal / (1 / (NV : ℝ)) *
            Real.log ((ν₁_m {broomBristle q M D j}).toReal / (1 / (NV : ℝ)))) =
          (1 / (M : ℝ)) * Real.log (1 / (1 - ε)) := by
        intro j
        rw [hν₁_bristle j]
        have hdiv : (1 / (M : ℝ)) / (1 / (NV : ℝ)) = 1 / (1 - ε) := by
          rw [h1ε_eq]; field_simp [hM_pos.ne', hNV_pos.ne']
        rw [hdiv, h1ε_eq]
        field_simp [hM_pos.ne', hNV_pos.ne']
      simp_rw [heach]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.max_eq_left hM_ge_one,
        nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul]
    exact (add_eq_right.mpr hH0).trans hW_val
  obtain ⟨η, _, _, hrough, hBineq⟩ := hCurv hac₀ hac₁
    (BoundedSpace.bounded_univ.subset (subset_univ _))
    (BoundedSpace.bounded_univ.subset (subset_univ _))
    (by rw [hEnt₀]; exact EReal.coe_ne_top _)
    (by rw [hEnt₁]; exact EReal.coe_ne_top _) (1 / 4) ⟨by norm_num, by norm_num⟩
  set ν_η := ((η : ProbabilityMeasure (BroomSpace q M D)) : Measure (BroomSpace q M D))
  set p_W : ℝ := ∑ j : Fin (max M 1), (ν_η {broomBristle q M D j}).toReal
  set p_H : ℝ := ∑ i : Fin (2 * max q 1), (ν_η {⟨.handle i⟩}).toReal
  have hpW_le_pmax : p_W ≤ p_max := by
    have hd_sq := dist_sq_diracWasserstein_eq_sum u₀ η
    rw [← (broomSpaceEquiv q M D).symm.sum_comp, sum_broomVertex] at hd_sq
    have hsum_h_nn : 0 ≤ ∑ i : Fin (2 * max q 1),
        (ν_η {(broomSpaceEquiv q M D).symm (.handle i)}).toReal *
          dist u₀ ((broomSpaceEquiv q M D).symm (.handle i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hsum_b_eq : (∑ j : Fin (max M 1),
        (ν_η {(broomSpaceEquiv q M D).symm (.bristle j)}).toReal *
          dist u₀ ((broomSpaceEquiv q M D).symm (.bristle j)) ^ 2) = p_W * D ^ 2 := by
      have heach : ∀ j : Fin (max M 1),
          (ν_η {(broomSpaceEquiv q M D).symm (.bristle j)}).toReal *
            dist u₀ ((broomSpaceEquiv q M D).symm (.bristle j)) ^ 2 =
          (ν_η {broomBristle q M D j}).toReal * D ^ 2 := by
        intro j
        change (ν_η {broomBristle q M D j}).toReal * dist u₀ (broomBristle q M D j) ^ 2 = _
        rw [dist_broomRoot_broomBristle hq hD j]
      simp_rw [heach, ← Finset.sum_mul]
      rfl
    have hpW_D2 : p_W * D ^ 2 ≤ dist μ₀ η ^ 2 := by linarith
    have h1 := hrough.1
    rw [hd01] at h1
    have h1_sq : dist μ₀ η ^ 2 ≤ (1 / 4 * D + h) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h1 2
    have hrew : (1 / 4 * D + h) ^ 2 = p_max * D ^ 2 := by
      dsimp only [p_max]; field_simp [hD.ne']
    exact le_of_mul_le_mul_right (hpW_D2.trans (h1_sq.trans_eq hrew)) (sq_pos_of_pos hD)
  have hpHW_sum : p_H + p_W = 1 := by
    have huniv : ∑ v : BroomSpace q M D, (ν_η {v}).toReal = 1 := by
      have h1 : (∑ v : BroomSpace q M D, ν_η {v}) = ν_η Set.univ := by
        have hu : (Set.univ : Set (BroomSpace q M D)) = ⋃ v ∈ Finset.univ, ({v} : Set _) := by
          ext x; simp
        rw [hu, measure_biUnion_finset
          (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
          (fun a _ ↦ measurableSet_singleton a)]
      rw [measure_univ] at h1
      rw [← ENNReal.toReal_sum fun v _ ↦ measure_ne_top ν_η {v}, h1, ENNReal.toReal_one]
    rw [← (broomSpaceEquiv q M D).symm.sum_comp, sum_broomVertex] at huniv
    exact huniv
  have hpH_ge : 1 - p_max ≤ p_H := by linarith
  have h1pmax_pos : 0 < 1 - p_max := by linarith
  have hpH_pos : 0 < p_H := h1pmax_pos.trans_le hpH_ge
  obtain ⟨_, _, _, hBη⟩ := finite_discrete_entropies MB.reference ν_η hm_pos
  have hEntη_ge : (1 - p_max) * Real.log ((1 - p_max) / ε) - 1 ≤
      ∑ v : BroomSpace q M D, (MB.reference {v}).toReal *
        (((ν_η {v}).toReal / (MB.reference {v}).toReal) *
          Real.log ((ν_η {v}).toReal / (MB.reference {v}).toReal)) := by
    simp_rw [hm_real]
    rw [← (broomSpaceEquiv q M D).symm.sum_comp, sum_broomVertex]
    have hH_jensen : p_H * Real.log (p_H / ε) ≤
        ∑ i : Fin (2 * max q 1),
          1 / (NV : ℝ) * (((ν_η {⟨.handle i⟩}).toReal / (1 / (NV : ℝ))) *
            Real.log ((ν_η {⟨.handle i⟩}).toReal / (1 / (NV : ℝ)))) := by
      let K := 2 * max q 1
      have hK_eq : (K : ℝ) = 2 * (q : ℝ) := by
        dsimp only [K]; rw [Nat.max_eq_left hq]; push_cast; rfl
      have hK_pos : (0 : ℝ) < (K : ℝ) := by rw [hK_eq]; exact h2q_pos
      have hw_sum : ∑ _i : Fin K, (1 / (K : ℝ)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hK_pos.ne']
      have hj := Real.convexOn_mul_log.map_sum_le
        (t := Finset.univ) (w := fun _ ↦ 1 / (K : ℝ))
        (p := fun i : Fin K ↦ (ν_η {⟨.handle i⟩}).toReal / (1 / (NV : ℝ)))
        (fun _ _ ↦ by positivity) hw_sum
        (fun _ _ ↦ mem_Ici.mpr (div_nonneg ENNReal.toReal_nonneg (by positivity)))
      simp only [smul_eq_mul, ← Finset.mul_sum] at hj
      have havg : (1 / (K : ℝ)) *
          (∑ i : Fin K, (ν_η {⟨.handle i⟩}).toReal / (1 / (NV : ℝ))) = p_H / ε := by
        rw [← Finset.sum_div]
        dsimp only [p_H, ε]
        rw [hK_eq]
        field_simp [h2q_pos.ne', hNV_pos.ne']
        rfl
      rw [havg] at hj
      have hmul := mul_le_mul_of_nonneg_left hj hε_pos.le
      have hlhs : ε * (p_H / ε * Real.log (p_H / ε)) = p_H * Real.log (p_H / ε) := by
        field_simp [hε_pos.ne']
      have hrhs : ε * (1 / (K : ℝ) * ∑ i : Fin K,
          (ν_η {⟨.handle i⟩}).toReal / (1 / (NV : ℝ)) *
            Real.log ((ν_η {⟨.handle i⟩}).toReal / (1 / (NV : ℝ)))) =
          ∑ i : Fin K, 1 / (NV : ℝ) * ((ν_η {⟨.handle i⟩}).toReal / (1 / (NV : ℝ)) *
            Real.log ((ν_η {⟨.handle i⟩}).toReal / (1 / (NV : ℝ)))) := by
        rw [← mul_assoc, ← Finset.mul_sum]
        have hc : ε * (1 / (K : ℝ)) = 1 / (NV : ℝ) := by
          dsimp only [ε]; rw [hK_eq]; field_simp [h2q_pos.ne', hNV_pos.ne']
        rw [hc]
      linarith
    have hratio_gt_one : 1 < (1 - p_max) / ε := by
      rw [one_lt_div hε_pos]; linarith
    have hpH_mono : (1 - p_max) * Real.log ((1 - p_max) / ε) ≤ p_H * Real.log (p_H / ε) := by
      have hlog_pos : 0 < Real.log ((1 - p_max) / ε) := Real.log_pos hratio_gt_one
      have hlog_le : Real.log ((1 - p_max) / ε) ≤ Real.log (p_H / ε) :=
        Real.log_le_log (div_pos h1pmax_pos hε_pos)
          (div_le_div_of_nonneg_right hpH_ge hε_pos.le)
      exact mul_le_mul hpH_ge hlog_le hlog_pos.le hpH_pos.le
    have hW_ge : -1 ≤ ∑ j : Fin (max M 1),
        1 / (NV : ℝ) * (((ν_η {broomBristle q M D j}).toReal / (1 / (NV : ℝ))) *
          Real.log ((ν_η {broomBristle q M D j}).toReal / (1 / (NV : ℝ)))) := by
      have heach : ∀ j : Fin (max M 1),
          -(1 / (NV : ℝ)) ≤ 1 / (NV : ℝ) *
            (((ν_η {broomBristle q M D j}).toReal / (1 / (NV : ℝ))) *
              Real.log ((ν_η {broomBristle q M D j}).toReal / (1 / (NV : ℝ)))) := by
        intro j
        have hlow := real_mul_log_ge_neg_one
          (x := (ν_η {broomBristle q M D j}).toReal / (1 / (NV : ℝ)))
          (div_nonneg ENNReal.toReal_nonneg (by positivity))
        have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 1 / (NV : ℝ))
        linarith
      have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ heach j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum_ge
      have hlhs_eq : (max M 1 : ℕ) • -(1 / (NV : ℝ)) = (M : ℝ) * -(1 / (NV : ℝ)) := by
        rw [Nat.max_eq_left hM_ge_one, nsmul_eq_mul]
      rw [hlhs_eq] at hsum_ge
      have hM_le_NV : (M : ℝ) / (NV : ℝ) ≤ 1 := by
        rw [div_le_one hNV_pos]; dsimp only [NV]; push_cast; linarith
      have hneg : -1 ≤ (M : ℝ) * -(1 / (NV : ℝ)) := by
        have : (M : ℝ) * -(1 / (NV : ℝ)) = -((M : ℝ) / (NV : ℝ)) := by ring
        linarith
      exact hneg.trans hsum_ge
    rw [sub_eq_add_neg]
    exact add_le_add (hpH_mono.trans hH_jensen) hW_ge
  simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero] at hBineq
  rw [hBη, hEnt₀, hEnt₁, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hBineq
  have hcomb := hEntη_ge.trans hBineq
  have hlog_lhs : (1 - p_max) * Real.log ((1 - p_max) / ε) - 1 =
      (1 - p_max) * Real.log (1 - p_max) - (1 - p_max) * Real.log ε - 1 := by
    rw [Real.log_div h1pmax_pos.ne' hε_pos.ne']; ring
  have hlog_rhs0 : Real.log (2 * (q : ℝ) / ε) = Real.log (2 * (q : ℝ)) - Real.log ε :=
    Real.log_div h2q_pos.ne' hε_pos.ne'
  have hlog_rhs1 : Real.log (1 / (1 - ε)) ≤ Real.log 2 := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ h1ε_pos]; linarith
  have hlog_ε_lt : Real.log ε < -((max C_boltz 1 + 1) / (1 / 4 - p_max)) := by
    have h1 := Real.log_lt_log hε_pos hε_lt_εB
    rwa [Real.log_exp] at h1
  have hgap_log : max C_boltz 1 + 1 < -(1 / 4 - p_max) * Real.log ε := by
    rw [← neg_div] at hlog_ε_lt
    have h1 : Real.log ε * (1 / 4 - p_max) < -(max C_boltz 1 + 1) :=
      (lt_div_iff₀ hquarter_gap).mp hlog_ε_lt
    linarith
  have hC_le : C_boltz ≤ max C_boltz 1 := le_max_left _ _
  dsimp only [C_boltz] at hC_le
  rw [hlog_lhs, hlog_rhs0] at hcomb
  linarith

/-- **Part 2 of `prop_bounded_ratio_calibration` (Sharp $D / 4$ separation on connected
uniform-measure broom graphs $\mathrm{Br}_{2q, M}$, L1768–1772, L1801–1817)**:
for every $D > 0$, $N \ge 1$, $q \ge 1$, and $h \in (0, D / 4)$, there exists $M_0 \ge 1$ such
that for every $M \ge M_0$:
1. `(broomGraph q M).Connected`, `Metric.diam (broomMMS q M D).support = D`, and all vertices have
   uniform reference mass ($\rho_{\mathrm{vol}} = 1$);
2. `¬ RoughCD (broomMMS q M D) h 0 N` and `¬ RoughCurv (broomMMS q M D) h 0`. -/
theorem prop_broom_uniform_calibration {D h N : ℝ} (hD : 0 < D) (hN : 1 ≤ N)
    (q : ℕ) (hq : 1 ≤ q) (hh : h ∈ Ioo 0 (D / 4)) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀,
      (broomGraph q M).Connected ∧
      Metric.diam (broomMMS q M D).support = D ∧
      (∀ u v : BroomSpace q M D,
        ((broomMMS q M D).reference {u}).toReal /
          ((broomMMS q M D).reference {v}).toReal = 1) ∧
      ¬ RoughCD (broomMMS q M D) h 0 N ∧
      ¬ RoughCurv (broomMMS q M D) h 0 := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := broom_exists_not_roughCD hD hN q hq hh
  obtain ⟨M₂, _, hM₂⟩ := broom_exists_not_roughCurv hD q hq hh
  refine ⟨max M₁ M₂, hM₁_pos.trans (le_max_left _ _), fun M hM ↦ ?_⟩
  have hM_ge_one : 1 ≤ M := hM₁_pos.trans ((le_max_left _ _).trans hM)
  exact ⟨broomGraph_connected hq, diam_support_broomMMS hq hM_ge_one hD,
    broomMMS_mass_ratio_eq_one q M D,
    hM₁ M ((le_max_left _ _).trans hM),
    hM₂ M ((le_max_right _ _).trans hM)⟩

/-- **Proposition (`prop_bounded_ratio_calibration`, `AlexandrovSpectralPolytopes-2026.tex`
L1761–1817)**: complete bounded-mass-ratio calibration theorem combining:
* **Part (1)**: exact uniform two-point threshold $\kappa_{\mathrm{unif}}^{(2)} =
  (\sqrt{2} - 1) / 2$ on $X_2$ ($\rho_{\mathrm{vol}} = 1$);
* **Part (2)**: connected uniform-measure broom graphs $\mathrm{Br}_{2q, M}$
  ($\rho_{\mathrm{vol}} = 1$, $\operatorname{diam} = D$) refuting both weak
  $h\text{-}\mathsf{CD}(0, N)$ and
  $h\text{-}\mathrm{Curv} \ge 0$ for every $h \in (0, D / 4)$ and all $M \ge M_0$. -/
theorem prop_bounded_ratio_calibration {D N : ℝ} (hD : 0 < D) (hN : 1 ≤ N) :
    -- Part (1): Exact uniform two-point threshold `κ_unif^{(2)} = (√2 - 1) / 2` on `X_2`
    (∀ {h : ℝ},
      (RoughCD (symTwoPointMMS D) h 0 N ↔ uniformTwoPointThreshold * D ≤ h) ∧
      (RoughCurv (symTwoPointMMS D) h 0 ↔ uniformTwoPointThreshold * D ≤ h)) ∧
    -- Part (2): Connected uniform-measure broom graphs `Br_{2q, M}` (`ρ_vol = 1`) reaching `D / 4`
    (∀ (q : ℕ), 1 ≤ q → ∀ {h : ℝ}, h ∈ Ioo 0 (D / 4) →
      ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀,
        (broomGraph q M).Connected ∧
        Metric.diam (broomMMS q M D).support = D ∧
        (∀ u v : BroomSpace q M D,
          ((broomMMS q M D).reference {u}).toReal /
            ((broomMMS q M D).reference {v}).toReal = 1) ∧
        ¬ RoughCD (broomMMS q M D) h 0 N ∧
        ¬ RoughCurv (broomMMS q M D) h 0) :=
  ⟨fun {_} ↦ prop_uniform_two_point_calibration hD hN,
    fun q hq {_} hh ↦ prop_broom_uniform_calibration hD hN q hq hh⟩

end RoughRicciPolytopes

end
