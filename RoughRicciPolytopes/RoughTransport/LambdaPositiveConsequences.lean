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

public import RoughRicciPolytopes.RoughTransport.V7AuditCompletions
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# General $(\Lambda, h)$-Rough Curvature Consequences (`P2-W1`)

This module formalizes Definitions 1–2, Lemma 4(1), and Theorem 7(1)–(4) of
`PositiveRoughRicciPolytopes-2026.tex` (`L411–570`) for arbitrary multiplicative distortion
$\Lambda \ge 1$ and additive roughness $h \ge 0$ ($h > 0$ in Brunn–Minkowski / Talagrand) on
complete separable metric-measure spaces without compactness or finiteness hypotheses:

1. **General $(\Lambda, h)$ Rough Wasserstein Distances (`Def. 1`)**:
   `perturbedWassersteinEDistLambdaPlus`, `perturbedWassersteinEDistLambdaMinus`,
   `perturbedWassersteinLambdaPlus`, `perturbedWassersteinLambdaMinus`,
   `perturbedWassersteinLambdaSigned`, and the exact scaling identity
   `Λ * d_W^{Λ, +h}(ν₀, ν₁) = d_W^{1, +(Λ h)}(ν₀, ν₁)`.
2. **Rough Boltzmann Curvature `RoughLambdaCurv` & `RoughLambdaCurvP2` (`Def. 2`)**:
   specialization `roughLambdaCurv_one_iff_roughCurv` at $\Lambda = 1$, parameter monotonicity
   in $(\Lambda, h, K)$, and Lemma 4(1) `lem_bilipschitz_rough_curv_transfer` /
   `lem_bilipschitz_rough_cd_and_curv_transfer`.
3. **Theorem 7(1)–(4) at General $\Lambda \ge 1$**:
   - `thm_lambda_rough_talagrand` (including proving `TauCeti.HasFiniteMoment 2 M.reference`
     unconditionally via monotone ball exhaustion);
   - `thm_lambda_rough_concentration` (Marton concentration & Gaussian decay);
   - `thm_lambda_rough_lipschitz_mgf` (Bobkov–Götze exponential integrability);
   - `thm_lambda_rough_brunn_minkowski` (strong $(\Lambda, h)$-rough Brunn–Minkowski with
     `roughThetaLambdaSet` and `sigmaLambda`);
   - `thm_BS_B_positive_consequences_lambda` (bundled Parts (1)–(4)).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal Topology

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helpers (`T0`) -/

-- tier: T0
theorem lambda_mul_max_inv_sub {Λ h d : ℝ} (hΛ : 0 < Λ) :
    Λ * max (Λ⁻¹ * d - h) 0 = max (d - Λ * h) 0 := by
  rw [mul_max_of_nonneg _ _ hΛ.le, mul_zero, mul_sub, mul_inv_cancel_left₀ hΛ.ne']

-- tier: T0
theorem lambda_inv_mul_max_mul_add {Λ h d : ℝ} (hΛ : 0 < Λ) :
    Λ⁻¹ * max (Λ * d + h) 0 = max (d + Λ⁻¹ * h) 0 := by
  rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hΛ.le), mul_zero, mul_add,
    inv_mul_cancel_left₀ hΛ.ne']

-- tier: T0
theorem lambda_max_inv_sub_anti {Λ₁ Λ₂ h₁ h₂ d : ℝ}
    (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ ≤ Λ₂) (hh : h₁ ≤ h₂) (hd : 0 ≤ d) :
    max (Λ₂⁻¹ * d - h₂) 0 ≤ max (Λ₁⁻¹ * d - h₁) 0 := by
  have hinv : Λ₂⁻¹ ≤ Λ₁⁻¹ := (inv_le_inv₀ (hΛ₁.trans_le hΛ) hΛ₁).mpr hΛ
  have hmul : Λ₂⁻¹ * d ≤ Λ₁⁻¹ * d := mul_le_mul_of_nonneg_right hinv hd
  exact max_le_max_right 0 (by linarith)

-- tier: T0
theorem lambda_max_mul_add_mono {Λ₁ Λ₂ h₁ h₂ d : ℝ}
    (hΛ : Λ₁ ≤ Λ₂) (hh : h₁ ≤ h₂) (hd : 0 ≤ d) :
    max (Λ₁ * d + h₁) 0 ≤ max (Λ₂ * d + h₂) 0 := by
  have hmul : Λ₁ * d ≤ Λ₂ * d := mul_le_mul_of_nonneg_right hΛ hd
  exact max_le_max_right 0 (by linarith)

-- tier: T0
theorem lambda_curv_sq_scale_nonneg {K Λ d₁ d₂ : ℝ}
    (hK : 0 ≤ K) (hΛ : 0 < Λ) (hd₁ : 0 ≤ d₁) (hd : Λ * d₁ = d₂) :
    K / Λ ^ 2 * d₂ ^ 2 = K * d₁ ^ 2 := by
  have _ := hK
  have _ := hd₁
  rw [← hd]
  field_simp [hΛ.ne']

-- tier: T0
theorem lambda_curv_sq_scale_neg {K Λ d₁ d₂ : ℝ}
    (hK : K < 0) (hΛ : 0 < Λ) (hd : d₁ = Λ * d₂) :
    K * Λ ^ 2 * d₂ ^ 2 = K * d₁ ^ 2 := by
  have _ := hK
  have _ := hΛ
  rw [hd]
  ring

-- tier: T0
theorem lambda_talagrand_ball_bound_alg {K Λ L h : ℝ}
    (_hK : 0 < K) (hΛ : 0 < Λ) (_hL : 0 ≤ L) (hh : 0 ≤ h)
    (hd : K / 8 * (Λ⁻¹ * L - h) ^ 2 ≤ K / 8 * (Real.sqrt (8 * (K / Λ ^ 2)⁻¹ * L)) ^ 2) :
    0 ≤ Λ * (Real.sqrt (8 * L / K) + h) := by
  have _ := hd
  positivity

-- tier: T0
theorem lambda_concentration_shift_alg {K Λ r h g : ℝ}
    (hK : 0 < K) (hΛ : 0 < Λ) (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hr : 2 * Λ * g + 4 * Λ * h ≤ r) :
    -(K / (2 * Λ ^ 2)) * (max 0 (r - 2 * (Λ * h) - Λ * g)) ^ 2 ≤ -K * r ^ 2 / (8 * Λ ^ 2) := by
  have hr0 : 0 ≤ r := by
    have h1 : 0 ≤ Λ * g := mul_nonneg hΛ.le hg
    have h2 : 0 ≤ Λ * h := mul_nonneg hΛ.le hh
    linarith
  have h1 : r / 2 ≤ r - 2 * (Λ * h) - Λ * g := by linarith
  have h2 : r / 2 ≤ max 0 (r - 2 * (Λ * h) - Λ * g) := h1.trans (le_max_right _ _)
  have h3 : (r / 2) ^ 2 ≤ (max 0 (r - 2 * (Λ * h) - Λ * g)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h2 2
  have hKΛ : 0 ≤ K / (2 * Λ ^ 2) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h3 hKΛ
  have h5 : K / (2 * Λ ^ 2) * (r / 2) ^ 2 = K * r ^ 2 / (8 * Λ ^ 2) := by ring
  calc -(K / (2 * Λ ^ 2)) * max 0 (r - 2 * (Λ * h) - Λ * g) ^ 2
      = -(K / (2 * Λ ^ 2) * max 0 (r - 2 * (Λ * h) - Λ * g) ^ 2) := by ring
    _ ≤ -(K / (2 * Λ ^ 2) * (r / 2) ^ 2) := neg_le_neg h4
    _ = -K * r ^ 2 / (8 * Λ ^ 2) := by rw [h5]; ring

-- tier: T0
theorem lambda_bm_sigma_budget_alg {t W₀ W₁ W Λ h D_A : ℝ}
    (hΛ : 1 ≤ Λ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hW : W ^ 2 ≤ D_A ^ 2)
    (hs : (1 - t) * W₀ ^ 2 + t * W₁ ^ 2 ≤ Λ ^ 2 * t * (1 - t) * W ^ 2 + h ^ 2) :
    (1 - t) * W₀ ^ 2 + t * W₁ ^ 2 ≤
      t * (1 - t) * W ^ 2 + ((Λ ^ 2 - 1) * t * (1 - t) * D_A ^ 2 + h ^ 2) := by
  have hΛ1 : 0 ≤ Λ ^ 2 - 1 := by nlinarith
  have htt : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  have h1 : (Λ ^ 2 - 1) * t * (1 - t) * W ^ 2 ≤ (Λ ^ 2 - 1) * t * (1 - t) * D_A ^ 2 := by
    have hfac : 0 ≤ (Λ ^ 2 - 1) * t * (1 - t) := by nlinarith
    exact mul_le_mul_of_nonneg_left hW hfac
  linarith

-- tier: T0
theorem lambda_bm_budget_delta_alg {t W₀ W₁ W σ δ : ℝ}
    (hs : (1 - t) * W₀ ^ 2 + t * W₁ ^ 2 ≤ t * (1 - t) * W ^ 2 + σ ^ 2) :
    (1 - t) * (W₀ ^ 2 + δ) + t * (W₁ ^ 2 + δ) - t * (1 - t) * W ^ 2 ≤ σ ^ 2 + δ := by
  nlinarith

-- tier: T0
theorem lambda_bm_dist_sq_nonneg {t _W₀ _W₁ W : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ t * (1 - t) * W ^ 2 :=
  mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg W)

-- tier: T0
theorem thetaLambda_nonneg {K Λ h θ : ℝ} (hΛ : 0 ≤ Λ) (hh : 0 ≤ h) (hθ : 0 ≤ θ) :
    0 ≤ thetaLambda K Λ h θ := by
  unfold thetaLambda
  split_ifs
  · exact le_max_left _ _
  · exact add_nonneg (mul_nonneg hΛ hθ) hh

-- tier: T0
theorem thetaLambda_anti_lambda_h_of_nonneg {K Λ₁ Λ₂ h₁ h₂ θ : ℝ}
    (hK : 0 ≤ K) (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ ≤ Λ₂) (hh : h₁ ≤ h₂) (hθ : 0 ≤ θ) :
    thetaLambda K Λ₂ h₂ θ ≤ thetaLambda K Λ₁ h₁ θ := by
  rw [thetaLambda_of_nonneg hK, thetaLambda_of_nonneg hK]
  have hinv : Λ₂⁻¹ ≤ Λ₁⁻¹ := (inv_le_inv₀ (hΛ₁.trans_le hΛ) hΛ₁).mpr hΛ
  have hmul : Λ₂⁻¹ * θ ≤ Λ₁⁻¹ * θ := mul_le_mul_of_nonneg_right hinv hθ
  exact max_le_max_left 0 (by linarith)

-- tier: T0
theorem thetaLambda_mono_lambda_h_of_neg {K Λ₁ Λ₂ h₁ h₂ θ : ℝ}
    (hK : K < 0) (hΛ : Λ₁ ≤ Λ₂) (hh : h₁ ≤ h₂) (hθ : 0 ≤ θ) :
    thetaLambda K Λ₁ h₁ θ ≤ thetaLambda K Λ₂ h₂ θ := by
  rw [thetaLambda_of_neg hK, thetaLambda_of_neg hK]
  have hmul : Λ₁ * θ ≤ Λ₂ * θ := mul_le_mul_of_nonneg_right hΛ hθ
  linarith

/-! ### 2. General $(\Lambda, h)$ Perturbed Wasserstein Distances (`Def. 1`) -/

section LambdaPerturbedWasserstein

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Extended-real multiplicative-additive perturbed $2$-Wasserstein distance
$d_W^{\Lambda, +h}(\nu_0, \nu_1)$ with cost $((\Lambda^{-1} d(x_0, x_1) - h)_+)^2$
(`def:h-Wasserstein-distance`, `eqn:h-Wasserstein-distance`). -/
def perturbedWassersteinEDistLambdaPlus (Λ h : ℝ) (ν₀ ν₁ : Measure X) : ℝ≥0∞ :=
  ⨅ (q : Measure (X × X)) (_ : TauCeti.IsCoupling q ν₀ ν₁),
    (∫⁻ p, ENNReal.ofReal ((max (Λ⁻¹ * dist p.1 p.2 - h) 0) ^ 2) ∂q) ^ (1 / 2 : ℝ)

/-- Extended-real multiplicative-additive perturbed $2$-Wasserstein distance
$d_W^{\Lambda, -h}(\nu_0, \nu_1)$ with cost $((\Lambda d(x_0, x_1) + h)_+)^2$
(`def:h-Wasserstein-distance`). -/
def perturbedWassersteinEDistLambdaMinus (Λ h : ℝ) (ν₀ ν₁ : Measure X) : ℝ≥0∞ :=
  ⨅ (q : Measure (X × X)) (_ : TauCeti.IsCoupling q ν₀ ν₁),
    (∫⁻ p, ENNReal.ofReal ((max (Λ * dist p.1 p.2 + h) 0) ^ 2) ∂q) ^ (1 / 2 : ℝ)

/-- Real-valued multiplicative-additive perturbed $2$-Wasserstein distance
$d_W^{\Lambda, +h}(\nu_0, \nu_1)$. -/
def perturbedWassersteinLambdaPlus (Λ h : ℝ) (ν₀ ν₁ : Measure X) : ℝ :=
  (perturbedWassersteinEDistLambdaPlus Λ h ν₀ ν₁).toReal

/-- Real-valued multiplicative-additive perturbed $2$-Wasserstein distance
$d_W^{\Lambda, -h}(\nu_0, \nu_1)$. -/
def perturbedWassersteinLambdaMinus (Λ h : ℝ) (ν₀ ν₁ : Measure X) : ℝ :=
  (perturbedWassersteinEDistLambdaMinus Λ h ν₀ ν₁).toReal

/-- Signed choice of $d_W^{\Lambda, +h}$ (when $K \ge 0$) vs. $d_W^{\Lambda, -h}$
(when $K < 0$) entering `RoughLambdaCurv`. -/
def perturbedWassersteinLambdaSigned (K Λ h : ℝ) (ν₀ ν₁ : Measure X) : ℝ :=
  if 0 ≤ K then perturbedWassersteinLambdaPlus Λ h ν₀ ν₁
  else perturbedWassersteinLambdaMinus Λ h ν₀ ν₁

@[simp]
theorem perturbedWassersteinEDistLambdaPlus_one (h : ℝ) (ν₀ ν₁ : Measure X) :
    perturbedWassersteinEDistLambdaPlus 1 h ν₀ ν₁ = perturbedWassersteinEDistPlus h ν₀ ν₁ := by
  simp [perturbedWassersteinEDistLambdaPlus, perturbedWassersteinEDistPlus]

@[simp]
theorem perturbedWassersteinEDistLambdaMinus_one (h : ℝ) (ν₀ ν₁ : Measure X) :
    perturbedWassersteinEDistLambdaMinus 1 h ν₀ ν₁ = perturbedWassersteinEDistMinus h ν₀ ν₁ := by
  simp [perturbedWassersteinEDistLambdaMinus, perturbedWassersteinEDistMinus]

@[simp]
theorem perturbedWassersteinLambdaPlus_one (h : ℝ) (ν₀ ν₁ : Measure X) :
    perturbedWassersteinLambdaPlus 1 h ν₀ ν₁ = perturbedWassersteinPlus h ν₀ ν₁ := by
  simp [perturbedWassersteinLambdaPlus, perturbedWassersteinPlus]

@[simp]
theorem perturbedWassersteinLambdaMinus_one (h : ℝ) (ν₀ ν₁ : Measure X) :
    perturbedWassersteinLambdaMinus 1 h ν₀ ν₁ = perturbedWassersteinMinus h ν₀ ν₁ := by
  simp [perturbedWassersteinLambdaMinus, perturbedWassersteinMinus]

@[simp]
theorem perturbedWassersteinLambdaSigned_one (K h : ℝ) (ν₀ ν₁ : Measure X) :
    perturbedWassersteinLambdaSigned K 1 h ν₀ ν₁ = perturbedWassersteinSigned K h ν₀ ν₁ := by
  simp [perturbedWassersteinLambdaSigned, perturbedWassersteinSigned]

theorem perturbedWassersteinLambdaPlus_nonneg (Λ h : ℝ) (ν₀ ν₁ : Measure X) :
    0 ≤ perturbedWassersteinLambdaPlus Λ h ν₀ ν₁ :=
  ENNReal.toReal_nonneg

theorem perturbedWassersteinLambdaMinus_nonneg (Λ h : ℝ) (ν₀ ν₁ : Measure X) :
    0 ≤ perturbedWassersteinLambdaMinus Λ h ν₀ ν₁ :=
  ENNReal.toReal_nonneg

section ScalingAndMonotonicity

variable [BorelSpace X] [SecondCountableTopology X]

private theorem measurable_lambdaCostPlus (Λ h : ℝ) :
    Measurable fun p : X × X ↦ ENNReal.ofReal (max (Λ⁻¹ * dist p.1 p.2 - h) 0) :=
  (((continuous_const.mul (continuous_fst.dist continuous_snd)).sub continuous_const).max
    continuous_const).measurable.ennreal_ofReal

private theorem measurable_lambdaCostMinus (Λ h : ℝ) :
    Measurable fun p : X × X ↦ ENNReal.ofReal (max (Λ * dist p.1 p.2 + h) 0) :=
  (((continuous_const.mul (continuous_fst.dist continuous_snd)).add continuous_const).max
    continuous_const).measurable.ennreal_ofReal

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem lintegral_ofReal_sq_half_eq_eLpNorm {g : X × X → ℝ}
    (hg₀ : ∀ p, 0 ≤ g p) (hgm : Measurable fun p ↦ ENNReal.ofReal (g p))
    (q : Measure (X × X)) :
    (∫⁻ p, ENNReal.ofReal (g p ^ 2) ∂q) ^ (1 / 2 : ℝ) =
      eLpNorm (fun p ↦ ENNReal.ofReal (g p)) 2 q := by
  rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hgm.aemeasurable]
  simp only [ENNReal.toReal_ofNat]
  congr 2
  ext p
  rw [← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg (hg₀ p) zero_le_two]

theorem perturbedWassersteinEDistLambdaPlus_eq_iInf_eLpNorm (Λ h : ℝ) (ν₀ ν₁ : Measure X) :
    perturbedWassersteinEDistLambdaPlus Λ h ν₀ ν₁ =
      ⨅ (q : Measure (X × X)) (_ : TauCeti.IsCoupling q ν₀ ν₁),
        eLpNorm (fun p ↦ ENNReal.ofReal (max (Λ⁻¹ * dist p.1 p.2 - h) 0)) 2 q := by
  unfold perturbedWassersteinEDistLambdaPlus
  refine iInf_congr fun q ↦ iInf_congr fun _ ↦ ?_
  exact lintegral_ofReal_sq_half_eq_eLpNorm
    (fun _ ↦ le_max_right _ _) (measurable_lambdaCostPlus Λ h) q

theorem perturbedWassersteinEDistLambdaMinus_eq_iInf_eLpNorm (Λ h : ℝ) (ν₀ ν₁ : Measure X) :
    perturbedWassersteinEDistLambdaMinus Λ h ν₀ ν₁ =
      ⨅ (q : Measure (X × X)) (_ : TauCeti.IsCoupling q ν₀ ν₁),
        eLpNorm (fun p ↦ ENNReal.ofReal (max (Λ * dist p.1 p.2 + h) 0)) 2 q := by
  unfold perturbedWassersteinEDistLambdaMinus
  refine iInf_congr fun q ↦ iInf_congr fun _ ↦ ?_
  exact lintegral_ofReal_sq_half_eq_eLpNorm
    (fun _ ↦ le_max_right _ _) (measurable_lambdaCostMinus Λ h) q

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem eLpNorm_const_mul_ofReal {c : ℝ} (hc : 0 ≤ c) (g : X × X → ℝ)
    (_hg₀ : ∀ p, 0 ≤ g p) (hgm : Measurable fun p ↦ ENNReal.ofReal (g p))
    (q : Measure (X × X)) :
    eLpNorm (fun p ↦ ENNReal.ofReal (c * g p)) 2 q =
      ENNReal.ofReal c * eLpNorm (fun p ↦ ENNReal.ofReal (g p)) 2 q := by
  have hcm : Measurable fun p ↦ ENNReal.ofReal (c * g p) := by
    simp_rw [ENNReal.ofReal_mul hc]
    exact measurable_const.mul hgm
  rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hcm.aemeasurable,
    TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hgm.aemeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hfn : (fun p ↦ ENNReal.ofReal (c * g p) ^ (2 : ℝ)) =
      fun p ↦ ENNReal.ofReal c ^ (2 : ℝ) * ENNReal.ofReal (g p) ^ (2 : ℝ) := by
    ext p
    rw [ENNReal.ofReal_mul hc, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  rw [hfn, lintegral_const_mul _ (hgm.pow_const _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- **Exact Scaling Identity (`ENNReal`, Theorem 7(1))**:
for `0 < Λ`, `Λ * d_W^{Λ, +h}(ν₀, ν₁) = d_W^{1, +(Λ * h)}(ν₀, ν₁)`. -/
theorem mul_perturbedWassersteinEDistLambdaPlus_eq {Λ : ℝ} (hΛ : 0 < Λ) (h : ℝ)
    (ν₀ ν₁ : Measure X) :
    ENNReal.ofReal Λ * perturbedWassersteinEDistLambdaPlus Λ h ν₀ ν₁ =
      perturbedWassersteinEDistPlus (Λ * h) ν₀ ν₁ := by
  rw [perturbedWassersteinEDistLambdaPlus_eq_iInf_eLpNorm,
    perturbedWassersteinEDistPlus_eq_iInf_eLpNorm]
  have hΛ0 : ENNReal.ofReal Λ ≠ 0 := (ENNReal.ofReal_pos.mpr hΛ).ne'
  have hΛtop : ENNReal.ofReal Λ ≠ ∞ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_iInf_of_ne hΛ0 hΛtop]
  refine iInf_congr fun q ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hΛ0 hΛtop]
  refine iInf_congr fun _ ↦ ?_
  have hscale :
      (fun p : X × X ↦ ENNReal.ofReal (max (dist p.1 p.2 - Λ * h) 0)) =
        fun p : X × X ↦ ENNReal.ofReal (Λ * max (Λ⁻¹ * dist p.1 p.2 - h) 0) := by
    ext p
    rw [lambda_mul_max_inv_sub hΛ]
  rw [hscale]
  exact (eLpNorm_const_mul_ofReal hΛ.le _ (fun _ ↦ le_max_right _ _)
    (measurable_lambdaCostPlus Λ h) q).symm

/-- **Exact Scaling Identity (`ENNReal` for `d_W^{Λ, -h}`)**:
for `0 < Λ`, `d_W^{Λ, -h}(ν₀, ν₁) = Λ * d_W^{1, -(Λ⁻¹ * h)}(ν₀, ν₁)`. -/
theorem perturbedWassersteinEDistLambdaMinus_eq_mul {Λ : ℝ} (hΛ : 0 < Λ) (h : ℝ)
    (ν₀ ν₁ : Measure X) :
    ENNReal.ofReal Λ⁻¹ * perturbedWassersteinEDistLambdaMinus Λ h ν₀ ν₁ =
      perturbedWassersteinEDistMinus (Λ⁻¹ * h) ν₀ ν₁ := by
  rw [perturbedWassersteinEDistLambdaMinus_eq_iInf_eLpNorm,
    perturbedWassersteinEDistMinus_eq_iInf_eLpNorm]
  have hΛi : 0 < Λ⁻¹ := inv_pos.mpr hΛ
  have h0 : ENNReal.ofReal Λ⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr hΛi).ne'
  have htop : ENNReal.ofReal Λ⁻¹ ≠ ∞ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_iInf_of_ne h0 htop]
  refine iInf_congr fun q ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h0 htop]
  refine iInf_congr fun _ ↦ ?_
  have hscale :
      (fun p : X × X ↦ ENNReal.ofReal (max (dist p.1 p.2 + Λ⁻¹ * h) 0)) =
        fun p : X × X ↦ ENNReal.ofReal (Λ⁻¹ * max (Λ * dist p.1 p.2 + h) 0) := by
    ext p
    rw [lambda_inv_mul_max_mul_add hΛ]
  rw [hscale]
  exact (eLpNorm_const_mul_ofReal hΛi.le _ (fun _ ↦ le_max_right _ _)
    (measurable_lambdaCostMinus Λ h) q).symm

theorem perturbedWassersteinEDistLambdaPlus_ne_top {Λ h : ℝ} (hΛ : 0 < Λ) (hh : 0 ≤ h)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    perturbedWassersteinEDistLambdaPlus Λ h
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ∞ := by
  have h1 : ENNReal.ofReal Λ * perturbedWassersteinEDistLambdaPlus Λ h
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ∞ := by
    rw [mul_perturbedWassersteinEDistLambdaPlus_eq hΛ h]
    exact perturbedWassersteinEDistPlus_ne_top (mul_nonneg hΛ.le hh) μ₀ μ₁
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hΛ).ne'] at h1
  exact h1 rfl

theorem perturbedWassersteinEDistLambdaMinus_ne_top {Λ h : ℝ} (hΛ : 0 < Λ) (hh : 0 ≤ h)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    perturbedWassersteinEDistLambdaMinus Λ h
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ∞ := by
  have h1 : ENNReal.ofReal Λ⁻¹ * perturbedWassersteinEDistLambdaMinus Λ h
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ∞ := by
    rw [perturbedWassersteinEDistLambdaMinus_eq_mul hΛ h]
    exact perturbedWassersteinEDistMinus_ne_top (mul_nonneg (inv_nonneg.mpr hΛ.le) hh) μ₀ μ₁
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hΛ)).ne'] at h1
  exact h1 rfl

/-- **Exact Scaling Identity (`ℝ`, Theorem 7(1))**:
for `0 < Λ`, `Λ * d_W^{Λ, +h}(ν₀, ν₁) = d_W^{1, +(Λ h)}(ν₀, ν₁)`. -/
theorem mul_perturbedWassersteinLambdaPlus_eq {Λ : ℝ} (hΛ : 0 < Λ) (h : ℝ)
    (ν₀ ν₁ : Measure X) :
    Λ * perturbedWassersteinLambdaPlus Λ h ν₀ ν₁ =
      perturbedWassersteinPlus (Λ * h) ν₀ ν₁ := by
  rw [perturbedWassersteinLambdaPlus, perturbedWassersteinPlus,
    ← mul_perturbedWassersteinEDistLambdaPlus_eq hΛ h,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hΛ.le]

/-- **Exact Scaling Identity (`ℝ` for `d_W^{Λ, -h}`)**:
for `0 < Λ`, `d_W^{Λ, -h}(ν₀, ν₁) = Λ * d_W^{1, -(Λ⁻¹ * h)}(ν₀, ν₁)`. -/
theorem perturbedWassersteinLambdaMinus_eq_mul {Λ : ℝ} (hΛ : 0 < Λ) (h : ℝ)
    (ν₀ ν₁ : Measure X) :
    perturbedWassersteinLambdaMinus Λ h ν₀ ν₁ =
      Λ * perturbedWassersteinMinus (Λ⁻¹ * h) ν₀ ν₁ := by
  have h1 : Λ⁻¹ * perturbedWassersteinLambdaMinus Λ h ν₀ ν₁ =
      perturbedWassersteinMinus (Λ⁻¹ * h) ν₀ ν₁ := by
    rw [perturbedWassersteinLambdaMinus, perturbedWassersteinMinus,
      ← perturbedWassersteinEDistLambdaMinus_eq_mul hΛ h,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hΛ.le)]
  calc perturbedWassersteinLambdaMinus Λ h ν₀ ν₁
      = Λ * (Λ⁻¹ * perturbedWassersteinLambdaMinus Λ h ν₀ ν₁) := by
        rw [← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul]
    _ = Λ * perturbedWassersteinMinus (Λ⁻¹ * h) ν₀ ν₁ := by rw [h1]

/-- Monotonicity of `d_W^{Λ, +h}`: increasing `Λ` or `h` decreases `d_W^{Λ, +h}`. -/
theorem perturbedWassersteinLambdaPlus_anti {Λ₁ Λ₂ h₁ h₂ : ℝ}
    (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ ≤ Λ₂) (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    perturbedWassersteinLambdaPlus Λ₂ h₂
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ≤
      perturbedWassersteinLambdaPlus Λ₁ h₁
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) := by
  refine ENNReal.toReal_mono (perturbedWassersteinEDistLambdaPlus_ne_top hΛ₁ hh₁ μ₀ μ₁) ?_
  rw [perturbedWassersteinEDistLambdaPlus_eq_iInf_eLpNorm,
    perturbedWassersteinEDistLambdaPlus_eq_iInf_eLpNorm]
  refine iInf₂_mono fun q _ ↦ eLpNorm_mono_eNorm
    (measurable_lambdaCostPlus Λ₂ h₂).aestronglyMeasurable fun p ↦ ?_
  simp only [eNorm_eq_self]
  exact ENNReal.ofReal_le_ofReal (lambda_max_inv_sub_anti hΛ₁ hΛ hh dist_nonneg)

/-- Monotonicity of `d_W^{Λ, -h}`: increasing `Λ` or `h` increases `d_W^{Λ, -h}`. -/
theorem perturbedWassersteinLambdaMinus_mono {Λ₁ Λ₂ h₁ h₂ : ℝ}
    (hΛ₂ : 0 < Λ₂) (hΛ : Λ₁ ≤ Λ₂) (hh₂ : 0 ≤ h₂) (hh : h₁ ≤ h₂)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    perturbedWassersteinLambdaMinus Λ₁ h₁
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ≤
      perturbedWassersteinLambdaMinus Λ₂ h₂
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) := by
  refine ENNReal.toReal_mono (perturbedWassersteinEDistLambdaMinus_ne_top hΛ₂ hh₂ μ₀ μ₁) ?_
  rw [perturbedWassersteinEDistLambdaMinus_eq_iInf_eLpNorm,
    perturbedWassersteinEDistLambdaMinus_eq_iInf_eLpNorm]
  refine iInf₂_mono fun q _ ↦ eLpNorm_mono_eNorm
    (measurable_lambdaCostMinus Λ₁ h₁).aestronglyMeasurable fun p ↦ ?_
  simp only [eNorm_eq_self]
  exact ENNReal.ofReal_le_ofReal (lambda_max_mul_add_mono hΛ hh dist_nonneg)

end ScalingAndMonotonicity

end LambdaPerturbedWasserstein

/-! ### 3. Rough Boltzmann Curvature `RoughLambdaCurv` & `RoughLambdaCurvP2` (`Def. 2`) -/

section RoughLambdaCurvDef

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **Multiplicative-additive rough Boltzmann curvature**
$(\Lambda, h)\text{-}\mathrm{Curv}(M, d, m) \ge K$ on $\mathcal{P}_\infty(M)$
(`def:lambda-h-curv`, `PositiveRoughRicciPolytopes-2026.tex` L430–437). -/
def RoughLambdaCurv (M : TauCeti.MetricMeasureSpace X) (Λ h K : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) ≠ ⊤ →
    TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ⊤ →
    ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ η : TauCeti.WassersteinSpace 2 X,
        ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
        Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
        IsLambdaRoughIntermediate Λ h μ₀ μ₁ t η ∧
        TauCeti.boltzmannEntropy M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
          ((1 - t : ℝ) : EReal) *
            TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) +
          ((t : ℝ) : EReal) *
            TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) -
          ((K / 2 * t * (1 - t) *
            (perturbedWassersteinLambdaSigned K Λ h
              ((μ₀ : ProbabilityMeasure X) : Measure X)
              ((μ₁ : ProbabilityMeasure X) : Measure X)) ^ 2 : ℝ) : EReal)

/-- **Multiplicative-additive rough Boltzmann curvature on $\mathcal{P}_2^{\mathrm{ac}}(M)$**
(`def:lambda-h-curv`, without bounded-support restrictions). -/
def RoughLambdaCurvP2 (M : TauCeti.MetricMeasureSpace X) (Λ h K : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) ≠ ⊤ →
    TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ⊤ →
    ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ η : TauCeti.WassersteinSpace 2 X,
        ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
        IsLambdaRoughIntermediate Λ h μ₀ μ₁ t η ∧
        TauCeti.boltzmannEntropy M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
          ((1 - t : ℝ) : EReal) *
            TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) +
          ((t : ℝ) : EReal) *
            TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) -
          ((K / 2 * t * (1 - t) *
            (perturbedWassersteinLambdaSigned K Λ h
              ((μ₀ : ProbabilityMeasure X) : Measure X)
              ((μ₁ : ProbabilityMeasure X) : Measure X)) ^ 2 : ℝ) : EReal)

/-- At $\Lambda = 1$, `RoughLambdaCurv M 1 h K ↔ RoughCurv M h K`. -/
theorem roughLambdaCurv_one_iff_roughCurv (M : TauCeti.MetricMeasureSpace X) (h K : ℝ) :
    RoughLambdaCurv M 1 h K ↔ RoughCurv M h K := by
  simp only [RoughLambdaCurv, RoughCurv, isLambdaRoughIntermediate_one_iff,
    perturbedWassersteinLambdaSigned_one]

/-- At $\Lambda = 1$, `RoughLambdaCurvP2 M 1 h K ↔ RoughCurvP2 M h K`. -/
theorem roughLambdaCurvP2_one_iff_roughCurvP2 (M : TauCeti.MetricMeasureSpace X) (h K : ℝ) :
    RoughLambdaCurvP2 M 1 h K ↔ RoughCurvP2 M h K := by
  simp only [RoughLambdaCurvP2, RoughCurvP2, isLambdaRoughIntermediate_one_iff,
    perturbedWassersteinLambdaSigned_one]

/-- On any space with bounded reference support, `RoughLambdaCurvP2` and `RoughLambdaCurv`
coincide. -/
theorem roughLambdaCurvP2_iff_roughLambdaCurv_of_isBounded (M : TauCeti.MetricMeasureSpace X)
    (hbdd : Bornology.IsBounded M.support) (Λ h K : ℝ) :
    RoughLambdaCurvP2 M Λ h K ↔ RoughLambdaCurv M Λ h K := by
  constructor
  · intro hP2 μ₀ μ₁ hac₀ hac₁ _ _ hE₀ hE₁ t ht
    obtain ⟨η, hacη, hmid, hent⟩ := hP2 hac₀ hac₁ hE₀ hE₁ t ht
    exact ⟨η, hacη, hbdd.subset (support_subset_of_absolutelyContinuous M hacη), hmid, hent⟩
  · intro hC μ₀ μ₁ hac₀ hac₁ hE₀ hE₁ t ht
    have hb₀ := hbdd.subset (support_subset_of_absolutelyContinuous M hac₀)
    have hb₁ := hbdd.subset (support_subset_of_absolutelyContinuous M hac₁)
    obtain ⟨η, hacη, _, hmid, hent⟩ := hC hac₀ hac₁ hb₀ hb₁ hE₀ hE₁ t ht
    exact ⟨η, hacη, hmid, hent⟩

private theorem isLambdaRoughIntermediate_mono {Y : Type*} [PseudoMetricSpace Y]
    {Λ₁ Λ₂ h₁ h₂ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hΛ : Λ₁ ≤ Λ₂) (hh : h₁ ≤ h₂)
    {y₀ y₁ yₜ : Y} (h : IsLambdaRoughIntermediate Λ₁ h₁ y₀ y₁ t yₜ) :
    IsLambdaRoughIntermediate Λ₂ h₂ y₀ y₁ t yₜ := by
  refine ⟨?_, ?_⟩
  · have hm : t * Λ₁ * dist y₀ y₁ ≤ t * Λ₂ * dist y₀ y₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ ht0) dist_nonneg
    linarith [h.1]
  · have hm : (1 - t) * Λ₁ * dist y₀ y₁ ≤ (1 - t) * Λ₂ * dist y₀ y₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ (sub_nonneg.mpr ht1)) dist_nonneg
    linarith [h.2]

omit [CompleteSpace X] in
private theorem neg_curv_penalty_mono_params {Λ₁ Λ₂ h₁ h₂ K t : ℝ}
    (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ ≤ Λ₂) (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂)
    (ht : t ∈ Icc (0 : ℝ) 1) (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    -(K / 2 * t * (1 - t) *
      (perturbedWassersteinLambdaSigned K Λ₁ h₁
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X)) ^ 2) ≤
      -(K / 2 * t * (1 - t) *
        (perturbedWassersteinLambdaSigned K Λ₂ h₂
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X)) ^ 2) := by
  have ht01 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hΛ₂ : 0 < Λ₂ := hΛ₁.trans_le hΛ
  have hh₂ : 0 ≤ h₂ := hh₁.trans hh
  unfold perturbedWassersteinLambdaSigned
  split_ifs with hK
  · have hd := perturbedWassersteinLambdaPlus_anti hΛ₁ hΛ hh₁ hh μ₀ μ₁
    have hsq : perturbedWassersteinLambdaPlus Λ₂ h₂
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 ≤
        perturbedWassersteinLambdaPlus Λ₁ h₁
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 :=
      pow_le_pow_left₀ (perturbedWassersteinLambdaPlus_nonneg _ _ _ _) hd 2
    have hfac : 0 ≤ K / 2 * t * (1 - t) := by
      have : K / 2 * t * (1 - t) = K / 2 * (t * (1 - t)) := by ring
      rw [this]
      exact mul_nonneg (div_nonneg hK zero_le_two) ht01
    nlinarith
  · have hKneg : K ≤ 0 := (not_le.mp hK).le
    have hd := perturbedWassersteinLambdaMinus_mono hΛ₂ hΛ hh₂ hh μ₀ μ₁
    have hsq : perturbedWassersteinLambdaMinus Λ₁ h₁
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 ≤
        perturbedWassersteinLambdaMinus Λ₂ h₂
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 :=
      pow_le_pow_left₀ (perturbedWassersteinLambdaMinus_nonneg _ _ _ _) hd 2
    have hfac : 0 ≤ -(K / 2 * t * (1 - t)) := by
      have : -(K / 2 * t * (1 - t)) = (-K / 2) * (t * (1 - t)) := by ring
      rw [this]
      exact mul_nonneg (div_nonneg (neg_nonneg.mpr hKneg) zero_le_two) ht01
    nlinarith

/-- **Monotonicity of `RoughLambdaCurv` in `(Λ, h)`** (`PositiveRoughRicciPolytopes-2026.tex`
L462): `0 < Λ₁ ≤ Λ₂` and `0 ≤ h₁ ≤ h₂` imply
`RoughLambdaCurv M Λ₁ h₁ K → RoughLambdaCurv M Λ₂ h₂ K`.
-/
theorem RoughLambdaCurv.mono {M : TauCeti.MetricMeasureSpace X} {Λ₁ Λ₂ h₁ h₂ K : ℝ}
    (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ ≤ Λ₂) (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂)
    (hC : RoughLambdaCurv M Λ₁ h₁ K) :
    RoughLambdaCurv M Λ₂ h₂ K := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ hE₀ hE₁ t ht
  obtain ⟨η, hacη, hbη, hmid, hent⟩ := hC hac₀ hac₁ hb₀ hb₁ hE₀ hE₁ t ht
  refine ⟨η, hacη, hbη, isLambdaRoughIntermediate_mono ht.1 ht.2 hΛ hh hmid, hent.trans ?_⟩
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine add_le_add le_rfl ?_
  rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  exact neg_curv_penalty_mono_params hΛ₁ hΛ hh₁ hh ht μ₀ μ₁

/-- **Monotonicity of `RoughLambdaCurvP2` in `(Λ, h)`**. -/
theorem RoughLambdaCurvP2.mono {M : TauCeti.MetricMeasureSpace X} {Λ₁ Λ₂ h₁ h₂ K : ℝ}
    (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ ≤ Λ₂) (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂)
    (hC : RoughLambdaCurvP2 M Λ₁ h₁ K) :
    RoughLambdaCurvP2 M Λ₂ h₂ K := by
  intro μ₀ μ₁ hac₀ hac₁ hE₀ hE₁ t ht
  obtain ⟨η, hacη, hmid, hent⟩ := hC hac₀ hac₁ hE₀ hE₁ t ht
  refine ⟨η, hacη, isLambdaRoughIntermediate_mono ht.1 ht.2 hΛ hh hmid, hent.trans ?_⟩
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine add_le_add le_rfl ?_
  rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  exact neg_curv_penalty_mono_params hΛ₁ hΛ hh₁ hh ht μ₀ μ₁

omit [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem neg_curv_penalty_mono_K {Λ h K₁ K₂ t : ℝ}
    (hK : K₁ ≤ K₂) (ht : t ∈ Icc (0 : ℝ) 1) (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    -(K₂ / 2 * t * (1 - t) *
      (perturbedWassersteinLambdaSigned K₂ Λ h
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X)) ^ 2) ≤
      -(K₁ / 2 * t * (1 - t) *
        (perturbedWassersteinLambdaSigned K₁ Λ h
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X)) ^ 2) := by
  have ht01 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  rcases le_or_gt 0 K₁ with hK₁ | hK₁
  · have hK₂ : 0 ≤ K₂ := hK₁.trans hK
    simp only [perturbedWassersteinLambdaSigned, ite_eq_left hK₁, ite_eq_left hK₂]
    have hsq : 0 ≤ perturbedWassersteinLambdaPlus Λ h
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 := sq_nonneg _
    have hmul : K₁ / 2 * (t * (1 - t)) * perturbedWassersteinLambdaPlus Λ h
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 ≤
        K₂ / 2 * (t * (1 - t)) * perturbedWassersteinLambdaPlus Λ h
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 := by
      gcongr
    linarith
  · rcases le_or_gt 0 K₂ with hK₂ | hK₂
    · simp only [perturbedWassersteinLambdaSigned, ite_eq_left hK₂,
        ite_eq_right (not_le.mpr hK₁)]
      have h1 : 0 ≤ K₂ / 2 * t * (1 - t) * perturbedWassersteinLambdaPlus Λ h
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 := by
        have : K₂ / 2 * t * (1 - t) = K₂ / 2 * (t * (1 - t)) := by ring
        rw [this]
        exact mul_nonneg (mul_nonneg (div_nonneg hK₂ zero_le_two) ht01) (sq_nonneg _)
      have h2 : K₁ / 2 * t * (1 - t) * perturbedWassersteinLambdaMinus Λ h
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 ≤ 0 := by
        have : K₁ / 2 * t * (1 - t) = K₁ / 2 * (t * (1 - t)) := by ring
        rw [this]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hK₁.le zero_le_two) ht01)
          (sq_nonneg _)
      linarith
    · simp only [perturbedWassersteinLambdaSigned, ite_eq_right (not_le.mpr hK₁),
        ite_eq_right (not_le.mpr hK₂)]
      have hsq : 0 ≤ perturbedWassersteinLambdaMinus Λ h
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 := sq_nonneg _
      have hmul : K₁ / 2 * (t * (1 - t)) * perturbedWassersteinLambdaMinus Λ h
            ((μ₀ : ProbabilityMeasure X) : Measure X)
            ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 ≤
          K₂ / 2 * (t * (1 - t)) * perturbedWassersteinLambdaMinus Λ h
            ((μ₀ : ProbabilityMeasure X) : Measure X)
            ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 := by
        gcongr
      linarith

/-- Monotonicity of `RoughLambdaCurv` in `K`: `K₁ ≤ K₂ → RoughLambdaCurv M Λ h K₂ →
RoughLambdaCurv M Λ h K₁`. -/
theorem RoughLambdaCurv.mono_K {M : TauCeti.MetricMeasureSpace X} {Λ h K₁ K₂ : ℝ}
    (hK : K₁ ≤ K₂) (hC : RoughLambdaCurv M Λ h K₂) :
    RoughLambdaCurv M Λ h K₁ := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ hE₀ hE₁ t ht
  obtain ⟨η, hacη, hbη, hmid, hent⟩ := hC hac₀ hac₁ hb₀ hb₁ hE₀ hE₁ t ht
  refine ⟨η, hacη, hbη, hmid, hent.trans ?_⟩
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine add_le_add le_rfl ?_
  rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  exact neg_curv_penalty_mono_K hK ht μ₀ μ₁

/-- Monotonicity of `RoughLambdaCurvP2` in `K`. -/
theorem RoughLambdaCurvP2.mono_K {M : TauCeti.MetricMeasureSpace X} {Λ h K₁ K₂ : ℝ}
    (hK : K₁ ≤ K₂) (hC : RoughLambdaCurvP2 M Λ h K₂) :
    RoughLambdaCurvP2 M Λ h K₁ := by
  intro μ₀ μ₁ hac₀ hac₁ hE₀ hE₁ t ht
  obtain ⟨η, hacη, hmid, hent⟩ := hC hac₀ hac₁ hE₀ hE₁ t ht
  refine ⟨η, hacη, hmid, hent.trans ?_⟩
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine add_le_add le_rfl ?_
  rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  exact neg_curv_penalty_mono_K hK ht μ₀ μ₁

/-- Monotonicity of `RoughLambdaCDGen` in `(Λ, h)` (`0 < Λ₁ ≤ Λ₂`, `0 ≤ h₁ ≤ h₂`, `1 ≤ N`). -/
theorem RoughLambdaCDGen.mono {M : TauCeti.MetricMeasureSpace X} {Λ₁ Λ₂ h₁ h₂ K N : ℝ}
    (hN : 1 ≤ N) (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ ≤ Λ₂) (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂)
    (hCD : RoughLambdaCDGen M Λ₁ h₁ K N) :
    RoughLambdaCDGen M Λ₂ h₂ K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq, fun t ht ↦ ?_⟩
  obtain ⟨η, hacη, hbη, hmid, hS⟩ := hall t ht
  refine ⟨η, hacη, hbη, isLambdaRoughIntermediate_mono ht.1 ht.2 hΛ hh hmid, fun N' hN' ↦ ?_⟩
  refine (hS N' hN').trans ?_
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hN1 : 1 ≤ N' := hN.trans hN'
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine lintegral_mono fun z ↦ add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_left ?_ _)
  · rcases le_or_gt 0 K with hK | hK
    · exact distortionTau_mono_theta hK hN1 ht'
        (thetaLambda_nonneg (hΛ₁.le.trans hΛ) (hh₁.trans hh) dist_nonneg)
        (thetaLambda_anti_lambda_h_of_nonneg hK hΛ₁ hΛ hh dist_nonneg)
    · exact distortionTau_anti_theta_of_nonpos hK.le hN1 ht'
        (thetaLambda_nonneg hΛ₁.le hh₁ dist_nonneg)
        (thetaLambda_mono_lambda_h_of_neg hK hΛ hh dist_nonneg)
  · rcases le_or_gt 0 K with hK | hK
    · exact distortionTau_mono_theta hK hN1 ht
        (thetaLambda_nonneg (hΛ₁.le.trans hΛ) (hh₁.trans hh) dist_nonneg)
        (thetaLambda_anti_lambda_h_of_nonneg hK hΛ₁ hΛ hh dist_nonneg)
    · exact distortionTau_anti_theta_of_nonpos hK.le hN1 ht
        (thetaLambda_nonneg hΛ₁.le hh₁ dist_nonneg)
        (thetaLambda_mono_lambda_h_of_neg hK hΛ hh dist_nonneg)

end RoughLambdaCurvDef

/-! ### 4. Lemma 4(1): Bi-Lipschitz Transfer of `RoughCurv`, `RoughCD`, and `RoughCDs` -/

section FiniteCurvTransfer

variable {X Y : Type*}
  [Nonempty X] [Fintype X] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [DiscreteMeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BoundedSpace X]
  [Nonempty Y] [Fintype Y] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [DiscreteMeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BoundedSpace Y]

omit [Nonempty X] [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [BoundedSpace X] [Nonempty Y] [MetricSpace Y] [BorelSpace Y] [CompleteSpace Y]
  [SecondCountableTopology Y] [BoundedSpace Y] in
private theorem boltzmannEntropy_map_equiv_eq (m_X : Measure X) (m_Y : Measure Y)
    [IsFiniteMeasure m_X] [IsFiniteMeasure m_Y]
    (hm_X : ∀ x : X, 0 < m_X {x}) (e : X ≃ Y) (he_mass : ∀ x : X, m_Y {e x} = m_X {x})
    (ν : Measure X) [IsProbabilityMeasure ν] :
    TauCeti.boltzmannEntropy m_Y (ν.map e) = TauCeti.boltzmannEntropy m_X ν := by
  have he : Measurable e := measurable_of_countable e
  have : IsProbabilityMeasure (ν.map e) :=
    ⟨by rw [Measure.map_apply he MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hm_Y : ∀ y : Y, 0 < m_Y {y} := fun y ↦ by
    rw [← e.apply_symm_apply y, he_mass]
    exact hm_X (e.symm y)
  rw [(finite_discrete_entropies m_Y (ν.map e) hm_Y).2.2.2,
    (finite_discrete_entropies m_X ν hm_X).2.2.2]
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpre : e ⁻¹' ({e x} : Set Y) = {x} := by
    ext z
    simp [e.injective.eq_iff]
  have hν_eq : (ν.map e) {e x} = ν {x} := by
    rw [Measure.map_apply he (measurableSet_singleton _), hpre]
  rw [hν_eq, he_mass x]

omit [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [BoundedSpace X] [Nonempty Y] [BorelSpace Y] [CompleteSpace Y]
  [SecondCountableTopology Y] [BoundedSpace Y] in
private theorem perturbedWassersteinLambdaPlus_bilip_le (e : X ≃ Y)
    {α β h : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hh : 0 ≤ h)
    (hup : ∀ x₁ x₂ : X, dist (e x₁) (e x₂) ≤ β * dist x₁ x₂)
    (ν₀ ν₁ : Measure X) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] :
    perturbedWassersteinLambdaPlus (β / α) (β * h) (ν₀.map e) (ν₁.map e) ≤
      α * perturbedWassersteinPlus h ν₀ ν₁ := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hΛ : 0 < β / α := div_pos hβ hα
  have he : Measurable e := measurable_of_countable e
  have hee : Measurable (Prod.map e e) := he.prodMap he
  have hcost_meas : Measurable fun p : Y × Y ↦
      ENNReal.ofReal (max ((β / α)⁻¹ * dist p.1 p.2 - β * h) 0) :=
    Measurable.of_discrete
  have hcost_X : Measurable fun p : X × X ↦
      ENNReal.ofReal (max (dist p.1 p.2 - h) 0) :=
    Measurable.of_discrete
  have hed : perturbedWassersteinEDistLambdaPlus (β / α) (β * h) (ν₀.map e) (ν₁.map e) ≤
      ENNReal.ofReal α * perturbedWassersteinEDistPlus h ν₀ ν₁ := by
    rw [perturbedWassersteinEDistLambdaPlus_eq_iInf_eLpNorm,
      perturbedWassersteinEDistPlus_eq_iInf_eLpNorm]
    have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
    have hαtop : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
    rw [ENNReal.mul_iInf_of_ne hα0 hαtop]
    refine le_iInf fun q ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hα0 hαtop]
    refine le_iInf fun hq ↦ ?_
    have hqY : TauCeti.IsCoupling (q.map (Prod.map e e)) (ν₀.map e) (ν₁.map e) := hq.map he he
    refine (iInf₂_le (q.map (Prod.map e e)) hqY).trans ?_
    rw [eLpNorm_map_measure hcost_meas.aestronglyMeasurable hee.aemeasurable,
      ← eLpNorm_const_mul_ofReal hα.le (fun p : X × X ↦ max (dist p.1 p.2 - h) 0)
        (fun _ ↦ le_max_right _ _) hcost_X q]
    refine eLpNorm_mono_eNorm (hcost_meas.comp hee).aestronglyMeasurable fun p ↦ ?_
    simp only [Function.comp_def, eNorm_eq_self]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_max_of_nonneg _ _ hα.le, mul_zero]
    exact max_le_max_right 0 (v7_lambda_theta_scale_le hα hαβ hh (hup p.1 p.2))
  have : IsProbabilityMeasure (ν₀.map e) :=
    ⟨by rw [Measure.map_apply he MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν₁.map e) :=
    ⟨by rw [Measure.map_apply he MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let x₀ : X := Classical.arbitrary X
  have hfin_X : perturbedWassersteinEDistPlus h ν₀ ν₁ ≠ ∞ := by
    let μ₀ : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk ν₀.toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ BoundedSpace.bounded_univ
        (.of_forall mem_univ))
    let μ₁ : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk ν₁.toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ BoundedSpace.bounded_univ
        (.of_forall mem_univ))
    simpa [μ₀, μ₁] using perturbedWassersteinEDistPlus_ne_top hh μ₀ μ₁
  have hrhs_fin : ENNReal.ofReal α * perturbedWassersteinEDistPlus h ν₀ ν₁ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_X
  rw [perturbedWassersteinLambdaPlus, perturbedWassersteinPlus]
  have hmono := ENNReal.toReal_mono hrhs_fin hed
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le] at hmono

/-- **Lemma 4(1) (`lem:bilipschitz-rough-cd-transfer`, `Curv` part)**:
if `e : X ≃ Y` is a weight-preserving bijection between finite metric-measure spaces with
`α d_X ≤ d_Y ∘ e ≤ β d_X` (`0 < α ≤ β`), then `RoughCurv M_X h K` (`0 ≤ h`, `0 ≤ K`)
transfers to `RoughLambdaCurv M_Y (β / α) (β * h) (K / α²)`. -/
theorem lem_bilipschitz_rough_curv_transfer
    (M_X : TauCeti.MetricMeasureSpace X) (M_Y : TauCeti.MetricMeasureSpace Y)
    (hm_X : ∀ x : X, 0 < M_X.reference {x})
    (e : X ≃ Y) (he_mass : ∀ x : X, M_Y.reference {e x} = M_X.reference {x})
    {α β h K : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hh : 0 ≤ h) (hK : 0 ≤ K)
    (hlow : ∀ x₁ x₂ : X, α * dist x₁ x₂ ≤ dist (e x₁) (e x₂))
    (hup : ∀ x₁ x₂ : X, dist (e x₁) (e x₂) ≤ β * dist x₁ x₂)
    (hCurv : RoughCurv M_X h K) :
    RoughLambdaCurv M_Y (β / α) (β * h) (K / α ^ 2) := by
  have : IsFiniteMeasure M_X.reference := ⟨M_X.finite_bounded _ BoundedSpace.bounded_univ⟩
  have : IsFiniteMeasure M_Y.reference := ⟨M_Y.finite_bounded _ BoundedSpace.bounded_univ⟩
  have hβ : 0 < β := hα.trans_le hαβ
  have hm_Y : ∀ y : Y, 0 < M_Y.reference {y} := fun y ↦ by
    rw [← e.apply_symm_apply y, he_mass]
    exact hm_X (e.symm y)
  have he : Measurable e := measurable_of_countable e
  have hes : Measurable e.symm := measurable_of_countable e.symm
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
  intro μ₀ μ₁ _ _ _ _ hE₀ hE₁ t ht
  set μ₀_X := mapFiniteWasserstein e.symm μ₀
  set μ₁_X := mapFiniteWasserstein e.symm μ₁
  have hmap_μ₀ : ((μ₀_X : ProbabilityMeasure X) : Measure X).map e =
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) := by
    rw [coe_mapFiniteWasserstein, Measure.map_map he hes, e.self_comp_symm, Measure.map_id]
  have hmap_μ₁ : ((μ₁_X : ProbabilityMeasure X) : Measure X).map e =
      ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
    rw [coe_mapFiniteWasserstein, Measure.map_map he hes, e.self_comp_symm, Measure.map_id]
  have hEnt₀ : TauCeti.boltzmannEntropy M_X.reference
      ((μ₀_X : ProbabilityMeasure X) : Measure X) =
      TauCeti.boltzmannEntropy M_Y.reference ((μ₀ : ProbabilityMeasure Y) : Measure Y) := by
    rw [← hmap_μ₀]
    exact (boltzmannEntropy_map_equiv_eq M_X.reference M_Y.reference hm_X e he_mass _).symm
  have hEnt₁ : TauCeti.boltzmannEntropy M_X.reference
      ((μ₁_X : ProbabilityMeasure X) : Measure X) =
      TauCeti.boltzmannEntropy M_Y.reference ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
    rw [← hmap_μ₁]
    exact (boltzmannEntropy_map_equiv_eq M_X.reference M_Y.reference hm_X e he_mass _).symm
  have hac₀_X := (finite_discrete_entropies M_X.reference
    ((μ₀_X : ProbabilityMeasure X) : Measure X) hm_X).1
  have hac₁_X := (finite_discrete_entropies M_X.reference
    ((μ₁_X : ProbabilityMeasure X) : Measure X) hm_X).1
  have hb₀_X : Bornology.IsBounded ((μ₀_X : ProbabilityMeasure X) : Measure X).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  have hb₁_X : Bornology.IsBounded ((μ₁_X : ProbabilityMeasure X) : Measure X).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  obtain ⟨η_X, -, -, hrough_X, hEnt_X⟩ :=
    hCurv hac₀_X hac₁_X hb₀_X hb₁_X (hEnt₀ ▸ hE₀) (hEnt₁ ▸ hE₁) t ht
  have hd01_inv : dist μ₀_X μ₁_X ≤ α⁻¹ * dist μ₀ μ₁ :=
    dist_mapFiniteWasserstein_le (inv_pos.mpr hα) hdist_inv μ₀ μ₁
  have hd_left : dist μ₀ (mapFiniteWasserstein e η_X) ≤ t * (β / α) * dist μ₀ μ₁ + β * h := by
    calc dist μ₀ (mapFiniteWasserstein e η_X)
        = dist (mapFiniteWasserstein e μ₀_X) (mapFiniteWasserstein e η_X) := by
          rw [hmap_left_inv μ₀]
      _ ≤ β * dist μ₀_X η_X := dist_mapFiniteWasserstein_le hβ hup _ _
      _ ≤ β * (t * (α⁻¹ * dist μ₀ μ₁) + h) :=
          mul_le_mul_of_nonneg_left
            (by linarith [hrough_X.1, mul_le_mul_of_nonneg_left hd01_inv ht.1]) hβ.le
      _ = t * (β / α) * dist μ₀ μ₁ + β * h := by ring
  have hd_right : dist (mapFiniteWasserstein e η_X) μ₁ ≤
      (1 - t) * (β / α) * dist μ₀ μ₁ + β * h := by
    calc dist (mapFiniteWasserstein e η_X) μ₁
        = dist (mapFiniteWasserstein e η_X) (mapFiniteWasserstein e μ₁_X) := by
          rw [hmap_left_inv μ₁]
      _ ≤ β * dist η_X μ₁_X := dist_mapFiniteWasserstein_le hβ hup _ _
      _ ≤ β * ((1 - t) * (α⁻¹ * dist μ₀ μ₁) + h) :=
          mul_le_mul_of_nonneg_left
            (by linarith [hrough_X.2,
              mul_le_mul_of_nonneg_left hd01_inv (sub_nonneg.mpr ht.2)]) hβ.le
      _ = (1 - t) * (β / α) * dist μ₀ μ₁ + β * h := by ring
  refine ⟨mapFiniteWasserstein e η_X, (finite_discrete_entropies M_Y.reference _ hm_Y).1,
    BoundedSpace.bounded_univ.subset (subset_univ _), ⟨hd_left, hd_right⟩, ?_⟩
  have hEnt_η : TauCeti.boltzmannEntropy M_Y.reference
      ((mapFiniteWasserstein e η_X : ProbabilityMeasure Y) : Measure Y) =
      TauCeti.boltzmannEntropy M_X.reference ((η_X : ProbabilityMeasure X) : Measure X) := by
    rw [coe_mapFiniteWasserstein]
    exact boltzmannEntropy_map_equiv_eq M_X.reference M_Y.reference hm_X e he_mass _
  rw [hEnt_η]
  refine hEnt_X.trans ?_
  rw [hEnt₀, hEnt₁, sub_eq_add_neg, sub_eq_add_neg]
  refine add_le_add le_rfl ?_
  rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  have hK' : 0 ≤ K / α ^ 2 := div_nonneg hK (sq_nonneg α)
  simp only [perturbedWassersteinLambdaSigned, ite_eq_left hK', perturbedWassersteinSigned,
    ite_eq_left hK]
  have hd_bilip := perturbedWassersteinLambdaPlus_bilip_le e hα hαβ hh hup
    ((μ₀_X : ProbabilityMeasure X) : Measure X) ((μ₁_X : ProbabilityMeasure X) : Measure X)
  rw [hmap_μ₀, hmap_μ₁] at hd_bilip
  have hsq : perturbedWassersteinLambdaPlus (β / α) (β * h)
      ((μ₀ : ProbabilityMeasure Y) : Measure Y)
      ((μ₁ : ProbabilityMeasure Y) : Measure Y) ^ 2 ≤
      (α * perturbedWassersteinPlus h
        ((μ₀_X : ProbabilityMeasure X) : Measure X)
        ((μ₁_X : ProbabilityMeasure X) : Measure X)) ^ 2 :=
    pow_le_pow_left₀ (perturbedWassersteinLambdaPlus_nonneg _ _ _ _) hd_bilip 2
  have ht01 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hfac : 0 ≤ (K / α ^ 2) / 2 * t * (1 - t) := by
    have : (K / α ^ 2) / 2 * t * (1 - t) = (K / α ^ 2) / 2 * (t * (1 - t)) := by ring
    rw [this]
    exact mul_nonneg (div_nonneg hK' zero_le_two) ht01
  have hmul := mul_le_mul_of_nonneg_left hsq hfac
  have heq : (K / α ^ 2) / 2 * t * (1 - t) *
      (α * perturbedWassersteinPlus h
        ((μ₀_X : ProbabilityMeasure X) : Measure X)
        ((μ₁_X : ProbabilityMeasure X) : Measure X)) ^ 2 =
      K / 2 * t * (1 - t) *
        perturbedWassersteinPlus h
          ((μ₀_X : ProbabilityMeasure X) : Measure X)
          ((μ₁_X : ProbabilityMeasure X) : Measure X) ^ 2 := by
    field_simp [hα.ne']
  linarith

/-- **Lemma 4(1) (`lem:bilipschitz-rough-cd-transfer`), bundled transfer** of weak `CD`, strong
`CD^s`, and `Curv` across weight-preserving bi-Lipschitz bijections on finite spaces (`0 ≤ K`). -/
theorem lem_bilipschitz_rough_cd_and_curv_transfer
    (M_X : TauCeti.MetricMeasureSpace X) (M_Y : TauCeti.MetricMeasureSpace Y)
    (hsupp : M_X.support = Set.univ)
    (e : X ≃ Y) (hmap : M_Y.reference = M_X.reference.map e)
    {α β h h_s K N : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hh : 0 ≤ h) (hh_s : 0 ≤ h_s) (hK : 0 ≤ K) (hN : 1 ≤ N)
    (hlow : ∀ x₁ x₂ : X, α * dist x₁ x₂ ≤ dist (e x₁) (e x₂))
    (hup : ∀ x₁ x₂ : X, dist (e x₁) (e x₂) ≤ β * dist x₁ x₂) :
    (RoughCD M_X h K N → RoughLambdaCDGen M_Y (β / α) (β * h) (K / α ^ 2) N) ∧
      (RoughCDs M_X h_s K N → RoughLambdaCDsGen M_Y (β / α) (β * h_s) (K / α ^ 2) N) ∧
      (RoughCurv M_X h K → RoughLambdaCurv M_Y (β / α) (β * h) (K / α ^ 2)) := by
  have : DiscreteTopology X := Finite.instDiscreteTopology
  have hm_X (x : X) : 0 < M_X.reference {x} :=
    (M_X.mem_support_iff x).mp (hsupp ▸ mem_univ x) {x} ((isOpen_discrete {x}).mem_nhds rfl)
  have he_mass (x : X) : M_Y.reference {e x} = M_X.reference {x} := by
    have hpre : e ⁻¹' ({e x} : Set Y) = {x} := by
      ext z
      simp [e.injective.eq_iff]
    rw [hmap, Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _), hpre]
  exact ⟨lem_bilipschitz_rough_cd_transfer_weak M_X M_Y hm_X e he_mass hα hαβ hh hK hN hlow hup,
    lem_bilipschitz_rough_cd_transfer_strong M_X M_Y hm_X e he_mass hα hαβ hh_s hK hN hlow hup,
    lem_bilipschitz_rough_curv_transfer M_X M_Y hm_X e he_mass hα hαβ hh hK hlow hup⟩

end FiniteCurvTransfer

/-! ### 5. Theorem 7(1)–(3): Ball Exhaustion, Talagrand, Concentration & Bobkov–Götze -/

section LambdaCurvConsequences

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

omit [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem wassersteinSpace_coe_mk' {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    ((TauCeti.WassersteinSpace.mk ν.toProbabilityMeasure hν : ProbabilityMeasure X) : Measure X) =
      ν :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (Measure.coe_toProbabilityMeasure ν)

/-- Reduction of `RoughLambdaCurvP2` (`0 < Λ`, `0 ≤ K`) to the rescaled entropy-convexity
inequality at `h' = Λ * h`, `K' = K / Λ²` (without using the intermediate-point metric bound). -/
private theorem roughLambdaCurvP2_entropy_convex {M : TauCeti.MetricMeasureSpace X}
    {Λ h K : ℝ} (hΛ : 0 < Λ) (hK : 0 ≤ K) (hCurv : RoughLambdaCurvP2 M Λ h K)
    {μ₀ μ₁ : TauCeti.WassersteinSpace 2 X}
    (hac₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference)
    (hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference)
    (hE₀ : TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) ≠ ⊤)
    (hE₁ : TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ⊤)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ η : TauCeti.WassersteinSpace 2 X,
      TauCeti.boltzmannEntropy M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
        ((1 - t : ℝ) : EReal) *
          TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) +
        ((t : ℝ) : EReal) *
          TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) -
        (((K / Λ ^ 2) / 2 * t * (1 - t) *
          (perturbedWassersteinPlus (Λ * h)
            ((μ₀ : ProbabilityMeasure X) : Measure X)
            ((μ₁ : ProbabilityMeasure X) : Measure X)) ^ 2 : ℝ) : EReal) := by
  obtain ⟨η, -, -, hent⟩ := hCurv hac₀ hac₁ hE₀ hE₁ t ht
  refine ⟨η, hent.trans_eq ?_⟩
  congr 2
  have hsign : perturbedWassersteinLambdaSigned K Λ h
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) =
      perturbedWassersteinLambdaPlus Λ h
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) := by
    rw [perturbedWassersteinLambdaSigned, ite_eq_left hK]
  rw [hsign]
  have hscale := mul_perturbedWassersteinLambdaPlus_eq hΛ h
    ((μ₀ : ProbabilityMeasure X) : Measure X) ((μ₁ : ProbabilityMeasure X) : Measure X)
  have hsq : K / Λ ^ 2 *
      perturbedWassersteinPlus (Λ * h)
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 =
      K * perturbedWassersteinLambdaPlus Λ h
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 :=
    lambda_curv_sq_scale_nonneg hK hΛ (perturbedWassersteinLambdaPlus_nonneg _ _ _ _) hscale
  calc K / 2 * t * (1 - t) *
        perturbedWassersteinLambdaPlus Λ h
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2
      = (K * perturbedWassersteinLambdaPlus Λ h
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2) * (t * (1 - t) / 2) := by ring
    _ = (K / Λ ^ 2 * perturbedWassersteinPlus (Λ * h)
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2) * (t * (1 - t) / 2) := by rw [← hsq]
    _ = (K / Λ ^ 2) / 2 * t * (1 - t) *
        perturbedWassersteinPlus (Λ * h)
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 := by ring

/-- **Unconditional `m ∈ P_2^{ac}` via Monotone Ball Exhaustion (Theorem 7(1))**:
every probability space `(M, d, m)` satisfying `RoughLambdaCurvP2 M Λ h K` with `1 ≤ Λ`, `0 ≤ h`,
and `0 < K` automatically has finite second moment `TauCeti.HasFiniteMoment 2 M.reference`
(without compactness or a priori moment hypotheses). -/
theorem hasFiniteMoment_two_reference_of_roughLambdaCurvP2
    (M : TauCeti.MetricMeasureSpace X) [IsProbabilityMeasure M.reference]
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hCurv : RoughLambdaCurvP2 M Λ h K) :
    TauCeti.HasFiniteMoment 2 M.reference := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  set K' : ℝ := K / Λ ^ 2 with hK'_def
  have hK' : 0 < K' := div_pos hK (sq_pos_of_pos hΛ0)
  have hh' : 0 ≤ Λ * h := mul_nonneg hΛ0.le hh
  set m := M.reference with hm_def
  -- Pick `x₀ ∈ M.support`.
  have hsupp_ne : M.support.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : m Set.univ = 0 := by
      rw [← M.measure_compl_support, hne, Set.compl_empty]
    exact absurd h0 (by simp)
  obtain ⟨x₀, hx₀⟩ := hsupp_ne
  have hball_pos (n : ℕ) (hn : 1 ≤ n) : m (Metric.ball x₀ (n : ℝ)) ≠ 0 := by
    have h1 : 0 < m (Metric.ball x₀ 1) :=
      (M.mem_support_iff x₀).mp hx₀ _ (Metric.ball_mem_nhds x₀ one_pos)
    have hsub : Metric.ball x₀ 1 ⊆ Metric.ball x₀ (n : ℝ) :=
      Metric.ball_subset_ball (by exact_mod_cast hn)
    exact (lt_of_lt_of_le h1 (measure_mono hsub)).ne'
  have hm1_pos : 0 < (m (Metric.ball x₀ 1)).toReal :=
    ENNReal.toReal_pos (by simpa using hball_pos 1 le_rfl) (measure_ne_top m _)
  -- Conditional laws `μ_n = m[|ball x₀ n]` for `n ≥ 1`.
  have hcond_prob (n : ℕ) (hn : 1 ≤ n) : IsProbabilityMeasure (m[|Metric.ball x₀ n]) :=
    cond_isProbabilityMeasure (hball_pos n hn)
  let mkBall (n : ℕ) (hn : 1 ≤ n) : TauCeti.WassersteinSpace 2 X :=
    haveI := hcond_prob n hn
    TauCeti.WassersteinSpace.mk (m[|Metric.ball x₀ n]).toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ Metric.isBounded_ball
        (ae_cond_mem measurableSet_ball))
  have hmkBall (n : ℕ) (hn : 1 ≤ n) :
      ((mkBall n hn : ProbabilityMeasure X) : Measure X) = m[|Metric.ball x₀ n] := by
    have := hcond_prob n hn
    exact wassersteinSpace_coe_mk' _
  set L : ℝ := -Real.log (m (Metric.ball x₀ 1)).toReal with hL_def
  have hL0 : 0 ≤ L := by
    rw [hL_def, neg_nonneg]
    refine Real.log_nonpos (by positivity) ?_
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hEnt_le (n : ℕ) (hn : 1 ≤ n) :
      TauCeti.boltzmannEntropy m ((mkBall n hn : ProbabilityMeasure X) : Measure X) ≤
        (L : EReal) := by
    have := hcond_prob n hn
    rw [hmkBall n hn, boltzmannEntropy_cond m measurableSet_ball (hball_pos n hn),
      EReal.coe_le_coe_iff, hL_def, neg_le_neg_iff]
    refine Real.log_le_log hm1_pos ?_
    exact ENNReal.toReal_mono (measure_ne_top m _)
      (measure_mono (Metric.ball_subset_ball (by exact_mod_cast hn)))
  have hEnt_ne_top (n : ℕ) (hn : 1 ≤ n) :
      TauCeti.boltzmannEntropy m ((mkBall n hn : ProbabilityMeasure X) : Measure X) ≠ ⊤ := by
    have := hcond_prob n hn
    rw [hmkBall n hn, boltzmannEntropy_cond m measurableSet_ball (hball_pos n hn)]
    exact EReal.coe_ne_top _
  -- Uniform bound on `W₂(δ_{x₀}, μ_n)` for all `n ≥ 1`.
  set C : ℝ := 1 + Real.sqrt (8 * L / K') + Λ * h with hC_def
  have hC0 : 0 ≤ C := by positivity
  have hW_ball (n : ℕ) (hn : 1 ≤ n) :
      dist (mkBall 1 le_rfl) (mkBall n hn) ≤ Real.sqrt (8 * L / K') + Λ * h := by
    have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨η, hent⟩ := roughLambdaCurvP2_entropy_convex hΛ0 hK.le hCurv
      (by rw [hmkBall 1 le_rfl]; exact cond_absolutelyContinuous)
      (by rw [hmkBall n hn]; exact cond_absolutelyContinuous)
      (hEnt_ne_top 1 le_rfl) (hEnt_ne_top n hn) ht
    have := hcond_prob 1 le_rfl
    have := hcond_prob n hn
    have hη0 := boltzmannEntropy_nonneg_of_isProbabilityMeasure m
      ((η : ProbabilityMeasure X) : Measure X)
    set d := perturbedWassersteinPlus (Λ * h)
      ((mkBall 1 le_rfl : ProbabilityMeasure X) : Measure X)
      ((mkBall n hn : ProbabilityMeasure X) : Measure X)
    have hE1 : TauCeti.boltzmannEntropy m ((mkBall 1 le_rfl : ProbabilityMeasure X) : Measure X) =
        (L : EReal) := by
      rw [hmkBall 1 le_rfl, boltzmannEntropy_cond m measurableSet_ball (hball_pos 1 le_rfl)]
      simp [hL_def]
    have hEn := hEnt_le n hn
    have hEbot_n : TauCeti.boltzmannEntropy m
        ((mkBall n hn : ProbabilityMeasure X) : Measure X) ≠ ⊥ :=
      TauCeti.boltzmannEntropy_ne_bot
    set En := (TauCeti.boltzmannEntropy m
      ((mkBall n hn : ProbabilityMeasure X) : Measure X)).toReal
    have hEn_eq : TauCeti.boltzmannEntropy m
        ((mkBall n hn : ProbabilityMeasure X) : Measure X) = (En : EReal) :=
      (EReal.coe_toReal (hEnt_ne_top n hn) hEbot_n).symm
    have hEn_le : En ≤ L := by rwa [hEn_eq, EReal.coe_le_coe_iff] at hEn
    rw [hE1, hEn_eq] at hent
    have hcast : ((1 - (1 / 2 : ℝ) : ℝ) : EReal) * (L : EReal) +
        ((1 / 2 : ℝ) : EReal) * (En : EReal) -
        ((K' / 2 * (1 / 2) * (1 - 1 / 2) * d ^ 2 : ℝ) : EReal) =
        (((1 - 1 / 2) * L + 1 / 2 * En - K' / 2 * (1 / 2) * (1 - 1 / 2) * d ^ 2 : ℝ) : EReal) := by
      norm_cast
    have h0 : (0 : ℝ) ≤ (1 - 1 / 2) * L + 1 / 2 * En -
        K' / 2 * (1 / 2) * (1 - 1 / 2) * d ^ 2 :=
      EReal.coe_nonneg.mp (hη0.trans (hent.trans_eq hcast))
    have hd_sq : d ^ 2 ≤ 8 * L / K' := by
      rw [le_div_iff₀ hK']
      nlinarith
    have hd_le : d ≤ Real.sqrt (8 * L / K') := by
      dsimp only [d]
      rw [← Real.sqrt_sq (perturbedWassersteinPlus_nonneg _ _ _)]
      exact Real.sqrt_le_sqrt hd_sq
    exact (le_perturbedWassersteinPlus_add hh' (mkBall 1 le_rfl) (mkBall n hn)).trans
      (add_le_add hd_le le_rfl)
  -- Translate to `W₂(δ_{x₀}, μ_n) ≤ C`.
  let δ₀ : TauCeti.WassersteinSpace 2 X :=
    TauCeti.WassersteinSpace.mk (Measure.dirac x₀).toProbabilityMeasure
      (TauCeti.hasFiniteMoment_dirac 2 x₀)
  have hδ₀ : ((δ₀ : ProbabilityMeasure X) : Measure X) = Measure.dirac x₀ :=
    wassersteinSpace_coe_mk' _
  have hW₁ : dist δ₀ (mkBall 1 le_rfl) ≤ 1 := by
    have := hcond_prob 1 le_rfl
    have hed : TauCeti.wassersteinEDist 2 (Measure.dirac x₀) (m[|Metric.ball x₀ (1 : ℕ)]) ≤
        ENNReal.ofReal 1 := by
      rw [TauCeti.wassersteinEDist_dirac_left measurable_edist]
      calc eLpNorm (fun y ↦ edist x₀ y) 2 (m[|Metric.ball x₀ (1 : ℕ)])
          ≤ ENNReal.ofReal 1 •
              (m[|Metric.ball x₀ (1 : ℕ)]) Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ := by
            refine eLpNorm_le_of_ae_eNorm_bound (by fun_prop) ?_
            filter_upwards [ae_cond_mem measurableSet_ball] with y hy
            rw [eNorm_eq_self, edist_comm, edist_dist]
            have hy1 : dist y x₀ < (1 : ℝ) := by simpa using Metric.mem_ball.mp hy
            exact ENNReal.ofReal_le_ofReal hy1.le
        _ = ENNReal.ofReal 1 := by
            rw [@measure_univ _ _ _ (hcond_prob 1 le_rfl)]
            simp
    rw [TauCeti.WassersteinSpace.dist_def, hδ₀, hmkBall 1 le_rfl]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
      (ENNReal.toReal_ofReal zero_le_one)
  have hball_moment (n : ℕ) (hn : 1 ≤ n) :
      ∫⁻ x in Metric.ball x₀ (n : ℝ), edist x₀ x ^ (2 : ℝ) ∂m ≤ ENNReal.ofReal (C ^ 2) := by
    have := hcond_prob n hn
    have hWn : dist δ₀ (mkBall n hn) ≤ C :=
      (dist_triangle δ₀ (mkBall 1 le_rfl) (mkBall n hn)).trans (by linarith [hW_ball n hn])
    have hed : TauCeti.wassersteinEDist 2 (Measure.dirac x₀) (m[|Metric.ball x₀ (n : ℕ)]) ≤
        ENNReal.ofReal C := by
      rw [← hδ₀, ← hmkBall n hn, ← TauCeti.WassersteinSpace.edist_def, edist_le_ofReal hC0]
      exact hWn
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
      TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top (by fun_prop)] at hed
    simp only [ENNReal.toReal_ofNat] at hed
    have hsq := ENNReal.rpow_le_rpow hed zero_le_two
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hC0 zero_le_two, Real.rpow_two] at hsq
    have hcond_eq : m (Metric.ball x₀ (n : ℝ)) *
        ∫⁻ x, edist x₀ x ^ (2 : ℝ) ∂(m[|Metric.ball x₀ (n : ℕ)]) =
        ∫⁻ x in Metric.ball x₀ (n : ℝ), edist x₀ x ^ (2 : ℝ) ∂m := by
      rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (hball_pos n hn) (measure_ne_top m _), one_mul]
    rw [← hcond_eq]
    calc m (Metric.ball x₀ (n : ℝ)) *
          ∫⁻ x, edist x₀ x ^ (2 : ℝ) ∂(m[|Metric.ball x₀ (n : ℕ)])
        ≤ 1 * ENNReal.ofReal (C ^ 2) := mul_le_mul' prob_le_one hsq
      _ = ENNReal.ofReal (C ^ 2) := one_mul _
  -- Monotone convergence over `⋃ n ≥ 1, ball x₀ n = Set.univ`.
  have hU : (⋃ n : ℕ, Metric.ball x₀ ((n + 1 : ℕ) : ℝ)) = Set.univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_ball, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x x₀)
    exact ⟨n, lt_of_lt_of_le hn (by exact_mod_cast Nat.le_succ n)⟩
  have hmono : Monotone fun n : ℕ ↦
      (Metric.ball x₀ ((n + 1 : ℕ) : ℝ)).indicator (fun x ↦ edist x₀ x ^ (2 : ℝ)) := by
    intro i j hij x
    by_cases hx : x ∈ Metric.ball x₀ ((i + 1 : ℕ) : ℝ)
    · have hsub : Metric.ball x₀ ((i + 1 : ℕ) : ℝ) ⊆ Metric.ball x₀ ((j + 1 : ℕ) : ℝ) :=
        Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hij 1)
      dsimp only
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]
    · dsimp only
      rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hm_ed : Measurable fun x : X ↦ edist x₀ x ^ (2 : ℝ) := by fun_prop
  have hsup_eq : (fun x : X ↦ edist x₀ x ^ (2 : ℝ)) =
      fun x ↦ ⨆ n : ℕ,
        (Metric.ball x₀ ((n + 1 : ℕ) : ℝ)).indicator (fun x ↦ edist x₀ x ^ (2 : ℝ)) x := by
    ext x
    refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_self _ _ _)
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hU ▸ mem_univ x)
    exact le_iSup_of_le n (by rw [Set.indicator_of_mem hn])
  have htot : ∫⁻ x, edist x₀ x ^ (2 : ℝ) ∂m ≤ ENNReal.ofReal (C ^ 2) := by
    calc ∫⁻ x, edist x₀ x ^ (2 : ℝ) ∂m
        = ∫⁻ x, ⨆ n : ℕ, (Metric.ball x₀ ((n + 1 : ℕ) : ℝ)).indicator
            (fun x ↦ edist x₀ x ^ (2 : ℝ)) x ∂m := by
          conv_lhs => rw [hsup_eq]
      _ = ⨆ n : ℕ, ∫⁻ x, (Metric.ball x₀ ((n + 1 : ℕ) : ℝ)).indicator
            (fun x ↦ edist x₀ x ^ (2 : ℝ)) x ∂m :=
          lintegral_iSup (fun _ ↦ hm_ed.indicator measurableSet_ball) hmono
      _ = ⨆ n : ℕ, ∫⁻ x in Metric.ball x₀ ((n + 1 : ℕ) : ℝ), edist x₀ x ^ (2 : ℝ) ∂m := by
          simp_rw [lintegral_indicator measurableSet_ball]
      _ ≤ ENNReal.ofReal (C ^ 2) :=
          iSup_le fun n ↦ hball_moment (n + 1) (Nat.le_add_left 1 n)
  refine TauCeti.hasFiniteMoment_def.mpr ⟨x₀, ?_⟩
  change eLpNorm (fun y ↦ edist x₀ y) 2 m < ∞
  rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top (by fun_prop)]
  simp only [ENNReal.toReal_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (htot.trans_lt ENNReal.ofReal_lt_top).ne

/-- **Theorem 7(1) (`thm_lambda_rough_talagrand`), `EReal` form on `WassersteinSpace 2 X`**:
under `RoughLambdaCurvP2 M Λ h K` (`0 < Λ`, `0 ≤ K`) and `HasFiniteMoment 2 M.reference`,
`(K / 2) * (d_W^{Λ, +h}(ν, m))² ≤ Ent(ν | m)`. -/
theorem lambda_rough_talagrand_ereal_p2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hm2 : TauCeti.HasFiniteMoment 2 M.reference)
    {Λ h K : ℝ} (hΛ : 0 < Λ) (hK : 0 ≤ K) (hCurv : RoughLambdaCurvP2 M Λ h K)
    (ν : TauCeti.WassersteinSpace 2 X)
    (hac : ((ν : ProbabilityMeasure X) : Measure X) ≪ M.reference) :
    ((K / 2 * perturbedWassersteinLambdaPlus Λ h ((ν : ProbabilityMeasure X) : Measure X)
        M.reference ^ 2 : ℝ) : EReal) ≤
      TauCeti.boltzmannEntropy M.reference ((ν : ProbabilityMeasure X) : Measure X) := by
  set ν' := ((ν : ProbabilityMeasure X) : Measure X)
  by_cases hE : TauCeti.boltzmannEntropy M.reference ν' = ⊤
  · rw [hE]; exact le_top
  let μ₁ : TauCeti.WassersteinSpace 2 X :=
    TauCeti.WassersteinSpace.mk M.reference.toProbabilityMeasure hm2
  have hμ₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) = M.reference :=
    wassersteinSpace_coe_mk' _
  have hEbot : TauCeti.boltzmannEntropy M.reference ν' ≠ ⊥ := TauCeti.boltzmannEntropy_ne_bot
  set E := (TauCeti.boltzmannEntropy M.reference ν').toReal with hE_def
  have hEeq : TauCeti.boltzmannEntropy M.reference ν' = (E : EReal) :=
    (EReal.coe_toReal hE hEbot).symm
  have hE0 : 0 ≤ E := by
    have := boltzmannEntropy_nonneg_of_isProbabilityMeasure M.reference ν'
    rw [hEeq] at this
    exact EReal.coe_nonneg.mp this
  have hm0 : TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) =
      0 := by
    rw [hμ₁]; exact TauCeti.boltzmannEntropy_self _
  set d := perturbedWassersteinPlus (Λ * h) ν' M.reference with hd_def
  set dΛ := perturbedWassersteinLambdaPlus Λ h ν' M.reference with hdΛ_def
  have hscale : Λ * dΛ = d := mul_perturbedWassersteinLambdaPlus_eq hΛ h ν' M.reference
  have hK' : 0 ≤ K / Λ ^ 2 := div_nonneg hK (sq_nonneg Λ)
  have hsq_eq : K / Λ ^ 2 * d ^ 2 = K * dΛ ^ 2 :=
    lambda_curv_sq_scale_nonneg hK hΛ (perturbedWassersteinLambdaPlus_nonneg _ _ _ _) hscale
  have hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference := by rw [hμ₁]
  have hkey : ∀ t : ℝ, 0 < t → t < 1 → t * (K / 2 * dΛ ^ 2) ≤ E := by
    intro t ht0 ht1
    obtain ⟨η, hent⟩ := roughLambdaCurvP2_entropy_convex hΛ hK hCurv hac hac₁ hE
      (by rw [hm0]; exact EReal.zero_ne_top) ⟨ht0.le, ht1.le⟩
    rw [hm0, hEeq, hμ₁, mul_zero, add_zero] at hent
    have hη0 := boltzmannEntropy_nonneg_of_isProbabilityMeasure M.reference
      ((η : ProbabilityMeasure X) : Measure X)
    have hcast : ((1 - t : ℝ) : EReal) * (E : EReal) -
        ((K / Λ ^ 2 / 2 * t * (1 - t) * d ^ 2 : ℝ) : EReal) =
        (((1 - t) * E - K / Λ ^ 2 / 2 * t * (1 - t) * d ^ 2 : ℝ) : EReal) := by
      norm_cast
    have h0 : (0 : EReal) ≤
        (((1 - t) * E - K / Λ ^ 2 / 2 * t * (1 - t) * d ^ 2 : ℝ) : EReal) :=
      hη0.trans (hent.trans_eq hcast)
    have h1 : 0 ≤ (1 - t) * E - K / Λ ^ 2 / 2 * t * (1 - t) * d ^ 2 := EReal.coe_nonneg.mp h0
    have h2 : 0 ≤ (1 - t) * (E - t * (K / 2 * dΛ ^ 2)) := by
      have : K / Λ ^ 2 / 2 * t * (1 - t) * d ^ 2 = K / 2 * t * (1 - t) * dΛ ^ 2 := by
        calc K / Λ ^ 2 / 2 * t * (1 - t) * d ^ 2
            = (K / Λ ^ 2 * d ^ 2) * (t * (1 - t) / 2) := by ring
          _ = (K * dΛ ^ 2) * (t * (1 - t) / 2) := by rw [hsq_eq]
          _ = K / 2 * t * (1 - t) * dΛ ^ 2 := by ring
      linarith
    have h3 := (mul_nonneg_iff_of_pos_left (sub_pos.mpr ht1)).mp h2
    linarith
  have hlim : K / 2 * dΛ ^ 2 ≤ E := v7_talagrand_limit_alg hE0 hkey
  rw [hEeq]
  exact EReal.coe_le_coe_iff.mpr hlim

/-- **Theorem 7(1) (`thm_lambda_rough_talagrand`), `WassersteinSpace 2` form**:
under `RoughLambdaCurvP2 M Λ h K` (`0 < Λ`, `0 < K`) and `HasFiniteMoment 2 M.reference`,
every `ν ∈ WassersteinSpace 2 X` with `ν ≪ m` and finite entropy satisfies
`d_W^{Λ, +h}(ν, m) ≤ √(2 * Ent(ν | m) / K)`. -/
theorem thm_lambda_rough_talagrand_p2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hm2 : TauCeti.HasFiniteMoment 2 M.reference)
    {Λ h K : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hCurv : RoughLambdaCurvP2 M Λ h K)
    (ν : TauCeti.WassersteinSpace 2 X)
    (hac : ((ν : ProbabilityMeasure X) : Measure X) ≪ M.reference)
    (hE : TauCeti.boltzmannEntropy M.reference ((ν : ProbabilityMeasure X) : Measure X) ≠ ⊤) :
    perturbedWassersteinLambdaPlus Λ h ((ν : ProbabilityMeasure X) : Measure X) M.reference ≤
      Real.sqrt (2 * (TauCeti.boltzmannEntropy M.reference
        ((ν : ProbabilityMeasure X) : Measure X)).toReal / K) := by
  have hT := lambda_rough_talagrand_ereal_p2 M hm2 hΛ hK.le hCurv ν hac
  have hEbot :
      TauCeti.boltzmannEntropy M.reference ((ν : ProbabilityMeasure X) : Measure X) ≠ ⊥ :=
    TauCeti.boltzmannEntropy_ne_bot
  rw [← EReal.coe_toReal hE hEbot, EReal.coe_le_coe_iff] at hT
  have hd0 := perturbedWassersteinLambdaPlus_nonneg Λ h
    ((ν : ProbabilityMeasure X) : Measure X) M.reference
  rw [← Real.sqrt_sq hd0]
  refine Real.sqrt_le_sqrt ?_
  rw [le_div_iff₀ hK]
  linarith

/-- **Theorem 7(2) (`thm_lambda_rough_concentration`), Marton-type measure concentration**:
under `RoughLambdaCurvP2 M Λ h K` (`1 ≤ Λ`, `0 ≤ h`, `0 < K`) with `m(M) = 1` (without bounded
support or a priori moment hypotheses), every measurable `A` with `m(A) ≥ 1/2` and every `r : ℝ`
satisfy
`1 - m(B_r°(A)) ≤ exp(-(K / (2 Λ²)) (r - 2 Λ h - Λ √(2 log 2 / K))₊²)`. -/
theorem thm_lambda_rough_concentration (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference]
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hCurv : RoughLambdaCurvP2 M Λ h K)
    {A : Set X} (hA : MeasurableSet A) (hA2 : 1 / 2 ≤ (M.reference A).toReal) (r : ℝ) :
    1 - (M.reference (Metric.thickening r A)).toReal ≤
      Real.exp (-(K / (2 * Λ ^ 2)) *
        (max 0 (r - 2 * (Λ * h) - Λ * Real.sqrt (2 * Real.log 2 / K))) ^ 2) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hm2 := hasFiniteMoment_two_reference_of_roughLambdaCurvP2 M hΛ hh hK hCurv
  have hK' : 0 < K / Λ ^ 2 := div_pos hK (sq_pos_of_pos hΛ0)
  have hh' : 0 ≤ Λ * h := mul_nonneg hΛ0.le hh
  set m := M.reference with hm_def
  have hApos : 0 < (m A).toReal := by linarith
  have hA0 : m A ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at hApos
    exact lt_irrefl 0 hApos
  have hAne : A.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty] at hA0
    exact hA0 rfl
  set B := (Metric.thickening r A)ᶜ with hB_def
  have hBmeas : MeasurableSet B := Metric.isOpen_thickening.measurableSet.compl
  have hred : 1 - (m (Metric.thickening r A)).toReal = (m B).toReal := by
    rw [hB_def, prob_compl_eq_one_sub Metric.isOpen_thickening.measurableSet,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hred]
  set g := Real.sqrt (2 * Real.log 2 / K) with hg_def
  by_cases hB0 : m B = 0
  · rw [hB0, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  by_cases hgap : r - 2 * (Λ * h) - Λ * g ≤ 0
  · rw [max_eq_left hgap]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  push Not at hgap
  rw [max_eq_right hgap.le]
  have : IsProbabilityMeasure (m[|A]) := cond_isProbabilityMeasure hA0
  have : IsProbabilityMeasure (m[|B]) := cond_isProbabilityMeasure hB0
  have hasFM_cond : ∀ {S : Set X}, m S ≠ 0 → TauCeti.HasFiniteMoment 2 (m[|S]) := by
    intro S hS0
    obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp hm2
    refine TauCeti.hasFiniteMoment_def.mpr ⟨x₀, ?_⟩
    have hle : m[|S] ≤ (m S)⁻¹ • m := Measure.le_iff.mpr fun T _ ↦ by
      rw [ProbabilityTheory.cond, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul' le_rfl (Measure.restrict_le_self T)
    refine (eLpNorm_mono_measure _ hle).trans_lt ?_
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top]
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.mpr hS0)) hx₀
  let νA : TauCeti.WassersteinSpace 2 X :=
    TauCeti.WassersteinSpace.mk (m[|A]).toProbabilityMeasure (hasFM_cond hA0)
  let νB : TauCeti.WassersteinSpace 2 X :=
    TauCeti.WassersteinSpace.mk (m[|B]).toProbabilityMeasure (hasFM_cond hB0)
  let μm : TauCeti.WassersteinSpace 2 X :=
    TauCeti.WassersteinSpace.mk m.toProbabilityMeasure hm2
  have hνA : ((νA : ProbabilityMeasure X) : Measure X) = m[|A] := wassersteinSpace_coe_mk' _
  have hνB : ((νB : ProbabilityMeasure X) : Measure X) = m[|B] := wassersteinSpace_coe_mk' _
  have hμm : ((μm : ProbabilityMeasure X) : Measure X) = m := wassersteinSpace_coe_mk' _
  have hacA : ((νA : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hνA]; exact cond_absolutelyContinuous
  have hacB : ((νB : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hνB]; exact cond_absolutelyContinuous
  have hTA := lambda_rough_talagrand_ereal_p2 M hm2 hΛ0 hK.le hCurv νA hacA
  have hTB := lambda_rough_talagrand_ereal_p2 M hm2 hΛ0 hK.le hCurv νB hacB
  rw [hνA, boltzmannEntropy_cond m hA hA0, EReal.coe_le_coe_iff] at hTA
  rw [hνB, boltzmannEntropy_cond m hBmeas hB0, EReal.coe_le_coe_iff] at hTB
  set dA := perturbedWassersteinPlus (Λ * h) (m[|A]) m
  set dB := perturbedWassersteinPlus (Λ * h) (m[|B]) m
  have hdA_eq : Λ * perturbedWassersteinLambdaPlus Λ h (m[|A]) m = dA :=
    mul_perturbedWassersteinLambdaPlus_eq hΛ0 h (m[|A]) m
  have hdB_eq : Λ * perturbedWassersteinLambdaPlus Λ h (m[|B]) m = dB :=
    mul_perturbedWassersteinLambdaPlus_eq hΛ0 h (m[|B]) m
  have hdA0 : 0 ≤ dA := perturbedWassersteinPlus_nonneg _ _ _
  have hlogA : -Real.log (m A).toReal ≤ Real.log 2 := by
    rw [neg_le, ← Real.log_inv]
    refine Real.log_le_log (by positivity) ?_
    exact (by norm_num : (2 : ℝ)⁻¹ = 1 / 2).trans_le hA2
  have hdA : dA ≤ Λ * g := by
    have hsqA : (K / (2 * Λ ^ 2)) * dA ^ 2 ≤ Real.log 2 := by
      have heq : K / (2 * Λ ^ 2) * dA ^ 2 =
          K / 2 * perturbedWassersteinLambdaPlus Λ h (m[|A]) m ^ 2 := by
        rw [← hdA_eq]; field_simp [hΛ0.ne']
      linarith
    rw [← Real.sqrt_sq hdA0]
    have hΛg : Λ * g = Real.sqrt (Λ ^ 2 * (2 * Real.log 2 / K)) := by
      rw [hg_def, ← Real.sqrt_sq hΛ0.le, ← Real.sqrt_mul (sq_nonneg Λ), Real.sqrt_sq hΛ0.le]
    rw [hΛg]
    refine Real.sqrt_le_sqrt ?_
    have hpos : 0 < K / (2 * Λ ^ 2) := by positivity
    calc dA ^ 2 = (K / (2 * Λ ^ 2) * dA ^ 2) / (K / (2 * Λ ^ 2)) := by
          field_simp [hK.ne', hΛ0.ne']
      _ ≤ Real.log 2 / (K / (2 * Λ ^ 2)) := div_le_div_of_nonneg_right hsqA hpos.le
      _ = Λ ^ 2 * (2 * Real.log 2 / K) := by field_simp
  -- Test function `f = d(·, A)`.
  have hint_lip : ∀ μ : TauCeti.WassersteinSpace 2 X, ∀ {f : X → ℝ} {L : ℝ≥0},
      LipschitzWith L f → Integrable f ((μ : ProbabilityMeasure X) : Measure X) := by
    intro μ f L hf
    obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp μ.hasFiniteMoment
    have hm1 : TauCeti.HasFiniteMoment 1 ((μ : ProbabilityMeasure X) : Measure X) :=
      TauCeti.hasFiniteMoment_def.mpr ⟨x₀, hx₀.mono_exponent (by norm_num)⟩
    exact hm1.integrable_of_lipschitzWith hf
  set f : X → ℝ := fun x ↦ Metric.infDist x A
  have hf : LipschitzWith 1 f := Metric.lipschitz_infDist_pt A
  have hfA : ∀ᵐ x ∂((νA : ProbabilityMeasure X) : Measure X), f x = 0 := by
    rw [hνA]
    filter_upwards [ae_cond_mem hA] with x hx
    exact Metric.infDist_zero_of_mem hx
  have hfB : ∀ᵐ x ∂((νB : ProbabilityMeasure X) : Measure X), r ≤ f x := by
    rw [hνB]
    filter_upwards [ae_cond_mem hBmeas] with x hx
    rw [hB_def, Set.mem_compl_iff, Metric.mem_thickening_iff_infDist_lt hAne, not_lt] at hx
    exact hx
  have hiA := hint_lip νA hf
  have hiB := hint_lip νB hf
  have him := hint_lip μm hf
  have hfneg : LipschitzWith 1 (fun x ↦ -f x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, ← Real.dist_eq]
    exact hf.dist_le_mul x y
  have hKA := integral_sub_integral_sub_le_perturbedWassersteinPlus hh' νA μm hfneg hiA.neg him.neg
  have hKB := integral_sub_integral_sub_le_perturbedWassersteinPlus hh' νB μm hf hiB him
  rw [hμm, hνA, integral_neg, integral_neg] at hKA
  rw [hμm, hνB] at hKB
  have hIA : ∫ x, f x ∂(m[|A]) = 0 := by
    rw [← hνA, integral_congr_ae hfA, integral_zero]
  have hIB : r ≤ ∫ x, f x ∂(m[|B]) := by
    rw [← hνB]
    have := integral_mono_ae (integrable_const r) hiB hfB
    rwa [integral_const, probReal_univ, one_smul] at this
  rw [hIA] at hKA
  have hgapB : r - 2 * (Λ * h) - Λ * g ≤ dB := by linarith
  have hsq : (r - 2 * (Λ * h) - Λ * g) ^ 2 ≤ dB ^ 2 := pow_le_pow_left₀ hgap.le hgapB 2
  have hBpos : 0 < (m B).toReal := ENNReal.toReal_pos hB0 (measure_ne_top m B)
  have hTB' : K / (2 * Λ ^ 2) * dB ^ 2 ≤ -Real.log (m B).toReal := by
    have heq : K / (2 * Λ ^ 2) * dB ^ 2 =
        K / 2 * perturbedWassersteinLambdaPlus Λ h (m[|B]) m ^ 2 := by
      rw [← hdB_eq]; field_simp [hΛ0.ne']
    linarith
  have hlogB : Real.log (m B).toReal ≤ -(K / (2 * Λ ^ 2)) * (r - 2 * (Λ * h) - Λ * g) ^ 2 := by
    have hKΛ : 0 ≤ K / (2 * Λ ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsq hKΛ
    linarith
  calc (m B).toReal = Real.exp (Real.log (m B).toReal) := (Real.exp_log hBpos).symm
    _ ≤ Real.exp (-(K / (2 * Λ ^ 2)) * (r - 2 * (Λ * h) - Λ * g) ^ 2) :=
        Real.exp_le_exp.mpr hlogB

/-- **Theorem 7(2), Gaussian specialization**:
for `r ≥ 2 Λ √(2 log 2 / K) + 4 Λ h`, `1 - m(B_r°(A)) ≤ exp(-K r² / (8 Λ²))`. -/
theorem thm_lambda_rough_concentration_gaussian (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference]
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hCurv : RoughLambdaCurvP2 M Λ h K)
    {A : Set X} (hA : MeasurableSet A) (hA2 : 1 / 2 ≤ (M.reference A).toReal) {r : ℝ}
    (hr : 2 * Λ * Real.sqrt (2 * Real.log 2 / K) + 4 * Λ * h ≤ r) :
    1 - (M.reference (Metric.thickening r A)).toReal ≤ Real.exp (-K * r ^ 2 / (8 * Λ ^ 2)) :=
  (thm_lambda_rough_concentration M hΛ hh hK hCurv hA hA2 r).trans
    (Real.exp_le_exp.mpr
      (lambda_concentration_shift_alg hK (zero_lt_one.trans_le hΛ) hh (Real.sqrt_nonneg _) hr))

/-- **Theorem 7(2), concentration function Gaussian bound**:
`α_{(M, d, m)}(r) ≤ exp(-K r² / (8 Λ²))` for `r ≥ 2 Λ √((2 / K) log 2) + 4 Λ h`. -/
theorem roughConcentrationFn_le_exp_lambda (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference]
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hCurv : RoughLambdaCurvP2 M Λ h K) {r : ℝ}
    (hr : 2 * Λ * Real.sqrt (2 * Real.log 2 / K) + 4 * Λ * h ≤ r) :
    roughConcentrationFn M r ≤ Real.exp (-K * r ^ 2 / (8 * Λ ^ 2)) := by
  refine csSup_le ?_ ?_
  · refine ⟨1 - (M.reference (Metric.thickening r Set.univ)).toReal,
      Set.univ, MeasurableSet.univ, ?_, rfl⟩
    rw [measure_univ, ENNReal.toReal_one]
    norm_num
  · rintro _ ⟨A, hA, hA2, rfl⟩
    exact thm_lambda_rough_concentration_gaussian M hΛ hh hK hCurv hA hA2 hr

/-- **Gaussian quadratic-tail integrability under `RoughLambdaCurvP2`**:
`∫ exp((K / (16 Λ²)) * dist x x₀ ^ 2) ∂M.reference < ∞` for every basepoint `x₀ : X`. -/
theorem integrable_exp_mul_dist_sq_of_roughLambdaCurvP2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference]
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hCurv : RoughLambdaCurvP2 M Λ h K) (x₀ : X) :
    Integrable (fun x : X ↦ Real.exp (K / Λ ^ 2 / 16 * dist x x₀ ^ 2)) M.reference := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  set K' : ℝ := K / Λ ^ 2 with hK'_def
  have hK' : 0 < K' := div_pos hK (sq_pos_of_pos hΛ0)
  set m := M.reference with hm_def
  have hU : (⋃ n : ℕ, Metric.closedBall x₀ (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Metric.mem_closedBall, Set.mem_univ, iff_true]
    exact exists_nat_ge (dist x x₀)
  have hmono : Monotone fun n : ℕ ↦ Metric.closedBall x₀ (n : ℝ) :=
    fun i j hij ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hij)
  have hlim : Tendsto (fun n : ℕ ↦ (m (Metric.closedBall x₀ (n : ℝ))).toReal) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := m) hmono
    rw [hU, measure_univ] at h1
    simpa only [Function.comp_def,
      ENNReal.toReal_one] using (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1
  have hev : ∀ᶠ n : ℕ in atTop, 1 / 2 < (m (Metric.closedBall x₀ (n : ℝ))).toReal :=
    hlim.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨R₀, hR₀_lt⟩ := hev.exists
  set A : Set X := Metric.closedBall x₀ (R₀ : ℝ) with hA_def
  have hAmeas : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hA2 : 1 / 2 ≤ (m A).toReal := hR₀_lt.le
  set r₁ : ℝ := 2 * Λ * Real.sqrt (2 * Real.log 2 / K) + 4 * Λ * h with hr₁_def
  have hr₁0 : 0 ≤ r₁ := by positivity
  have hR₀0 : (0 : ℝ) ≤ (R₀ : ℝ) := Nat.cast_nonneg R₀
  have htail : ∀ r : ℝ, r₁ ≤ r →
      m {x : X | (R₀ : ℝ) + r ≤ dist x x₀} ≤ ENNReal.ofReal (Real.exp (-K' * r ^ 2 / 8)) := by
    intro r hr
    have hsub : {x : X | (R₀ : ℝ) + r ≤ dist x x₀} ⊆ (Metric.thickening r A)ᶜ := by
      intro x hx hmem
      obtain ⟨y, hyA, hxy⟩ := Metric.mem_thickening_iff.mp hmem
      have hy0 : dist y x₀ ≤ (R₀ : ℝ) := Metric.mem_closedBall.mp hyA
      have htri : dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
      simp only [mem_ofPred_eq] at hx
      linarith
    have hconc := thm_lambda_rough_concentration_gaussian M hΛ hh hK hCurv hAmeas hA2 hr
    have heq_exp : -K * r ^ 2 / (8 * Λ ^ 2) = -K' * r ^ 2 / 8 := by
      rw [hK'_def]; ring
    rw [heq_exp] at hconc
    have hc_eq : (m (Metric.thickening r A)ᶜ).toReal =
        1 - (m (Metric.thickening r A)).toReal := by
      rw [prob_compl_eq_one_sub Metric.isOpen_thickening.measurableSet,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have hmle : m (Metric.thickening r A)ᶜ ≤ ENNReal.ofReal (Real.exp (-K' * r ^ 2 / 8)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top m _), hc_eq]
      exact ENNReal.ofReal_le_ofReal hconc
    exact (measure_mono hsub).trans hmle
  set f : X → ℝ := fun x ↦ Real.exp (K' / 16 * dist x x₀ ^ 2)
  have hf_meas : Measurable f :=
    (continuous_const.mul ((continuous_id.dist continuous_const).pow 2)).rexp.measurable
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  have heq : ∀ x, ‖f x‖ₑ = ENNReal.ofReal (f x) := fun x ↦
    Real.eNorm_eq_ofReal (Real.exp_pos _).le
  have heq_fn : (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) := funext heq
  show ∫⁻ x, ‖f x‖ₑ ∂m < ∞
  rw [heq_fn]
  set S₀ : Set X := {x : X | dist x x₀ < (R₀ : ℝ) + r₁}
  let Sn : ℕ → Set X := fun n ↦
    {x : X | (R₀ : ℝ) + r₁ + (n : ℝ) ≤ dist x x₀ ∧ dist x x₀ < (R₀ : ℝ) + r₁ + (n : ℝ) + 1}
  have hcov : (Set.univ : Set X) ⊆ S₀ ∪ ⋃ n : ℕ, Sn n := by
    intro x _
    by_cases hx : dist x x₀ < (R₀ : ℝ) + r₁
    · exact Or.inl hx
    · push Not at hx
      refine Or.inr (Set.mem_iUnion.mpr ⟨⌊dist x x₀ - ((R₀ : ℝ) + r₁)⌋₊, ?_, ?_⟩)
      · have := Nat.floor_le (sub_nonneg.mpr hx)
        linarith
      · have := Nat.lt_floor_add_one (dist x x₀ - ((R₀ : ℝ) + r₁))
        linarith
  have hsplit : ∫⁻ x, ENNReal.ofReal (f x) ∂m ≤
      (∫⁻ x in S₀, ENNReal.ofReal (f x) ∂m) + ∑' n : ℕ, ∫⁻ x in Sn n,
        ENNReal.ofReal (f x) ∂m := by
    calc ∫⁻ x, ENNReal.ofReal (f x) ∂m
        = ∫⁻ x in Set.univ, ENNReal.ofReal (f x) ∂m := by rw [Measure.restrict_univ]
      _ ≤ ∫⁻ x in S₀ ∪ ⋃ n : ℕ, Sn n, ENNReal.ofReal (f x) ∂m := lintegral_mono_set hcov
      _ ≤ (∫⁻ x in S₀, ENNReal.ofReal (f x) ∂m) +
            ∫⁻ x in ⋃ n : ℕ, Sn n, ENNReal.ofReal (f x) ∂m := lintegral_union_le _ _ _
      _ ≤ (∫⁻ x in S₀, ENNReal.ofReal (f x) ∂m) +
            ∑' n : ℕ, ∫⁻ x in Sn n, ENNReal.ofReal (f x) ∂m :=
          add_le_add le_rfl (lintegral_iUnion_le _ _)
  have h0_lt : ∫⁻ x in S₀, ENNReal.ofReal (f x) ∂m < ∞ := by
    have hle : ∫⁻ x in S₀, ENNReal.ofReal (f x) ∂m ≤
        ENNReal.ofReal (Real.exp (K' / 16 * ((R₀ : ℝ) + r₁) ^ 2)) * m S₀ := by
      calc ∫⁻ x in S₀, ENNReal.ofReal (f x) ∂m
          ≤ ∫⁻ _x in S₀, ENNReal.ofReal (Real.exp (K' / 16 * ((R₀ : ℝ) + r₁) ^ 2)) ∂m := by
            refine setLIntegral_mono' (isOpen_lt (continuous_id.dist continuous_const)
              continuous_const).measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ dist_nonneg (le_of_lt hx) 2) (by positivity))
        _ = ENNReal.ofReal (Real.exp (K' / 16 * ((R₀ : ℝ) + r₁) ^ 2)) * m S₀ := by
            rw [setLIntegral_const]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top m S₀))
  have hshell : ∀ n : ℕ, ∫⁻ x in Sn n, ENNReal.ofReal (f x) ∂m ≤
      ENNReal.ofReal (Real.exp (K' / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2 -
        K' * (r₁ + (n : ℝ)) ^ 2 / 8)) := by
    intro n
    have hSn_meas : MeasurableSet (Sn n) :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet.inter
        (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet
    have hSn_sub : Sn n ⊆ {x : X | (R₀ : ℝ) + (r₁ + (n : ℝ)) ≤ dist x x₀} := fun x hx ↦ by
      have h1 : (R₀ : ℝ) + r₁ + (n : ℝ) ≤ dist x x₀ := hx.1
      change (R₀ : ℝ) + (r₁ + (n : ℝ)) ≤ dist x x₀
      linarith
    have htm : m (Sn n) ≤ ENNReal.ofReal (Real.exp (-K' * (r₁ + (n : ℝ)) ^ 2 / 8)) :=
      (measure_mono hSn_sub).trans (htail (r₁ + (n : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    calc ∫⁻ x in Sn n, ENNReal.ofReal (f x) ∂m
        ≤ ∫⁻ _x in Sn n,
            ENNReal.ofReal (Real.exp (K' / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2)) ∂m := by
          refine setLIntegral_mono' hSn_meas fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ dist_nonneg (le_of_lt hx.2) 2) (by positivity))
      _ = ENNReal.ofReal (Real.exp (K' / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2)) * m (Sn n) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (Real.exp (K' / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2)) *
            ENNReal.ofReal (Real.exp (-K' * (r₁ + (n : ℝ)) ^ 2 / 8)) :=
          mul_le_mul' le_rfl htm
      _ = ENNReal.ofReal (Real.exp (K' / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2 -
            K' * (r₁ + (n : ℝ)) ^ 2 / 8)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (64 / K' + 4 * (R₀ : ℝ) + 4 * r₁ + 4)
  have htsum_lt : (∑' n : ℕ, ∫⁻ x in Sn n, ENNReal.ofReal (f x) ∂m) < ∞ := by
    have hdom : ∀ n : ℕ, ∫⁻ x in Sn n, ENNReal.ofReal (f x) ∂m ≤
        ENNReal.ofReal (if n < N₀ then
          Real.exp (K' / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2 - K' * (r₁ + (n : ℝ)) ^ 2 / 8)
          else Real.exp (-(n : ℝ))) := by
      intro n
      split_ifs with hlt_n
      · exact hshell n
      · push Not at hlt_n
        refine (hshell n).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        exact v7_audit_gauss_quad_bound hK' hR₀0 hr₁0 (hN₀.trans (Nat.cast_le.mpr hlt_n))
    have hgeom : Summable fun n : ℕ ↦ Real.exp (-(n : ℝ)) := by
      have hlt1 : Real.exp (-1) < 1 := by
        rw [Real.exp_lt_one_iff]; norm_num
      refine (summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).congr fun n ↦ ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hsum_real : Summable fun n : ℕ ↦ if n < N₀ then
        Real.exp (K' / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2 - K' * (r₁ + (n : ℝ)) ^ 2 / 8)
        else Real.exp (-(n : ℝ)) := by
      refine hgeom.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_lt_nat N₀).subset fun n hn ↦ ?_
      by_contra hge
      simp only [Set.mem_ofPred_eq, not_lt] at hge hn
      exact hn (by simp [hge])
    refine (tsum_le_tsum hdom).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by split_ifs <;> positivity) hsum_real]
    exact ENNReal.ofReal_lt_top
  exact hsplit.trans_lt (ENNReal.add_lt_top.mpr ⟨h0_lt, htsum_lt⟩)

/-- Under `RoughLambdaCurvP2` (`1 ≤ Λ`, `0 ≤ h`, `0 < K`), every probability measure `ν` with
finite Boltzmann entropy `Ent(ν | m) ≠ ⊤` automatically has finite second moment. -/
theorem hasFiniteMoment_two_of_boltzmannEntropy_ne_top_of_roughLambdaCurvP2
    (M : TauCeti.MetricMeasureSpace X) [IsProbabilityMeasure M.reference]
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hCurv : RoughLambdaCurvP2 M Λ h K) (ν : Measure X) [IsProbabilityMeasure ν]
    (hE : TauCeti.boltzmannEntropy M.reference ν ≠ ⊤) :
    TauCeti.HasFiniteMoment 2 ν := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  set K' : ℝ := K / Λ ^ 2
  have hK' : 0 < K' := div_pos hK (sq_pos_of_pos hΛ0)
  set m := M.reference
  obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero (by simp : m Set.univ ≠ 0)
  have hexp : Integrable (fun x : X ↦ Real.exp (K' / 16 * dist x x₀ ^ 2)) m :=
    integrable_exp_mul_dist_sq_of_roughLambdaCurvP2 M hΛ hh hK hCurv x₀
  set Z : ℝ := ∫ x, Real.exp (K' / 16 * dist x x₀ ^ 2) ∂m
  have hkl_eq : (InformationTheory.klDiv ν m : EReal) = TauCeti.boltzmannEntropy m ν :=
    TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp)
  have hkl_ne_top : InformationTheory.klDiv ν m ≠ ∞ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top] at hkl_eq
    exact hE hkl_eq.symm
  set E : ℝ := (InformationTheory.klDiv ν m).toReal
  have htrunc : ∀ R : ℕ,
      ∫⁻ x, ENNReal.ofReal (min (R : ℝ) (K' / 16 * dist x x₀ ^ 2)) ∂ν ≤
        ENNReal.ofReal (E + Z) := by
    intro R
    let g : X → ℝ := fun x ↦ min (R : ℝ) (K' / 16 * dist x x₀ ^ 2)
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ le_min (Nat.cast_nonneg R) (by positivity)
    have hg_le : ∀ x, g x ≤ (R : ℝ) := fun x ↦ min_le_left _ _
    have hg_cont : Continuous g :=
      continuous_const.min (continuous_const.mul ((continuous_id.dist continuous_const).pow 2))
    have hg_int_ν : Integrable g ν :=
      Integrable.of_bound hg_cont.aestronglyMeasurable (R : ℝ) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]; exact hg_le x)
    have hexp_g_int : Integrable (fun x ↦ Real.exp (g x)) m :=
      Integrable.of_bound hg_cont.rexp.aestronglyMeasurable (Real.exp (R : ℝ))
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (hg_le x))
    have hvar := TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv hg_int_ν hexp_g_int
    have hvar_real : ∫ x, g x ∂ν - ∫ x, (Real.exp (g x) - 1) ∂m ≤ E :=
      (ENNReal.ofReal_le_iff_le_toReal hkl_ne_top).mp hvar
    have hexp_le : ∫ x, (Real.exp (g x) - 1) ∂m ≤ Z := by
      refine integral_mono (hexp_g_int.sub (integrable_const 1)) hexp fun x ↦ ?_
      have h1 : Real.exp (g x) ≤ Real.exp (K' / 16 * dist x x₀ ^ 2) :=
        Real.exp_le_exp.mpr (min_le_right _ _)
      linarith
    have hint_le : ∫ x, g x ∂ν ≤ E + Z := by linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int_ν (.of_forall hg_nn)]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hsup : ∫⁻ x, ENNReal.ofReal (K' / 16 * dist x x₀ ^ 2) ∂ν ≤ ENNReal.ofReal (E + Z) := by
    have hmono : Monotone fun R : ℕ ↦ fun x : X ↦
        ENNReal.ofReal (min (R : ℝ) (K' / 16 * dist x x₀ ^ 2)) :=
      fun i j hij x ↦ ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hij))
    have hmeas : ∀ R : ℕ, Measurable fun x : X ↦
        ENNReal.ofReal (min (R : ℝ) (K' / 16 * dist x x₀ ^ 2)) := fun R ↦
      (continuous_const.min (continuous_const.mul
        ((continuous_id.dist continuous_const).pow 2))).measurable.ennreal_ofReal
    have heq_sup : (fun x : X ↦ ENNReal.ofReal (K' / 16 * dist x x₀ ^ 2)) =
        fun x ↦ ⨆ R : ℕ, ENNReal.ofReal (min (R : ℝ) (K' / 16 * dist x x₀ ^ 2)) := by
      ext x
      refine le_antisymm ?_ (iSup_le fun R ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))
      obtain ⟨R, hR⟩ := exists_nat_ge (K' / 16 * dist x x₀ ^ 2)
      exact le_iSup_of_le R (by rw [min_eq_right hR])
    rw [heq_sup, lintegral_iSup hmeas hmono]
    exact iSup_le htrunc
  refine TauCeti.hasFiniteMoment_def.mpr ⟨x₀, ?_⟩
  change eLpNorm (fun y ↦ edist x₀ y) 2 ν < ∞
  have hm_ed : AEMeasurable (fun y : X ↦ edist x₀ y) ν :=
    (continuous_const.edist continuous_id).aemeasurable
  rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hm_ed]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hK16_pos : 0 < K' / 16 := by positivity
  have hlin : ∫⁻ x, edist x₀ x ^ (2 : ℝ) ∂ν =
      ENNReal.ofReal (16 / K') * ∫⁻ x, ENNReal.ofReal (K' / 16 * dist x x₀ ^ 2) ∂ν := by
    have hm_sq : Measurable fun x : X ↦ ENNReal.ofReal (K' / 16 * dist x x₀ ^ 2) :=
      (continuous_const.mul ((continuous_id.dist continuous_const).pow 2)).measurable.ennreal_ofReal
    rw [← lintegral_const_mul _ hm_sq]
    refine lintegral_congr fun x ↦ ?_
    rw [edist_comm, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two,
      Real.rpow_two, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hK'.ne']
  rw [hlin]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hsup.trans_lt ENNReal.ofReal_lt_top)).ne

/-- **Theorem 7(1) (`thm_lambda_rough_talagrand`)**:
under `RoughLambdaCurvP2 M Λ h K` (`1 ≤ Λ`, `0 ≤ h`, `0 < K`, `[IsProbabilityMeasure M.reference]`)
with NO compactness or a priori moment hypotheses:
1. `m ∈ P_2^{ac}` (`TauCeti.HasFiniteMoment 2 M.reference`),
2. every `ν` with finite entropy satisfies `ν ∈ P_2^{ac}` (`TauCeti.HasFiniteMoment 2 ν`),
3. `Λ * d_W^{Λ, +h}(ν, m) = d_W^{1, +(Λ h)}(ν, m) ≤ Λ * √(2 Ent(ν | m) / K)`. -/
theorem thm_lambda_rough_talagrand (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference]
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hCurv : RoughLambdaCurvP2 M Λ h K)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hE : TauCeti.boltzmannEntropy M.reference ν ≠ ⊤) :
    TauCeti.HasFiniteMoment 2 M.reference ∧
      TauCeti.HasFiniteMoment 2 ν ∧
      Λ * perturbedWassersteinLambdaPlus Λ h ν M.reference ≤
        Λ * Real.sqrt (2 * (TauCeti.boltzmannEntropy M.reference ν).toReal / K) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hm2 := hasFiniteMoment_two_reference_of_roughLambdaCurvP2 M hΛ hh hK hCurv
  have : ν.HaveLebesgueDecomposition M.reference :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite ν M.reference
  have hac : ν ≪ M.reference := by
    by_contra hnac
    exact hE (TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnac)
  have hfin2 := hasFiniteMoment_two_of_boltzmannEntropy_ne_top_of_roughLambdaCurvP2
    M hΛ hh hK hCurv ν hE
  let μ : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk ν.toProbabilityMeasure hfin2
  have hμ : ((μ : ProbabilityMeasure X) : Measure X) = ν := wassersteinSpace_coe_mk' _
  refine ⟨hm2, hfin2, mul_le_mul_of_nonneg_left ?_ hΛ0.le⟩
  simpa only [hμ] using thm_lambda_rough_talagrand_p2 M hm2 hΛ0 hK hCurv μ (hμ ▸ hac) (hμ ▸ hE)

/-- Bounded-support `RoughLambdaCurv` specialization of `thm_lambda_rough_talagrand`. -/
theorem thm_lambda_rough_talagrand_bounded (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hbdd : Bornology.IsBounded M.support)
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hCurv : RoughLambdaCurv M Λ h K)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hE : TauCeti.boltzmannEntropy M.reference ν ≠ ⊤) :
    Λ * perturbedWassersteinLambdaPlus Λ h ν M.reference ≤
      Λ * Real.sqrt (2 * (TauCeti.boltzmannEntropy M.reference ν).toReal / K) :=
  (thm_lambda_rough_talagrand M hΛ hh hK
    ((roughLambdaCurvP2_iff_roughLambdaCurv_of_isBounded M hbdd Λ h K).mpr hCurv) ν hE).2.2

private theorem rough_lipschitz_mgf_one_lambda (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference]
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hCurv : RoughLambdaCurvP2 M Λ h K)
    {ψ : X → ℝ} (hψ : LipschitzWith 1 ψ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x ↦ Real.exp (s * ψ x)) M.reference ∧
      ∫ x, Real.exp (s * ψ x) ∂M.reference ≤
        Real.exp (s * ∫ x, ψ x ∂M.reference + Λ ^ 2 * s ^ 2 / (2 * K) + Λ * h * s) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hm2 := hasFiniteMoment_two_reference_of_roughLambdaCurvP2 M hΛ hh hK hCurv
  set K' : ℝ := K / Λ ^ 2
  have hK' : 0 < K' := div_pos hK (sq_pos_of_pos hΛ0)
  set h' : ℝ := Λ * h
  have hh' : 0 ≤ h' := mul_nonneg hΛ0.le hh
  set m := M.reference with hm_def
  let μm : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk m.toProbabilityMeasure hm2
  have hμm : ((μm : ProbabilityMeasure X) : Measure X) = m := wassersteinSpace_coe_mk' _
  have hint_lip : ∀ μ : TauCeti.WassersteinSpace 2 X, ∀ {f : X → ℝ} {L : ℝ≥0},
      LipschitzWith L f → Integrable f ((μ : ProbabilityMeasure X) : Measure X) := by
    intro μ f L hf
    obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp μ.hasFiniteMoment
    have hm1 : TauCeti.HasFiniteMoment 1 ((μ : ProbabilityMeasure X) : Measure X) :=
      TauCeti.hasFiniteMoment_def.mpr ⟨x₀, hx₀.mono_exponent (by norm_num)⟩
    exact hm1.integrable_of_lipschitzWith hf
  have hψm : Integrable ψ m := by simpa only [hμm] using hint_lip μm hψ
  set a := ∫ x, ψ x ∂m with ha_def
  set ψ₀ : X → ℝ := fun x ↦ ψ x - a with hψ₀_def
  have hψ₀ : LipschitzWith 1 ψ₀ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [ψ₀, Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right]
    rw [← Real.dist_eq]
    simpa using hψ.dist_le_mul x y
  have hψ₀m : Integrable ψ₀ m := hψm.sub (integrable_const a)
  have hψ₀int : ∫ x, ψ₀ x ∂m = 0 := by
    rw [integral_sub hψm (integrable_const a), integral_const, probReal_univ, one_smul, sub_self]
  let ψR : ℕ → X → ℝ := fun R x ↦ max (-(R : ℝ)) (min (R : ℝ) (ψ₀ x))
  have hψR_lip : ∀ R : ℕ, LipschitzWith 1 (ψR R) := fun R ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 : |min (R : ℝ) (ψ₀ x) - min (R : ℝ) (ψ₀ y)| ≤ |ψ₀ x - ψ₀ y| := by
      simpa [Real.dist_eq] using (LipschitzWith.id.const_min (R : ℝ)).dist_le_mul (ψ₀ x) (ψ₀ y)
    have h2 : |ψR R x - ψR R y| ≤ |min (R : ℝ) (ψ₀ x) - min (R : ℝ) (ψ₀ y)| := by
      simpa [ψR, Real.dist_eq] using
        (LipschitzWith.id.const_max (-(R : ℝ))).dist_le_mul (min (R : ℝ) (ψ₀ x)) (min (R : ℝ) (ψ₀
          y))
    have h3 := hψ₀.dist_le_mul x y
    rw [Real.dist_eq] at h3 ⊢
    exact (h2.trans h1).trans h3
  have hψR_abs : ∀ R : ℕ, ∀ x, |ψR R x| ≤ (R : ℝ) := fun R x ↦ by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) (min_le_left _ _)⟩
  have hψR_dom : ∀ R : ℕ, ∀ x, |ψR R x| ≤ |ψ₀ x| := fun R x ↦ by
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    rw [abs_le]
    constructor
    · by_cases h1 : -(R : ℝ) ≤ min (R : ℝ) (ψ₀ x)
      · dsimp only [ψR]; rw [max_eq_right h1]
        exact le_min (by linarith [abs_nonneg (ψ₀ x)]) (neg_abs_le _)
      · dsimp only [ψR]; rw [max_eq_left (le_of_not_ge h1)]
        have hlt : min (R : ℝ) (ψ₀ x) < -(R : ℝ) := not_le.mp h1
        have : ψ₀ x < -(R : ℝ) := by
          rcases min_cases (R : ℝ) (ψ₀ x) with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq] at hlt; linarith
          · rwa [heq] at hlt
        linarith [neg_abs_le (ψ₀ x)]
    · refine max_le (by linarith [abs_nonneg (ψ₀ x)]) ?_
      exact (min_le_right _ _).trans (le_abs_self _)
  have hasFM_smul : ∀ {ν : Measure X} {c : ℝ≥0∞}, c ≠ ∞ → ν ≤ c • m →
      TauCeti.HasFiniteMoment 2 ν := by
    intro ν c hc hle
    obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp hm2
    refine TauCeti.hasFiniteMoment_def.mpr ⟨x₀, ?_⟩
    refine (eLpNorm_mono_measure _ hle).trans_lt ?_
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hc) hx₀
  have hbound_R : ∀ R : ℕ,
      ∫ x, Real.exp (s * ψR R x) ∂m ≤
        Real.exp (s * ∫ x, ψR R x ∂m + s ^ 2 / (2 * K') + h' * s) := by
    intro R
    set aR := ∫ x, ψR R x ∂m
    have hψRm : Integrable (ψR R) m :=
      Integrable.of_bound (hψR_lip R).continuous.aestronglyMeasurable (R : ℝ)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψR_abs R x)
    set φR : X → ℝ := fun x ↦ ψR R x - aR
    have hφR_lip : LipschitzWith 1 φR := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [φR, Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right]
      rw [← Real.dist_eq]
      simpa using (hψR_lip R).dist_le_mul x y
    have hφRm : Integrable φR m := hψRm.sub (integrable_const aR)
    have hφRint : ∫ x, φR x ∂m = 0 := by
      rw [integral_sub hψRm (integrable_const aR), integral_const, probReal_univ, one_smul,
        sub_self]
    have hφR_bd : ∀ x, |φR x| ≤ (R : ℝ) + |aR| := fun x ↦
      (abs_sub _ _).trans (add_le_add (hψR_abs R x) le_rfl)
    set FR : X → ℝ := fun x ↦ s * φR x
    have hFR_bd : ∀ x, |FR x| ≤ s * ((R : ℝ) + |aR|) := fun x ↦ by
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (hφR_bd x) hs.le
    have hexpint : Integrable (fun x ↦ Real.exp (FR x)) m :=
      Integrable.of_bound (hφR_lip.continuous.const_mul s).rexp.aestronglyMeasurable
        (Real.exp (s * ((R : ℝ) + |aR|))) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hFR_bd x)))
    set Z := ∫ x, Real.exp (FR x) ∂m
    have hZpos : 0 < Z := integral_exp_pos hexpint
    set ν := m.tilted FR
    have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hexpint
    have hνac : ν ≪ m := tilted_absolutelyContinuous m FR
    have hν_le : ν ≤ ENNReal.ofReal (Real.exp (s * ((R : ℝ) + |aR|)) / Z) • m := by
      refine Measure.le_iff.mpr fun S hS ↦ ?_
      rw [tilted_apply' m FR hS, smul_apply, smul_eq_mul]
      calc ∫⁻ x in S, ENNReal.ofReal (Real.exp (FR x) / Z) ∂m
          ≤ ∫⁻ _x in S, ENNReal.ofReal (Real.exp (s * ((R : ℝ) + |aR|)) / Z) ∂m := by
            refine setLIntegral_mono' hS fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
            exact div_le_div_of_nonneg_right
              (Real.exp_le_exp.mpr ((le_abs_self _).trans (hFR_bd x))) hZpos.le
        _ = ENNReal.ofReal (Real.exp (s * ((R : ℝ) + |aR|)) / Z) * m S := setLIntegral_const _ _
    have hν_m2 : TauCeti.HasFiniteMoment 2 ν := hasFM_smul ENNReal.ofReal_ne_top hν_le
    let μ : TauCeti.WassersteinSpace 2 X :=
      TauCeti.WassersteinSpace.mk ν.toProbabilityMeasure hν_m2
    have hμ : ((μ : ProbabilityMeasure X) : Measure X) = ν := wassersteinSpace_coe_mk' _
    have hφRν : Integrable φR ν := by simpa only [hμ] using hint_lip μ hφR_lip
    have hFRν : Integrable FR ν := hφRν.const_mul s
    set E := ∫ x, φR x ∂ν
    set H := Real.log Z
    have hEnt : TauCeti.boltzmannEntropy m ν = ((s * E - H : ℝ) : EReal) := by
      have h1 := TauCeti.boltzmannEntropy_tilted (μ := ν) hexpint hFRν
      rw [TauCeti.boltzmannEntropy_self, probReal_univ, one_mul] at h1
      have hFint : ∫ x, FR x ∂ν = s * E := integral_const_mul s φR
      rw [hFint] at h1
      have hne_top : TauCeti.boltzmannEntropy m ν ≠ ⊤ := fun htop ↦ by
        rw [htop, EReal.top_sub_coe, EReal.top_add_coe] at h1
        exact EReal.zero_ne_top h1
      have hne_bot : TauCeti.boltzmannEntropy m ν ≠ ⊥ := TauCeti.boltzmannEntropy_ne_bot
      rw [← EReal.coe_toReal hne_top hne_bot] at h1 ⊢
      have h2 : (0 : ℝ) = (TauCeti.boltzmannEntropy m ν).toReal - s * E + H := by
        exact_mod_cast h1
      congr 1; linarith
    have hT := lambda_rough_talagrand_ereal_p2 M hm2 hΛ0 hK.le hCurv μ (by rw [hμ]; exact hνac)
    rw [hμ, hEnt, EReal.coe_le_coe_iff] at hT
    have hT' : K' / 2 * perturbedWassersteinPlus h' ν m ^ 2 ≤ s * E - H := by
      have hsc := mul_perturbedWassersteinLambdaPlus_eq hΛ0 h ν m
      have heq : K' / 2 * perturbedWassersteinPlus h' ν m ^ 2 =
          K / 2 * perturbedWassersteinLambdaPlus Λ h ν m ^ 2 := by
        rw [← hsc, show K' = K / Λ ^ 2 from rfl]
        field_simp [hΛ0.ne']
      linarith
    have hKR := integral_sub_integral_sub_le_perturbedWassersteinPlus hh' μ μm hφR_lip
      (by rw [hμ]; exact hφRν) (by rw [hμm]; exact hφRm)
    rw [hμ, hμm, hφRint, sub_zero] at hKR
    have hEnt0 : 0 ≤ s * E - H := by
      have := boltzmannEntropy_nonneg_of_isProbabilityMeasure m ν
      rw [hEnt] at this
      exact EReal.coe_nonneg.mp this
    have hH : H ≤ s * h' + s ^ 2 / (2 * K') :=
      v7_bobkov_gotze_alg hK' hs (by linarith) hKR hT'
    have hZle : Z ≤ Real.exp (s * h' + s ^ 2 / (2 * K')) := by
      rw [← Real.exp_log hZpos]; exact Real.exp_le_exp.mpr hH
    have hsplit : ∫ x, Real.exp (s * ψR R x) ∂m = Real.exp (s * aR) * Z := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [FR, φR]; rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    calc Real.exp (s * aR) * Z ≤ Real.exp (s * aR) * Real.exp (s * h' + s ^ 2 / (2 * K')) :=
          mul_le_mul_of_nonneg_left hZle (Real.exp_pos _).le
      _ = Real.exp (s * aR + s ^ 2 / (2 * K') + h' * s) := by rw [← Real.exp_add]; ring_nf
  have hpt_ψ : ∀ x, Tendsto (fun R : ℕ ↦ ψR R x) atTop (𝓝 (ψ₀ x)) := fun x ↦ by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge |ψ₀ x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with R hR
    have hbd : |ψ₀ x| ≤ (R : ℝ) := hN₀.trans (Nat.cast_le.mpr hR)
    have ⟨hl, hu⟩ := abs_le.mp hbd
    dsimp [ψR]
    rw [min_eq_right hu, max_eq_right hl]
  have hint_lim : Tendsto (fun R : ℕ ↦ ∫ x, ψR R x ∂m) atTop (𝓝 0) := by
    rw [← hψ₀int]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ |ψ₀ x|)
      (fun R ↦ (hψR_lip R).continuous.aestronglyMeasurable) hψ₀m.abs
      (fun R ↦ .of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψR_dom R x)
      (.of_forall hpt_ψ)
  have hrhs_lim : Tendsto
      (fun R : ℕ ↦ ENNReal.ofReal (Real.exp (s * ∫ x, ψR R x ∂m + s ^ 2 / (2 * K') + h' * s)))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (s ^ 2 / (2 * K') + h' * s)))) := by
    have h1 : Tendsto (fun R : ℕ ↦ s * ∫ x, ψR R x ∂m + s ^ 2 / (2 * K') + h' * s) atTop
        (𝓝 (s * 0 + s ^ 2 / (2 * K') + h' * s)) :=
      ((hint_lim.const_mul s).add_const _).add_const _
    rw [mul_zero, zero_add] at h1
    exact ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp h1)
  have hfatou : ∫⁻ x, ENNReal.ofReal (Real.exp (s * ψ₀ x)) ∂m ≤
      ENNReal.ofReal (Real.exp (s ^ 2 / (2 * K') + h' * s)) := by
    have hpt_e : ∀ x, ENNReal.ofReal (Real.exp (s * ψ₀ x)) =
        liminf (fun R : ℕ ↦ ENNReal.ofReal (Real.exp (s * ψR R x))) atTop := fun x ↦
      (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp
        ((hpt_ψ x).const_mul s))).liminf_eq.symm
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (s * ψ₀ x)) ∂m
        = ∫⁻ x, liminf (fun R : ℕ ↦ ENNReal.ofReal (Real.exp (s * ψR R x))) atTop ∂m :=
          lintegral_congr hpt_e
      _ ≤ liminf (fun R : ℕ ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (s * ψR R x)) ∂m) atTop :=
          lintegral_liminf_le fun R ↦
            ((hψR_lip R).continuous.const_mul s).rexp.measurable.ennreal_ofReal
      _ ≤ liminf (fun R : ℕ ↦ ENNReal.ofReal
            (Real.exp (s * ∫ x, ψR R x ∂m + s ^ 2 / (2 * K') + h' * s))) atTop := by
          refine liminf_le_liminf (.of_forall fun R ↦ ?_)
          have hintR : Integrable (fun x ↦ Real.exp (s * ψR R x)) m :=
            Integrable.of_bound ((hψR_lip R).continuous.const_mul s).rexp.aestronglyMeasurable
              (Real.exp (s * (R : ℝ))) (.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                  ((le_abs_self _).trans (hψR_abs R x)) hs.le))
          rw [← ofReal_integral_eq_lintegral_ofReal hintR (.of_forall fun _ ↦ (Real.exp_pos _).le)]
          exact ENNReal.ofReal_le_ofReal (hbound_R R)
      _ = ENNReal.ofReal (Real.exp (s ^ 2 / (2 * K') + h' * s)) := hrhs_lim.liminf_eq
  have hint_ψ₀ : Integrable (fun x ↦ Real.exp (s * ψ₀ x)) m := by
    refine ⟨(hψ₀.continuous.const_mul s).rexp.aestronglyMeasurable, ?_⟩
    show ∫⁻ x, ‖Real.exp (s * ψ₀ x)‖ₑ ∂m < ∞
    have heq : ∀ x, ‖Real.exp (s * ψ₀ x)‖ₑ = ENNReal.ofReal (Real.exp (s * ψ₀ x)) := fun x ↦
      Real.eNorm_eq_ofReal (Real.exp_pos _).le
    simp_rw [heq]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hle_ψ₀ : ∫ x, Real.exp (s * ψ₀ x) ∂m ≤ Real.exp (s ^ 2 / (2 * K') + h' * s) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ψ₀ (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hfatou
  have hfun_eq : (fun x ↦ Real.exp (s * ψ x)) = fun x ↦ Real.exp (s * a) * Real.exp (s * ψ₀ x) := by
    ext x; dsimp only [ψ₀]; rw [← Real.exp_add]; ring_nf
  have hpow_eq : s ^ 2 / (2 * K') + h' * s = Λ ^ 2 * s ^ 2 / (2 * K) + Λ * h * s := by
    rw [show K' = K / Λ ^ 2 from rfl, show h' = Λ * h from rfl]
    field_simp [hΛ0.ne']
  refine ⟨?_, ?_⟩
  · rw [hfun_eq]; exact hint_ψ₀.const_mul _
  · rw [hfun_eq, integral_const_mul]
    calc Real.exp (s * a) * ∫ x, Real.exp (s * ψ₀ x) ∂m
        ≤ Real.exp (s * a) * Real.exp (s ^ 2 / (2 * K') + h' * s) :=
          mul_le_mul_of_nonneg_left hle_ψ₀ (Real.exp_pos _).le
      _ = Real.exp (s * a + Λ ^ 2 * s ^ 2 / (2 * K) + Λ * h * s) := by
          rw [← Real.exp_add, hpow_eq]; ring_nf

/-- **Theorem 7(3) (`thm_lambda_rough_lipschitz_mgf`), Bobkov–Götze exponential integrability**:
under `RoughLambdaCurvP2 M Λ h K` (`1 ≤ Λ`, `0 ≤ h`, `0 < K`, `m(M) = 1`), every `L`-Lipschitz
`φ` and `ξ > 0` satisfy
`∫ exp(ξ φ) dm ≤ exp(ξ ∫ φ dm + Λ² ξ² L² / (2 K) + Λ h ξ L)`. -/
theorem thm_lambda_rough_lipschitz_mgf (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference]
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hCurv : RoughLambdaCurvP2 M Λ h K)
    {φ : X → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y : X, |φ x - φ y| ≤ L * dist x y)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Integrable (fun x ↦ Real.exp (ξ * φ x)) M.reference ∧
      ∫ x, Real.exp (ξ * φ x) ∂M.reference ≤
        Real.exp (ξ * ∫ x, φ x ∂M.reference + Λ ^ 2 * ξ ^ 2 * L ^ 2 / (2 * K) +
          Λ * h * ξ * L) := by
  have hlip : LipschitzWith (Real.toNNReal L) φ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal L hL, Real.dist_eq]
    exact hφ x y
  rcases eq_or_ne (Real.toNNReal L) 0 with hL0 | hL0
  · have hLeq : L = 0 := by
      by_contra hne
      have hpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hne)
      have : (Real.toNNReal L : ℝ) = 0 := by rw [hL0]; simp
      rw [Real.coe_toNNReal L hL] at this
      exact hne this
    subst hLeq
    obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero (by simp : M.reference Set.univ ≠ 0)
    have hconst : ∀ x, φ x = φ x₀ := fun x ↦ by
      have := hφ x x₀
      rw [zero_mul] at this
      have habs : |φ x - φ x₀| = 0 := le_antisymm this (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    simp only [hconst, integral_const, probReal_univ, one_smul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div, add_zero]
    exact ⟨integrable_const _, le_rfl⟩
  · have hLpos : 0 < L := by
      by_contra hle
      push Not at hle
      have : L = 0 := le_antisymm hle hL
      exact hL0 (by simp [this])
    set ψ : X → ℝ := fun x ↦ L⁻¹ * φ x
    have hψ : LipschitzWith 1 ψ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [ψ, Real.dist_eq, NNReal.coe_one, one_mul]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hLpos), inv_mul_le_iff₀ hLpos]
      exact hφ x y
    obtain ⟨hint, hle⟩ := rough_lipschitz_mgf_one_lambda M hΛ hh hK hCurv hψ (mul_pos hξ hLpos)
    have hφψ : ∀ x, ξ * φ x = ξ * L * ψ x := fun x ↦ by dsimp only [ψ]; field_simp
    have hmean : ∫ x, ψ x ∂M.reference = L⁻¹ * ∫ x, φ x ∂M.reference :=
      integral_const_mul _ _
    simp_rw [hφψ]
    refine ⟨hint, hle.trans_eq ?_⟩
    rw [hmean]
    congr 1
    field_simp [hLpos.ne']

end LambdaCurvConsequences

/-! ### 6. Theorem 7(4): Strong $(\Lambda, h)$-Rough Brunn–Minkowski Inequality -/

section LambdaBrunnMinkowski

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- Multiplicative-additive rough set distance $\Theta_{\Lambda, h}(A_0, A_1)$
(`PositiveRoughRicciPolytopes-2026.tex` L536):
$\inf_{A_0 \times A_1} (\Lambda^{-1} d - h)_+$ for $K \ge 0$, and
$\sup_{A_0 \times A_1} (\Lambda d + h)$ for $K < 0$. -/
def roughThetaLambdaSet (K Λ h : ℝ) (A₀ A₁ : Set X) : ℝ :=
  if 0 ≤ K then sInf ((fun p : X × X ↦ max (Λ⁻¹ * dist p.1 p.2 - h) 0) '' (A₀ ×ˢ A₁))
  else sSup ((fun p : X × X ↦ Λ * dist p.1 p.2 + h) '' (A₀ ×ˢ A₁))

/-- Multiplicative-additive Brunn–Minkowski error scale $\sigma_{\Lambda, h}(A_0, A_1; t)$
(`PositiveRoughRicciPolytopes-2026.tex` L536–537):
$\sqrt{(\Lambda^2 - 1)\,t(1 - t)\,\sup_{A_0 \times A_1} d^2 + h^2}$. -/
def sigmaLambda (Λ h t : ℝ) (A₀ A₁ : Set X) : ℝ :=
  Real.sqrt ((Λ ^ 2 - 1) * t * (1 - t) *
    sSup ((fun p : X × X ↦ dist p.1 p.2 ^ 2) '' (A₀ ×ˢ A₁)) + h ^ 2)

omit [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem sigmaLambda_nonneg (Λ h t : ℝ) (A₀ A₁ : Set X) : 0 ≤ sigmaLambda Λ h t A₀ A₁ :=
  Real.sqrt_nonneg _

omit [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem sigmaLambda_one (h t : ℝ) (hh : 0 ≤ h) (A₀ A₁ : Set X) :
    sigmaLambda 1 h t A₀ A₁ = h := by
  simp [sigmaLambda, Real.sqrt_sq hh]

/-- **General Markov step for rough Brunn–Minkowski** at defect budget `σ ≥ 0`:
if `(1 - t) d(μ₀, η)² + t d(η, μ₁)² ≤ t(1 - t) d(μ₀, μ₁)² + σ²`, then
`η(X ∖ A_t^ζ(A₀, A₁)) ≤ (σ / ζ)²`. -/
private theorem measure_compl_roughIntermediateSet_le_of_sq_le
    {μ₀ μ₁ η : TauCeti.WassersteinSpace 2 X} {σ t ζ : ℝ}
    (hσ : 0 ≤ σ) (ht : t ∈ Icc (0 : ℝ) 1) (hζ : 0 < ζ) {A₀ A₁ : Set X}
    (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    (h₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) A₀ᶜ = 0)
    (h₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) A₁ᶜ = 0)
    (hs : (1 - t) * dist μ₀ η ^ 2 + t * dist η μ₁ ^ 2 ≤
      t * (1 - t) * dist μ₀ μ₁ ^ 2 + σ ^ 2) :
    ((η : ProbabilityMeasure X) : Measure X) (roughIntermediateSet t ζ A₀ A₁)ᶜ ≤
      ENNReal.ofReal ((σ / ζ) ^ 2) := by
  set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
  set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
  set ηm := ((η : ProbabilityMeasure X) : Measure X)
  set A := roughIntermediateSet t ζ A₀ A₁
  have hAmeas : MeasurableSet A := (isClosed_roughIntermediateSet hA₀ hA₁ t ζ).measurableSet
  have hζ2 : 0 < ζ ^ 2 := by positivity
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have _ := hσ
  have hmain : ∀ δ : ℝ, 0 < δ → ηm Aᶜ ≤ ENNReal.ofReal ((σ ^ 2 + δ) / ζ ^ 2) := by
    intro δ hδ
    obtain ⟨q₀, hq₀, hq₀lt⟩ := exists_isCoupling_lintegral_lt μ₀ η hδ
    obtain ⟨q₁, hq₁, hq₁lt⟩ := exists_isCoupling_lintegral_lt η μ₁ hδ
    have : IsProbabilityMeasure q₁ := hq₁.isProbabilityMeasure
    obtain ⟨γ, hγ₀, hγ₁⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right
      (π := q₀) (σ := q₁) (by rw [hq₀.snd_eq, hq₁.fst_eq])
    have hm_id_fst : Measurable (Prod.map (id : X → X) (Prod.fst : X × X → X)) :=
      measurable_id.prodMap measurable_fst
    have hγ1 : γ.map (fun p : X × X × X ↦ p.1) = ν₀ := by
      have : (fun p : X × X × X ↦ p.1) = Prod.fst ∘ Prod.map id Prod.fst := rfl
      rw [this, ← Measure.map_map measurable_fst hm_id_fst, hγ₀]
      exact hq₀.fst_eq
    have hγ2 : γ.map (fun p : X × X × X ↦ p.2.1) = ηm := by
      have : (fun p : X × X × X ↦ p.2.1) = Prod.snd ∘ Prod.map id Prod.fst := rfl
      rw [this, ← Measure.map_map measurable_snd hm_id_fst, hγ₀]
      exact hq₀.snd_eq
    have hγ3 : γ.map (fun p : X × X × X ↦ p.2.2) = ν₁ := by
      have : (fun p : X × X × X ↦ p.2.2) = Prod.snd ∘ Prod.snd := rfl
      rw [this, ← Measure.map_map measurable_snd measurable_snd]
      change γ.snd.map Prod.snd = ν₁
      rw [hγ₁]
      exact hq₁.snd_eq
    have : IsProbabilityMeasure γ := by
      refine ⟨?_⟩
      have h1 := congrArg (fun μ : Measure X ↦ μ Set.univ) hγ1
      change (γ.map fun p : X × X × X ↦ p.1) Set.univ = ν₀ Set.univ at h1
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h1
      exact h1.trans measure_univ
    have hg13 : Measurable fun p : X × X × X ↦ (p.1, p.2.2) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hq₀₁ : TauCeti.IsCoupling (γ.map fun p : X × X × X ↦ (p.1, p.2.2)) ν₀ ν₁ := by
      refine ⟨?_, ?_⟩
      · change (γ.map fun p : X × X × X ↦ (p.1, p.2.2)).map Prod.fst = ν₀
        rw [Measure.map_map measurable_fst hg13]
        exact hγ1
      · change (γ.map fun p : X × X × X ↦ (p.1, p.2.2)).map Prod.snd = ν₁
        rw [Measure.map_map measurable_snd hg13]
        exact hγ3
    have hc01 : Measurable fun p : X × X × X ↦ ENNReal.ofReal (dist p.1 p.2.1 ^ 2) :=
      ((continuous_fst.dist (continuous_fst.comp continuous_snd)).pow 2).measurable.ennreal_ofReal
    have hc12 : Measurable fun p : X × X × X ↦ ENNReal.ofReal (dist p.2.1 p.2.2 ^ 2) :=
      (((continuous_fst.comp continuous_snd).dist
        (continuous_snd.comp continuous_snd)).pow 2).measurable.ennreal_ofReal
    have hc02 : Measurable fun p : X × X × X ↦ ENNReal.ofReal (dist p.1 p.2.2 ^ 2) :=
      ((continuous_fst.dist (continuous_snd.comp continuous_snd)).pow 2).measurable.ennreal_ofReal
    have hcd : Measurable fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2) :=
      ((continuous_fst.dist continuous_snd).pow 2).measurable.ennreal_ofReal
    have hIa : ∫⁻ p, ENNReal.ofReal (dist p.1 p.2.1 ^ 2) ∂γ =
        ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂q₀ := by
      rw [← hγ₀, lintegral_map hcd hm_id_fst]; rfl
    have hIb : ∫⁻ p, ENNReal.ofReal (dist p.2.1 p.2.2 ^ 2) ∂γ =
        ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂q₁ := by
      rw [← hγ₁]
      change _ = ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂(γ.map Prod.snd)
      rw [lintegral_map hcd measurable_snd]
    have hIc : ENNReal.ofReal (dist μ₀ μ₁ ^ 2) ≤
        ∫⁻ p, ENNReal.ofReal (dist p.1 p.2.2 ^ 2) ∂γ := by
      have := ofReal_dist_sq_le_lintegral hq₀₁
      rwa [lintegral_map hcd hg13] at this
    set Φ : X × X × X → ℝ := fun p ↦ (1 - t) * dist p.1 p.2.1 ^ 2 + t * dist p.2.1 p.2.2 ^ 2 -
      t * (1 - t) * dist p.1 p.2.2 ^ 2
    have hΦ0 : ∀ p, 0 ≤ Φ p := by
      intro p
      refine v7_strong_defect_nonneg ht.1 ?_ dist_nonneg
      rw [abs_sub_le_iff]
      constructor
      · linarith [dist_triangle p.1 p.2.1 p.2.2]
      · have := dist_triangle p.1 p.2.2 p.2.1
        rw [dist_comm p.2.2 p.2.1] at this
        linarith
    have hΦm : Measurable fun p ↦ ENNReal.ofReal (Φ p) := by
      refine Measurable.ennreal_ofReal ?_
      exact (((continuous_const.mul ((continuous_fst.dist
        (continuous_fst.comp continuous_snd)).pow 2)).add (continuous_const.mul
          (((continuous_fst.comp continuous_snd).dist
            (continuous_snd.comp continuous_snd)).pow 2))).sub
        (continuous_const.mul ((continuous_fst.dist
          (continuous_snd.comp continuous_snd)).pow 2))).measurable
    have hpt : ∀ p : X × X × X, ENNReal.ofReal (1 - t) * ENNReal.ofReal (dist p.1 p.2.1 ^ 2) +
        ENNReal.ofReal t * ENNReal.ofReal (dist p.2.1 p.2.2 ^ 2) =
        ENNReal.ofReal (Φ p) +
          ENNReal.ofReal (t * (1 - t)) * ENNReal.ofReal (dist p.1 p.2.2 ^ 2) := by
      intro p
      rw [← ENNReal.ofReal_mul ht', ← ENNReal.ofReal_mul ht.1,
        ← ENNReal.ofReal_mul (mul_nonneg ht.1 ht'),
        ← ENNReal.ofReal_add (mul_nonneg ht' (sq_nonneg _)) (mul_nonneg ht.1 (sq_nonneg _)),
        ← ENNReal.ofReal_add (hΦ0 p) (mul_nonneg (mul_nonneg ht.1 ht') (sq_nonneg _))]
      congr 1; simp only [Φ]; ring
    have hint := lintegral_congr (μ := γ) hpt
    rw [lintegral_add_left (hc01.const_mul _), lintegral_add_left hΦm,
      lintegral_const_mul _ hc01, lintegral_const_mul _ hc12, lintegral_const_mul _ hc02,
      hIa, hIb] at hint
    set W₀ := dist μ₀ η
    set W₁ := dist η μ₁
    set W := dist μ₀ μ₁
    set R := (1 - t) * (W₀ ^ 2 + δ) + t * (W₁ ^ 2 + δ)
    have hab : ENNReal.ofReal (1 - t) * ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂q₀ +
        ENNReal.ofReal t * ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂q₁ ≤ ENNReal.ofReal R := by
      rw [show R = (1 - t) * (W₀ ^ 2 + δ) + t * (W₁ ^ 2 + δ) from rfl,
        ENNReal.ofReal_add (mul_nonneg ht' (by positivity))
          (mul_nonneg ht.1 (by positivity)), ENNReal.ofReal_mul ht', ENNReal.ofReal_mul ht.1]
      gcongr
    have hX : ∫⁻ p, ENNReal.ofReal (Φ p) ∂γ + ENNReal.ofReal (t * (1 - t) * W ^ 2) ≤
        ENNReal.ofReal R := by
      calc ∫⁻ p, ENNReal.ofReal (Φ p) ∂γ + ENNReal.ofReal (t * (1 - t) * W ^ 2)
          ≤ ∫⁻ p, ENNReal.ofReal (Φ p) ∂γ +
              ENNReal.ofReal (t * (1 - t)) * ∫⁻ p, ENNReal.ofReal (dist p.1 p.2.2 ^ 2) ∂γ := by
            rw [ENNReal.ofReal_mul (mul_nonneg ht.1 ht')]
            gcongr
        _ = _ := hint.symm
        _ ≤ ENNReal.ofReal R := hab
    have hXle : ∫⁻ p, ENNReal.ofReal (Φ p) ∂γ ≤ ENNReal.ofReal (σ ^ 2 + δ) := by
      have h1 := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hX
      rw [← ENNReal.ofReal_sub _ (mul_nonneg (mul_nonneg ht.1 ht') (sq_nonneg _))] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal (lambda_bm_budget_delta_alg hs))
    have hmarkov :=
      mul_meas_ge_le_lintegral₀ (μ := γ) hΦm.aemeasurable (ENNReal.ofReal (ζ ^ 2))
    have hae0 : ∀ᵐ p ∂γ, p.1 ∈ A₀ := by
      have : γ ((fun p : X × X × X ↦ p.1) ⁻¹' A₀ᶜ) = 0 := by
        rw [← Measure.map_apply measurable_fst hA₀.isClosed.measurableSet.compl, hγ1]
        exact h₀
      exact mem_ae_iff.mpr this
    have hae1 : ∀ᵐ p ∂γ, p.2.2 ∈ A₁ := by
      have h3 : (γ.map (Prod.snd ∘ Prod.snd)) A₁ᶜ = 0 := by
        change (γ.map fun p : X × X × X ↦ p.2.2) A₁ᶜ = 0
        rw [hγ3]; exact h₁
      rw [Measure.map_apply (measurable_snd.comp measurable_snd)
        hA₁.isClosed.measurableSet.compl] at h3
      exact mem_ae_iff.mpr h3
    have hsub : (fun p : X × X × X ↦ p.2.1) ⁻¹' Aᶜ ≤ᵐ[γ]
        {p | ENNReal.ofReal (ζ ^ 2) ≤ ENNReal.ofReal (Φ p)} := by
      filter_upwards [hae0, hae1] with p hp0 hp1 hpA
      simp only [Set.mem_preimage, Set.mem_compl_iff] at hpA
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt
      push Not at hlt
      exact hpA ⟨p.1, hp0, p.2.2, hp1, by simp only [Φ] at hlt; linarith⟩
    have hηA : ηm Aᶜ = γ ((fun p : X × X × X ↦ p.2.1) ⁻¹' Aᶜ) := by
      rw [← hγ2]
      exact Measure.map_apply (measurable_fst.comp measurable_snd) hAmeas.compl
    have hfin : ENNReal.ofReal (ζ ^ 2) * ηm Aᶜ ≤ ENNReal.ofReal (σ ^ 2 + δ) := by
      rw [hηA]
      exact (mul_le_mul_of_nonneg_left (measure_mono_ae hsub) zero_le).trans
        (hmarkov.trans hXle)
    rw [ENNReal.ofReal_div_of_pos hζ2, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hζ2).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hfin
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have h1 := hmain ((ε : ℝ) * ζ ^ 2) (by positivity)
  have h2 : (σ ^ 2 + ε * ζ ^ 2) / ζ ^ 2 = (σ / ζ) ^ 2 + ε := by field_simp
  rw [h2, ENNReal.ofReal_add (by positivity) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal] at h1
  exact h1

/-- **Theorem 7(4) (`thm_lambda_rough_brunn_minkowski`), `ENNReal` form**:
under strong `RoughLambdaCDsGen M Λ h K N` (`1 ≤ Λ`, `0 ≤ h`, `1 ≤ N`, `m(M) = 1`),
compact `A₀, A₁` with positive mass, `t ∈ [0, 1]`, `N' ≥ N`, and `ζ > σ_{Λ, h}(A₀, A₁; t)`:
`τ_{K, N'}^{(1-t)}(Θ_{Λ, h}) m(A₀)^{1/N'} + τ_{K, N'}^{(t)}(Θ_{Λ, h}) m(A₁)^{1/N'} ≤
  m(A_t^ζ)^{1/N'} + (σ_{Λ, h} / ζ)^{2(1 - 1/N')}`. -/
theorem thm_lambda_rough_brunn_minkowski_ennreal (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference]
    {Λ h K N : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hN : 1 ≤ N)
    (hCDs : RoughLambdaCDsGen M Λ h K N)
    {A₀ A₁ : Set X} (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    (hm₀ : M.reference A₀ ≠ 0) (hm₁ : M.reference A₁ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {N' : ℝ} (hN' : N ≤ N')
    {ζ : ℝ} (hζ : sigmaLambda Λ h t A₀ A₁ < ζ) :
    TauCeti.distortionTau K N' (1 - t) (roughThetaLambdaSet K Λ h A₀ A₁) * M.reference A₀ ^ N'⁻¹ +
        TauCeti.distortionTau K N' t (roughThetaLambdaSet K Λ h A₀ A₁) * M.reference A₁ ^ N'⁻¹ ≤
      M.reference (roughIntermediateSet t ζ A₀ A₁) ^ N'⁻¹ +
        ENNReal.ofReal ((sigmaLambda Λ h t A₀ A₁ / ζ) ^ (2 * (1 - N'⁻¹))) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  set m := M.reference
  set σ := sigmaLambda Λ h t A₀ A₁
  have hσ0 : 0 ≤ σ := sigmaLambda_nonneg Λ h t A₀ A₁
  have hN'1 : 1 ≤ N' := hN.trans hN'
  have hN'0 : 0 < N' := one_pos.trans_le hN'1
  have hζ0 : 0 < ζ := lt_of_le_of_lt hσ0 hζ
  have hA₀m : MeasurableSet A₀ := hA₀.isClosed.measurableSet
  have hA₁m : MeasurableSet A₁ := hA₁.isClosed.measurableSet
  have : IsProbabilityMeasure (m[|A₀]) := cond_isProbabilityMeasure hm₀
  have : IsProbabilityMeasure (m[|A₁]) := cond_isProbabilityMeasure hm₁
  obtain ⟨μ₀, hμ₀⟩ := exists_wassersteinSpace_coe_eq (m[|A₀]) hA₀.isBounded (ae_cond_mem hA₀m)
  obtain ⟨μ₁, hμ₁⟩ := exists_wassersteinSpace_coe_eq (m[|A₁]) hA₁.isBounded (ae_cond_mem hA₁m)
  have hc₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) A₀ᶜ = 0 := by
    rw [hμ₀]; exact (mem_ae_iff.mp (ae_cond_mem hA₀m))
  have hc₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) A₁ᶜ = 0 := by
    rw [hμ₁]; exact (mem_ae_iff.mp (ae_cond_mem hA₁m))
  have hac₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hμ₀]; exact cond_absolutelyContinuous
  have hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hμ₁]; exact cond_absolutelyContinuous
  have hb₀ : Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support :=
    hA₀.isBounded.subset (support_subset_of_measure_compl_eq_zero hA₀.isClosed hc₀)
  have hb₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support :=
    hA₁.isBounded.subset (support_subset_of_measure_compl_eq_zero hA₁.isClosed hc₁)
  obtain ⟨q, hq, hall⟩ := hCDs hac₀ hac₁ hb₀ hb₁
  obtain ⟨η, -, -, hstrong, hS⟩ := hall t ht
  have hSN := hS N' hN'
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  -- Bound `dist μ₀ μ₁ ^ 2 ≤ sup_{A₀ × A₁} d²` using `q ∈ Π(μ₀, μ₁)`.
  set D_sq : ℝ := sSup ((fun p : X × X ↦ dist p.1 p.2 ^ 2) '' (A₀ ×ˢ A₁))
  have hA₀ne : A₀.Nonempty := nonempty_of_measure_ne_zero hm₀
  have hA₁ne : A₁.Nonempty := nonempty_of_measure_ne_zero hm₁
  have hIm_bdd : BddAbove ((fun p : X × X ↦ dist p.1 p.2 ^ 2) '' (A₀ ×ˢ A₁)) :=
    ((hA₀.prod hA₁).image ((continuous_fst.dist continuous_snd).pow 2)).bddAbove
  have hD_sq0 : 0 ≤ D_sq := by
    obtain ⟨x₀, hx₀⟩ := hA₀ne
    obtain ⟨x₁, hx₁⟩ := hA₁ne
    exact le_trans (sq_nonneg _) (le_csSup hIm_bdd ⟨(x₀, x₁), ⟨hx₀, hx₁⟩, rfl⟩)
  have hW_le : dist μ₀ μ₁ ^ 2 ≤ D_sq := by
    have hq0 : ∀ᵐ z ∂q, z.1 ∈ A₀ := by
      have : q (Prod.fst ⁻¹' A₀ᶜ) = 0 := by
        rw [← Measure.fst_apply hA₀m.compl, hq.fst_eq]
        exact hc₀
      exact mem_ae_iff.mpr this
    have hq1 : ∀ᵐ z ∂q, z.2 ∈ A₁ := by
      have : q (Prod.snd ⁻¹' A₁ᶜ) = 0 := by
        rw [← Measure.snd_apply hA₁m.compl, hq.snd_eq]
        exact hc₁
      exact mem_ae_iff.mpr this
    have hed : TauCeti.wassersteinEDist 2
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ≤ ENNReal.ofReal D_sq ^ (1 / 2 : ℝ) := by
      refine (TauCeti.wassersteinEDist_le hq 2).trans ?_
      rw [eLpNorm_edist_two_eq]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      calc ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂q
          ≤ ∫⁻ _z, ENNReal.ofReal D_sq ∂q := by
            refine lintegral_mono_ae ((hq0.and hq1).mono fun z ⟨hz0, hz1⟩ ↦ ?_)
            exact ENNReal.ofReal_le_ofReal (le_csSup hIm_bdd ⟨z, ⟨hz0, hz1⟩, rfl⟩)
        _ = ENNReal.ofReal D_sq := by rw [lintegral_const, measure_univ, mul_one]
    have hW_eq : TauCeti.wassersteinEDist 2
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) = ENNReal.ofReal (dist μ₀ μ₁) := by
      rw [TauCeti.WassersteinSpace.dist_def, ENNReal.ofReal_toReal
        (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁)]
    rw [hW_eq] at hed
    have hsq := ENNReal.rpow_le_rpow hed zero_le_two
    rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two,
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_le_ofReal_iff hD_sq0] at hsq
    exact hsq
  have hσ_sq : σ ^ 2 = (Λ ^ 2 - 1) * t * (1 - t) * D_sq + h ^ 2 := by
    refine Real.sq_sqrt ?_
    have hΛ1 : 0 ≤ Λ ^ 2 - 1 := by nlinarith
    have htt : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have h1 : 0 ≤ (Λ ^ 2 - 1) * t * (1 - t) * D_sq := by
      have : (Λ ^ 2 - 1) * t * (1 - t) * D_sq = (Λ ^ 2 - 1) * (t * (1 - t)) * D_sq := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg hΛ1 htt) hD_sq0
    positivity
  have hstrong_σ : (1 - t) * dist μ₀ η ^ 2 + t * dist η μ₁ ^ 2 ≤
      t * (1 - t) * dist μ₀ μ₁ ^ 2 + σ ^ 2 := by
    rw [hσ_sq]
    have hW_le' : dist μ₀ μ₁ ^ 2 ≤ (Real.sqrt D_sq) ^ 2 := by
      rwa [Real.sq_sqrt hD_sq0]
    have hbud := lambda_bm_sigma_budget_alg hΛ ht.1 ht.2 hW_le' hstrong
    rwa [Real.sq_sqrt hD_sq0] at hbud
  set Θ := roughThetaLambdaSet K Λ h A₀ A₁ with hΘ_def
  set LB := TauCeti.distortionTau K N' (1 - t) Θ * m A₀ ^ N'⁻¹ +
    TauCeti.distortionTau K N' t Θ * m A₁ ^ N'⁻¹ with hLB_def
  set UB := m (roughIntermediateSet t ζ A₀ A₁) ^ N'⁻¹ +
    ENNReal.ofReal ((σ / ζ) ^ (2 * (1 - N'⁻¹))) with hUB_def
  have hs₀ : (1 - t) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hτ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : X × X, z.1 ∈ A₀ → z.2 ∈ A₁ →
      TauCeti.distortionTau K N' s Θ ≤
        TauCeti.distortionTau K N' s (thetaLambda K Λ h (dist z.1 z.2)) := by
    intro s hs z hz₀ hz₁
    have hz : z ∈ A₀ ×ˢ A₁ := ⟨hz₀, hz₁⟩
    by_cases hK : 0 ≤ K
    · have hΘeq : Θ = sInf ((fun p : X × X ↦ max (Λ⁻¹ * dist p.1 p.2 - h) 0) '' (A₀ ×ˢ A₁)) := by
        rw [hΘ_def, roughThetaLambdaSet, ite_eq_left hK]
      have hΘ0 : 0 ≤ Θ := by
        rw [hΘeq]
        exact Real.sInf_nonneg (by rintro _ ⟨p, -, rfl⟩; exact le_max_right _ _)
      have hΘle : Θ ≤ thetaLambda K Λ h (dist z.1 z.2) := by
        rw [hΘeq, thetaLambda_of_nonneg hK, max_comm]
        exact csInf_le ⟨0, by rintro _ ⟨p, -, rfl⟩; exact le_max_right _ _⟩ ⟨z, hz, rfl⟩
      exact distortionTau_mono_theta hK hN'1 hs hΘ0 hΘle
    · push Not at hK
      have hΘeq : Θ = sSup ((fun p : X × X ↦ Λ * dist p.1 p.2 + h) '' (A₀ ×ˢ A₁)) := by
        rw [hΘ_def, roughThetaLambdaSet, ite_eq_right (not_le.mpr hK)]
      have hbdd : BddAbove ((fun p : X × X ↦ Λ * dist p.1 p.2 + h) '' (A₀ ×ˢ A₁)) :=
        ((hA₀.prod hA₁).image
          ((continuous_const.mul (continuous_fst.dist continuous_snd)).add
            continuous_const)).bddAbove
      have hle : thetaLambda K Λ h (dist z.1 z.2) ≤ Θ := by
        rw [hΘeq, thetaLambda_of_neg hK]
        exact le_csSup hbdd ⟨z, hz, rfl⟩
      exact distortionTau_anti_theta_of_nonpos hK.le hN'1 hs
        (by rw [thetaLambda_of_neg hK]; positivity) hle
  have hρ₀ := ae_rnDeriv_cond_eq m hA₀m hm₀
  have hρ₁ := ae_rnDeriv_cond_eq m hA₁m hm₁
  rw [← hμ₀] at hρ₀
  rw [← hμ₁] at hρ₁
  have hq₀ : ∀ᵐ z ∂q, z.1 ∈ A₀ ∧
      ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 = (m A₀)⁻¹ :=
    hq.measurePreserving_fst.quasiMeasurePreserving.ae
      ((by rw [hμ₀]; exact ae_cond_mem hA₀m : ∀ᵐ x ∂((μ₀ : ProbabilityMeasure X) : Measure X),
        x ∈ A₀).and hρ₀)
  have hq₁ : ∀ᵐ z ∂q, z.2 ∈ A₁ ∧
      ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2 = (m A₁)⁻¹ :=
    hq.measurePreserving_snd.quasiMeasurePreserving.ae
      ((by rw [hμ₁]; exact ae_cond_mem hA₁m : ∀ᵐ x ∂((μ₁ : ProbabilityMeasure X) : Measure X),
        x ∈ A₁).and hρ₁)
  have hinvpow : ∀ a : ℝ≥0∞, (a⁻¹) ^ (-N'⁻¹) = a ^ N'⁻¹ := fun a ↦ by
    rw [ENNReal.rpow_neg, ENNReal.inv_rpow, inv_inv]
  have hlower : LB ≤ ∫⁻ z, (TauCeti.distortionTau K N' (1 - t)
          (thetaLambda K Λ h (dist z.1 z.2)) *
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 ^ (-N'⁻¹) +
      TauCeti.distortionTau K N' t (thetaLambda K Λ h (dist z.1 z.2)) *
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2 ^ (-N'⁻¹)) ∂q := by
    calc LB = ∫⁻ _z, LB ∂q := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hq₀, hq₁] with z ⟨hz₀, hr₀⟩ ⟨hz₁, hr₁⟩
        rw [hr₀, hr₁, hinvpow, hinvpow, hLB_def]
        gcongr
        · exact hτ _ hs₀ z hz₀ hz₁
        · exact hτ _ ht z hz₀ hz₁
  have hupper : -((UB : ℝ≥0∞) : EReal) ≤
      TauCeti.renyiEntropy N' m ((η : ProbabilityMeasure X) : Measure X) := by
    rcases hN'1.eq_or_lt with hN1 | hN1
    · subst hN1
      have h1 := TauCeti.neg_rpow_mul_rpow_le_renyiEntropy (m := m)
        (μ := ((η : ProbabilityMeasure X) : Measure X)) le_rfl (A := Set.univ) (by simp)
      refine le_trans ?_ h1
      rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
      simp only [measure_univ, ENNReal.one_rpow, one_mul, hUB_def, inv_one, ENNReal.rpow_one,
        sub_self, mul_zero, Real.rpow_zero, ENNReal.ofReal_one]
      exact le_add_self
    · rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow hN1, EReal.neg_le_neg_iff,
        EReal.coe_ennreal_le_coe_ennreal_iff]
      set A := roughIntermediateSet t ζ A₀ A₁
      have hAmeas : MeasurableSet A := (isClosed_roughIntermediateSet hA₀ hA₁ t ζ).measurableSet
      have hq0 : 0 ≤ 1 - N'⁻¹ := (sub_pos.2 (inv_lt_one_of_one_lt₀ hN1)).le
      refine (lintegral_rnDeriv_rpow_le_split m _ hN1 hAmeas).trans ?_
      have hηA : ((η : ProbabilityMeasure X) : Measure X) A ^ (1 - N'⁻¹) ≤ 1 :=
        ENNReal.rpow_le_one prob_le_one hq0
      have hmAc : m Aᶜ ^ N'⁻¹ ≤ 1 := ENNReal.rpow_le_one prob_le_one (inv_nonneg.mpr hN'0.le)
      have hηAc : ((η : ProbabilityMeasure X) : Measure X) Aᶜ ^ (1 - N'⁻¹) ≤
          ENNReal.ofReal ((σ / ζ) ^ (2 * (1 - N'⁻¹))) := by
        have hmk := measure_compl_roughIntermediateSet_le_of_sq_le hσ0 ht hζ0 hA₀ hA₁ hc₀ hc₁
          hstrong_σ
        calc ((η : ProbabilityMeasure X) : Measure X) Aᶜ ^ (1 - N'⁻¹)
            ≤ ENNReal.ofReal ((σ / ζ) ^ 2) ^ (1 - N'⁻¹) := ENNReal.rpow_le_rpow hmk hq0
          _ = ENNReal.ofReal ((σ / ζ) ^ (2 * (1 - N'⁻¹))) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0, Real.rpow_mul
                (div_nonneg hσ0 hζ0.le), Real.rpow_two]
      calc m A ^ N'⁻¹ * ((η : ProbabilityMeasure X) : Measure X) A ^ (1 - N'⁻¹) +
            m Aᶜ ^ N'⁻¹ * ((η : ProbabilityMeasure X) : Measure X) Aᶜ ^ (1 - N'⁻¹)
          ≤ m A ^ N'⁻¹ * 1 + 1 * ENNReal.ofReal ((σ / ζ) ^ (2 * (1 - N'⁻¹))) := by
            gcongr
        _ = UB := by rw [mul_one, one_mul]
  have hfinal := hupper.trans hSN
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at hfinal
  exact hlower.trans hfinal

/-- **Theorem 7(4) (`thm_lambda_rough_brunn_minkowski`), real-valued form**:
under strong `RoughLambdaCDsGen M Λ h K N` (`1 ≤ Λ`, `0 ≤ h`, `1 ≤ N`, `m(M) = 1`),
for compact `A₀, A₁` with positive mass, `t ∈ [0, 1]`, `N' ≥ N`, and `ζ > σ_{Λ, h}(A₀, A₁; t)`,
both distortion coefficients are finite and
`τ_{K, N'}^{(1-t)}(Θ_{Λ, h}) m(A₀)^{1/N'} + τ_{K, N'}^{(t)}(Θ_{Λ, h}) m(A₁)^{1/N'} ≤
  m(A_t^ζ)^{1/N'} + (σ_{Λ, h} / ζ)^{2(1 - 1/N')}`. -/
theorem thm_lambda_rough_brunn_minkowski (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference]
    {Λ h K N : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hN : 1 ≤ N)
    (hCDs : RoughLambdaCDsGen M Λ h K N)
    {A₀ A₁ : Set X} (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    (hm₀ : M.reference A₀ ≠ 0) (hm₁ : M.reference A₁ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {N' : ℝ} (hN' : N ≤ N')
    {ζ : ℝ} (hζ : sigmaLambda Λ h t A₀ A₁ < ζ) :
    TauCeti.distortionTau K N' (1 - t) (roughThetaLambdaSet K Λ h A₀ A₁) ≠ ∞ ∧
      TauCeti.distortionTau K N' t (roughThetaLambdaSet K Λ h A₀ A₁) ≠ ∞ ∧
      (TauCeti.distortionTau K N' (1 - t) (roughThetaLambdaSet K Λ h A₀ A₁)).toReal *
          (M.reference A₀).toReal ^ (1 / N') +
        (TauCeti.distortionTau K N' t (roughThetaLambdaSet K Λ h A₀ A₁)).toReal *
          (M.reference A₁).toReal ^ (1 / N') ≤
        (M.reference (roughIntermediateSet t ζ A₀ A₁)).toReal ^ (1 / N') +
          (sigmaLambda Λ h t A₀ A₁ / ζ) ^ (2 * (1 - 1 / N')) := by
  have hBM := thm_lambda_rough_brunn_minkowski_ennreal M hΛ hh hN hCDs hA₀ hA₁ hm₀ hm₁ ht hN' hζ
  have hN'0 : 0 < N' := one_pos.trans_le (hN.trans hN')
  have hσ0 : 0 ≤ sigmaLambda Λ h t A₀ A₁ := sigmaLambda_nonneg Λ h t A₀ A₁
  have hζ0 : 0 < ζ := lt_of_le_of_lt hσ0 hζ
  set A := roughIntermediateSet t ζ A₀ A₁
  set Θ := roughThetaLambdaSet K Λ h A₀ A₁
  have ha_fin : M.reference A ^ N'⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hN'0.le) (measure_ne_top _ _)
  have hb_fin : ENNReal.ofReal ((sigmaLambda Λ h t A₀ A₁ / ζ) ^ (2 * (1 - N'⁻¹))) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  have hrhs_fin : M.reference A ^ N'⁻¹ +
      ENNReal.ofReal ((sigmaLambda Λ h t A₀ A₁ / ζ) ^ (2 * (1 - N'⁻¹))) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ha_fin, hb_fin⟩
  have hlhs_fin := ne_top_of_le_ne_top hrhs_fin hBM
  obtain ⟨ht1_fin, ht2_fin⟩ := ENNReal.add_ne_top.mp hlhs_fin
  have hm₀_pow_ne : M.reference A₀ ^ N'⁻¹ ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hm₀) (measure_ne_top _ _)).ne'
  have hm₁_pow_ne : M.reference A₁ ^ N'⁻¹ ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hm₁) (measure_ne_top _ _)).ne'
  have hτ₀_fin : TauCeti.distortionTau K N' (1 - t) Θ ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_mul hm₀_pow_ne] at ht1_fin
    exact ht1_fin rfl
  have hτ₁_fin : TauCeti.distortionTau K N' t Θ ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_mul hm₁_pow_ne] at ht2_fin
    exact ht2_fin rfl
  refine ⟨hτ₀_fin, hτ₁_fin, ?_⟩
  have hreal := ENNReal.toReal_mono hrhs_fin hBM
  rw [ENNReal.toReal_add ht1_fin ht2_fin, ENNReal.toReal_add ha_fin hb_fin,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (div_nonneg hσ0 hζ0.le) _), ← one_div] at hreal
  exact hreal

end LambdaBrunnMinkowski

/-! ### 7. Bundled Master Theorem for General $\Lambda \ge 1$
(`thm_BS_B_positive_consequences_lambda`) -/

section BundledLambdaConsequences

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **Theorem 7(1)–(4) (`thm:BS-B-positive-consequences`, `PositiveRoughRicciPolytopes-2026.tex`
L520–540)** at general multiplicative-additive scale `Λ ≥ 1`, `h > 0` (and `0 ≤ h`), without
compactness or finiteness hypotheses. -/
theorem thm_BS_B_positive_consequences_lambda (M : TauCeti.MetricMeasureSpace X) :
    -- (1) Multiplicative-additive Talagrand inequality (including `m, ν ∈ P_2^{ac}`)
    (∀ [IsProbabilityMeasure M.reference] {Λ h K : ℝ}, 1 ≤ Λ → 0 ≤ h → 0 < K →
      RoughLambdaCurvP2 M Λ h K →
      ∀ (ν : Measure X) [IsProbabilityMeasure ν],
        TauCeti.boltzmannEntropy M.reference ν ≠ ⊤ →
        TauCeti.HasFiniteMoment 2 M.reference ∧
          TauCeti.HasFiniteMoment 2 ν ∧
          Λ * perturbedWassersteinLambdaPlus Λ h ν M.reference ≤
            Λ * Real.sqrt (2 * (TauCeti.boltzmannEntropy M.reference ν).toReal / K)) ∧
    -- (2) Multiplicative-additive Marton concentration & Gaussian bound
    (∀ [IsProbabilityMeasure M.reference] {Λ h K : ℝ}, 1 ≤ Λ → 0 ≤ h → 0 < K →
      RoughLambdaCurvP2 M Λ h K →
      (∀ {A : Set X}, MeasurableSet A → 1 / 2 ≤ (M.reference A).toReal → ∀ r : ℝ,
        1 - (M.reference (Metric.thickening r A)).toReal ≤
          Real.exp (-(K / (2 * Λ ^ 2)) *
            (max 0 (r - 2 * (Λ * h) - Λ * Real.sqrt (2 * Real.log 2 / K))) ^ 2)) ∧
      (∀ {r : ℝ}, 2 * Λ * Real.sqrt (2 * Real.log 2 / K) + 4 * Λ * h ≤ r →
        roughConcentrationFn M r ≤ Real.exp (-K * r ^ 2 / (8 * Λ ^ 2)))) ∧
    -- (3) Multiplicative-additive Bobkov–Götze Lipschitz MGF bound
    (∀ [IsProbabilityMeasure M.reference] {Λ h K : ℝ}, 1 ≤ Λ → 0 ≤ h → 0 < K →
      RoughLambdaCurvP2 M Λ h K →
      ∀ {φ : X → ℝ} {L : ℝ}, 0 ≤ L → (∀ x y : X, |φ x - φ y| ≤ L * dist x y) →
      ∀ {ξ : ℝ}, 0 < ξ →
        Integrable (fun x ↦ Real.exp (ξ * φ x)) M.reference ∧
        ∫ x, Real.exp (ξ * φ x) ∂M.reference ≤
          Real.exp (ξ * ∫ x, φ x ∂M.reference + Λ ^ 2 * ξ ^ 2 * L ^ 2 / (2 * K) +
            Λ * h * ξ * L)) ∧
    -- (4) Strong (Λ, h)-rough Brunn–Minkowski inequality
    (∀ [IsProbabilityMeasure M.reference] {Λ h K N : ℝ}, 1 ≤ Λ → 0 ≤ h → 1 ≤ N →
      RoughLambdaCDsGen M Λ h K N →
      ∀ {A₀ A₁ : Set X}, IsCompact A₀ → IsCompact A₁ →
      M.reference A₀ ≠ 0 → M.reference A₁ ≠ 0 →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {N' : ℝ}, N ≤ N' →
      ∀ {ζ : ℝ}, sigmaLambda Λ h t A₀ A₁ < ζ →
        (TauCeti.distortionTau K N' (1 - t) (roughThetaLambdaSet K Λ h A₀ A₁)).toReal *
            (M.reference A₀).toReal ^ (1 / N') +
          (TauCeti.distortionTau K N' t (roughThetaLambdaSet K Λ h A₀ A₁)).toReal *
            (M.reference A₁).toReal ^ (1 / N') ≤
          (M.reference (roughIntermediateSet t ζ A₀ A₁)).toReal ^ (1 / N') +
            (sigmaLambda Λ h t A₀ A₁ / ζ) ^ (2 * (1 - 1 / N'))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ hΛ hh hK hCurv ν _ hE
    exact thm_lambda_rough_talagrand M hΛ hh hK hCurv ν hE
  · intro _ _ _ _ hΛ hh hK hCurv
    exact ⟨fun hA hA2 r ↦ thm_lambda_rough_concentration M hΛ hh hK hCurv hA hA2 r,
      fun hr ↦ roughConcentrationFn_le_exp_lambda M hΛ hh hK hCurv hr⟩
  · intro _ _ _ _ hΛ hh hK hCurv _ _ hL hφ _ hξ
    exact thm_lambda_rough_lipschitz_mgf M hΛ hh hK hCurv hL hφ hξ
  · intro _ _ _ _ _ hΛ hh hN hCDs _ _ hA₀ hA₁ hm₀ hm₁ _ ht _ hN' _ hζ
    exact (thm_lambda_rough_brunn_minkowski M hΛ hh hN hCDs hA₀ hA₁ hm₀ hm₁ ht hN' hζ).2.2

end BundledLambdaConsequences

end RoughRicciPolytopes

end
