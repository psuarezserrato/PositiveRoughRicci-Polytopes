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

public import RoughRicciPolytopes.RoughTransport.LambdaPositiveConsequences
public import RoughRicciPolytopes.RoughTransport.DiscretizationStability
public import RoughRicciPolytopes.SphereCD.SphericalMetricMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.DisplacementConvexity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Geodesic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry

/-!
# Weak-Roughness & Logarithmic Bonnet–Myers Theorems (`P2-W1`)

This module formalizes Theorems 7(5) and 8 and Remark 2 of
`PositiveRoughRicciPolytopes-2026.tex` (`L572–649`):

1. **Theorem 7(5) — Weak-Roughness $(\Lambda, h)$ Bonnet–Myers** (`thm_weak_lambda_bonnet_myers`):
   eliminates strong roughness $h_s$ whenever $m(M) < \infty$, proving
   $\operatorname{diam}(\operatorname{supp} m) \le \Lambda(\pi\sqrt{(N - 1)/K} + h)$
   for all $\Lambda > 0$, $h \ge 0$, $K > 0$, $N \ge 1$, together with the finite-space
   $\arcsin$ strict sharpening (`thm_weak_lambda_bonnet_myers_finite_arcsin`).
2. **Remark 2 — Necessity of Finite Measure on Bounded Sets**
   (`rem_locally_finite_bm_counterexample`): $(\mathbf{N}, d_D, \mathrm{count})$ is a complete,
   separable, locally finite metric-measure space satisfying strong $(1, \frac{3}{4} D)$-CD$(K, N)$
   whose closed balls of radius $D$ have infinite measure and whose support diameter exceeds the
   Bonnet–Myers threshold.
3. **Theorem 8 — Logarithmic-Mass Bonnet–Myers under `RoughLambdaCurv`**
   (`thm_logarithmic_bonnet_myers`):
   - Part (1): $\operatorname{diam}(V, d) \le \Lambda(\sqrt{(8/K)\log(1/m_{\min})} + h)$;
   - Part (2): asymptotic $\sqrt{8}$ sharpness via equal-mass quantile discretizations of
     truncated 1D Gaussian measures (`CurvatureDimensionInfinity K` + partition discretization
     stability);
   - Part (3): exact finite-vs.-infinite crossover $1/m_{\min} < \exp(\pi^2(N - 1)/8)$.
-/

@[expose] public section

namespace RoughRicciPolytopes

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

/-! ### 0. Weak-Roughness $(\Lambda, h)$ CD Predicate & T0 Algebraic Helpers -/

section WeakAndLogHelpers

-- tier: T0
theorem weak_bm_gap_pos {d Λ B h : ℝ} (hΛ : 0 < Λ) (hlt : Λ * (B + h) < d) :
    0 < (d - Λ * (B + h)) / 4 := by
  have _ := hΛ
  linarith

-- tier: T0
theorem weak_bm_theta_gt_of_dist_balls {K Λ d₀₁ dz₀ dz₁ dzz B h δ : ℝ}
    (hΛ : 0 < Λ) (hK : 0 < K) (hz₀ : dz₀ < δ) (hz₁ : dz₁ < δ)
    (htri : d₀₁ ≤ dz₀ + dzz + dz₁) (hgap : Λ * (B + h) + 3 * δ < d₀₁) :
    B + δ / Λ < thetaLambda K Λ h dzz := by
  rw [thetaLambda_of_nonneg hK.le]
  refine lt_max_of_lt_right ?_
  have h1 : Λ * B + Λ * h + δ < dzz := by nlinarith
  have h2 : B + δ / Λ < Λ⁻¹ * dzz - h := by
    rw [inv_mul_eq_div]
    have hmul : Λ * (B + δ / Λ) < Λ * (dzz / Λ - h) := by
      have hlhs : Λ * (B + δ / Λ) = Λ * B + δ := by field_simp [hΛ.ne']
      have hrhs : Λ * (dzz / Λ - h) = dzz - Λ * h := by field_simp [hΛ.ne']
      linarith
    linarith [mul_lt_mul_iff_right₀ hΛ |>.mp hmul]
  exact h2

-- tier: T0
theorem weak_bm_eps_pos {K Λ δ : ℝ} (hK : 0 < K) (hΛ : 0 < Λ) (hδ : 0 < δ) :
    0 < K * (δ / (2 * Λ * Real.pi)) ^ 2 := by
  positivity

-- tier: T0
theorem weak_bm_eps_calc {K Λ δ : ℝ} (hK : 0 < K) (hΛ : 0 < Λ) (hδ : 0 < δ) :
    Real.pi * Real.sqrt ((1 + K * (δ / (2 * Λ * Real.pi)) ^ 2 - 1) / K) = δ / (2 * Λ) := by
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hK.ne', Real.sqrt_sq (by positivity)]
  field_simp [hΛ.ne', Real.pi_pos.ne']

-- tier: T0
theorem weak_bm_arcsin_cos_trig {N m_min m_V c : ℝ}
    (hN : 1 < N) (hm_min : 0 < m_min) (hm_V : 0 < m_V) (hc : 0 < c)
    (hle : m_min ^ N⁻¹ / m_V ^ N⁻¹ ≤ c ^ (1 - N⁻¹)) :
    (m_min / m_V) ^ (1 / (N - 1)) ≤ c := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hN1 : 0 < N - 1 := sub_pos.mpr hN
  have hratio : 0 < m_min / m_V := div_pos hm_min hm_V
  have hexp : 0 < N / (N - 1) := div_pos hN0 hN1
  have hlhs : (m_min ^ N⁻¹ / m_V ^ N⁻¹) ^ (N / (N - 1)) = (m_min / m_V) ^ (1 / (N - 1)) := by
    rw [← Real.div_rpow hm_min.le hm_V.le, ← Real.rpow_mul hratio.le]
    congr 1
    field_simp [hN0.ne', hN1.ne']
  have hrhs : (c ^ (1 - N⁻¹)) ^ (N / (N - 1)) = c := by
    rw [← Real.rpow_mul hc.le]
    have h1 : (1 - N⁻¹) * (N / (N - 1)) = 1 := by
      field_simp [hN0.ne', hN1.ne']
    rw [h1, Real.rpow_one]
  rw [← hlhs, ← hrhs]
  exact Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hm_min.le _) (Real.rpow_nonneg hm_V.le _))
    hle hexp.le

-- tier: T0
theorem weak_bm_arcsin_dist_alg {Λ h K N θ ω A : ℝ}
    (hΛ : 0 < Λ) (hK : 0 < K) (hN : 1 < N)
    (hω_eq : ω = θ * Real.sqrt (K / (N - 1)))
    (hω_bound : ω ≤ Real.pi - 2 * Real.arcsin A) :
    Λ * (θ + h) ≤ Λ * (Real.sqrt ((N - 1) / K) * (Real.pi - 2 * Real.arcsin A) + h) := by
  have hN1 : 0 < N - 1 := sub_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt (K / (N - 1)) := Real.sqrt_pos.mpr (div_pos hK hN1)
  have hinv : (Real.sqrt (K / (N - 1)))⁻¹ = Real.sqrt ((N - 1) / K) := by
    rw [← Real.sqrt_inv (K / (N - 1)), inv_div]
  have hθ_le : θ ≤ Real.sqrt ((N - 1) / K) * (Real.pi - 2 * Real.arcsin A) := by
    calc θ = ω * (Real.sqrt (K / (N - 1)))⁻¹ := by
          rw [hω_eq, mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one]
      _ = Real.sqrt ((N - 1) / K) * ω := by rw [hinv, mul_comm]
      _ ≤ Real.sqrt ((N - 1) / K) * (Real.pi - 2 * Real.arcsin A) :=
        mul_le_mul_of_nonneg_left hω_bound (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (add_le_add hθ_le le_rfl) hΛ.le

-- tier: T0
theorem weak_bm_arcsin_strict_alg {Λ h K N A : ℝ}
    (hΛ : 0 < Λ) (hK : 0 < K) (hN : 1 < N) (hA : 0 < Real.arcsin A) :
    Λ * (Real.sqrt ((N - 1) / K) * (Real.pi - 2 * Real.arcsin A) + h) <
      Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h) := by
  have hN1 : 0 < N - 1 := sub_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt ((N - 1) / K) := Real.sqrt_pos.mpr (div_pos hN1 hK)
  refine mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le ?_ le_rfl) hΛ
  rw [mul_comm Real.pi]
  refine mul_lt_mul_of_pos_left ?_ hsq_pos
  linarith

-- tier: T0
theorem weak_bm_finite_trivial_le {d Λ h K N A : ℝ}
    (hΛ : 0 < Λ) (hK : 0 < K) (hN : 1 ≤ N)
    (hd : d ≤ Λ * h) (hA : Real.arcsin A ≤ Real.pi / 2) :
    d ≤ Λ * (Real.sqrt ((N - 1) / K) * (Real.pi - 2 * Real.arcsin A) + h) := by
  have _ := hK
  have _ := hN
  have h1 : 0 ≤ Real.sqrt ((N - 1) / K) * (Real.pi - 2 * Real.arcsin A) :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have h2 : Λ * h ≤ Λ * (Real.sqrt ((N - 1) / K) * (Real.pi - 2 * Real.arcsin A) + h) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h1) hΛ.le
  linarith

end WeakAndLogHelpers

/-! ### 1. Theorem 7(5): Weak-Roughness $(\Lambda, h)$ Bonnet–Myers Theorem -/

section WeakLambdaBonnetMyers

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- Weak $(\Lambda, h)$-rough curvature-dimension condition `RoughLambdaCDWeak M Λ h K N`
(`def:lambda-h-CD` in `PositiveRoughRicciPolytopes-2026.tex`, eliminating both strong roughness
$h_s$ and boundedness of the midpoint support $\operatorname{supp} \eta_t$). -/
def RoughLambdaCDWeak (M : TauCeti.MetricMeasureSpace X) (Λ h K N : ℝ) : Prop :=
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
          IsLambdaRoughIntermediate Λ h μ₀ μ₁ t η ∧
          ∀ N' ≥ N,
            TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
              -((∫⁻ z,
                  (TauCeti.distortionTau K N' (1 - t) (thetaLambda K Λ h (dist z.1 z.2)) *
                    ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv
                      M.reference z.1 ^ (-N'⁻¹) +
                   TauCeti.distortionTau K N' t (thetaLambda K Λ h (dist z.1 z.2)) *
                    ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv
                      M.reference z.2 ^ (-N'⁻¹))
                  ∂q) : EReal)

/-- `RoughLambdaCDGen` implies `RoughLambdaCDWeak`. -/
theorem RoughLambdaCDGen.toWeak {M : TauCeti.MetricMeasureSpace X} {Λ h K N : ℝ}
    (hCD : RoughLambdaCDGen M Λ h K N) :
    RoughLambdaCDWeak M Λ h K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq, fun t ht ↦ ?_⟩
  obtain ⟨η, hacη, -, hmid, hS⟩ := hall t ht
  exact ⟨η, hacη, hmid, hS⟩

/-- Pairwise **Weak-Roughness $(\Lambda, h)$ Bonnet–Myers** (Theorem 7(5)):
under `RoughLambdaCDWeak M Λ h K N` with `0 < Λ`, `0 ≤ h`, `0 < K`, `1 ≤ N`, and finite total
mass `M.reference Set.univ < ∞` (no strong roughness $h_s$ and no bounded midpoint assumption),
every `x₀, x₁ ∈ M.support` satisfies `dist x₀ x₁ ≤ Λ * (π * √((N - 1) / K) + h)`. -/
theorem thm_weak_lambda_bonnet_myers_weak_dist_le
    (M : TauCeti.MetricMeasureSpace X)
    {Λ h K N : ℝ} (hΛ : 0 < Λ) (hh : 0 ≤ h) (hK : 0 < K) (hN : 1 ≤ N)
    (hm_fin : M.reference Set.univ < ∞)
    (hCD : RoughLambdaCDWeak M Λ h K N)
    {x₀ x₁ : X} (hx₀ : x₀ ∈ M.support) (hx₁ : x₁ ∈ M.support) :
    dist x₀ x₁ ≤ Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h) := by
  have _ := hh
  set B := Real.pi * Real.sqrt ((N - 1) / K) with hB_def
  by_contra! hlt
  set δ := (dist x₀ x₁ - Λ * (B + h)) / 4 with hδ_def
  have hδ : 0 < δ := weak_bm_gap_pos hΛ hlt
  have hgap : Λ * (B + h) + 3 * δ < dist x₀ x₁ := by
    rw [hδ_def]
    linarith
  have hball_pos {z : X} (hz : z ∈ M.support) : M.reference (Metric.ball z δ) ≠ 0 :=
    ((M.mem_support_iff z).mp hz _ (Metric.ball_mem_nhds z hδ)).ne'
  have hball_fin (z : X) : M.reference (Metric.ball z δ) ≠ ∞ :=
    (M.finite_bounded _ Metric.isBounded_ball).ne
  obtain ⟨μ₀, hμ₀, hb₀, hac₀⟩ :=
    TauCeti.WassersteinSpace.exists_coe_eq_cond (p := 2) measurableSet_ball
      Metric.isBounded_ball (hball_pos hx₀) (hball_fin x₀)
  obtain ⟨μ₁, hμ₁, hb₁, hac₁⟩ :=
    TauCeti.WassersteinSpace.exists_coe_eq_cond (p := 2) measurableSet_ball
      Metric.isBounded_ball (hball_pos hx₁) (hball_fin x₁)
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨η, -, -, hS⟩ := hall (1 / 2) ht
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  obtain ⟨N', hNN', hN'1, hcrit⟩ :
      ∃ N' : ℝ, N ≤ N' ∧ 1 < N' ∧ Real.pi * Real.sqrt ((N' - 1) / K) < B + δ / Λ := by
    rcases lt_or_eq_of_le hN with hN_gt | rfl
    · refine ⟨N, le_rfl, hN_gt, ?_⟩
      linarith [div_pos hδ hΛ]
    · set ε := K * (δ / (2 * Λ * Real.pi)) ^ 2 with hε_def
      have hε : 0 < ε := weak_bm_eps_pos hK hΛ hδ
      refine ⟨1 + ε, by linarith, by linarith, ?_⟩
      have hB0 : B = 0 := by simp [hB_def]
      rw [hB0, zero_add, hε_def, weak_bm_eps_calc hK hΛ hδ]
      have hhalf : δ / (2 * Λ) < δ / Λ := by
        rw [div_lt_div_iff₀ (by positivity) hΛ]
        nlinarith
      exact hhalf
  have hS_N' := hS N' hNN'
  have hη_compl : ((η : ProbabilityMeasure X) : Measure X)
      (((η : ProbabilityMeasure X) : Measure X).support)ᶜ = 0 :=
    Measure.measure_compl_support
  have hm_supp : M.reference ((η : ProbabilityMeasure X) : Measure X).support ≠ ∞ :=
    ((measure_mono (Set.subset_univ _)).trans_lt hm_fin).ne
  refine TauCeti.renyiEntropy_ne_bot_of_measure_compl_eq_zero hN'1.le hη_compl hm_supp
    (le_bot_iff.mp (hS_N'.trans_eq ?_))
  rw [EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]
  have hae₀ : ∀ᵐ z ∂q, z.1 ∈ Metric.ball x₀ δ ∧
      ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 < ∞ :=
    hq.measurePreserving_fst.quasiMeasurePreserving.ae
      ((hμ₀ ▸ ae_cond_mem measurableSet_ball).and (hac₀.ae_le (Measure.rnDeriv_lt_top _ _)))
  have hae₁ : ∀ᵐ z ∂q, z.2 ∈ Metric.ball x₁ δ :=
    hq.measurePreserving_snd.quasiMeasurePreserving.ae (hμ₁ ▸ ae_cond_mem measurableSet_ball)
  rw [lintegral_congr_ae (g := fun _ ↦ (∞ : ℝ≥0∞)) ?_, lintegral_const, measure_univ, mul_one]
  filter_upwards [hae₀, hae₁] with z ⟨hz₀, hρ⟩ hz₁
  rw [Metric.mem_ball, dist_comm] at hz₀
  rw [Metric.mem_ball] at hz₁
  have htri : dist x₀ x₁ ≤ dist x₀ z.1 + dist z.1 z.2 + dist z.2 x₁ :=
    dist_triangle4 x₀ z.1 z.2 x₁
  have hθ : Real.pi * Real.sqrt ((N' - 1) / K) < thetaLambda K Λ h (dist z.1 z.2) :=
    hcrit.trans (weak_bm_theta_gt_of_dist_balls hΛ hK hz₀ hz₁ htri hgap)
  have hN'0 : 0 < N' := zero_lt_one.trans hN'1
  have hne : ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨-, hneg⟩ | ⟨htop, -⟩)
    · linarith [inv_pos.mpr hN'0]
    · exact hρ.ne htop
  rw [TauCeti.distortionTau_eq_top_of_lt hK hθ, ENNReal.top_mul hne, top_add]

/-- **Weak-Roughness $(\Lambda, h)$ Bonnet–Myers Theorem** (`thm_weak_lambda_bonnet_myers_of_weak`,
from `RoughLambdaCDWeak` + `M.reference Set.univ < ∞`). -/
theorem thm_weak_lambda_bonnet_myers_of_weak
    (M : TauCeti.MetricMeasureSpace X)
    {Λ h K N : ℝ} (hΛ : 0 < Λ) (hh : 0 ≤ h) (hK : 0 < K) (hN : 1 ≤ N)
    (hm_fin : M.reference Set.univ < ∞)
    (hCD : RoughLambdaCDWeak M Λ h K N) :
    Bornology.IsBounded M.support ∧
      Metric.diam M.support ≤ Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h) := by
  have hnonneg : 0 ≤ Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h) :=
    mul_nonneg hΛ.le (add_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)) hh)
  refine ⟨Metric.isBounded_iff.mpr ⟨_, fun _ hx₀ _ hx₁ ↦
      thm_weak_lambda_bonnet_myers_weak_dist_le M hΛ hh hK hN hm_fin hCD hx₀ hx₁⟩,
    Metric.diam_le_of_forall_dist_le hnonneg fun _ hx₀ _ hx₁ ↦
      thm_weak_lambda_bonnet_myers_weak_dist_le M hΛ hh hK hN hm_fin hCD hx₀ hx₁⟩

/-- **Weak-Roughness $(\Lambda, h)$ Bonnet–Myers Theorem** (Theorem 7(5),
`thm_weak_lambda_bonnet_myers`): under weak `RoughLambdaCDGen M Λ h K N` with `0 < Λ`, `0 ≤ h`,
`0 < K`, `1 ≤ N`, and finite total measure `M.reference Set.univ < ∞`, `M.support` is bounded and
`Metric.diam M.support ≤ Λ * (π * √((N - 1) / K) + h)`. -/
theorem thm_weak_lambda_bonnet_myers
    (M : TauCeti.MetricMeasureSpace X)
    {Λ h K N : ℝ} (hΛ : 0 < Λ) (hh : 0 ≤ h) (hK : 0 < K) (hN : 1 ≤ N)
    (hm_fin : M.reference Set.univ < ∞)
    (hCD : RoughLambdaCDGen M Λ h K N) :
    Bornology.IsBounded M.support ∧
      Metric.diam M.support ≤ Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h) :=
  thm_weak_lambda_bonnet_myers_of_weak M hΛ hh hK hN hm_fin hCD.toWeak

/-- Specialization at `Λ = 1`: weak `RoughCD` with `m(M) < ∞` obeys the exact same Bonnet–Myers
bound `diam(supp m) ≤ π * √((N - 1) / K) + h` without strong roughness `h_s`. -/
theorem thm_weak_bonnet_myers_one
    (M : TauCeti.MetricMeasureSpace X)
    {h K N : ℝ} (hh : 0 ≤ h) (hK : 0 < K) (hN : 1 ≤ N)
    (hm_fin : M.reference Set.univ < ∞)
    (hCD : RoughLambdaCDWeak M 1 h K N) :
    Bornology.IsBounded M.support ∧
      Metric.diam M.support ≤ Real.pi * Real.sqrt ((N - 1) / K) + h := by
  simpa using thm_weak_lambda_bonnet_myers_of_weak M one_pos hh hK hN hm_fin hCD

/-- **Finite-Space `arcsin` Strict Bonnet–Myers Sharpening** (Theorem 7(5),
`PositiveRoughRicciPolytopes-2026.tex` L581–588): on a discrete metric-measure space where
every point of `M.support` has mass `≥ m_min > 0` and `M.reference Set.univ < ∞`, under
`RoughLambdaCDWeak M Λ h K N` with `1 < N`, any two distinct points `x₀, x₁ ∈ M.support`
satisfy the quantitative `arcsin` improvement
`dist x₀ x₁ ≤ Λ * (√((N - 1) / K) * (π - 2 * arcsin ((m_min / m(V)) ^ (1 / (N - 1)))) + h)`
and therefore the strict bound `dist x₀ x₁ < Λ * (π * √((N - 1) / K) + h)`. -/
theorem thm_weak_lambda_bonnet_myers_finite_arcsin
    (M : TauCeti.MetricMeasureSpace X)
    {Λ h K N m_min : ℝ} (hΛ : 0 < Λ) (hh : 0 ≤ h) (hK : 0 < K) (hN : 1 < N)
    (hm_fin : M.reference Set.univ < ∞)
    (hm_min : 0 < m_min) (hm_lb : ∀ x ∈ M.support, m_min ≤ (M.reference {x}).toReal)
    (hCD : RoughLambdaCDWeak M Λ h K N)
    {x₀ x₁ : X} (hx₀ : x₀ ∈ M.support) (hx₁ : x₁ ∈ M.support) (hne : x₀ ≠ x₁) :
    let m_V := (M.reference Set.univ).toReal
    let A := (m_min / m_V) ^ (1 / (N - 1))
    dist x₀ x₁ ≤ Λ * (Real.sqrt ((N - 1) / K) * (Real.pi - 2 * Real.arcsin A) + h) ∧
      dist x₀ x₁ < Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h) := by
  have _ := hh
  dsimp only
  set m := M.reference
  set m_V := (m Set.univ).toReal
  set A := (m_min / m_V) ^ (1 / (N - 1))
  have hm₀_pos : m {x₀} ≠ 0 := by
    intro h0
    have h1 := hm_lb x₀ hx₀
    simp only [h0, ENNReal.toReal_zero] at h1
    linarith
  have hm₁_pos : m {x₁} ≠ 0 := by
    intro h0
    have h1 := hm_lb x₁ hx₁
    simp only [h0, ENNReal.toReal_zero] at h1
    linarith
  have hm₀_fin : m {x₀} ≠ ∞ := (M.finite_bounded _ Bornology.isBounded_singleton).ne
  have hm₁_fin : m {x₁} ≠ ∞ := (M.finite_bounded _ Bornology.isBounded_singleton).ne
  have hsum_le : m {x₀} + m {x₁} ≤ m Set.univ := by
    have hdisj : Disjoint ({x₀} : Set X) {x₁} := Set.disjoint_singleton.mpr hne
    calc m {x₀} + m {x₁}
        = m ({x₀} ∪ {x₁}) :=
          (measure_union hdisj (measurableSet_singleton x₁)).symm
      _ ≤ m Set.univ := measure_mono (Set.subset_univ _)
  have hm_sum_real : m_min + m_min ≤ m_V := by
    have h1 : (m {x₀} + m {x₁}).toReal ≤ m_V := ENNReal.toReal_mono hm_fin.ne hsum_le
    rw [ENNReal.toReal_add hm₀_fin hm₁_fin] at h1
    linarith [hm_lb x₀ hx₀, hm_lb x₁ hx₁]
  have hmV_pos : 0 < m_V := by linarith
  have hratio_pos : 0 < m_min / m_V := div_pos hm_min hmV_pos
  have hratio_lt : m_min / m_V < 1 := by
    rw [div_lt_one hmV_pos]
    linarith
  have hN1 : 0 < N - 1 := sub_pos.mpr hN
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hratio_pos _
  have hA_lt : A < 1 := Real.rpow_lt_one hratio_pos.le hratio_lt (div_pos one_pos hN1)
  have harcsin_pos : 0 < Real.arcsin A := Real.arcsin_pos.mpr hA_pos
  have harcsin_le : Real.arcsin A ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two A
  have hstrict :
      Λ * (Real.sqrt ((N - 1) / K) * (Real.pi - 2 * Real.arcsin A) + h) <
        Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h) :=
    weak_bm_arcsin_strict_alg hΛ hK hN harcsin_pos
  suffices hmain : dist x₀ x₁ ≤ Λ * (Real.sqrt ((N - 1) / K) * (Real.pi - 2 * Real.arcsin A) + h) by
    exact ⟨hmain, hmain.trans_lt hstrict⟩
  by_cases htriv : dist x₀ x₁ ≤ Λ * h
  · exact weak_bm_arcsin_trivial_aux hΛ hK hN.le htriv harcsin_le
  push Not at htriv
  obtain ⟨μ₀, hμ₀, hb₀, hac₀⟩ :=
    TauCeti.WassersteinSpace.exists_coe_eq_cond (p := 2) (measurableSet_singleton x₀)
      Bornology.isBounded_singleton hm₀_pos hm₀_fin
  obtain ⟨μ₁, hμ₁, hb₁, hac₁⟩ :=
    TauCeti.WassersteinSpace.exists_coe_eq_cond (p := 2) (measurableSet_singleton x₁)
      Bornology.isBounded_singleton hm₁_pos hm₁_fin
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨η, -, -, hS⟩ := hall (1 / 2) ht
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  have hS_N := hS N le_rfl
  have hη_compl : ((η : ProbabilityMeasure X) : Measure X)
      (((η : ProbabilityMeasure X) : Measure X).support)ᶜ = 0 :=
    Measure.measure_compl_support
  have hm_supp : m ((η : ProbabilityMeasure X) : Measure X).support ≠ ∞ :=
    ((measure_mono (Set.subset_univ _)).trans_lt hm_fin).ne
  have hη_ne_bot : TauCeti.renyiEntropy N m ((η : ProbabilityMeasure X) : Measure X) ≠ ⊥ :=
    TauCeti.renyiEntropy_ne_bot_of_measure_compl_eq_zero hN.le hη_compl hm_supp
  set θ := thetaLambda K Λ h (dist x₀ x₁) with hθ_def
  have hθ_eq : θ = Λ⁻¹ * dist x₀ x₁ - h := by
    rw [hθ_def, thetaLambda_of_nonneg hK.le, max_eq_right]
    rw [sub_nonneg, inv_mul_eq_div, le_div_iff₀ hΛ]
    linarith
  have hθ_pos : 0 < θ := by
    rw [hθ_eq, sub_pos, inv_mul_eq_div, lt_div_iff₀ hΛ]
    linarith
  have hθ_lt : K * θ ^ 2 < (N - 1) * Real.pi ^ 2 := by
    by_contra! hge
    refine hη_ne_bot (le_bot_iff.mp (hS_N.trans_eq ?_))
    rw [EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]
    have hae₀ : ∀ᵐ z ∂q, z.1 ∈ ({x₀} : Set X) ∧
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 < ∞ :=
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
    have hne_rn : ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 ^ (-N⁻¹) ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]
      rintro (⟨-, hneg⟩ | ⟨htop, -⟩)
      · linarith [inv_pos.mpr hN0]
      · exact hρ.ne htop
    have hz : dist z.1 z.2 = dist x₀ x₁ := by rw [hz₀, hz₁]
    rw [hz, ← hθ_def, TauCeti.distortionTau_eq_top_of_le hN hge, ENNReal.top_mul hne_rn, top_add]
  have hN0 : 0 < N := zero_lt_one.trans hN
  set ω := Real.sqrt (K * θ ^ 2 / (N - 1)) with hω_def
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos (mul_pos hK (sq_pos_of_pos hθ_pos)) hN1)
  have hω_lt : ω < Real.pi := by
    rw [hω_def, ← Real.sqrt_sq Real.pi_pos.le]
    exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_iff₀ hN1).mpr (by linarith))
  have hω_half_pos : 0 < ω / 2 := half_pos hω_pos
  have hω_half_lt : ω / 2 < Real.pi / 2 := div_lt_div_of_pos_right hω_lt two_pos
  have hcos_pos : 0 < Real.cos (ω / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hω_half_lt⟩
  have hsin_half_pos : 0 < Real.sin (ω / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hω_half_pos (by linarith)
  have hτ_eq : TauCeti.distortionTau K N (1 / 2) θ =
      ENNReal.ofReal ((1 / 2 : ℝ) * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹))) := by
    rw [TauCeti.distortionTau_of_one_lt hN hθ_lt,
      TauCeti.distortionSigma_of_pos (mul_pos hK (sq_pos_of_pos hθ_pos)) hθ_lt]
    have hmul_half : (1 / 2 : ℝ) * Real.sqrt (K * θ ^ 2 / (N - 1)) = ω / 2 := by
      rw [hω_def]; ring
    rw [hmul_half, ← hω_def, show Real.sin ω = 2 * Real.sin (ω / 2) * Real.cos (ω / 2) by
      simpa [two_mul] using Real.sin_two_mul (ω / 2)]
    have hdiv : Real.sin (ω / 2) / (2 * Real.sin (ω / 2) * Real.cos (ω / 2)) =
        (2 * Real.cos (ω / 2))⁻¹ := by
      field_simp [hsin_half_pos.ne', hcos_pos.ne']
    rw [hdiv, ENNReal.ofReal_rpow_of_pos (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [one_div]
    rw [Real.inv_rpow zero_le_two, Real.inv_rpow (by positivity),
      Real.mul_rpow zero_le_two hcos_pos.le, mul_inv,
      ← Real.rpow_neg zero_le_two, ← Real.rpow_neg hcos_pos.le, ← Real.rpow_neg zero_le_two,
      ← mul_assoc, ← Real.rpow_add two_pos, show -N⁻¹ + -(1 - N⁻¹) = -1 by ring,
      Real.rpow_neg_one]
  have hlb_ent : -((m Set.univ ^ N⁻¹ : ℝ≥0∞) : EReal) ≤
      TauCeti.renyiEntropy N m ((η : ProbabilityMeasure X) : Measure X) := by
    have h := TauCeti.neg_rpow_mul_rpow_le_renyiEntropy (N := N)
      (m := m) (μ := ((η : ProbabilityMeasure X) : Measure X)) hN.le
      (by rw [Set.compl_univ, measure_empty])
    simpa [measure_univ] using h
  have : IsFiniteMeasure m := ⟨hm_fin⟩
  have hae₀ : ∀ᵐ z ∂q, ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 = (m {x₀})⁻¹ :=
    hq.measurePreserving_fst.quasiMeasurePreserving.ae
      (hμ₀ ▸ ae_rnDeriv_cond_eq m (measurableSet_singleton x₀) hm₀_pos)
  have hae₁ : ∀ᵐ z ∂q, ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2 = (m {x₁})⁻¹ :=
    hq.measurePreserving_snd.quasiMeasurePreserving.ae
      (hμ₁ ▸ ae_rnDeriv_cond_eq m (measurableSet_singleton x₁) hm₁_pos)
  have hae_d₀ : ∀ᵐ z ∂q, z.1 = x₀ :=
    hq.measurePreserving_fst.quasiMeasurePreserving.ae
      (by simpa [Set.mem_singleton_iff] using (hμ₀ ▸ ae_cond_mem (measurableSet_singleton x₀)))
  have hae_d₁ : ∀ᵐ z ∂q, z.2 = x₁ :=
    hq.measurePreserving_snd.quasiMeasurePreserving.ae
      (by simpa [Set.mem_singleton_iff] using (hμ₁ ▸ ae_cond_mem (measurableSet_singleton x₁)))
  have hτ_half : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hrhs_ge :
      ENNReal.ofReal (m_min ^ N⁻¹ * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹))) ≤
        ∫⁻ z,
          (TauCeti.distortionTau K N (1 - 1 / 2) (thetaLambda K Λ h (dist z.1 z.2)) *
            ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 ^ (-N⁻¹) +
           TauCeti.distortionTau K N (1 / 2) (thetaLambda K Λ h (dist z.1 z.2)) *
            ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2 ^ (-N⁻¹))
          ∂q := by
    have hae_int : ∀ᵐ z ∂q,
        ENNReal.ofReal (m_min ^ N⁻¹ * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹))) ≤
          TauCeti.distortionTau K N (1 - 1 / 2) (thetaLambda K Λ h (dist z.1 z.2)) *
            ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 ^ (-N⁻¹) +
           TauCeti.distortionTau K N (1 / 2) (thetaLambda K Λ h (dist z.1 z.2)) *
            ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2 ^ (-N⁻¹) := by
      filter_upwards [hae₀, hae₁, hae_d₀, hae_d₁] with z hrz₀ hrz₁ hz₀ hz₁
      rw [hrz₀, hrz₁, hz₀, hz₁, hτ_half, ← hθ_def, hτ_eq]
      have hpow_inv : ∀ c : ℝ≥0∞, (c⁻¹) ^ (-N⁻¹) = c ^ N⁻¹ := fun c ↦ by
        rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
      rw [hpow_inv, hpow_inv]
      have hm_le₀ : ENNReal.ofReal (m_min ^ N⁻¹) ≤ m {x₀} ^ N⁻¹ := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hm_min.le (inv_nonneg.mpr hN0.le)]
        exact ENNReal.rpow_le_rpow
          ((ENNReal.ofReal_le_iff_le_toReal hm₀_fin).mpr (hm_lb x₀ hx₀))
          (inv_nonneg.mpr hN0.le)
      have hm_le₁ : ENNReal.ofReal (m_min ^ N⁻¹) ≤ m {x₁} ^ N⁻¹ := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hm_min.le (inv_nonneg.mpr hN0.le)]
        exact ENNReal.rpow_le_rpow
          ((ENNReal.ofReal_le_iff_le_toReal hm₁_fin).mpr (hm_lb x₁ hx₁))
          (inv_nonneg.mpr hN0.le)
      have hc0 : 0 ≤ (1 / 2 : ℝ) * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹)) := by positivity
      calc ENNReal.ofReal (m_min ^ N⁻¹ * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹)))
          = ENNReal.ofReal ((1 / 2 : ℝ) * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹))) *
              (ENNReal.ofReal (m_min ^ N⁻¹) + ENNReal.ofReal (m_min ^ N⁻¹)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc0]
            congr 1
            ring
        _ = ENNReal.ofReal ((1 / 2 : ℝ) * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹))) *
              ENNReal.ofReal (m_min ^ N⁻¹) +
            ENNReal.ofReal ((1 / 2 : ℝ) * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹))) *
              ENNReal.ofReal (m_min ^ N⁻¹) := mul_add _ _ _
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹))) * m {x₀} ^ N⁻¹ +
            ENNReal.ofReal ((1 / 2 : ℝ) * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹))) * m {x₁} ^ N⁻¹ :=
            add_le_add (mul_le_mul_of_nonneg_left hm_le₀ bot_le)
              (mul_le_mul_of_nonneg_left hm_le₁ bot_le)
    calc ENNReal.ofReal (m_min ^ N⁻¹ * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹)))
        = ∫⁻ _ : X × X, ENNReal.ofReal (m_min ^ N⁻¹ * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹))) ∂q := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono_ae hae_int
  have hcomb :
      ENNReal.ofReal (m_min ^ N⁻¹ * (Real.cos (ω / 2)) ^ (-(1 - N⁻¹))) ≤
        m Set.univ ^ N⁻¹ := by
    have hE := hlb_ent.trans (hS_N.trans (EReal.neg_le_neg_iff.mpr
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrhs_ge)))
    rwa [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at hE
  have hm_V_pow : m Set.univ ^ N⁻¹ = ENNReal.ofReal (m_V ^ N⁻¹) := by
    rw [← ENNReal.ofReal_toReal hm_fin.ne,
      ENNReal.ofReal_rpow_of_nonneg hmV_pos.le (inv_nonneg.mpr hN0.le)]
  rw [hm_V_pow, ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hmV_pos.le _)] at hcomb
  have hcos_le : m_min ^ N⁻¹ / m_V ^ N⁻¹ ≤ Real.cos (ω / 2) ^ (1 - N⁻¹) := by
    have hpos_c : 0 < Real.cos (ω / 2) ^ (1 - N⁻¹) := Real.rpow_pos_of_pos hcos_pos _
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hmV_pos _)]
    calc m_min ^ N⁻¹
        = (m_min ^ N⁻¹ * Real.cos (ω / 2) ^ (-(1 - N⁻¹))) * Real.cos (ω / 2) ^ (1 - N⁻¹) := by
          rw [mul_assoc, Real.rpow_neg hcos_pos.le, inv_mul_cancel₀ hpos_c.ne', mul_one]
      _ ≤ m_V ^ N⁻¹ * Real.cos (ω / 2) ^ (1 - N⁻¹) :=
          mul_le_mul_of_nonneg_right hcomb hpos_c.le
      _ = Real.cos (ω / 2) ^ (1 - N⁻¹) * m_V ^ N⁻¹ := mul_comm _ _
  have hA_le_cos : A ≤ Real.cos (ω / 2) :=
    weak_bm_arcsin_cos_trig hN hm_min hmV_pos hcos_pos hcos_le
  have hsin_eq : Real.cos (ω / 2) = Real.sin (Real.pi / 2 - ω / 2) :=
    (Real.sin_pi_div_two_sub (ω / 2)).symm
  have harcsin_step : Real.arcsin A ≤ Real.pi / 2 - ω / 2 := by
    have h1 : Real.arcsin A ≤ Real.arcsin (Real.sin (Real.pi / 2 - ω / 2)) :=
      Real.arcsin_le_arcsin (hsin_eq ▸ hA_le_cos)
    rwa [Real.arcsin_sin (by linarith) (by linarith)] at h1
  have hω_bound : ω ≤ Real.pi - 2 * Real.arcsin A := by linarith
  have hω_eq : ω = θ * Real.sqrt (K / (N - 1)) := by
    rw [hω_def, show K * θ ^ 2 / (N - 1) = θ ^ 2 * (K / (N - 1)) by ring,
      Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ_pos.le]
  have hd_eq : dist x₀ x₁ = Λ * (θ + h) := by
    rw [hθ_eq]
    field_simp [hΛ.ne']
    ring
  rw [hd_eq]
  exact weak_bm_arcsin_dist_alg hΛ hK hN hω_eq hω_bound
  where
    weak_bm_arcsin_trivial_aux {d Λ h K N A : ℝ}
        (hΛ : 0 < Λ) (hK : 0 < K) (hN : 1 ≤ N)
        (hd : d ≤ Λ * h) (hA : Real.arcsin A ≤ Real.pi / 2) :
        d ≤ Λ * (Real.sqrt ((N - 1) / K) * (Real.pi - 2 * Real.arcsin A) + h) :=
      weak_bm_finite_trivial_le hΛ hK hN hd hA

end WeakLambdaBonnetMyers

/-! ### 2. Remark 2: Locally Finite Infinite-Mass Counterexample
(`rem_locally_finite_bm_counterexample`) -/

section LocallyFiniteCounterexample

/-- Positive integers equipped with discrete metric $d_D(i, j) = D > 0$ for $i \ne j$
(Remark 2, `rem:locally-finite-bm-counterexample`, `PositiveRoughRicciPolytopes-2026.tex`
L590–602). -/
structure DiscreteCounterexample (D : ℝ) where
  /-- Underlying natural index (corresponding to `val + 1 ∈ ℕ₊`). -/
  val : ℕ
  deriving DecidableEq

instance (D : ℝ) : Countable (DiscreteCounterexample D) :=
  Function.Injective.countable (f := fun x : DiscreteCounterexample D ↦ x.val)
    fun a b h ↦ by cases a; cases b; cases h; rfl

instance (D : ℝ) : Infinite (DiscreteCounterexample D) :=
  Infinite.of_injective (fun n ↦ ⟨n⟩) fun _ _ h ↦ DiscreteCounterexample.mk.inj h

instance (D : ℝ) : MeasurableSpace (DiscreteCounterexample D) := ⊤

instance (D : ℝ) : DiscreteMeasurableSpace (DiscreteCounterexample D) := ⟨fun _ ↦ trivial⟩

/-- Discrete metric $d_D(i, j) := D$ for $i \ne j$ and $0$ for $i = j$, when $0 < D$. -/
@[instance_reducible]
noncomputable def discreteCounterexampleMetric {D : ℝ} (hD : 0 < D) :
    MetricSpace (DiscreteCounterexample D) where
  dist x y := if x = y then 0 else D
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    by_cases h1 : x = y <;> by_cases h2 : y = z <;> by_cases h3 : x = z <;>
      simp_all [hD.le]
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp [hne] at h
    exact hD.ne' h
  edist x y := ENNReal.ofReal (if x = y then 0 else D)
  edist_dist x y := rfl

section

lemma discreteCounterexample_ball_half {D : ℝ} (hD : 0 < D) (x : DiscreteCounterexample D) :
    @Metric.ball (DiscreteCounterexample D)
      (discreteCounterexampleMetric hD).toPseudoMetricSpace x (D / 2) = {x} := by
  let _ := discreteCounterexampleMetric hD
  ext y
  simp only [Metric.mem_ball, Set.mem_singleton_iff]
  change (if y = x then (0 : ℝ) else D) < D / 2 ↔ y = x
  by_cases h : y = x
  · simp [h, hD]
  · simp [h]
    linarith

lemma discreteCounterexample_discreteTopology {D : ℝ} (hD : 0 < D) :
    @DiscreteTopology (DiscreteCounterexample D)
      (discreteCounterexampleMetric hD).toUniformSpace.toTopologicalSpace := by
  let _ := discreteCounterexampleMetric hD
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  rw [← discreteCounterexample_ball_half hD x]
  exact Metric.isOpen_ball

lemma discreteCounterexample_completeSpace {D : ℝ} (hD : 0 < D) :
    @CompleteSpace (DiscreteCounterexample D)
      (discreteCounterexampleMetric hD).toUniformSpace := by
  let _ := discreteCounterexampleMetric hD
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (D / 2) (half_pos hD)
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  have hlt : dist (u n) (u N) < D / 2 := hN n hn N le_rfl
  by_contra hne
  change (if u n = u N then (0 : ℝ) else D) < D / 2 at hlt
  simp [hne] at hlt
  linarith

end

/-- Strong $(\Lambda = 1, h)\text{-}\mathsf{CD}^s(K, N)$ predicate on an arbitrary Borel
metric-measure space `(X, d, m)` without assuming finiteness of `m` on bounded sets
(used in Remark 2 for `(ℕ, d_D, Measure.count)`). -/
def RoughCDsMeasure {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X]
    (m : Measure X) (h K N : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ m →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ m →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    ∃ q : Measure (X × X),
      TauCeti.IsCoupling q
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 X,
          ((η : ProbabilityMeasure X) : Measure X) ≪ m ∧
          Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
          IsStrongRoughIntermediate h μ₀ μ₁ t η ∧
          ∀ N' ≥ N,
            TauCeti.renyiEntropy N' m ((η : ProbabilityMeasure X) : Measure X) ≤
              -((∫⁻ z,
                  (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
                    ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 ^ (-N'⁻¹) +
                   TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
                    ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2 ^ (-N'⁻¹))
                  ∂q) : EReal)

/-- For any `TauCeti.MetricMeasureSpace X`, `RoughCDs M h K N` coincides with
`RoughCDsMeasure M.reference h K N`. -/
theorem roughCDs_iff_roughCDsMeasure {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X) (h K N : ℝ) :
    RoughCDs M h K N ↔ RoughCDsMeasure M.reference h K N :=
  Iff.rfl

private noncomputable def counterexampleWeight (i : ℕ) : ℝ :=
  ((i + 3 : ℝ) * (Real.log (i + 3 : ℝ)) ^ 2)⁻¹

private lemma counterexampleWeight_pos (i : ℕ) : 0 < counterexampleWeight i := by
  have h1 : (1 : ℝ) < i + 3 := by linarith
  have hlog : 0 < Real.log (i + 3 : ℝ) := Real.log_pos h1
  unfold counterexampleWeight
  positivity

private lemma counterexampleWeight_summable : Summable counterexampleWeight := by
  let f : ℕ → ℝ := fun n ↦ if n ≤ 2 then 1 else ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)⁻¹
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦ by
    dsimp [f]
    split_ifs with h
    · exact zero_le_one
    · have hn : (1 : ℝ) < n := by
        have : 3 ≤ n := by omega
        exact_mod_cast (by omega : 1 < n)
      have hlog : 0 ≤ Real.log (n : ℝ) := (Real.log_pos hn).le
      positivity
  have hge1 : ∀ n : ℕ, 3 ≤ n → 1 ≤ (n : ℝ) * Real.log (n : ℝ) ^ 2 := fun n hn3 ↦ by
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have h1log : 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (hexp.le.trans hn3R)
    nlinarith
  have hf_anti : ∀ ⦃m n⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n _ hmn
    dsimp [f]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; omega
    · have hn3 : 3 ≤ n := by omega
      have := hge1 n hn3
      exact inv_le_one_of_one_le₀ this
    · have hm3 : 3 ≤ m := by omega
      have hn3 : 3 ≤ n := by omega
      have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
      have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have hn1 : (1 : ℝ) < n := hm1.trans_le hmnR
      have hlog_m : 0 < Real.log (m : ℝ) := Real.log_pos hm1
      have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos hn1
      have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) hmnR
      have hpow_le : Real.log (m : ℝ) ^ 2 ≤ Real.log (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ hlog_m.le hlog_le 2
      have hprod : (m : ℝ) * Real.log (m : ℝ) ^ 2 ≤ (n : ℝ) * Real.log (n : ℝ) ^ 2 :=
        mul_le_mul hmnR hpow_le (sq_nonneg _) (by positivity)
      exact (inv_le_inv₀
        (mul_pos (zero_lt_one.trans hn1) (sq_pos_of_pos hlog_n))
        (mul_pos (zero_lt_one.trans hm1) (sq_pos_of_pos hlog_m))).mpr hprod
  have hcond : Summable fun k : ℕ ↦ (2 : ℝ) ^ k * f (2 ^ k) := by
    have hinv2 : Summable fun k : ℕ ↦ (Real.log 2 ^ 2)⁻¹ * ((k : ℝ) ^ (2 : ℝ))⁻¹ :=
      (Real.summable_nat_rpow_inv.mpr one_lt_two).mul_left _
    have hfin : Summable fun k : ℕ ↦ if k ≤ 1 then (2 : ℝ) ^ k else 0 :=
      summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ by
        simp only [Finset.mem_range, not_lt] at hk
        simp [show ¬ k ≤ 1 by omega]
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hf_nonneg _))
      (fun k ↦ ?_) (hfin.add hinv2)
    by_cases hk : k ≤ 1
    · have hpow_le : 2 ^ k ≤ 2 := Nat.pow_le_pow_right (by omega) hk
      simp only [f, hk, hpow_le, ↓reduceIte, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    · have hk2 : 2 ≤ k := by omega
      have hpow_ge : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
      have hpow_not : ¬ (2 ^ k ≤ 2) := by omega
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hpow_eq : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
      have hlog_eq : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
        rw [hpow_eq, Real.log_pow]
      have hmul : (2 : ℝ) ^ k * (((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) ^ 2)⁻¹ =
          (Real.log 2 ^ 2)⁻¹ * ((k : ℝ) ^ (2 : ℝ))⁻¹ := by
        rw [hlog_eq, hpow_eq, Real.rpow_two]
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h2k, hk0.ne', hlog2.ne']
      simp only [f, hk, hpow_not, ↓reduceIte, hmul]
      exact le_add_of_nonneg_left le_rfl
  have hf_sum : Summable f := (summable_condensed_iff_of_nonneg hf_nonneg hf_anti).mp hcond
  have hshift : Summable fun i : ℕ ↦ f (i + 3) := hf_sum.comp_injective (add_left_injective 3)
  refine hshift.congr fun i ↦ ?_
  dsimp [f]
  have hi : ¬ (i + 3 ≤ 2) := by omega
  dsimp [counterexampleWeight]
  push_cast
  rfl

private lemma counterexampleWeight_rpow_not_summable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ¬ Summable fun i : ℕ ↦ counterexampleWeight i ^ p := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp only [Real.rpow_zero]
    exact fun h ↦ by
      have ht := h.tendsto_atTop_zero
      have h1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
      exact one_ne_zero (tendsto_nhds_unique h1 ht)
  set δ : ℝ := (1 - p) / (2 * p) with hδ_def
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hp1) (mul_pos two_pos hp_pos)
  have hlog_o := isLittleO_log_rpow_atTop hδ_pos
  have hev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ δ := by
    filter_upwards [hlog_o.bound one_pos, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg hx1),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx1) _)] at hx
    exact hx
  have hev_nat : ∀ᶠ i : ℕ in Filter.atTop, Real.log (i + 3 : ℝ) ≤ (i + 3 : ℝ) ^ δ := by
    have ht : Filter.Tendsto (fun i : ℕ ↦ (i + 3 : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
    exact ht.eventually hev
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev_nat
  intro hsum
  have hsum_inv : Summable fun i : ℕ ↦ ((i + 3 + M : ℕ) : ℝ)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
      (hsum.comp_injective (add_left_injective M))
    have hlog_le : Real.log ((i + M : ℕ) + 3 : ℝ) ≤ ((i + M : ℕ) + 3 : ℝ) ^ δ :=
      hM (i + M) (Nat.le_add_left M i)
    have hx_pos : (0 : ℝ) < ((i + M : ℕ) + 3 : ℝ) := by positivity
    have hlog_pos : 0 ≤ Real.log ((i + M : ℕ) + 3 : ℝ) :=
      Real.log_nonneg (by push_cast; linarith)
    have hsq : Real.log ((i + M : ℕ) + 3 : ℝ) ^ 2 ≤ (((i + M : ℕ) + 3 : ℝ) ^ δ) ^ 2 :=
      pow_le_pow_left₀ hlog_pos hlog_le 2
    have hpow2 : (((i + M : ℕ) + 3 : ℝ) ^ δ) ^ 2 = ((i + M : ℕ) + 3 : ℝ) ^ (2 * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      congr 1; ring
    have hprod : ((i + M : ℕ) + 3 : ℝ) * Real.log ((i + M : ℕ) + 3 : ℝ) ^ 2 ≤
        ((i + M : ℕ) + 3 : ℝ) ^ (1 / p) := by
      calc ((i + M : ℕ) + 3 : ℝ) * Real.log ((i + M : ℕ) + 3 : ℝ) ^ 2
          ≤ ((i + M : ℕ) + 3 : ℝ) * ((i + M : ℕ) + 3 : ℝ) ^ (2 * δ) :=
            mul_le_mul_of_nonneg_left (hpow2 ▸ hsq) hx_pos.le
        _ = ((i + M : ℕ) + 3 : ℝ) ^ (1 + 2 * δ) := by
            conv_lhs => lhs; rw [← Real.rpow_one ((i + M : ℕ) + 3 : ℝ)]
            rw [← Real.rpow_add hx_pos]
        _ = ((i + M : ℕ) + 3 : ℝ) ^ (1 / p) := by
            congr 1; rw [hδ_def]; field_simp [hp_pos.ne']; ring
    have hrpow_le : (((i + M : ℕ) + 3 : ℝ) * Real.log ((i + M : ℕ) + 3 : ℝ) ^ 2) ^ p ≤
        ((i + M : ℕ) + 3 : ℝ) := by
      calc (((i + M : ℕ) + 3 : ℝ) * Real.log ((i + M : ℕ) + 3 : ℝ) ^ 2) ^ p
          ≤ (((i + M : ℕ) + 3 : ℝ) ^ (1 / p)) ^ p :=
            Real.rpow_le_rpow (by positivity) hprod hp_pos.le
        _ = ((i + M : ℕ) + 3 : ℝ) := by
            rw [← Real.rpow_mul hx_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hcast : ((i + 3 + M : ℕ) : ℝ) = ((i + M : ℕ) + 3 : ℝ) := by
      push_cast; ring
    rw [hcast]
    have hinv_le : ((i + M : ℕ) + 3 : ℝ)⁻¹ ≤
        (((i + M : ℕ) + 3 : ℝ) * Real.log ((i + M : ℕ) + 3 : ℝ) ^ 2) ^ (-p) := by
      have hpos_prod : 0 < ((i + M : ℕ) + 3 : ℝ) * Real.log ((i + M : ℕ) + 3 : ℝ) ^ 2 := by
        have : 1 ≤ Real.log ((i + M : ℕ) + 3 : ℝ) := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1)
            ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).le.trans
              (by linarith))
        nlinarith
      have hpos_rpow :
          0 < (((i + M : ℕ) + 3 : ℝ) * Real.log ((i + M : ℕ) + 3 : ℝ) ^ 2) ^ p :=
        Real.rpow_pos_of_pos hpos_prod _
      rw [Real.rpow_neg hpos_prod.le]
      exact (inv_le_inv₀ hx_pos hpos_rpow).mpr hrpow_le
    refine hinv_le.trans_eq ?_
    unfold counterexampleWeight
    rw [Function.comp_apply, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  have hnat : Summable fun n : ℕ ↦ (n : ℝ)⁻¹ :=
    (summable_nat_add_iff (3 + M)).mp (hsum_inv.congr fun i ↦ by
      congr 1; push_cast; ring)
  exact Real.not_summable_natCast_inv hnat

private noncomputable def counterexampleInfProb (D : ℝ) : Measure (DiscreteCounterexample D) :=
  let Z := ∑' i : ℕ, counterexampleWeight i
  Measure.sum fun i : ℕ ↦
    ENNReal.ofReal (counterexampleWeight i / Z) • Measure.dirac ⟨i⟩

private lemma counterexampleInfProb_singleton {D : ℝ} (i : ℕ) :
    counterexampleInfProb D {⟨i⟩} =
      ENNReal.ofReal (counterexampleWeight i / ∑' j : ℕ, counterexampleWeight j) := by
  unfold counterexampleInfProb
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    have hne : (⟨i⟩ : DiscreteCounterexample D) ≠ ⟨j⟩ := fun h ↦
      hj (DiscreteCounterexample.mk.inj h).symm
    simp [hne]

private lemma counterexampleInfProb_isProb (D : ℝ) :
    IsProbabilityMeasure (counterexampleInfProb D) := by
  refine ⟨?_⟩
  unfold counterexampleInfProb
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  set Z := ∑' j : ℕ, counterexampleWeight j
  have hZ_pos : 0 < Z :=
    counterexampleWeight_summable.tsum_pos (fun i ↦ (counterexampleWeight_pos i).le) 0
      (counterexampleWeight_pos 0)
  have hsum : Summable fun i : ℕ ↦ counterexampleWeight i / Z :=
    counterexampleWeight_summable.div_const Z
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ div_nonneg (counterexampleWeight_pos i).le hZ_pos.le)
    hsum]
  rw [tsum_div_const, div_self hZ_pos.ne', ENNReal.ofReal_one]

@[instance_reducible]
noncomputable instance instMetricSpaceDiscreteCounterexample (D : ℝ) [Fact (0 < D)] :
    MetricSpace (DiscreteCounterexample D) :=
  discreteCounterexampleMetric Fact.out

instance (D : ℝ) [Fact (0 < D)] : DiscreteTopology (DiscreteCounterexample D) :=
  discreteCounterexample_discreteTopology Fact.out

instance (D : ℝ) [Fact (0 < D)] : CompleteSpace (DiscreteCounterexample D) :=
  discreteCounterexample_completeSpace Fact.out

/-- **Remark 2 (Necessity of finite measure on bounded sets)**
(`rem:locally-finite-bm-counterexample`, `PositiveRoughRicciPolytopes-2026.tex` L590–602):
for every $D > 0$, `(DiscreteCounterexample D, d_D, Measure.count)` is complete, separable, and
locally finite with `Measure.count (closedBall 0 D) = ⊤` and `diam (supp Measure.count) = D`, yet
it satisfies strong `(1, (3/4) * D)-CD^s(K, N)` (`RoughCDsMeasure`) for all `K > 0`, `N ≥ 1`
satisfying the Bonnet–Myers violation `π * √((N - 1) / K) + (3/4) * D < D`. -/
theorem rem_locally_finite_bm_counterexample {D : ℝ} [hDFact : Fact (0 < D)] :
    CompleteSpace (DiscreteCounterexample D) ∧
    SecondCountableTopology (DiscreteCounterexample D) ∧
    IsLocallyFiniteMeasure (Measure.count : Measure (DiscreteCounterexample D)) ∧
    (Measure.count : Measure (DiscreteCounterexample D)) (Metric.closedBall ⟨0⟩ D) = ⊤ ∧
    Metric.diam ((Measure.count : Measure (DiscreteCounterexample D)).support) = D ∧
    (∀ K N : ℝ, 0 < K → 1 ≤ N →
      Real.pi * Real.sqrt ((N - 1) / K) + (3 / 4 : ℝ) * D < D →
      RoughCDsMeasure (Measure.count : Measure (DiscreteCounterexample D)) ((3 / 4) * D) K N) := by
  have hD : 0 < D := hDFact.out
  have : IsProbabilityMeasure (counterexampleInfProb D) := counterexampleInfProb_isProb D
  have hloc : IsLocallyFiniteMeasure (Measure.count : Measure (DiscreteCounterexample D)) := by
    refine ⟨fun x ↦ ⟨Metric.ball x (D / 2), Metric.ball_mem_nhds x (half_pos hD), ?_⟩⟩
    rw [discreteCounterexample_ball_half hD x, Measure.count_singleton]
    exact ENNReal.one_lt_top
  have hball_top :
      (Measure.count : Measure (DiscreteCounterexample D)) (Metric.closedBall ⟨0⟩ D) = ⊤ := by
    have huniv : Metric.closedBall (⟨0⟩ : DiscreteCounterexample D) D = Set.univ := by
      ext x
      simp only [Metric.mem_closedBall, mem_univ, iff_true]
      change (if x = ⟨0⟩ then (0 : ℝ) else D) ≤ D
      split_ifs <;> linarith
    rw [huniv, Measure.count_univ, ENat.card_eq_top_of_infinite]
    simp
  have hsupp :
      (Measure.count : Measure (DiscreteCounterexample D)).support = Set.univ := by
    ext x
    simp only [mem_univ, iff_true]
    rw [Measure.mem_support_iff_forall]
    intro U hU
    have hxU : x ∈ U := mem_of_mem_nhds hU
    have hsub : ({x} : Set (DiscreteCounterexample D)) ⊆ U := Set.singleton_subset_iff.mpr hxU
    have hpos : (0 : ℝ≥0∞) < Measure.count ({x} : Set (DiscreteCounterexample D)) := by
      rw [Measure.count_singleton]; exact one_pos
    exact lt_of_lt_of_le hpos (measure_mono hsub)
  have hdiam :
      Metric.diam ((Measure.count : Measure (DiscreteCounterexample D)).support) = D := by
    rw [hsupp]
    refine le_antisymm (Metric.diam_le_of_forall_dist_le hD.le fun x _ y _ ↦ ?_) ?_
    · change (if x = y then (0 : ℝ) else D) ≤ D
      split_ifs <;> linarith
    · have h01 : (⟨0⟩ : DiscreteCounterexample D) ≠ ⟨1⟩ := fun h ↦ by
        cases DiscreteCounterexample.mk.inj h
      have hd : dist (⟨0⟩ : DiscreteCounterexample D) ⟨1⟩ = D := by
        change (if (⟨0⟩ : DiscreteCounterexample D) = ⟨1⟩ then (0 : ℝ) else D) = D
        simp [h01]
      calc D = dist (⟨0⟩ : DiscreteCounterexample D) ⟨1⟩ := hd.symm
        _ ≤ Metric.diam (Set.univ : Set (DiscreteCounterexample D)) :=
          Metric.dist_le_diam_of_mem (Metric.isBounded_iff.mpr ⟨D, fun x _ y _ ↦ by
            change (if x = y then (0 : ℝ) else D) ≤ D; split_ifs <;> linarith⟩)
            (mem_univ _) (mem_univ _)
  refine ⟨inferInstance, inferInstance, hloc, hball_top, hdiam, ?_⟩
  intro K N _ hN _ μ₀ μ₁ _ _ _ _
  have hbdd_univ : Bornology.IsBounded (Set.univ : Set (DiscreteCounterexample D)) :=
    Metric.isBounded_iff.mpr ⟨D, fun x _ y _ ↦ by
      change (if x = y then (0 : ℝ) else D) ≤ D; split_ifs <;> linarith⟩
  have hW_le_D : ∀ α β : TauCeti.WassersteinSpace 2 (DiscreteCounterexample D),
      dist α β ≤ D := fun α β ↦ by
    rw [TauCeti.WassersteinSpace.dist_def]
    have hprod : TauCeti.IsCoupling
        (((α : ProbabilityMeasure (DiscreteCounterexample D)) :
          Measure (DiscreteCounterexample D)).prod
          ((β : ProbabilityMeasure (DiscreteCounterexample D)) :
            Measure (DiscreteCounterexample D)))
        ((α : ProbabilityMeasure (DiscreteCounterexample D)) :
          Measure (DiscreteCounterexample D))
        ((β : ProbabilityMeasure (DiscreteCounterexample D)) :
          Measure (DiscreteCounterexample D)) :=
      TauCeti.isCoupling_prod _ _
    have hed : TauCeti.wassersteinEDist 2
        ((α : ProbabilityMeasure (DiscreteCounterexample D)) : Measure (DiscreteCounterexample D))
        ((β : ProbabilityMeasure (DiscreteCounterexample D)) : Measure (DiscreteCounterexample D)) ≤
        ENNReal.ofReal D := by
      refine (TauCeti.wassersteinEDist_le hprod 2).trans ?_
      refine (eLpNorm_le_of_ae_eNorm_bound (C := ENNReal.ofReal D)
        measurable_edist.aestronglyMeasurable (.of_forall fun p ↦ ?_)).trans ?_
      · rw [eNorm_eq_self, edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        change (if p.1 = p.2 then (0 : ℝ) else D) ≤ D; split_ifs <;> linarith
      · simp [measure_univ]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal hD.le)
  have hD_sq_pos : 0 < D ^ 2 / 32 := by positivity
  obtain ⟨q, hq, hq_int⟩ := exists_isCoupling_lintegral_lt μ₀ μ₁ hD_sq_pos
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  refine ⟨q, hq, fun t ht ↦ ?_⟩
  set w₀ : ℝ := 15 / 16 * (1 - t)
  set w₁ : ℝ := 15 / 16 * t
  set w₂ : ℝ := 1 / 16
  have hw₀ : 0 ≤ w₀ := mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)
  have hw₁ : 0 ≤ w₁ := mul_nonneg (by norm_num) ht.1
  have hw₂ : 0 ≤ w₂ := by norm_num
  have hw_sum : ENNReal.ofReal w₀ + ENNReal.ofReal w₁ + ENNReal.ofReal w₂ = 1 := by
    rw [← ENNReal.ofReal_add hw₀ hw₁, ← ENNReal.ofReal_add (add_nonneg hw₀ hw₁) hw₂]
    have : w₀ + w₁ + w₂ = 1 := by dsimp [w₀, w₁, w₂]; ring
    rw [this, ENNReal.ofReal_one]
  set m₀ : Measure (DiscreteCounterexample D) :=
    ((μ₀ : ProbabilityMeasure (DiscreteCounterexample D)) : Measure (DiscreteCounterexample D))
  set m₁ : Measure (DiscreteCounterexample D) :=
    ((μ₁ : ProbabilityMeasure (DiscreteCounterexample D)) : Measure (DiscreteCounterexample D))
  set η_m : Measure (DiscreteCounterexample D) :=
    ENNReal.ofReal w₀ • m₀ +
    ENNReal.ofReal w₁ • m₁ +
    ENNReal.ofReal w₂ • counterexampleInfProb D
  have hη_prob : IsProbabilityMeasure η_m := by
    refine ⟨?_⟩
    simp [η_m, measure_univ, hw_sum]
  let η : TauCeti.WassersteinSpace 2 (DiscreteCounterexample D) :=
    TauCeti.WassersteinSpace.mk η_m.toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded ⟨0⟩ hbdd_univ (.of_forall mem_univ))
  have hη_coe : ((η : ProbabilityMeasure (DiscreteCounterexample D)) :
      Measure (DiscreteCounterexample D)) = η_m := by simp [η]
  have hac_η : ((η : ProbabilityMeasure (DiscreteCounterexample D)) :
      Measure (DiscreteCounterexample D)) ≪ Measure.count := by
    intro s hs
    simp only [Measure.count_apply_eq_top] at *
    have hs0 : s = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hpos : (0 : ℝ≥0∞) < Measure.count s :=
        lt_of_lt_of_le (by rw [Measure.count_singleton]; exact one_pos)
          (measure_mono (Set.singleton_subset_iff.mpr hx))
      exact hpos.ne' hs
    simp [hs0]
  have hq_fst : q.map Prod.fst = m₀ := hq.1
  have hq_snd : q.map Prod.snd = m₁ := hq.2
  have hW₀_sq : dist μ₀ η ^ 2 ≤ w₁ * (dist μ₀ μ₁ ^ 2 + D ^ 2 / 32) + w₂ * D ^ 2 := by
    set π₀ : Measure (DiscreteCounterexample D × DiscreteCounterexample D) :=
      ENNReal.ofReal w₀ • m₀.map (fun x ↦ (x, x)) +
      ENNReal.ofReal w₁ • q +
      ENNReal.ofReal w₂ • (m₀.prod (counterexampleInfProb D))
    have hπ₀_fst : π₀.map Prod.fst = m₀ := by
      have h1 : (m₀.map fun x ↦ (x, x)).map Prod.fst = m₀ := by
        rw [Measure.map_map measurable_fst (by fun_prop)]
        exact Measure.map_id'
      rw [Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst,
        Measure.map_smul, Measure.map_smul, Measure.map_smul, h1, hq_fst,
        Measure.map_fst_prod, measure_univ, one_smul,
        ← add_smul, ← add_smul, hw_sum, one_smul]
      all_goals fun_prop
    have hπ₀_snd : π₀.map Prod.snd = η_m := by
      have h1 : (m₀.map fun x ↦ (x, x)).map Prod.snd = m₀ := by
        rw [Measure.map_map measurable_snd (by fun_prop)]
        exact Measure.map_id'
      rw [Measure.map_add _ _ measurable_snd, Measure.map_add _ _ measurable_snd,
        Measure.map_smul, Measure.map_smul, Measure.map_smul, h1, hq_snd,
        Measure.map_snd_prod, measure_univ, one_smul]
      all_goals fun_prop
    have hπ₀ : TauCeti.IsCoupling π₀ m₀ η_m := ⟨hπ₀_fst, hπ₀_snd⟩
    have hed : TauCeti.wassersteinEDist 2 m₀
        ((η : ProbabilityMeasure (DiscreteCounterexample D)) :
          Measure (DiscreteCounterexample D)) ^ 2 ≤
        ENNReal.ofReal (w₁ * (dist μ₀ μ₁ ^ 2 + D ^ 2 / 32) + w₂ * D ^ 2) := by
      rw [hη_coe]
      calc TauCeti.wassersteinEDist 2 m₀ η_m ^ (2 : ℕ)
          ≤ eLpNorm (fun p : DiscreteCounterexample D × DiscreteCounterexample D ↦
              edist p.1 p.2) 2 π₀ ^ (2 : ℕ) :=
            pow_le_pow_left' (TauCeti.wassersteinEDist_le hπ₀ 2) 2
        _ = eLpNorm (fun p : DiscreteCounterexample D × DiscreteCounterexample D ↦
              edist p.1 p.2) 2 π₀ ^ (2 : ℝ) := (ENNReal.rpow_natCast _ 2).symm
        _ = ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂π₀ := by
            rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top (by fun_prop)]
            simp only [ENNReal.toReal_ofNat]
            rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
        _ = ENNReal.ofReal w₀ * 0 +
            ENNReal.ofReal w₁ * ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂q +
            ENNReal.ofReal w₂ * ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ)
              ∂(m₀.prod (counterexampleInfProb D)) := by
            simp only [π₀, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
            congr 2
            rw [lintegral_map (measurable_edist.pow_const _) (by fun_prop)]
            simp
        _ ≤ 0 + ENNReal.ofReal w₁ * ENNReal.ofReal (dist μ₀ μ₁ ^ 2 + D ^ 2 / 32) +
            ENNReal.ofReal w₂ * ENNReal.ofReal (D ^ 2) := by
            refine add_le_add (add_le_add (by simp) (mul_le_mul_of_nonneg_left ?_ bot_le)) ?_
            · refine (lintegral_mono fun p ↦ ?_).trans hq_int.le
              rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
            · refine mul_le_mul_of_nonneg_left ?_ bot_le
              calc ∫⁻ p : DiscreteCounterexample D × DiscreteCounterexample D,
                    edist p.1 p.2 ^ (2 : ℝ) ∂(m₀.prod (counterexampleInfProb D))
                  ≤ ∫⁻ _ : DiscreteCounterexample D × DiscreteCounterexample D,
                      ENNReal.ofReal (D ^ 2) ∂(m₀.prod (counterexampleInfProb D)) := by
                    refine lintegral_mono fun p ↦ ?_
                    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two,
                      Real.rpow_two, ENNReal.ofReal_le_ofReal_iff (sq_nonneg D)]
                    have hdp : dist p.1 p.2 ≤ D := by
                      change (if p.1 = p.2 then (0 : ℝ) else D) ≤ D; split_ifs <;> linarith
                    exact pow_le_pow_left₀ dist_nonneg hdp 2
                _ = ENNReal.ofReal (D ^ 2) := by
                    have := Measure.prod.instIsProbabilityMeasure
                      (μ := m₀) (ν := counterexampleInfProb D)
                    rw [lintegral_const, measure_univ, mul_one]
        _ = ENNReal.ofReal (w₁ * (dist μ₀ μ₁ ^ 2 + D ^ 2 / 32) + w₂ * D ^ 2) := by
            rw [zero_add, ← ENNReal.ofReal_mul hw₁, ← ENNReal.ofReal_mul hw₂,
              ← ENNReal.ofReal_add (mul_nonneg hw₁ (by positivity)) (mul_nonneg hw₂ (sq_nonneg D))]
    rw [TauCeti.WassersteinSpace.dist_def]
    have hne_top := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ η
    rw [← ENNReal.ofReal_toReal hne_top,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hed
    exact hed
  have hW₁_sq : dist η μ₁ ^ 2 ≤ w₀ * (dist μ₀ μ₁ ^ 2 + D ^ 2 / 32) + w₂ * D ^ 2 := by
    set π₁ : Measure (DiscreteCounterexample D × DiscreteCounterexample D) :=
      ENNReal.ofReal w₀ • q +
      ENNReal.ofReal w₁ • m₁.map (fun x ↦ (x, x)) +
      ENNReal.ofReal w₂ • ((counterexampleInfProb D).prod m₁)
    have hπ₁_fst : π₁.map Prod.fst = η_m := by
      have h1 : (m₁.map fun x ↦ (x, x)).map Prod.fst = m₁ := by
        rw [Measure.map_map measurable_fst (by fun_prop)]
        exact Measure.map_id'
      rw [Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst,
        Measure.map_smul, Measure.map_smul, Measure.map_smul, h1, hq_fst,
        Measure.map_fst_prod, measure_univ, one_smul]
      all_goals fun_prop
    have hπ₁_snd : π₁.map Prod.snd = m₁ := by
      have h1 : (m₁.map fun x ↦ (x, x)).map Prod.snd = m₁ := by
        rw [Measure.map_map measurable_snd (by fun_prop)]
        exact Measure.map_id'
      rw [Measure.map_add _ _ measurable_snd, Measure.map_add _ _ measurable_snd,
        Measure.map_smul, Measure.map_smul, Measure.map_smul, h1, hq_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        ← add_smul, ← add_smul, hw_sum, one_smul]
      all_goals fun_prop
    have hπ₁ : TauCeti.IsCoupling π₁ η_m m₁ := ⟨hπ₁_fst, hπ₁_snd⟩
    have hed : TauCeti.wassersteinEDist 2
        ((η : ProbabilityMeasure (DiscreteCounterexample D)) :
          Measure (DiscreteCounterexample D)) m₁ ^ 2 ≤
        ENNReal.ofReal (w₀ * (dist μ₀ μ₁ ^ 2 + D ^ 2 / 32) + w₂ * D ^ 2) := by
      rw [hη_coe]
      calc TauCeti.wassersteinEDist 2 η_m m₁ ^ (2 : ℕ)
          ≤ eLpNorm (fun p : DiscreteCounterexample D × DiscreteCounterexample D ↦
              edist p.1 p.2) 2 π₁ ^ (2 : ℕ) :=
            pow_le_pow_left' (TauCeti.wassersteinEDist_le hπ₁ 2) 2
        _ = eLpNorm (fun p : DiscreteCounterexample D × DiscreteCounterexample D ↦
              edist p.1 p.2) 2 π₁ ^ (2 : ℝ) := (ENNReal.rpow_natCast _ 2).symm
        _ = ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂π₁ := by
            rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top (by fun_prop)]
            simp only [ENNReal.toReal_ofNat]
            rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
        _ = ENNReal.ofReal w₀ * ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂q +
            ENNReal.ofReal w₁ * 0 +
            ENNReal.ofReal w₂ * ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ)
              ∂((counterexampleInfProb D).prod m₁) := by
            simp only [π₁, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
            congr 1; congr 1
            rw [lintegral_map (measurable_edist.pow_const _) (by fun_prop)]
            simp
        _ ≤ ENNReal.ofReal w₀ * ENNReal.ofReal (dist μ₀ μ₁ ^ 2 + D ^ 2 / 32) + 0 +
            ENNReal.ofReal w₂ * ENNReal.ofReal (D ^ 2) := by
            refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ bot_le) (by simp)) ?_
            · refine (lintegral_mono fun p ↦ ?_).trans hq_int.le
              rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
            · refine mul_le_mul_of_nonneg_left ?_ bot_le
              calc ∫⁻ p : DiscreteCounterexample D × DiscreteCounterexample D,
                    edist p.1 p.2 ^ (2 : ℝ) ∂((counterexampleInfProb D).prod m₁)
                  ≤ ∫⁻ _ : DiscreteCounterexample D × DiscreteCounterexample D,
                      ENNReal.ofReal (D ^ 2) ∂((counterexampleInfProb D).prod m₁) := by
                    refine lintegral_mono fun p ↦ ?_
                    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two,
                      Real.rpow_two, ENNReal.ofReal_le_ofReal_iff (sq_nonneg D)]
                    have hdp : dist p.1 p.2 ≤ D := by
                      change (if p.1 = p.2 then (0 : ℝ) else D) ≤ D; split_ifs <;> linarith
                    exact pow_le_pow_left₀ dist_nonneg hdp 2
                _ = ENNReal.ofReal (D ^ 2) := by
                    have := Measure.prod.instIsProbabilityMeasure
                      (μ := counterexampleInfProb D) (ν := m₁)
                    rw [lintegral_const, measure_univ, mul_one]
        _ = ENNReal.ofReal (w₀ * (dist μ₀ μ₁ ^ 2 + D ^ 2 / 32) + w₂ * D ^ 2) := by
            rw [add_zero, ← ENNReal.ofReal_mul hw₀, ← ENNReal.ofReal_mul hw₂,
              ← ENNReal.ofReal_add (mul_nonneg hw₀ (by positivity)) (mul_nonneg hw₂ (sq_nonneg D))]
    rw [TauCeti.WassersteinSpace.dist_def]
    have hne_top := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist η μ₁
    rw [← ENNReal.ofReal_toReal hne_top,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hed
    exact hed
  have hstrong : IsStrongRoughIntermediate ((3 / 4 : ℝ) * D) μ₀ μ₁ t η := by
    have hWsq : dist μ₀ μ₁ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hW_le_D μ₀ μ₁) 2
    have htt : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have htt0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have h1 : (1 - t) * dist μ₀ η ^ 2 + t * dist η μ₁ ^ 2 ≤
        15 / 8 * (t * (1 - t)) * dist μ₀ μ₁ ^ 2 +
          15 / 8 * (t * (1 - t)) * (D ^ 2 / 32) + 1 / 16 * D ^ 2 := by
      have hcomb := add_le_add
        (mul_le_mul_of_nonneg_left hW₀_sq (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hW₁_sq ht.1)
      refine hcomb.trans_eq ?_
      dsimp [w₀, w₁, w₂]
      ring
    have h2 : 15 / 8 * (t * (1 - t)) * dist μ₀ μ₁ ^ 2 ≤
        t * (1 - t) * dist μ₀ μ₁ ^ 2 + 7 / 8 * (1 / 4) * D ^ 2 := by
      have hterm : 7 / 8 * (t * (1 - t)) * dist μ₀ μ₁ ^ 2 ≤ 7 / 8 * (1 / 4) * D ^ 2 := by
        calc 7 / 8 * (t * (1 - t)) * dist μ₀ μ₁ ^ 2
            ≤ 7 / 8 * (1 / 4) * dist μ₀ μ₁ ^ 2 := by gcongr
          _ ≤ 7 / 8 * (1 / 4) * D ^ 2 := by gcongr
      linarith
    have h3 : 15 / 8 * (t * (1 - t)) * (D ^ 2 / 32) ≤ 15 / 8 * (1 / 4) * (D ^ 2 / 32) := by
      gcongr
    have h4 : 7 / 8 * (1 / 4) * D ^ 2 + 15 / 8 * (1 / 4) * (D ^ 2 / 32) + 1 / 16 * D ^ 2 ≤
        ((3 / 4 : ℝ) * D) ^ 2 := by
      have : ((3 / 4 : ℝ) * D) ^ 2 = 9 / 16 * D ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg D]
    unfold IsStrongRoughIntermediate
    linarith
  refine ⟨η, hac_η, hbdd_univ.subset (subset_univ _), hstrong, fun N' hN' ↦ ?_⟩
  have hN'_one : 1 ≤ N' := hN.trans hN'
  have hN'_pos : 0 < N' := lt_of_lt_of_le one_pos hN'_one
  have hbot : TauCeti.renyiEntropy N' Measure.count
      ((η : ProbabilityMeasure (DiscreteCounterexample D)) :
        Measure (DiscreteCounterexample D)) = ⊥ := by
    rw [TauCeti.renyiEntropy_eq_neg_lintegral hN'_pos, EReal.neg_eq_bot_iff,
      EReal.coe_ennreal_eq_top_iff, hη_coe]
    have h_eq : η_m = Measure.count.withDensity (fun x ↦ η_m {x}) := by
      refine Measure.ext_of_singleton fun x ↦ ?_
      rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac, Measure.count_singleton, one_smul]
    have hrn : η_m.rnDeriv Measure.count =ᵐ[Measure.count] fun x ↦ η_m {x} := by
      conv_lhs => rw [h_eq]
      exact Measure.rnDeriv_withDensity₀ Measure.count Measurable.of_discrete.aemeasurable
    have hsum_top : ∫⁻ x : DiscreteCounterexample D,
        η_m.rnDeriv Measure.count x * η_m.rnDeriv Measure.count x ^ (-N'⁻¹) ∂Measure.count = ⊤ := by
      have hcongr : ∫⁻ x : DiscreteCounterexample D,
          η_m.rnDeriv Measure.count x * η_m.rnDeriv Measure.count x ^ (-N'⁻¹) ∂Measure.count =
          ∫⁻ x : DiscreteCounterexample D, η_m {x} * η_m {x} ^ (-N'⁻¹) ∂Measure.count := by
        refine lintegral_congr_ae ?_
        filter_upwards [hrn] with x hx
        rw [hx]
      rw [hcongr, lintegral_countable' _]
      set Z := ∑' j : ℕ, counterexampleWeight j
      have hZ_pos : 0 < Z :=
        counterexampleWeight_summable.tsum_pos (fun i ↦ (counterexampleWeight_pos i).le) 0
          (counterexampleWeight_pos 0)
      have hp0 : 0 ≤ 1 - N'⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hN'_one)
      have hp1 : 1 - N'⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr hN'_pos)
      have h16_pos : 0 < (1 / 16 : ℝ) ^ (1 - N'⁻¹) := Real.rpow_pos_of_pos (by norm_num) _
      have hterm_ge : ∀ i : ℕ,
          ENNReal.ofReal ((1 / 16 : ℝ) ^ (1 - N'⁻¹) *
            (counterexampleWeight i / Z) ^ (1 - N'⁻¹)) ≤
          η_m {⟨i⟩} * η_m {⟨i⟩} ^ (-N'⁻¹) := by
        intro i
        have hi_le : ENNReal.ofReal (1 / 16) * counterexampleInfProb D {⟨i⟩} ≤ η_m {⟨i⟩} := by
          simp only [η_m, add_apply, smul_apply, smul_eq_mul, w₂]
          exact le_add_of_nonneg_left bot_le
        have hpos_i : 0 < ENNReal.ofReal (1 / 16) * counterexampleInfProb D {⟨i⟩} := by
          rw [counterexampleInfProb_singleton]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
            (ENNReal.ofReal_pos.mpr (div_pos (counterexampleWeight_pos i) hZ_pos)).ne'
        have hη_ne0 : η_m {⟨i⟩} ≠ 0 := (lt_of_lt_of_le hpos_i hi_le).ne'
        have h1N : η_m {⟨i⟩} * η_m {⟨i⟩} ^ (-N'⁻¹) = η_m {⟨i⟩} ^ (1 - N'⁻¹) := by
          conv_lhs => lhs; rw [← ENNReal.rpow_one (η_m {⟨i⟩})]
          rw [← ENNReal.rpow_add _ _ hη_ne0 (measure_ne_top η_m _), ← sub_eq_add_neg]
        rw [h1N]
        calc ENNReal.ofReal ((1 / 16 : ℝ) ^ (1 - N'⁻¹) *
              (counterexampleWeight i / Z) ^ (1 - N'⁻¹))
            = (ENNReal.ofReal (1 / 16) * counterexampleInfProb D {⟨i⟩}) ^ (1 - N'⁻¹) := by
              rw [counterexampleInfProb_singleton]
              dsimp only [Z]
              rw [← ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_rpow_of_nonneg
                  (mul_nonneg (by norm_num) (div_nonneg (counterexampleWeight_pos i).le hZ_pos.le))
                  hp0,
                Real.mul_rpow (by norm_num)
                  (div_nonneg (counterexampleWeight_pos i).le hZ_pos.le)]
          _ ≤ η_m {⟨i⟩} ^ (1 - N'⁻¹) := ENNReal.rpow_le_rpow hi_le hp0
      have htsum_eq :
          (∑' x : DiscreteCounterexample D, η_m {x} * η_m {x} ^ (-N'⁻¹)) =
            ∑' i : ℕ, η_m {⟨i⟩} * η_m {⟨i⟩} ^ (-N'⁻¹) :=
        (Equiv.tsum_eq (⟨fun i ↦ ⟨i⟩, fun x ↦ x.val, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
          ℕ ≃ DiscreteCounterexample D) _).symm
      simp only [Measure.count_singleton, mul_one]
      rw [htsum_eq]
      by_contra hntop
      have hsum_real : Summable fun i : ℕ ↦ (η_m {⟨i⟩} * η_m {⟨i⟩} ^ (-N'⁻¹)).toReal :=
        ENNReal.summable_toReal hntop
      have hsum_prod : Summable fun i : ℕ ↦
          (1 / 16 : ℝ) ^ (1 - N'⁻¹) * (counterexampleWeight i / Z) ^ (1 - N'⁻¹) := by
        refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg h16_pos.le
            (Real.rpow_nonneg (div_nonneg (counterexampleWeight_pos i).le hZ_pos.le) _))
          (fun i ↦ ?_) hsum_real
        have hle := hterm_ge i
        have hterm_top : η_m {⟨i⟩} * η_m {⟨i⟩} ^ (-N'⁻¹) ≠ ⊤ :=
          ne_top_of_tsum_ne_top hntop i
        have hmono := ENNReal.toReal_mono hterm_top hle
        rwa [ENNReal.toReal_ofReal (mul_nonneg h16_pos.le
          (Real.rpow_nonneg (div_nonneg (counterexampleWeight_pos i).le hZ_pos.le) _))] at hmono
      have hsum_w : Summable fun i : ℕ ↦ counterexampleWeight i ^ (1 - N'⁻¹) := by
        have h1 := hsum_prod.mul_left (((1 / 16 : ℝ) ^ (1 - N'⁻¹))⁻¹ * Z ^ (1 - N'⁻¹))
        refine h1.congr fun i ↦ ?_
        rw [Real.div_rpow (counterexampleWeight_pos i).le hZ_pos.le]
        have hZp : Z ^ (1 - N'⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hZ_pos _).ne'
        field_simp [h16_pos.ne', hZp]
      exact counterexampleWeight_rpow_not_summable hp0 hp1 hsum_w
    exact hsum_top
  rw [hbot]
  exact bot_le

end LocallyFiniteCounterexample

/-! ### 3. Theorem 8: Logarithmic-Mass Bonnet–Myers under `RoughLambdaCurv` -/

section LogarithmicBonnetMyers

section LogBMAlgebra

-- tier: T0
theorem log_bm_optimal_t_mem_Icc {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Real.sqrt A / (Real.sqrt A + Real.sqrt B) ∈ Icc (0 : ℝ) 1 := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  refine ⟨div_nonneg hsA.le (by linarith), ?_⟩
  exact div_le_one_of_le₀ (by linarith) (by linarith)

-- tier: T0
theorem log_bm_optimal_t_pos_sub {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    0 < Real.sqrt A / (Real.sqrt A + Real.sqrt B) ∧
      0 < 1 - Real.sqrt A / (Real.sqrt A + Real.sqrt B) := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  refine ⟨div_pos hsA (by linarith), ?_⟩
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

-- tier: T0
theorem log_bm_optimal_t_identity {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    let t := Real.sqrt A / (Real.sqrt A + Real.sqrt B)
    (1 - t) * A + t * B = t * (1 - t) * (Real.sqrt A + Real.sqrt B) ^ 2 := by
  intro t
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hden : Real.sqrt A + Real.sqrt B ≠ 0 := by linarith
  have hA_sq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have hB_sq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
  dsimp only [t]
  field_simp [hden]
  nlinarith [hA_sq, hB_sq]

-- tier: T0
theorem log_bm_sq_bound {K A B D : ℝ} (hK : 0 < K) (hA : 0 < A) (hB : 0 < B) (_hD : 0 ≤ D)
    (h : let t := Real.sqrt A / (Real.sqrt A + Real.sqrt B)
      0 ≤ (1 - t) * A + t * B - K / 2 * t * (1 - t) * D ^ 2) :
    D ≤ Real.sqrt (2 / K) * (Real.sqrt A + Real.sqrt B) := by
  dsimp only at h
  set t := Real.sqrt A / (Real.sqrt A + Real.sqrt B)
  have ht := log_bm_optimal_t_pos_sub hA hB
  have hid := log_bm_optimal_t_identity hA hB
  dsimp only at hid
  rw [hid] at h
  have hprod : 0 < K / 2 * t * (1 - t) :=
    mul_pos (mul_pos (half_pos hK) ht.1) ht.2
  have hsq : D ^ 2 ≤ (Real.sqrt (2 / K) * (Real.sqrt A + Real.sqrt B)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hle : K / 2 * t * (1 - t) * D ^ 2 ≤
        K / 2 * t * (1 - t) * (2 / K * (Real.sqrt A + Real.sqrt B) ^ 2) := by
      have heq : K / 2 * t * (1 - t) * (2 / K * (Real.sqrt A + Real.sqrt B) ^ 2) =
          t * (1 - t) * (Real.sqrt A + Real.sqrt B) ^ 2 := by
        field_simp [hK.ne']
      linarith
    exact le_of_mul_le_mul_left hle hprod
  have hrhs : 0 ≤ Real.sqrt (2 / K) * (Real.sqrt A + Real.sqrt B) := by positivity
  exact (abs_le_of_sq_le_sq' hsq hrhs).2

-- tier: T0
theorem log_bm_sqrt_sum_le_sqrt_eight {K m_min mu mv : ℝ} (hK : 0 < K) (hm_min : 0 < m_min)
    (hmu_min : m_min ≤ mu) (hmv_min : m_min ≤ mv) (hmu1 : mu ≤ 1) (_hmv1 : mv ≤ 1) :
    Real.sqrt (2 / K) * (Real.sqrt (-Real.log mu) + Real.sqrt (-Real.log mv)) ≤
      Real.sqrt ((8 / K) * Real.log (1 / m_min)) := by
  have hmu_pos : 0 < mu := hm_min.trans_le hmu_min
  have hmv_pos : 0 < mv := hm_min.trans_le hmv_min
  have hlog_inv : Real.log (1 / m_min) = -Real.log m_min := by simp
  have hAu : -Real.log mu ≤ Real.log (1 / m_min) := by
    rw [hlog_inv, neg_le_neg_iff]
    exact Real.log_le_log hm_min hmu_min
  have hAv : -Real.log mv ≤ Real.log (1 / m_min) := by
    rw [hlog_inv, neg_le_neg_iff]
    exact Real.log_le_log hm_min hmv_min
  have hlog_nn : 0 ≤ Real.log (1 / m_min) :=
    Real.log_nonneg (one_le_one_div hm_min (hmu_min.trans hmu1))
  have hs_sum : Real.sqrt (-Real.log mu) + Real.sqrt (-Real.log mv) ≤
      2 * Real.sqrt (Real.log (1 / m_min)) := by
    linarith [Real.sqrt_le_sqrt hAu, Real.sqrt_le_sqrt hAv]
  calc Real.sqrt (2 / K) * (Real.sqrt (-Real.log mu) + Real.sqrt (-Real.log mv))
      ≤ Real.sqrt (2 / K) * (2 * Real.sqrt (Real.log (1 / m_min))) :=
        mul_le_mul_of_nonneg_left hs_sum (Real.sqrt_nonneg _)
    _ = Real.sqrt ((8 / K) * Real.log (1 / m_min)) := by
        have h2 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        conv_lhs => arg 2; arg 1; rw [h2]
        rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
        congr 1
        ring

-- tier: T0
theorem log_bm_crossover_iff {K N m_min : ℝ} (hK : 0 < K) (hN : 1 ≤ N)
    (hm_pos : 0 < m_min) (hm_le : m_min ≤ 1) :
    Real.sqrt ((8 / K) * Real.log (1 / m_min)) < Real.pi * Real.sqrt ((N - 1) / K) ↔
      1 / m_min < Real.exp (Real.pi ^ 2 * (N - 1) / 8) := by
  have hlog_nn : 0 ≤ Real.log (1 / m_min) := Real.log_nonneg (one_le_one_div hm_pos hm_le)
  have hN0 : 0 ≤ N - 1 := sub_nonneg.mpr hN
  have hinv_pos : 0 < 1 / m_min := one_div_pos.mpr hm_pos
  conv_lhs => rw [← Real.sqrt_sq Real.pi_pos.le, ← Real.sqrt_mul (by positivity)]
  rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hmul : (8 / K) * Real.log (1 / m_min) < Real.pi ^ 2 * ((N - 1) / K) ↔
      Real.log (1 / m_min) < Real.pi ^ 2 * (N - 1) / 8 := by
    have hK8 : 0 < 8 / K := by positivity
    calc (8 / K) * Real.log (1 / m_min) < Real.pi ^ 2 * ((N - 1) / K)
        ↔ (8 / K) * Real.log (1 / m_min) < (8 / K) * (Real.pi ^ 2 * (N - 1) / 8) := by
          have : Real.pi ^ 2 * ((N - 1) / K) = (8 / K) * (Real.pi ^ 2 * (N - 1) / 8) := by
            field_simp [hK.ne']
          rw [this]
      _ ↔ Real.log (1 / m_min) < Real.pi ^ 2 * (N - 1) / 8 := mul_lt_mul_iff_right₀ hK8
  rw [hmul, Real.log_lt_iff_lt_exp hinv_pos]

-- tier: T0
theorem log_bm_sharpness_ratio_formula {K l : ℝ} (hK : 0 < K) (hl1 : 1 < l) :
    2 * Real.sqrt (2 * (1 - l ^ (-1 / 2 : ℝ)) * l / K) / Real.sqrt ((8 / K) * l) =
      Real.sqrt (1 - l ^ (-1 / 2 : ℝ)) := by
  have hl0 : 0 < l := zero_lt_one.trans hl1
  have hl_rpow : l ^ (-1 / 2 : ℝ) < 1 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hl0.le,
      inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow hl1 (by norm_num)
  have hsub : 0 ≤ 1 - l ^ (-1 / 2 : ℝ) := by linarith
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hprod_nn : 0 ≤ 4 * (2 * (1 - l ^ (-1 / 2 : ℝ)) * l / K) :=
    mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsub) hl0.le) hK.le)
  conv_lhs => arg 1; arg 1; rw [h2]
  conv_lhs => arg 1; rw [← Real.sqrt_mul (by norm_num)]
  rw [← Real.sqrt_div hprod_nn]
  congr 1
  field_simp [hK.ne', hl0.ne']
  ring

-- tier: T0
theorem quantile_eps_exp_mul_log {l : ℝ} (hl1 : 1 < l) :
    Real.exp (-(1 - l ^ (-1 / 2 : ℝ)) * l) =
      Real.exp (-l) * Real.exp (Real.sqrt l) := by
  have hl0 : 0 < l := zero_lt_one.trans hl1
  have h1 : l ^ (-1 / 2 : ℝ) * l = Real.sqrt l := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 2; rw [← Real.rpow_one l]
    rw [← Real.rpow_add hl0]
    norm_num
  have h2 : -(1 - l ^ (-1 / 2 : ℝ)) * l = -l + Real.sqrt l := by linarith [h1]
  rw [h2, Real.exp_add]

end LogBMAlgebra

section LogBMPart1

private theorem cond_singleton_eq_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {m : Measure X} {u : X} (hm0 : m {u} ≠ 0) (hmtop : m {u} ≠ ∞) :
    m[|{u}] = Measure.dirac u := by
  ext s hs
  rw [ProbabilityTheory.cond_apply (measurableSet_singleton u), Measure.dirac_apply' u hs]
  by_cases hu : u ∈ s
  · have hinter : {u} ∩ s = {u} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hu)
    rw [hinter, ENNReal.inv_mul_cancel hm0 hmtop, Set.indicator_of_mem hu, Pi.one_apply]
  · have hinter : {u} ∩ s = ∅ := Set.singleton_inter_eq_empty.mpr hu
    rw [hinter, measure_empty, mul_zero, Set.indicator_of_notMem hu]

private theorem isCoupling_dirac_ae_eq {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {q : Measure (X × X)} {u v : X}
    (hq : TauCeti.IsCoupling q (Measure.dirac u) (Measure.dirac v)) :
    ∀ᵐ p ∂q, p = (u, v) := by
  rw [ae_iff]
  have hsub : {p : X × X | p ≠ (u, v)} ⊆ (Prod.fst ⁻¹' ({u}ᶜ)) ∪ (Prod.snd ⁻¹' ({v}ᶜ)) := by
    intro ⟨a, b⟩ hab
    by_contra hmem
    simp only [mem_union, mem_preimage, mem_compl_iff, mem_singleton_iff, not_or, not_not] at hmem
    exact hab (Prod.ext hmem.1 hmem.2)
  have hle : q {p : X × X | p ≠ (u, v)} ≤
      q (Prod.fst ⁻¹' ({u}ᶜ)) + q (Prod.snd ⁻¹' ({v}ᶜ)) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hfst : q (Prod.fst ⁻¹' ({u}ᶜ)) = 0 := by
    rw [← Measure.fst_apply (measurableSet_singleton u).compl,
      hq.fst_eq, Measure.dirac_apply' u (measurableSet_singleton u).compl]
    simp
  have hsnd : q (Prod.snd ⁻¹' ({v}ᶜ)) = 0 := by
    rw [← Measure.snd_apply (measurableSet_singleton v).compl,
      hq.snd_eq, Measure.dirac_apply' v (measurableSet_singleton v).compl]
    simp
  rw [hfst, hsnd, add_zero] at hle
  exact le_antisymm hle bot_le

private theorem perturbedWassersteinLambdaPlus_dirac {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [BorelSpace X] [SecondCountableTopology X]
    {Λ h : ℝ} (_hΛ : 0 < Λ) (_hh : 0 ≤ h) (u v : X) :
    perturbedWassersteinLambdaPlus Λ h (Measure.dirac u) (Measure.dirac v) =
      max (Λ⁻¹ * dist u v - h) 0 := by
  have hcost_nn : 0 ≤ max (Λ⁻¹ * dist u v - h) 0 := le_max_right _ _
  have hcoup0 : TauCeti.IsCoupling ((Measure.dirac u).prod (Measure.dirac v))
      (Measure.dirac u) (Measure.dirac v) :=
    ⟨by simp, by simp⟩
  have heq : perturbedWassersteinEDistLambdaPlus Λ h (Measure.dirac u) (Measure.dirac v) =
      ENNReal.ofReal (max (Λ⁻¹ * dist u v - h) 0) := by
    refine le_antisymm ?_ ?_
    · refine (iInf₂_le ((Measure.dirac u).prod (Measure.dirac v)) hcoup0).trans_eq ?_
      rw [Measure.dirac_prod_dirac, lintegral_dirac,
        ENNReal.ofReal_pow hcost_nn, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    · refine le_iInf₂ fun q hq ↦ ?_
      have : IsProbabilityMeasure q := hq.isProbabilityMeasure
      have hae := isCoupling_dirac_ae_eq hq
      have hlint : ∫⁻ p : X × X, ENNReal.ofReal ((max (Λ⁻¹ * dist p.1 p.2 - h) 0) ^ 2) ∂q =
          ENNReal.ofReal ((max (Λ⁻¹ * dist u v - h) 0) ^ 2) := by
        have hcon : ∫⁻ p : X × X, ENNReal.ofReal ((max (Λ⁻¹ * dist p.1 p.2 - h) 0) ^ 2) ∂q =
            ∫⁻ _ : X × X, ENNReal.ofReal ((max (Λ⁻¹ * dist u v - h) 0) ^ 2) ∂q :=
          lintegral_congr_ae (hae.mono fun p hp ↦ by rw [hp])
        rw [hcon, lintegral_const, measure_univ, mul_one]
      rw [hlint, ENNReal.ofReal_pow hcost_nn, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
  rw [perturbedWassersteinLambdaPlus, heq, ENNReal.toReal_ofReal hcost_nn]

/-- **Theorem 8(1) — Pairwise Logarithmic-Mass Bonnet–Myers Bound**:
on any finite metric probability space `(V, d, m)` with full support satisfying
`RoughLambdaCurv M Λ h K` (`Λ ≥ 1`, `h ≥ 0`, `K > 0`), any two distinct vertices `u ≠ v`
satisfy `d(u, v) ≤ Λ * (√(2/K) * (√(-log m({u})) + √(-log m({v}))) + h)` and hence
`d(u, v) ≤ Λ * (√((8/K) log(1 / m_min)) + h)`. -/
theorem thm_logarithmic_bonnet_myers_pairwise {V : Type*} [Fintype V] [MetricSpace V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [BorelSpace V]
    (M : TauCeti.MetricMeasureSpace V) [IsProbabilityMeasure M.reference]
    (hsupp : M.support = Set.univ)
    {Λ h K m_min : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hm_min_pos : 0 < m_min) (hm_min : ∀ w : V, m_min ≤ (M.reference {w}).toReal)
    (hCurv : RoughLambdaCurv M Λ h K) (u v : V) :
    (u ≠ v →
      dist u v ≤ Λ * (Real.sqrt (2 / K) *
        (Real.sqrt (-Real.log (M.reference {u}).toReal) +
          Real.sqrt (-Real.log (M.reference {v}).toReal)) + h)) ∧
    dist u v ≤ Λ * (Real.sqrt ((8 / K) * Real.log (1 / m_min)) + h) := by
  have hΛpos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hm_pos (w : V) : 0 < M.reference {w} :=
    (M.mem_support_iff w).mp (hsupp ▸ mem_univ w) {w} (isOpen_discrete _ |>.mem_nhds rfl)
  have hm_le_one (w : V) : (M.reference {w}).toReal ≤ 1 := by
    have hle : M.reference {w} ≤ M.reference Set.univ := measure_mono (subset_univ _)
    rw [measure_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hm_real_pos (w : V) : 0 < (M.reference {w}).toReal :=
    ENNReal.toReal_pos (hm_pos w).ne' (measure_ne_top _ _)
  have hpair : ∀ hne : u ≠ v,
      dist u v ≤ Λ * (Real.sqrt (2 / K) *
        (Real.sqrt (-Real.log (M.reference {u}).toReal) +
          Real.sqrt (-Real.log (M.reference {v}).toReal)) + h) := by
    intro hne
    have hsum_le : M.reference {u} + M.reference {v} ≤ 1 := by
      have hdisj : Disjoint ({u} : Set V) {v} := disjoint_singleton.mpr hne
      calc M.reference {u} + M.reference {v}
          = M.reference ({u} ∪ {v}) :=
            (measure_union hdisj (measurableSet_singleton v)).symm
        _ ≤ M.reference Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    have hmu_lt : (M.reference {u}).toReal < 1 := by
      have h1 : (M.reference {u}).toReal + (M.reference {v}).toReal ≤ 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hsum_le)
      linarith [hm_real_pos v]
    have hmv_lt : (M.reference {v}).toReal < 1 := by
      have h1 : (M.reference {u}).toReal + (M.reference {v}).toReal ≤ 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hsum_le)
      linarith [hm_real_pos u]
    have hA : 0 < -Real.log (M.reference {u}).toReal :=
      neg_pos.mpr (Real.log_neg (hm_real_pos u) hmu_lt)
    have hB : 0 < -Real.log (M.reference {v}).toReal :=
      neg_pos.mpr (Real.log_neg (hm_real_pos v) hmv_lt)
    by_cases hsmall : dist u v ≤ Λ * h
    · refine hsmall.trans ?_
      have hnn : 0 ≤ Real.sqrt (2 / K) *
          (Real.sqrt (-Real.log (M.reference {u}).toReal) +
            Real.sqrt (-Real.log (M.reference {v}).toReal)) := by positivity
      nlinarith
    push Not at hsmall
    obtain ⟨μu, hμu_coe, hμu_bdd, hμu_ac⟩ := TauCeti.WassersteinSpace.exists_coe_eq_cond
      (p := 2) (measurableSet_singleton u) (Bornology.isBounded_singleton) (hm_pos u).ne'
      (measure_ne_top M.reference _)
    obtain ⟨μv, hμv_coe, hμv_bdd, hμv_ac⟩ := TauCeti.WassersteinSpace.exists_coe_eq_cond
      (p := 2) (measurableSet_singleton v) (Bornology.isBounded_singleton) (hm_pos v).ne'
      (measure_ne_top M.reference _)
    have hEu : TauCeti.boltzmannEntropy M.reference ((μu : ProbabilityMeasure V) : Measure V) =
        ((-Real.log (M.reference {u}).toReal : ℝ) : EReal) := by
      rw [hμu_coe]
      exact boltzmannEntropy_cond M.reference (measurableSet_singleton u) (hm_pos u).ne'
    have hEv : TauCeti.boltzmannEntropy M.reference ((μv : ProbabilityMeasure V) : Measure V) =
        ((-Real.log (M.reference {v}).toReal : ℝ) : EReal) := by
      rw [hμv_coe]
      exact boltzmannEntropy_cond M.reference (measurableSet_singleton v) (hm_pos v).ne'
    set t := Real.sqrt (-Real.log (M.reference {u}).toReal) /
      (Real.sqrt (-Real.log (M.reference {u}).toReal) +
        Real.sqrt (-Real.log (M.reference {v}).toReal))
    obtain ⟨η, hη_ac, _, _, hη_ent⟩ := hCurv hμu_ac hμv_ac hμu_bdd hμv_bdd
      (by rw [hEu]; exact EReal.coe_ne_top _) (by rw [hEv]; exact EReal.coe_ne_top _)
      t (log_bm_optimal_t_mem_Icc hA hB)
    have hη_nn : (0 : EReal) ≤
        TauCeti.boltzmannEntropy M.reference ((η : ProbabilityMeasure V) : Measure V) :=
      boltzmannEntropy_nonneg_of_isProbabilityMeasure M.reference _
    have hd_signed : perturbedWassersteinLambdaSigned K Λ h
        ((μu : ProbabilityMeasure V) : Measure V)
        ((μv : ProbabilityMeasure V) : Measure V) = Λ⁻¹ * dist u v - h := by
      rw [perturbedWassersteinLambdaSigned]
      split_ifs with hk
      · rw [hμu_coe, hμv_coe,
          cond_singleton_eq_dirac (hm_pos u).ne' (measure_ne_top _ _),
          cond_singleton_eq_dirac (hm_pos v).ne' (measure_ne_top _ _),
          perturbedWassersteinLambdaPlus_dirac hΛpos hh u v]
        have hpos : 0 < Λ⁻¹ * dist u v - h := by
          rw [sub_pos, inv_mul_eq_div, lt_div_iff₀ hΛpos]
          linarith
        exact max_eq_left hpos.le
      · exact (hk hK.le).elim
    rw [hEu, hEv, hd_signed] at hη_ent
    have hle_ereal : (0 : EReal) ≤
        (((1 - t) * (-Real.log (M.reference {u}).toReal) +
          t * (-Real.log (M.reference {v}).toReal) -
          K / 2 * t * (1 - t) * (Λ⁻¹ * dist u v - h) ^ 2 : ℝ) : EReal) := by
      refine hη_nn.trans (hη_ent.trans_eq ?_)
      push_cast
      rfl
    have hle_real : 0 ≤ (1 - t) * (-Real.log (M.reference {u}).toReal) +
        t * (-Real.log (M.reference {v}).toReal) -
        K / 2 * t * (1 - t) * (Λ⁻¹ * dist u v - h) ^ 2 :=
      EReal.coe_le_coe_iff.mp hle_ereal
    have hD_nn : 0 ≤ Λ⁻¹ * dist u v - h := by
      rw [sub_nonneg, inv_mul_eq_div, le_div_iff₀ hΛpos]
      linarith
    have hbound := log_bm_sq_bound hK hA hB hD_nn hle_real
    have hmul := mul_le_mul_of_nonneg_left (by linarith : Λ⁻¹ * dist u v ≤
      Real.sqrt (2 / K) * (Real.sqrt (-Real.log (M.reference {u}).toReal) +
        Real.sqrt (-Real.log (M.reference {v}).toReal)) + h) hΛpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hΛpos.ne', one_mul] at hmul
  refine ⟨hpair, ?_⟩
  by_cases huv : u = v
  · subst huv
    rw [dist_self]
    have hlog_nn : 0 ≤ Real.log (1 / m_min) :=
      Real.log_nonneg (one_le_one_div hm_min_pos ((hm_min u).trans (hm_le_one u)))
    positivity
  · refine (hpair huv).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hΛpos.le
    exact add_le_add (log_bm_sqrt_sum_le_sqrt_eight hK hm_min_pos (hm_min u) (hm_min v)
      (hm_le_one u) (hm_le_one v)) le_rfl

/-- **Theorem 8(1) — Logarithmic-Mass Bonnet–Myers Diameter Bound**:
`diam(V, d) ≤ Λ * (√((8/K) * log(1 / m_min)) + h)`. -/
theorem thm_logarithmic_bonnet_myers_diam {V : Type*} [Fintype V] [MetricSpace V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [BorelSpace V]
    (M : TauCeti.MetricMeasureSpace V) [IsProbabilityMeasure M.reference]
    (hsupp : M.support = Set.univ)
    {Λ h K m_min : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hm_min_pos : 0 < m_min) (hm_min : ∀ w : V, m_min ≤ (M.reference {w}).toReal)
    (hCurv : RoughLambdaCurv M Λ h K) :
    Metric.diam (Set.univ : Set V) ≤ Λ * (Real.sqrt ((8 / K) * Real.log (1 / m_min)) + h) := by
  obtain ⟨w₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure M.reference
  have hΛpos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hm_le_one : (M.reference {w₀}).toReal ≤ 1 := by
    have hle : M.reference {w₀} ≤ M.reference Set.univ := measure_mono (subset_univ _)
    rw [measure_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hlog_nn : 0 ≤ Real.log (1 / m_min) :=
    Real.log_nonneg (one_le_one_div hm_min_pos ((hm_min w₀).trans hm_le_one))
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun u _ v _ ↦ ?_
  exact (thm_logarithmic_bonnet_myers_pairwise M hsupp hΛ hh hK hm_min_pos hm_min hCurv u v).2

end LogBMPart1

section LogBMPart2PartitionStability

private theorem map_partProj_liftMeasure_local {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {m : Measure X} [IsFiniteMeasure m] {A : Y → Set X}
    (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y)) (ν : Measure Y) :
    (liftMeasure m A ν).map (partProj A hAu) = ν := by
  refine Measure.ext fun S _ ↦ ?_
  have hΦ := measurable_partProj hAm hAd hAu
  have hcell (y : Y) : liftMeasure m A ν (A y) = ν {y} := by
    rw [liftMeasure, withDensity_apply _ (hAm y)]
    have hcon : Set.EqOn (liftDensity m A ν) (fun _ ↦ ν {y} / m (A y)) (A y) := by
      intro x hx
      classical
      unfold liftDensity
      rw [Finset.sum_eq_single y (fun y' _ hy' ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp (hAd hy'.symm) hx) _)
        (fun hy ↦ (hy (Finset.mem_univ y)).elim)]
      exact Set.indicator_of_mem hx _
    rw [setLIntegral_congr_fun (hAm y) hcon, setLIntegral_const,
      ENNReal.div_mul_cancel (hApos y).ne' (measure_ne_top m (A y))]
  rw [Measure.map_apply hΦ (MeasurableSet.of_discrete)]
  have hpre : partProj A hAu ⁻¹' S = ⋃ y ∈ S, A y := by
    ext x
    simp only [mem_preimage, mem_iUnion]
    exact ⟨fun hx ↦ ⟨partProj A hAu x, hx, partProj_mem hAu x⟩,
      fun ⟨y, hyS, hxy⟩ ↦ (partProj_eq_of_mem hAd hAu hxy) ▸ hyS⟩
  have hFin : S.Finite := Set.toFinite S
  have hpre' : partProj A hAu ⁻¹' S = ⋃ y ∈ hFin.toFinset, A y := by
    rw [hpre]
    ext x
    simp
  have hS_sing : (⋃ y ∈ hFin.toFinset, ({y} : Set Y)) = S := by
    ext y
    simp
  rw [hpre', measure_biUnion_finset (fun y₁ _ y₂ _ hne ↦ hAd hne) (fun y _ ↦ hAm y)]
  simp_rw [hcell]
  rw [← measure_biUnion_finset (fun y₁ _ y₂ _ hne ↦ disjoint_singleton.mpr hne)
    (fun y _ ↦ measurableSet_singleton y), hS_sing]

private theorem isProbabilityMeasure_liftMeasure_local {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {m : Measure X} [IsFiniteMeasure m] {A : Y → Set X}
    (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (liftMeasure m A ν) := by
  refine ⟨?_⟩
  have hmap := map_partProj_liftMeasure_local hAm hAd hAu hApos ν
  have huniv := congrArg (· Set.univ) hmap
  rw [Measure.map_apply (measurable_partProj hAm hAd hAu) MeasurableSet.univ,
    preimage_univ, measure_univ (μ := ν)] at huniv
  exact huniv

private theorem ae_rnDeriv_liftMeasure_local {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {m : Measure X} [IsFiniteMeasure m] {A : Y → Set X}
    (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    (ν : Measure Y) [IsFiniteMeasure ν] :
    (liftMeasure m A ν).rnDeriv m =ᵐ[m]
      fun x ↦ ν.rnDeriv (∑ y : Y, m (A y) • Measure.dirac y) (partProj A hAu x) := by
  have : IsFiniteMeasure (∑ y : Y, m (A y) • Measure.dirac y) :=
    isFiniteMeasure_sum_smul_dirac m A
  have hmeas_d : Measurable (liftDensity m A ν) := by
    classical
    exact Finset.measurable_sum Finset.univ fun y _ ↦ measurable_const.indicator (hAm y)
  unfold liftMeasure
  filter_upwards [Measure.rnDeriv_withDensity₀ m hmeas_d.aemeasurable] with x hx
  rw [hx]
  have hden : liftDensity m A ν x =
      ν {partProj A hAu x} / m (A (partProj A hAu x)) := by
    classical
    unfold liftDensity
    rw [Finset.sum_eq_single (partProj A hAu x)
      (fun y' _ hy' ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (hAd hy'.symm) (partProj_mem hAu x)) _)
      (fun hy ↦ (hy (Finset.mem_univ _)).elim)]
    exact Set.indicator_of_mem (partProj_mem hAu x) _
  rw [hden]
  have hmY : (∑ y : Y, m (A y) • Measure.dirac y) {partProj A hAu x} =
      m (A (partProj A hAu x)) := by
    classical
    simp only [VoronoiDiscretization.measure_finset_sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply]
    rw [Finset.sum_eq_single (partProj A hAu x)
      (fun y _ hy ↦ by simp [hy.symm])
      (fun hy ↦ (hy (Finset.mem_univ _)).elim)]
    simp
  rw [Measure.rnDeriv_eq_measure_singleton_div
    (hmY ▸ (hApos _).ne') (hmY ▸ measure_ne_top m _), hmY]

private theorem ac_of_singleton_pos_finite {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν m_Y : Measure Y) (hm_pos : ∀ y : Y, 0 < m_Y {y}) :
    ν ≪ m_Y := by
  intro E hmE
  by_cases hne : E.Nonempty
  · obtain ⟨y, hy⟩ := hne
    have h0 : m_Y {y} = 0 :=
      le_antisymm (hmE ▸ measure_mono (Set.singleton_subset_iff.mpr hy)) bot_le
    exact ((hm_pos y).ne' h0).elim
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private theorem boltzmannEntropy_liftMeasure_eq_local {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {m : Measure X} [IsFiniteMeasure m] {A : Y → Set X}
    (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    (ν : Measure Y) [IsFiniteMeasure ν] :
    TauCeti.boltzmannEntropy m (liftMeasure m A ν) =
      TauCeti.boltzmannEntropy (∑ y : Y, m (A y) • Measure.dirac y) ν := by
  set m_Y := ∑ y : Y, m (A y) • Measure.dirac y
  have : IsFiniteMeasure m_Y := isFiniteMeasure_sum_smul_dirac m A
  have hmY_pos (y : Y) : 0 < m_Y {y} := by
    classical
    simp only [m_Y, VoronoiDiscretization.measure_finset_sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply]
    rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [hy'.symm])
      (fun hy ↦ (hy (Finset.mem_univ y)).elim)]
    simpa using hApos y
  have hac_Y : ν ≪ m_Y := ac_of_singleton_pos_finite ν m_Y hmY_pos
  have hac_lift : liftMeasure m A ν ≪ m :=
    withDensity_absolutelyContinuous m (liftDensity m A ν)
  have hΦ := measurable_partProj hAm hAd hAu
  have hm_map : m.map (partProj A hAu) = m_Y := map_partProj_eq_sum_smul_dirac m hAm hAd hAu
  have hrn := ae_rnDeriv_liftMeasure_local hAm hAd hAu hApos ν
  rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous hac_lift,
    TauCeti.boltzmannEntropy_of_absolutelyContinuous hac_Y]
  let g_pos : Y → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((ν.rnDeriv m_Y y).toReal * Real.log (ν.rnDeriv m_Y y).toReal)
  let g_neg : Y → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (-((ν.rnDeriv m_Y y).toReal * Real.log (ν.rnDeriv m_Y y).toReal))
  have hg_pos : Measurable g_pos := by
    have := Measure.measurable_rnDeriv ν m_Y
    fun_prop
  have hg_neg : Measurable g_neg := by
    have := Measure.measurable_rnDeriv ν m_Y
    fun_prop
  have hpos : ∫⁻ x, ENNReal.ofReal
      (((liftMeasure m A ν).rnDeriv m x).toReal *
        Real.log ((liftMeasure m A ν).rnDeriv m x).toReal) ∂m =
      ∫⁻ y, g_pos y ∂m_Y := by
    calc _ = ∫⁻ x, g_pos (partProj A hAu x) ∂m :=
          lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only [g_pos]; rw [hx])
      _ = ∫⁻ y, g_pos y ∂(m.map (partProj A hAu)) := (lintegral_map hg_pos hΦ).symm
      _ = ∫⁻ y, g_pos y ∂m_Y := by rw [hm_map]
  have hneg : ∫⁻ x, ENNReal.ofReal
      (-(((liftMeasure m A ν).rnDeriv m x).toReal *
        Real.log ((liftMeasure m A ν).rnDeriv m x).toReal)) ∂m =
      ∫⁻ y, g_neg y ∂m_Y := by
    calc _ = ∫⁻ x, g_neg (partProj A hAu x) ∂m :=
          lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only [g_neg]; rw [hx])
      _ = ∫⁻ y, g_neg y ∂(m.map (partProj A hAu)) := (lintegral_map hg_neg hΦ).symm
      _ = ∫⁻ y, g_neg y ∂m_Y := by rw [hm_map]
  by_cases htop : ∫⁻ y, g_pos y ∂m_Y = ∞
  · rw [TauCeti.potentialEnergy_eq_top_iff.mpr (hpos.trans htop),
      TauCeti.potentialEnergy_eq_top_iff.mpr htop]
  · rw [TauCeti.potentialEnergy_of_lintegral_ne_top (hpos ▸ htop),
      TauCeti.potentialEnergy_of_lintegral_ne_top htop, hpos, hneg]

private theorem map_partProj_liftCoupling_local {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {m : Measure X} [IsFiniteMeasure m] {A : Y → Set X}
    (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y)) (q_Y : Measure (Y × Y)) :
    (liftCoupling m A q_Y).map (Prod.map (partProj A hAu) (partProj A hAu)) = q_Y := by
  have (y : Y) : IsProbabilityMeasure ((m (A y))⁻¹ • m.restrict (A y)) := ⟨by
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel (hApos y).ne' (measure_ne_top m (A y))]⟩
  set Φ := partProj A hAu
  have hΦ : Measurable Φ := measurable_partProj hAm hAd hAu
  refine Measure.ext fun S _ ↦ ?_
  have hcell (y₁ y₂ : Y) : (liftCoupling m A q_Y) (A y₁ ×ˢ A y₂) = q_Y {(y₁, y₂)} := by
    rw [liftCoupling, VoronoiDiscretization.measure_finset_sum_apply]
    rw [Finset.sum_eq_single (y₁, y₂)]
    · have hc (y : Y) : ((m (A y))⁻¹ • m.restrict (A y)) (A y) = 1 := by
        rw [smul_apply, Measure.restrict_apply_self, smul_eq_mul,
          ENNReal.inv_mul_cancel (hApos y).ne' (measure_ne_top m (A y))]
      rw [smul_apply, Measure.prod_prod, hc y₁, hc y₂, smul_eq_mul, mul_one, mul_one]
    · rintro ⟨y₁', y₂'⟩ _ hne
      rw [smul_apply, Measure.prod_prod, smul_eq_mul]
      by_cases h1 : y₁' = y₁
      · subst h1
        have h2 : y₂' ≠ y₂ := fun h2 ↦ hne (congrArg _ h2)
        have h0 : ((m (A y₂'))⁻¹ • m.restrict (A y₂')) (A y₂) = 0 := by
          rw [smul_apply, Measure.restrict_apply (hAm y₂),
            Set.disjoint_iff_inter_eq_empty.mp (hAd (Ne.symm h2)), measure_empty, smul_eq_mul,
            mul_zero]
        rw [h0, mul_zero, mul_zero]
      · have h0 : ((m (A y₁'))⁻¹ • m.restrict (A y₁')) (A y₁) = 0 := by
          rw [smul_apply, Measure.restrict_apply (hAm y₁),
            Set.disjoint_iff_inter_eq_empty.mp (hAd (Ne.symm h1)), measure_empty, smul_eq_mul,
            mul_zero]
        rw [h0, zero_mul, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Measure.map_apply (hΦ.prodMap hΦ) MeasurableSet.of_discrete]
  have hpre : Prod.map Φ Φ ⁻¹' S = ⋃ p ∈ S, A p.1 ×ˢ A p.2 := by
    ext ⟨x₁, x₂⟩
    simp only [mem_preimage, Prod.map_apply, mem_iUnion, mem_prod]
    exact ⟨fun hx ↦ ⟨(Φ x₁, Φ x₂), hx, partProj_mem hAu x₁, partProj_mem hAu x₂⟩,
      fun ⟨⟨y₁, y₂⟩, hyS, hx₁, hx₂⟩ ↦ by
        dsimp only at hx₁ hx₂
        change (partProj A hAu x₁, partProj A hAu x₂) ∈ S
        rw [partProj_eq_of_mem hAd hAu hx₁, partProj_eq_of_mem hAd hAu hx₂]
        exact hyS⟩
  have hFin : S.Finite := Set.toFinite S
  have hdisj : Pairwise (Disjoint on fun p : Y × Y ↦ A p.1 ×ˢ A p.2) := by
    intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hne
    rw [Function.onFun, Set.disjoint_prod]
    by_cases h1 : a₁ = b₁
    · right; exact hAd (fun h2 ↦ hne (Prod.ext h1 h2))
    · left; exact hAd h1
  have hpre' : Prod.map Φ Φ ⁻¹' S = ⋃ p ∈ hFin.toFinset, A p.1 ×ˢ A p.2 := by
    rw [hpre]
    ext x
    simp
  have hS_sing : (⋃ p ∈ hFin.toFinset, ({p} : Set (Y × Y))) = S := by
    ext p
    simp
  rw [hpre', measure_biUnion_finset (fun p _ q' _ hne ↦ hdisj hne)
      (fun p _ ↦ (hAm p.1).prod (hAm p.2))]
  simp_rw [hcell]
  rw [← measure_biUnion_finset (fun p _ q' _ hne ↦ disjoint_singleton.mpr hne)
    (fun p _ ↦ measurableSet_singleton p), hS_sing]

private theorem isCoupling_liftCoupling_local {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {m : Measure X} [IsFiniteMeasure m] {A : Y → Set X}
    (hAm : ∀ y, MeasurableSet (A y)) (_hAd : Pairwise (Disjoint on A))
    (_hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    {ν₀ ν₁ : Measure Y} {q_Y : Measure (Y × Y)} (hq_Y : TauCeti.IsCoupling q_Y ν₀ ν₁) :
    TauCeti.IsCoupling (liftCoupling m A q_Y) (liftMeasure m A ν₀) (liftMeasure m A ν₁) := by
  have (y : Y) : IsProbabilityMeasure ((m (A y))⁻¹ • m.restrict (A y)) := ⟨by
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel (hApos y).ne' (measure_ne_top m (A y))]⟩
  have hlift_eq (ν : Measure Y) :
      liftMeasure m A ν = ∑ y : Y, (ν {y} / m (A y)) • m.restrict (A y) := by
    ext S hS
    rw [liftMeasure, withDensity_apply _ hS, VoronoiDiscretization.measure_finset_sum_apply]
    have hind : liftDensity m A ν = fun x ↦ ∑ y : Y, (A y).indicator (fun _ ↦ ν {y} / m (A y)) x :=
      rfl
    have hsum_lint : ∫⁻ x in S, (∑ y : Y, (A y).indicator (fun _ ↦ ν {y} / m (A y)) x) ∂m =
        ∑ y : Y, ∫⁻ x in S, (A y).indicator (fun _ ↦ ν {y} / m (A y)) x ∂m := by
      classical
      induction (Finset.univ : Finset Y) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left (measurable_const.indicator (hAm a)), ih]
    rw [hind, hsum_lint]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← withDensity_apply _ hS, withDensity_indicator (hAm y), withDensity_const, smul_apply,
      smul_eq_mul]
  have hsum_fst (y₁ : Y) : (∑ y₂ : Y, q_Y {(y₁, y₂)}) = ν₀ {y₁} := by
    have hprod : ({y₁} : Set Y) ×ˢ (Set.univ : Set Y) =
        ⋃ y₂ ∈ (Finset.univ : Finset Y), ({(y₁, y₂)} : Set (Y × Y)) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [← hq_Y.measure_prod_univ (measurableSet_singleton y₁), hprod,
      measure_biUnion_finset (fun b₁ _ b₂ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
        (fun b _ ↦ measurableSet_singleton _)]
  have hsum_snd (y₂ : Y) : (∑ y₁ : Y, q_Y {(y₁, y₂)}) = ν₁ {y₂} := by
    have hprod : (Set.univ : Set Y) ×ˢ ({y₂} : Set Y) =
        ⋃ y₁ ∈ (Finset.univ : Finset Y), ({(y₁, y₂)} : Set (Y × Y)) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [← hq_Y.measure_univ_prod (measurableSet_singleton y₂), hprod,
      measure_biUnion_finset (fun a₁ _ a₂ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
        (fun a _ ↦ measurableSet_singleton _)]
  constructor
  · rw [liftCoupling, hlift_eq ν₀]
    ext S hS
    rw [Measure.fst_apply hS, VoronoiDiscretization.measure_finset_sum_apply,
      VoronoiDiscretization.measure_finset_sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    have hfst_prod (y₂ : Y) :
        ((((m (A y₁))⁻¹ • m.restrict (A y₁)).prod ((m (A y₂))⁻¹ • m.restrict (A y₂))))
          (Prod.fst ⁻¹' S) = ((m (A y₁))⁻¹ • m.restrict (A y₁)) S := by
      rw [← Measure.fst_apply hS, Measure.fst_prod]
    simp_rw [hfst_prod, ← Finset.sum_mul, hsum_fst y₁, smul_apply, smul_eq_mul,
      div_eq_mul_inv, mul_assoc]
  · rw [liftCoupling, hlift_eq ν₁]
    ext S hS
    rw [Measure.snd_apply hS, VoronoiDiscretization.measure_finset_sum_apply,
      VoronoiDiscretization.measure_finset_sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    have hsnd_prod (y₁ : Y) :
        ((((m (A y₁))⁻¹ • m.restrict (A y₁)).prod ((m (A y₂))⁻¹ • m.restrict (A y₂))))
          (Prod.snd ⁻¹' S) = ((m (A y₂))⁻¹ • m.restrict (A y₂)) S := by
      rw [← Measure.snd_apply hS, Measure.snd_prod]
    simp_rw [hsnd_prod, ← Finset.sum_mul, hsum_snd y₂, smul_apply, smul_eq_mul,
      div_eq_mul_inv, mul_assoc]

private theorem isBounded_univ_of_partition_lift_local {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [Fintype Y] [Nonempty Y] [MetricSpace Y] {m : Measure X}
    {A : Y → Set X} (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    {c_lift : ℝ}
    (hlift_dist : ∀ y₁ y₂ : Y, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂, dist x₁ x₂ ≤ dist y₁ y₂ + c_lift) :
    Bornology.IsBounded (Set.univ : Set X) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero (hApos y₀).ne'
  obtain ⟨D_Y, hD_Y⟩ :=
    Metric.isBounded_iff.mp (Set.finite_univ : (Set.univ : Set Y).Finite).isBounded
  refine Metric.isBounded_iff_subset_closedBall x₀ |>.mpr ⟨D_Y + c_lift, fun x _ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_comm]
  exact (hlift_dist y₀ (partProj A hAu x) x₀ hx₀ x (partProj_mem hAu x)).trans
    (add_le_add (hD_Y (mem_univ y₀) (mem_univ _)) le_rfl)

private theorem wassersteinEDist_liftMeasure_le_add_local {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]
    [Fintype Y] [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [BorelSpace Y]
    {m : Measure X} [IsFiniteMeasure m]
    {A : Y → Set X} (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    {c_lift : ℝ} (hc_lift : 0 ≤ c_lift)
    (hlift_dist : ∀ y₁ y₂ : Y, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂, dist x₁ x₂ ≤ dist y₁ y₂ + c_lift)
    (ν₀ ν₁ : Measure Y) [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist 2 (liftMeasure m A ν₀) (liftMeasure m A ν₁) ≤
      TauCeti.wassersteinEDist 2 ν₀ ν₁ + ENNReal.ofReal c_lift := by
  rw [← tsub_le_iff_right]
  refine TauCeti.le_wassersteinEDist fun q_Y hq_Y ↦ tsub_le_iff_right.mpr ?_
  have hcoup := isCoupling_liftCoupling_local hAm hAd hAu hApos hq_Y
  have : IsProbabilityMeasure (liftMeasure m A ν₀) :=
    isProbabilityMeasure_liftMeasure_local hAm hAd hAu hApos ν₀
  have : IsProbabilityMeasure (liftCoupling m A q_Y) := hcoup.isProbabilityMeasure
  set Φ := partProj A hAu
  have hΦ : Measurable Φ := measurable_partProj hAm hAd hAu
  have hconst : eLpNorm (fun _ : X × X ↦ ENNReal.ofReal c_lift) 2 (liftCoupling m A q_Y) =
      ENNReal.ofReal c_lift := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _)]
    simp
  have hmap_norm : eLpNorm (fun z : X × X ↦ edist (Φ z.1) (Φ z.2)) 2 (liftCoupling m A q_Y) =
      eLpNorm (fun p : Y × Y ↦ edist p.1 p.2) 2 q_Y := by
    conv_rhs => rw [← map_partProj_liftCoupling_local hAm hAd hAu hApos q_Y]
    rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable (hΦ.prodMap hΦ).aemeasurable]
    rfl
  calc TauCeti.wassersteinEDist 2 (liftMeasure m A ν₀) (liftMeasure m A ν₁)
      ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 (liftCoupling m A q_Y) :=
        TauCeti.wassersteinEDist_le hcoup 2
    _ ≤ eLpNorm (fun z : X × X ↦ edist (Φ z.1) (Φ z.2)) 2 (liftCoupling m A q_Y) +
          eLpNorm (fun _ : X × X ↦ ENNReal.ofReal c_lift) 2 (liftCoupling m A q_Y) := by
        refine (eLpNorm_mono_eNorm measurable_edist.aestronglyMeasurable fun z ↦ ?_).trans
          (eLpNorm_add_le one_le_two)
        simp only [eNorm_eq_self, Pi.add_apply, edist_dist]
        rw [← ENNReal.ofReal_add dist_nonneg hc_lift]
        exact ENNReal.ofReal_le_ofReal
          (hlift_dist (Φ z.1) (Φ z.2) z.1 (partProj_mem hAu z.1) z.2 (partProj_mem hAu z.2))
    _ = eLpNorm (fun p : Y × Y ↦ edist p.1 p.2) 2 q_Y + ENNReal.ofReal c_lift := by
        rw [hmap_norm, hconst]

private theorem wassersteinEDist_map_partProj_le_add_local {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]
    [Fintype Y] [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Y → Set X} (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ)
    {c_push : ℝ} (hc_push : 0 ≤ c_push)
    (hpush_dist : ∀ y₁ y₂ : Y, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂, dist y₁ y₂ ≤ dist x₁ x₂ + c_push)
    (μ ν : Measure X) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 2 (μ.map (partProj A hAu)) (ν.map (partProj A hAu)) ≤
      TauCeti.wassersteinEDist 2 μ ν + ENNReal.ofReal c_push := by
  set Φ := partProj A hAu
  have hΦ : Measurable Φ := measurable_partProj hAm hAd hAu
  rw [← tsub_le_iff_right]
  refine TauCeti.le_wassersteinEDist fun π hπ ↦ tsub_le_iff_right.mpr ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hconst : eLpNorm (fun _ : X × X ↦ ENNReal.ofReal c_push) 2 π = ENNReal.ofReal c_push := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero π)]
    simp
  calc TauCeti.wassersteinEDist 2 (μ.map Φ) (ν.map Φ)
      ≤ eLpNorm (fun p : Y × Y ↦ edist p.1 p.2) 2 (π.map (Prod.map Φ Φ)) :=
        TauCeti.wassersteinEDist_le (hπ.map hΦ hΦ) 2
    _ = eLpNorm (fun z : X × X ↦ edist (Φ z.1) (Φ z.2)) 2 π := by
        rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable (hΦ.prodMap hΦ).aemeasurable]
        rfl
    _ ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 π +
          eLpNorm (fun _ : X × X ↦ ENNReal.ofReal c_push) 2 π := by
        refine (eLpNorm_mono_eNorm
          (measurable_edist.comp (hΦ.prodMap hΦ)).aestronglyMeasurable fun z ↦ ?_).trans
          (eLpNorm_add_le one_le_two)
        simp only [eNorm_eq_self, Pi.add_apply, edist_dist]
        rw [← ENNReal.ofReal_add dist_nonneg hc_push]
        exact ENNReal.ofReal_le_ofReal
          (hpush_dist (Φ z.1) (Φ z.2) z.1 (partProj_mem hAu z.1) z.2 (partProj_mem hAu z.2))
    _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 π + ENNReal.ofReal c_push := by
        rw [hconst]

private theorem perturbedWassersteinPlus_map_partProj_le {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [BorelSpace X] [Fintype Y] [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {A : Y → Set X} (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ)
    {c_push h₀ : ℝ} (hc_push : c_push ≤ h₀)
    (hpush_dist : ∀ y₁ y₂ : Y, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂, dist y₁ y₂ ≤ dist x₁ x₂ + c_push)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    perturbedWassersteinPlus h₀
        (((μ₀ : ProbabilityMeasure X) : Measure X).map (partProj A hAu))
        (((μ₁ : ProbabilityMeasure X) : Measure X).map (partProj A hAu)) ≤
      dist μ₀ μ₁ := by
  set Φ := partProj A hAu
  have hΦ : Measurable Φ := measurable_partProj hAm hAd hAu
  have hed : perturbedWassersteinEDistPlus h₀
      (((μ₀ : ProbabilityMeasure X) : Measure X).map Φ)
      (((μ₁ : ProbabilityMeasure X) : Measure X).map Φ) ≤
      TauCeti.wassersteinEDist 2
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) := by
    refine TauCeti.le_wassersteinEDist fun q hq ↦ ?_
    refine (iInf₂_le (q.map (Prod.map Φ Φ)) (hq.map hΦ hΦ)).trans ?_
    have hcost_m : Measurable fun p : Y × Y ↦
        ENNReal.ofReal ((max (dist p.1 p.2 - h₀) 0) ^ 2) := by
      fun_prop
    rw [lintegral_map hcost_m (hΦ.prodMap hΦ)]
    have hsq_le : ∀ z : X × X,
        ENNReal.ofReal ((max (dist (Φ z.1) (Φ z.2) - h₀) 0) ^ 2) ≤ edist z.1 z.2 ^ (2 : ℝ) := by
      intro z
      have hdiff : dist (Φ z.1) (Φ z.2) - h₀ ≤ dist z.1 z.2 := by
        linarith [hpush_dist (Φ z.1) (Φ z.2) z.1 (partProj_mem hAu z.1)
          z.2 (partProj_mem hAu z.2)]
      have hmax : max (dist (Φ z.1) (Φ z.2) - h₀) 0 ≤ dist z.1 z.2 :=
        max_le hdiff dist_nonneg
      rw [edist_dist, ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) hmax 2)
    have hrpow : ∫⁻ z : X × X, ENNReal.ofReal ((max (dist (Φ z.1) (Φ z.2) - h₀) 0) ^ 2) ∂q ≤
        ∫⁻ z : X × X, edist z.1 z.2 ^ (2 : ℝ) ∂q := lintegral_mono hsq_le
    calc (∫⁻ z : X × X, ENNReal.ofReal ((max (dist (Φ z.1) (Φ z.2) - h₀) 0) ^ 2) ∂q) ^
          (1 / 2 : ℝ)
        ≤ (∫⁻ z : X × X, edist z.1 z.2 ^ (2 : ℝ) ∂q) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hrpow (by positivity)
      _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 q := by
          rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
            measurable_edist.aemeasurable]
          simp
  rw [perturbedWassersteinPlus, TauCeti.WassersteinSpace.dist_def]
  exact ENNReal.toReal_mono
    (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁) hed

/-- **Curvature Stability (`K ≥ 0`, `CD(K, ∞)` → `RoughCurv`)**:
transfers exact `M.CurvatureDimensionInfinity K` (`0 ≤ K`) across any measurable partition
`A : Y → Set X` of bounded distortion into `RoughCurv M_Y h₀ K` on the discrete space `Y`. -/
theorem roughCurv_of_metricCoupling_partition
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X]
    [Fintype Y] [Nonempty Y] [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [BorelSpace Y]
    (M : TauCeti.MetricMeasureSpace X) [IsFiniteMeasure M.reference]
    {K : ℝ} (hK : 0 ≤ K) (hCD : M.CurvatureDimensionInfinity K)
    (A : Y → Set X) (hAm : ∀ y, MeasurableSet (A y))
    (hAd : Pairwise (Disjoint on A)) (hAu : (⋃ y, A y) = Set.univ)
    (hApos : ∀ y, 0 < M.reference (A y))
    {c_lift c_push h₀ : ℝ} (hc_lift : 0 ≤ c_lift) (hc_push : 0 ≤ c_push)
    (hh₀ : c_lift + c_push ≤ h₀)
    (hlift_dist : ∀ y₁ y₂ : Y, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂, dist x₁ x₂ ≤ dist y₁ y₂ + c_lift)
    (hpush_dist : ∀ y₁ y₂ : Y, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂, dist y₁ y₂ ≤ dist x₁ x₂ + c_push) :
    let m_Y : Measure Y := ∑ y : Y, M.reference (A y) • Measure.dirac y
    haveI : IsFiniteMeasure m_Y := isFiniteMeasure_sum_smul_dirac M.reference A
    RoughCurv (TauCeti.MetricMeasureSpace.ofFinite m_Y) h₀ K := by
  dsimp only
  set m := M.reference
  set m_Y : Measure Y := ∑ y : Y, m (A y) • Measure.dirac y
  have : IsFiniteMeasure m_Y := isFiniteMeasure_sum_smul_dirac m A
  set M_Y := TauCeti.MetricMeasureSpace.ofFinite m_Y
  set Φ := partProj A hAu
  have hΦ : Measurable Φ := measurable_partProj hAm hAd hAu
  have hX_bdd : Bornology.IsBounded (Set.univ : Set X) :=
    isBounded_univ_of_partition_lift_local hAu hApos hlift_dist
  have hY_bdd : Bornology.IsBounded (Set.univ : Set Y) :=
    (Set.finite_univ : (Set.univ : Set Y).Finite).isBounded
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (hApos y₀).ne'
  intro μ₀ μ₁ _ _ _ _ hE₀ hE₁ t ht
  have : IsProbabilityMeasure (liftMeasure m A ((μ₀ : ProbabilityMeasure Y) : Measure Y)) :=
    isProbabilityMeasure_liftMeasure_local hAm hAd hAu hApos _
  have : IsProbabilityMeasure (liftMeasure m A ((μ₁ : ProbabilityMeasure Y) : Measure Y)) :=
    isProbabilityMeasure_liftMeasure_local hAm hAd hAu hApos _
  let p0_X : ProbabilityMeasure X :=
    (liftMeasure m A ((μ₀ : ProbabilityMeasure Y) : Measure Y)).toProbabilityMeasure
  let p1_X : ProbabilityMeasure X :=
    (liftMeasure m A ((μ₁ : ProbabilityMeasure Y) : Measure Y)).toProbabilityMeasure
  let μ0_X : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk p0_X
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hX_bdd (.of_forall mem_univ))
  let μ1_X : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk p1_X
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hX_bdd (.of_forall mem_univ))
  have hμ0_X_coe : ((μ0_X : ProbabilityMeasure X) : Measure X) =
      liftMeasure m A ((μ₀ : ProbabilityMeasure Y) : Measure Y) := by
    simp [μ0_X, p0_X]
  have hμ1_X_coe : ((μ1_X : ProbabilityMeasure X) : Measure X) =
      liftMeasure m A ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
    simp [μ1_X, p1_X]
  have hEnt0 : TauCeti.boltzmannEntropy m ((μ0_X : ProbabilityMeasure X) : Measure X) =
      TauCeti.boltzmannEntropy M_Y.reference ((μ₀ : ProbabilityMeasure Y) : Measure Y) := by
    rw [hμ0_X_coe, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact boltzmannEntropy_liftMeasure_eq_local hAm hAd hAu hApos _
  have hEnt1 : TauCeti.boltzmannEntropy m ((μ1_X : ProbabilityMeasure X) : Measure X) =
      TauCeti.boltzmannEntropy M_Y.reference ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
    rw [hμ1_X_coe, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact boltzmannEntropy_liftMeasure_eq_local hAm hAd hAu hApos _
  obtain ⟨γ, hγ_geod, hγ_conv⟩ :=
    hCD.exists_isGeodesicSegment_convexAlong (hEnt0 ▸ hE₀) (hEnt1 ▸ hE₁)
  have hmap_μ₀ : ((μ0_X : ProbabilityMeasure X) : Measure X).map Φ =
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) := by
    rw [hμ0_X_coe]
    exact map_partProj_liftMeasure_local hAm hAd hAu hApos _
  have hmap_μ₁ : ((μ1_X : ProbabilityMeasure X) : Measure X).map Φ =
      ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
    rw [hμ1_X_coe]
    exact map_partProj_liftMeasure_local hAm hAd hAu hApos _
  have hdist_lift : dist μ0_X μ1_X ≤ dist μ₀ μ₁ + c_lift := by
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def, hμ0_X_coe, hμ1_X_coe]
    have hW := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW, ENNReal.ofReal_ne_top⟩)
      (wassersteinEDist_liftMeasure_le_add_local hAm hAd hAu hApos hc_lift hlift_dist
        ((μ₀ : ProbabilityMeasure Y) : Measure Y) ((μ₁ : ProbabilityMeasure Y) : Measure Y))
    rwa [ENNReal.toReal_add hW ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc_lift] at hle
  let p_η : ProbabilityMeasure Y :=
    (((γ t : ProbabilityMeasure X) : Measure X).map Φ).toProbabilityMeasure
  let η : TauCeti.WassersteinSpace 2 Y := TauCeti.WassersteinSpace.mk p_η
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded y₀ hY_bdd (.of_forall mem_univ))
  have hη_coe : ((η : ProbabilityMeasure Y) : Measure Y) =
      ((γ t : ProbabilityMeasure X) : Measure X).map Φ := by
    simp [η, p_η]
  have hac_η : ((η : ProbabilityMeasure Y) : Measure Y) ≪ M_Y.reference :=
    ac_of_singleton_pos_finite _ _ fun y ↦ by
      classical
      rw [TauCeti.MetricMeasureSpace.reference_ofFinite]
      simp only [m_Y, VoronoiDiscretization.measure_finset_sum_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply]
      rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [hy'.symm])
        (fun hy ↦ (hy (Finset.mem_univ y)).elim)]
      simpa using hApos y
  have hpush_W (α β : TauCeti.WassersteinSpace 2 X)
      (α_Y β_Y : TauCeti.WassersteinSpace 2 Y)
      (hα : ((α : ProbabilityMeasure X) : Measure X).map Φ =
        ((α_Y : ProbabilityMeasure Y) : Measure Y))
      (hβ : ((β : ProbabilityMeasure X) : Measure X).map Φ =
        ((β_Y : ProbabilityMeasure Y) : Measure Y)) :
      dist α_Y β_Y ≤ dist α β + c_push := by
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def, ← hα, ← hβ]
    have hW := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist α β
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW, ENNReal.ofReal_ne_top⟩)
      (wassersteinEDist_map_partProj_le_add_local hAm hAd hAu hc_push hpush_dist
        ((α : ProbabilityMeasure X) : Measure X) ((β : ProbabilityMeasure X) : Measure X))
    rwa [ENNReal.toReal_add hW ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc_push] at hle
  have hrough : IsRoughIntermediate h₀ μ₀ μ₁ t η := by
    refine ⟨?_, ?_⟩
    · have h1 := hpush_W μ0_X (γ t) μ₀ η hmap_μ₀ hη_coe.symm
      rw [hγ_geod.dist_source_apply ht] at h1
      exact rough_intermediate_step_bound hc_lift ht.1 ht.2 hh₀
        (h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left hdist_lift ht.1) c_push))
    · have h2 := hpush_W (γ t) μ1_X η μ₁ hη_coe.symm hmap_μ₁
      rw [hγ_geod.dist_apply_target ht] at h2
      have ht'₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have ht'₁ : 1 - t ≤ 1 := sub_le_self 1 ht.1
      exact rough_intermediate_step_bound hc_lift ht'₀ ht'₁ hh₀
        (h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left hdist_lift ht'₀) c_push))
  refine ⟨η, hac_η, hY_bdd.subset (subset_univ _), hrough, ?_⟩
  have hE_push : TauCeti.boltzmannEntropy M_Y.reference ((η : ProbabilityMeasure Y) : Measure Y) ≤
      TauCeti.boltzmannEntropy m ((γ t : ProbabilityMeasure X) : Measure X) := by
    rw [hη_coe, TauCeti.MetricMeasureSpace.reference_ofFinite]
    dsimp only [m_Y]
    rw [← map_partProj_eq_sum_smul_dirac m hAm hAd hAu]
    exact boltzmannEntropy_map_le m ((γ t : ProbabilityMeasure X) : Measure X) hΦ
  have hconv_ineq := TauCeti.convexAlong_def.mp hγ_conv t ht
  rw [hγ_geod.source, hγ_geod.target, hEnt0, hEnt1] at hconv_ineq
  have hW_plus_le : perturbedWassersteinPlus h₀
      ((μ₀ : ProbabilityMeasure Y) : Measure Y)
      ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≤ dist μ0_X μ1_X := by
    have hc_push_le : c_push ≤ h₀ := by linarith
    dsimp only [Φ] at hmap_μ₀ hmap_μ₁
    simpa only [hmap_μ₀, hmap_μ₁] using
      perturbedWassersteinPlus_map_partProj_le hAm hAd hAu hc_push_le hpush_dist μ0_X μ1_X
  have hW_sq_le : perturbedWassersteinSigned K h₀
      ((μ₀ : ProbabilityMeasure Y) : Measure Y)
      ((μ₁ : ProbabilityMeasure Y) : Measure Y) ^ 2 ≤ dist μ0_X μ1_X ^ 2 := by
    rw [perturbedWassersteinSigned]
    split_ifs
    exact pow_le_pow_left₀ (ENNReal.toReal_nonneg) hW_plus_le 2
  have hfac : 0 ≤ K / 2 * t * (1 - t) := by
    have ht01 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have : K / 2 * t * (1 - t) = K / 2 * (t * (1 - t)) := by ring
    rw [this]
    exact mul_nonneg (div_nonneg hK zero_le_two) ht01
  have hpen_le : ((K / 2 * t * (1 - t) *
      (perturbedWassersteinSigned K h₀
        ((μ₀ : ProbabilityMeasure Y) : Measure Y)
        ((μ₁ : ProbabilityMeasure Y) : Measure Y)) ^ 2 : ℝ) : EReal) ≤
      ((K / 2 * t * (1 - t) * dist μ0_X μ1_X ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left hW_sq_le hfac
  refine hE_push.trans (hconv_ineq.trans ?_)
  exact EReal.sub_le_sub le_rfl hpen_le

end LogBMPart2PartitionStability

section LogBMPart2TruncatedGaussian

private theorem boltzmannEntropy_restrict_eq_of_compl_eq_zero {S : Set ℝ} (hS : MeasurableSet S)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hcompl : ν Sᶜ = 0) :
    TauCeti.boltzmannEntropy (volume.restrict S) ν = TauCeti.boltzmannEntropy volume ν := by
  by_cases hac : ν ≪ volume.restrict S
  · let f : ℝ → ℝ≥0 := fun x ↦ (ν.rnDeriv (volume.restrict S) x).toNNReal
    have hf_meas : Measurable f := (Measure.measurable_rnDeriv ν _).ennreal_toNNReal
    have hf_ae : (fun x ↦ (f x : ℝ≥0∞)) =ᵐ[volume.restrict S] ν.rnDeriv (volume.restrict S) := by
      filter_upwards [Measure.rnDeriv_lt_top ν (volume.restrict S)] with x hx
      simpa [f] using ENNReal.coe_toNNReal hx.ne
    have hν_eq1 : (volume.restrict S).withDensity (fun x ↦ (f x : ℝ≥0∞)) = ν := by
      rw [withDensity_congr_ae hf_ae, Measure.withDensity_rnDeriv_eq ν (volume.restrict S) hac]
    let g : ℝ → ℝ≥0 := S.indicator f
    have hg_meas : Measurable g := hf_meas.indicator hS
    have hν_eq2 : volume.withDensity (fun x ↦ (g x : ℝ≥0∞)) = ν := by
      rw [← hν_eq1]
      ext T hT
      rw [withDensity_apply _ hT, withDensity_apply _ hT]
      have hind : (fun x ↦ (g x : ℝ≥0∞)) = S.indicator (fun x ↦ (f x : ℝ≥0∞)) := by
        ext x
        by_cases hx : x ∈ S <;> simp [g, hx]
      rw [hind, setLIntegral_indicator hS]
      symm
      change ∫⁻ a, (f a : ℝ≥0∞) ∂((volume.restrict S).restrict T) =
        ∫⁻ a, (f a : ℝ≥0∞) ∂(volume.restrict (S ∩ T))
      rw [Measure.restrict_restrict hT, Set.inter_comm]
    have hE1 : TauCeti.boltzmannEntropy (volume.restrict S) ν =
        TauCeti.potentialEnergy (fun x ↦ (f x : ℝ) * Real.log (f x)) (volume.restrict S) := by
      conv_lhs => rw [← hν_eq1]
      exact TauCeti.boltzmannEntropy_withDensity hf_meas.aemeasurable
    have hE2 : TauCeti.boltzmannEntropy volume ν =
        TauCeti.potentialEnergy (fun x ↦ (g x : ℝ) * Real.log (g x)) volume := by
      conv_lhs => rw [← hν_eq2]
      exact TauCeti.boltzmannEntropy_withDensity hg_meas.aemeasurable
    have hind_log : (fun x ↦ (g x : ℝ) * Real.log (g x)) =
        S.indicator (fun x ↦ (f x : ℝ) * Real.log (f x)) := by
      ext x
      by_cases hx : x ∈ S <;> simp [g, hx]
    rw [hE1, hE2, hind_log]
    have hpos : ∫⁻ x, ENNReal.ofReal (S.indicator (fun x ↦ (f x : ℝ) * Real.log (f x)) x)
        ∂volume =
        ∫⁻ x, ENNReal.ofReal ((f x : ℝ) * Real.log (f x)) ∂volume.restrict S := by
      have : (fun x ↦ ENNReal.ofReal (S.indicator (fun x ↦ (f x : ℝ) * Real.log (f x)) x)) =
          S.indicator (fun x ↦ ENNReal.ofReal ((f x : ℝ) * Real.log (f x))) := by
        ext x
        by_cases hx : x ∈ S <;> simp [hx]
      rw [this, lintegral_indicator hS]
    have hneg : ∫⁻ x, ENNReal.ofReal (-(S.indicator (fun x ↦ (f x : ℝ) * Real.log (f x)) x))
        ∂volume =
        ∫⁻ x, ENNReal.ofReal (-((f x : ℝ) * Real.log (f x))) ∂volume.restrict S := by
      have : (fun x ↦ ENNReal.ofReal
            (-(S.indicator (fun x ↦ (f x : ℝ) * Real.log (f x)) x))) =
          S.indicator (fun x ↦ ENNReal.ofReal (-((f x : ℝ) * Real.log (f x)))) := by
        ext x
        by_cases hx : x ∈ S <;> simp [hx]
      rw [this, lintegral_indicator hS]
    by_cases htop : ∫⁻ x, ENNReal.ofReal ((f x : ℝ) * Real.log (f x)) ∂volume.restrict S = ∞
    · rw [TauCeti.potentialEnergy_eq_top_iff.mpr htop,
        TauCeti.potentialEnergy_eq_top_iff.mpr (hpos.trans htop)]
    · rw [TauCeti.potentialEnergy_of_lintegral_ne_top htop,
        TauCeti.potentialEnergy_of_lintegral_ne_top (hpos ▸ htop), hpos, hneg]
  · have hnac : ¬ ν ≪ volume := by
      intro hv
      apply hac
      intro E hE
      have h0 : volume (E ∩ S) = 0 := by simpa [Measure.restrict_apply' hS] using hE
      have h1 : ν (E ∩ S) = 0 := hv h0
      have h2 : ν (E \ S) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hcompl
      have hU : E = (E ∩ S) ∪ (E \ S) := (Set.inter_union_sdiff E S).symm
      rw [hU]
      exact measure_union_null h1 h2
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac,
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnac]

private theorem dist_sq_dirac_zero_eq_integral (ν : TauCeti.WassersteinSpace 2 ℝ) :
    dist ν (TauCeti.WassersteinSpace.mk (Measure.dirac (0 : ℝ)).toProbabilityMeasure
      (TauCeti.hasFiniteMoment_dirac 2 0)) ^ 2 =
      ∫ x : ℝ, x ^ 2 ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
  let δ₀ : TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mk (Measure.dirac (0 : ℝ)).toProbabilityMeasure
      (TauCeti.hasFiniteMoment_dirac 2 0)
  have hδ₀_coe : ((δ₀ : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac 0 :=
    (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
      (Measure.coe_toProbabilityMeasure _)
  have hW_edist : TauCeti.wassersteinEDist 2 ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
      ((δ₀ : ProbabilityMeasure ℝ) : Measure ℝ) ^ (2 : ℝ) =
      ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
    rw [hδ₀_coe]
    have hcost (p : ℝ × ℝ) (hp : p.2 = 0) : edist p.1 p.2 ^ (2 : ℝ) = ENNReal.ofReal (p.1 ^ 2) := by
      rw [hp, edist_dist, dist_zero_right, Real.norm_eq_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    refine le_antisymm ?_ ?_
    · have hcoup : TauCeti.IsCoupling
          (((ν : ProbabilityMeasure ℝ) : Measure ℝ).prod (Measure.dirac (0 : ℝ)))
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ) (Measure.dirac 0) :=
        ⟨by simp, by simp⟩
      have hle : TauCeti.wassersteinEDist 2 ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
          (Measure.dirac (0 : ℝ)) ≤
          eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 2
            (((ν : ProbabilityMeasure ℝ) : Measure ℝ).prod (Measure.dirac (0 : ℝ))) :=
        TauCeti.wassersteinEDist_le hcoup 2
      have hpow := ENNReal.rpow_le_rpow hle zero_le_two
      refine hpow.trans_eq ?_
      rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist.aemeasurable]
      simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul]
      rw [inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      have hae : ∀ᵐ p : ℝ × ℝ ∂(((ν : ProbabilityMeasure ℝ) : Measure ℝ).prod (Measure.dirac 0)),
          p.2 = 0 := by
        rw [ae_iff]
        have h1 : {p : ℝ × ℝ | ¬ p.2 = 0} = Prod.snd ⁻¹' ({(0 : ℝ)}ᶜ) := by ext; simp
        rw [h1, ← Measure.map_apply measurable_snd (measurableSet_singleton 0).compl,
          Measure.map_snd_prod]
        simp
      rw [lintegral_congr_ae (hae.mono fun p hp ↦ hcost p hp)]
      have hmap : (((ν : ProbabilityMeasure ℝ) : Measure ℝ).prod
          (Measure.dirac (0 : ℝ))).map Prod.fst =
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by simp
      calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (p.1 ^ 2) ∂(((ν : ProbabilityMeasure ℝ) : Measure ℝ).prod
            (Measure.dirac (0 : ℝ)))
          = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂((((ν : ProbabilityMeasure ℝ) : Measure ℝ).prod
              (Measure.dirac (0 : ℝ))).map Prod.fst) :=
            (lintegral_map ((measurable_id.pow_const 2).ennreal_ofReal) measurable_fst).symm
        _ = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) :=
            congrArg (fun μ ↦ ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂μ) hmap
    · have hrpow : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2)
          ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)) ^ (1 / 2 : ℝ) ≤
          TauCeti.wassersteinEDist 2 ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
            (Measure.dirac (0 : ℝ)) := by
        refine TauCeti.le_wassersteinEDist fun q hq ↦ ?_
        rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
          measurable_edist.aemeasurable]
        simp only [ENNReal.toReal_ofNat, one_div]
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        have hae : ∀ᵐ p : ℝ × ℝ ∂q, p.2 = 0 := by
          rw [ae_iff]
          have h1 : {p : ℝ × ℝ | ¬ p.2 = 0} = Prod.snd ⁻¹' ({(0 : ℝ)}ᶜ) := by ext; simp
          rw [h1, ← Measure.map_apply measurable_snd (measurableSet_singleton (0 : ℝ)).compl]
          change q.snd {0}ᶜ = 0
          rw [hq.snd_eq]
          simp
        rw [lintegral_congr_ae (hae.mono fun p hp ↦ hcost p hp)]
        refine le_of_eq ?_
        calc ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)
            = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂q.fst := by rw [hq.fst_eq]
          _ = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (p.1 ^ 2) ∂q :=
              lintegral_map ((measurable_id.pow_const 2).ennreal_ofReal) measurable_fst
      calc ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)
          = ((∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2)
              ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
            rw [← ENNReal.rpow_mul]; norm_num
        _ ≤ TauCeti.wassersteinEDist 2 ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
              (Measure.dirac (0 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hrpow zero_le_two
  have hW_ne_top : TauCeti.wassersteinEDist 2 ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
      ((δ₀ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ∞ :=
    TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist ν δ₀
  have hlint_eq : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) =
      ENNReal.ofReal (dist ν δ₀ ^ 2) := by
    rw [← hW_edist, TauCeti.WassersteinSpace.dist_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hW_ne_top, ENNReal.rpow_two]
  calc dist ν δ₀ ^ 2
      = (ENNReal.ofReal (dist ν δ₀ ^ 2)).toReal := (ENNReal.toReal_ofReal (sq_nonneg _)).symm
    _ = (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)).toReal := by
        rw [hlint_eq]
    _ = ∫ x : ℝ, (ENNReal.ofReal (x ^ 2)).toReal ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) :=
        (integral_toReal (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).symm
    _ = ∫ x : ℝ, x ^ 2 ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (sq_nonneg x))

/-- **Truncated 1D Gaussian `CD(K, ∞)`**: for `K > 0` and `L > 0`, the interval `[-L, L]`
equipped with the normalized tilted measure `(volume|_{[-L, L]}).tilted (-(K/2) x^2)` satisfies
`CurvatureDimensionInfinity K`. -/
private theorem truncatedGaussianCDInf {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    let S : Set ℝ := Icc (-L) L
    let m_tilde : Measure ℝ := (volume.restrict S).tilted (fun x ↦ -(K / 2 * x ^ 2))
    let m_L : Measure S := m_tilde.comap Subtype.val
    have : IsFiniteMeasure m_L := by
      have : IsFiniteMeasure m_tilde := by infer_instance
      exact ⟨by
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
            hs) _ MeasurableSet.univ]
        exact measure_lt_top m_tilde _⟩
    (TauCeti.MetricMeasureSpace.ofFinite m_L).CurvatureDimensionInfinity K := by
  intro S m_tilde m_L
  have : IsFiniteMeasure m_tilde := by infer_instance
  have : IsFiniteMeasure m_L := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      _ MeasurableSet.univ]
    exact measure_lt_top m_tilde _⟩
  set M_L := TauCeti.MetricMeasureSpace.ofFinite m_L
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hemb : MeasurableEmbedding (Subtype.val : S → ℝ) :=
    MeasurableEmbedding.subtype_coe hS_meas
  have hmtilde_compl : m_tilde Sᶜ = 0 := by
    dsimp only [m_tilde]
    rw [Measure.tilted, withDensity_apply _ hS_meas.compl]
    change ∫⁻ x, ENNReal.ofReal (Real.exp (-(K / 2 * x ^ 2)) /
      ∫ x, Real.exp (-(K / 2 * x ^ 2)) ∂volume.restrict S) ∂((volume.restrict S).restrict Sᶜ) = 0
    rw [Measure.restrict_restrict hS_meas.compl, Set.compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure]
  have hf_int_S : Integrable (fun x : ℝ ↦ Real.exp (-(K / 2 * x ^ 2))) (volume.restrict S) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hf_Z_pos : 0 < ∫ x : ℝ, Real.exp (-(K / 2 * x ^ 2)) ∂(volume.restrict S) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hf_int_S]
    have hsup : Function.support (fun x : ℝ ↦ Real.exp (-(K / 2 * x ^ 2))) = Set.univ := by
      ext x
      simp [(Real.exp_pos _).ne']
    rw [hsup, Set.univ_inter]
    simp only [S, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hsupp_M : M_L.support = Set.univ := by
    ext x
    simp only [TauCeti.MetricMeasureSpace.mem_support_iff, mem_univ, iff_true]
    intro U hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hr_sub)
    rw [TauCeti.MetricMeasureSpace.reference_ofFinite]
    change 0 < (m_tilde.comap Subtype.val) (Metric.ball x r)
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ measurableSet_ball]
    have hball_img : Subtype.val '' Metric.ball x r = Metric.ball (x : ℝ) r ∩ S := by
      ext y
      simp only [mem_image, Metric.mem_ball, Subtype.exists, exists_and_right, exists_eq_right,
        mem_inter_iff]
      tauto
    rw [hball_img]
    change 0 < ((volume.restrict S).tilted (fun x ↦ -(K / 2 * x ^ 2)))
      (Metric.ball (x : ℝ) r ∩ S)
    simp only [Measure.tilted]
    rw [withDensity_apply _ (measurableSet_ball.inter hS_meas)]
    have hinter_pos : 0 < volume (Metric.ball (x : ℝ) r ∩ S) := by
      have hx_cl : (x : ℝ) ∈ closure (Ioo (-L) L) := by
        rw [closure_Ioo (by linarith : (-L : ℝ) ≠ L)]
        exact x.2
      obtain ⟨z, hz_ball, hz_Ioo⟩ := Metric.mem_closure_iff.mp hx_cl r hr_pos
      have hopen : IsOpen (Metric.ball (x : ℝ) r ∩ Ioo (-L) L) :=
        Metric.isOpen_ball.inter isOpen_Ioo
      have hne : (Metric.ball (x : ℝ) r ∩ Ioo (-L) L).Nonempty :=
        ⟨z, ⟨by simpa [Metric.mem_ball, dist_comm] using hz_Ioo, hz_ball⟩⟩
      exact (hopen.measure_pos volume hne).trans_le
        (measure_mono (Set.inter_subset_inter_right _ Ioo_subset_Icc_self))
    have hsup2 : Function.support (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-(K / 2 * y ^ 2)) /
          ∫ x : ℝ, Real.exp (-(K / 2 * x ^ 2)) ∂volume.restrict S)) = Set.univ := by
      ext y
      simp [div_pos (Real.exp_pos _) hf_Z_pos]
    rw [setLIntegral_pos_iff (by fun_prop), hsup2, Set.univ_inter,
      Measure.restrict_apply (measurableSet_ball.inter hS_meas), Set.inter_assoc, Set.inter_self]
    exact hinter_pos
  refine ⟨hsupp_M, fun μ₀ μ₁ hE₀ hE₁ ↦ ?_⟩
  let pushW (μ : TauCeti.WassersteinSpace 2 S) : TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mk
      ((μ : ProbabilityMeasure S).map Subtype.val)
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (Metric.isBounded_Icc (-L) L)
        (by
          rw [ProbabilityMeasure.toMeasure_map]
          have hmap_compl :
              (Measure.map Subtype.val ((μ : ProbabilityMeasure S) : Measure S)) Sᶜ = 0 := by
            rw [Measure.map_apply measurable_subtype_coe hS_meas.compl]
            have : Subtype.val ⁻¹' Sᶜ = (∅ : Set S) := by ext y; simp
            simp [this]
          filter_upwards [ae_iff.mpr hmap_compl] with y hy
          exact hy))
  have hpush_coe (μ : TauCeti.WassersteinSpace 2 S) :
      ((pushW μ : ProbabilityMeasure ℝ) : Measure ℝ) =
        ((μ : ProbabilityMeasure S) : Measure S).map Subtype.val := by
    simp [pushW]
  have hpush_compl (μ : TauCeti.WassersteinSpace 2 S) :
      ((pushW μ : ProbabilityMeasure ℝ) : Measure ℝ) Sᶜ = 0 := by
    rw [hpush_coe, Measure.map_apply measurable_subtype_coe hS_meas.compl]
    have : Subtype.val ⁻¹' Sᶜ = (∅ : Set S) := by ext y; simp
    simp [this]
  have hpush_dist (μ ν : TauCeti.WassersteinSpace 2 S) :
      dist (pushW μ) (pushW ν) = dist μ ν := by
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def,
      hpush_coe, hpush_coe,
      TauCeti.wassersteinEDist_map_eq hemb isometry_subtype_coe _ _]
  have hm_L_map : m_L.map Subtype.val = m_tilde := by
    refine Measure.ext fun T hT ↦ ?_
    rw [Measure.map_apply measurable_subtype_coe hT]
    change (m_tilde.comap Subtype.val) (Subtype.val ⁻¹' T) = m_tilde T
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ (measurable_subtype_coe hT)]
    have himg : (Subtype.val : S → ℝ) '' ((Subtype.val : S → ℝ) ⁻¹' T) = T ∩ S := by
      ext y
      simp [S, and_comm]
    rw [himg]
    have h1 : m_tilde T ≤ m_tilde (T ∩ S) := by
      have hsub : T ⊆ (T ∩ S) ∪ Sᶜ := fun y hy ↦ by
        by_cases hyS : y ∈ S
        · exact Or.inl ⟨hy, hyS⟩
        · exact Or.inr hyS
      calc m_tilde T ≤ m_tilde ((T ∩ S) ∪ Sᶜ) := measure_mono hsub
        _ ≤ m_tilde (T ∩ S) + m_tilde Sᶜ := measure_union_le _ _
        _ = m_tilde (T ∩ S) := by rw [hmtilde_compl, add_zero]
    exact le_antisymm (measure_mono Set.inter_subset_left) h1
  have hEnt_push (μ : TauCeti.WassersteinSpace 2 S) :
      TauCeti.boltzmannEntropy m_tilde ((pushW μ : ProbabilityMeasure ℝ) : Measure ℝ) =
        TauCeti.boltzmannEntropy m_L ((μ : ProbabilityMeasure S) : Measure S) := by
    have : IsProbabilityMeasure ((μ : ProbabilityMeasure S) : Measure S) := inferInstance
    have hac_iff : ((pushW μ : ProbabilityMeasure ℝ) : Measure ℝ) ≪ m_tilde ↔
        ((μ : ProbabilityMeasure S) : Measure S) ≪ m_L := by
      rw [hpush_coe, ← hm_L_map]
      constructor
      · intro h E hmE
        by_cases hE_m : MeasurableSet E
        · have hm0 : (m_L.map Subtype.val) (Subtype.val '' E) = 0 := by
            rw [Measure.map_apply measurable_subtype_coe (hemb.measurableSet_image.mpr hE_m),
              hemb.injective.preimage_image, hmE]
          have h0 := h hm0
          rwa [Measure.map_apply measurable_subtype_coe (hemb.measurableSet_image.mpr hE_m),
            hemb.injective.preimage_image] at h0
        · refine measure_mono_null (subset_toMeasurable m_L E) ?_
          have hm0 : (m_L.map Subtype.val) (Subtype.val '' toMeasurable m_L E) = 0 := by
            rw [Measure.map_apply measurable_subtype_coe
              (hemb.measurableSet_image.mpr (measurableSet_toMeasurable m_L E)),
              hemb.injective.preimage_image, measure_toMeasurable, hmE]
          have h0 := h hm0
          rwa [Measure.map_apply measurable_subtype_coe
            (hemb.measurableSet_image.mpr (measurableSet_toMeasurable m_L E)),
            hemb.injective.preimage_image] at h0
      · exact fun h ↦ h.map measurable_subtype_coe
    by_cases hac : ((μ : ProbabilityMeasure S) : Measure S) ≪ m_L
    · let g : S → ℝ≥0 := fun x ↦ (((μ : ProbabilityMeasure S) : Measure S).rnDeriv m_L x).toNNReal
      have hg_meas : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toNNReal
      have hg_ae : (fun x ↦ (g x : ℝ≥0∞)) =ᵐ[m_L]
          ((μ : ProbabilityMeasure S) : Measure S).rnDeriv m_L := by
        filter_upwards [Measure.rnDeriv_lt_top
          ((μ : ProbabilityMeasure S) : Measure S) m_L] with x hx
        simpa [g] using ENNReal.coe_toNNReal hx.ne
      have hμ_wd : m_L.withDensity (fun x ↦ (g x : ℝ≥0∞)) =
          ((μ : ProbabilityMeasure S) : Measure S) := by
        rw [withDensity_congr_ae hg_ae, Measure.withDensity_rnDeriv_eq _ m_L hac]
      let g' : ℝ → ℝ≥0 := fun y ↦ if hy : y ∈ S then g ⟨y, hy⟩ else 0
      have hg'_meas : Measurable g' := by
        have hg'_eq : g' = Function.extend (Subtype.val : S → ℝ) g (fun _ : ℝ ↦ (0 : ℝ≥0)) := by
          ext y
          by_cases hy : y ∈ S
          · simpa [g', hy] using
              (hemb.injective.extend_apply g (fun _ : ℝ ↦ (0 : ℝ≥0)) ⟨y, hy⟩).symm
          · have hnr : y ∉ Set.range (Subtype.val : S → ℝ) := by
              simpa [Subtype.range_coe_subtype]
            rw [Function.extend_apply' g (fun _ : ℝ ↦ (0 : ℝ≥0)) y hnr]
            simp [g', hy]
        rw [hg'_eq]
        exact hemb.measurable_extend hg_meas measurable_const
      have hg'_coe_meas : Measurable (fun y : ℝ ↦ (g' y : ℝ≥0∞)) := by
        simpa only [Function.comp_def] using ENNReal.continuous_coe.measurable.comp hg'_meas
      have hpush_wd : m_tilde.withDensity (fun y ↦ (g' y : ℝ≥0∞)) =
          ((pushW μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
        rw [hpush_coe, ← hμ_wd]
        refine Measure.ext fun T hT ↦ ?_
        rw [withDensity_apply _ hT, ← lintegral_indicator hT, ← hm_L_map,
          lintegral_map (hg'_coe_meas.indicator hT) measurable_subtype_coe,
          Measure.map_apply measurable_subtype_coe hT,
          withDensity_apply _ (measurable_subtype_coe hT),
          ← lintegral_indicator (measurable_subtype_coe hT)]
        refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : (x : ℝ) ∈ T <;> simp [hx, g', x.2]
      have hE_L : TauCeti.boltzmannEntropy m_L ((μ : ProbabilityMeasure S) : Measure S) =
          TauCeti.potentialEnergy (fun x ↦ (g x : ℝ) * Real.log (g x)) m_L := by
        conv_lhs => rw [← hμ_wd]
        exact TauCeti.boltzmannEntropy_withDensity hg_meas.aemeasurable
      have hE_tilde :
          TauCeti.boltzmannEntropy m_tilde ((pushW μ : ProbabilityMeasure ℝ) : Measure ℝ) =
            TauCeti.potentialEnergy (fun y ↦ (g' y : ℝ) * Real.log (g' y)) m_tilde := by
        conv_lhs => rw [← hpush_wd]
        exact TauCeti.boltzmannEntropy_withDensity hg'_meas.aemeasurable
      rw [hE_L, hE_tilde]
      have hg'_real_meas : Measurable (fun y : ℝ ↦ (g' y : ℝ) * Real.log (g' y)) :=
        (NNReal.continuous_coe.measurable.comp hg'_meas).mul
          (Real.measurable_log.comp (NNReal.continuous_coe.measurable.comp hg'_meas))
      have hpos : ∫⁻ y, ENNReal.ofReal ((g' y : ℝ) * Real.log (g' y)) ∂m_tilde =
          ∫⁻ x, ENNReal.ofReal ((g x : ℝ) * Real.log (g x)) ∂m_L := by
        rw [← hm_L_map, lintegral_map hg'_real_meas.ennreal_ofReal measurable_subtype_coe]
        refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp [g', x.2]
      have hneg : ∫⁻ y, ENNReal.ofReal (-((g' y : ℝ) * Real.log (g' y))) ∂m_tilde =
          ∫⁻ x, ENNReal.ofReal (-((g x : ℝ) * Real.log (g x))) ∂m_L := by
        have hm_neg : Measurable (fun y : ℝ ↦ -((g' y : ℝ) * Real.log (g' y))) := hg'_real_meas.neg
        rw [← hm_L_map, lintegral_map hm_neg.ennreal_ofReal measurable_subtype_coe]
        refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp [g', x.2]
      by_cases htop : ∫⁻ x, ENNReal.ofReal ((g x : ℝ) * Real.log (g x)) ∂m_L = ∞
      · rw [TauCeti.potentialEnergy_eq_top_iff.mpr (hpos.trans htop),
          TauCeti.potentialEnergy_eq_top_iff.mpr htop]
      · rw [TauCeti.potentialEnergy_of_lintegral_ne_top (hpos ▸ htop),
          TauCeti.potentialEnergy_of_lintegral_ne_top htop, hpos, hneg]
    · have hnac' := mt hac_iff.mp hac
      rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac,
        TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnac']
  have hEnt_tilted (ν : TauCeti.WassersteinSpace 2 ℝ) (hν_compl :
      ((ν : ProbabilityMeasure ℝ) : Measure ℝ) Sᶜ = 0) :
      TauCeti.boltzmannEntropy m_tilde ((ν : ProbabilityMeasure ℝ) : Measure ℝ) =
        TauCeti.boltzmannEntropy volume ((ν : ProbabilityMeasure ℝ) : Measure ℝ) +
          ((K / 2 * ∫ x : ℝ, x ^ 2 ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) : ℝ) : EReal) +
          ((Real.log (∫ x : ℝ, Real.exp (-(K / 2 * x ^ 2)) ∂volume.restrict S) : ℝ) : EReal) := by
    have : IsFiniteMeasure ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := inferInstance
    have hf_ν' : Integrable (fun x : ℝ ↦ -(K / 2 * x ^ 2))
        ((ν : ProbabilityMeasure ℝ) : Measure ℝ) :=
      Integrable.of_mem_Icc (- (K / 2 * L ^ 2)) 0 (by fun_prop)
        ((ae_iff.mpr hν_compl).mono fun x hx ↦ by
          have hx' : x ∈ S := hx
          have hxsq : x ^ 2 ≤ L ^ 2 :=
            sq_le_sq.mpr (by simpa [abs_le, abs_of_pos hL] using show -L ≤ x ∧ x ≤ L from hx')
          constructor <;> nlinarith)
    have htilt := TauCeti.boltzmannEntropy_tilted (m := volume.restrict S)
      (μ := ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) hf_int_S hf_ν'
    rw [htilt, boltzmannEntropy_restrict_eq_of_compl_eq_zero hS_meas hν_compl]
    have hnorm : ((ν : ProbabilityMeasure ℝ) : Measure ℝ).real Set.univ = 1 := by simp
    have hint_eq : ∫ x : ℝ, -(K / 2 * x ^ 2) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) =
        -(K / 2 * ∫ x : ℝ, x ^ 2 ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)) := by
      rw [integral_neg, integral_const_mul]
    rw [hnorm, one_mul, hint_eq]
    push_cast
    ring_nf
    simp [sub_eq_add_neg]
  set ν₀ := pushW μ₀
  set ν₁ := pushW μ₁
  rw [TauCeti.MetricMeasureSpace.reference_ofFinite] at hE₀ hE₁
  have hE₀_tilde : TauCeti.boltzmannEntropy m_tilde ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤ :=
    (hEnt_push μ₀).symm ▸ hE₀
  have hE₁_tilde : TauCeti.boltzmannEntropy m_tilde ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤ :=
    (hEnt_push μ₁).symm ▸ hE₁
  have hE₀_vol : TauCeti.boltzmannEntropy volume ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤ ∧
      TauCeti.boltzmannEntropy volume ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊥ := by
    have hS_ne_bot := TauCeti.boltzmannEntropy_ne_bot (m := volume.restrict S)
      (μ := ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ))
    rw [boltzmannEntropy_restrict_eq_of_compl_eq_zero hS_meas (hpush_compl μ₀)] at hS_ne_bot
    refine ⟨?_, hS_ne_bot⟩
    intro htop
    rw [hEnt_tilted ν₀ (hpush_compl μ₀), htop, EReal.top_add_coe, EReal.top_add_coe] at hE₀_tilde
    exact hE₀_tilde rfl
  have hE₁_vol : TauCeti.boltzmannEntropy volume ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤ ∧
      TauCeti.boltzmannEntropy volume ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊥ := by
    have hS_ne_bot := TauCeti.boltzmannEntropy_ne_bot (m := volume.restrict S)
      (μ := ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ))
    rw [boltzmannEntropy_restrict_eq_of_compl_eq_zero hS_meas (hpush_compl μ₁)] at hS_ne_bot
    refine ⟨?_, hS_ne_bot⟩
    intro htop
    rw [hEnt_tilted ν₁ (hpush_compl μ₁), htop, EReal.top_add_coe, EReal.top_add_coe] at hE₁_tilde
    exact hE₁_tilde rfl
  have hac₀_vol : ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) ≪ volume := by
    by_contra h
    exact hE₀_vol.1 (TauCeti.boltzmannEntropy_of_not_absolutelyContinuous h)
  have hU0 : (fun r : ℝ ↦ r * Real.log r) 0 = 0 := by simp
  have hMcCann_c : ConvexOn ℝ (Ioi 0)
      (fun s : ℝ ↦ s ^ Module.finrank ℝ ℝ *
        ((s ^ Module.finrank ℝ ℝ)⁻¹ * Real.log (s ^ Module.finrank ℝ ℝ)⁻¹)) := by
    refine (strictConcaveOn_log_Ioi.concaveOn.neg).congr (fun s hs ↦ ?_)
    have hs0 : s ≠ 0 := ne_of_gt hs
    simp [Module.finrank_self, hs0, Real.log_inv]
  have hMcCann_a : AntitoneOn
      (fun s : ℝ ↦ s ^ Module.finrank ℝ ℝ *
        ((s ^ Module.finrank ℝ ℝ)⁻¹ * Real.log (s ^ Module.finrank ℝ ℝ)⁻¹))
      (Ioi 0) := by
    intro a ha b hb hab
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    simp only [Module.finrank_self, pow_one, mul_inv_cancel_left₀ ha0,
      mul_inv_cancel_left₀ hb0, Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log ha hab
  obtain ⟨γ, hγ_geod, hγ_conv⟩ :=
    TauCeti.WassersteinSpace.exists_isGeodesicSegment_convexAlong_internalEnergy
      (E := ℝ) (U := fun r ↦ r * Real.log r) (volume : Measure ℝ) hU0 hMcCann_c hMcCann_a
      hac₀_vol
      ((TauCeti.boltzmannEntropy_def volume ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ)).symm ▸
        hE₀_vol.2)
      ((TauCeti.boltzmannEntropy_def volume ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ)).symm ▸
        hE₁_vol.2)
  have hγt_compl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) Sᶜ = 0 := by
    have hbar := (TauCeti.WassersteinSpace.isGeodesicSegment_iff_coe_eq_quantileBarycenter
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top).mp hγ_geod t ht
    rw [hbar, TauCeti.quantileBarycenter_def]
    have hmeas_sum : Measurable fun s : ℝ ↦
        ∑ i : Fin 2, (↑(![(1 - t).toNNReal, t.toNNReal] i) : ℝ) *
          (![((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ),
            ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ)] i).quantile s :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (Measure.measurable_quantile _)
    rw [Measure.map_apply hmeas_sum hS_meas.compl]
    have hq0 : volume.restrict (Ioo 0 1)
        {s : ℝ | ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ).quantile s ∉ S} = 0 := by
      have hmap := Measure.map_quantile_volume_Ioo ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ)
      have hsub := hpush_compl μ₀
      change ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) Sᶜ = 0 at hsub
      rwa [← hmap, Measure.map_apply (Measure.measurable_quantile _) hS_meas.compl] at hsub
    have hq1 : volume.restrict (Ioo 0 1)
        {s : ℝ | ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ).quantile s ∉ S} = 0 := by
      have hmap := Measure.map_quantile_volume_Ioo ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ)
      have hsub := hpush_compl μ₁
      change ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ) Sᶜ = 0 at hsub
      rwa [← hmap, Measure.map_apply (Measure.measurable_quantile _) hS_meas.compl] at hsub
    refine measure_mono_null ?_ (measure_union_null hq0 hq1)
    intro s hs
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hmem
    apply hs
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hconv : Convex ℝ S := convex_Icc (-L) L
    have hw0' : (0 : ℝ) ≤ ((1 - t).toNNReal : ℝ) := NNReal.coe_nonneg _
    have hw1' : (0 : ℝ) ≤ (t.toNNReal : ℝ) := NNReal.coe_nonneg _
    have hwsum' : ((1 - t).toNNReal : ℝ) + (t.toNNReal : ℝ) = 1 := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht.2), Real.coe_toNNReal _ ht.1]
      ring
    exact hconv hmem.1 hmem.2 hw0' hw1' hwsum'
  let pullW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : TauCeti.WassersteinSpace 2 S :=
    let p_η : ProbabilityMeasure S :=
      ⟨((γ t : ProbabilityMeasure ℝ) : Measure ℝ).comap Subtype.val, by
        refine ⟨?_⟩
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
          Set.image_univ, Subtype.range_coe_subtype]
        have huniv := measure_univ (μ := ((γ t : ProbabilityMeasure ℝ) : Measure ℝ))
        have hsplit := measure_add_measure_compl hS_meas
          (μ := ((γ t : ProbabilityMeasure ℝ) : Measure ℝ))
        rw [hγt_compl t ht, add_zero] at hsplit
        exact hsplit.trans huniv⟩
    TauCeti.WassersteinSpace.mk p_η
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (⟨0, ⟨by linarith, by linarith⟩⟩ : S)
        (by
          refine Metric.isBounded_iff_subset_closedBall
            (⟨0, ⟨by linarith, by linarith⟩⟩ : S) |>.mpr ⟨L, fun y _ ↦ ?_⟩
          rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_le]
          exact y.2)
        (.of_forall mem_univ))
  have hpull_push (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : pushW (pullW t ht) = γ t := by
    refine TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
    rw [hpush_coe]
    have hcoe_pull : ((pullW t ht : ProbabilityMeasure S) : Measure S) =
        ((γ t : ProbabilityMeasure ℝ) : Measure ℝ).comap Subtype.val :=
      (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
        (ProbabilityMeasure.coe_mk _ _)
    rw [hcoe_pull]
    refine Measure.ext fun T hT ↦ ?_
    rw [Measure.map_apply measurable_subtype_coe hT,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ (measurable_subtype_coe hT)]
    have himg : (Subtype.val : S → ℝ) '' ((Subtype.val : S → ℝ) ⁻¹' T) = T ∩ S := by
      ext y
      simp [S, and_comm]
    rw [himg]
    have h1 : ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) T ≤
        ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) (T ∩ S) := by
      have hsub : T ⊆ (T ∩ S) ∪ Sᶜ := fun y hy ↦ by
        by_cases hyS : y ∈ S
        · exact Or.inl ⟨hy, hyS⟩
        · exact Or.inr hyS
      calc ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) T
          ≤ ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) ((T ∩ S) ∪ Sᶜ) := measure_mono hsub
        _ ≤ ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) (T ∩ S) +
              ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) Sᶜ := measure_union_le _ _
        _ = ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) (T ∩ S) := by
            rw [hγt_compl t ht, add_zero]
    exact le_antisymm (measure_mono Set.inter_subset_left) h1
  let γ_S : ℝ → TauCeti.WassersteinSpace 2 S :=
    fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then pullW t ht else μ₀
  have hpush_inj : Function.Injective pushW := by
    intro a b hab
    have h0 : dist a b = 0 := by rw [← hpush_dist a b, hab, dist_self]
    exact dist_eq_zero.mp h0
  refine ⟨γ_S, ⟨?_, ?_, ?_⟩, TauCeti.convexAlong_def.mpr fun t ht ↦ ?_⟩
  · refine hpush_inj ?_
    have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h0_eq : γ_S 0 = pullW 0 ht0 := by
      dsimp [γ_S]; split_ifs; rfl
    rw [h0_eq, hpull_push 0 ht0]
    exact hγ_geod.source
  · refine hpush_inj ?_
    have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h1_eq : γ_S 1 = pullW 1 ht1 := by
      dsimp [γ_S]; split_ifs; rfl
    rw [h1_eq, hpull_push 1 ht1]
    exact hγ_geod.target
  · intro s hs t ht
    rw [← hpush_dist, ← hpush_dist μ₀ μ₁]
    have hs_eq : γ_S s = pullW s hs := by
      dsimp [γ_S]; split_ifs; rfl
    have ht_eq : γ_S t = pullW t ht := by
      dsimp [γ_S]; split_ifs; rfl
    rw [hs_eq, ht_eq, hpull_push s hs, hpull_push t ht]
    exact hγ_geod.dist_eq s hs t ht
  · have hη_eq : γ_S t = pullW t ht := by
      dsimp [γ_S]; split_ifs; rfl
    have h0_eq : γ_S 0 = μ₀ := by
      have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      exact hpush_inj (by
        have he : γ_S 0 = pullW 0 ht0 := by
          dsimp [γ_S]; split_ifs; rfl
        rw [he, hpull_push 0 ht0]
        exact hγ_geod.source)
    have h1_eq : γ_S 1 = μ₁ := by
      have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      exact hpush_inj (by
        have he : γ_S 1 = pullW 1 ht1 := by
          dsimp [γ_S]; split_ifs; rfl
        rw [he, hpull_push 1 ht1]
        exact hγ_geod.target)
    rw [TauCeti.MetricMeasureSpace.reference_ofFinite]
    rw [hη_eq, h0_eq, h1_eq, ← hEnt_push (pullW t ht), hpull_push t ht,
      hEnt_tilted (γ t) (hγt_compl t ht)]
    have hγ_ent := TauCeti.convexAlong_def.mp hγ_conv t ht
    rw [hγ_geod.source, hγ_geod.target] at hγ_ent
    simp only [← TauCeti.boltzmannEntropy_def] at hγ_ent
    have hzero : (0 / 2 * t * (1 - t) * dist ν₀ ν₁ ^ 2 : ℝ) = 0 := by ring
    rw [hzero, EReal.coe_zero, sub_zero] at hγ_ent
    let δ₀ : TauCeti.WassersteinSpace 2 ℝ :=
      TauCeti.WassersteinSpace.mk (Measure.dirac (0 : ℝ)).toProbabilityMeasure
        (TauCeti.hasFiniteMoment_dirac 2 0)
    have hdist_sq := hγ_geod.dist_sq_eq δ₀ ht
    rw [dist_comm δ₀ (γ t), dist_comm δ₀ ν₀, dist_comm δ₀ ν₁,
      dist_sq_dirac_zero_eq_integral (γ t), dist_sq_dirac_zero_eq_integral ν₀,
      dist_sq_dirac_zero_eq_integral ν₁] at hdist_sq
    rw [← hEnt_push μ₀, ← hEnt_push μ₁, hEnt_tilted ν₀ (hpush_compl μ₀),
      hEnt_tilted ν₁ (hpush_compl μ₁), ← hpush_dist μ₀ μ₁]
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hZ_eq :
        (((1 - t) : ℝ) : EReal) *
            ((Real.log (∫ x : ℝ, Real.exp (-(K / 2 * x ^ 2)) ∂volume.restrict S) : ℝ) : EReal) +
          ((t : ℝ) : EReal) *
            ((Real.log (∫ x : ℝ, Real.exp (-(K / 2 * x ^ 2)) ∂volume.restrict S) : ℝ) : EReal) =
          ((Real.log (∫ x : ℝ, Real.exp (-(K / 2 * x ^ 2)) ∂volume.restrict S) : ℝ) : EReal) := by
      norm_cast
      ring
    have hmoment_eq :
        ((K / 2 * ∫ x : ℝ, x ^ 2 ∂((γ t : ProbabilityMeasure ℝ) : Measure ℝ) : ℝ) : EReal) =
          (((1 - t) : ℝ) : EReal) *
            ((K / 2 * ∫ x : ℝ, x ^ 2 ∂((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) : ℝ) : EReal) +
          ((t : ℝ) : EReal) *
            ((K / 2 * ∫ x : ℝ, x ^ 2 ∂((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ) : ℝ) : EReal) -
          ((K / 2 * t * (1 - t) * dist ν₀ ν₁ ^ 2 : ℝ) : EReal) := by
      norm_cast
      rw [hdist_sq]
      ring
    rw [hmoment_eq]
    by_cases hbot : TauCeti.boltzmannEntropy volume ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) = ⊥
    · rw [hbot, EReal.bot_add, EReal.bot_add]
      exact bot_le
    · have htop_vol : TauCeti.boltzmannEntropy volume
          ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤ := by
        intro htop
        rw [htop] at hγ_ent
        have he0 := EReal.coe_toReal hE₀_vol.1 hE₀_vol.2
        have he1 := EReal.coe_toReal hE₁_vol.1 hE₁_vol.2
        rw [← he0, ← he1] at hγ_ent
        have hlt : (((1 - t) * (TauCeti.boltzmannEntropy volume
            ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ)).toReal +
            t * (TauCeti.boltzmannEntropy volume
              ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ)).toReal : ℝ) : EReal) < ⊤ :=
          EReal.coe_lt_top _
        have hle' : (⊤ : EReal) ≤
            (((1 - t) * (TauCeti.boltzmannEntropy volume
              ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ)).toReal +
              t * (TauCeti.boltzmannEntropy volume
                ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ)).toReal : ℝ) : EReal) := by
          refine hγ_ent.trans_eq ?_
          push_cast
          rfl
        exact (not_le_of_gt hlt) hle'
      rw [← EReal.coe_toReal htop_vol hbot, ← EReal.coe_toReal hE₀_vol.1 hE₀_vol.2,
        ← EReal.coe_toReal hE₁_vol.1 hE₁_vol.2] at hγ_ent ⊢
      have hγ_real : (TauCeti.boltzmannEntropy volume
          ((γ t : ProbabilityMeasure ℝ) : Measure ℝ)).toReal ≤
          (1 - t) * (TauCeti.boltzmannEntropy volume
            ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ)).toReal +
          t * (TauCeti.boltzmannEntropy volume
            ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ)).toReal := by
        rw [← EReal.coe_le_coe_iff]
        refine hγ_ent.trans_eq ?_
        push_cast
        rfl
      have hZ_real :
          (1 - t) * Real.log (∫ x : ℝ, Real.exp (-(K / 2 * x ^ 2)) ∂volume.restrict S) +
            t * Real.log (∫ x : ℝ, Real.exp (-(K / 2 * x ^ 2)) ∂volume.restrict S) =
            Real.log (∫ x : ℝ, Real.exp (-(K / 2 * x ^ 2)) ∂volume.restrict S) := by ring
      norm_cast
      linarith [hγ_real, hZ_real]

end LogBMPart2TruncatedGaussian

section LogBMPart2QuantileDiscretization

/-- Tolerance parameter `ε_M = (log M)^(-1/2)` in the equal-mass quantile discretization. -/
noncomputable def quantileEps (M : ℕ) : ℝ :=
  (Real.log M) ^ (-1 / 2 : ℝ)

/-- Truncation half-width `L_M = √(2 (1 - ε_M) log M / K)` on the 1D Gaussian. -/
noncomputable def quantileL (K : ℝ) (M : ℕ) : ℝ :=
  Real.sqrt (2 * (1 - quantileEps M) * Real.log M / K)

/-- Unnormalized 1D Gaussian weight `exp(-(K/2) x^2)`. -/
noncomputable def quantileDensity (K x : ℝ) : ℝ :=
  Real.exp (-(K / 2 * x ^ 2))

/-- Normalization constant `Z_M = ∫_{-L_M}^{L_M} exp(-(K/2) t^2) dt`. -/
noncomputable def quantileZ (K : ℝ) (M : ℕ) : ℝ :=
  ∫ t in (-quantileL K M)..(quantileL K M), quantileDensity K t

/-- Cumulative distribution function of the truncated 1D Gaussian on `[-L_M, L_M]`. -/
noncomputable def quantileCDF (K : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  (quantileZ K M)⁻¹ * ∫ t in (-quantileL K M)..x, quantileDensity K t

/-- Error scale `h_M = 4 √(2 π / K) exp(-√(log M))` in the quantile stability theorem. -/
noncomputable def quantileError (K : ℝ) (M : ℕ) : ℝ :=
  4 * Real.sqrt (2 * Real.pi / K) * Real.exp (-Real.sqrt (Real.log M))

theorem one_lt_log_of_three_le {M : ℕ} (hM : 3 ≤ M) : 1 < Real.log (M : ℝ) := by
  have hexp : Real.exp 1 < (M : ℝ) := by
    have h3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
    linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (M : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp

theorem quantileEps_pos_and_lt_one {M : ℕ} (hM : 3 ≤ M) :
    0 < quantileEps M ∧ quantileEps M < 1 := by
  have hlog : 1 < Real.log (M : ℝ) := one_lt_log_of_three_le hM
  refine ⟨Real.rpow_pos_of_pos (zero_lt_one.trans hlog) _, ?_⟩
  unfold quantileEps
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (zero_lt_one.trans hlog).le,
    inv_lt_one_iff₀]
  right
  exact Real.one_lt_rpow hlog (by norm_num)

theorem quantileL_pos {K : ℝ} (hK : 0 < K) {M : ℕ} (hM : 3 ≤ M) :
    0 < quantileL K M := by
  have hlog : 1 < Real.log (M : ℝ) := one_lt_log_of_three_le hM
  have heps := quantileEps_pos_and_lt_one hM
  have h1 : 0 < 1 - quantileEps M := sub_pos.mpr heps.2
  exact Real.sqrt_pos.mpr (by positivity)

theorem quantileZ_pos_and_le {K : ℝ} (hK : 0 < K) {M : ℕ} (hM : 3 ≤ M) :
    0 < quantileZ K M ∧ quantileZ K M ≤ Real.sqrt (2 * Real.pi / K) := by
  have hL := quantileL_pos hK hM
  have hcont : Continuous (quantileDensity K) := by unfold quantileDensity; fun_prop
  have hint_I : IntervalIntegrable (quantileDensity K) volume (-quantileL K M) (quantileL K M) :=
    hcont.intervalIntegrable _ _
  have hpos : 0 < quantileZ K M := by
    unfold quantileZ
    exact intervalIntegral.integral_pos (by linarith) hcont.continuousOn
      (fun x _ ↦ (Real.exp_pos _).le) ⟨0, by simp [hL.le], Real.exp_pos _⟩
  have hint_full : Integrable (fun t : ℝ ↦ Real.exp (-(K / 2) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hdensity_eq : (fun t : ℝ ↦ quantileDensity K t) =
      fun t : ℝ ↦ Real.exp (-(K / 2) * t ^ 2) := by
    ext t; simp [quantileDensity, neg_mul]
  have hle : quantileZ K M ≤ Real.sqrt (2 * Real.pi / K) := by
    unfold quantileZ
    rw [intervalIntegral.integral_of_le (by linarith), hdensity_eq]
    calc ∫ t in Ioc (-quantileL K M) (quantileL K M), Real.exp (-(K / 2) * t ^ 2)
        ≤ ∫ t : ℝ, Real.exp (-(K / 2) * t ^ 2) :=
          setIntegral_le_integral hint_full (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      _ = Real.sqrt (Real.pi / (K / 2)) := integral_gaussian (K / 2)
      _ = Real.sqrt (2 * Real.pi / K) := by
          congr 1
          field_simp [hK.ne']
  exact ⟨hpos, hle⟩

theorem quantileCDF_props {K : ℝ} (hK : 0 < K) {M : ℕ} (hM : 3 ≤ M) :
    Continuous (quantileCDF K M) ∧ StrictMono (quantileCDF K M) ∧
      quantileCDF K M (-quantileL K M) = 0 ∧
      quantileCDF K M (quantileL K M) = 1 := by
  have hcont_d : Continuous (quantileDensity K) := by unfold quantileDensity; fun_prop
  have hZ := (quantileZ_pos_and_le hK hM).1
  have hcont : Continuous (quantileCDF K M) := by
    unfold quantileCDF
    exact continuous_const.mul (intervalIntegral.continuous_primitive
      (fun a b ↦ (hcont_d.intervalIntegrable a b :
        IntervalIntegrable (quantileDensity K) volume a b)) (-quantileL K M))
  have hmono : StrictMono (quantileCDF K M) := by
    intro x y hxy
    unfold quantileCDF
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hZ)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_d.intervalIntegrable (μ := volume) (-quantileL K M) x)
      (hcont_d.intervalIntegrable (μ := volume) x y)
    have hpos_int : 0 < ∫ t in x..y, quantileDensity K t :=
      intervalIntegral.integral_pos hxy hcont_d.continuousOn
        (fun t _ ↦ (Real.exp_pos _).le) ⟨(x + y) / 2, by constructor <;> linarith, Real.exp_pos _⟩
    linarith
  have h0 : quantileCDF K M (-quantileL K M) = 0 := by
    simp [quantileCDF, intervalIntegral.integral_same]
  have h1 : quantileCDF K M (quantileL K M) = 1 := by
    rw [quantileCDF, ← quantileZ, inv_mul_cancel₀ hZ.ne']
  exact ⟨hcont, hmono, h0, h1⟩

/-- Equal-mass quantile cutoffs `b_0 = -L_M < b_1 < ... < b_M = L_M` with `F(b_k) = k / M`. -/
noncomputable def quantileCutoff (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M)
    (k : Fin (M + 1)) : ℝ :=
  if k.val = 0 then -quantileL K M
  else if k.val = M then quantileL K M
  else
    have hp := quantileCDF_props hK hM
    have hmem : (k.val : ℝ) / M ∈
        Icc (quantileCDF K M (-quantileL K M)) (quantileCDF K M (quantileL K M)) := by
      rw [hp.2.2.1, hp.2.2.2]
      have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
      have hkM : (k.val : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have hM0 : (0 : ℝ) < M := by positivity
      exact ⟨div_nonneg hk0 hM0.le, (div_le_one hM0).mpr hkM⟩
    Classical.choose (intermediate_value_Icc (by linarith [quantileL_pos hK hM])
      hp.1.continuousOn hmem)

theorem quantileCutoff_spec (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M)
    (k : Fin (M + 1)) :
    quantileCutoff K hK M hM k ∈ Icc (-quantileL K M) (quantileL K M) ∧
      quantileCDF K M (quantileCutoff K hK M hM k) = (k.val : ℝ) / M := by
  have hL := quantileL_pos hK hM
  have hp := quantileCDF_props hK hM
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  unfold quantileCutoff
  split_ifs with h0 htop
  · simp [h0, hL.le, hp.2.2.1]
  · simp [htop, hL.le, div_self hM0, hp.2.2.2]
  · have hmem : (k.val : ℝ) / M ∈
        Icc (quantileCDF K M (-quantileL K M)) (quantileCDF K M (quantileL K M)) := by
      rw [hp.2.2.1, hp.2.2.2]
      have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
      have hkM : (k.val : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      exact ⟨div_nonneg hk0 (by positivity), (div_le_one (by positivity)).mpr hkM⟩
    exact Classical.choose_spec
      (intermediate_value_Icc (by linarith) hp.1.continuousOn hmem)

theorem quantileCutoff_zero (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    quantileCutoff K hK M hM 0 = -quantileL K M := by
  simp [quantileCutoff]

theorem quantileCutoff_last (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    quantileCutoff K hK M hM ⟨M, Nat.lt_succ_self M⟩ = quantileL K M := by
  have hMne : M ≠ 0 := by omega
  simp [quantileCutoff, hMne]

theorem quantileCutoff_strictMono (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    StrictMono (quantileCutoff K hK M hM) := by
  intro i j hij
  have hp := quantileCDF_props hK hM
  refine hp.2.1.lt_iff_lt.mp ?_
  rw [(quantileCutoff_spec K hK M hM i).2, (quantileCutoff_spec K hK M hM j).2]
  have hM0 : (0 : ℝ) < M := by positivity
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) hM0

private theorem quantileCutoff_width_le (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) (i : Fin M) :
    quantileCutoff K hK M hM i.succ - quantileCutoff K hK M hM i.castSucc ≤
      Real.sqrt (2 * Real.pi / K) * Real.exp (-Real.sqrt (Real.log M)) := by
  set a := quantileCutoff K hK M hM i.castSucc
  set c := quantileCutoff K hK M hM i.succ
  have ha_mem := (quantileCutoff_spec K hK M hM i.castSucc).1
  have hc_mem := (quantileCutoff_spec K hK M hM i.succ).1
  have ha_cdf := (quantileCutoff_spec K hK M hM i.castSucc).2
  have hc_cdf := (quantileCutoff_spec K hK M hM i.succ).2
  have hac : a < c := quantileCutoff_strictMono K hK M hM Fin.castSucc_lt_succ
  have hZ := quantileZ_pos_and_le hK hM
  have hcont_d : Continuous (quantileDensity K) := by unfold quantileDensity; fun_prop
  have hint_eq : ∫ t in a..c, quantileDensity K t = quantileZ K M * (M : ℝ)⁻¹ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_d.intervalIntegrable (μ := volume) (-quantileL K M) a)
      (hcont_d.intervalIntegrable (μ := volume) a c)
    have hcdf_diff : quantileCDF K M c - quantileCDF K M a = (M : ℝ)⁻¹ := by
      rw [hc_cdf, ha_cdf]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      have hM0 : (M : ℝ) ≠ 0 := by positivity
      field_simp [hM0]
      ring
    have hmul : quantileZ K M * (quantileCDF K M c - quantileCDF K M a) =
        ∫ t in a..c, quantileDensity K t := by
      have hsub : quantileZ K M * (quantileCDF K M c - quantileCDF K M a) =
          (∫ t in (-quantileL K M)..c, quantileDensity K t) -
            ∫ t in (-quantileL K M)..a, quantileDensity K t := by
        unfold quantileCDF
        rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hZ.1.ne', one_mul, one_mul]
      have hadd : (∫ t in (-quantileL K M)..a, quantileDensity K t) +
          (∫ t in a..c, quantileDensity K t) =
          ∫ t in (-quantileL K M)..c, quantileDensity K t := hsplit
      linarith [hsub, hadd]
    rw [hcdf_diff] at hmul
    linarith [hmul]
  have hlog : 1 < Real.log (M : ℝ) := one_lt_log_of_three_le hM
  have heps := quantileEps_pos_and_lt_one hM
  set low : ℝ := (M : ℝ)⁻¹ * Real.exp (Real.sqrt (Real.log M))
  have hlow_pos : 0 < low := by positivity
  have h1_eps : 0 < 1 - quantileEps M := sub_pos.mpr heps.2
  have hLsq_nonneg : 0 ≤ 2 * (1 - quantileEps M) * Real.log M / K := by positivity
  have hdensity_ge : ∀ t ∈ Icc a c, low ≤ quantileDensity K t := by
    intro t ht
    have ht_in : t ∈ Icc (-quantileL K M) (quantileL K M) :=
      ⟨ha_mem.1.trans ht.1, ht.2.trans hc_mem.2⟩
    have htsq : t ^ 2 ≤ quantileL K M ^ 2 := by
      exact sq_le_sq.mpr (by simpa [abs_le, abs_of_pos (quantileL_pos hK hM)] using ht_in)
    have hLsq : quantileL K M ^ 2 = 2 * (1 - quantileEps M) * Real.log M / K :=
      Real.sq_sqrt hLsq_nonneg
    have hexp_le : -(1 - quantileEps M) * Real.log M ≤ -(K / 2 * t ^ 2) := by
      have : K / 2 * t ^ 2 ≤ K / 2 * (2 * (1 - quantileEps M) * Real.log M / K) :=
        mul_le_mul_of_nonneg_left (hLsq ▸ htsq) (by positivity)
      have heq : K / 2 * (2 * (1 - quantileEps M) * Real.log M / K) =
          (1 - quantileEps M) * Real.log M := by field_simp [hK.ne']
      linarith
    have h1 : Real.exp (-(1 - quantileEps M) * Real.log M) ≤ quantileDensity K t :=
      Real.exp_le_exp.mpr hexp_le
    have h2 : Real.exp (-(1 - quantileEps M) * Real.log M) = low := by
      unfold quantileEps
      rw [quantile_eps_exp_mul_log hlog, Real.exp_neg, Real.exp_log (by positivity)]
    exact h2 ▸ h1
  have hint_ge : (c - a) * low ≤ ∫ t in a..c, quantileDensity K t := by
    have hcon := intervalIntegral.integral_const (a := a) (b := c) low
    have hle := intervalIntegral.integral_mono_on hac.le
      (intervalIntegrable_const (μ := volume)) (hcont_d.intervalIntegrable a c) hdensity_ge
    simpa only [hcon, smul_eq_mul] using hle
  rw [hint_eq] at hint_ge
  have hcancel : c - a ≤ quantileZ K M * Real.exp (-Real.sqrt (Real.log M)) := by
    have hM0 : (0 : ℝ) < (M : ℝ)⁻¹ := by positivity
    have hdiv := (le_div_iff₀ hlow_pos).mpr hint_ge
    refine hdiv.trans_eq ?_
    simp only [low, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']
  exact hcancel.trans (mul_le_mul_of_nonneg_right hZ.2 (Real.exp_pos _).le)

/-- Representative points `x_0 = -L_M`, `x_i = (b_i + b_{i+1})/2`, `x_{M-1} = L_M`. -/
noncomputable def quantilePtCoord (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M)
    (i : Fin M) : ℝ :=
  if i.val = 0 then -quantileL K M
  else if i.val + 1 = M then quantileL K M
  else (quantileCutoff K hK M hM i.castSucc + quantileCutoff K hK M hM i.succ) / 2

theorem quantilePtCoord_mem_cell (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) (i : Fin M) :
    quantilePtCoord K hK M hM i ∈
      Icc (quantileCutoff K hK M hM i.castSucc) (quantileCutoff K hK M hM i.succ) := by
  have hac := (quantileCutoff_strictMono K hK M hM (Fin.castSucc_lt_succ (i := i))).le
  unfold quantilePtCoord
  split_ifs with h0 htop
  · have hzero : i.castSucc = 0 := Fin.ext h0
    rw [hzero, quantileCutoff_zero]
    exact ⟨le_rfl, (quantileCutoff_zero K hK M hM ▸ hzero ▸ hac)⟩
  · have hlast : i.succ = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext htop
    rw [hlast, quantileCutoff_last]
    exact ⟨(quantileCutoff_last K hK M hM ▸ hlast ▸ hac), le_rfl⟩
  · constructor <;> linarith

theorem quantilePtCoord_strictMono (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    StrictMono (quantilePtCoord K hK M hM) := by
  intro i j hij
  have hlt_cut : quantileCutoff K hK M hM i.succ ≤ quantileCutoff K hK M hM j.castSucc := by
    have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    exact (quantileCutoff_strictMono K hK M hM).monotone hle
  by_cases hi0 : i.val = 0
  · have hi_eq : quantilePtCoord K hK M hM i = quantileCutoff K hK M hM 0 := by
      simp [quantilePtCoord, hi0, quantileCutoff_zero]
    have h1 : quantileCutoff K hK M hM 0 < quantileCutoff K hK M hM j.castSucc := by
      refine quantileCutoff_strictMono K hK M hM ?_
      change 0 < j.val
      omega
    exact hi_eq ▸ h1.trans_le (quantilePtCoord_mem_cell K hK M hM j).1
  · by_cases hjtop : j.val + 1 = M
    · have hj_eq :
          quantilePtCoord K hK M hM j = quantileCutoff K hK M hM ⟨M, Nat.lt_succ_self M⟩ := by
        have hM0 : j.val ≠ 0 := by omega
        simp [quantilePtCoord, hM0, hjtop, quantileCutoff_last]
      have h2 : quantileCutoff K hK M hM i.succ <
          quantileCutoff K hK M hM ⟨M, Nat.lt_succ_self M⟩ := by
        refine quantileCutoff_strictMono K hK M hM ?_
        change i.val + 1 < M
        omega
      exact (quantilePtCoord_mem_cell K hK M hM i).2.trans_lt (hj_eq ▸ h2)
    · have hitop : i.val + 1 ≠ M := by omega
      have hj0 : j.val ≠ 0 := by omega
      have him : quantilePtCoord K hK M hM i < quantileCutoff K hK M hM i.succ := by
        simp only [quantilePtCoord, hi0, ↓reduceIte, hitop]
        linarith [quantileCutoff_strictMono K hK M hM (Fin.castSucc_lt_succ (i := i))]
      have hjm : quantileCutoff K hK M hM j.castSucc < quantilePtCoord K hK M hM j := by
        simp only [quantilePtCoord, hj0, ↓reduceIte, hjtop]
        linarith [quantileCutoff_strictMono K hK M hM (Fin.castSucc_lt_succ (i := j))]
      exact him.trans_le (hlt_cut.trans hjm.le)

/-- Discrete equal-mass quantile point of the truncated 1D Gaussian discretization. -/
structure QuantilePt (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) where
  idx : Fin M

instance (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    DecidableEq (QuantilePt K hK M hM) := fun a b ↦
  decidable_of_iff (a.idx = b.idx) (by cases a; cases b; simp)

instance (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) : Fintype (QuantilePt K hK M hM) :=
  Fintype.ofEquiv (Fin M) ⟨QuantilePt.mk, QuantilePt.idx, fun p ↦ by cases p; rfl, fun _ ↦ rfl⟩

instance (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) : Nonempty (QuantilePt K hK M hM) :=
  ⟨QuantilePt.mk ⟨0, by omega⟩⟩

noncomputable instance (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    MetricSpace (QuantilePt K hK M hM) :=
  MetricSpace.induced (fun p : QuantilePt K hK M hM ↦ quantilePtCoord K hK M hM p.idx)
    (fun a b h ↦ by
      cases a
      cases b
      exact congrArg QuantilePt.mk ((quantilePtCoord_strictMono K hK M hM).injective h))
    inferInstance

instance (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    MeasurableSpace (QuantilePt K hK M hM) := ⊤

instance (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    DiscreteMeasurableSpace (QuantilePt K hK M hM) := ⟨fun _ ↦ trivial⟩

instance (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    BorelSpace (QuantilePt K hK M hM) := by
  have : DiscreteTopology (QuantilePt K hK M hM) := Finite.instDiscreteTopology
  exact ⟨borel_eq_top_of_discrete.symm⟩

/-- Uniform equal-mass reference probability measure `m_unif = ∑ i, (1/M) • δ_{x_i}`. -/
noncomputable def quantileUnifMeasure (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    Measure (QuantilePt K hK M hM) :=
  ∑ p : QuantilePt K hK M hM, (M : ℝ≥0∞)⁻¹ • Measure.dirac p

instance (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    IsProbabilityMeasure (quantileUnifMeasure K hK M hM) := by
  refine ⟨?_⟩
  have hcard : Fintype.card (QuantilePt K hK M hM) = M := by
    rw [Fintype.card_congr ⟨QuantilePt.idx, QuantilePt.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩,
      Fintype.card_fin]
  simp only [quantileUnifMeasure, VoronoiDiscretization.measure_finset_sum_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one,
    Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top M)

/-- Metric-measure space `(V_M, |·|, m_unif)` for Theorem 8(2). -/
noncomputable def quantileMMS (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    TauCeti.MetricMeasureSpace (QuantilePt K hK M hM) :=
  TauCeti.MetricMeasureSpace.ofFinite (quantileUnifMeasure K hK M hM)

private theorem quantileMMS_support_univ (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    (quantileMMS K hK M hM).support = Set.univ := by
  ext p
  simp only [TauCeti.MetricMeasureSpace.mem_support_iff, quantileMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite, mem_univ, iff_true]
  intro U hU
  have hpU : {p} ⊆ U := Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)
  refine lt_of_lt_of_le ?_ (measure_mono hpU)
  simp only [quantileUnifMeasure, VoronoiDiscretization.measure_finset_sum_apply, smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq.symm])
    (fun hp ↦ (hp (Finset.mem_univ p)).elim)]
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
    Set.indicator_of_mem, Pi.one_apply, mul_one]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top M)

private theorem quantileMMS_singleton_toReal (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M)
    (p : QuantilePt K hK M hM) :
    ((quantileMMS K hK M hM).reference {p}).toReal = (M : ℝ)⁻¹ := by
  simp only [quantileMMS, TauCeti.MetricMeasureSpace.reference_ofFinite, quantileUnifMeasure,
    VoronoiDiscretization.measure_finset_sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq.symm])
    (fun hp ↦ (hp (Finset.mem_univ p)).elim)]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), ENNReal.toReal_inv]

private theorem quantilePt_diam_eq (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    Metric.diam (Set.univ : Set (QuantilePt K hK M hM)) = 2 * quantileL K M := by
  have hL := quantileL_pos hK hM
  have hle : Metric.diam (Set.univ : Set (QuantilePt K hK M hM)) ≤ 2 * quantileL K M := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun p _ q _ ↦ ?_
    change dist (quantilePtCoord K hK M hM p.idx) (quantilePtCoord K hK M hM q.idx) ≤
      2 * quantileL K M
    rw [Real.dist_eq]
    have hp_mem : quantilePtCoord K hK M hM p.idx ∈ Icc (-quantileL K M) (quantileL K M) :=
      ⟨(quantileCutoff_spec K hK M hM p.idx.castSucc).1.1.trans
          (quantilePtCoord_mem_cell K hK M hM p.idx).1,
        (quantilePtCoord_mem_cell K hK M hM p.idx).2.trans
          (quantileCutoff_spec K hK M hM p.idx.succ).1.2⟩
    have hq_mem : quantilePtCoord K hK M hM q.idx ∈ Icc (-quantileL K M) (quantileL K M) :=
      ⟨(quantileCutoff_spec K hK M hM q.idx.castSucc).1.1.trans
          (quantilePtCoord_mem_cell K hK M hM q.idx).1,
        (quantilePtCoord_mem_cell K hK M hM q.idx).2.trans
          (quantileCutoff_spec K hK M hM q.idx.succ).1.2⟩
    rw [abs_le]
    constructor <;> linarith [hp_mem.1, hp_mem.2, hq_mem.1, hq_mem.2]
  have hge : 2 * quantileL K M ≤ Metric.diam (Set.univ : Set (QuantilePt K hK M hM)) := by
    let p₀ : QuantilePt K hK M hM := ⟨⟨0, by omega⟩⟩
    let p₁ : QuantilePt K hK M hM := ⟨⟨M - 1, by omega⟩⟩
    have hp₀ : quantilePtCoord K hK M hM p₀.idx = -quantileL K M := by
      simp [p₀, quantilePtCoord]
    have hp₁ : quantilePtCoord K hK M hM p₁.idx = quantileL K M := by
      have h0 : p₁.idx.val ≠ 0 := by simp [p₁]; omega
      have htop : p₁.idx.val + 1 = M := by simp [p₁]; omega
      simp [quantilePtCoord, h0, htop]
    have hd : dist p₀ p₁ = 2 * quantileL K M := by
      change dist (quantilePtCoord K hK M hM p₀.idx) (quantilePtCoord K hK M hM p₁.idx) =
        2 * quantileL K M
      rw [Real.dist_eq, hp₀, hp₁, abs_of_nonpos (by linarith)]
      ring
    rw [← hd]
    exact Metric.dist_le_diam_of_mem (Set.finite_univ.isBounded) (mem_univ p₀) (mem_univ p₁)
  exact le_antisymm hle hge

private theorem quantileMMS_roughCurv (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 3 ≤ M) :
    RoughCurv (quantileMMS K hK M hM) (quantileError K M) K := by
  have hL := quantileL_pos hK hM
  let S : Set ℝ := Icc (-quantileL K M) (quantileL K M)
  let m_tilde : Measure ℝ := (volume.restrict S).tilted (fun x ↦ -(K / 2 * x ^ 2))
  let m_L : Measure S := m_tilde.comap Subtype.val
  have : IsFiniteMeasure m_tilde := by infer_instance
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hemb : MeasurableEmbedding (Subtype.val : S → ℝ) :=
    MeasurableEmbedding.subtype_coe hS_meas
  have : IsFiniteMeasure m_L := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ]
    exact measure_lt_top m_tilde _⟩
  let M_L := TauCeti.MetricMeasureSpace.ofFinite m_L
  have hCD : M_L.CurvatureDimensionInfinity K := truncatedGaussianCDInf hK hL
  let A : QuantilePt K hK M hM → Set S := fun p ↦
    if p.idx.val = 0 then
      {x : S | (x : ℝ) ≤ quantileCutoff K hK M hM p.idx.succ}
    else
      {x : S | quantileCutoff K hK M hM p.idx.castSucc < (x : ℝ) ∧
        (x : ℝ) ≤ quantileCutoff K hK M hM p.idx.succ}
  have hAm : ∀ p, MeasurableSet (A p) := by
    intro p
    unfold A
    split_ifs
    · exact measurableSet_le measurable_subtype_coe measurable_const
    · exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
        (measurableSet_le measurable_subtype_coe measurable_const)
  have hAd : Pairwise (Disjoint on A) := by
    intro p q hpq
    rw [Function.onFun, Set.disjoint_left]
    intro x hxp hxq
    have hij : p.idx ≠ q.idx := fun h ↦ hpq (by cases p; cases q; simp only at h; subst h; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hcut : quantileCutoff K hK M hM p.idx.succ ≤
          quantileCutoff K hK M hM q.idx.castSucc :=
        (quantileCutoff_strictMono K hK M hM).monotone
          (by change p.idx.val + 1 ≤ q.idx.val; exact hlt)
      have hq0 : q.idx.val ≠ 0 := by
        have : p.idx.val < q.idx.val := hlt
        omega
      unfold A at hxp hxq
      simp only [hq0, ↓reduceIte, mem_ofPred_eq] at hxq
      split_ifs at hxp with hp0
      · simp only [mem_ofPred_eq] at hxp
        linarith
      · simp only [mem_ofPred_eq] at hxp
        linarith
    · have hcut : quantileCutoff K hK M hM q.idx.succ ≤
          quantileCutoff K hK M hM p.idx.castSucc :=
        (quantileCutoff_strictMono K hK M hM).monotone
          (by change q.idx.val + 1 ≤ p.idx.val; exact hgt)
      have hp0 : p.idx.val ≠ 0 := by
        have : q.idx.val < p.idx.val := hgt
        omega
      unfold A at hxp hxq
      simp only [hp0, ↓reduceIte, mem_ofPred_eq] at hxp
      split_ifs at hxq with hq0
      · simp only [mem_ofPred_eq] at hxq
        linarith
      · simp only [mem_ofPred_eq] at hxq
        linarith
  have hAu : (⋃ p : QuantilePt K hK M hM, A p) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx_le : (x : ℝ) ≤ quantileCutoff K hK M hM ⟨M, Nat.lt_succ_self M⟩ := by
      rw [quantileCutoff_last]
      exact x.2.2
    have hx_ge : quantileCutoff K hK M hM 0 ≤ (x : ℝ) := by
      rw [quantileCutoff_zero]
      exact x.2.1
    let Sfin : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦
      (x : ℝ) ≤ quantileCutoff K hK M hM i.succ
    have hSne : Sfin.Nonempty := by
      refine ⟨⟨M - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hsuc : (⟨M - 1, by omega⟩ : Fin M).succ = ⟨M, Nat.lt_succ_self M⟩ := by
        ext; simp; omega
      exact hsuc ▸ hx_le
    let i₀ : Fin M := Sfin.min' hSne
    have hi₀_mem : (x : ℝ) ≤ quantileCutoff K hK M hM i₀.succ :=
      (Finset.mem_filter.mp (Finset.min'_mem Sfin hSne)).2
    refine ⟨⟨i₀⟩, ?_⟩
    unfold A
    split_ifs with h0
    · exact hi₀_mem
    · refine ⟨?_, hi₀_mem⟩
      by_contra hnot
      push Not at hnot
      have hi0_pos : 1 ≤ i₀.val := Nat.pos_of_ne_zero h0
      have hi0_lt : i₀.val < M := i₀.isLt
      let j : Fin M := ⟨i₀.val - 1, by omega⟩
      have hj_succ : j.succ = i₀.castSucc := by ext; simp [j]; omega
      have hj_mem : j ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_succ ▸ hnot⟩
      have hmin : i₀ ≤ j := Finset.min'_le Sfin j hj_mem
      have hlt : j.val < i₀.val := by simp [j]; omega
      exact (not_le_of_gt hlt) hmin
  have hm_cell (p : QuantilePt K hK M hM) : m_L (A p) = (M : ℝ≥0∞)⁻¹ := by
    have hZ := (quantileZ_pos_and_le hK hM).1
    have hcont_d : Continuous (quantileDensity K) := by unfold quantileDensity; fun_prop
    have hint_S : Integrable (quantileDensity K) (volume.restrict S) :=
      (Continuous.continuousOn hcont_d).integrableOn_Icc
    have hZ_eq : (∫ x : ℝ, Real.exp (-(K / 2 * x ^ 2)) ∂volume.restrict S) = quantileZ K M := by
      unfold quantileZ quantileDensity
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hae : (Ioc (-quantileL K M) (quantileL K M) : Set ℝ) =ᵐ[volume] S :=
        Ioc_ae_eq_Icc
      exact (setIntegral_congr_set hae).symm
    have hm_tilde_Ioc (a c : ℝ) (ha : -quantileL K M ≤ a) (hc : c ≤ quantileL K M) (hac : a ≤ c) :
        m_tilde (Ioc a c) = ENNReal.ofReal (quantileCDF K M c - quantileCDF K M a) := by
      change ((volume.restrict S).tilted (fun x ↦ -(K / 2 * x ^ 2))) (Ioc a c) = _
      simp only [Measure.tilted]
      rw [withDensity_apply _ measurableSet_Ioc]
      have hsub : Ioc a c ⊆ S := fun y hy ↦ ⟨ha.trans hy.1.le, hy.2.trans hc⟩
      have heq_f : (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-(K / 2 * y ^ 2)) /
          ∫ x : ℝ, Real.exp (-(K / 2 * x ^ 2)) ∂volume.restrict S)) =
          fun y : ℝ ↦ ENNReal.ofReal ((quantileZ K M)⁻¹ * quantileDensity K y) := by
        ext y
        rw [hZ_eq, div_eq_inv_mul]
        rfl
      rw [heq_f, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
      have hint_Ioc : Integrable (fun y : ℝ ↦ (quantileZ K M)⁻¹ * quantileDensity K y)
          (volume.restrict (Ioc a c)) :=
        (hcont_d.const_mul _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
        (ae_of_all _ fun _ ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le)]
      congr 1
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hac]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont_d.intervalIntegrable (μ := volume) (-quantileL K M) a)
        (hcont_d.intervalIntegrable (μ := volume) a c)
      unfold quantileCDF
      have : ∫ t in a..c, quantileDensity K t =
          (∫ t in (-quantileL K M)..c, quantileDensity K t) -
            (∫ t in (-quantileL K M)..a, quantileDensity K t) := by linarith
      rw [this]
      ring
    have hm_tilde_Icc (a c : ℝ) (ha : -quantileL K M ≤ a) (hc : c ≤ quantileL K M) (hac : a ≤ c) :
        m_tilde (Icc a c) = ENNReal.ofReal (quantileCDF K M c - quantileCDF K M a) := by
      have hm_sing : m_tilde {a} = 0 := by
        change ((volume.restrict S).tilted (fun x ↦ -(K / 2 * x ^ 2))) {a} = 0
        simp only [Measure.tilted]
        rw [withDensity_apply _ (measurableSet_singleton a)]
        simp [Measure.restrict_apply (measurableSet_singleton a),
          measure_mono_null Set.inter_subset_left Real.volume_singleton]
      have hsub : Icc a c ⊆ Ioc a c ∪ {a} := fun t ht ↦ by
        by_cases hta : t = a
        · exact Or.inr hta
        · exact Or.inl ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩
      have hle : m_tilde (Icc a c) ≤ m_tilde (Ioc a c) := by
        calc m_tilde (Icc a c) ≤ m_tilde (Ioc a c ∪ {a}) := measure_mono hsub
          _ ≤ m_tilde (Ioc a c) + m_tilde {a} := measure_union_le _ _
          _ = m_tilde (Ioc a c) := by rw [hm_sing, add_zero]
      exact (le_antisymm hle (measure_mono Ioc_subset_Icc_self)).trans
        (hm_tilde_Ioc a c ha hc hac)
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ (hAm p)]
    have ha_mem := (quantileCutoff_spec K hK M hM p.idx.castSucc).1
    have hc_mem := (quantileCutoff_spec K hK M hM p.idx.succ).1
    have ha_cdf := (quantileCutoff_spec K hK M hM p.idx.castSucc).2
    have hc_cdf := (quantileCutoff_spec K hK M hM p.idx.succ).2
    have hac : quantileCutoff K hK M hM p.idx.castSucc ≤
        quantileCutoff K hK M hM p.idx.succ :=
      (quantileCutoff_strictMono K hK M hM (Fin.castSucc_lt_succ (i := p.idx))).le
    have hdiff_eq : quantileCDF K M (quantileCutoff K hK M hM p.idx.succ) -
        quantileCDF K M (quantileCutoff K hK M hM p.idx.castSucc) = (M : ℝ)⁻¹ := by
      rw [hc_cdf, ha_cdf]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      have hM0 : (M : ℝ) ≠ 0 := by positivity
      field_simp [hM0]
      ring
    have henn : ENNReal.ofReal ((M : ℝ)⁻¹) = (M : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.ofReal_natCast M, ENNReal.ofReal_inv_of_pos (by positivity)]
    by_cases hp0 : p.idx.val = 0
    · have hzero : p.idx.castSucc = 0 := Fin.ext hp0
      have himg : Subtype.val '' A p =
          Icc (quantileCutoff K hK M hM p.idx.castSucc) (quantileCutoff K hK M hM p.idx.succ) := by
        rw [hzero, quantileCutoff_zero]
        ext y
        constructor
        · rintro ⟨⟨z, hz⟩, hzm, rfl⟩
          dsimp only at hzm ⊢
          unfold A at hzm
          simp only [hp0, ↓reduceIte] at hzm
          exact ⟨hz.1, hzm⟩
        · intro hy
          refine ⟨⟨y, hy.1, hy.2.trans hc_mem.2⟩, ?_, rfl⟩
          unfold A
          simp only [hp0, ↓reduceIte]
          exact hy.2
      rw [himg, hm_tilde_Icc _ _ ha_mem.1 hc_mem.2 hac, hdiff_eq, henn]
    · have himg : Subtype.val '' A p =
          Ioc (quantileCutoff K hK M hM p.idx.castSucc) (quantileCutoff K hK M hM p.idx.succ) := by
        ext y
        constructor
        · rintro ⟨⟨z, hz⟩, hzm, rfl⟩
          dsimp only at hzm ⊢
          unfold A at hzm
          simp only [hp0, ↓reduceIte] at hzm
          exact hzm
        · intro hy
          refine ⟨⟨y, ha_mem.1.trans hy.1.le, hy.2.trans hc_mem.2⟩, ?_, rfl⟩
          unfold A
          simp only [hp0, ↓reduceIte]
          exact hy
      rw [himg, hm_tilde_Ioc _ _ ha_mem.1 hc_mem.2 hac, hdiff_eq, henn]
  have hApos : ∀ p, 0 < M_L.reference (A p) := fun p ↦ by
    rw [TauCeti.MetricMeasureSpace.reference_ofFinite, hm_cell p]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top M)
  set δ_M : ℝ := Real.sqrt (2 * Real.pi / K) * Real.exp (-Real.sqrt (Real.log M))
  have hδ_nn : 0 ≤ δ_M := by positivity
  have hcell_dist (p : QuantilePt K hK M hM) (x : S) (hx : x ∈ A p) :
      |(x : ℝ) - quantilePtCoord K hK M hM p.idx| ≤ δ_M := by
    have hx_mem : (x : ℝ) ∈
        Icc (quantileCutoff K hK M hM p.idx.castSucc) (quantileCutoff K hK M hM p.idx.succ) := by
      unfold A at hx
      split_ifs at hx with hp0
      · have hzero : p.idx.castSucc = 0 := Fin.ext hp0
        rw [hzero, quantileCutoff_zero]
        exact ⟨x.2.1, hx⟩
      · exact ⟨hx.1.le, hx.2⟩
    have hc_mem := quantilePtCoord_mem_cell K hK M hM p.idx
    have hdiff : |(x : ℝ) - quantilePtCoord K hK M hM p.idx| ≤
        quantileCutoff K hK M hM p.idx.succ - quantileCutoff K hK M hM p.idx.castSucc := by
      rw [abs_le]
      constructor <;> linarith [hx_mem.1, hx_mem.2, hc_mem.1, hc_mem.2]
    exact hdiff.trans (quantileCutoff_width_le K hK M hM p.idx)
  have hlift_dist : ∀ p₁ p₂ : QuantilePt K hK M hM, ∀ x₁ ∈ A p₁, ∀ x₂ ∈ A p₂,
      dist x₁ x₂ ≤ dist p₁ p₂ + (2 * δ_M) := by
    intro p₁ p₂ x₁ hx₁ x₂ hx₂
    rw [Subtype.dist_eq]
    change dist (x₁ : ℝ) (x₂ : ℝ) ≤
      dist (quantilePtCoord K hK M hM p₁.idx) (quantilePtCoord K hK M hM p₂.idx) + 2 * δ_M
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := hcell_dist p₁ x₁ hx₁
    have h2 := hcell_dist p₂ x₂ hx₂
    rw [abs_le] at h1 h2 ⊢
    rcases abs_cases (quantilePtCoord K hK M hM p₁.idx - quantilePtCoord K hK M hM p₂.idx) with
      ⟨habs, _⟩ | ⟨habs, _⟩ <;>
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, habs]
  have hpush_dist : ∀ p₁ p₂ : QuantilePt K hK M hM, ∀ x₁ ∈ A p₁, ∀ x₂ ∈ A p₂,
      dist p₁ p₂ ≤ dist x₁ x₂ + (2 * δ_M) := by
    intro p₁ p₂ x₁ hx₁ x₂ hx₂
    rw [Subtype.dist_eq]
    change dist (quantilePtCoord K hK M hM p₁.idx) (quantilePtCoord K hK M hM p₂.idx) ≤
      dist (x₁ : ℝ) (x₂ : ℝ) + 2 * δ_M
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := hcell_dist p₁ x₁ hx₁
    have h2 := hcell_dist p₂ x₂ hx₂
    rw [abs_le] at h1 h2 ⊢
    rcases abs_cases ((x₁ : ℝ) - (x₂ : ℝ)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, habs]
  have hh₀ : 2 * δ_M + 2 * δ_M ≤ quantileError K M := by
    unfold quantileError δ_M
    linarith
  have hcurv_raw := roughCurv_of_metricCoupling_partition M_L hK.le hCD A hAm hAd hAu hApos
    (by positivity) (by positivity) hh₀ hlift_dist hpush_dist
  dsimp only at hcurv_raw
  have hm_eq : (∑ p : QuantilePt K hK M hM, M_L.reference (A p) • Measure.dirac p) =
      quantileUnifMeasure K hK M hM := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [M_L, TauCeti.MetricMeasureSpace.reference_ofFinite, hm_cell p]
  have : IsFiniteMeasure (∑ p : QuantilePt K hK M hM, M_L.reference (A p) • Measure.dirac p) :=
    isFiniteMeasure_sum_smul_dirac M_L.reference A
  have hof : ∀ {m₁ m₂ : Measure (QuantilePt K hK M hM)} [IsFiniteMeasure m₁]
      [IsFiniteMeasure m₂], m₁ = m₂ →
      TauCeti.MetricMeasureSpace.ofFinite m₁ = TauCeti.MetricMeasureSpace.ofFinite m₂ := by
    intro m₁ m₂ _ _ h
    cases h
    rfl
  rw [hof hm_eq] at hcurv_raw
  exact hcurv_raw

private theorem quantileError_tendsto_zero {K : ℝ} (_hK : 0 < K) :
    Filter.Tendsto (quantileError K) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Filter.Tendsto (fun M : ℕ ↦ Real.sqrt (Real.log (M : ℝ)))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [hlog.eventually_ge_atTop (max B 0 ^ 2)] with M hM
    exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hM)
  have hexp : Filter.Tendsto (fun M : ℕ ↦ Real.exp (-Real.sqrt (Real.log (M : ℝ))))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hsqrt
  unfold quantileError
  simpa [mul_zero] using (tendsto_const_nhds.mul hexp)

private theorem quantileRatio_tendsto_one {K : ℝ} (hK : 0 < K) :
    Filter.Tendsto (fun n : ℕ ↦
        Metric.diam (Set.univ : Set (QuantilePt K hK (n + 3) (by omega))) /
          Real.sqrt ((8 / K) * Real.log ((n + 3 : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
  have heq : ∀ n : ℕ,
      Metric.diam (Set.univ : Set (QuantilePt K hK (n + 3) (by omega))) /
          Real.sqrt ((8 / K) * Real.log ((n + 3 : ℕ) : ℝ)) =
        Real.sqrt (1 - (Real.log ((n + 3 : ℕ) : ℝ)) ^ (-1 / 2 : ℝ)) := by
    intro n
    rw [quantilePt_diam_eq K hK (n + 3) (by omega), quantileL, quantileEps]
    exact log_bm_sharpness_ratio_formula hK (one_lt_log_of_three_le (by omega))
  simp_rw [heq]
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log ((n + 3 : ℕ) : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 3))
  have hrpow : Filter.Tendsto (fun n : ℕ ↦ (Real.log ((n + 3 : ℕ) : ℝ)) ^ (-1 / 2 : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) Filter.atTop (nhds 0) := by
      simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    exact h0.comp hlog
  have hsub : Filter.Tendsto (fun n : ℕ ↦ 1 - (Real.log ((n + 3 : ℕ) : ℝ)) ^ (-1 / 2 : ℝ))
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hrpow
  have hsqrt : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (1 - (Real.log ((n + 3 : ℕ) : ℝ)) ^ (-1 / 2 : ℝ)))
      Filter.atTop (nhds (Real.sqrt (1 - 0))) :=
    (Real.continuous_sqrt.continuousAt).tendsto.comp hsub
  simpa using hsqrt

/-- **Theorem 8(2) — Asymptotic Sharpness of the $\sqrt{8}$ Prefactor**:
for every `K > 0`, the truncated 1D Gaussian equal-mass quantile discretizations
`(QuantilePt K hK M hM, |·|, m_unif)` satisfy `RoughCurv ... (quantileError K M) K` with
`quantileError K M → 0`, uniform vertex mass `(M : ℝ)⁻¹`, and
`diam(V_M) / √((8 / K) * log M) → 1`. In particular, for every `ε > 0`, there exists a
finite probability space satisfying `RoughCurv V h_M K` with `h_M < ε` and
`(1 - ε) * √((8 / K) * log (1 / m_min)) ≤ diam(V)`. -/
theorem thm_logarithmic_bonnet_myers_sharpness {K : ℝ} (hK : 0 < K) :
    (∀ (M : ℕ) (hM : 3 ≤ M),
      RoughCurv (quantileMMS K hK M hM) (quantileError K M) K ∧
      (quantileMMS K hK M hM).support = Set.univ ∧
      (∀ p : QuantilePt K hK M hM, ((quantileMMS K hK M hM).reference {p}).toReal = (M : ℝ)⁻¹) ∧
      Metric.diam (Set.univ : Set (QuantilePt K hK M hM)) = 2 * quantileL K M) ∧
    Filter.Tendsto (quantileError K) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦
      Metric.diam (Set.univ : Set (QuantilePt K hK (n + 3) (by omega))) /
        Real.sqrt ((8 / K) * Real.log ((n + 3 : ℕ) : ℝ)))
      Filter.atTop (nhds 1) ∧
    ∀ {ε : ℝ}, 0 < ε → ∃ (M : ℕ) (hM : 3 ≤ M),
      RoughCurv (quantileMMS K hK M hM) (quantileError K M) K ∧
      quantileError K M < ε ∧
      (1 - ε) * Real.sqrt ((8 / K) * Real.log (1 / (M : ℝ)⁻¹)) ≤
        Metric.diam (Set.univ : Set (QuantilePt K hK M hM)) := by
  refine ⟨fun M hM ↦ ⟨quantileMMS_roughCurv K hK M hM, quantileMMS_support_univ K hK M hM,
      quantileMMS_singleton_toReal K hK M hM, quantilePt_diam_eq K hK M hM⟩,
    quantileError_tendsto_zero hK, quantileRatio_tendsto_one hK, ?_⟩
  intro ε hε
  have h1 := (quantileError_tendsto_zero hK).eventually (gt_mem_nhds hε)
  have h2 := (quantileRatio_tendsto_one hK).eventually (lt_mem_nhds (by linarith : 1 - ε < 1))
  have h1' : ∀ᶠ n : ℕ in Filter.atTop, quantileError K (n + 3) < ε :=
    (Filter.tendsto_add_atTop_nat 3).eventually h1
  obtain ⟨n, hn1, hn2⟩ := (h1'.and h2).exists
  refine ⟨n + 3, by omega, quantileMMS_roughCurv K hK (n + 3) (by omega), hn1, ?_⟩
  have hlog : 0 < Real.log ((n + 3 : ℕ) : ℝ) :=
    zero_lt_one.trans (one_lt_log_of_three_le (by omega))
  have hden : 0 < Real.sqrt ((8 / K) * Real.log ((n + 3 : ℕ) : ℝ)) := by positivity
  rw [one_div, inv_inv]
  exact (lt_div_iff₀ hden).mp hn2 |>.le

end LogBMPart2QuantileDiscretization

section LogBMPart3AndBundled

/-- **Theorem 8(3) — Exact Finite-vs.-Infinite Crossover**:
`√((8 / K) * log (1 / m_min)) < π * √((N - 1) / K)` if and only if
`1 / m_min < exp(π^2 * (N - 1) / 8)` (so with `Λ > 0, h ≥ 0`, the logarithmic bound is
strictly sharper than the finite-dimensional `(K, N)` Bonnet–Myers bound precisely in that
exponential regime). -/
theorem thm_logarithmic_bonnet_myers_crossover {Λ h K N m_min : ℝ} (hΛ : 0 < Λ) (hK : 0 < K)
    (hN : 1 ≤ N) (hm_pos : 0 < m_min) (hm_le : m_min ≤ 1) :
    (Real.sqrt ((8 / K) * Real.log (1 / m_min)) < Real.pi * Real.sqrt ((N - 1) / K) ↔
      1 / m_min < Real.exp (Real.pi ^ 2 * (N - 1) / 8)) ∧
    (1 / m_min < Real.exp (Real.pi ^ 2 * (N - 1) / 8) →
      Λ * (Real.sqrt ((8 / K) * Real.log (1 / m_min)) + h) <
        Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h)) := by
  have hiff := log_bm_crossover_iff hK hN hm_pos hm_le
  refine ⟨hiff, fun hlt ↦ ?_⟩
  exact mul_lt_mul_of_pos_left (by linarith [hiff.mpr hlt]) hΛ

/-- **Theorem 8 (`thm:logarithmic-bm`) — Bundled Logarithmic-Mass Bonnet–Myers Theorem**:
1. Pairwise and global diameter bounds under `RoughLambdaCurv M Λ h K` (`Λ ≥ 1`, `h ≥ 0`, `K > 0`)
   on any finite full-support probability space `(V, d, m)`;
2. Asymptotic sharpness of the `√8` prefactor via equal-mass quantile discretizations of
   truncated 1D Gaussians;
3. Exact finite-vs.-infinite crossover `1 / m_min < exp(π^2 * (N - 1) / 8)`. -/
theorem thm_logarithmic_bonnet_myers
    {V : Type*} [Fintype V] [MetricSpace V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [BorelSpace V]
    (M : TauCeti.MetricMeasureSpace V) [IsProbabilityMeasure M.reference]
    (hsupp : M.support = Set.univ)
    {Λ h K N m_min : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K) (hN : 1 ≤ N)
    (hm_min_pos : 0 < m_min) (hm_min : ∀ w : V, m_min ≤ (M.reference {w}).toReal)
    (hCurv : RoughLambdaCurv M Λ h K) :
    (Metric.diam (Set.univ : Set V) ≤ Λ * (Real.sqrt ((8 / K) * Real.log (1 / m_min)) + h)) ∧
    ((∀ (n : ℕ) (hn : 3 ≤ n),
      RoughCurv (quantileMMS K hK n hn) (quantileError K n) K) ∧
      Filter.Tendsto (quantileError K) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n : ℕ ↦
        Metric.diam (Set.univ : Set (QuantilePt K hK (n + 3) (by omega))) /
          Real.sqrt ((8 / K) * Real.log ((n + 3 : ℕ) : ℝ)))
        Filter.atTop (nhds 1)) ∧
    (1 / m_min < Real.exp (Real.pi ^ 2 * (N - 1) / 8) →
      Λ * (Real.sqrt ((8 / K) * Real.log (1 / m_min)) + h) <
        Λ * (Real.pi * Real.sqrt ((N - 1) / K) + h)) := by
  obtain ⟨w₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure M.reference
  have hm_le_one : (M.reference {w₀}).toReal ≤ 1 := by
    have hle : M.reference {w₀} ≤ M.reference Set.univ := measure_mono (subset_univ _)
    rw [measure_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hsharp := thm_logarithmic_bonnet_myers_sharpness hK
  have hcross := thm_logarithmic_bonnet_myers_crossover (h := h) (zero_lt_one.trans_le hΛ) hK hN
    hm_min_pos ((hm_min w₀).trans hm_le_one)
  exact ⟨thm_logarithmic_bonnet_myers_diam M hsupp hΛ hh hK hm_min_pos hm_min hCurv,
    ⟨fun n hn ↦ (hsharp.1 n hn).1, hsharp.2.1, hsharp.2.2.1⟩, hcross.2⟩

end LogBMPart3AndBundled

end LogarithmicBonnetMyers

end RoughRicciPolytopes

end
