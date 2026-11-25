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

public import RoughRicciPolytopes.RoughTransport.PerturbedWasserstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Rough Bonnet–Myers Diameter Bound (`thm_Bonciocat_BM`)

This module proves Bonciocat's rough Bonnet–Myers theorem (Bonciocat 2014, Corollary 4.5,
`thm:Bonciocat-BM` in `RoughRicciPolytopal-Nov26.tex`): every metric-measure space `(X, d, m)`
satisfying the strong rough curvature-dimension condition `RoughCDs M h K N` with `0 < h`,
`0 < K`, and `1 ≤ N` has bounded reference support of diameter at most
`√((N - 1) / K) * π + h`.

Both `1 < N` (choosing `N' = N`) and `N = 1` (choosing `N' = 1 + ε > 1` with small `ε > 0`)
are handled uniformly via `TauCeti.distortionTau_eq_top_of_lt` and
`TauCeti.renyiEntropy_ne_bot_of_measure_compl_eq_zero` at the midpoint `t = 1 / 2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem bm_gap_pos {d B h : ℝ} (hlt : B + h < d) :
    0 < (d - (B + h)) / 4 := by
  linarith

-- tier: T0
theorem bm_roughTheta_gt_of_dist_balls {K d₀₁ dz₀ dz₁ dzz B h δ : ℝ}
    (hK : 0 < K) (hz₀ : dz₀ < δ) (hz₁ : dz₁ < δ)
    (htri : d₀₁ ≤ dz₀ + dzz + dz₁) (hgap : B + h + 3 * δ < d₀₁) :
    B + δ < roughTheta K h dzz := by
  rw [roughTheta_of_nonneg hK.le]
  exact lt_max_of_lt_left (by linarith)

-- tier: T0
theorem bm_one_eps_pos {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    0 < K * (δ / (2 * Real.pi)) ^ 2 := by
  positivity

/-! ### 2. Pairwise Support Distance Bound and Rough Bonnet–Myers Theorem -/

/-- Pairwise form of **Rough Bonnet–Myers** (`thm:Bonciocat-BM`): under `RoughCDs M h K N` with
`0 < h`, `0 < K`, `1 ≤ N`, any two points `x₀, x₁ ∈ M.support` satisfy
`dist x₀ x₁ ≤ √((N - 1) / K) * π + h`. -/
theorem thm_Bonciocat_BM_dist_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X)
    {h K N : ℝ} (hh : 0 < h) (hK : 0 < K) (hN : 1 ≤ N)
    (hCDs : RoughCDs M h K N)
    {x₀ x₁ : X} (hx₀ : x₀ ∈ M.support) (hx₁ : x₁ ∈ M.support) :
    dist x₀ x₁ ≤ Real.sqrt ((N - 1) / K) * Real.pi + h := by
  have _ := hh
  set B := Real.sqrt ((N - 1) / K) * Real.pi with hB_def
  by_contra! hlt
  set δ := (dist x₀ x₁ - (B + h)) / 4 with hδ_def
  have hδ : 0 < δ := bm_gap_pos hlt
  have hgap : B + h + 3 * δ < dist x₀ x₁ := by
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
  obtain ⟨q, hq, hall⟩ := hCDs hac₀ hac₁ hb₀ hb₁
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨η, -, hbη, -, hS⟩ := hall (1 / 2) ht
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  -- Select dimension parameter `N' > 1` (`N' = N` if `1 < N`, or `N' = 1 + ε` if `N = 1`)
  -- so `π * √((N' - 1) / K) < B + δ`.
  obtain ⟨N', hNN', hN'1, hcrit⟩ :
      ∃ N' : ℝ, N ≤ N' ∧ 1 < N' ∧ Real.pi * Real.sqrt ((N' - 1) / K) < B + δ := by
    rcases lt_or_eq_of_le hN with hN_gt | rfl
    · refine ⟨N, le_rfl, hN_gt, ?_⟩
      rw [hB_def, mul_comm Real.pi]
      linarith
    · set ε := K * (δ / (2 * Real.pi)) ^ 2 with hε_def
      have hε : 0 < ε := bm_one_eps_pos hK hδ
      refine ⟨1 + ε, by linarith, by linarith, ?_⟩
      have hB0 : B = 0 := by simp [hB_def]
      have hcalc : Real.pi * Real.sqrt (((1 + ε) - 1) / K) = δ / 2 := by
        rw [add_sub_cancel_left, hε_def, mul_div_cancel_left₀ _ hK.ne',
          Real.sqrt_sq (by positivity)]
        field_simp [Real.pi_pos.ne']
      rw [hB0, zero_add, hcalc]
      linarith
  have hS_N' := hS N' hNN'
  -- `η` has bounded topological support, hence finite `M.reference`-mass there, so `S_{N'} ≠ ⊥`.
  have hη_compl : ((η : ProbabilityMeasure X) : Measure X)
      (((η : ProbabilityMeasure X) : Measure X).support)ᶜ = 0 :=
    Measure.measure_compl_support
  have hm_supp : M.reference ((η : ProbabilityMeasure X) : Measure X).support ≠ ∞ :=
    (M.finite_bounded _ hbη).ne
  refine TauCeti.renyiEntropy_ne_bot_of_measure_compl_eq_zero hN'1.le hη_compl hm_supp
    (le_bot_iff.mp (hS_N'.trans_eq ?_))
  -- On `q`-a.e. pair `(z.1, z.2) ∈ B(x₀, δ) × B(x₁, δ)`, `roughTheta` exceeds critical distance.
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
  have hθ : Real.pi * Real.sqrt ((N' - 1) / K) < roughTheta K h (dist z.1 z.2) :=
    hcrit.trans (bm_roughTheta_gt_of_dist_balls hK hz₀ hz₁ htri hgap)
  have hN'0 : 0 < N' := zero_lt_one.trans hN'1
  have hne : ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨-, hneg⟩ | ⟨htop, -⟩)
    · linarith [inv_pos.mpr hN'0]
    · exact hρ.ne htop
  rw [TauCeti.distortionTau_eq_top_of_lt hK hθ, ENNReal.top_mul hne, top_add]

/-- Under `RoughCDs M h K N` with `0 < h`, `0 < K`, `1 ≤ N`, the support `M.support` is bounded. -/
theorem thm_Bonciocat_BM_isBounded_support {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X)
    {h K N : ℝ} (hh : 0 < h) (hK : 0 < K) (hN : 1 ≤ N)
    (hCDs : RoughCDs M h K N) :
    Bornology.IsBounded M.support :=
  Metric.isBounded_iff.mpr ⟨Real.sqrt ((N - 1) / K) * Real.pi + h,
    fun _ hx₀ _ hx₁ ↦ thm_Bonciocat_BM_dist_le M hh hK hN hCDs hx₀ hx₁⟩

/-- **Rough Bonnet–Myers Theorem** (Bonciocat 2014, Corollary 4.5, `thm:Bonciocat-BM`):
if `(M, d, m)` satisfies `RoughCDs M h K N` with `0 < h`, `0 < K`, and `1 ≤ N`, then
`diam (supp m) ≤ √((N - 1) / K) * π + h`. -/
theorem thm_Bonciocat_BM {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X)
    {h K N : ℝ} (hh : 0 < h) (hK : 0 < K) (hN : 1 ≤ N)
    (hCDs : RoughCDs M h K N) :
    Metric.diam M.support ≤ Real.sqrt ((N - 1) / K) * Real.pi + h := by
  have hnonneg : 0 ≤ Real.sqrt ((N - 1) / K) * Real.pi + h :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le) hh.le
  exact Metric.diam_le_of_forall_dist_le hnonneg
    fun _ hx₀ _ hx₁ ↦ thm_Bonciocat_BM_dist_le M hh hK hN hCDs hx₀ hx₁

end RoughRicciPolytopes

end
