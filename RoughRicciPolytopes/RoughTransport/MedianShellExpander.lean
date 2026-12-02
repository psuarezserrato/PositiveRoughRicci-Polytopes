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

public import RoughRicciPolytopes.RoughTransport.PositiveRoughConsequences

/-!
# Intrinsic Median-Shell Concentration & Rough-CD Expander Exclusion (`V7-W3`)

This module formalizes Proposition 26 (`prop:rough-cd-median-shell-expander`,
`AlexandrovSpectralPolytopes-V7-2026.tex` L2094–2156, including `ALERT-7`'s sharper uniform-measure
expander bound) without any custom geometric typeclasses:

1. **Median-Shell Constants & Exact Evaluations**:
   * `medianShellN N := max N 4`, `medianShellGamma N := 2 * (1 - 1 / medianShellN N)`,
   * `medianShellT0 Λ N := 2 ^ (-(5 * N' - 3) / (N' - 2)) * Λ ^ (-2 * (N' - 1) / (N' - 2))`,
   * `medianShellCStar Λ N := (1 / 2) * (medianShellT0 Λ N / 2) ^ N'`,
   * exact evaluations `medianShellT0 1 4 = 2 ^ (-(17 / 2 : ℝ))` and
     `medianShellCStar 1 4 = (2 : ℝ) ^ (-39 : ℤ)`.
2. **Part (1) — Intrinsic Median-Shell Lower Bound (`median_shell_lower_bound`)**:
   under weak `RoughLambdaCD M Λ h N` (`1 ≤ Λ`, `0 ≤ h`, `1 ≤ N`) on a finite metric probability
   space, any `x₀ ∈ M.support` with `(m {x₀}).toReal < 1 / 2` has strictly positive median radius
   `R_{1/2}(x₀) > 0` and obeys
   $$t_0\,(1 / 2)^{1 / N'} \le m(B(x_0, R_{1/2} / 2))^{1 / N'} +
     4^{1 - 1 / N'}(t_0 \Lambda + h / R_{1/2})^\gamma,$$
   forcing `m(B(x₀, R_{1/2} / 2)) ≥ medianShellCStar Λ N` whenever `h ≤ t₀ * Λ * R_{1/2}`.
3. **Part (2) — Skewed Two-Point Sharpness (`asymTwoPoint_median_shell_sharpness`)**:
   for `0 < ε < medianShellCStar Λ N`, `asymTwoPointMMS D ε` (`0 < D`) has median radius `D`,
   half-median ball mass `ε`, fails `RoughLambdaCD` for all `0 ≤ h ≤ medianShellT0 Λ N * Λ * D`,
   yet satisfies `RoughLambdaCD` and `RoughCD` at `Λ = 1, h = D / 4`.
4. **Part (3) — Intrinsic Rough-CD Vertex-Expander Exclusion**:
   on any connected `φ₀`-vertex expander (`0 < φ₀`, `3 ≤ |V|`), proves BOTH the uniform-measure
   bound `min ((1 + φ₀) ^ (-k₀)) ((1 / 2) * (1 + φ₀) ^ (1 - k₀))` AND the bounded-mass-ratio bound
   `ρ₀ ^ 2 * (1 + φ₀) ^ (1 - k₀)` (`k₀ = ⌈R_{1/2} / 2⌉`), refuting `RoughLambdaCD` along
   bounded-degree expander sequences as `|V_n| → ∞` (`R_{1/2} → ∞`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric Topology
open scoped Classical ENNReal NNReal BigOperators

namespace RoughRicciPolytopes

/-! ### 0. Pre-Verified Algebraic & Integer Helpers -/

-- tier: T0
theorem v7_median_shell_ceil_sub {k : ℕ} (hk : 1 ≤ k) :
    k - k / 2 = (k + 1) / 2 ∧ (k - 1) - k / 2 = (k + 1) / 2 - 1 := by
  omega

-- tier: T0
theorem v7_median_shell_exp_lam_eq {N' : ℝ} (hN0 : N' ≠ 0) (hN2 : N' - 2 ≠ 0) :
    (-2 * (N' - 1) / (N' - 2) + 1) * (2 * (1 - 1 / N')) =
      -2 * (N' - 1) / (N' - 2) := by
  field_simp
  ring

-- tier: T0
theorem v7_median_shell_exp_two_eq {N' : ℝ} (hN0 : N' ≠ 0) (hN2 : N' - 2 ≠ 0) :
    (2 - (5 * N' - 3) / (N' - 2)) * (2 * (1 - 1 / N')) =
      -1 - (5 * N' - 3) / (N' - 2) - 1 / N' := by
  field_simp
  ring

/-! ### 1. Median-Shell Constants, Positivity (Gate L4), and Exact Evaluations -/

/-- Effective dimension $N' := \max\{N, 4\} \ge 4$ (`prop:rough-cd-median-shell-expander`,
V7 L2095). -/
def medianShellN (N : ℝ) : ℝ :=
  max N 4

/-- Hölder-Markov exponent $\gamma := 2(1 - 1 / N') \ge 3 / 2$ (V7 L2095). -/
def medianShellGamma (N : ℝ) : ℝ :=
  2 * (1 - 1 / medianShellN N)

/-- Sub-mixture interpolation time
$t_0(\Lambda, N) := 2^{-(5 N' - 3)/(N' - 2)} \Lambda^{-2(N' - 1)/(N' - 2)}$ (V7 L2097). -/
def medianShellT0 (Λ N : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(5 * medianShellN N - 3) / (medianShellN N - 2)) *
    Λ ^ (-2 * (medianShellN N - 1) / (medianShellN N - 2))

/-- Universal median-shell lower bound constant
$c_*(\Lambda, N) := \frac{1}{2} (t_0(\Lambda, N) / 2)^{N'}$ (V7 L2098). -/
def medianShellCStar (Λ N : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (medianShellT0 Λ N / 2) ^ medianShellN N

-- tier: T1
theorem four_le_medianShellN (N : ℝ) : 4 ≤ medianShellN N :=
  le_max_right N 4

-- tier: T1
theorem le_medianShellN (N : ℝ) : N ≤ medianShellN N :=
  le_max_left N 4

-- tier: T1
theorem medianShellGamma_ge_three_halves (N : ℝ) : 3 / 2 ≤ medianShellGamma N := by
  unfold medianShellGamma
  have h4 : (4 : ℝ) ≤ medianShellN N := four_le_medianShellN N
  have hpos : 0 < medianShellN N := by linarith
  have hinv : 1 / medianShellN N ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
  linarith

/-- Gate L4 strict positivity: `0 < medianShellT0 Λ N` for `0 < Λ`. -/
-- tier: T1
theorem medianShellT0_pos {Λ : ℝ} (hΛ : 0 < Λ) (N : ℝ) : 0 < medianShellT0 Λ N := by
  unfold medianShellT0
  exact mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hΛ _)

/-- Sub-mixture window bound `medianShellT0 Λ N < Λ ^ (-2 : ℤ) ≤ 1` for `1 ≤ Λ` (V7 L2097,
L2133). -/
-- tier: T1
theorem medianShellT0_lt_inv_sq {Λ : ℝ} (hΛ : 1 ≤ Λ) (N : ℝ) :
    medianShellT0 Λ N < Λ ^ (-2 : ℤ) ∧ Λ ^ (-2 : ℤ) ≤ 1 := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  set N' := medianShellN N
  have hN4 : 4 ≤ N' := four_le_medianShellN N
  have hN2 : 0 < N' - 2 := by linarith
  have hexp2 : -(5 * N' - 3) / (N' - 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hN2
  have h2_lt : (2 : ℝ) ^ (-(5 * N' - 3) / (N' - 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp2
  have hexpΛ : -2 * (N' - 1) / (N' - 2) ≤ (-2 : ℝ) := by
    rw [div_le_iff₀ hN2]
    linarith
  have hΛ_le : Λ ^ (-2 * (N' - 1) / (N' - 2)) ≤ Λ ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hΛ hexpΛ
  have hΛ_pos : 0 < Λ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hΛ0 _
  have hzpow : Λ ^ (-2 : ℝ) = Λ ^ (-2 : ℤ) := by
    simp
  refine ⟨?_, ?_⟩
  · unfold medianShellT0
    calc (2 : ℝ) ^ (-(5 * N' - 3) / (N' - 2)) * Λ ^ (-2 * (N' - 1) / (N' - 2))
        ≤ (2 : ℝ) ^ (-(5 * N' - 3) / (N' - 2)) * Λ ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left hΛ_le (Real.rpow_pos_of_pos two_pos _).le
      _ < 1 * Λ ^ (-2 : ℝ) := mul_lt_mul_of_pos_right h2_lt hΛ_pos
      _ = Λ ^ (-2 : ℤ) := by rw [one_mul, hzpow]
  · rw [← hzpow]
    exact Real.rpow_le_one_of_one_le_of_nonpos hΛ (by norm_num)

-- tier: T1
theorem medianShellT0_mem_Icc {Λ : ℝ} (hΛ : 1 ≤ Λ) (N : ℝ) :
    medianShellT0 Λ N ∈ Icc (0 : ℝ) 1 := by
  have h0 := (medianShellT0_pos (zero_lt_one.trans_le hΛ) N).le
  obtain ⟨h1, h2⟩ := medianShellT0_lt_inv_sq hΛ N
  exact ⟨h0, (h1.trans_le h2).le⟩

/-- Gate L4 strict positivity: `0 < medianShellCStar Λ N` for `0 < Λ`. -/
-- tier: T1
theorem medianShellCStar_pos {Λ : ℝ} (hΛ : 0 < Λ) (N : ℝ) : 0 < medianShellCStar Λ N := by
  unfold medianShellCStar
  have ht0 := medianShellT0_pos hΛ N
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos ht0 two_pos) _)

-- tier: T1
theorem medianShellCStar_lt_half {Λ : ℝ} (hΛ : 1 ≤ Λ) (N : ℝ) :
    medianShellCStar Λ N < 1 / 2 := by
  unfold medianShellCStar
  have ht0_pos := medianShellT0_pos (zero_lt_one.trans_le hΛ) N
  obtain ⟨ht0_lt, hinv_le⟩ := medianShellT0_lt_inv_sq hΛ N
  have hdiv_lt : medianShellT0 Λ N / 2 < 1 := by linarith [ht0_lt.trans_le hinv_le]
  have hN_pos : 0 < medianShellN N := lt_of_lt_of_le (by norm_num) (four_le_medianShellN N)
  have hrpow_lt : (medianShellT0 Λ N / 2) ^ medianShellN N < 1 :=
    Real.rpow_lt_one (div_nonneg ht0_pos.le zero_le_two) hdiv_lt hN_pos
  linarith

/-- Exact evaluation `medianShellT0 1 4 = 2 ^ (-17 / 2)` (V7 L2102). -/
-- tier: T1
theorem medianShellT0_one_four : medianShellT0 1 4 = (2 : ℝ) ^ (-(17 / 2 : ℝ)) := by
  unfold medianShellT0 medianShellN
  rw [max_self, Real.one_rpow, mul_one]
  congr 1
  norm_num

/-- Exact evaluation `medianShellCStar 1 4 = 2 ^ (-39)` (V7 L2103). -/
-- tier: T1
theorem medianShellCStar_one_four : medianShellCStar 1 4 = (2 : ℝ) ^ (-39 : ℤ) := by
  unfold medianShellCStar
  rw [medianShellT0_one_four]
  have hN : medianShellN 4 = 4 := max_self 4
  rw [hN]
  have hdiv : (2 : ℝ) ^ (-(17 / 2 : ℝ)) / 2 = (2 : ℝ) ^ (-(19 / 2 : ℝ)) := by
    conv_lhs => rw [div_eq_mul_inv, ← Real.rpow_neg_one 2, ← Real.rpow_add two_pos]
    congr 1
    norm_num
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one 2]
  rw [hdiv, ← Real.rpow_mul two_pos.le, hhalf, ← Real.rpow_add two_pos,
    ← Real.rpow_intCast 2 (-39)]
  congr 1
  norm_num

/-- Key cancellation `(4 * t₀ * Λ) ^ γ = (1 / 2) * t₀ * (1 / 2) ^ (1 / N')` (V7 L2143). -/
-- tier: T1
theorem medianShell_error_budget_eq {Λ : ℝ} (hΛ : 0 < Λ) (N : ℝ) :
    (4 * medianShellT0 Λ N * Λ) ^ medianShellGamma N =
      (1 / 2 : ℝ) * medianShellT0 Λ N * (1 / 2 : ℝ) ^ (1 / medianShellN N) := by
  set N' := medianShellN N
  have hN4 : 4 ≤ N' := four_le_medianShellN N
  have hN0 : N' ≠ 0 := by linarith
  have hN2 : N' - 2 ≠ 0 := by linarith
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  have hbase : 4 * medianShellT0 Λ N * Λ =
      (2 : ℝ) ^ (2 - (5 * N' - 3) / (N' - 2)) *
        Λ ^ (-2 * (N' - 1) / (N' - 2) + 1) := by
    unfold medianShellT0
    change 4 * ((2 : ℝ) ^ (-(5 * N' - 3) / (N' - 2)) *
      Λ ^ (-2 * (N' - 1) / (N' - 2))) * Λ = _
    have h2_prod : (4 : ℝ) * (2 : ℝ) ^ (-(5 * N' - 3) / (N' - 2)) =
        (2 : ℝ) ^ (2 - (5 * N' - 3) / (N' - 2)) := by
      rw [h4, ← Real.rpow_add two_pos]
      congr 1
      ring
    have hΛ_prod : Λ ^ (-2 * (N' - 1) / (N' - 2)) * Λ =
        Λ ^ (-2 * (N' - 1) / (N' - 2) + 1) := by
      conv_lhs => rw [← Real.rpow_one Λ]
      rw [Real.rpow_add hΛ, Real.rpow_one]
    calc 4 * ((2 : ℝ) ^ (-(5 * N' - 3) / (N' - 2)) * Λ ^ (-2 * (N' - 1) / (N' - 2))) * Λ
        = (4 * (2 : ℝ) ^ (-(5 * N' - 3) / (N' - 2))) *
            (Λ ^ (-2 * (N' - 1) / (N' - 2)) * Λ) := by ring
      _ = (2 : ℝ) ^ (2 - (5 * N' - 3) / (N' - 2)) *
            Λ ^ (-2 * (N' - 1) / (N' - 2) + 1) := by rw [h2_prod, hΛ_prod]
  rw [hbase, medianShellGamma,
    Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg hΛ.le _),
    ← Real.rpow_mul two_pos.le, ← Real.rpow_mul hΛ.le]
  change (2 : ℝ) ^ ((2 - (5 * N' - 3) / (N' - 2)) * (2 * (1 - 1 / N'))) *
      Λ ^ ((-2 * (N' - 1) / (N' - 2) + 1) * (2 * (1 - 1 / N'))) = _
  rw [v7_median_shell_exp_two_eq hN0 hN2, v7_median_shell_exp_lam_eq hN0 hN2]
  have h2_split : (2 : ℝ) ^ (-1 - (5 * N' - 3) / (N' - 2) - 1 / N') =
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(5 * N' - 3) / (N' - 2)) * (1 / 2 : ℝ) ^ (1 / N') := by
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [one_div, ← Real.rpow_neg_one 2]
    have hhalf_pow : (1 / 2 : ℝ) ^ (1 / N') = (2 : ℝ) ^ (-(1 / N')) := by
      rw [hhalf, ← Real.rpow_mul two_pos.le]
      congr 1
      ring
    rw [hhalf_pow, hhalf, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    ring
  rw [h2_split]
  unfold medianShellT0
  change (1 / 2 : ℝ) * (2 : ℝ) ^ (-(5 * N' - 3) / (N' - 2)) * (1 / 2 : ℝ) ^ (1 / N') *
      Λ ^ (-2 * (N' - 1) / (N' - 2)) =
    (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(5 * N' - 3) / (N' - 2)) *
      Λ ^ (-2 * (N' - 1) / (N' - 2))) * (1 / 2 : ℝ) ^ (1 / N')
  ring

/-! ### 2. Intrinsic Median Radius `medianRadius` & Gate L4 Strict Positivity -/

/-- Intrinsic median radius
$R_{1/2}(x_0) := \inf\{r > 0 : m(B(x_0, r)) \ge 1 / 2\}$ (V7 eq. L2110). -/
def medianRadius {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (m : Measure X)
    (x₀ : X) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ 1 / 2 ≤ (m (Metric.closedBall x₀ r)).toReal}

section FiniteMedianRadius

variable {X : Type*} [Fintype X] [MetricSpace X] [MeasurableSpace X]

-- tier: T1
theorem medianRadius_set_nonempty (m : Measure X) [IsProbabilityMeasure m] (x₀ : X) :
    {r : ℝ | 0 < r ∧ 1 / 2 ≤ (m (Metric.closedBall x₀ r)).toReal}.Nonempty := by
  have : Nonempty X := ⟨x₀⟩
  let R_max : ℝ := (Finset.univ : Finset X).sup' Finset.univ_nonempty (fun y ↦ dist x₀ y) + 1
  have hR_pos : 0 < R_max := by
    have h0 : 0 ≤ (Finset.univ : Finset X).sup' Finset.univ_nonempty (fun y ↦ dist x₀ y) :=
      (dist_nonneg (x := x₀) (y := x₀)).trans
        (Finset.le_sup' (fun y ↦ dist x₀ y) (Finset.mem_univ x₀))
    linarith
  have hball_univ : Metric.closedBall x₀ R_max = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    rw [Metric.mem_closedBall, dist_comm]
    have hle := Finset.le_sup' (fun z ↦ dist x₀ z) (Finset.mem_univ y)
    linarith
  refine ⟨R_max, hR_pos, ?_⟩
  rw [hball_univ, measure_univ, ENNReal.toReal_one]
  norm_num

/-- **Gate L4 Strict Positivity & Attainment of `medianRadius`**: on any finite metric probability
space, whenever `(m {x₀}).toReal < 1 / 2`, the median radius satisfies `0 < medianRadius m x₀`,
`1 / 2 ≤ (m (closedBall x₀ (medianRadius m x₀))).toReal`, and `(m (closedBall x₀ r)).toReal < 1 / 2`
for every `0 ≤ r < medianRadius m x₀`. -/
-- tier: T1
theorem medianRadius_pos_and_spec (m : Measure X) [IsProbabilityMeasure m] {x₀ : X}
    (hx₀ : (m {x₀}).toReal < 1 / 2) :
    0 < medianRadius m x₀ ∧
      1 / 2 ≤ (m (Metric.closedBall x₀ (medianRadius m x₀))).toReal ∧
      ∀ {r : ℝ}, 0 ≤ r → r < medianRadius m x₀ →
        (m (Metric.closedBall x₀ r)).toReal < 1 / 2 := by
  classical
  let S_rad := {r : ℝ | 0 < r ∧ 1 / 2 ≤ (m (Metric.closedBall x₀ r)).toReal}
  have hSne : S_rad.Nonempty := medianRadius_set_nonempty m x₀
  have hbdd : BddBelow S_rad := ⟨0, fun _ hr ↦ hr.1.le⟩
  let others : Finset X := Finset.univ.filter (· ≠ x₀)
  have hothers_ne : others.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have huniv : ({x₀} : Set X) = Set.univ := by
      refine Set.eq_univ_of_forall fun y ↦ ?_
      by_contra hy
      have hmem : y ∈ others := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty y hmem
    rw [huniv, measure_univ, ENNReal.toReal_one] at hx₀
    linarith
  let δ₀ : ℝ := others.inf' hothers_ne (fun y ↦ dist y x₀)
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]
    intro y hy
    exact dist_pos.mpr (Finset.mem_filter.mp hy).2
  have hδ₀_le : ∀ r ∈ S_rad, δ₀ ≤ r := by
    intro r ⟨hr_pos, hr_mass⟩
    by_contra hlt
    push Not at hlt
    have hball_eq : Metric.closedBall x₀ r = {x₀} := by
      apply Subset.antisymm
      · intro y hy
        rw [Set.mem_singleton_iff]
        by_contra hne
        have hmem : y ∈ others := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩
        have hge : δ₀ ≤ dist y x₀ := Finset.inf'_le (fun z ↦ dist z x₀) hmem
        have hle : dist y x₀ ≤ r := Metric.mem_closedBall.mp hy
        linarith
      · rw [Set.singleton_subset_iff]
        exact Metric.mem_closedBall_self hr_pos.le
    rw [hball_eq] at hr_mass
    linarith
  have hR_ge : δ₀ ≤ medianRadius m x₀ := le_csInf hSne hδ₀_le
  have hR_pos : 0 < medianRadius m x₀ := hδ₀_pos.trans_le hR_ge
  -- Attainment on finite `X`:
  set R := medianRadius m x₀
  let far : Finset X := Finset.univ.filter (fun y ↦ R < dist y x₀)
  have hatt : 1 / 2 ≤ (m (Metric.closedBall x₀ R)).toReal := by
    rcases far.eq_empty_or_nonempty with hemp | hfar_ne
    · have hball_univ : Metric.closedBall x₀ R = Set.univ := by
        refine Set.eq_univ_of_forall fun y ↦ ?_
        rw [Metric.mem_closedBall]
        by_contra hgt
        push Not at hgt
        have hmem : y ∈ far := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hgt⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty y hmem
      rw [hball_univ, measure_univ, ENNReal.toReal_one]
      norm_num
    · let r₁ : ℝ := far.inf' hfar_ne (fun y ↦ dist y x₀)
      have hr₁_gt : R < r₁ := by
        rw [Finset.lt_inf'_iff]
        intro y hy
        exact (Finset.mem_filter.mp hy).2
      obtain ⟨r, hrS, hr_lt⟩ := Real.lt_sInf_add_pos hSne (sub_pos.mpr hr₁_gt)
      have hr_lt_r₁ : r < r₁ := by
        dsimp only [R, medianRadius, S_rad] at hr_lt ⊢
        linarith
      have hsub : Metric.closedBall x₀ r ⊆ Metric.closedBall x₀ R := by
        intro y hy
        rw [Metric.mem_closedBall] at hy ⊢
        by_contra hgt
        push Not at hgt
        have hmem : y ∈ far := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hgt⟩
        have hge : r₁ ≤ dist y x₀ := Finset.inf'_le (fun z ↦ dist z x₀) hmem
        linarith
      exact hrS.2.trans (ENNReal.toReal_mono (measure_ne_top m _) (measure_mono hsub))
  -- Strict `< 1 / 2` below `R`:
  have hbelow : ∀ {r : ℝ}, 0 ≤ r → r < R → (m (Metric.closedBall x₀ r)).toReal < 1 / 2 := by
    intro r hr0 hr_lt
    rcases hr0.eq_or_lt with rfl | hr_pos
    · simpa [Metric.closedBall_zero] using hx₀
    · by_contra hge
      push Not at hge
      exact (not_le_of_gt hr_lt) (csInf_le hbdd ⟨hr_pos, hge⟩)
  exact ⟨hR_pos, hatt, hbelow⟩

end FiniteMedianRadius

/-! ### 3. Part (1): Intrinsic Median-Shell Lower Bound (V7 L2106–2117) -/

section Part1MedianShell

/-- **Proposition 26 Part (1) (`median_shell_lower_bound`, V7 L2106–2117 & L2134–2143)**:
on any finite metric probability space `M` satisfying weak `RoughLambdaCD M Λ h N` (`1 ≤ Λ`,
`0 ≤ h`, `1 ≤ N`), every `x₀ ∈ M.support` with `(m {x₀}).toReal < 1 / 2` has `R_{1/2} > 0`,
satisfies the explicit Hölder–Markov inequality of V7 L2114–2115, and obeys
`medianShellCStar Λ N ≤ (m (closedBall x₀ (R_{1/2} / 2))).toReal` when `h ≤ t₀ * Λ * R_{1/2}`. -/
-- tier: T1
theorem median_shell_lower_bound {X : Type*} [Fintype X] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [DiscreteMeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [BoundedSpace X] (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] {Λ h N : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (_hN : 1 ≤ N)
    (hCD : RoughLambdaCD M Λ h N) {x₀ : X} (hx₀_supp : x₀ ∈ M.support)
    (hx₀_lt : (M.reference {x₀}).toReal < 1 / 2) :
    let m := M.reference
    let R := medianRadius m x₀
    let N' := medianShellN N
    let t₀ := medianShellT0 Λ N
    let γ := medianShellGamma N
    0 < R ∧
      t₀ * (1 / 2 : ℝ) ^ (1 / N') ≤
        (m (Metric.closedBall x₀ (R / 2))).toReal ^ (1 / N') +
          (4 : ℝ) ^ (1 - 1 / N') * (t₀ * Λ + h / R) ^ γ ∧
      (h ≤ t₀ * Λ * R →
        medianShellCStar Λ N ≤ (m (Metric.closedBall x₀ (R / 2))).toReal) := by
  dsimp only
  set m := M.reference
  have : DiscreteTopology X := Finite.instDiscreteTopology
  obtain ⟨hR_pos, hR_ge, _⟩ := medianRadius_pos_and_spec m hx₀_lt
  set R := medianRadius m x₀
  set N' := medianShellN N
  set t₀ := medianShellT0 Λ N
  set γ := medianShellGamma N
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hN'4 : 4 ≤ N' := four_le_medianShellN N
  have hN'1 : 1 < N' := by linarith
  have hN'0 : 0 < N' := by linarith
  have hN_le_N' : N ≤ N' := le_medianShellN N
  have ht₀_pos : 0 < t₀ := medianShellT0_pos hΛ0 N
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := medianShellT0_mem_Icc hΛ N
  -- Atom positivity at `x₀ ∈ M.support` gives `δ_{x₀} ≪ m`:
  have hx₀_pos : 0 < m {x₀} :=
    (M.mem_support_iff x₀).mp hx₀_supp {x₀} ((isOpen_discrete {x₀}).mem_nhds rfl)
  let μ₀ : TauCeti.WassersteinSpace 2 X := diracWasserstein x₀
  have hac₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [coe_diracWasserstein]
    intro S hSm
    by_cases hxS : x₀ ∈ S
    · have hle : m {x₀} ≤ m S := measure_mono (Set.singleton_subset_iff.mpr hxS)
      exact ((hx₀_pos.trans_le hle).ne' hSm).elim
    · simp [Measure.dirac_apply' x₀ (DiscreteMeasurableSpace.forall_measurableSet S), hxS]
  -- Conditional law `ν₁ := m[|B(x₀, R)]`:
  set B₁ := Metric.closedBall x₀ R
  have hB₁_meas : MeasurableSet B₁ := DiscreteMeasurableSpace.forall_measurableSet B₁
  have hmB₁_pos : 0 < (m B₁).toReal := by linarith
  have hmB₁_ne0 : m B₁ ≠ 0 := fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at hmB₁_pos; linarith
  have hmB₁_fin : m B₁ ≠ ∞ := measure_ne_top m B₁
  let ν₁ : Measure X := m[|B₁]
  have : IsProbabilityMeasure ν₁ := cond_isProbabilityMeasure hmB₁_ne0
  obtain ⟨μ₁, hμ₁⟩ := exists_wassersteinSpace_coe_eq ν₁ BoundedSpace.bounded_univ
    (.of_forall mem_univ)
  have hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hμ₁]; exact cond_absolutelyContinuous
  have hb₀ : Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  have hb₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  -- Apply `RoughLambdaCD` at `t₀`:
  obtain ⟨η, hacη, _, hrough, hS_all⟩ := hCD hac₀ hac₁ hb₀ hb₁ t₀ ht₀_Icc
  -- 1. Bound `dist μ₀ μ₁ ≤ R`:
  have hW_le : dist μ₀ μ₁ ≤ R := by
    have hsq := dist_sq_diracWasserstein_eq_sum x₀ μ₁
    rw [hμ₁] at hsq
    have hterm : ∀ y : X, (ν₁ {y}).toReal * dist x₀ y ^ 2 ≤ (ν₁ {y}).toReal * R ^ 2 := fun y ↦ by
      by_cases hy : y ∈ B₁
      · have hd : dist x₀ y ≤ R := by rw [dist_comm]; exact Metric.mem_closedBall.mp hy
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd 2) ENNReal.toReal_nonneg
      · have h0 : ν₁ {y} = 0 := by
          rw [ProbabilityTheory.cond_apply hB₁_meas]
          have hinter : B₁ ∩ ({y} : Set X) = ∅ := by
            ext z; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
            rintro ⟨hzB, rfl⟩; exact hy hzB
          rw [hinter, measure_empty, mul_zero]
        simp [h0]
    have hsum_one : ∑ y : X, (ν₁ {y}).toReal = 1 := by
      have huniv : (Set.univ : Set X) = ⋃ y ∈ (Finset.univ : Finset X), ({y} : Set X) := by
        ext z; simp
      have h1 : (ν₁ Set.univ).toReal = 1 := by rw [measure_univ, ENNReal.toReal_one]
      rw [← h1, huniv, measure_biUnion_finset
        (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun a _ ↦ measurableSet_singleton a),
        ENNReal.toReal_sum (fun y _ ↦ measure_ne_top ν₁ {y})]
    have hsq_le : dist μ₀ μ₁ ^ 2 ≤ R ^ 2 := by
      calc dist μ₀ μ₁ ^ 2
          = ∑ y : X, (ν₁ {y}).toReal * dist x₀ y ^ 2 := hsq
        _ ≤ ∑ y : X, (ν₁ {y}).toReal * R ^ 2 := Finset.sum_le_sum fun y _ ↦ hterm y
        _ = (∑ y : X, (ν₁ {y}).toReal) * R ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = R ^ 2 := by rw [hsum_one, one_mul]
    exact (sq_le_sq₀ dist_nonneg hR_pos.le).mp hsq_le
  -- 2. Bound `dist μ₀ η ≤ t₀ * Λ * R + h` and apply Markov on `B_{1/2}ᶜ`:
  set B_half := Metric.closedBall x₀ (R / 2)
  have hB_half_meas : MeasurableSet B_half := DiscreteMeasurableSpace.forall_measurableSet B_half
  have hd_η : dist μ₀ η ≤ t₀ * Λ * R + h := by
    have h1 := hrough.1
    have h2 : t₀ * Λ * dist μ₀ μ₁ ≤ t₀ * Λ * R :=
      mul_le_mul_of_nonneg_left hW_le (mul_nonneg ht₀_pos.le hΛ0.le)
    linarith
  set ηm := ((η : ProbabilityMeasure X) : Measure X)
  have hmarkov : (ηm B_halfᶜ).toReal ≤ 4 * (t₀ * Λ + h / R) ^ 2 := by
    have hsq := dist_sq_diracWasserstein_eq_sum x₀ η
    have hcompl_eq : (ηm B_halfᶜ).toReal =
        ∑ y ∈ Finset.univ.filter (· ∈ B_halfᶜ), (ηm {y}).toReal := by
      have hset : B_halfᶜ = ⋃ y ∈ Finset.univ.filter (· ∈ B_halfᶜ), ({y} : Set X) := by
        ext z; simp
      conv_lhs =>
        rw [hset, measure_biUnion_finset
          (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
          (fun a _ ↦ measurableSet_singleton a),
          ENNReal.toReal_sum (fun y _ ↦ measure_ne_top ηm {y})]
    have hsum_ge : (ηm B_halfᶜ).toReal * (R / 2) ^ 2 ≤ dist μ₀ η ^ 2 := by
      rw [hsq, hcompl_eq, Finset.sum_mul]
      calc ∑ y ∈ Finset.univ.filter (· ∈ B_halfᶜ), (ηm {y}).toReal * (R / 2) ^ 2
          ≤ ∑ y ∈ Finset.univ.filter (· ∈ B_halfᶜ), (ηm {y}).toReal * dist x₀ y ^ 2 := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            have hnot : y ∉ B_half := (Finset.mem_filter.mp hy).2
            rw [Metric.mem_closedBall, dist_comm, not_le] at hnot
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnot.le 2)
              ENNReal.toReal_nonneg
        _ ≤ ∑ y : X, (ηm {y}).toReal * dist x₀ y ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun y ↦
              mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hsq_ub : dist μ₀ η ^ 2 ≤ (t₀ * Λ * R + h) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hd_η 2
    have hprod_le : (ηm B_halfᶜ).toReal * (R / 2) ^ 2 ≤ (t₀ * Λ * R + h) ^ 2 :=
      hsum_ge.trans hsq_ub
    have hr2_pos : 0 < (R / 2) ^ 2 := by positivity
    have h1 : (t₀ * Λ * R + h) ^ 2 = 4 * (t₀ * Λ + h / R) ^ 2 * (R / 2) ^ 2 := by
      field_simp [hR_pos.ne']
      ring
    nlinarith [hprod_le, h1, hr2_pos]
  -- 3. Entropy bounds `S_{N'}(μ₀) ≤ 0`, `S_{N'}(μ₁) ≤ -(1/2)^{1/N'}`:
  have : (((μ₀ : ProbabilityMeasure X) : Measure X)).HaveLebesgueDecomposition m :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite _ m
  have : ηm.HaveLebesgueDecomposition m :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite _ m
  have hS₀_nonpos : TauCeti.renyiEntropy N' m ((μ₀ : ProbabilityMeasure X) : Measure X) ≤ 0 := by
    rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₀, ← neg_zero,
      EReal.neg_le_neg_iff]
    exact EReal.coe_ennreal_nonneg _
  have hS₁_le : TauCeti.renyiEntropy N' m ((μ₁ : ProbabilityMeasure X) : Measure X) ≤
      -((ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 / N')) : ℝ≥0∞) : EReal) := by
    rw [hμ₁]
    have hwd : m[|B₁] = m.withDensity (B₁.indicator fun _ ↦ (m B₁)⁻¹) := by
      ext s hs
      rw [ProbabilityTheory.cond_apply hB₁_meas, withDensity_apply _ hs,
        lintegral_indicator_const hB₁_meas, Measure.restrict_apply hB₁_meas]
    change TauCeti.renyiEntropy N' m (m[|B₁]) ≤ _
    rw [hwd, TauCeti.renyiEntropy_withDensity ((measurable_const.indicator hB₁_meas).aemeasurable)
      (Or.inl hN'0), EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    have hfn : (fun x : X ↦ B₁.indicator (fun _ ↦ (m B₁)⁻¹) x *
        B₁.indicator (fun _ ↦ (m B₁)⁻¹) x ^ (-N'⁻¹)) =
        B₁.indicator (fun _ ↦ (m B₁)⁻¹ * (m B₁)⁻¹ ^ (-N'⁻¹)) := by
      funext x
      by_cases hx : x ∈ B₁ <;> simp [hx]
    rw [hfn, lintegral_indicator_const hB₁_meas]
    have hprod_eq : (m B₁)⁻¹ * (m B₁)⁻¹ ^ (-N'⁻¹) * m B₁ = (m B₁) ^ (N'⁻¹) := by
      rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_neg, mul_comm ((m B₁)⁻¹),
        mul_assoc, ENNReal.inv_mul_cancel hmB₁_ne0 hmB₁_fin, mul_one]
    rw [hprod_eq, ← ENNReal.ofReal_toReal hmB₁_fin,
      ENNReal.ofReal_rpow_of_pos hmB₁_pos, ← one_div N']
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by norm_num) hR_ge (by positivity))
  -- 4. Combine with `hS_all N' hN_le_N'` and Hölder split on `B_half`:
  have hS_η := hS_all N' hN_le_N'
  have h1mt_nn : (0 : EReal) ≤ ((1 - t₀ : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (sub_nonneg.mpr ht₀_Icc.2)
  have ht_nn : (0 : EReal) ≤ ((t₀ : ℝ) : EReal) := EReal.coe_nonneg.mpr ht₀_pos.le
  have hrhs_le : ((1 - t₀ : ℝ) : EReal) *
        TauCeti.renyiEntropy N' m ((μ₀ : ProbabilityMeasure X) : Measure X) +
      ((t₀ : ℝ) : EReal) *
        TauCeti.renyiEntropy N' m ((μ₁ : ProbabilityMeasure X) : Measure X) ≤
      -((ENNReal.ofReal (t₀ * (1 / 2 : ℝ) ^ (1 / N')) : ℝ≥0∞) : EReal) := by
    have hterm0 : ((1 - t₀ : ℝ) : EReal) *
        TauCeti.renyiEntropy N' m ((μ₀ : ProbabilityMeasure X) : Measure X) ≤ 0 := by
      calc ((1 - t₀ : ℝ) : EReal) *
            TauCeti.renyiEntropy N' m ((μ₀ : ProbabilityMeasure X) : Measure X)
          ≤ ((1 - t₀ : ℝ) : EReal) * 0 := mul_le_mul_of_nonneg_left hS₀_nonpos h1mt_nn
        _ = 0 := mul_zero _
    have hterm1 : ((t₀ : ℝ) : EReal) *
        TauCeti.renyiEntropy N' m ((μ₁ : ProbabilityMeasure X) : Measure X) ≤
        -((ENNReal.ofReal (t₀ * (1 / 2 : ℝ) ^ (1 / N')) : ℝ≥0∞) : EReal) := by
      calc ((t₀ : ℝ) : EReal) *
            TauCeti.renyiEntropy N' m ((μ₁ : ProbabilityMeasure X) : Measure X)
          ≤ ((t₀ : ℝ) : EReal) *
              (-((ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 / N')) : ℝ≥0∞) : EReal)) :=
            mul_le_mul_of_nonneg_left hS₁_le ht_nn
        _ = -((ENNReal.ofReal (t₀ * (1 / 2 : ℝ) ^ (1 / N')) : ℝ≥0∞) : EReal) := by
            have hcoe_t : ((t₀ : ℝ) : EReal) = ((ENNReal.ofReal t₀ : ℝ≥0∞) : EReal) := by
              rw [EReal.coe_ennreal_ofReal, max_eq_left ht₀_pos.le]
            rw [mul_neg, hcoe_t, ← EReal.coe_ennreal_mul,
              ENNReal.ofReal_mul ht₀_pos.le]
    calc ((1 - t₀ : ℝ) : EReal) *
            TauCeti.renyiEntropy N' m ((μ₀ : ProbabilityMeasure X) : Measure X) +
          ((t₀ : ℝ) : EReal) *
            TauCeti.renyiEntropy N' m ((μ₁ : ProbabilityMeasure X) : Measure X)
        ≤ 0 + -((ENNReal.ofReal (t₀ * (1 / 2 : ℝ) ^ (1 / N')) : ℝ≥0∞) : EReal) :=
          add_le_add hterm0 hterm1
      _ = -((ENNReal.ofReal (t₀ * (1 / 2 : ℝ) ^ (1 / N')) : ℝ≥0∞) : EReal) := zero_add _
  have hrenyi_le := hS_η.trans hrhs_le
  rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow hN'1, EReal.neg_le_neg_iff,
    EReal.coe_ennreal_le_coe_ennreal_iff] at hrenyi_le
  have hsplit := lintegral_rnDeriv_rpow_le_split m ηm hN'1 hB_half_meas
  have hq_nn : 0 ≤ 1 - N'⁻¹ := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'1)).le
  have hη_B : ηm B_half ^ (1 - N'⁻¹) ≤ 1 := ENNReal.rpow_le_one prob_le_one hq_nn
  have hm_Bc : m B_halfᶜ ^ N'⁻¹ ≤ 1 := ENNReal.rpow_le_one prob_le_one (inv_nonneg.mpr hN'0.le)
  have hη_Bc : ηm B_halfᶜ ^ (1 - N'⁻¹) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (1 - 1 / N') * (t₀ * Λ + h / R) ^ γ) := by
    have hm_enn : ηm B_halfᶜ ≤ ENNReal.ofReal (4 * (t₀ * Λ + h / R) ^ 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ηm B_halfᶜ)]
      exact ENNReal.ofReal_le_ofReal hmarkov
    have hbase_nn : 0 ≤ t₀ * Λ + h / R :=
      add_nonneg (mul_nonneg ht₀_pos.le hΛ0.le) (div_nonneg hh hR_pos.le)
    calc ηm B_halfᶜ ^ (1 - N'⁻¹)
        ≤ ENNReal.ofReal (4 * (t₀ * Λ + h / R) ^ 2) ^ (1 - N'⁻¹) :=
          ENNReal.rpow_le_rpow hm_enn hq_nn
      _ = ENNReal.ofReal ((4 * (t₀ * Λ + h / R) ^ 2) ^ (1 - N'⁻¹)) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_nn]
      _ = ENNReal.ofReal ((4 : ℝ) ^ (1 - 1 / N') * (t₀ * Λ + h / R) ^ γ) := by
          congr 1
          rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul hbase_nn, Nat.cast_ofNat, ← one_div N']
          rfl
  have hm_B_eq : m B_half ^ N'⁻¹ = ENNReal.ofReal ((m B_half).toReal ^ (1 / N')) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top m B_half)]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hN'0.le)]
    congr 2
    rw [one_div]
  have hcomb_enn : ENNReal.ofReal (t₀ * (1 / 2 : ℝ) ^ (1 / N')) ≤
      ENNReal.ofReal ((m B_half).toReal ^ (1 / N') +
        (4 : ℝ) ^ (1 - 1 / N') * (t₀ * Λ + h / R) ^ γ) := by
    have h1 := hrenyi_le.trans hsplit
    have h2 : m B_half ^ N'⁻¹ * ηm B_half ^ (1 - N'⁻¹) +
        m B_halfᶜ ^ N'⁻¹ * ηm B_halfᶜ ^ (1 - N'⁻¹) ≤
        m B_half ^ N'⁻¹ * 1 + 1 *
          ENNReal.ofReal ((4 : ℝ) ^ (1 - 1 / N') * (t₀ * Λ + h / R) ^ γ) := by
      gcongr
    have hbase_nn : 0 ≤ t₀ * Λ + h / R :=
      add_nonneg (mul_nonneg ht₀_pos.le hΛ0.le) (div_nonneg hh hR_pos.le)
    refine h1.trans (h2.trans_eq ?_)
    rw [mul_one, one_mul, hm_B_eq, ← ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hbase_nn _))]
  have hmain_ineq : t₀ * (1 / 2 : ℝ) ^ (1 / N') ≤
      (m B_half).toReal ^ (1 / N') + (4 : ℝ) ^ (1 - 1 / N') * (t₀ * Λ + h / R) ^ γ := by
    have hbase_nn : 0 ≤ t₀ * Λ + h / R :=
      add_nonneg (mul_nonneg ht₀_pos.le hΛ0.le) (div_nonneg hh hR_pos.le)
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hbase_nn _)))).mp
      hcomb_enn
  refine ⟨hR_pos, hmain_ineq, fun hh_le ↦ ?_⟩
  -- Deduce `medianShellCStar Λ N ≤ (m B_half).toReal` when `h ≤ t₀ * Λ * R`:
  have hdiv_le : h / R ≤ t₀ * Λ := (div_le_iff₀ hR_pos).mpr hh_le
  have hsum_le : t₀ * Λ + h / R ≤ 2 * t₀ * Λ := by linarith
  have hγ_nn : 0 ≤ γ := le_trans (by norm_num) (medianShellGamma_ge_three_halves N)
  have herr_le : (4 : ℝ) ^ (1 - 1 / N') * (t₀ * Λ + h / R) ^ γ ≤
      (1 / 2 : ℝ) * t₀ * (1 / 2 : ℝ) ^ (1 / N') := by
    have h4_eq : (4 : ℝ) ^ (1 - 1 / N') = (2 : ℝ) ^ γ := by
      have h42 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h42, ← Real.rpow_mul two_pos.le]
      rfl
    have hbase_nn : 0 ≤ t₀ * Λ + h / R :=
      add_nonneg (mul_nonneg ht₀_pos.le hΛ0.le) (div_nonneg hh hR_pos.le)
    calc (4 : ℝ) ^ (1 - 1 / N') * (t₀ * Λ + h / R) ^ γ
        ≤ (2 : ℝ) ^ γ * (2 * t₀ * Λ) ^ γ := by
          rw [h4_eq]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbase_nn hsum_le hγ_nn)
            (Real.rpow_nonneg two_pos.le _)
      _ = (4 * t₀ * Λ) ^ γ := by
          rw [← Real.mul_rpow two_pos.le (by positivity)]
          congr 1
          ring
      _ = (1 / 2 : ℝ) * t₀ * (1 / 2 : ℝ) ^ (1 / N') := medianShell_error_budget_eq hΛ0 N
  have hpow_ge : (t₀ / 2) * (1 / 2 : ℝ) ^ (1 / N') ≤ (m B_half).toReal ^ (1 / N') := by
    linarith [hmain_ineq, herr_le]
  have hlhs_nn : 0 ≤ (t₀ / 2) * (1 / 2 : ℝ) ^ (1 / N') :=
    mul_nonneg (div_nonneg ht₀_pos.le zero_le_two) (Real.rpow_nonneg (by norm_num) _)
  have hrpow := Real.rpow_le_rpow hlhs_nn hpow_ge hN'0.le
  rw [Real.mul_rpow (div_nonneg ht₀_pos.le zero_le_two) (Real.rpow_nonneg (by norm_num) _),
    ← Real.rpow_mul (by norm_num), one_div_mul_cancel hN'0.ne', Real.rpow_one,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hN'0.ne', Real.rpow_one] at hrpow
  unfold medianShellCStar
  linarith

end Part1MedianShell

/-! ### 4. Part (2): Skewed Two-Point Sharpness (V7 L2118–2119 & Quarter-Diameter Contrast) -/

/-- **Proposition 26 Part (2) (`asymTwoPoint_median_shell_sharpness`, V7 L2118–2119 & `#124`)**:
for `0 < D`, `1 ≤ Λ`, `1 ≤ N`, and `0 < ε < medianShellCStar Λ N`, the skewed two-point space
`asymTwoPointMMS D ε` has `medianRadius = D` at `twoPt₀ D`, half-median ball mass `ε`, and:
1. fails `RoughLambdaCD (asymTwoPointMMS D ε) Λ h N` for every `0 ≤ h ≤ medianShellT0 Λ N * Λ * D`;
2. at `Λ = 1, h = D / 4` (`0 < ε < medianShellCStar 1 N`), satisfies BOTH
   `RoughLambdaCD (asymTwoPointMMS D ε) 1 (D / 4) N` and `RoughCD (asymTwoPointMMS D ε) (D / 4) 0 N`
   despite `(m (closedBall (twoPt₀ D) (D / 2))).toReal = ε < medianShellCStar 1 N`. -/
-- tier: T1
theorem asymTwoPoint_median_shell_sharpness {D : ℝ} (hD : 0 < D) :
    -- (a) Sub-median failure for general `1 ≤ Λ`, `1 ≤ N`, `0 ≤ h ≤ t₀ * Λ * D`
    (∀ {Λ N h ε : ℝ}, 1 ≤ Λ → 1 ≤ N → 0 ≤ h → h ≤ medianShellT0 Λ N * Λ * D →
      0 < ε → ε < medianShellCStar Λ N →
      medianRadius (asymTwoPointMMS D ε).reference (twoPt₀ D) = D ∧
      ((asymTwoPointMMS D ε).reference (Metric.closedBall (twoPt₀ D) (D / 2))).toReal = ε ∧
      ¬ RoughLambdaCD (asymTwoPointMMS D ε) Λ h N) ∧
    -- (b) Sharpness at `Λ = 1, h = D / 4`: `RoughLambdaCD` & `RoughCD` hold while ball mass = `ε`
    (∀ {N ε : ℝ}, 1 ≤ N → 0 < ε → ε < medianShellCStar 1 N →
      RoughLambdaCD (asymTwoPointMMS D ε) 1 (D / 4) N ∧
      RoughCD (asymTwoPointMMS D ε) (D / 4) 0 N ∧
      medianRadius (asymTwoPointMMS D ε).reference (twoPt₀ D) = D ∧
      ((asymTwoPointMMS D ε).reference (Metric.closedBall (twoPt₀ D) (D / 2))).toReal = ε) := by
  have hgeom : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      ((asymTwoPointMMS D ε).reference {twoPt₀ D}).toReal = ε ∧
      medianRadius (asymTwoPointMMS D ε).reference (twoPt₀ D) = D ∧
      ((asymTwoPointMMS D ε).reference (Metric.closedBall (twoPt₀ D) (D / 2))).toReal = ε := by
    intro ε hε0 hε_half
    have hε_Ioo : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
    have href : (asymTwoPointMMS D ε).reference = asymTwoPointMeasure D ε :=
      TauCeti.MetricMeasureSpace.reference_ofFinite _
    have hmass0 : ((asymTwoPointMMS D ε).reference {twoPt₀ D}).toReal = ε := by
      rw [href, asymTwoPointMeasure_apply_twoPt₀, ite_eq_left hε_Ioo,
        ENNReal.toReal_ofReal hε0.le]
    have hball_lt : ∀ {r : ℝ}, 0 ≤ r → r < D →
        Metric.closedBall (twoPt₀ D) r = {twoPt₀ D} := by
      intro r hr0 hrD
      apply Subset.antisymm
      · intro y hy
        rcases twoPointSpace_dichotomy y with rfl | rfl
        · exact Set.mem_singleton _
        · exfalso
          have hd := Metric.mem_closedBall.mp hy
          rw [dist_twoPt₁_twoPt₀ hD] at hd
          linarith
      · rw [Set.singleton_subset_iff]
        exact Metric.mem_closedBall_self hr0
    have hball_D : Metric.closedBall (twoPt₀ D) D = Set.univ := by
      refine Set.eq_univ_of_forall fun y ↦ ?_
      rcases twoPointSpace_dichotomy y with rfl | rfl
      · exact Metric.mem_closedBall_self hD.le
      · rw [Metric.mem_closedBall, dist_twoPt₁_twoPt₀ hD]
    have hR_eq : medianRadius (asymTwoPointMMS D ε).reference (twoPt₀ D) = D := by
      have : IsProbabilityMeasure (asymTwoPointMMS D ε).reference := by
        rw [href]; infer_instance
      obtain ⟨hR_pos, hR_ge, hR_below⟩ := medianRadius_pos_and_spec
        (asymTwoPointMMS D ε).reference (by rw [hmass0]; exact hε_half)
      apply le_antisymm
      · refine csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ ⟨hD, ?_⟩
        rw [hball_D, measure_univ, ENNReal.toReal_one]
        norm_num
      · by_contra hlt
        push Not at hlt
        rw [hball_lt hR_pos.le hlt, hmass0] at hR_ge
        linarith
    have hhalf_ball : Metric.closedBall (twoPt₀ D) (D / 2) = {twoPt₀ D} :=
      hball_lt (by positivity) (by linarith)
    exact ⟨hmass0, hR_eq, by rw [hhalf_ball, hmass0]⟩
  refine ⟨?_, ?_⟩
  · intro Λ N h ε hΛ hN hh0 hh_le hε0 hε_lt
    have hε_half : ε < 1 / 2 := hε_lt.trans (medianShellCStar_lt_half hΛ N)
    obtain ⟨hmass0, hR_eq, hhalf_eq⟩ := hgeom hε0 hε_half
    refine ⟨hR_eq, hhalf_eq, fun hCD ↦ ?_⟩
    have : IsProbabilityMeasure (asymTwoPointMMS D ε).reference := by
      rw [asymTwoPointMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
      infer_instance
    have hx₀_supp : twoPt₀ D ∈ (asymTwoPointMMS D ε).support := by
      rw [support_asymTwoPointMMS_eq_univ]; exact mem_univ _
    obtain ⟨_, _, hlow⟩ := median_shell_lower_bound (asymTwoPointMMS D ε) hΛ hh0 hN hCD
      hx₀_supp (by rw [hmass0]; exact hε_half)
    rw [hR_eq, hhalf_eq] at hlow
    linarith [hlow hh_le]
  · intro N ε hN hε0 hε_lt
    have hε_half : ε < 1 / 2 := hε_lt.trans (medianShellCStar_lt_half le_rfl N)
    obtain ⟨_, hR_eq, hhalf_eq⟩ := hgeom hε0 hε_half
    have hbdd : Bornology.IsBounded (asymTwoPointMMS D ε).support :=
      BoundedSpace.bounded_univ.subset (subset_univ _)
    have hdiam : Metric.diam (asymTwoPointMMS D ε).support = D :=
      diam_support_asymTwoPointMMS hD ε
    have hcal := thm_sharp_vacuity_calibration (asymTwoPointMMS D ε) hbdd
      (by rw [hdiam]; exact hD)
    have hLCD : RoughLambdaCD (asymTwoPointMMS D ε) 1 (D / 4) N :=
      hcal.2.1.1 le_rfl hN (by rw [hdiam]; linarith)
    have hCD0 : RoughCD (asymTwoPointMMS D ε) (D / 4) 0 N :=
      (hcal.2.1.2.1 hN (by rw [hdiam])).1
    exact ⟨hLCD, hCD0, hR_eq, hhalf_eq⟩

/-! ### 5. Part (3): Vertex-Expander Decay & Asymptotic Exclusion (V7 L2120–2129, `ALERT-7`) -/

/-- Exterior vertex boundary $\{u \in V \setminus S : \exists s \in S,\ G.\mathrm{Adj}\,s\,u\}$
(V7 L2121). -/
def graphVertexBoundary {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset V :=
  (Finset.univ \ S).filter fun u ↦ ∃ s ∈ S, G.Adj s u

/-- Closed $1$-neighborhood $N_1(S) := S \cup \partial_V S$ (V7 L2146). -/
def graphClosedNeighborhood {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Finset V :=
  S ∪ graphVertexBoundary G S

/-- Combinatorial closed ball $B_G(x_0, j) := \{u \in V : G.\mathrm{dist}\,x_0\,u \le j\}$. -/
def graphCombBall {V : Type*} [Fintype V] (G : SimpleGraph V) (x₀ : V) (j : ℕ) : Finset V :=
  Finset.univ.filter fun u ↦ G.dist x₀ u ≤ j

/-- A finite simple graph `G` is a `φ₀`-vertex expander if every `S ⊆ V` with `|S| ≤ |V| / 2`
satisfies `φ₀ * |S| ≤ |graphVertexBoundary G S|` (V7 L2121). -/
def IsVertexExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (φ₀ : ℝ) : Prop :=
  ∀ S : Finset V, (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
    φ₀ * (S.card : ℝ) ≤ ((graphVertexBoundary G S).card : ℝ)

/-- Discrete mass ratio $\rho_{\mathrm{vol}}(m) := \max_v m(\{v\}) / \min_v m(\{v\})$ on a finite
type `V` (defaulting to `1` when `V` is empty; V7 L1696 & L2127). -/
def discreteMassRatio {V : Type*} [Fintype V] [MeasurableSpace V] (m : Measure V) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    ((Finset.univ : Finset V).sup' h fun v ↦ (m {v}).toReal) /
      ((Finset.univ : Finset V).inf' h fun v ↦ (m {v}).toReal)
  else 1

/-- Uniform probability measure $m_{\mathrm{unif}} := |V|^{-1} \sum_{v \in V} \delta_v$ on a finite
type `V`. -/
def uniformFiniteMeasure (V : Type*) [Fintype V] [MeasurableSpace V] : Measure V :=
  ∑ v : V, ((Fintype.card V : ℝ≥0∞)⁻¹) • Measure.dirac v

/-- Type wrapper equipping any `SimpleGraph V` with its shortest-path metric when `G.Connected`
(and discrete `{0, 1}` metric fallback otherwise, avoiding proof-carrying typeclass binders). -/
def GraphPathVertex {V : Type*} (_G : SimpleGraph V) : Type _ := V

namespace GraphPathVertex

variable {V : Type*} {G : SimpleGraph V}

/-- Convert from `V` to `GraphPathVertex G`. -/
def ofVert (v : V) : GraphPathVertex G := v

/-- Convert from `GraphPathVertex G` to `V`. -/
def toVert (v : GraphPathVertex G) : V := v

instance instFintype [Fintype V] : Fintype (GraphPathVertex G) :=
  ‹Fintype V›

instance instNonempty [Nonempty V] : Nonempty (GraphPathVertex G) :=
  ‹Nonempty V›

instance instMetricSpace : MetricSpace (GraphPathVertex G) where
  dist u v :=
    if G.Connected then (G.dist (toVert u) (toVert v) : ℝ) else if u = v then 0 else 1
  dist_self u := by
    by_cases hc : G.Connected <;> simp [hc]
  dist_comm u v := by
    split_ifs with hc h1 h2 h2
    · rw [SimpleGraph.dist_comm]
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  dist_triangle u v w := by
    by_cases hc : G.Connected
    · simp only [hc, ↓reduceIte]
      exact_mod_cast hc.dist_triangle
    · simp only [hc, ↓reduceIte]
      split_ifs <;> first | (norm_num; done) | simp_all
  eq_of_dist_eq_zero {u v} h0 := by
    split_ifs at h0 with hc huv
    · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist (toVert u) (toVert v)
      have hlen : p.length = 0 := hp.trans (Nat.cast_eq_zero.mp h0)
      cases p with
      | nil => rfl
      | cons _ _ => simp at hlen
    · exact huv
    · norm_num at h0

theorem dist_eq_of_connected (hconn : G.Connected) (u v : GraphPathVertex G) :
    dist u v = (G.dist (toVert u) (toVert v) : ℝ) := by
  change (if G.Connected then (G.dist (toVert u) (toVert v) : ℝ) else _) = _
  exact ite_eq_left hconn

instance instDiscreteTopology [Fintype V] : DiscreteTopology (GraphPathVertex G) :=
  Finite.instDiscreteTopology

instance instMeasurableSpace [Fintype V] : MeasurableSpace (GraphPathVertex G) :=
  borel (GraphPathVertex G)

instance instBorelSpace [Fintype V] : BorelSpace (GraphPathVertex G) :=
  ⟨rfl⟩

instance instDiscreteMeasurableSpace [Fintype V] : DiscreteMeasurableSpace (GraphPathVertex G) :=
  inferInstance

instance instCompactSpace [Fintype V] : CompactSpace (GraphPathVertex G) :=
  ⟨(Set.toFinite (Set.univ : Set (GraphPathVertex G))).isCompact⟩

instance instCompleteSpace [Fintype V] : CompleteSpace (GraphPathVertex G) :=
  completeSpace_of_isComplete_univ isCompact_univ.isComplete

instance instSecondCountableTopology [Fintype V] : SecondCountableTopology (GraphPathVertex G) :=
  letI : TopologicalSpace.SeparableSpace (GraphPathVertex G) :=
    ⟨⟨Set.univ, Set.to_countable Set.univ, dense_univ⟩⟩
  UniformSpace.secondCountable_of_separable (GraphPathVertex G)

instance instBoundedSpace [Fintype V] : BoundedSpace (GraphPathVertex G) :=
  ⟨isCompact_univ.isBounded⟩

end GraphPathVertex

section ExpanderHelpers

variable {V : Type*} [Fintype V]

-- tier: T1
theorem isProbabilityMeasure_uniformFiniteMeasure [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] :
    IsProbabilityMeasure (uniformFiniteMeasure V) := by
  refine ⟨?_⟩
  rw [uniformFiniteMeasure, VoronoiDiscretization.measure_finset_sum_apply]
  have hterm : ∀ v : V,
      (((Fintype.card V : ℝ≥0∞)⁻¹) • Measure.dirac v) Set.univ = (Fintype.card V : ℝ≥0∞)⁻¹ :=
    fun v ↦ by simp [Measure.dirac_apply' v MeasurableSet.univ]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne0 : (Fintype.card V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact ENNReal.mul_inv_cancel hne0 (ENNReal.natCast_ne_top _)

-- tier: T1
theorem uniformFiniteMeasure_apply [MeasurableSpace V] [DiscreteMeasurableSpace V] (S : Finset V) :
    (uniformFiniteMeasure V (S : Set V)).toReal = (S.card : ℝ) / (Fintype.card V : ℝ) := by
  classical
  rw [uniformFiniteMeasure, VoronoiDiscretization.measure_finset_sum_apply]
  have hterm : ∀ v : V,
      (((Fintype.card V : ℝ≥0∞)⁻¹) • Measure.dirac v) (S : Set V) =
        if v ∈ S then (Fintype.card V : ℝ≥0∞)⁻¹ else 0 := fun v ↦ by
    rw [smul_apply, Measure.dirac_apply' v (DiscreteMeasurableSpace.forall_measurableSet _)]
    by_cases hv : v ∈ S <;> simp [hv]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rcases eq_or_ne (Fintype.card V) 0 with h0 | hne0
  · have hS0 : S.card = 0 := Nat.eq_zero_of_le_zero ((Finset.card_le_univ S).trans_eq h0)
    simp [h0, hS0]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv]

-- tier: T1
theorem discreteMassRatio_bounds [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (m : Measure V) [IsProbabilityMeasure m] (hm_pos : ∀ v : V, 0 < m {v})
    {ρ₀ : ℝ} (hρ : discreteMassRatio m ≤ ρ₀) :
    1 ≤ discreteMassRatio m ∧ 1 ≤ ρ₀ ∧
      (∀ v : V, (m {v}).toReal ≤ ρ₀ / (Fintype.card V : ℝ)) ∧
      (∀ S : Finset V, (m (S : Set V)).toReal ≤ ρ₀ * (S.card : ℝ) / (Fintype.card V : ℝ)) := by
  classical
  set u_max := (Finset.univ : Finset V).sup' Finset.univ_nonempty (fun v ↦ (m {v}).toReal)
  set u_min := (Finset.univ : Finset V).inf' Finset.univ_nonempty (fun v ↦ (m {v}).toReal)
  have hu_min_pos : 0 < u_min := by
    rw [Finset.lt_inf'_iff]
    intro v _
    exact ENNReal.toReal_pos (hm_pos v).ne' (measure_ne_top m {v})
  have hmin_le_max : u_min ≤ u_max := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact (Finset.inf'_le (fun v ↦ (m {v}).toReal) (Finset.mem_univ v₀)).trans
      (Finset.le_sup' (fun v ↦ (m {v}).toReal) (Finset.mem_univ v₀))
  have hne_u : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  have hdmr : discreteMassRatio m = u_max / u_min := dite_eq_left hne_u
  have h1_le : 1 ≤ discreteMassRatio m := by
    rw [hdmr]
    exact (one_le_div hu_min_pos).mpr hmin_le_max
  have h1_ρ : 1 ≤ ρ₀ := h1_le.trans hρ
  have hsum_one : ∑ v : V, (m {v}).toReal = 1 := by
    have huniv : (Set.univ : Set V) = ⋃ v ∈ (Finset.univ : Finset V), ({v} : Set V) := by
      ext z; simp
    have h1 : (m Set.univ).toReal = 1 := by rw [measure_univ, ENNReal.toReal_one]
    rw [← h1, huniv, measure_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a _ ↦ measurableSet_singleton a),
      ENNReal.toReal_sum (fun v _ ↦ measure_ne_top m {v})]
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmin_ub : u_min ≤ 1 / (Fintype.card V : ℝ) := by
    have hle : (Fintype.card V : ℝ) * u_min ≤ 1 := by
      calc (Fintype.card V : ℝ) * u_min
          = ∑ _ : V, u_min := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ v : V, (m {v}).toReal :=
            Finset.sum_le_sum fun v _ ↦ Finset.inf'_le _ (Finset.mem_univ v)
        _ = 1 := hsum_one
    rwa [le_div_iff₀ hcard_pos, mul_comm]
  have hmax_le : u_max ≤ ρ₀ * u_min := by
    have hdiv : u_max / u_min ≤ ρ₀ := hdmr ▸ hρ
    exact (div_le_iff₀ hu_min_pos).mp hdiv
  have hv_ub : ∀ v : V, (m {v}).toReal ≤ ρ₀ / (Fintype.card V : ℝ) := fun v ↦ by
    calc (m {v}).toReal ≤ u_max := Finset.le_sup' (fun w ↦ (m {w}).toReal) (Finset.mem_univ v)
      _ ≤ ρ₀ * u_min := hmax_le
      _ ≤ ρ₀ * (1 / (Fintype.card V : ℝ)) := mul_le_mul_of_nonneg_left hmin_ub (by linarith)
      _ = ρ₀ / (Fintype.card V : ℝ) := mul_one_div ρ₀ _
  refine ⟨h1_le, h1_ρ, hv_ub, fun S ↦ ?_⟩
  have hS_eq : (m (S : Set V)).toReal = ∑ v ∈ S, (m {v}).toReal := by
    have hset : (S : Set V) = ⋃ v ∈ S, ({v} : Set V) := by ext z; simp
    rw [hset, measure_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a _ ↦ measurableSet_singleton a),
      ENNReal.toReal_sum (fun v _ ↦ measure_ne_top m {v})]
  rw [hS_eq]
  calc ∑ v ∈ S, (m {v}).toReal
      ≤ ∑ _ ∈ S, (ρ₀ / (Fintype.card V : ℝ)) := Finset.sum_le_sum fun v _ ↦ hv_ub v
    _ = (S.card : ℝ) * (ρ₀ / (Fintype.card V : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ρ₀ * (S.card : ℝ) / (Fintype.card V : ℝ) := by ring

-- tier: T1
theorem card_graphClosedNeighborhood_ge {G : SimpleGraph V} {φ₀ : ℝ}
    (hexp : IsVertexExpander G φ₀) {S : Finset V}
    (hS : (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2) :
    (1 + φ₀) * (S.card : ℝ) ≤ ((graphClosedNeighborhood G S).card : ℝ) := by
  classical
  have hdisj : Disjoint S (graphVertexBoundary G S) := by
    rw [Finset.disjoint_left]
    intro u huS huB
    unfold graphVertexBoundary at huB
    simp only [Finset.mem_filter, Finset.mem_sdiff] at huB
    exact huB.1.2 huS
  have hcard : (graphClosedNeighborhood G S).card = S.card + (graphVertexBoundary G S).card := by
    unfold graphClosedNeighborhood
    exact Finset.card_union_of_disjoint hdisj
  have hb := hexp S hS
  push_cast [hcard]
  linarith

-- tier: T1
theorem graphClosedNeighborhood_ball_eq {G : SimpleGraph V} (hconn : G.Connected)
    (x₀ : V) (j : ℕ) :
    graphClosedNeighborhood G (graphCombBall G x₀ j) = graphCombBall G x₀ (j + 1) := by
  classical
  ext u
  unfold graphClosedNeighborhood graphVertexBoundary graphCombBall
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro (hle | ⟨_, s, hs, hadj⟩)
    · omega
    · obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x₀ s
      have hd : G.dist x₀ u ≤ (w.append (.cons hadj .nil)).length := SimpleGraph.dist_le _
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, zero_add] at hd
      omega
  · intro hle
    by_cases hle_j : G.dist x₀ u ≤ j
    · exact Or.inl hle_j
    · right
      refine ⟨hle_j, ?_⟩
      have heq : G.dist x₀ u = j + 1 := by omega
      obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x₀ u
      have hw_rev : w.reverse.length = j + 1 := by rw [SimpleGraph.Walk.length_reverse, hw, heq]
      cases hwr : w.reverse with
      | nil =>
        rw [hwr] at hw_rev; simp at hw_rev
      | @cons _ s _ hadj_us p =>
        rw [hwr, SimpleGraph.Walk.length_cons] at hw_rev
        have hp_len : p.reverse.length = j := by rw [SimpleGraph.Walk.length_reverse]; omega
        have hs_dist : G.dist x₀ s ≤ j := hp_len ▸ SimpleGraph.dist_le p.reverse
        exact ⟨s, hs_dist, hadj_us.symm⟩

-- tier: T1
theorem graphClosedNeighborhood_compl_ball_subset {G : SimpleGraph V} (x₀ : V) (j : ℕ) :
    graphClosedNeighborhood G (Finset.univ \ graphCombBall G x₀ (j + 1)) ⊆
      Finset.univ \ graphCombBall G x₀ j := by
  intro u hu
  unfold graphClosedNeighborhood graphVertexBoundary at hu
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
    true_and] at hu ⊢
  rcases hu with hnot1 | ⟨_, w, hw_not1, hadj⟩
  · intro hle_j
    apply hnot1
    unfold graphCombBall at hle_j ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hle_j ⊢
    omega
  · intro hle_j
    apply hw_not1
    unfold graphCombBall at hle_j ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hle_j ⊢
    by_cases hreach : G.Reachable x₀ w
    · have hxu : G.Reachable x₀ u := hreach.trans ⟨.cons hadj .nil⟩
      obtain ⟨p, hp⟩ := hxu.exists_walk_length_eq_dist
      have hd : G.dist x₀ w ≤ (p.append (.cons hadj.symm .nil)).length := SimpleGraph.dist_le _
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, zero_add] at hd
      omega
    · have h0 : G.dist x₀ w = 0 := SimpleGraph.dist_eq_zero_of_not_reachable hreach
      omega

/-- **Proposition 26 Part (3), finite-graph median-shell bounds (V7 L2120–2127 & `ALERT-7`)**:
on any finite connected graph `G` with `3 ≤ |V|`, metric `dist u v = (G.dist u v : ℝ)`, and
`IsVertexExpander G φ₀` (`0 < φ₀`):
1. under `uniformFiniteMeasure V`, every `x₀ : V` with `R := medianRadius m_unif x₀` and
   `k₀ := Nat.ceil (R / 2)` satisfies
   `(m_unif (closedBall x₀ (R / 2))).toReal ≤
     min ((1 + φ₀) ^ (-(k₀ : ℤ))) ((1 / 2) * (1 + φ₀) ^ (1 - (k₀ : ℤ)))`;
2. under any probability measure `m` on `V` with `∀ v, 0 < m {v}`, `discreteMassRatio m ≤ ρ₀`, and
   `(m {x₀}).toReal < 1 / 2`, setting `R := medianRadius m x₀` and `k₀ := Nat.ceil (R / 2)`, one has
   `(m (closedBall x₀ (R / 2))).toReal ≤ ρ₀ ^ 2 * (1 + φ₀) ^ (1 - (k₀ : ℤ))`. -/
-- tier: T1
theorem vertex_expander_median_shell_bounds [MetricSpace V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : SimpleGraph V) (hconn : G.Connected)
    (hcard3 : 3 ≤ Fintype.card V)
    (hdist : ∀ u v : V, dist u v = (G.dist u v : ℝ))
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀) (hexp : IsVertexExpander G φ₀) :
    -- (a) Sharper uniform-measure bound (`ALERT-7`, V7 L2124–2125)
    (∀ x₀ : V,
      let m_u := uniformFiniteMeasure V
      let R := medianRadius m_u x₀
      let k₀ := Nat.ceil (R / 2)
      0 < R ∧ 1 ≤ k₀ ∧
      (m_u (Metric.closedBall x₀ (R / 2))).toReal ≤
        min ((1 + φ₀) ^ (-(k₀ : ℤ))) ((1 / 2 : ℝ) * (1 + φ₀) ^ (1 - (k₀ : ℤ)))) ∧
    -- (b) General bounded-`ρ_vol` measure bound (V7 L2127)
    (∀ (m : Measure V) [IsProbabilityMeasure m],
      (∀ v : V, 0 < m {v}) →
      ∀ {ρ₀ : ℝ}, discreteMassRatio m ≤ ρ₀ →
      ∀ {x₀ : V}, (m {x₀}).toReal < 1 / 2 →
      let R := medianRadius m x₀
      let k₀ := Nat.ceil (R / 2)
      0 < R ∧ 1 ≤ k₀ ∧
      (m (Metric.closedBall x₀ (R / 2))).toReal ≤ ρ₀ ^ 2 * (1 + φ₀) ^ (1 - (k₀ : ℤ))) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1φ_pos : 0 < 1 + φ₀ := by linarith
  have h1φ_ge1 : 1 ≤ 1 + φ₀ := by linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Relate `Metric.closedBall x₀ r` to `(graphCombBall G x₀ j : Set V)`:
  have hclosedBall_nat : ∀ (x₀ : V) (j : ℕ),
      Metric.closedBall x₀ (j : ℝ) = (graphCombBall G x₀ j : Set V) := fun x₀ j ↦ by
    ext u
    simp only [Metric.mem_closedBall, hdist u x₀, G.dist_comm,
      Finset.mem_coe, graphCombBall, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_le]
  have hclosedBall_half : ∀ (x₀ : V) (k : ℕ),
      Metric.closedBall x₀ ((k : ℝ) / 2) = (graphCombBall G x₀ (k / 2) : Set V) := fun x₀ k ↦ by
    ext u
    simp only [Metric.mem_closedBall, hdist u x₀, G.dist_comm,
      Finset.mem_coe, graphCombBall, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hle
      have h2 : 2 * (G.dist x₀ u : ℝ) ≤ (k : ℝ) := by linarith
      have h2n : 2 * G.dist x₀ u ≤ k := by exact_mod_cast h2
      omega
    · intro hle
      have h2n : 2 * G.dist x₀ u ≤ k := by omega
      have h2 : 2 * (G.dist x₀ u : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2n
      linarith
  -- Integer characterization of `medianRadius m x₀` when `(m {x₀}).toReal < 1 / 2`:
  have hint_median : ∀ (m : Measure V) [IsProbabilityMeasure m] {x₀ : V},
      (m {x₀}).toReal < 1 / 2 →
      ∃ k : ℕ, 1 ≤ k ∧ medianRadius m x₀ = (k : ℝ) ∧
        (m (graphCombBall G x₀ (k - 1) : Set V)).toReal < 1 / 2 ∧
        1 / 2 ≤ (m (graphCombBall G x₀ k : Set V)).toReal := by
    intro m _ x₀ hx₀
    obtain ⟨hR_pos, hR_ge, hR_lt⟩ := medianRadius_pos_and_spec m hx₀
    set R := medianRadius m x₀
    let k : ℕ := Nat.ceil R
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hR_pos).ne'
    have hR_le_k : R ≤ (k : ℝ) := Nat.le_ceil R
    have hk1_lt_R : ((k - 1 : ℕ) : ℝ) < R := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
      rw [hcast, sub_lt_iff_lt_add]
      exact Nat.ceil_lt_add_one hR_pos.le
    have hsub_R_k1 : ∀ r : ℝ, ((k - 1 : ℕ) : ℝ) < r → r < (k : ℝ) →
        Metric.closedBall x₀ r ⊆ (graphCombBall G x₀ (k - 1) : Set V) := by
      intro r _ hrk u hu
      rw [Metric.mem_closedBall, hdist u x₀, G.dist_comm] at hu
      have hlt_k : (G.dist x₀ u : ℝ) < (k : ℝ) := hu.trans_lt hrk
      have hlt_nat : G.dist x₀ u < k := Nat.cast_lt.mp hlt_k
      simp only [Finset.mem_coe, graphCombBall, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hR_eq_k : R = (k : ℝ) := by
      refine le_antisymm hR_le_k ?_
      by_contra hlt
      push Not at hlt
      have h1 : (m (Metric.closedBall x₀ R)).toReal ≤
          (m (graphCombBall G x₀ (k - 1) : Set V)).toReal :=
        ENNReal.toReal_mono (measure_ne_top m _) (measure_mono (hsub_R_k1 R hk1_lt_R hlt))
      have h2 := hR_lt (Nat.cast_nonneg (k - 1)) hk1_lt_R
      rw [hclosedBall_nat] at h2
      linarith
    have hlt_k1 : (m (graphCombBall G x₀ (k - 1) : Set V)).toReal < 1 / 2 := by
      have h2 := hR_lt (Nat.cast_nonneg (k - 1)) hk1_lt_R
      rwa [hclosedBall_nat] at h2
    have hge_k : 1 / 2 ≤ (m (graphCombBall G x₀ k : Set V)).toReal := by
      rwa [hR_eq_k, hclosedBall_nat] at hR_ge
    exact ⟨k, hk_pos, hR_eq_k, hlt_k1, hge_k⟩
  -- Forward ball growth helper along `j_start .. j_start + steps`:
  have hball_grow : ∀ (x₀ : V) (j₀ steps : ℕ),
      (∀ s < steps, ((graphCombBall G x₀ (j₀ + s)).card : ℝ) ≤ (Fintype.card V : ℝ) / 2) →
      (1 + φ₀) ^ steps * ((graphCombBall G x₀ j₀).card : ℝ) ≤
        ((graphCombBall G x₀ (j₀ + steps)).card : ℝ) := by
    intro x₀ j₀ steps
    induction steps with
    | zero => intro _; simp
    | succ s ih =>
      intro hall
      have hprev := ih fun r hr ↦ hall r (Nat.lt_succ_of_lt hr)
      have hstep := card_graphClosedNeighborhood_ge hexp (hall s (Nat.lt_succ_self s))
      rw [graphClosedNeighborhood_ball_eq hconn x₀ (j₀ + s),
        show j₀ + s + 1 = j₀ + (s + 1) by omega] at hstep
      calc (1 + φ₀) ^ (s + 1) * ((graphCombBall G x₀ j₀).card : ℝ)
          = (1 + φ₀) * ((1 + φ₀) ^ s * ((graphCombBall G x₀ j₀).card : ℝ)) := by ring
        _ ≤ (1 + φ₀) * ((graphCombBall G x₀ (j₀ + s)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hprev h1φ_pos.le
        _ ≤ ((graphCombBall G x₀ (j₀ + (s + 1))).card : ℝ) := hstep
  have hceil_half_eq : ∀ k : ℕ, Nat.ceil ((k : ℝ) / 2) = (k + 1) / 2 := fun k ↦ by
    apply le_antisymm
    · rw [Nat.ceil_le]
      have h2 : k ≤ 2 * ((k + 1) / 2) := by omega
      have h2r : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    · by_contra hlt
      push Not at hlt
      have hle_ceil : (k : ℝ) / 2 ≤ (Nat.ceil ((k : ℝ) / 2) : ℝ) := Nat.le_ceil _
      have h2r : (k : ℝ) ≤ 2 * (Nat.ceil ((k : ℝ) / 2) : ℝ) := by linarith
      have h2n : k ≤ 2 * Nat.ceil ((k : ℝ) / 2) := by exact_mod_cast h2r
      omega
  refine ⟨?_, ?_⟩
  · -- (a) Uniform measure `m_unif`:
    intro x₀
    dsimp only
    have : IsProbabilityMeasure (uniformFiniteMeasure V) :=
      isProbabilityMeasure_uniformFiniteMeasure
    have hx₀_lt : (uniformFiniteMeasure V {x₀}).toReal < 1 / 2 := by
      have h1 := uniformFiniteMeasure_apply ({x₀} : Finset V)
      simp only [Finset.coe_singleton, Finset.card_singleton] at h1
      rw [h1, div_lt_iff₀ hcard_pos]
      have hc3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard3
      linarith
    obtain ⟨k, hk1, hR_eq, hk1_lt, _⟩ := hint_median (uniformFiniteMeasure V) hx₀_lt
    set r₀ := k / 2
    set k₀ := Nat.ceil (medianRadius (uniformFiniteMeasure V) x₀ / 2)
    have hk₀_eq : k₀ = (k + 1) / 2 := by dsimp [k₀]; rw [hR_eq, hceil_half_eq]
    have hk₀_ge1 : 1 ≤ k₀ := by omega
    obtain ⟨hsub_k, hsub_k1⟩ := v7_median_shell_ceil_sub hk1
    rw [← hk₀_eq] at hsub_k hsub_k1
    have hcard_k1_lt : ((graphCombBall G x₀ (k - 1)).card : ℝ) < (Fintype.card V : ℝ) / 2 := by
      rw [uniformFiniteMeasure_apply] at hk1_lt
      rwa [div_lt_iff₀ hcard_pos, show (1 / 2 : ℝ) * (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) / 2 by ring] at hk1_lt
    have hall_le : ∀ j ≤ k - 1,
        ((graphCombBall G x₀ j).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := fun j hj ↦ by
      have hsub : graphCombBall G x₀ j ⊆ graphCombBall G x₀ (k - 1) := by
        intro u hu
        simp only [graphCombBall, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        omega
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcard_k1_lt.le
    -- `k₀` steps from `r₀` to `k`:
    have hgrow_k := hball_grow x₀ r₀ k₀ fun s hs ↦ hall_le (r₀ + s) (by omega)
    rw [show r₀ + k₀ = k by omega] at hgrow_k
    have hcard_k_le : ((graphCombBall G x₀ k).card : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_univ _)
    -- `k₀ - 1` steps from `r₀` to `k - 1`:
    have hgrow_k1 := hball_grow x₀ r₀ (k₀ - 1) fun s hs ↦ hall_le (r₀ + s) (by omega)
    rw [show r₀ + (k₀ - 1) = k - 1 by omega] at hgrow_k1
    have hm_r₀ : (uniformFiniteMeasure V
        (Metric.closedBall x₀ (medianRadius (uniformFiniteMeasure V) x₀ / 2))).toReal =
        ((graphCombBall G x₀ r₀).card : ℝ) / (Fintype.card V : ℝ) := by
      rw [hR_eq, hclosedBall_half, uniformFiniteMeasure_apply]
    refine ⟨by rw [hR_eq]; exact_mod_cast hk1, hk₀_ge1, ?_⟩
    rw [hm_r₀]
    refine le_min ?_ ?_
    · rw [zpow_neg, zpow_natCast, div_le_iff₀ hcard_pos]
      have hp_pos : 0 < (1 + φ₀) ^ k₀ := pow_pos h1φ_pos k₀
      exact (le_inv_mul_iff₀ hp_pos).mpr (hgrow_k.trans hcard_k_le)
    · have hz : (1 : ℤ) - (k₀ : ℤ) = -(((k₀ - 1 : ℕ) : ℤ)) := by omega
      rw [hz, zpow_neg, zpow_natCast, div_le_iff₀ hcard_pos]
      have hp_pos : 0 < (1 + φ₀) ^ (k₀ - 1) := pow_pos h1φ_pos (k₀ - 1)
      have h1 : ((graphCombBall G x₀ r₀).card : ℝ) ≤
          ((1 + φ₀) ^ (k₀ - 1))⁻¹ * ((Fintype.card V : ℝ) / 2) :=
        (le_inv_mul_iff₀ hp_pos).mpr (hgrow_k1.trans hcard_k1_lt.le)
      linarith
  · -- (b) General measure `m` with `discreteMassRatio m ≤ ρ₀`:
    intro m _ hm_pos ρ₀ hρ x₀ hx₀_lt
    dsimp only
    obtain ⟨_, h1_ρ, _, hm_ub⟩ := discreteMassRatio_bounds m hm_pos hρ
    obtain ⟨k, hk1, hR_eq, hk1_lt, _⟩ := hint_median m hx₀_lt
    set r₀ := k / 2
    set k₀ := Nat.ceil (medianRadius m x₀ / 2)
    have hk₀_eq : k₀ = (k + 1) / 2 := by dsimp [k₀]; rw [hR_eq, hceil_half_eq]
    have hk₀_ge1 : 1 ≤ k₀ := by omega
    obtain ⟨_, hsub_k1⟩ := v7_median_shell_ceil_sub hk1
    rw [← hk₀_eq] at hsub_k1
    refine ⟨by rw [hR_eq]; exact_mod_cast hk1, hk₀_ge1, ?_⟩
    have hball_eq_r₀ : Metric.closedBall x₀ (medianRadius m x₀ / 2) =
        (graphCombBall G x₀ r₀ : Set V) := by
      rw [hR_eq, hclosedBall_half]
    rw [hball_eq_r₀]
    have hm_r₀_le := hm_ub (graphCombBall G x₀ r₀)
    -- Split on whether `|B_G(x₀, k - 1)| ≤ |V| / 2`:
    by_cases hhalf_k1 : ((graphCombBall G x₀ (k - 1)).card : ℝ) ≤ (Fintype.card V : ℝ) / 2
    · have hall_le : ∀ j ≤ k - 1,
          ((graphCombBall G x₀ j).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := fun j hj ↦ by
        have hsub : graphCombBall G x₀ j ⊆ graphCombBall G x₀ (k - 1) := by
          intro u hu
          simp only [graphCombBall, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          omega
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hhalf_k1
      have hgrow_k1 := hball_grow x₀ r₀ (k₀ - 1) fun s hs ↦ hall_le (r₀ + s) (by omega)
      rw [show r₀ + (k₀ - 1) = k - 1 by omega] at hgrow_k1
      have hcard_le_V : ((graphCombBall G x₀ (k - 1)).card : ℝ) ≤ (Fintype.card V : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_univ _)
      have hz : (1 : ℤ) - (k₀ : ℤ) = -(((k₀ - 1 : ℕ) : ℤ)) := by omega
      rw [hz, zpow_neg, zpow_natCast]
      have hp_pos : 0 < (1 + φ₀) ^ (k₀ - 1) := pow_pos h1φ_pos (k₀ - 1)
      have hfrac : ((graphCombBall G x₀ r₀).card : ℝ) / (Fintype.card V : ℝ) ≤
          ((1 + φ₀) ^ (k₀ - 1))⁻¹ := by
        rw [div_le_iff₀ hcard_pos, ← inv_mul_le_iff₀ (inv_pos.mpr hp_pos), inv_inv]
        exact hgrow_k1.trans hcard_le_V
      have hρ_le_sq : ρ₀ ≤ ρ₀ ^ 2 := by nlinarith
      calc (m (graphCombBall G x₀ r₀ : Set V)).toReal
          ≤ ρ₀ * (((graphCombBall G x₀ r₀).card : ℝ) / (Fintype.card V : ℝ)) := by
            have hrew : ρ₀ * ((graphCombBall G x₀ r₀).card : ℝ) / (Fintype.card V : ℝ) =
                ρ₀ * (((graphCombBall G x₀ r₀).card : ℝ) / (Fintype.card V : ℝ)) := by ring
            linarith [hm_r₀_le, hrew]
        _ ≤ ρ₀ * ((1 + φ₀) ^ (k₀ - 1))⁻¹ := mul_le_mul_of_nonneg_left hfrac (by linarith)
        _ ≤ ρ₀ ^ 2 * ((1 + φ₀) ^ (k₀ - 1))⁻¹ := mul_le_mul_of_nonneg_right hρ_le_sq (by positivity)
    · push Not at hhalf_k1
      -- Smallest `j_* ≤ k - 1` with `|B_G(x₀, j_*)| > |V| / 2`:
      have hex_j : ∃ j, (Fintype.card V : ℝ) / 2 < ((graphCombBall G x₀ j).card : ℝ) :=
        ⟨k - 1, hhalf_k1⟩
      set j_star := Nat.find hex_j
      have hj_gt : (Fintype.card V : ℝ) / 2 < ((graphCombBall G x₀ j_star).card : ℝ) :=
        Nat.find_spec hex_j
      have hj_le_k1 : j_star ≤ k - 1 := Nat.find_min' hex_j hhalf_k1
      have hj_min : ∀ j < j_star,
          ((graphCombBall G x₀ j).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 :=
        fun j hj ↦ not_lt.mp (Nat.find_min hex_j hj)
      -- (i) `|B_G(x₀, r₀)| / |V| ≤ (1 + φ₀) ^ ((r₀ : ℤ) - (j_star : ℤ))`:
      have hfrac_r₀ : ((graphCombBall G x₀ r₀).card : ℝ) / (Fintype.card V : ℝ) ≤
          (1 + φ₀) ^ ((r₀ : ℤ) - (j_star : ℤ)) := by
        rcases le_or_gt r₀ j_star with hrj | hrj
        · have hgrow := hball_grow x₀ r₀ (j_star - r₀) fun s hs ↦ hj_min (r₀ + s) (by omega)
          rw [show r₀ + (j_star - r₀) = j_star by omega] at hgrow
          have hcard_le_V : ((graphCombBall G x₀ j_star).card : ℝ) ≤ (Fintype.card V : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_univ _)
          have hz : (r₀ : ℤ) - (j_star : ℤ) = -(((j_star - r₀ : ℕ) : ℤ)) := by omega
          rw [hz, zpow_neg, zpow_natCast, div_le_iff₀ hcard_pos]
          have hp_pos : 0 < (1 + φ₀) ^ (j_star - r₀) := pow_pos h1φ_pos _
          exact (le_inv_mul_iff₀ hp_pos).mpr (hgrow.trans hcard_le_V)
        · have h1 : ((graphCombBall G x₀ r₀).card : ℝ) / (Fintype.card V : ℝ) ≤ 1 :=
            (div_le_one hcard_pos).mpr (Nat.cast_le.mpr (Finset.card_le_univ _))
          have h2 : (1 : ℝ) ≤ (1 + φ₀) ^ ((r₀ : ℤ) - (j_star : ℤ)) :=
            one_le_zpow₀ h1φ_ge1 (by omega)
          exact h1.trans h2
      -- (ii) Complement iteration on `T_j := univ \ B_G(x₀, j)` for `j ∈ [j_star, k - 1]`:
      let T : ℕ → Finset V := fun j ↦ Finset.univ \ graphCombBall G x₀ j
      have hT_card_lt : ∀ j ≥ j_star, ((T j).card : ℝ) < (Fintype.card V : ℝ) / 2 := by
        intro j hj
        have hsub : graphCombBall G x₀ j_star ⊆ graphCombBall G x₀ j := by
          intro u hu
          simp only [graphCombBall, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          omega
        have hbg : (Fintype.card V : ℝ) / 2 < ((graphCombBall G x₀ j).card : ℝ) :=
          hj_gt.trans_le (Nat.cast_le.mpr (Finset.card_le_card hsub))
        have hsum : (T j).card + (graphCombBall G x₀ j).card = Fintype.card V := by
          dsimp [T]
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          exact Nat.sub_add_cancel (Finset.card_le_univ _)
        have hsum_r : ((T j).card : ℝ) + ((graphCombBall G x₀ j).card : ℝ) = (Fintype.card V : ℝ) :=
          by exact_mod_cast hsum
        linarith
      have hT_shrink : ∀ steps : ℕ, j_star + steps ≤ k - 1 →
          (1 + φ₀) ^ steps * ((T (j_star + steps)).card : ℝ) ≤ ((T j_star).card : ℝ) := by
        intro steps
        induction steps with
        | zero => intro _; simp
        | succ s ih =>
          intro hle_s
          have hprev := ih (by omega)
          have hstep1 := card_graphClosedNeighborhood_ge hexp
            (hT_card_lt (j_star + s + 1) (by omega)).le
          have hsub_compl : graphClosedNeighborhood G (T (j_star + s + 1)) ⊆ T (j_star + s) :=
            graphClosedNeighborhood_compl_ball_subset x₀ (j_star + s)
          have hstep2 : (1 + φ₀) * ((T (j_star + (s + 1))).card : ℝ) ≤
              ((T (j_star + s)).card : ℝ) := by
            rw [show j_star + (s + 1) = j_star + s + 1 by omega]
            exact hstep1.trans (Nat.cast_le.mpr (Finset.card_le_card hsub_compl))
          calc (1 + φ₀) ^ (s + 1) * ((T (j_star + (s + 1))).card : ℝ)
              = (1 + φ₀) ^ s * ((1 + φ₀) * ((T (j_star + (s + 1))).card : ℝ)) := by ring
            _ ≤ (1 + φ₀) ^ s * ((T (j_star + s)).card : ℝ) :=
                mul_le_mul_of_nonneg_left hstep2 (pow_nonneg h1φ_pos.le s)
            _ ≤ ((T j_star).card : ℝ) := hprev
      have hshrink_k1 := hT_shrink (k - 1 - j_star) (by omega)
      rw [show j_star + (k - 1 - j_star) = k - 1 by omega] at hshrink_k1
      -- Combine with `1 / 2 < (m (T (k - 1))).toReal ≤ ρ₀ * |T (k - 1)| / |V|`:
      have hm_Tk1 : 1 / 2 < (m (T (k - 1) : Set V)).toReal := by
        have hcoe : (T (k - 1) : Set V) = ((graphCombBall G x₀ (k - 1) : Set V))ᶜ := by
          ext u; simp [T]
        rw [hcoe, prob_compl_eq_one_sub (DiscreteMeasurableSpace.forall_measurableSet _),
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
        linarith
      have hcard_Tk1_gt : (Fintype.card V : ℝ) / 2 < ρ₀ * ((T (k - 1)).card : ℝ) := by
        have hub := hm_ub (T (k - 1))
        have hlt_div : 1 / 2 < ρ₀ * ((T (k - 1)).card : ℝ) / (Fintype.card V : ℝ) :=
          hm_Tk1.trans_le hub
        rwa [lt_div_iff₀ hcard_pos, show 1 / 2 * (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) / 2 by ring] at hlt_div
      have hpow_lt_ρ : (1 + φ₀) ^ (k - 1 - j_star) < ρ₀ := by
        have h1 : (1 + φ₀) ^ (k - 1 - j_star) * ((Fintype.card V : ℝ) / 2) <
            ρ₀ * ((1 + φ₀) ^ (k - 1 - j_star) * ((T (k - 1)).card : ℝ)) := by
          have hp_pos : 0 < (1 + φ₀) ^ (k - 1 - j_star) := pow_pos h1φ_pos _
          nlinarith [hcard_Tk1_gt, hp_pos]
        have h2 : ρ₀ * ((1 + φ₀) ^ (k - 1 - j_star) * ((T (k - 1)).card : ℝ)) ≤
            ρ₀ * ((Fintype.card V : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (hshrink_k1.trans (hT_card_lt j_star le_rfl).le)
            (by linarith)
        have h3 := h1.trans_le h2
        have hv2_pos : 0 < (Fintype.card V : ℝ) / 2 := by positivity
        exact lt_of_mul_lt_mul_right h3 hv2_pos.le
      -- Put (i) and (ii) together:
      have hexp_split : ((r₀ : ℤ) - (j_star : ℤ)) =
          (((k - 1 - j_star : ℕ) : ℤ)) + (1 - (k₀ : ℤ)) := by omega
      have hfrac_final : ((graphCombBall G x₀ r₀).card : ℝ) / (Fintype.card V : ℝ) ≤
          ρ₀ * (1 + φ₀) ^ (1 - (k₀ : ℤ)) := by
        calc ((graphCombBall G x₀ r₀).card : ℝ) / (Fintype.card V : ℝ)
            ≤ (1 + φ₀) ^ ((r₀ : ℤ) - (j_star : ℤ)) := hfrac_r₀
          _ = (1 + φ₀) ^ (k - 1 - j_star) * (1 + φ₀) ^ (1 - (k₀ : ℤ)) := by
              rw [hexp_split, zpow_add₀ h1φ_pos.ne', zpow_natCast]
          _ ≤ ρ₀ * (1 + φ₀) ^ (1 - (k₀ : ℤ)) :=
              mul_le_mul_of_nonneg_right hpow_lt_ρ.le (zpow_pos h1φ_pos _).le
      calc (m (graphCombBall G x₀ r₀ : Set V)).toReal
          ≤ ρ₀ * (((graphCombBall G x₀ r₀).card : ℝ) / (Fintype.card V : ℝ)) := by
            have hrew : ρ₀ * ((graphCombBall G x₀ r₀).card : ℝ) / (Fintype.card V : ℝ) =
                ρ₀ * (((graphCombBall G x₀ r₀).card : ℝ) / (Fintype.card V : ℝ)) := by ring
            linarith [hm_r₀_le, hrew]
        _ ≤ ρ₀ * (ρ₀ * (1 + φ₀) ^ (1 - (k₀ : ℤ))) :=
            mul_le_mul_of_nonneg_left hfrac_final (by linarith)
        _ = ρ₀ ^ 2 * (1 + φ₀) ^ (1 - (k₀ : ℤ)) := by ring

/-- Classical vertex degree $|N_G(v)|$ without requiring `[DecidableRel G.Adj]`. -/
def graphVertDegree {W : Type*} [Fintype W] (G : SimpleGraph W) (v : W) : ℕ :=
  (Finset.univ.filter fun u ↦ G.Adj v u).card

-- tier: T1
theorem card_graphCombBall_le_pow_deg (G : SimpleGraph V) (hconn : G.Connected)
    {Δ_max : ℕ} (hdeg : ∀ v : V, graphVertDegree G v ≤ Δ_max) (x₀ : V) (j : ℕ) :
    (graphCombBall G x₀ j).card ≤ (1 + Δ_max) ^ j := by
  classical
  induction j with
  | zero =>
    have hsub : graphCombBall G x₀ 0 ⊆ {x₀} := by
      intro u hu
      simp only [graphCombBall, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.le_zero] at hu
      rw [Finset.mem_singleton]
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x₀ u
      have hp0 : p.length = 0 := hp.trans hu
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp0
    simpa using Finset.card_le_card hsub
  | succ j ih =>
    rw [← graphClosedNeighborhood_ball_eq hconn x₀ j]
    have hbound_bdy : (graphVertexBoundary G (graphCombBall G x₀ j)).card ≤
        Δ_max * (graphCombBall G x₀ j).card := by
      have hsub : graphVertexBoundary G (graphCombBall G x₀ j) ⊆
          (graphCombBall G x₀ j).biUnion (fun s ↦ Finset.univ.filter fun u ↦ G.Adj s u) := by
        intro u hu
        unfold graphVertexBoundary at hu
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu
        obtain ⟨_, s, hs, hadj⟩ := hu
        exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩⟩
      calc (graphVertexBoundary G (graphCombBall G x₀ j)).card
          ≤ ((graphCombBall G x₀ j).biUnion
              (fun s ↦ Finset.univ.filter fun u ↦ G.Adj s u)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ s ∈ graphCombBall G x₀ j, (Finset.univ.filter fun u ↦ G.Adj s u).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ graphCombBall G x₀ j, Δ_max := Finset.sum_le_sum fun s _ ↦ hdeg s
        _ = Δ_max * (graphCombBall G x₀ j).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hunion : (graphClosedNeighborhood G (graphCombBall G x₀ j)).card ≤
        (graphCombBall G x₀ j).card + (graphVertexBoundary G (graphCombBall G x₀ j)).card := by
      unfold graphClosedNeighborhood
      exact Finset.card_union_le _ _
    calc (graphClosedNeighborhood G (graphCombBall G x₀ j)).card
        ≤ (graphCombBall G x₀ j).card + Δ_max * (graphCombBall G x₀ j).card :=
          hunion.trans (Nat.add_le_add_left hbound_bdy _)
      _ = (1 + Δ_max) * (graphCombBall G x₀ j).card := by ring
      _ ≤ (1 + Δ_max) * (1 + Δ_max) ^ j := Nat.mul_le_mul_left _ ih
      _ = (1 + Δ_max) ^ (j + 1) := (pow_succ' (1 + Δ_max) j).symm

end ExpanderHelpers

/-- **Proposition 26 Part (3), asymptotic expander-family exclusion
(`expander_sequence_fails_roughLambdaCD`, V7 L2128–2129 & L2155)**:
along any sequence `G n` of connected `φ₀`-vertex expanders (`0 < φ₀`) on finite vertex types `V n`
with `|V n| → ∞`, bounded maximum degree `Δ_max`, and probability measures `m n` on
`GraphPathVertex (G n)` obeying `∀ n v, 0 < m n {v}` and `discreteMassRatio (m n) ≤ ρ₀`, the median
radius `medianRadius (m n) (x₀ n) → ∞`, and `RoughLambdaCD` fails for all large `n` whenever
`0 ≤ h n ≤ medianShellT0 Λ N * Λ * medianRadius (m n) (x₀ n)` (`1 ≤ Λ`, `1 ≤ N`). -/
-- tier: T1
theorem expander_sequence_fails_roughLambdaCD
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (hconn : ∀ n, (G n).Connected)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀) (hexp : ∀ n, IsVertexExpander (G n) φ₀)
    {Δ_max : ℕ} (hdeg : ∀ n (v : V n), graphVertDegree (G n) v ≤ Δ_max)
    (hcard_top : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (m : ∀ n, Measure (GraphPathVertex (G n)))
    [∀ n, IsProbabilityMeasure (m n)]
    (hm_pos : ∀ n (v : GraphPathVertex (G n)), 0 < m n {v})
    {ρ₀ : ℝ} (hρ : ∀ n, discreteMassRatio (m n) ≤ ρ₀)
    (x₀ : ∀ n, GraphPathVertex (G n)) :
    Tendsto (fun n ↦ medianRadius (m n) (x₀ n)) atTop atTop ∧
      ∀ {Λ N : ℝ}, 1 ≤ Λ → 1 ≤ N →
      ∀ (h : ℕ → ℝ), (∀ n, 0 ≤ h n) →
        (∀ n, h n ≤ medianShellT0 Λ N * Λ * medianRadius (m n) (x₀ n)) →
        ∀ᶠ n in atTop, ¬ RoughLambdaCD (TauCeti.MetricMeasureSpace.ofFinite (m n)) Λ (h n) N := by
  -- 1. Show `medianRadius (m n) (x₀ n) → ∞`:
  have hR_top : Tendsto (fun n ↦ medianRadius (m n) (x₀ n)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨K, hKB⟩ := exists_nat_gt (max B 1)
    have hK1 : 1 ≤ K := by
      have h1 : (1 : ℝ) < (K : ℝ) := (le_max_right B 1).trans_lt hKB
      exact_mod_cast h1.le
    obtain ⟨M_card, hM_card⟩ := exists_nat_gt (2 * max ρ₀ 1 * ((1 + Δ_max : ℕ) : ℝ) ^ K)
    have hev_card : ∀ᶠ n in atTop, max M_card 3 ≤ Fintype.card (V n) :=
      hcard_top.eventually (Filter.Ici_mem_atTop (max M_card 3))
    filter_upwards [hev_card] with n hn_card
    have hn3 : 3 ≤ Fintype.card (V n) := (le_max_right M_card 3).trans hn_card
    have hnM : M_card ≤ Fintype.card (V n) := (le_max_left M_card 3).trans hn_card
    have : Nonempty (GraphPathVertex (G n)) :=
      Fintype.card_pos_iff.mp (by change 0 < Fintype.card (V n); omega)
    obtain ⟨_, h1_ρ, hv_ub, hm_ub⟩ := discreteMassRatio_bounds (m n) (hm_pos n) (hρ n)
    have hρ_max : max ρ₀ 1 = ρ₀ := max_eq_left h1_ρ
    rw [hρ_max] at hM_card
    have hcard_gt : 2 * ρ₀ * ((1 + Δ_max : ℕ) : ℝ) ^ K < (Fintype.card (V n) : ℝ) :=
      hM_card.trans_le (Nat.cast_le.mpr hnM)
    have hcard_pos : (0 : ℝ) < (Fintype.card (V n) : ℝ) := by positivity
    have hx₀_lt : (m n {x₀ n}).toReal < 1 / 2 := by
      have h1 := hv_ub (x₀ n)
      have hpow_ge1 : (1 : ℝ) ≤ ((1 + Δ_max : ℕ) : ℝ) ^ K :=
        one_le_pow₀ (by exact_mod_cast Nat.le_add_right 1 Δ_max)
      have h2ρ : 2 * ρ₀ < (Fintype.card (V n) : ℝ) := by nlinarith [hcard_gt, hpow_ge1]
      have hdiv : ρ₀ / (Fintype.card (V n) : ℝ) < 1 / 2 := by
        rw [div_lt_iff₀ hcard_pos]
        linarith
      exact h1.trans_lt hdiv
    obtain ⟨_, hR_ge, _⟩ := medianRadius_pos_and_spec (m n) hx₀_lt
    -- Show `K < medianRadius (m n) (x₀ n)`:
    let G_wrap : SimpleGraph (GraphPathVertex (G n)) := G n
    have hball_K_lt : (m n (Metric.closedBall (x₀ n) (K : ℝ))).toReal < 1 / 2 := by
      have hset : Metric.closedBall (x₀ n) (K : ℝ) =
          (graphCombBall G_wrap (x₀ n) K : Set (GraphPathVertex (G n))) := by
        ext u
        simp only [Metric.mem_closedBall, GraphPathVertex.dist_eq_of_connected (hconn n),
          Finset.mem_coe, graphCombBall, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_le]
        change G_wrap.dist u (x₀ n) ≤ K ↔ G_wrap.dist (x₀ n) u ≤ K
        rw [SimpleGraph.dist_comm]
      rw [hset]
      have hub_K := hm_ub (graphCombBall G_wrap (x₀ n) K)
      change (m n _).toReal ≤ ρ₀ * (_ : ℝ) / (Fintype.card (V n) : ℝ) at hub_K
      have hdeg_K : ((graphCombBall G_wrap (x₀ n) K).card : ℝ) ≤
          ((1 + Δ_max : ℕ) : ℝ) ^ K := by
        exact_mod_cast card_graphCombBall_le_pow_deg G_wrap (hconn n) (hdeg n) (x₀ n) K
      have hnum_lt : ρ₀ * ((graphCombBall G_wrap (x₀ n) K).card : ℝ) <
          (Fintype.card (V n) : ℝ) / 2 := by
        have h1 : ρ₀ * ((graphCombBall G_wrap (x₀ n) K).card : ℝ) ≤
            ρ₀ * ((1 + Δ_max : ℕ) : ℝ) ^ K := mul_le_mul_of_nonneg_left hdeg_K (by linarith)
        linarith
      exact hub_K.trans_lt ((div_lt_iff₀ hcard_pos).mpr (by linarith))
    have hK_lt_R : (K : ℝ) < medianRadius (m n) (x₀ n) := by
      by_contra hle
      push Not at hle
      have hmono : (m n (Metric.closedBall (x₀ n) (medianRadius (m n) (x₀ n)))).toReal ≤
          (m n (Metric.closedBall (x₀ n) (K : ℝ))).toReal :=
        ENNReal.toReal_mono (measure_ne_top (m n) _)
          (measure_mono (Metric.closedBall_subset_closedBall hle))
      linarith [hR_ge, hmono, hball_K_lt]
    exact ((le_max_left B 1).trans hKB.le).trans hK_lt_R.le
  refine ⟨hR_top, fun {Λ N} hΛ hN h hh0 hh_le ↦ ?_⟩
  -- 2. Eventually `ρ₀ ^ 2 * (1 + φ₀) ^ (1 - k₀) < medianShellCStar Λ N`:
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hc_pos : 0 < medianShellCStar Λ N := medianShellCStar_pos hΛ0 N
  have h1φ_gt1 : 1 < 1 + φ₀ := by linarith
  -- Choose `K_exp` so `(1 + φ₀) ^ K_exp > max ρ₀ 1 ^ 2 / medianShellCStar Λ N`:
  obtain ⟨K_exp, hK_exp⟩ := pow_unbounded_of_one_lt (max ρ₀ 1 ^ 2 / medianShellCStar Λ N) h1φ_gt1
  have hev_card3 : ∀ᶠ n in atTop, 3 ≤ Fintype.card (V n) :=
    hcard_top.eventually (Filter.Ici_mem_atTop 3)
  have hev_R : ∀ᶠ n in atTop, (2 * (K_exp + 1) : ℝ) ≤ medianRadius (m n) (x₀ n) :=
    hR_top.eventually (Filter.Ici_mem_atTop (2 * (K_exp + 1) : ℝ))
  obtain ⟨M_atom, hM_atom⟩ := exists_nat_gt (2 * max ρ₀ 1)
  have hev_atom : ∀ᶠ n in atTop, M_atom ≤ Fintype.card (V n) :=
    hcard_top.eventually (Filter.Ici_mem_atTop M_atom)
  filter_upwards [hev_card3, hev_R, hev_atom] with n hn3 hnR hn_atom hCD
  have : Nonempty (GraphPathVertex (G n)) :=
    Fintype.card_pos_iff.mp (by change 0 < Fintype.card (V n); omega)
  obtain ⟨_, h1_ρ, hv_ub, _⟩ := discreteMassRatio_bounds (m n) (hm_pos n) (hρ n)
  have hcard_pos : (0 : ℝ) < (Fintype.card (V n) : ℝ) := by positivity
  have hx₀_lt : (m n {x₀ n}).toReal < 1 / 2 := by
    have h1 := hv_ub (x₀ n)
    have h2 : 2 * ρ₀ < (Fintype.card (V n) : ℝ) := by
      rw [max_eq_left h1_ρ] at hM_atom
      exact hM_atom.trans_le (Nat.cast_le.mpr hn_atom)
    exact h1.trans_lt ((div_lt_iff₀ hcard_pos).mpr (by linarith))
  -- Apply `vertex_expander_median_shell_bounds` on `GraphPathVertex (G n)`:
  let G_wrap : SimpleGraph (GraphPathVertex (G n)) := G n
  have hconn_wrap : G_wrap.Connected := hconn n
  have hexp_wrap : IsVertexExpander G_wrap φ₀ := hexp n
  have hdist_wrap : ∀ u v : GraphPathVertex (G n), dist u v = (G_wrap.dist u v : ℝ) :=
    GraphPathVertex.dist_eq_of_connected (hconn n)
  have hexp_bds := (vertex_expander_median_shell_bounds G_wrap hconn_wrap hn3 hdist_wrap
    hφ₀ hexp_wrap).2 (m n) (hm_pos n) (hρ n) hx₀_lt
  obtain ⟨_, hk₀_ge1, hm_shell_ub⟩ := hexp_bds
  -- Apply Part (1) (`median_shell_lower_bound`):
  let M_n := TauCeti.MetricMeasureSpace.ofFinite (m n)
  have href_n : M_n.reference = m n := TauCeti.MetricMeasureSpace.reference_ofFinite (m n)
  have : IsProbabilityMeasure M_n.reference := by rw [href_n]; infer_instance
  have hx₀_supp : x₀ n ∈ M_n.support := by
    rw [TauCeti.MetricMeasureSpace.support_def, href_n, Measure.mem_support_iff_forall]
    intro U hU
    have hsub : ({x₀ n} : Set (GraphPathVertex (G n))) ⊆ U :=
      Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)
    exact (hm_pos n (x₀ n)).trans_le (measure_mono hsub)
  have hlow := (median_shell_lower_bound M_n hΛ (hh0 n) hN hCD hx₀_supp
    (by rw [href_n]; exact hx₀_lt)).2.2 (by rw [href_n]; exact hh_le n)
  rw [href_n] at hlow
  -- Compare `medianShellCStar Λ N ≤ ... ≤ ρ₀ ^ 2 * (1 + φ₀) ^ (1 - k₀) < medianShellCStar Λ N`:
  set k₀ := Nat.ceil (medianRadius (m n) (x₀ n) / 2)
  have hk₀_gt : K_exp + 1 ≤ k₀ := by
    have hdiv : ((K_exp + 1 : ℕ) : ℝ) ≤ medianRadius (m n) (x₀ n) / 2 := by
      push_cast; linarith
    exact Nat.cast_le.mp (hdiv.trans (Nat.le_ceil _))
  have hexp_le : (1 + φ₀) ^ (1 - (k₀ : ℤ)) ≤ ((1 + φ₀) ^ K_exp)⁻¹ := by
    have hz : (1 : ℤ) - (k₀ : ℤ) ≤ -(K_exp : ℤ) := by omega
    calc (1 + φ₀) ^ (1 - (k₀ : ℤ))
        ≤ (1 + φ₀) ^ (-(K_exp : ℤ)) := zpow_le_zpow_right₀ h1φ_gt1.le hz
      _ = ((1 + φ₀) ^ K_exp)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [max_eq_left h1_ρ] at hK_exp
  have hstrict : ρ₀ ^ 2 * (1 + φ₀) ^ (1 - (k₀ : ℤ)) < medianShellCStar Λ N := by
    have hp_pos : 0 < (1 + φ₀) ^ K_exp := pow_pos (by linarith) K_exp
    have hlt_inv : ρ₀ ^ 2 * ((1 + φ₀) ^ K_exp)⁻¹ < medianShellCStar Λ N := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hp_pos]
      have hmul := (div_lt_iff₀ hc_pos).mp hK_exp
      linarith
    calc ρ₀ ^ 2 * (1 + φ₀) ^ (1 - (k₀ : ℤ))
        ≤ ρ₀ ^ 2 * ((1 + φ₀) ^ K_exp)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg ρ₀)
      _ < medianShellCStar Λ N := hlt_inv
  linarith [hlow, hm_shell_ub, hstrict]

/-! ### 6. Master Bundled Theorem: `prop_rough_cd_median_shell_expander` (V7 Proposition 26) -/

/-- **Proposition 26 (`prop_rough_cd_median_shell_expander`, `prop:rough-cd-median-shell-expander`,
`AlexandrovSpectralPolytopes-V7-2026.tex` L2094–2156, including `ALERT-7`)**:
bundles the exact evaluations `medianShellT0 1 4 = 2 ^ (-17 / 2)` and
`medianShellCStar 1 4 = 2 ^ (-39)` together with:
1. the intrinsic median-shell lower bound on finite metric probability spaces under
   `RoughLambdaCD M Λ h N`;
2. skewed two-point sharpness on `asymTwoPointMMS D ε` (`0 < ε < medianShellCStar Λ N`) both below
   the sub-median threshold and at the vacuous quarter-diameter threshold `Λ = 1, h = D / 4`;
3. `φ₀`-vertex expander median-shell decay (both uniform-measure `min` bound and general `ρ₀ ^ 2`
   bound) and asymptotic refutation of `RoughLambdaCD` along bounded-degree expander families. -/
theorem prop_rough_cd_median_shell_expander :
    -- Exact benchmark evaluations at `(Λ, N) = (1, 4)`
    (medianShellT0 1 4 = (2 : ℝ) ^ (-(17 / 2 : ℝ)) ∧
      medianShellCStar 1 4 = (2 : ℝ) ^ (-39 : ℤ)) ∧
    -- Part (1): Intrinsic median-shell lower bound on finite metric probability spaces
    (∀ {X : Type*} [Fintype X] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      [DiscreteMeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BoundedSpace X]
      (M : TauCeti.MetricMeasureSpace X) [IsProbabilityMeasure M.reference]
      {Λ h N : ℝ}, 1 ≤ Λ → 0 ≤ h → 1 ≤ N → RoughLambdaCD M Λ h N →
      ∀ {x₀ : X}, x₀ ∈ M.support → (M.reference {x₀}).toReal < 1 / 2 →
        let R := medianRadius M.reference x₀
        let N' := medianShellN N
        let t₀ := medianShellT0 Λ N
        0 < R ∧
        t₀ * (1 / 2 : ℝ) ^ (1 / N') ≤
          (M.reference (Metric.closedBall x₀ (R / 2))).toReal ^ (1 / N') +
            (4 : ℝ) ^ (1 - 1 / N') * (t₀ * Λ + h / R) ^ medianShellGamma N ∧
        (h ≤ t₀ * Λ * R →
          medianShellCStar Λ N ≤ (M.reference (Metric.closedBall x₀ (R / 2))).toReal)) ∧
    -- Part (2): Skewed two-point sharpness on `asymTwoPointMMS D ε`
    (∀ {D : ℝ}, 0 < D →
      (∀ {Λ N h ε : ℝ}, 1 ≤ Λ → 1 ≤ N → 0 ≤ h → h ≤ medianShellT0 Λ N * Λ * D →
        0 < ε → ε < medianShellCStar Λ N →
        medianRadius (asymTwoPointMMS D ε).reference (twoPt₀ D) = D ∧
        ((asymTwoPointMMS D ε).reference (Metric.closedBall (twoPt₀ D) (D / 2))).toReal = ε ∧
        ¬ RoughLambdaCD (asymTwoPointMMS D ε) Λ h N) ∧
      (∀ {N ε : ℝ}, 1 ≤ N → 0 < ε → ε < medianShellCStar 1 N →
        RoughLambdaCD (asymTwoPointMMS D ε) 1 (D / 4) N ∧
        RoughCD (asymTwoPointMMS D ε) (D / 4) 0 N ∧
        medianRadius (asymTwoPointMMS D ε).reference (twoPt₀ D) = D ∧
        ((asymTwoPointMMS D ε).reference (Metric.closedBall (twoPt₀ D) (D / 2))).toReal = ε)) ∧
    -- Part (3): Vertex-expander exclusion (uniform `min` bound, `ρ₀^2` bound, & sequence failure)
    ((∀ {V : Type*} [Fintype V] [MetricSpace V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
        (G : SimpleGraph V), G.Connected → 3 ≤ Fintype.card V →
        (∀ u v : V, dist u v = (G.dist u v : ℝ)) →
        ∀ {φ₀ : ℝ}, 0 < φ₀ → IsVertexExpander G φ₀ →
          (∀ x₀ : V,
            let m_u := uniformFiniteMeasure V
            let R := medianRadius m_u x₀
            let k₀ := Nat.ceil (R / 2)
            (m_u (Metric.closedBall x₀ (R / 2))).toReal ≤
              min ((1 + φ₀) ^ (-(k₀ : ℤ))) ((1 / 2 : ℝ) * (1 + φ₀) ^ (1 - (k₀ : ℤ)))) ∧
          (∀ (m : Measure V) [IsProbabilityMeasure m],
            (∀ v : V, 0 < m {v}) → ∀ {ρ₀ : ℝ}, discreteMassRatio m ≤ ρ₀ →
            ∀ {x₀ : V}, (m {x₀}).toReal < 1 / 2 →
              let R := medianRadius m x₀
              let k₀ := Nat.ceil (R / 2)
              (m (Metric.closedBall x₀ (R / 2))).toReal ≤
                ρ₀ ^ 2 * (1 + φ₀) ^ (1 - (k₀ : ℤ)))) ∧
      (∀ {V : ℕ → Type*} [∀ n, Fintype (V n)]
        (G : ∀ n, SimpleGraph (V n)), (∀ n, (G n).Connected) →
        ∀ {φ₀ : ℝ}, 0 < φ₀ → (∀ n, IsVertexExpander (G n) φ₀) →
        ∀ {Δ_max : ℕ}, (∀ n (v : V n), graphVertDegree (G n) v ≤ Δ_max) →
        Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop →
        ∀ (m : ∀ n, Measure (GraphPathVertex (G n))) [∀ n, IsProbabilityMeasure (m n)],
        (∀ n (v : GraphPathVertex (G n)), 0 < m n {v}) →
        ∀ {ρ₀ : ℝ}, (∀ n, discreteMassRatio (m n) ≤ ρ₀) →
        ∀ (x₀ : ∀ n, GraphPathVertex (G n)),
          Tendsto (fun n ↦ medianRadius (m n) (x₀ n)) atTop atTop ∧
          ∀ {Λ N : ℝ}, 1 ≤ Λ → 1 ≤ N →
          ∀ (h : ℕ → ℝ), (∀ n, 0 ≤ h n) →
            (∀ n, h n ≤ medianShellT0 Λ N * Λ * medianRadius (m n) (x₀ n)) →
            ∀ᶠ n in atTop,
              ¬ RoughLambdaCD (TauCeti.MetricMeasureSpace.ofFinite (m n)) Λ (h n) N)) := by
  refine ⟨⟨medianShellT0_one_four, medianShellCStar_one_four⟩, ?_,
    fun hD ↦ asymTwoPoint_median_shell_sharpness hD, ⟨?_, ?_⟩⟩
  · intro X _ _ _ _ _ _ _ _ M _ Λ h N hΛ hh hN hCD x₀ hx₀_s hx₀_lt
    exact median_shell_lower_bound M hΛ hh hN hCD hx₀_s hx₀_lt
  · intro V _ _ _ _ G hconn hc3 hd φ₀ hφ₀ hexp
    have hb := vertex_expander_median_shell_bounds G hconn hc3 hd hφ₀ hexp
    exact ⟨fun x₀ ↦ (hb.1 x₀).2.2,
      fun m _ hm_pos {ρ₀} hρ {x₀} hx₀ ↦ (hb.2 m hm_pos hρ hx₀).2.2⟩
  · intro V _ G hconn φ₀ hφ₀ hexp Δ_max hdeg hcard m _ hm_pos ρ₀ hρ x₀
    exact expander_sequence_fails_roughLambdaCD G hconn hφ₀ hexp hdeg hcard m hm_pos hρ x₀

end RoughRicciPolytopes

end
