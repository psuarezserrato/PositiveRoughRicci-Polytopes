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

public import RoughRicciPolytopes.BoundaryAlexandrov.BoundaryCDAndRCD
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.Geometry.Euclidean.Volume.Sphere
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Continuum Bishop–Gromov Volume Comparison and Spherical Crofton Link Bound (`M3c` Part 1)

This module establishes the unconditional continuum volume comparison and vertex-cone link bounds
on the intrinsic boundary $(\partial P, d_{\partial P}, \mu)$ of every full-dimensional compact
convex $d$-polytope $P \subset \mathbb{R}^d$ ($d \ge 3$), implementing §2 `M3.3` of
`MISSION_DIRECTIVE_AlexPolyGraph_2026.md` and lines 1118–1191 of `RoughRicciAlexPolyGraph-2026.tex`:

1. **Euclidean Unit Ball Volume** (`unitBallVolume`, `unitBallVolume_pos`):
   $\omega_m := \operatorname{vol}(B_{\mathbb{R}^m}(0, 1)) > 0$.
2. **Relative & Absolute Bishop–Gromov on $\partial P$** (`thm_boundary_bishopGromov`):
   * Strict closed-ball measure positivity: $0 < \mu(B_{\partial P}(x, r))$.
   * Relative Bishop–Gromov (`thm_boundary_bishopGromov_relative`): derived on smooth strictly
     convex approximations $(M_\beta, g_\beta)$ via `smoothBoundary_dynamicCurvatureDimension_zero`
     and Rényi displacement convexity of uniform ball laws, then passed to $\partial P$ as
     $\beta \to \infty$ via `abs_smoothDist_sub_boundaryDist_le` and
     `tendsto_l1_smoothProbDensity_polytopeProbDensity`.
   * Absolute Bishop–Gromov (`thm_boundary_bishopGromov_absolute`):
     $\mathcal{H}^{d-1}(B_{\partial P}(x, \rho)) \le \omega_{d-1}\,\rho^{d-1}$ for all $\rho > 0$,
     obtained from relative Bishop–Gromov on open facet interiors plus density of regular facet
     points in $\partial P$.
3. **Polyhedral Tangent Cone, Spherical Vertex Link & Crofton Bound**
   (`polytopeTangentCone`, `sphericalVertexLink`, `equatorSphere`, `thm_tangentCone_crofton_link`,
   `thm_boundary_bishopGromov_vertex_cone`):
   proves $\mathcal{H}^{d-2}(\Sigma_v(\partial P)) \le \mathcal{H}^{d-2}(S^{d-2}) =
   (d - 1)\omega_{d-1}$ via $O(d)$-invariant integration over great circles on $S^{d-1}$ and
   deduces equation `eq:bg-cone-density` for every vertex $v \in V(P)$ and $\rho > 0$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric Topology Module
open scoped ENNReal NNReal BigOperators RealInnerProductSpace unitInterval

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper (`T0`) and Euclidean Unit Ball Volume $\omega_m$ -/

-- tier: T0
theorem crofton_two_mul_le_iff {a b c : ℝ} (hc : 0 < c)
    (h : 2 * c * a ≤ 2 * c * b) : a ≤ b := by
  nlinarith

/-- Volume $\omega_m = \operatorname{vol}(B_{\mathbb{R}^m}(0, 1))$ of the open unit Euclidean ball
in $\mathbb{R}^m$. -/
def unitBallVolume (m : ℕ) : ℝ :=
  (MeasureTheory.volume (Metric.ball (0 : Euc m) 1)).toReal

/-- Strict positivity $0 < \omega_m$ for every dimension $m \in \mathbb{N}$. -/
theorem unitBallVolume_pos (m : ℕ) : 0 < unitBallVolume m := by
  unfold unitBallVolume
  exact ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc m) one_pos).ne'
    measure_ball_lt_top.ne

/-- Alias of `unitBallVolume_pos` under `1 ≤ m`. -/
theorem unitBallVolume_pos_of_one_le {m : ℕ} (_hm : 1 ≤ m) : 0 < unitBallVolume m :=
  unitBallVolume_pos m

/-- `ENNReal.ofReal (unitBallVolume m)` recovers `volume (ball (0 : Euc m) 1)`. -/
theorem ennreal_ofReal_unitBallVolume (m : ℕ) :
    ENNReal.ofReal (unitBallVolume m) = MeasureTheory.volume (Metric.ball (0 : Euc m) 1) :=
  ENNReal.ofReal_toReal measure_ball_lt_top.ne

/-- Closed balls in any `m`-dimensional inner-product space (`1 ≤ m`) have Haar volume
$\omega_m r^m$ for $r \ge 0$. -/
private theorem volume_closedBall_eq_unitBallVolume_mul_pow {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} (hm : 1 ≤ m) (hdim : finrank ℝ E = m)
    (x : E) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure E) (Metric.closedBall x r) =
      ENNReal.ofReal (unitBallVolume m * r ^ m) := by
  have hpos : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  let φ : E ≃ₗᵢ[ℝ] Euc m :=
    (stdOrthonormalBasis ℝ E).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim))
  have hball : (volume : Measure E) (Metric.ball 0 1) =
      ENNReal.ofReal (unitBallVolume m) := by
    rw [ennreal_ofReal_unitBallVolume, ← φ.measurePreserving.map_eq,
      Measure.map_apply φ.continuous.measurable measurableSet_ball]
    congr 1
    ext y
    simp [Metric.mem_ball, dist_zero_right]
  rw [Measure.addHaar_closedBall volume x hr, hdim, hball,
    ← ENNReal.ofReal_mul (pow_nonneg hr m), mul_comm]

/-! ### 2. Strict Ball-Measure Positivity and Smooth Relative Bishop–Gromov on $M_\beta$ -/

section BishopGromov

variable {d : ℕ} (P : ConvexPolytope d)

/-- Strict positivity of `(boundaryHausdorffMeasure P (Metric.closedBall x r)).toReal` (`2 ≤ d`).
-/
theorem boundaryHausdorffMeasure_closedBall_pos_of_two_le (hd : 2 ≤ d)
    (x : BoundaryPoint P) {r : ℝ} (hr : 0 < r) :
    0 < (boundaryHausdorffMeasure P (Metric.closedBall x r)).toReal := by
  have := boundaryHausdorffMeasure_isOpenPosMeasure P hd
  have hpos : 0 < boundaryHausdorffMeasure P (Metric.closedBall x r) :=
    lt_of_lt_of_le (Metric.measure_ball_pos (boundaryHausdorffMeasure P) x hr)
      (measure_mono Metric.ball_subset_closedBall)
  have hlt : boundaryHausdorffMeasure P (Metric.closedBall x r) < ∞ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (boundaryArea_lt_top P hd)
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

/-- Strict positivity of `(boundaryHausdorffMeasure P (Metric.closedBall x r)).toReal` (`3 ≤ d`).
-/
theorem boundaryHausdorffMeasure_closedBall_pos (hd : 3 ≤ d)
    (x : BoundaryPoint P) {r : ℝ} (hr : 0 < r) :
    0 < (boundaryHausdorffMeasure P (Metric.closedBall x r)).toReal :=
  boundaryHausdorffMeasure_closedBall_pos_of_two_le P (by omega) x hr

/-- Strict positivity of `(boundaryMeasure P (Metric.closedBall x r)).toReal` (`2 ≤ d`). -/
theorem boundaryMeasure_closedBall_pos_of_two_le (hd : 2 ≤ d)
    (x : BoundaryPoint P) {r : ℝ} (hr : 0 < r) :
    0 < (boundaryMeasure P (Metric.closedBall x r)).toReal := by
  have := isOpenPosMeasure_boundaryMeasure P hd
  have := isProbabilityMeasure_boundaryMeasure P hd
  have hpos : 0 < boundaryMeasure P (Metric.closedBall x r) :=
    lt_of_lt_of_le (Metric.measure_ball_pos (boundaryMeasure P) x hr)
      (measure_mono Metric.ball_subset_closedBall)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top (boundaryMeasure P) _)

/-- **Strict Closed-Ball Measure Positivity (`boundaryMeasure_closedBall_pos`)**:
$0 < \mu(B_{\partial P}(x, r))$ for every $x \in \partial P$ and $r > 0$ (`3 ≤ d`). -/
theorem boundaryMeasure_closedBall_pos (hd : 3 ≤ d)
    (x : BoundaryPoint P) {r : ℝ} (hr : 0 < r) :
    0 < (boundaryMeasure P (Metric.closedBall x r)).toReal :=
  boundaryMeasure_closedBall_pos_of_two_le P (by omega) x hr

/-- Single-step Brunn–Minkowski / Bishop–Gromov ball contraction on `SmoothBoundary` (`M_β`) via
`smoothBoundary_dynamicCurvatureDimension_zero`: for `0 < r < R` and `0 < δ < r / 2`,
`((r - 2 * δ) / R) ^ (d - 1) * μ_β(B(x, R)) ≤ μ_β(B(x, r))`. -/
private theorem smoothBoundary_closedBall_delta_step (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (x : SmoothBoundary P hd β hβ)
    {r R δ : ℝ} (hr : 0 < r) (hrR : r < R) (hδ0 : 0 < δ) (hδr : 2 * δ < r) :
    ((r - 2 * δ) / R) ^ (d - 1) *
        (smoothBoundaryMeasure P hd β hβ (Metric.closedBall x R)).toReal ≤
      (smoothBoundaryMeasure P hd β hβ (Metric.closedBall x r)).toReal := by
  set m := smoothBoundaryMeasure P hd β hβ
  have hm_open : m.IsOpenPosMeasure := isOpenPosMeasure_smoothBoundaryMeasure P hd β hβ
  have hR_pos : 0 < R := hr.trans hrR
  set N : ℝ := (d : ℝ) - 1
  have hN_eq_nat : N = ((d - 1 : ℕ) : ℝ) := by
    dsimp only [N]
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hN_ge1 : 1 ≤ N := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [N]
    linarith
  have hN_pos : 0 < N := zero_lt_one.trans_le hN_ge1
  set A₀ : Set (SmoothBoundary P hd β hβ) := Metric.closedBall x δ
  set A₁ : Set (SmoothBoundary P hd β hβ) := Metric.closedBall x R
  have hA₀_pos : m A₀ ≠ 0 :=
    (lt_of_lt_of_le (Metric.measure_ball_pos m x hδ0)
      (measure_mono Metric.ball_subset_closedBall)).ne'
  have hA₁_pos : m A₁ ≠ 0 :=
    (lt_of_lt_of_le (Metric.measure_ball_pos m x hR_pos)
      (measure_mono Metric.ball_subset_closedBall)).ne'
  have hA₀_top : m A₀ ≠ ∞ := measure_ne_top m A₀
  have hA₁_top : m A₁ ≠ ∞ := measure_ne_top m A₁
  have hprob₀ : IsProbabilityMeasure ((m A₀)⁻¹ • m.restrict A₀) :=
    cond_isProbabilityMeasure_of_finite hA₀_pos hA₀_top
  have hprob₁ : IsProbabilityMeasure ((m A₁)⁻¹ • m.restrict A₁) :=
    cond_isProbabilityMeasure_of_finite hA₁_pos hA₁_top
  let μ₀ : ProbabilityMeasure (SmoothBoundary P hd β hβ) := ⟨(m A₀)⁻¹ • m.restrict A₀, hprob₀⟩
  let μ₁ : ProbabilityMeasure (SmoothBoundary P hd β hβ) := ⟨(m A₁)⁻¹ • m.restrict A₁, hprob₁⟩
  have hac₀ : (μ₀ : Measure _) ≪ (SmoothBoundaryMMS P hd β hβ).reference := by
    rw [reference_smoothBoundaryMMS]
    exact Measure.AbsolutelyContinuous.smul_left Measure.restrict_le_self.absolutelyContinuous _
  have hac₁ : (μ₁ : Measure _) ≪ (SmoothBoundaryMMS P hd β hβ).reference := by
    rw [reference_smoothBoundaryMMS]
    exact Measure.AbsolutelyContinuous.smul_left Measure.restrict_le_self.absolutelyContinuous _
  have hdyn := (TauCeti.MetricMeasureSpace.dynamicCurvatureDimension_zero_iff hN_pos).mp
    (smoothBoundary_dynamicCurvatureDimension_zero P hd hβ)
  obtain ⟨η, hη_opt, hη_renyi⟩ := hdyn.2 hac₀ hac₁
    isBounded_of_compactSpace isBounded_of_compactSpace
  set t_val : ℝ := (r - 2 * δ) / R
  have ht0 : 0 < t_val := div_pos (by linarith) hR_pos
  have ht1 : t_val < 1 := (div_lt_one hR_pos).mpr (by linarith)
  let t : unitInterval := ⟨t_val, ht0.le, ht1.le⟩
  have hren := hη_renyi t N le_rfl
  rw [reference_smoothBoundaryMMS] at hren
  have hη_prob : IsProbabilityMeasure η := hη_opt.isProbabilityMeasure
  have hmarg0 : η.timeMarginal 0 = (μ₀ : Measure _) := hη_opt.timeMarginal_zero
  have hmarg1 : η.timeMarginal 1 = (μ₁ : Measure _) := hη_opt.timeMarginal_one
  -- Almost every geodesic path in `η` starts in `A₀`, ends in `A₁`, and lies in `closedBall x r`
  -- at time `t`:
  have hae0 : ∀ᵐ γ ∂η, γ 0 ∈ A₀ := by
    rw [ae_iff]
    have h0_eq : η {γ : C(unitInterval, SmoothBoundary P hd β hβ) | γ 0 ∈ A₀ᶜ} =
        (η.timeMarginal 0) A₀ᶜ :=
      (Measure.timeMarginal_apply η 0 measurableSet_closedBall.compl).symm
    have hpre : {γ : C(unitInterval, SmoothBoundary P hd β hβ) | ¬ γ 0 ∈ A₀} =
        {γ : C(unitInterval, SmoothBoundary P hd β hβ) | γ 0 ∈ A₀ᶜ} := rfl
    rw [hpre, h0_eq, hmarg0]
    change ((m A₀)⁻¹ • m.restrict A₀) A₀ᶜ = 0
    rw [smul_apply, Measure.restrict_apply (s := A₀) measurableSet_closedBall.compl,
      compl_inter_self, measure_empty, smul_zero]
  have hae1 : ∀ᵐ γ ∂η, γ 1 ∈ A₁ := by
    rw [ae_iff]
    have h1_eq : η {γ : C(unitInterval, SmoothBoundary P hd β hβ) | γ 1 ∈ A₁ᶜ} =
        (η.timeMarginal 1) A₁ᶜ :=
      (Measure.timeMarginal_apply η 1 measurableSet_closedBall.compl).symm
    have hpre : {γ : C(unitInterval, SmoothBoundary P hd β hβ) | ¬ γ 1 ∈ A₁} =
        {γ : C(unitInterval, SmoothBoundary P hd β hβ) | γ 1 ∈ A₁ᶜ} := rfl
    rw [hpre, h1_eq, hmarg1]
    change ((m A₁)⁻¹ • m.restrict A₁) A₁ᶜ = 0
    rw [smul_apply, Measure.restrict_apply (s := A₁) measurableSet_closedBall.compl,
      compl_inter_self, measure_empty, smul_zero]
  have hae_t : ∀ᵐ γ ∂η, γ t ∈ Metric.closedBall x r := by
    filter_upwards [hη_opt.ae_mem_geodesicPaths, hae0, hae1] with γ hgeo h0 h1
    have hd0 : dist (γ 0) x ≤ δ := mem_closedBall.mp h0
    have hd1 : dist (γ 1) x ≤ R := mem_closedBall.mp h1
    have hstep : dist (γ 0) (γ t) = t_val * dist (γ 0) (γ 1) := by
      have hg := TauCeti.mem_geodesicPaths_iff.mp hgeo 0 t
      have habs : |((0 : unitInterval) : ℝ) - (t : ℝ)| = t_val := by
        change |0 - t_val| = t_val
        rw [zero_sub, abs_neg, abs_of_pos ht0]
      rwa [habs] at hg
    have hd01 : dist (γ 0) (γ 1) ≤ δ + R :=
      (dist_triangle (γ 0) x (γ 1)).trans (add_le_add hd0 (by rwa [dist_comm]))
    rw [mem_closedBall, dist_comm]
    calc dist x (γ t)
        ≤ dist x (γ 0) + dist (γ 0) (γ t) := dist_triangle x (γ 0) (γ t)
      _ = dist (γ 0) x + t_val * dist (γ 0) (γ 1) := by rw [dist_comm x (γ 0), hstep]
      _ ≤ δ + t_val * (δ + R) := add_le_add hd0 (mul_le_mul_of_nonneg_left hd01 ht0.le)
      _ = (1 + t_val) * δ + (r - 2 * δ) := by
          have : t_val * R = r - 2 * δ := div_mul_cancel₀ _ hR_pos.ne'
          linarith
      _ ≤ r := by nlinarith
  have hsupp_t : (η.timeMarginal t) (Metric.closedBall x r)ᶜ = 0 := by
    rw [Measure.timeMarginal_apply η t measurableSet_closedBall.compl]
    exact ae_iff.mp hae_t
  have hmarg_t_univ : (η.timeMarginal t) Set.univ = 1 := measure_univ
  have hlow := TauCeti.neg_rpow_mul_rpow_le_renyiEntropy (m := m) (μ := η.timeMarginal t)
    hN_ge1 hsupp_t
  rw [hmarg_t_univ, ENNReal.one_rpow, mul_one] at hlow
  have hS0 : TauCeti.renyiEntropy N m (μ₀ : Measure _) = -((m A₀ ^ N⁻¹ : ℝ≥0∞) : EReal) :=
    TauCeti.renyiEntropy_smul_restrict measurableSet_closedBall hA₀_pos hA₀_top
  have hS1 : TauCeti.renyiEntropy N m (μ₁ : Measure _) = -((m A₁ ^ N⁻¹ : ℝ≥0∞) : EReal) :=
    TauCeti.renyiEntropy_smul_restrict measurableSet_closedBall hA₁_pos hA₁_top
  rw [hS0, hS1] at hren
  have h1mt_cast : ((1 - (t : ℝ) : ℝ) : EReal) = ((1 - t_val : ℝ) : EReal) := rfl
  have ht_cast : ((t : ℝ) : EReal) = (t_val : EReal) := rfl
  rw [h1mt_cast, ht_cast,
    ← EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (by linarith) ht0.le] at hren
  have hcomb := EReal.coe_ennreal_le_coe_ennreal_iff.mp
    (EReal.neg_le_neg_iff.mp (hlow.trans hren))
  have ht_le_rpow : ENNReal.ofReal t_val * (m A₁) ^ N⁻¹ ≤
      (m (Metric.closedBall x r)) ^ N⁻¹ :=
    le_add_self.trans hcomb
  have hpow_le := ENNReal.rpow_le_rpow ht_le_rpow hN_pos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hN_pos.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hN_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one,
    hN_eq_nat, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow ht0.le] at hpow_le
  have hfin_rhs : m (Metric.closedBall x r) ≠ ∞ := measure_ne_top m _
  have htoReal := ENNReal.toReal_mono hfin_rhs hpow_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht0.le _)] at htoReal

/-- **Smooth Relative Bishop–Gromov on `SmoothBoundary` (`M_β`)**:
for every `x : SmoothBoundary P hd β hβ` (`3 ≤ d`) and `0 < r ≤ R`,
`μ_β(B(x, R)) ≤ (R / r) ^ (d - 1) * μ_β(B(x, r))`. -/
private theorem smoothBoundary_relative_bishopGromov (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (x : SmoothBoundary P hd β hβ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (smoothBoundaryMeasure P hd β hβ (Metric.closedBall x R)).toReal ≤
      (R / r) ^ (d - 1) *
        (smoothBoundaryMeasure P hd β hβ (Metric.closedBall x r)).toReal := by
  rcases hrR.eq_or_lt with rfl | hlt
  · rw [div_self hr.ne', one_pow, one_mul]
  · have hR_pos : 0 < R := hr.trans hlt
    -- Pass `δ_k = r / (4 * (k + 1)) → 0` in `smoothBoundary_closedBall_delta_step`:
    let δ_seq : ℕ → ℝ := fun k ↦ r / (4 * ((k : ℝ) + 1))
    have hδ_zero : Tendsto δ_seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (4 : ℝ) * ((k : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [δ_seq, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
    have hstep : ∀ k : ℕ,
        ((r - 2 * δ_seq k) / R) ^ (d - 1) *
            (smoothBoundaryMeasure P hd β hβ (Metric.closedBall x R)).toReal ≤
          (smoothBoundaryMeasure P hd β hβ (Metric.closedBall x r)).toReal := by
      intro k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hδ0 : 0 < δ_seq k := div_pos hr (by positivity)
      have hδr : 2 * δ_seq k < r := by
        dsimp only [δ_seq]
        have hden : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith
      exact smoothBoundary_closedBall_delta_step P hd hβ x hr hlt hδ0 hδr
    have htend : Tendsto
        (fun k : ℕ ↦ ((r - 2 * δ_seq k) / R) ^ (d - 1) *
          (smoothBoundaryMeasure P hd β hβ (Metric.closedBall x R)).toReal)
        atTop
        (𝓝 ((r / R) ^ (d - 1) *
          (smoothBoundaryMeasure P hd β hβ (Metric.closedBall x R)).toReal)) := by
      have hlin : Tendsto (fun k : ℕ ↦ (r - 2 * δ_seq k) / R) atTop (𝓝 (r / R)) := by
        simpa using ((tendsto_const_nhds.sub (hδ_zero.const_mul 2)).div_const R)
      exact (hlin.pow (d - 1)).mul_const _
    have hlim := le_of_tendsto htend (Eventually.of_forall hstep)
    have hrR_pos : 0 < (r / R) ^ (d - 1) := pow_pos (div_pos hr hR_pos) (d - 1)
    have hinv : ((r / R) ^ (d - 1))⁻¹ = (R / r) ^ (d - 1) := by
      rw [← inv_pow, inv_div]
    calc (smoothBoundaryMeasure P hd β hβ (Metric.closedBall x R)).toReal
        = ((r / R) ^ (d - 1))⁻¹ *
            ((r / R) ^ (d - 1) *
              (smoothBoundaryMeasure P hd β hβ (Metric.closedBall x R)).toReal) := by
          rw [← mul_assoc, inv_mul_cancel₀ hrR_pos.ne', one_mul]
      _ ≤ ((r / R) ^ (d - 1))⁻¹ *
            (smoothBoundaryMeasure P hd β hβ (Metric.closedBall x r)).toReal :=
          mul_le_mul_of_nonneg_left hlim (inv_nonneg.mpr hrR_pos.le)
      _ = (R / r) ^ (d - 1) *
            (smoothBoundaryMeasure P hd β hβ (Metric.closedBall x r)).toReal := by
          rw [hinv]

/-! ### 3. Limit $\beta \to \infty$ Relative and Absolute Bishop–Gromov on `BoundaryPoint P` -/

/-- Helper comparing `(boundaryMeasure P A).toReal` and `(smoothBoundaryMeasure P hd β hβ B).toReal`
via $L^1(S^{d-1})$ probability-density convergence whenever the sphere preimages satisfy
`e_P ⁻¹' A ⊆ e_β ⁻¹' B`. -/
private theorem boundaryMeasure_toReal_le_smoothBoundaryMeasure_add_l1 (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) {A : Set (BoundaryPoint P)}
    {B : Set (SmoothBoundary P hd β hβ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : polytopeRadialHomeomorph P (by omega) ⁻¹' A ⊆ smoothBoundaryMap P hd β hβ ⁻¹' B) :
    (boundaryMeasure P A).toReal ≤
      (smoothBoundaryMeasure P hd β hβ B).toReal +
        ∫ u, |smoothProbDensityTotal P hd β u - polytopeProbDensity P (by omega) u|
          ∂sphereRoundVolume d := by
  have hd2 : 2 ≤ d := by omega
  set volS := sphereRoundVolume d
  have hemb_P := (polytopeRadialHomeomorph P hd2).measurableEmbedding
  have hemb_β : MeasurableEmbedding (smoothBoundaryMap P hd β hβ) :=
    TauCeti.WithMetric.measurableEmbedding_toWithMetric (smoothMetric P (by omega) β hβ)
  set S_P := polytopeRadialHomeomorph P hd2 ⁻¹' A
  set S_β := smoothBoundaryMap P hd β hβ ⁻¹' B
  have hSP_meas : MeasurableSet S_P := hA.preimage hemb_P.measurable
  have hSβ_meas : MeasurableSet S_β := hB.preimage hemb_β.measurable
  have hint_β : Integrable (smoothProbDensity P hd β hβ) volS :=
    (continuous_const.mul
      (continuous_smoothJacobian P (by omega) hβ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_P : Integrable (polytopeProbDensity P hd2) volS := by
    refine Integrable.mono'
      (integrable_const ((boundaryArea P).toReal⁻¹ *
        (boundaryCircumradius P ^ d / boundaryInradius P)))
      ((measurable_const.mul (measurable_polytopeJacobian P hd2))).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hnn : 0 ≤ polytopeProbDensity P hd2 u :=
      mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (polytopeJacobian_nonneg P hd2 u)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (polytopeJacobian_le P hd2 u)
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hP_eq : (boundaryMeasure P A).toReal = ∫ u in S_P, polytopeProbDensity P hd2 u ∂volS := by
    rw [boundaryMeasure_eq_map_withDensity_polytopeProbDensity P hd2,
      Measure.map_apply hemb_P.measurable hA, withDensity_apply _ hSP_meas]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun u ↦
        mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (polytopeJacobian_nonneg P hd2 u))
      hint_P.integrableOn.aestronglyMeasurable).symm
  have hβ_eq : (smoothBoundaryMeasure P hd β hβ B).toReal =
      ∫ u in S_β, smoothProbDensity P hd β hβ u ∂volS := by
    rw [smoothBoundaryMeasure_eq_map_withDensity_smoothProbDensity P hd hβ,
      Measure.map_apply hemb_β.measurable hB, withDensity_apply _ hSβ_meas]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun u ↦
        mul_nonneg (inv_nonneg.mpr (smoothArea_pos P hd β hβ).le)
          (smoothJacobian_pos P (by omega) hβ u).le)
      hint_β.integrableOn.aestronglyMeasurable).symm
  rw [hP_eq, hβ_eq]
  have hpt : ∀ u, polytopeProbDensity P hd2 u ≤
      smoothProbDensity P hd β hβ u +
        |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u| := fun u ↦ by
    simp only [smoothProbDensityTotal, dite_eq_left hβ]
    linarith [neg_abs_le (smoothProbDensity P hd β hβ u - polytopeProbDensity P hd2 u)]
  have hint_diff : Integrable
      (fun u ↦ |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u|) volS := by
    have hfn : (fun u ↦ |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u|) =
        fun u ↦ |smoothProbDensity P hd β hβ u - polytopeProbDensity P hd2 u| :=
      funext fun u ↦ by simp [smoothProbDensityTotal, dite_eq_left hβ]
    rw [hfn]
    exact (hint_β.sub hint_P).norm
  calc ∫ u in S_P, polytopeProbDensity P hd2 u ∂volS
      ≤ ∫ u in S_P, (smoothProbDensity P hd β hβ u +
          |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u|) ∂volS :=
        setIntegral_mono hint_P.integrableOn (hint_β.add hint_diff).integrableOn hpt
    _ = (∫ u in S_P, smoothProbDensity P hd β hβ u ∂volS) +
          ∫ u in S_P, |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u| ∂volS :=
        integral_add hint_β.integrableOn hint_diff.integrableOn
    _ ≤ (∫ u in S_β, smoothProbDensity P hd β hβ u ∂volS) +
          ∫ u, |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u| ∂volS := by
        refine add_le_add ?_ ?_
        · exact setIntegral_mono_set hint_β.integrableOn
            (Eventually.of_forall fun u ↦
              mul_nonneg (inv_nonneg.mpr (smoothArea_pos P hd β hβ).le)
                (smoothJacobian_pos P (by omega) hβ u).le)
            (Eventually.of_forall hsub)
        · conv_rhs => rw [← Measure.restrict_univ (μ := volS)]
          exact setIntegral_mono_set hint_diff.integrableOn
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun u _ ↦ mem_univ u)

/-- Symmetric helper comparing `(smoothBoundaryMeasure P hd β hβ B).toReal` and
`(boundaryMeasure P A).toReal` whenever `e_β ⁻¹' B ⊆ e_P ⁻¹' A`. -/
private theorem smoothBoundaryMeasure_toReal_le_boundaryMeasure_add_l1 (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) {B : Set (SmoothBoundary P hd β hβ)}
    {A : Set (BoundaryPoint P)} (hB : MeasurableSet B) (hA : MeasurableSet A)
    (hsub : smoothBoundaryMap P hd β hβ ⁻¹' B ⊆ polytopeRadialHomeomorph P (by omega) ⁻¹' A) :
    (smoothBoundaryMeasure P hd β hβ B).toReal ≤
      (boundaryMeasure P A).toReal +
        ∫ u, |smoothProbDensityTotal P hd β u - polytopeProbDensity P (by omega) u|
          ∂sphereRoundVolume d := by
  have hd2 : 2 ≤ d := by omega
  set volS := sphereRoundVolume d
  have hemb_P := (polytopeRadialHomeomorph P hd2).measurableEmbedding
  have hemb_β : MeasurableEmbedding (smoothBoundaryMap P hd β hβ) :=
    TauCeti.WithMetric.measurableEmbedding_toWithMetric (smoothMetric P (by omega) β hβ)
  set S_P := polytopeRadialHomeomorph P hd2 ⁻¹' A
  set S_β := smoothBoundaryMap P hd β hβ ⁻¹' B
  have hSP_meas : MeasurableSet S_P := hA.preimage hemb_P.measurable
  have hSβ_meas : MeasurableSet S_β := hB.preimage hemb_β.measurable
  have hint_β : Integrable (smoothProbDensity P hd β hβ) volS :=
    (continuous_const.mul
      (continuous_smoothJacobian P (by omega) hβ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_P : Integrable (polytopeProbDensity P hd2) volS := by
    refine Integrable.mono'
      (integrable_const ((boundaryArea P).toReal⁻¹ *
        (boundaryCircumradius P ^ d / boundaryInradius P)))
      ((measurable_const.mul (measurable_polytopeJacobian P hd2))).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hnn : 0 ≤ polytopeProbDensity P hd2 u :=
      mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (polytopeJacobian_nonneg P hd2 u)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (polytopeJacobian_le P hd2 u)
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hP_eq : (boundaryMeasure P A).toReal = ∫ u in S_P, polytopeProbDensity P hd2 u ∂volS := by
    rw [boundaryMeasure_eq_map_withDensity_polytopeProbDensity P hd2,
      Measure.map_apply hemb_P.measurable hA, withDensity_apply _ hSP_meas]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun u ↦
        mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (polytopeJacobian_nonneg P hd2 u))
      hint_P.integrableOn.aestronglyMeasurable).symm
  have hβ_eq : (smoothBoundaryMeasure P hd β hβ B).toReal =
      ∫ u in S_β, smoothProbDensity P hd β hβ u ∂volS := by
    rw [smoothBoundaryMeasure_eq_map_withDensity_smoothProbDensity P hd hβ,
      Measure.map_apply hemb_β.measurable hB, withDensity_apply _ hSβ_meas]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun u ↦
        mul_nonneg (inv_nonneg.mpr (smoothArea_pos P hd β hβ).le)
          (smoothJacobian_pos P (by omega) hβ u).le)
      hint_β.integrableOn.aestronglyMeasurable).symm
  rw [hP_eq, hβ_eq]
  have hpt : ∀ u, smoothProbDensity P hd β hβ u ≤
      polytopeProbDensity P hd2 u +
        |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u| := fun u ↦ by
    simp only [smoothProbDensityTotal, dite_eq_left hβ]
    linarith [le_abs_self (smoothProbDensity P hd β hβ u - polytopeProbDensity P hd2 u)]
  have hint_diff : Integrable
      (fun u ↦ |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u|) volS := by
    have hfn : (fun u ↦ |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u|) =
        fun u ↦ |smoothProbDensity P hd β hβ u - polytopeProbDensity P hd2 u| :=
      funext fun u ↦ by simp [smoothProbDensityTotal, dite_eq_left hβ]
    rw [hfn]
    exact (hint_β.sub hint_P).norm
  calc ∫ u in S_β, smoothProbDensity P hd β hβ u ∂volS
      ≤ ∫ u in S_β, (polytopeProbDensity P hd2 u +
          |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u|) ∂volS :=
        setIntegral_mono hint_β.integrableOn (hint_P.add hint_diff).integrableOn hpt
    _ = (∫ u in S_β, polytopeProbDensity P hd2 u ∂volS) +
          ∫ u in S_β, |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u| ∂volS :=
        integral_add hint_P.integrableOn hint_diff.integrableOn
    _ ≤ (∫ u in S_P, polytopeProbDensity P hd2 u ∂volS) +
          ∫ u, |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u| ∂volS := by
        refine add_le_add ?_ ?_
        · exact setIntegral_mono_set hint_P.integrableOn
            (Eventually.of_forall fun u ↦
              mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (polytopeJacobian_nonneg P hd2 u))
            (Eventually.of_forall hsub)
        · conv_rhs => rw [← Measure.restrict_univ (μ := volS)]
          exact setIntegral_mono_set hint_diff.integrableOn
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun u _ ↦ mem_univ u)

/-- **Relative Bishop–Gromov on Polytope Boundaries (`thm_boundary_bishopGromov_relative`)**:
for every full-dimensional compact convex $d$-polytope `P` (`3 ≤ d`), every `x : BoundaryPoint P`,
and `0 < r ≤ R`,
$$\frac{\mu(B_{\partial P}(x, R))}{\mu(B_{\partial P}(x, r))}
  \le \left(\frac{R}{r}\right)^{d - 1}.$$
-/
theorem thm_boundary_bishopGromov_relative (hd : 3 ≤ d) (x : BoundaryPoint P)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (boundaryMeasure P (Metric.closedBall x R)).toReal /
        (boundaryMeasure P (Metric.closedBall x r)).toReal ≤
      (R / r) ^ (d - 1) := by
  have hd2 : 2 ≤ d := by omega
  have hmr_pos : 0 < (boundaryMeasure P (Metric.closedBall x r)).toReal :=
    boundaryMeasure_closedBall_pos P hd x hr
  rw [div_le_iff₀ hmr_pos]
  -- First prove for every `0 < ε < r` by passing `β → ∞`, then send `ε_k = r / (2 * (k + 1)) → 0`:
  have heps_step : ∀ {ε : ℝ}, 0 < ε → ε < r →
      (boundaryMeasure P (Metric.closedBall x R)).toReal ≤
        ((R + ε) / (r - ε)) ^ (d - 1) *
          (boundaryMeasure P (Metric.closedBall x r)).toReal := by
    intro ε hε hεr
    let u_x : SmoothSphere d := (polytopeRadialHomeomorph P hd2).symm x
    have hux_eq : polytopeRadialHomeomorph P hd2 u_x = x :=
      (polytopeRadialHomeomorph P hd2).apply_symm_apply x
    set I_err : ℝ → ℝ := fun β ↦
      ∫ u, |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u| ∂sphereRoundVolume d
    have hI_zero : Tendsto I_err atTop (𝓝 0) :=
      tendsto_l1_smoothProbDensity_polytopeProbDensity P hd
    have hδ_zero : Tendsto (fun β : ℝ ↦ smoothDistErrorConst P * smoothEps P β) atTop (𝓝 0) := by
      simpa only [mul_zero] using (smoothEps_tendsto_zero P).const_mul (smoothDistErrorConst P)
    have hev_δ : ∀ᶠ β : ℝ in atTop, smoothDistErrorConst P * smoothEps P β < ε :=
      hδ_zero.eventually (Iio_mem_nhds hε)
    set Q_ε : ℝ := ((R + ε) / (r - ε)) ^ (d - 1)
    have hQ_nn : 0 ≤ Q_ε := pow_nonneg (div_nonneg (by linarith) (by linarith)) _
    have hev_ineq : ∀ᶠ β : ℝ in atTop,
        (boundaryMeasure P (Metric.closedBall x R)).toReal - I_err β ≤
          Q_ε * ((boundaryMeasure P (Metric.closedBall x r)).toReal + I_err β) := by
      filter_upwards [eventually_gt_atTop (smoothBetaThreshold P), hev_δ] with β hβ hδ_lt
      let x_β := smoothBoundaryMap P hd β hβ u_x
      have hsub_R : polytopeRadialHomeomorph P hd2 ⁻¹' Metric.closedBall x R ⊆
          smoothBoundaryMap P hd β hβ ⁻¹' Metric.closedBall x_β (R + ε) := by
        intro u hu
        have hu_dist : dist (polytopeRadialHomeomorph P hd2 u) x ≤ R := mem_closedBall.mp hu
        have herr := abs_smoothDist_sub_boundaryDist_le P hd hβ u u_x
        rw [hux_eq] at herr
        rw [mem_preimage, mem_closedBall]
        linarith [(abs_le.mp herr).2]
      have hsub_r : smoothBoundaryMap P hd β hβ ⁻¹' Metric.closedBall x_β (r - ε) ⊆
          polytopeRadialHomeomorph P hd2 ⁻¹' Metric.closedBall x r := by
        intro u hu
        have hu_dist : dist (smoothBoundaryMap P hd β hβ u) x_β ≤ r - ε := mem_closedBall.mp hu
        have herr := abs_smoothDist_sub_boundaryDist_le P hd hβ u u_x
        rw [hux_eq] at herr
        rw [mem_preimage, mem_closedBall]
        linarith [(abs_le.mp herr).1]
      have h1 := boundaryMeasure_toReal_le_smoothBoundaryMeasure_add_l1 P hd hβ
        measurableSet_closedBall measurableSet_closedBall hsub_R
      have h2 := smoothBoundaryMeasure_toReal_le_boundaryMeasure_add_l1 P hd hβ
        measurableSet_closedBall measurableSet_closedBall hsub_r
      have hbg := smoothBoundary_relative_bishopGromov P hd hβ x_β
        (by linarith : 0 < r - ε) (by linarith : r - ε ≤ R + ε)
      dsimp only [Q_ε, I_err] at h1 h2 hbg ⊢
      have hmul2 := mul_le_mul_of_nonneg_left h2 hQ_nn
      linarith
    have hlim_lhs : Tendsto
        (fun β : ℝ ↦ (boundaryMeasure P (Metric.closedBall x R)).toReal - I_err β)
        atTop (𝓝 (boundaryMeasure P (Metric.closedBall x R)).toReal) := by
      simpa using tendsto_const_nhds.sub hI_zero
    have hlim_rhs : Tendsto
        (fun β : ℝ ↦ Q_ε * ((boundaryMeasure P (Metric.closedBall x r)).toReal + I_err β))
        atTop (𝓝 (Q_ε * (boundaryMeasure P (Metric.closedBall x r)).toReal)) := by
      simpa using (tendsto_const_nhds.add hI_zero).const_mul Q_ε
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev_ineq
  let ε_seq : ℕ → ℝ := fun k ↦ r / (2 * ((k : ℝ) + 1))
  have hε_zero : Tendsto ε_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (2 : ℝ) * ((k : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop zero_lt_two
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ε_seq, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
  have hseq_le : ∀ k : ℕ,
      (boundaryMeasure P (Metric.closedBall x R)).toReal ≤
        ((R + ε_seq k) / (r - ε_seq k)) ^ (d - 1) *
          (boundaryMeasure P (Metric.closedBall x r)).toReal := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hε0 : 0 < ε_seq k := div_pos hr (by positivity)
    have hεr : ε_seq k < r := by
      dsimp only [ε_seq]
      have hden : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
      rw [div_lt_iff₀ hden]
      nlinarith
    exact heps_step hε0 hεr
  have htend_rhs : Tendsto
      (fun k : ℕ ↦ ((R + ε_seq k) / (r - ε_seq k)) ^ (d - 1) *
        (boundaryMeasure P (Metric.closedBall x r)).toReal)
      atTop
      (𝓝 ((R / r) ^ (d - 1) * (boundaryMeasure P (Metric.closedBall x r)).toReal)) := by
    have hquot : Tendsto (fun k : ℕ ↦ (R + ε_seq k) / (r - ε_seq k)) atTop (𝓝 (R / r)) := by
      have hnum : Tendsto (fun k : ℕ ↦ R + ε_seq k) atTop (𝓝 R) := by
        simpa using tendsto_const_nhds.add hε_zero
      have hden : Tendsto (fun k : ℕ ↦ r - ε_seq k) atTop (𝓝 r) := by
        simpa using tendsto_const_nhds.sub hε_zero
      exact hnum.div hden hr.ne'
    exact (hquot.pow (d - 1)).mul_const _
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs (Eventually.of_forall hseq_le)

/-- Multiplicative Hausdorff-measure form of `thm_boundary_bishopGromov_relative` (`3 ≤ d`). -/
theorem thm_boundary_bishopGromov_relative_hausdorff (hd : 3 ≤ d) (x : BoundaryPoint P)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (boundaryHausdorffMeasure P (Metric.closedBall x R)).toReal ≤
      (R / r) ^ (d - 1) * (boundaryHausdorffMeasure P (Metric.closedBall x r)).toReal := by
  have hd2 : 2 ≤ d := by omega
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P hd2).ne' (boundaryArea_lt_top P hd2).ne
  have hA_top : boundaryArea P ≠ ∞ := (boundaryArea_lt_top P hd2).ne
  have hA_zero : boundaryArea P ≠ 0 := (boundaryArea_pos P hd2).ne'
  have hrel := thm_boundary_bishopGromov_relative P hd x hr hrR
  have hmr_pos : 0 < (boundaryMeasure P (Metric.closedBall x r)).toReal :=
    boundaryMeasure_closedBall_pos P hd x hr
  have hmul := (div_le_iff₀ hmr_pos).mp hrel
  have hscale : ∀ S : Set (BoundaryPoint P),
      (boundaryMeasure P S).toReal =
        (boundaryArea P).toReal⁻¹ * (boundaryHausdorffMeasure P S).toReal := fun S ↦ by
    rw [boundaryMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [hscale, hscale] at hmul
  have hmul_A := mul_le_mul_of_nonneg_left hmul hA_pos.le
  have hlhs : (boundaryArea P).toReal *
      ((boundaryArea P).toReal⁻¹ *
        (boundaryHausdorffMeasure P (Metric.closedBall x R)).toReal) =
      (boundaryHausdorffMeasure P (Metric.closedBall x R)).toReal := by
    field_simp [hA_pos.ne']
  have hrhs : (boundaryArea P).toReal *
      ((R / r) ^ (d - 1) *
        ((boundaryArea P).toReal⁻¹ *
          (boundaryHausdorffMeasure P (Metric.closedBall x r)).toReal)) =
      (R / r) ^ (d - 1) * (boundaryHausdorffMeasure P (Metric.closedBall x r)).toReal := by
    field_simp [hA_pos.ne']
  rwa [hlhs, hrhs] at hmul_A

/-- Exact Euclidean ball volume at an open facet-interior point `facetChartMap P hd1 F v₀`:
for small `r > 0`, `boundaryHausdorffMeasure P (closedBall x₀ r) = ω_{d-1} r^{d-1}`, so relative
Bishop–Gromov yields `boundaryHausdorffMeasure P (closedBall x₀ ρ) ≤ ω_{d-1} ρ^{d-1}` for all
`ρ > 0`. -/
private theorem boundaryHausdorffMeasure_closedBall_le_at_facetInterior (hd : 3 ≤ d)
    (F : P.Facet) {v₀ : (facetAffineSpan P F).direction} (hv₀ : v₀ ∈ facetInteriorDomain P F)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (boundaryHausdorffMeasure P
        (Metric.closedBall (facetChartMap P (by omega) F v₀) ρ)).toReal ≤
      unitBallVolume (d - 1) * ρ ^ (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set ψ_F := facetChartMap P hd1 F
  set x₀ := ψ_F v₀
  have : Nonempty (facetAffineSpan P F) := ⟨facetBasepoint P F⟩
  -- Open neighborhood of `x₀` disjoint from all other facets `G ≠ F`:
  let U_open : Set (BoundaryPoint P) := (⋃ G ∈ P.facets.erase F, facetSet P G)ᶜ
  have hU_open : IsOpen U_open :=
    (isClosed_biUnion_finset fun G _ ↦ isClosed_facetSet P G).isOpen_compl
  have hval₀ : x₀.val = facetEmbed P F v₀ ∧ x₀.val ∈ F.carrier := by
    have hv₀F : facetEmbed P F v₀ ∈ F.carrier :=
      interior_subset (s := facetEmbed P F ⁻¹' F.carrier) hv₀.1
    have hfr : facetEmbed P F v₀ ∈ frontier P.carrier := F.subset_frontier hv₀F
    have hv : x₀.val = facetEmbed P F v₀ := by
      dsimp only [x₀, ψ_F, facetChartMap]
      rw [dite_eq_left hfr]
    exact ⟨hv, hv ▸ hv₀F⟩
  have hx₀_U : x₀ ∈ U_open := by
    simp only [U_open, mem_compl_iff, mem_iUnion, facetSet, mem_ofPred_eq, not_exists]
    intro G hG hxG
    rw [hval₀.1] at hxG
    exact hv₀.2 (Set.mem_iUnion₂.mpr ⟨G, hG, hxG⟩)
  obtain ⟨r₁, hr₁, hball_U⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_U
  obtain ⟨r₂, hr₂, hball_Ω⟩ := Metric.isOpen_iff.mp (isOpen_facetInteriorDomain P F) v₀ hv₀
  set r := min ρ (min (r₁ / 2) (r₂ / 2))
  have hr : 0 < r := lt_min hρ (lt_min (half_pos hr₁) (half_pos hr₂))
  have hr_le_ρ : r ≤ ρ := min_le_left _ _
  have hr_lt_r₁ : r < r₁ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr₁)
  have hr_lt_r₂ : r < r₂ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hr₂)
  -- Show `closedBall x₀ r ⊆ facetSet P F` and its ambient image is `(v +ᵥ q₀) '' closedBall v₀ r`:
  have hcb_sub_F : Metric.closedBall x₀ r ⊆ facetSet P F := by
    intro x hx
    have hxU : x ∈ U_open :=
      hball_U (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hr_lt_r₁))
    obtain ⟨H, hH, hxH⟩ := Set.mem_iUnion₂.mp (biUnion_facetSet_eq_univ P ▸ mem_univ x)
    by_cases hHF : H = F
    · exact hHF ▸ hxH
    · exact (hxU (Set.mem_iUnion₂.mpr ⟨H, Finset.mem_erase.mpr ⟨hHF, hH⟩, hxH⟩)).elim
  have hval_cb_eq : BoundaryPoint.val '' Metric.closedBall x₀ r =
      (fun v : (facetAffineSpan P F).direction ↦
        ((v +ᵥ facetBasepoint P F : facetAffineSpan P F) : Euc d)) ''
        Metric.closedBall v₀ r := by
    ext z
    simp only [mem_image, Metric.mem_closedBall]
    constructor
    · rintro ⟨x, hx_le, rfl⟩
      have hxF : x.val ∈ F.carrier := hcb_sub_F (Metric.mem_closedBall.mpr hx_le)
      have hx_aff : x.val ∈ facetAffineSpan P F := subset_affineSpan ℝ F.carrier hxF
      let v : (facetAffineSpan P F).direction :=
        ⟨x.val -ᵥ (facetBasepoint P F : Euc d),
          AffineSubspace.vsub_mem_direction hx_aff (facetBasepoint P F).2⟩
      have hv_eq : ((v +ᵥ facetBasepoint P F : facetAffineSpan P F) : Euc d) = x.val := by
        change (x.val - (facetBasepoint P F : Euc d)) + (facetBasepoint P F : Euc d) = x.val
        exact sub_add_cancel _ _
      have hv_dist : dist v v₀ ≤ r := by
        rw [dist_eq_norm]
        have hdiff : (v - v₀ : (facetAffineSpan P F).direction).1 = x.val - x₀.val := by
          rw [Submodule.coe_sub, hval₀.1]
          dsimp only [v, facetEmbed]
          rw [vsub_eq_sub]
          abel
        have hn : ‖v - v₀‖ = ‖x.val - x₀.val‖ := by
          rw [← Submodule.norm_coe, hdiff]
        rw [hn, ← facet_segment_boundaryDist_eq_norm P hd2 F hxF hval₀.2]
        exact hx_le
      exact ⟨v, hv_dist, hv_eq⟩
    · rintro ⟨v, hv_le, rfl⟩
      have hv_Ω : v ∈ facetInteriorDomain P F :=
        hball_Ω (Metric.mem_ball.mpr (lt_of_le_of_lt hv_le hr_lt_r₂))
      have hvF : facetEmbed P F v ∈ F.carrier :=
        interior_subset (s := facetEmbed P F ⁻¹' F.carrier) hv_Ω.1
      have hfr : facetEmbed P F v ∈ frontier P.carrier := F.subset_frontier hvF
      let x : BoundaryPoint P := ⟨facetEmbed P F v, hfr⟩
      have hx_dist : dist x x₀ ≤ r := by
        rw [facet_segment_boundaryDist_eq_norm P hd2 F hvF hval₀.2, hval₀.1]
        change ‖((v : Euc d) + _) - ((v₀ : Euc d) + _)‖ ≤ r
        rw [add_sub_add_right_eq_sub, ← Submodule.coe_sub, Submodule.norm_coe, ← dist_eq_norm]
        exact hv_le
      exact ⟨x, hx_dist, rfl⟩
  have hdim : finrank ℝ (facetAffineSpan P F).direction = d - 1 := by
    rw [facetAffineSpan, direction_affineSpan]
    have := F.finrank_add_one
    omega
  have hvol_r : boundaryHausdorffMeasure P (Metric.closedBall x₀ r) =
      ENNReal.ofReal (unitBallVolume (d - 1) * r ^ (d - 1)) := by
    rw [boundaryHausdorffMeasure_facet_subset_eq_euc P hd2 F hcb_sub_F, hval_cb_eq]
    set S_aff := (fun v : (facetAffineSpan P F).direction ↦
      ((v +ᵥ facetBasepoint P F : facetAffineSpan P F) : Euc d)) '' Metric.closedBall v₀ r
    have hS_inter : S_aff ∩ (facetAffineSpan P F : Set (Euc d)) = S_aff := by
      refine inter_eq_left.mpr ?_
      rintro _ ⟨v, -, rfl⟩
      exact (v +ᵥ facetBasepoint P F).2
    have hvadd := AffineSubspace.volume_preimage_coe_vadd (facetAffineSpan P F)
      (facetBasepoint P F) S_aff
    rw [hS_inter, hdim] at hvadd
    have hpre : (fun v : (facetAffineSpan P F).direction ↦
        ((v +ᵥ facetBasepoint P F : facetAffineSpan P F) : Euc d)) ⁻¹' S_aff =
        Metric.closedBall v₀ r := by
      ext v
      simp only [S_aff, mem_preimage, mem_image]
      refine ⟨fun ⟨w, hw, hwv⟩ ↦ ?_, fun hv ↦ ⟨v, hv, rfl⟩⟩
      have hsub_eq : (w : Euc d) + (facetBasepoint P F : Euc d) =
          (v : Euc d) + (facetBasepoint P F : Euc d) := hwv
      have hweq : w = v := Subtype.ext (add_right_cancel hsub_eq)
      exact hweq ▸ hw
    rw [← hvadd, hpre]
    exact volume_closedBall_eq_unitBallVolume_mul_pow (by omega) hdim v₀ hr.le
  have hrel := thm_boundary_bishopGromov_relative_hausdorff P hd x₀ hr hr_le_ρ
  rw [hvol_r, ENNReal.toReal_ofReal (mul_nonneg (unitBallVolume_pos (d - 1)).le
    (pow_nonneg hr.le _))] at hrel
  have hcancel : (ρ / r) ^ (d - 1) * (unitBallVolume (d - 1) * r ^ (d - 1)) =
      unitBallVolume (d - 1) * ρ ^ (d - 1) := by
    rw [div_pow]
    field_simp [hr.ne']
  rwa [hcancel] at hrel

/-- **Absolute Bishop–Gromov on Polytope Boundaries (`thm_boundary_bishopGromov_absolute`)**:
for every full-dimensional compact convex $d$-polytope `P` (`3 ≤ d`), every `x : BoundaryPoint P`,
and `0 < ρ`,
$$\mathcal{H}^{d-1}\bigl(B_{\partial P}(x, \rho)\bigr) \le \omega_{d - 1}\,\rho^{d - 1}.$$
-/
theorem thm_boundary_bishopGromov_absolute (hd : 3 ≤ d) (x : BoundaryPoint P)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (boundaryHausdorffMeasure P (Metric.closedBall x ρ)).toReal ≤
      unitBallVolume (d - 1) * ρ ^ (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  -- Every open ball `ball x δ` (`δ > 0`) contains a regular facet-interior point!
  have hex_reg : ∀ {δ : ℝ}, 0 < δ →
      ∃ (F : P.Facet) (v₀ : (facetAffineSpan P F).direction),
        v₀ ∈ facetInteriorDomain P F ∧ dist (facetChartMap P hd1 F v₀) x < δ := by
    intro δ hδ
    have := boundaryHausdorffMeasure_isOpenPosMeasure P hd2
    have hpos : 0 < boundaryHausdorffMeasure P (Metric.ball x δ) :=
      Metric.measure_ball_pos (boundaryHausdorffMeasure P) x hδ
    rw [boundaryHausdorffMeasure_apply_eq_sum_facets P hd2 (Metric.ball x δ)] at hpos
    obtain ⟨F, hF, hF_pos⟩ : ∃ F ∈ P.facets,
        0 < boundaryHausdorffMeasure P (Metric.ball x δ ∩ facetSet P F) := by
      by_contra hall
      push Not at hall
      have h0 : ∑ F ∈ P.facets,
          boundaryHausdorffMeasure P (Metric.ball x δ ∩ facetSet P F) = 0 :=
        Finset.sum_eq_zero fun F hF ↦ nonpos_iff_eq_zero.mp (hall F hF)
      exact hpos.ne' h0
    -- Pull `Metric.ball x δ ∩ facetSet P F` back to `(facetAffineSpan P F).direction`:
    set A := facetAffineSpan P F
    have : Nonempty A := ⟨facetBasepoint P F⟩
    have hdim_span : finrank ℝ (affineSpan ℝ F.carrier).direction = d - 1 := by
      rw [direction_affineSpan]
      have := F.finrank_add_one
      omega
    have hdim : finrank ℝ A.direction = d - 1 := hdim_span
    rw [boundaryHausdorffMeasure_facet_subset_eq_euc P hd2 F inter_subset_right] at hF_pos
    have hinter_A : (BoundaryPoint.val '' (Metric.ball x δ ∩ facetSet P F)) ∩ (A : Set (Euc d)) =
        BoundaryPoint.val '' (Metric.ball x δ ∩ facetSet P F) := by
      refine inter_eq_left.mpr ?_
      rintro _ ⟨y, ⟨_, hyF⟩, rfl⟩
      exact subset_affineSpan ℝ F.carrier hyF
    have hvadd := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F)
      (BoundaryPoint.val '' (Metric.ball x δ ∩ facetSet P F))
    rw [hinter_A, hdim] at hvadd
    rw [← hvadd] at hF_pos
    set S_dir := (fun v : A.direction ↦ ((v +ᵥ facetBasepoint P F : A) : Euc d)) ⁻¹'
      (BoundaryPoint.val '' (Metric.ball x δ ∩ facetSet P F))
    -- `facetEmbed ⁻¹' F.carrier` and `facetInteriorDomain P F` agree `volume`-a.e.:
    set C_F : Set A.direction := facetEmbed P F ⁻¹' F.carrier
    have hCF_meas : MeasurableSet C_F :=
      (F.isClosed.preimage (continuous_subtype_val.add continuous_const)).measurableSet
    have hconv_CF : Convex ℝ C_F := by
      let φ_aff : A.direction →ᵃ[ℝ] Euc d :=
        A.direction.subtype.toAffineMap +
          AffineMap.const ℝ A.direction (facetBasepoint P F : Euc d)
      have hfn : facetEmbed P F = φ_aff := funext fun v ↦ rfl
      dsimp only [C_F]
      rw [hfn]
      exact F.convex.affine_preimage φ_aff
    have hrest_int :
        (volume : Measure A.direction).restrict (interior C_F) =
          (volume : Measure A.direction).restrict C_F :=
      (hconv_CF.restrict_eq_restrict_interior volume).symm
    have hbd_null : (volume : Measure A.direction) (C_F \ interior C_F) = 0 := by
      have h1 := congrArg (fun μ : Measure A.direction ↦ μ (C_F \ interior C_F)) hrest_int
      rw [Measure.restrict_apply (hCF_meas.diff isOpen_interior.measurableSet),
        Measure.restrict_apply (hCF_meas.diff isOpen_interior.measurableSet)] at h1
      have hemp : (C_F \ interior C_F) ∩ interior C_F = ∅ := by
        ext v; simp
      have hself : (C_F \ interior C_F) ∩ C_F = C_F \ interior C_F :=
        inter_eq_left.mpr Set.sdiff_subset
      rw [hemp, measure_empty, hself] at h1
      exact h1.symm
    have hridge_null : (volume : Measure A.direction)
        (⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' (F.carrier ∩ G.carrier)) = 0 := by
      refine nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le (P.facets.erase F) _).trans ?_)
      suffices h0 : ∀ G ∈ P.facets.erase F,
          (volume : Measure A.direction) (facetEmbed P F ⁻¹' (F.carrier ∩ G.carrier)) = 0 by
        exact (Finset.sum_eq_zero h0).le
      intro G hG
      have hne : F ≠ G := (Finset.mem_erase.mp hG).1.symm
      have hvadd_G := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F)
        (F.carrier ∩ G.carrier)
      have hinter_FG : (F.carrier ∩ G.carrier) ∩ (A : Set (Euc d)) = F.carrier ∩ G.carrier :=
        inter_eq_left.mpr (inter_subset_left.trans (subset_affineSpan ℝ F.carrier))
      rw [hinter_FG, hdim] at hvadd_G
      exact hvadd_G.trans (facet_inter_euclideanHausdorffMeasure_eq_zero P hd2 hne)
    have hS_sub_CF : S_dir ⊆ C_F := by
      rintro v ⟨y, ⟨_, hyF⟩, hvy⟩
      show facetEmbed P F v ∈ F.carrier
      have h_eq : y.val = facetEmbed P F v := hvy
      exact h_eq ▸ hyF
    have hS_inter_pos : (S_dir ∩ facetInteriorDomain P F).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub_null : S_dir ⊆
          (C_F \ interior C_F) ∪
            ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' (F.carrier ∩ G.carrier) := by
        intro v hvS
        have hvF : v ∈ C_F := hS_sub_CF hvS
        by_cases hvI : v ∈ interior C_F
        · right
          by_contra hnotR
          have hvΩ : v ∈ facetInteriorDomain P F := by
            refine ⟨hvI, fun hmem ↦ hnotR ?_⟩
            obtain ⟨G, hG, hvG⟩ := Set.mem_iUnion₂.mp hmem
            exact Set.mem_iUnion₂.mpr ⟨G, hG, hvF, hvG⟩
          have : v ∈ (∅ : Set A.direction) := hemp ▸ ⟨hvS, hvΩ⟩
          exact this
        · exact Or.inl ⟨hvF, hvI⟩
      have h0 : (volume : Measure A.direction) S_dir = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono hsub_null).trans
          ((measure_union_le _ _).trans (by rw [hbd_null, hridge_null, add_zero])))
      have hpos_S : 0 < (volume : Measure A.direction) S_dir := hF_pos
      exact hpos_S.ne' h0
    obtain ⟨v₀, hv₀S, hv₀Ω⟩ := hS_inter_pos
    obtain ⟨y, ⟨hy_ball, hyF⟩, hy_eq⟩ := hv₀S
    have hv₀F : facetEmbed P F v₀ ∈ F.carrier :=
      interior_subset (s := facetEmbed P F ⁻¹' F.carrier) hv₀Ω.1
    have hfr : facetEmbed P F v₀ ∈ frontier P.carrier := F.subset_frontier hv₀F
    have hψ_eq : facetChartMap P hd1 F v₀ = y := by
      apply BoundaryPoint.ext
      unfold facetChartMap
      rw [dite_eq_left hfr]
      exact hy_eq.symm
    exact ⟨F, v₀, hv₀Ω, hψ_eq ▸ Metric.mem_ball.mp hy_ball⟩
  -- Approximate `x` by regular facet-interior points at distance `< 1 / (k + 1)`:
  let δ_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_zero : Tendsto δ_seq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hstep : ∀ k : ℕ,
      (boundaryHausdorffMeasure P (Metric.closedBall x ρ)).toReal ≤
        unitBallVolume (d - 1) * (ρ + δ_seq k) ^ (d - 1) := by
    intro k
    have hδ_pos : 0 < δ_seq k := by
      dsimp only [δ_seq]
      positivity
    obtain ⟨F, v₀, hv₀, hdist⟩ := hex_reg hδ_pos
    set x_k := facetChartMap P hd1 F v₀
    have hsub : Metric.closedBall x ρ ⊆ Metric.closedBall x_k (ρ + δ_seq k) := by
      intro y hy
      rw [Metric.mem_closedBall] at hy ⊢
      calc dist y x_k ≤ dist y x + dist x x_k := dist_triangle y x x_k
        _ ≤ ρ + δ_seq k := by
            rw [dist_comm x x_k]
            linarith
    have hlt_top : boundaryHausdorffMeasure P (Metric.closedBall x_k (ρ + δ_seq k)) ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) (boundaryArea_lt_top P hd2)).ne
    have hmono := ENNReal.toReal_mono hlt_top (measure_mono hsub)
    exact hmono.trans
      (boundaryHausdorffMeasure_closedBall_le_at_facetInterior P hd F hv₀ (by positivity))
  have htend : Tendsto
      (fun k : ℕ ↦ unitBallVolume (d - 1) * (ρ + δ_seq k) ^ (d - 1))
      atTop (𝓝 (unitBallVolume (d - 1) * ρ ^ (d - 1))) := by
    have hsum : Tendsto (fun k : ℕ ↦ ρ + δ_seq k) atTop (𝓝 ρ) := by
      simpa using tendsto_const_nhds.add hδ_zero
    exact (hsum.pow (d - 1)).const_mul (unitBallVolume (d - 1))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hstep)

/-- Normalized `boundaryMeasure` form of `thm_boundary_bishopGromov_absolute` (`3 ≤ d`). -/
theorem thm_boundary_bishopGromov_absolute_measure (hd : 3 ≤ d) (x : BoundaryPoint P)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (boundaryMeasure P (Metric.closedBall x ρ)).toReal ≤
      unitBallVolume (d - 1) / (boundaryArea P).toReal * ρ ^ (d - 1) := by
  have hd2 : 2 ≤ d := by omega
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P hd2).ne' (boundaryArea_lt_top P hd2).ne
  rw [boundaryMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  calc (boundaryArea P).toReal⁻¹ * (boundaryHausdorffMeasure P (Metric.closedBall x ρ)).toReal
      ≤ (boundaryArea P).toReal⁻¹ * (unitBallVolume (d - 1) * ρ ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left (thm_boundary_bishopGromov_absolute P hd x hρ)
          (inv_nonneg.mpr hA_pos.le)
    _ = unitBallVolume (d - 1) / (boundaryArea P).toReal * ρ ^ (d - 1) := by
        rw [div_eq_mul_inv]
        ring

/-- **Bundled Continuum Bishop–Gromov Theorem (`thm_boundary_bishopGromov`)**:
for every full-dimensional compact convex $d$-polytope `P` (`3 ≤ d`):
1. **Strict closed-ball positivity**: `0 < (boundaryMeasure P (Metric.closedBall x r)).toReal` for
   all `x : BoundaryPoint P` and `0 < r`.
2. **Relative Bishop–Gromov**:
   `(boundaryMeasure P (Metric.closedBall x R)).toReal /
     (boundaryMeasure P (Metric.closedBall x r)).toReal ≤ (R / r) ^ (d - 1)` for `0 < r ≤ R`.
3. **Absolute Bishop–Gromov**:
   `(boundaryHausdorffMeasure P (Metric.closedBall x ρ)).toReal ≤
     unitBallVolume (d - 1) * ρ ^ (d - 1)` for `0 < ρ`. -/
theorem thm_boundary_bishopGromov (hd : 3 ≤ d) :
    (∀ (x : BoundaryPoint P) {r : ℝ}, 0 < r →
      0 < (boundaryMeasure P (Metric.closedBall x r)).toReal) ∧
    (∀ (x : BoundaryPoint P) {r R : ℝ}, 0 < r → r ≤ R →
      (boundaryMeasure P (Metric.closedBall x R)).toReal /
          (boundaryMeasure P (Metric.closedBall x r)).toReal ≤
        (R / r) ^ (d - 1)) ∧
    (∀ (x : BoundaryPoint P) {ρ : ℝ}, 0 < ρ →
      (boundaryHausdorffMeasure P (Metric.closedBall x ρ)).toReal ≤
        unitBallVolume (d - 1) * ρ ^ (d - 1)) :=
  ⟨fun x {_} hr ↦ boundaryMeasure_closedBall_pos P hd x hr,
    fun x {_ _} hr hrR ↦ thm_boundary_bishopGromov_relative P hd x hr hrR,
    fun x {_} hρ ↦ thm_boundary_bishopGromov_absolute P hd x hρ⟩

end BishopGromov

/-! ### 4. Equatorial $(d - 2)$-Spheres and $O(d)$-Invariant Great-Circle Crofton Formula -/

section SphericalCrofton

open scoped Pointwise
attribute [local instance] starRingOfComm

/-- Canonical unit normal of the standard equator $S^{d-2} \subset S^{d-1} \subset \mathbb{R}^d$. -/
def equatorNormal (d : ℕ) : Euc d :=
  if h : 1 ≤ d then EuclideanSpace.single ⟨d - 1, by omega⟩ (1 : ℝ) else 0

/-- Equatorial $(d - 2)$-sphere $\{w \in S^{d-1} : \langle u, w\rangle = 0\}$ orthogonal to $u$. -/
def equatorOfNormal {d : ℕ} (u : Euc d) : Set (Euc d) :=
  {w : Euc d | ‖w‖ = 1 ∧ ⟪u, w⟫ = 0}

/-- Standard equatorial $(d - 2)$-sphere $S^{d - 2} \subset S^{d - 1} \subset \mathbb{R}^d$. -/
def equatorSphere (d : ℕ) : Set (Euc d) :=
  equatorOfNormal (equatorNormal d)

theorem norm_equatorNormal {d : ℕ} (hd : 1 ≤ d) : ‖equatorNormal d‖ = 1 := by
  simp [equatorNormal, hd]

theorem isClosed_equatorOfNormal {d : ℕ} (u : Euc d) : IsClosed (equatorOfNormal u) :=
  (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)

theorem isClosed_equatorSphere (d : ℕ) : IsClosed (equatorSphere d) :=
  isClosed_equatorOfNormal (equatorNormal d)

/-- Every equatorial $(d - 2)$-sphere orthogonal to a unit vector $u \in \mathbb{R}^d$ (`3 ≤ d`)
has $(d - 2)$-dimensional Euclidean Hausdorff measure $(d - 1)\,\omega_{d - 1}$. -/
theorem equatorOfNormal_euclideanHausdorffMeasure {d : ℕ} (hd : 3 ≤ d) {u : Euc d}
    (hu : ‖u‖ = 1) :
    (μHE[d - 2] : Measure (Euc d)) (equatorOfNormal u) =
      ENNReal.ofReal (((d : ℝ) - 1) * unitBallVolume (d - 1)) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hdim_orth : finrank ℝ (ℝ ∙ u)ᗮ = d - 1 := by
    have h1 := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu0, finrank_euclideanSpace_fin] at h1
    omega
  let ι : (ℝ ∙ u)ᗮ →ₗᵢ[ℝ] Euc d := (ℝ ∙ u)ᗮ.subtypeₗᵢ
  have himg : ι '' Metric.sphere (0 : (ℝ ∙ u)ᗮ) 1 = equatorOfNormal u := by
    ext w
    simp only [mem_image, Metric.mem_sphere, dist_zero_right, equatorOfNormal, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa using hy, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2⟩
    · rintro ⟨hw_norm, hw_orth⟩
      exact ⟨⟨w, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw_orth⟩,
        hw_norm, rfl⟩
  rw [← himg, ι.isometry.euclideanHausdorffMeasure_image]
  have hsub1 : finrank ℝ (ℝ ∙ u)ᗮ - 1 = d - 2 := by omega
  rw [← hsub1, TauCeti.euclideanHausdorffMeasure_sphere_zero_one, hdim_orth]
  have hpos : 0 < finrank ℝ (ℝ ∙ u)ᗮ := by omega
  have : Nontrivial (ℝ ∙ u)ᗮ := Module.nontrivial_of_finrank_pos hpos
  let φ : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] Euc (d - 1) :=
    (stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim_orth))
  have hball : (volume : Measure (ℝ ∙ u)ᗮ) (Metric.ball 0 1) =
      ENNReal.ofReal (unitBallVolume (d - 1)) := by
    rw [ennreal_ofReal_unitBallVolume, ← φ.measurePreserving.map_eq,
      Measure.map_apply φ.continuous.measurable measurableSet_ball]
    congr 1
    ext y
    simp [Metric.mem_ball, dist_zero_right]
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hball, ← ENNReal.ofReal_natCast (d - 1),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcast]

/-- **Volume of the Equatorial $(d - 2)$-Sphere (`equatorSphere_euclideanHausdorffMeasure`)**:
$\mathcal{H}^{d - 2}(S^{d - 2}) = (d - 1)\,\omega_{d - 1}$ for `3 ≤ d`. -/
theorem equatorSphere_euclideanHausdorffMeasure {d : ℕ} (hd : 3 ≤ d) :
    (μHE[d - 2] : Measure (Euc d)) (equatorSphere d) =
      ENNReal.ofReal (((d : ℝ) - 1) * unitBallVolume (d - 1)) :=
  equatorOfNormal_euclideanHausdorffMeasure hd (norm_equatorNormal (by omega))

/-- Two finite Borel measures on a metric space that agree on all bounded continuous real-valued
integrands are equal. -/
private theorem measure_eq_of_forall_integral_continuous_eq {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ₁ μ₂ : Measure X)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ f : X → ℝ, Continuous f → (∀ x, |f x| ≤ 1) → ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) :
    μ₁ = μ₂ := by
  have hclosed : ∀ C : Set X, IsClosed C → μ₁ C = μ₂ C := by
    intro C hC
    rcases C.eq_empty_or_nonempty with rfl | hC_ne
    · simp
    let fk : ℕ → X → ℝ := fun k x ↦ max 0 (min 1 (1 - ((k : ℝ) + 1) * Metric.infDist x C))
    have hfk_cont : ∀ k, Continuous (fk k) := fun k ↦
      continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt C))))
    have hfk_bd : ∀ k x, 0 ≤ fk k x ∧ fk k x ≤ 1 := fun k x ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hfk_lim : ∀ x : X,
        Tendsto (fun k ↦ fk k x) atTop (𝓝 (C.indicator (fun _ ↦ (1 : ℝ)) x)) := by
      intro x
      by_cases hxC : x ∈ C
      · have hd0 : Metric.infDist x C = 0 := Metric.infDist_zero_of_mem hxC
        have hev : ∀ k, fk k x = 1 := fun k ↦ by simp [fk, hd0]
        simp [hxC, hev]
      · have hd_pos : 0 < Metric.infDist x C := (hC.notMem_iff_infDist_pos hC_ne).mp hxC
        obtain ⟨N, hN⟩ := exists_nat_gt ((Metric.infDist x C)⁻¹)
        have hev : ∀ᶠ k : ℕ in atTop, fk k x = 0 := by
          filter_upwards [eventually_ge_atTop N] with k hk
          have hk_gt : (Metric.infDist x C)⁻¹ < (k : ℝ) + 1 :=
            hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
          have hmul : 1 < ((k : ℝ) + 1) * Metric.infDist x C :=
            (inv_lt_iff_one_lt_mul₀ hd_pos).mp hk_gt
          have hmin : min (1 : ℝ) (1 - ((k : ℝ) + 1) * Metric.infDist x C) ≤ 0 :=
            (min_le_right _ _).trans (by linarith)
          exact max_eq_left hmin
        rw [Set.indicator_of_notMem hxC]
        exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ hk.symm)
    have hint_lim : ∀ (μ : Measure X) [IsFiniteMeasure μ],
        Tendsto (fun k ↦ ∫ x, fk k x ∂μ) atTop (𝓝 (μ.real C)) := by
      intro μ _
      have hdom := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : X ↦ (1 : ℝ))
        (fun k ↦ (hfk_cont k).aestronglyMeasurable) (integrable_const (1 : ℝ))
        (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hfk_bd k x).1]
          exact (hfk_bd k x).2)
        (Eventually.of_forall hfk_lim)
      rwa [integral_indicator hC.measurableSet, setIntegral_one_eq_measureReal] at hdom
    have heq_k : (fun k ↦ ∫ x, fk k x ∂μ₁) = fun k ↦ ∫ x, fk k x ∂μ₂ :=
      funext fun k ↦ h (fk k) (hfk_cont k) fun x ↦ by
        rw [abs_of_nonneg (hfk_bd k x).1]
        exact (hfk_bd k x).2
    have hreal_eq : μ₁.real C = μ₂.real C :=
      tendsto_nhds_unique (hint_lim μ₁) (heq_k ▸ hint_lim μ₂)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ C) (measure_ne_top μ₂ C)).mp hreal_eq
  have hopen : ∀ U : Set X, IsOpen U → μ₁ U = μ₂ U := by
    intro U hU
    rcases Uᶜ.eq_empty_or_nonempty with hUc | hUc_ne
    · have hU_univ : U = Set.univ := compl_empty_iff.mp hUc
      rw [hU_univ]
      exact hclosed Set.univ isClosed_univ
    let Ck : ℕ → Set X := fun k ↦ {x : X | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist x Uᶜ}
    have hCk_closed : ∀ k, IsClosed (Ck k) := fun k ↦
      isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have hCk_mono : Monotone Ck := fun j k hjk x hx ↦ by
      have hle : ((k : ℝ) + 1)⁻¹ ≤ ((j : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
      exact hle.trans hx
    have hU_eq : (⋃ k : ℕ, Ck k) = U := by
      ext x
      simp only [mem_iUnion, Ck, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk⟩
        have hpos : 0 < Metric.infDist x Uᶜ := lt_of_lt_of_le (by positivity) hk
        have hx_not : x ∉ Uᶜ := (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mpr hpos
        exact not_not.mp hx_not
      · intro hxU
        have hx_not : x ∉ Uᶜ := fun h ↦ h hxU
        have hpos : 0 < Metric.infDist x Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp hx_not
        obtain ⟨k, hk⟩ := exists_nat_gt ((Metric.infDist x Uᶜ)⁻¹)
        refine ⟨k, ?_⟩
        rw [inv_le_comm₀ (by positivity) hpos]
        exact hk.le.trans (by linarith)
    rw [← hU_eq]
    have ht1 := tendsto_measure_iUnion_atTop hCk_mono (μ := μ₁)
    have ht2 := tendsto_measure_iUnion_atTop hCk_mono (μ := μ₂)
    have hseq : (μ₁ ∘ Ck) = (μ₂ ∘ Ck) :=
      funext fun k ↦ hclosed (Ck k) (hCk_closed k)
    rw [hseq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  ext s _
  rw [Set.measure_eq_iInf_isOpen s μ₁, Set.measure_eq_iInf_isOpen s μ₂]
  refine iInf_congr fun U ↦ iInf_congr fun _ ↦ iInf_congr fun hU ↦ hopen U hU

/-- Action of $O(m)$ on the unit sphere $S^{m - 1} \subset \mathbb{R}^m$. -/
private def sphereOrthoAct {m : ℕ} (h : Matrix.orthogonalGroup (Fin m) ℝ)
    (z : Metric.sphere (0 : Euc m) 1) : Metric.sphere (0 : Euc m) 1 :=
  ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv h z.1, by
    rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
    simp⟩

private theorem continuous_sphereOrthoAct_pair (m : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin m) ℝ × Metric.sphere (0 : Euc m) 1 ↦
      sphereOrthoAct p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact (PiLp.continuous_toLp 2 _).comp
    ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
      (continuous_pi fun j ↦
        (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_snd)))

/-- Uniqueness of $O(m)$-invariant finite Borel measures on $S^{m - 1}$ (`1 ≤ m`):
if `ν.map (sphereOrthoAct h) = ν` for all `h ∈ O(m)`, then
`volSph univ • ν = ν univ • volSph` where `volSph = (volume : Measure (Euc m)).toSphere`. -/
private theorem orthoInvariant_sphere_measure_eq_smul {m : ℕ} (hm : 1 ≤ m)
    (ν : Measure (Metric.sphere (0 : Euc m) 1)) [IsFiniteMeasure ν]
    (hinv : ∀ h : Matrix.orthogonalGroup (Fin m) ℝ, ν.map (sphereOrthoAct h) = ν) :
    ((volume : Measure (Euc m)).toSphere Set.univ) • ν =
      (ν Set.univ) • (volume : Measure (Euc m)).toSphere := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  set volSph := (volume : Measure (Euc (n + 1))).toSphere
  set μH := TauCeti.orthogonalGroupMeasure (n + 1)
  have hmod_one : ∀ k : Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
      (Measure.modularCharacter k : ℝ) = 1 := by
    intro k
    have h1 := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μH)
      (f := fun _ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↦ (1 : ℝ))
      continuous_const (HasCompactSupport.of_compactSpace _) k
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    have hpos : 0 < μH.real Set.univ :=
      TauCeti.orthogonalGroupVolume_def (n + 1) ▸ TauCeti.orthogonalGroupVolume_pos (n + 1)
    exact mul_right_cancel₀ hpos.ne' (h1.symm.trans (one_mul _).symm)
  have hfin1 : IsFiniteMeasure (volSph Set.univ • ν) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  have hfin2 : IsFiniteMeasure (ν Set.univ • volSph) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  refine measure_eq_of_forall_integral_continuous_eq (volSph Set.univ • ν)
    (ν Set.univ • volSph) ?_
  intro f hf _
  have hpair_cont : Continuous
      (fun p : Matrix.orthogonalGroup (Fin (n + 1)) ℝ × Metric.sphere (0 : Euc (n + 1)) 1 ↦
        f (sphereOrthoAct p.1 p.2)) :=
    hf.comp (continuous_sphereOrthoAct_pair (n + 1))
  have hint_prod : Integrable
      (fun p : Matrix.orthogonalGroup (Fin (n + 1)) ℝ × Metric.sphere (0 : Euc (n + 1)) 1 ↦
        f (sphereOrthoAct p.1 p.2)) (μH.prod ν) :=
    hpair_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Evaluate `∫ h, ∫ z, f (sphereOrthoAct h z) ∂ν ∂μH` in both orders:
  have hlhs : ∫ h, (∫ z, f (sphereOrthoAct h z) ∂ν) ∂μH =
      μH.real Set.univ * ∫ z, f z ∂ν := by
    have h_inner : ∀ h, ∫ z, f (sphereOrthoAct h z) ∂ν = ∫ z, f z ∂ν := fun h ↦ by
      have hm_act : Measurable (sphereOrthoAct h) :=
        (continuous_sphereOrthoAct_pair (n + 1)).comp
          (continuous_const.prodMk continuous_id) |>.measurable
      rw [← integral_map hm_act.aemeasurable
        (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          |>.aestronglyMeasurable),
        hinv h]
    simp_rw [h_inner, integral_const, smul_eq_mul]
  have hrhs : ∫ z, (∫ h, f (sphereOrthoAct h z) ∂μH) ∂ν =
      ν.real Set.univ * (TauCeti.orthogonalGroupVolume n * ∫ z, f z ∂volSph) := by
    have h_outer : ∀ z : Metric.sphere (0 : Euc (n + 1)) 1,
        ∫ h, f (sphereOrthoAct h z) ∂μH =
          TauCeti.orthogonalGroupVolume n * ∫ w, f w ∂volSph := by
      intro z
      obtain ⟨kz, hkz⟩ := TauCeti.orthogonalGroupLastColumn_surjective n z
      have hact_eq : ∀ h, sphereOrthoAct h z = TauCeti.orthogonalGroupLastColumn n (h * kz) := by
        intro h
        apply Subtype.ext
        rw [← hkz]
        dsimp only [sphereOrthoAct]
        rw [TauCeti.coe_orthogonalGroupLastColumn, TauCeti.coe_orthogonalGroupLastColumn,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
      simp_rw [hact_eq]
      have hright := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μH)
        (f := fun h ↦ f (TauCeti.orthogonalGroupLastColumn n h))
        (hf.comp (TauCeti.continuous_orthogonalGroupLastColumn n))
        (HasCompactSupport.of_compactSpace _) kz
      rw [hmod_one kz, one_smul] at hright
      rw [hright]
      have hmap := TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure n
      have hpush : ∫ w, f w ∂(μH.map (TauCeti.orthogonalGroupLastColumn n)) =
          ∫ h, f (TauCeti.orthogonalGroupLastColumn n h) ∂μH :=
        integral_map (TauCeti.continuous_orthogonalGroupLastColumn n).measurable.aemeasurable
          hf.aestronglyMeasurable
      rw [← hpush, hmap, integral_smul_measure, smul_eq_mul, TauCeti.orthogonalGroupVolume_def,
        measureReal_def]
    simp_rw [h_outer, integral_const, smul_eq_mul]
  have hfub := (integral_prod _ hint_prod).symm.trans (integral_prod_symm _ hint_prod)
  rw [hlhs, hrhs] at hfub
  have huniv_succ : μH.real Set.univ = volSph.real Set.univ * TauCeti.orthogonalGroupVolume n := by
    rw [TauCeti.orthogonalGroupVolume_def, measureReal_def, measureReal_def, measureReal_def]
    dsimp only [μH]
    rw [TauCeti.orthogonalGroupMeasure_univ_succ n, ENNReal.toReal_mul]
  rw [huniv_succ] at hfub
  have hOn_pos : 0 < TauCeti.orthogonalGroupVolume n := TauCeti.orthogonalGroupVolume_pos n
  have hcancel : volSph.real Set.univ * ∫ z, f z ∂ν = ν.real Set.univ * ∫ z, f z ∂volSph :=
    mul_right_cancel₀ hOn_pos.ne' (by linarith)
  rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
  exact hcancel

/-- Great circle $g(\mathrm{span}\{e_0, e_{\mathrm{last}}\} \cap S^{m})$ on $S^m \subset
\mathbb{R}^{m + 1}$ parameterized by $g \in O(m + 1)$. -/
private def greatCircle {m : ℕ} (g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    Set (Euc (m + 1)) :=
  let L := Matrix.UnitaryGroup.toLinearIsometryEquiv g
  {w : Euc (m + 1) | ‖w‖ = 1 ∧
    w ∈ Submodule.span ℝ
      {L (EuclideanSpace.single 0 1), L (EuclideanSpace.single (Fin.last m) 1)}}

/-- Explicit intersection point $w_+(u, g)$ of `equatorOfNormal u` and `greatCircle g` when
`⟪u, g e_last⟫ ≠ 0`. -/
private def croftonPoint {m : ℕ} (u : Euc (m + 1))
    (g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) : Euc (m + 1) :=
  let L := Matrix.UnitaryGroup.toLinearIsometryEquiv g
  let a := L (EuclideanSpace.single 0 1)
  let b := L (EuclideanSpace.single (Fin.last m) 1)
  let v := ⟪u, b⟫ • a - ⟪u, a⟫ • b
  ‖v‖⁻¹ • v

private theorem measurable_croftonPoint {m : ℕ} (u : Euc (m + 1)) :
    Measurable (croftonPoint u) := by
  have ha : Continuous (fun g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single 0 1)) := by
    simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  have hb : Continuous (fun g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single (Fin.last m) 1)) := by
    simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  have hv : Continuous (fun g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      ⟪u, Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single (Fin.last m) 1)⟫ •
        Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single 0 1) -
      ⟪u, Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single 0 1)⟫ •
        Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single (Fin.last m) 1)) :=
    (((continuous_const (y := u)).inner (𝕜 := ℝ) hb).smul ha).sub
      (((continuous_const (y := u)).inner (𝕜 := ℝ) ha).smul hb)
  exact hv.norm.measurable.inv.smul hv.measurable

/-- Almost every $g \in O(m + 1)$ (`1 ≤ m`) satisfies $\langle u, g e_{\mathrm{last}}\rangle \neq 0$
for any fixed unit vector $u \in \mathbb{R}^{m + 1}$. -/
private theorem orthogonalGroupMeasure_inner_last_eq_zero {m : ℕ} (_hm : 1 ≤ m)
    {u : Euc (m + 1)} (hu : ‖u‖ = 1) :
    TauCeti.orthogonalGroupMeasure (m + 1)
      {g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ |
        ⟪u, (TauCeti.orthogonalGroupLastColumn m g : Euc (m + 1))⟫ = 0} = 0 := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  set S₀ : Set (Metric.sphere (0 : Euc (m + 1)) 1) :=
    {z : Metric.sphere (0 : Euc (m + 1)) 1 | ⟪u, z.1⟫ = 0}
  have hS₀_meas : MeasurableSet S₀ :=
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  have hpre : {g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ |
      ⟪u, (TauCeti.orthogonalGroupLastColumn m g : Euc (m + 1))⟫ = 0} =
      TauCeti.orthogonalGroupLastColumn m ⁻¹' S₀ := rfl
  rw [hpre, ← Measure.map_apply (TauCeti.continuous_orthogonalGroupLastColumn m).measurable
      hS₀_meas,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure m,
    smul_apply, smul_eq_mul, Measure.toSphere_apply' volume hS₀_meas]
  have hcone_sub : Ioo (0 : ℝ) 1 • (Subtype.val '' S₀) ⊆ ((ℝ ∙ u)ᗮ : Set (Euc (m + 1))) := by
    rintro _ ⟨t, _, _, ⟨z, hz, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_smul_right, hz, mul_zero]
  have hne_top : (ℝ ∙ u)ᗮ ≠ ⊤ := by
    intro htop
    have hu_mem : u ∈ (ℝ ∙ u)ᗮ := htop ▸ Submodule.mem_top
    have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu_mem
    rw [real_inner_self_eq_norm_sq, hu, one_pow] at h0
    exact one_ne_zero h0
  have hvol0 : (volume : Measure (Euc (m + 1))) (Ioo (0 : ℝ) 1 • (Subtype.val '' S₀)) = 0 :=
    measure_mono_null hcone_sub (Measure.addHaar_submodule volume (ℝ ∙ u)ᗮ hne_top)
  simp [hvol0]

/-- When $\langle u, g e_{\mathrm{last}}\rangle \neq 0$ (`1 ≤ m`, `‖u‖ = 1`), the equator
`equatorOfNormal u` and `greatCircle g` meet in the two distinct antipodal points
`± croftonPoint u g`. -/
private theorem equator_inter_greatCircle_eq_pair {m : ℕ} (hm : 1 ≤ m) {u : Euc (m + 1)}
    (_hu : ‖u‖ = 1) {g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
    (hg : ⟪u, (TauCeti.orthogonalGroupLastColumn m g : Euc (m + 1))⟫ ≠ 0) :
    croftonPoint u g ≠ -croftonPoint u g ∧
      equatorOfNormal u ∩ greatCircle g = {croftonPoint u g, -croftonPoint u g} := by
  let L := Matrix.UnitaryGroup.toLinearIsometryEquiv g
  set a : Euc (m + 1) := L (EuclideanSpace.single 0 1)
  set b : Euc (m + 1) := L (EuclideanSpace.single (Fin.last m) 1)
  have hb_ne : ⟪u, b⟫ ≠ 0 := by simpa [b, L, TauCeti.coe_orthogonalGroupLastColumn] using hg
  have h0_ne : (0 : Fin (m + 1)) ≠ Fin.last m := by
    simp [Fin.ext_iff]
    omega
  have ha_norm : ‖a‖ = 1 := by
    dsimp only [a]; rw [LinearIsometryEquiv.norm_map]; simp
  have hb_norm : ‖b‖ = 1 := by
    dsimp only [b]; rw [LinearIsometryEquiv.norm_map]; simp
  have hab_orth : ⟪a, b⟫ = 0 := by
    dsimp only [a, b]
    rw [LinearIsometryEquiv.inner_map_map]
    simp [EuclideanSpace.inner_single_right, h0_ne]
  have hba_orth : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab_orth]
  set v : Euc (m + 1) := ⟪u, b⟫ • a - ⟪u, a⟫ • b
  have hv_sq : ‖v‖ ^ 2 = ⟪u, b⟫ ^ 2 + ⟪u, a⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, ha_norm, real_inner_self_eq_norm_sq, hb_norm,
      hab_orth, hba_orth]
    ring
  have hv_pos : 0 < ‖v‖ := by
    have hsq_pos : 0 < ‖v‖ ^ 2 := by
      rw [hv_sq]
      positivity
    exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hsq_pos
  have hc_eq : croftonPoint u g = ‖v‖⁻¹ • v := rfl
  have hc_norm : ‖croftonPoint u g‖ = 1 := by
    rw [hc_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_pos.ne']
  have hc_ne_neg : croftonPoint u g ≠ -croftonPoint u g := by
    intro h
    have h2 : ‖croftonPoint u g + croftonPoint u g‖ = 0 := by simp [← eq_neg_iff_add_eq_zero.mp h]
    rw [← two_smul ℝ, norm_smul, Real.norm_eq_abs, hc_norm] at h2
    norm_num at h2
  have hc_mem : croftonPoint u g ∈ equatorOfNormal u ∩ greatCircle g := by
    refine ⟨⟨hc_norm, ?_⟩, hc_norm, ?_⟩
    · rw [hc_eq, inner_smul_right]
      dsimp only [v]
      rw [inner_sub_right, inner_smul_right, inner_smul_right]
      ring
    · rw [hc_eq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  have hnc_mem : -croftonPoint u g ∈ equatorOfNormal u ∩ greatCircle g := by
    refine ⟨⟨by rw [norm_neg, hc_norm], by rw [inner_neg_right, hc_mem.1.2, neg_zero]⟩,
      by rw [norm_neg, hc_norm], Submodule.neg_mem _ hc_mem.2.2⟩
  refine ⟨hc_ne_neg, Subset.antisymm ?_ ?_⟩
  · intro w ⟨⟨hw_norm, hw_orth⟩, _, hw_span⟩
    change w ∈ Submodule.span ℝ {a, b} at hw_span
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hw_span
    rw [inner_add_right, inner_smul_right, inner_smul_right] at hw_orth
    have hcol : ‖v‖ ^ 2 • (α • a + β • b) = (α * ⟪u, b⟫ - β * ⟪u, a⟫) • v := by
      dsimp only [v]
      rw [hv_sq, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← sub_eq_zero]
      have hβb : β * ⟪u, b⟫ = -(α * ⟪u, a⟫) := by linarith
      have hc1 : (⟪u, b⟫ ^ 2 + ⟪u, a⟫ ^ 2) * α - (α * ⟪u, b⟫ - β * ⟪u, a⟫) * ⟪u, b⟫ = 0 := by
        calc (⟪u, b⟫ ^ 2 + ⟪u, a⟫ ^ 2) * α - (α * ⟪u, b⟫ - β * ⟪u, a⟫) * ⟪u, b⟫
            = α * ⟪u, a⟫ ^ 2 + (β * ⟪u, b⟫) * ⟪u, a⟫ := by ring
          _ = 0 := by rw [hβb]; ring
      have hc2 : (⟪u, b⟫ ^ 2 + ⟪u, a⟫ ^ 2) * β + (α * ⟪u, b⟫ - β * ⟪u, a⟫) * ⟪u, a⟫ = 0 := by
        have hαa : α * ⟪u, a⟫ = -(β * ⟪u, b⟫) := by linarith
        calc (⟪u, b⟫ ^ 2 + ⟪u, a⟫ ^ 2) * β + (α * ⟪u, b⟫ - β * ⟪u, a⟫) * ⟪u, a⟫
            = β * ⟪u, b⟫ ^ 2 + (α * ⟪u, a⟫) * ⟪u, b⟫ := by ring
          _ = 0 := by rw [hαa]; ring
      calc ((⟪u, b⟫ ^ 2 + ⟪u, a⟫ ^ 2) * α) • a + ((⟪u, b⟫ ^ 2 + ⟪u, a⟫ ^ 2) * β) • b -
            (((α * ⟪u, b⟫ - β * ⟪u, a⟫) * ⟪u, b⟫) • a -
              ((α * ⟪u, b⟫ - β * ⟪u, a⟫) * ⟪u, a⟫) • b)
          = (((⟪u, b⟫ ^ 2 + ⟪u, a⟫ ^ 2) * α - (α * ⟪u, b⟫ - β * ⟪u, a⟫) * ⟪u, b⟫) • a) +
            (((⟪u, b⟫ ^ 2 + ⟪u, a⟫ ^ 2) * β + (α * ⟪u, b⟫ - β * ⟪u, a⟫) * ⟪u, a⟫) • b) := by
            module
        _ = 0 := by simp [hc1, hc2]
    have hnorm_col := congrArg norm hcol
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_norm,
      hw_norm, mul_one] at hnorm_col
    have habs : |α * ⟪u, b⟫ - β * ⟪u, a⟫| = ‖v‖ := by
      nlinarith [hv_pos]
    have hw_eq : α • a + β • b = ((α * ⟪u, b⟫ - β * ⟪u, a⟫) * ‖v‖⁻¹) • croftonPoint u g := by
      rw [hc_eq, smul_smul]
      have h1 := congrArg (fun z ↦ (‖v‖ ^ 2)⁻¹ • z) hcol
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hv_pos.ne'), one_smul, smul_smul] at h1
      rw [h1]
      congr 1
      field_simp [hv_pos.ne']
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases abs_eq (hv_pos.le) |>.mp habs with hpos_c | hneg_c
    · left
      rw [hw_eq, hpos_c, mul_inv_cancel₀ hv_pos.ne', one_smul]
    · right
      rw [hw_eq, hneg_c, neg_mul, mul_inv_cancel₀ hv_pos.ne', neg_one_smul]
  · rintro w (rfl | rfl)
    · exact hc_mem
    · exact hnc_mem

/-- Isometric upper-block inclusion $\mathbb{R}^m \hookrightarrow \mathbb{R}^{m + 1}$ sending
$y$ to $(y, 0)$. -/
private def eucCastSuccLI (m : ℕ) : Euc m →ₗᵢ[ℝ] Euc (m + 1) where
  toFun y := WithLp.toLp 2 (Fin.snoc y.ofLp 0)
  map_add' x y := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  map_smul' c x := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    rw [Fin.sum_univ_castSucc]
    simp

private theorem range_eucCastSuccLI_inter_sphere (m : ℕ) :
    eucCastSuccLI m '' Metric.sphere (0 : Euc m) 1 =
      equatorOfNormal (EuclideanSpace.single (Fin.last m) (1 : ℝ)) := by
  ext w
  simp only [mem_image, Metric.mem_sphere, dist_zero_right, equatorOfNormal, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by rw [(eucCastSuccLI m).norm_map, hy], ?_⟩
    rw [EuclideanSpace.inner_single_left]
    simp [eucCastSuccLI]
  · rintro ⟨hw_norm, hw_orth⟩
    rw [EuclideanSpace.inner_single_left] at hw_orth
    simp only [map_one, one_mul] at hw_orth
    let y : Euc m := WithLp.toLp 2 fun j : Fin m ↦ w.ofLp j.castSucc
    have hwy : eucCastSuccLI m y = w := by
      ext i
      induction i using Fin.lastCases with
      | last =>
          simp [eucCastSuccLI, hw_orth]
      | cast j =>
          simp [eucCastSuccLI, y]
    refine ⟨y, ?_, hwy⟩
    rw [← (eucCastSuccLI m).norm_map, hwy, hw_norm]

private theorem blockSucc_apply_eucCastSuccLI {m : ℕ} (h : Matrix.orthogonalGroup (Fin m) ℝ)
    (y : Euc m) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (TauCeti.orthogonalBlockSucc ℝ m h)
        (eucCastSuccLI m y) =
      eucCastSuccLI m (Matrix.UnitaryGroup.toLinearIsometryEquiv h y) := by
  ext i
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, TauCeti.coe_orthogonalBlockSucc,
    eucCastSuccLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, Matrix.blockSucc_mulVec, Fin.init_snoc, Fin.snoc_last]

private def eucInit (m : ℕ) (w : Euc (m + 1)) : Euc m :=
  WithLp.toLp 2 fun j : Fin m ↦ w.ofLp (Fin.castSucc j)

private theorem continuous_eucInit (m : ℕ) : Continuous (eucInit m) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (Fin.castSucc j))

private def toSphFallbackVal {m : ℕ} (hm : 1 ≤ m) (y : Euc m) : Euc m :=
  (Metric.sphere (0 : Euc m) 1).indicator id y +
    (Metric.sphere (0 : Euc m) 1)ᶜ.indicator
      (fun _ ↦ EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)) y

private def toSphFallback {m : ℕ} (hm : 1 ≤ m) (y : Euc m) : Metric.sphere (0 : Euc m) 1 :=
  ⟨toSphFallbackVal hm y, by
    unfold toSphFallbackVal
    by_cases hy : y ∈ Metric.sphere (0 : Euc m) 1
    · have hnot : y ∉ (Metric.sphere (0 : Euc m) 1)ᶜ := fun h ↦ h hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hnot, add_zero]
      exact hy
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hy, zero_add]
      simp⟩

private theorem measurable_toSphFallback {m : ℕ} (hm : 1 ≤ m) :
    Measurable (toSphFallback hm) := by
  refine Measurable.subtype_mk ?_
  have hs : MeasurableSet (Metric.sphere (0 : Euc m) 1) :=
    (isClosed_sphere (x := (0 : Euc m)) (ε := 1)).measurableSet
  exact (measurable_id.indicator hs).add (measurable_const.indicator hs.compl)

private def croftonProjSphere {m : ℕ} (hm : 1 ≤ m) (ε : ℝ)
    (g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) : Metric.sphere (0 : Euc m) 1 :=
  toSphFallback hm
    (eucInit m (ε • croftonPoint (EuclideanSpace.single (Fin.last m) (1 : ℝ)) g))

private theorem measurable_croftonProjSphere {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) :
    Measurable (croftonProjSphere hm ε) :=
  (measurable_toSphFallback hm).comp
    ((continuous_eucInit m).measurable.comp
      ((measurable_croftonPoint (EuclideanSpace.single (Fin.last m) (1 : ℝ))).const_smul ε))

private theorem croftonProjSphere_cast {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : |ε| = 1)
    {g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
    (hg : ⟪(EuclideanSpace.single (Fin.last m) (1 : ℝ) : Euc (m + 1)),
      (TauCeti.orthogonalGroupLastColumn m g : Euc (m + 1))⟫ ≠ 0) :
    eucCastSuccLI m (croftonProjSphere hm ε g).1 =
      ε • croftonPoint (EuclideanSpace.single (Fin.last m) (1 : ℝ)) g := by
  set e_last : Euc (m + 1) := EuclideanSpace.single (Fin.last m) (1 : ℝ)
  have he_norm : ‖e_last‖ = 1 := by simp [e_last]
  obtain ⟨_, hpair⟩ := equator_inter_greatCircle_eq_pair hm he_norm hg
  have hcp : croftonPoint e_last g ∈ equatorOfNormal e_last := by
    have hmem : croftonPoint e_last g ∈ equatorOfNormal e_last ∩ greatCircle g :=
      hpair.symm ▸ Set.mem_insert _ _
    exact hmem.1
  have hlast0 : (croftonPoint e_last g) (Fin.last m) = 0 := by
    have h1 := hcp.2
    rw [EuclideanSpace.inner_single_left] at h1
    simpa using h1
  have hcast_raw : eucCastSuccLI m (eucInit m (ε • croftonPoint e_last g)) =
      ε • croftonPoint e_last g := by
    ext i
    induction i using Fin.lastCases with
    | last => simp [eucCastSuccLI, hlast0]
    | cast j => simp [eucCastSuccLI, eucInit]
  have hraw_sph : eucInit m (ε • croftonPoint e_last g) ∈ Metric.sphere (0 : Euc m) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, ← (eucCastSuccLI m).norm_map, hcast_raw,
      norm_smul, Real.norm_eq_abs, hε, one_mul, hcp.1]
  have hval_eq : (croftonProjSphere hm ε g).1 = eucInit m (ε • croftonPoint e_last g) := by
    change toSphFallbackVal hm (eucInit m (ε • croftonPoint e_last g)) = _
    unfold toSphFallbackVal
    have hnot : eucInit m (ε • croftonPoint e_last g) ∉ (Metric.sphere (0 : Euc m) 1)ᶜ :=
      fun h ↦ h hraw_sph
    rw [Set.indicator_of_mem hraw_sph, Set.indicator_of_notMem hnot, add_zero]
    rfl
  rw [hval_eq, hcast_raw]

/-- **Single-Equator $O(m + 1)$ Great-Circle Crofton Identity** (`1 ≤ m`, `‖u‖ = 1`):
for every measurable subset `A ⊆ equatorOfNormal u`,
$$\left(\int_{O(m+1)} \#(A \cap g\Gamma_0)\,d\mu_{O(m+1)}(g)\right)
  \mathcal{H}^{m-1}(S^{m-1})
  = 2\,\mu_{O(m+1)}(O(m+1))\,\mathcal{H}^{m-1}(A).$$ -/
private theorem lintegral_encard_equator_inter_greatCircle {m : ℕ} (hm : 1 ≤ m)
    {u : Euc (m + 1)} (hu : ‖u‖ = 1) {A : Set (Euc (m + 1))}
    (hA_sub : A ⊆ equatorOfNormal u) (hA_meas : MeasurableSet A) :
    (∫⁻ g, ((A ∩ greatCircle g).encard : ℝ≥0∞) ∂TauCeti.orthogonalGroupMeasure (m + 1)) *
        (μHE[m - 1] : Measure (Euc (m + 1))) (equatorOfNormal u) =
      2 * TauCeti.orthogonalGroupMeasure (m + 1) Set.univ *
        (μHE[m - 1] : Measure (Euc (m + 1))) A := by
  set μG := TauCeti.orthogonalGroupMeasure (m + 1)
  set e_last : Euc (m + 1) := EuclideanSpace.single (Fin.last m) (1 : ℝ)
  have he_norm : ‖e_last‖ = 1 := by simp [e_last]
  -- Step 1: Rotate `u` to `e_last` using transitivity of `O(m + 1)` on `S^m`:
  obtain ⟨ku, hku⟩ := TauCeti.orthogonalGroupLastColumn_surjective m
    ⟨u, by rwa [Metric.mem_sphere, dist_zero_right]⟩
  let L_ku := Matrix.UnitaryGroup.toLinearIsometryEquiv ku
  have hLku_last : L_ku e_last = u := by
    simpa [L_ku, e_last, TauCeti.coe_orthogonalGroupLastColumn] using congrArg Subtype.val hku
  set A₀ : Set (Euc (m + 1)) := L_ku ⁻¹' A
  have hA₀_meas : MeasurableSet A₀ := hA_meas.preimage L_ku.continuous.measurable
  have hA₀_sub : A₀ ⊆ equatorOfNormal e_last := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := hA_sub hw
    refine ⟨by rwa [← L_ku.norm_map], ?_⟩
    rw [← L_ku.inner_map_map, hLku_last]
    exact hw2
  have heq_pre : L_ku ⁻¹' equatorOfNormal u = equatorOfNormal e_last := by
    ext w
    simp only [mem_preimage, equatorOfNormal, Set.mem_ofPred_eq, L_ku.norm_map]
    rw [← hLku_last, L_ku.inner_map_map]
  have hH_A : (μHE[m - 1] : Measure (Euc (m + 1))) A =
      (μHE[m - 1] : Measure (Euc (m + 1))) A₀ := by
    dsimp only [A₀]
    rw [L_ku.isometry.euclideanHausdorffMeasure_preimage, L_ku.surjective.range_eq, inter_univ]
  have hH_eq : (μHE[m - 1] : Measure (Euc (m + 1))) (equatorOfNormal u) =
      (μHE[m - 1] : Measure (Euc (m + 1))) (equatorOfNormal e_last) := by
    rw [← heq_pre, L_ku.isometry.euclideanHausdorffMeasure_preimage, L_ku.surjective.range_eq,
      inter_univ]
  have hgc_mul : ∀ g, A ∩ greatCircle (ku * g) = L_ku '' (A₀ ∩ greatCircle g) := by
    intro g
    ext z
    simp only [mem_inter_iff, mem_image, A₀, mem_preimage]
    constructor
    · rintro ⟨hzA, hz_norm, hz_span⟩
      refine ⟨L_ku.symm z, ⟨by simpa using hzA, by rw [LinearIsometryEquiv.norm_map, hz_norm], ?_⟩,
        L_ku.apply_symm_apply z⟩
      obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hz_span
      have hsymm := congrArg L_ku.symm hαβ
      rw [map_add, map_smul, map_smul] at hsymm
      have h1 : L_ku.symm (Matrix.UnitaryGroup.toLinearIsometryEquiv (ku * g)
          (EuclideanSpace.single 0 1)) =
          Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single 0 1) := by
        rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
        exact L_ku.symm_apply_apply _
      have h2 : L_ku.symm (Matrix.UnitaryGroup.toLinearIsometryEquiv (ku * g)
          (EuclideanSpace.single (Fin.last m) 1)) =
          Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single (Fin.last m) 1) := by
        rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
        exact L_ku.symm_apply_apply _
      rw [h1, h2] at hsymm
      exact Submodule.mem_span_pair.mpr ⟨α, β, hsymm⟩
    · rintro ⟨w, ⟨hwA, hw_norm, hw_span⟩, rfl⟩
      refine ⟨hwA, by rw [L_ku.norm_map, hw_norm], ?_⟩
      obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hw_span
      rw [map_add, map_smul, map_smul]
      refine Submodule.mem_span_pair.mpr ⟨α, β, ?_⟩
      dsimp only [L_ku]
      rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply,
        ← Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
  have hlint_eq : (∫⁻ g, ((A ∩ greatCircle g).encard : ℝ≥0∞) ∂μG) =
      ∫⁻ g, ((A₀ ∩ greatCircle g).encard : ℝ≥0∞) ∂μG := by
    have hmul_left : μG.map (fun g ↦ ku * g) = μG := MeasureTheory.map_mul_left_eq_self μG ku
    let me : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ≃ᵐ
        Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
      (Homeomorph.mulLeft ku).toMeasurableEquiv
    have hmap := lintegral_map_equiv (μ := μG)
      (fun g ↦ ((A ∩ greatCircle g).encard : ℝ≥0∞)) me
    have hme_eq : μG.map me = μG := hmul_left
    rw [hme_eq] at hmap
    rw [hmap]
    refine lintegral_congr fun g ↦ ?_
    change ((A ∩ greatCircle (ku * g)).encard : ℝ≥0∞) = _
    rw [hgc_mul g, L_ku.injective.encard_image]
  rw [hlint_eq, hH_eq, hH_A]
  -- Step 2: Evaluate `∫⁻ g, ((A₀ ∩ greatCircle g).encard) ∂μG` via `croftonPoint e_last`:
  set N₀ : Set (Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :=
    {g | ⟪e_last, (TauCeti.orthogonalGroupLastColumn m g : Euc (m + 1))⟫ = 0}
  have hN₀_meas : MeasurableSet N₀ :=
    (isClosed_eq (continuous_const.inner
      (continuous_subtype_val.comp (TauCeti.continuous_orthogonalGroupLastColumn m)))
      continuous_const).measurableSet
  have hN₀_null : μG N₀ = 0 := orthogonalGroupMeasure_inner_last_eq_zero hm he_norm
  have hae_pair : ∀ᵐ g ∂μG,
      ((A₀ ∩ greatCircle g).encard : ℝ≥0∞) =
        A₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (croftonPoint e_last g) +
          A₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (-croftonPoint e_last g) := by
    filter_upwards [compl_mem_ae_iff.mpr hN₀_null] with g hg
    obtain ⟨hne_pm, hpair⟩ := equator_inter_greatCircle_eq_pair hm he_norm hg
    have hinter_eq : A₀ ∩ greatCircle g =
        A₀ ∩ {croftonPoint e_last g, -croftonPoint e_last g} := by
      calc A₀ ∩ greatCircle g
          = A₀ ∩ (equatorOfNormal e_last ∩ greatCircle g) := by
              rw [← inter_assoc, inter_eq_left.mpr hA₀_sub]
        _ = A₀ ∩ {croftonPoint e_last g, -croftonPoint e_last g} := by rw [hpair]
    rw [hinter_eq]
    by_cases hp : croftonPoint e_last g ∈ A₀ <;>
      by_cases hnp : -croftonPoint e_last g ∈ A₀
    · have hset : A₀ ∩ {croftonPoint e_last g, -croftonPoint e_last g} =
          {croftonPoint e_last g, -croftonPoint e_last g} :=
        inter_eq_right.mpr (by rintro z (rfl | rfl) <;> assumption)
      rw [hset, Set.encard_pair hne_pm, Set.indicator_of_mem hp, Set.indicator_of_mem hnp]
      norm_num
    · have hset : A₀ ∩ {croftonPoint e_last g, -croftonPoint e_last g} =
          {croftonPoint e_last g} := by
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hzA, hzp⟩ ↦ hzp.resolve_right fun hzn ↦ hnp (hzn ▸ hzA),
          fun hzp ↦ ⟨hzp.symm ▸ hp, Or.inl hzp⟩⟩
      rw [hset, Set.encard_singleton, Set.indicator_of_mem hp, Set.indicator_of_notMem hnp]
      simp
    · have hset : A₀ ∩ {croftonPoint e_last g, -croftonPoint e_last g} =
          {-croftonPoint e_last g} := by
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hzA, hzp⟩ ↦ hzp.resolve_left fun hzp1 ↦ hp (hzp1 ▸ hzA),
          fun hzn ↦ ⟨hzn.symm ▸ hnp, Or.inr hzn⟩⟩
      rw [hset, Set.encard_singleton, Set.indicator_of_notMem hp, Set.indicator_of_mem hnp]
      simp
    · have hset : A₀ ∩ {croftonPoint e_last g, -croftonPoint e_last g} = ∅ := by
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
          iff_false, not_and]
        rintro hzA (rfl | rfl)
        · exact hp hzA
        · exact hnp hzA
      rw [hset, Set.encard_empty, Set.indicator_of_notMem hp, Set.indicator_of_notMem hnp]
      simp
  -- Step 3: Pull `croftonPoint e_last` and `-croftonPoint e_last` back to `sphere (0 : Euc m) 1`:
  set μG' := μG.restrict N₀ᶜ
  have hμG'_univ : μG' Set.univ = μG Set.univ := by
    rw [Measure.restrict_apply_univ, measure_compl hN₀_meas (measure_ne_top μG _),
      hN₀_null, tsub_zero]
  have hortho_inv : ∀ (ε : ℝ) (hε : |ε| = 1) (h : Matrix.orthogonalGroup (Fin m) ℝ),
      (μG'.map (croftonProjSphere hm ε)).map (sphereOrthoAct h) =
        μG'.map (croftonProjSphere hm ε) := by
    intro ε hε h
    set H := TauCeti.orthogonalBlockSucc ℝ m h
    have hH_last : Matrix.UnitaryGroup.toLinearIsometryEquiv H e_last = e_last := by
      have hfix := (TauCeti.exists_orthogonalBlockSucc_eq_iff_mulVec_single ℝ m H).mp ⟨h, rfl⟩
      ext i
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      exact congrFun hfix i
    have hH_N₀ : (fun g ↦ H * g) ⁻¹' N₀ᶜ = N₀ᶜ := by
      ext g
      simp only [mem_preimage, mem_compl_iff, N₀, Set.mem_ofPred_eq,
        TauCeti.coe_orthogonalGroupLastColumn,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
      have hin : ⟪e_last, (Matrix.UnitaryGroup.toLinearIsometryEquiv H)
          ((Matrix.UnitaryGroup.toLinearIsometryEquiv g)
            (EuclideanSpace.single (Fin.last m) 1))⟫ =
          ⟪e_last, (Matrix.UnitaryGroup.toLinearIsometryEquiv g)
            (EuclideanSpace.single (Fin.last m) 1)⟫ := by
        conv_lhs => rw [← hH_last]
        exact (Matrix.UnitaryGroup.toLinearIsometryEquiv H).inner_map_map e_last _
      rw [hin]
    have hH_cp : ∀ g, croftonPoint e_last (H * g) =
        Matrix.UnitaryGroup.toLinearIsometryEquiv H (croftonPoint e_last g) := by
      intro g
      have h1 : ⟪e_last, Matrix.UnitaryGroup.toLinearIsometryEquiv (H * g)
          (EuclideanSpace.single (Fin.last m) 1)⟫ =
          ⟪e_last, Matrix.UnitaryGroup.toLinearIsometryEquiv g
            (EuclideanSpace.single (Fin.last m) 1)⟫ := by
        rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
        conv_lhs => rw [← hH_last]
        exact (Matrix.UnitaryGroup.toLinearIsometryEquiv H).inner_map_map e_last _
      have h2 : ⟪e_last, Matrix.UnitaryGroup.toLinearIsometryEquiv (H * g)
          (EuclideanSpace.single 0 1)⟫ =
          ⟪e_last, Matrix.UnitaryGroup.toLinearIsometryEquiv g
            (EuclideanSpace.single 0 1)⟫ := by
        rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
        conv_lhs => rw [← hH_last]
        exact (Matrix.UnitaryGroup.toLinearIsometryEquiv H).inner_map_map e_last _
      set v_g : Euc (m + 1) :=
        ⟪e_last, Matrix.UnitaryGroup.toLinearIsometryEquiv g
          (EuclideanSpace.single (Fin.last m) 1)⟫ •
          Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single 0 1) -
        ⟪e_last, Matrix.UnitaryGroup.toLinearIsometryEquiv g
          (EuclideanSpace.single 0 1)⟫ •
          Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single (Fin.last m) 1)
      have hv_Hg : ⟪e_last, Matrix.UnitaryGroup.toLinearIsometryEquiv (H * g)
            (EuclideanSpace.single (Fin.last m) 1)⟫ •
            Matrix.UnitaryGroup.toLinearIsometryEquiv (H * g) (EuclideanSpace.single 0 1) -
          ⟪e_last, Matrix.UnitaryGroup.toLinearIsometryEquiv (H * g)
            (EuclideanSpace.single 0 1)⟫ •
            Matrix.UnitaryGroup.toLinearIsometryEquiv (H * g)
              (EuclideanSpace.single (Fin.last m) 1) =
          Matrix.UnitaryGroup.toLinearIsometryEquiv H v_g := by
        rw [h1, h2]
        simp only [v_g, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, map_sub, map_smul]
      change ‖_‖⁻¹ • _ =
        Matrix.UnitaryGroup.toLinearIsometryEquiv H (‖v_g‖⁻¹ • v_g)
      rw [hv_Hg, LinearIsometryEquiv.norm_map, map_smul]
    have hm_mulH : Measurable (fun g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦ H * g) :=
      (continuous_const.mul continuous_id : Continuous fun g ↦ H * g).measurable
    have hH_map : μG'.map (fun g ↦ H * g) = μG' := by
      ext B hB
      rw [Measure.map_apply hm_mulH hB,
        Measure.restrict_apply (hB.preimage hm_mulH),
        Measure.restrict_apply hB]
      have hpre_inter : ((fun g ↦ H * g) ⁻¹' B) ∩ N₀ᶜ =
          (fun g ↦ H * g) ⁻¹' (B ∩ N₀ᶜ) := by
        rw [preimage_inter, hH_N₀]
      rw [hpre_inter, ← Measure.map_apply hm_mulH (hB.inter hN₀_meas.compl),
        MeasureTheory.map_mul_left_eq_self μG H]
    have hm_act : Measurable (sphereOrthoAct h) :=
      (continuous_sphereOrthoAct_pair m).comp (continuous_const.prodMk continuous_id) |>.measurable
    have hm_proj : Measurable (croftonProjSphere hm ε) := measurable_croftonProjSphere hm ε
    conv_rhs => rw [← hH_map]
    rw [Measure.map_map hm_act hm_proj, Measure.map_map hm_proj hm_mulH]
    refine Measure.map_congr ((ae_restrict_mem hN₀_meas.compl).mono fun g hg ↦ ?_)
    have hHg : H * g ∈ N₀ᶜ := by rwa [← mem_preimage, hH_N₀]
    apply Subtype.ext
    apply (eucCastSuccLI m).injective
    have hc1 := croftonProjSphere_cast hm hε hHg
    have hc2 := croftonProjSphere_cast hm hε hg
    dsimp only [Function.comp_apply, sphereOrthoAct]
    rw [← blockSucc_apply_eucCastSuccLI h, hc2, hc1, hH_cp g, map_smul]
  -- Apply `orthoInvariant_sphere_measure_eq_smul` to `ε = 1` and `ε = -1`:
  set volSph := (volume : Measure (Euc m)).toSphere
  set S_A : Set (Metric.sphere (0 : Euc m) 1) :=
    (fun z : Metric.sphere (0 : Euc m) 1 ↦ eucCastSuccLI m z.1) ⁻¹' A₀
  have hSA_meas : MeasurableSet S_A :=
    hA₀_meas.preimage ((eucCastSuccLI m).continuous.comp continuous_subtype_val).measurable
  have hvolSph_SA : volSph S_A = (μHE[m - 1] : Measure (Euc (m + 1))) A₀ := by
    have hemb := MeasurableEmbedding.subtype_coe
      (isClosed_sphere (x := (0 : Euc m)) (ε := 1)).measurableSet
    dsimp only [volSph]
    rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
      finrank_euclideanSpace_fin, hemb.comap_apply,
      ← (eucCastSuccLI m).isometry.euclideanHausdorffMeasure_image]
    congr 1
    ext w
    simp only [mem_image, S_A, mem_preimage]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact hz
    · intro hw
      obtain ⟨y, hy, rfl⟩ := (range_eucCastSuccLI_inter_sphere m).symm.subset (hA₀_sub hw)
      exact ⟨y, ⟨⟨y, hy⟩, hw, rfl⟩, rfl⟩
  have hvolSph_univ :
      volSph Set.univ = (μHE[m - 1] : Measure (Euc (m + 1))) (equatorOfNormal e_last) := by
    have hemb := MeasurableEmbedding.subtype_coe
      (isClosed_sphere (x := (0 : Euc m)) (ε := 1)).measurableSet
    dsimp only [volSph]
    rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
      finrank_euclideanSpace_fin, hemb.comap_apply, image_univ, Subtype.range_coe,
      ← range_eucCastSuccLI_inter_sphere m,
      (eucCastSuccLI m).isometry.euclideanHausdorffMeasure_image]
  have hμG'_eq_μG : μG' = μG := by
    dsimp only [μG']
    conv_rhs => rw [← Measure.restrict_univ (μ := μG)]
    refine Measure.restrict_congr_set ?_
    filter_upwards [compl_mem_ae_iff.mpr hN₀_null] with g hg
    simp [hg]
  have hterm : ∀ (ε : ℝ) (hε : |ε| = 1),
      (∫⁻ g, A₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ε • croftonPoint e_last g) ∂μG) *
        (μHE[m - 1] : Measure (Euc (m + 1))) (equatorOfNormal e_last) =
      μG Set.univ * (μHE[m - 1] : Measure (Euc (m + 1))) A₀ := by
    intro ε hε
    have hm_proj : Measurable (croftonProjSphere hm ε) := measurable_croftonProjSphere hm ε
    have hrest_eq : ∫⁻ g, A₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ε • croftonPoint e_last g) ∂μG =
        ∫⁻ g, A₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ε • croftonPoint e_last g) ∂μG' := by
      rw [hμG'_eq_μG]
    have hmap_SA : (μG'.map (croftonProjSphere hm ε)) S_A =
        ∫⁻ g, A₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ε • croftonPoint e_last g) ∂μG' := by
      rw [Measure.map_apply hm_proj hSA_meas,
        ← lintegral_indicator_one (hSA_meas.preimage hm_proj)]
      refine lintegral_congr_ae ((ae_restrict_mem hN₀_meas.compl).mono fun g hg ↦ ?_)
      have hmem_iff : g ∈ croftonProjSphere hm ε ⁻¹' S_A ↔ ε • croftonPoint e_last g ∈ A₀ := by
        simp only [mem_preimage, S_A, croftonProjSphere_cast hm hε hg, e_last]
      dsimp only
      by_cases hA_mem : ε • croftonPoint e_last g ∈ A₀
      · rw [Set.indicator_of_mem (hmem_iff.mpr hA_mem), Set.indicator_of_mem hA_mem]
        rfl
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hA_mem), Set.indicator_of_notMem hA_mem]
    have hinv_eq := congrArg (fun ν : Measure _ ↦ ν S_A)
      (orthoInvariant_sphere_measure_eq_smul hm
        (μG'.map (croftonProjSphere hm ε)) (hortho_inv ε hε))
    simp only [smul_apply, smul_eq_mul,
      Measure.map_apply hm_proj MeasurableSet.univ, preimage_univ, hμG'_univ] at hinv_eq
    rw [hrest_eq, ← hmap_SA, ← hvolSph_univ, ← hvolSph_SA, mul_comm, hinv_eq]
  have h1 := hterm 1 (by norm_num)
  have hm1 := hterm (-1) (by norm_num)
  simp only [one_smul, neg_one_smul] at h1 hm1
  have hm_ind : Measurable
      (fun g ↦ A₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (croftonPoint e_last g)) :=
    (measurable_const.indicator hA₀_meas).comp (measurable_croftonPoint e_last)
  have hsum_lint : ∫⁻ g, ((A₀ ∩ greatCircle g).encard : ℝ≥0∞) ∂μG =
      (∫⁻ g, A₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (croftonPoint e_last g) ∂μG) +
        ∫⁻ g, A₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (-croftonPoint e_last g) ∂μG := by
    rw [lintegral_congr_ae hae_pair, lintegral_add_left hm_ind]
  rw [hsum_lint, add_mul, h1, hm1, ← two_mul, mul_assoc]

end SphericalCrofton

/-! ### 5. Polyhedral Tangent Cone, Spherical Vertex Link & Crofton Density Bound -/

section TangentConeAndCrofton

variable {d : ℕ} (P : ConvexPolytope d)

/-- **Polyhedral Tangent Cone (`polytopeTangentCone`)** at a vertex $v \in V(P)$:
$C_v(P) := \overline{\bigcup_{t > 0} t(P - v)} \subseteq \mathbb{R}^d$. -/
def polytopeTangentCone (v : P.Vertex) : Set (Euc d) :=
  closure (⋃ (t : ℝ) (_ : 0 < t), (fun y : Euc d ↦ t • (y - v.1)) '' P.carrier)

/-- **Spherical Vertex Link (`sphericalVertexLink`)** at a vertex $v \in V(P)$:
$\Sigma_v(\partial P) := \partial C_v(P) \cap S^{d - 1} \subseteq \mathbb{R}^d$. -/
def sphericalVertexLink (v : P.Vertex) : Set (Euc d) :=
  frontier (polytopeTangentCone P v) ∩ Metric.sphere 0 1

/-- Active facets of $P$ incident to vertex $v$. -/
def activeFacets (v : P.Vertex) : Finset P.Facet :=
  P.facets.filter fun F ↦ v ∈ F.vertices

theorem mem_activeFacets_iff (v : P.Vertex) (F : P.Facet) :
    F ∈ activeFacets P v ↔ v.1 ∈ F.carrier := by
  simp [activeFacets, ConvexPolytope.facets, ConvexPolytope.Facet.mem_vertices_iff]

theorem isClosed_sphericalVertexLink (v : P.Vertex) : IsClosed (sphericalVertexLink P v) :=
  isClosed_frontier.inter isClosed_sphere

/-- A point `y ∈ P.carrier` satisfying `⟪facetNormal P F, y - boundaryCenter P⟫ = facetSupport P F`
lies in `F.carrier`. -/
private theorem bg_mem_facet_of_inner_facetNormal_eq (F : P.Facet) {y : Euc d}
    (hyP : y ∈ P.carrier)
    (hy_eq : ⟪facetNormal P F, y - boundaryCenter P⟫ = facetSupport P F) :
    y ∈ F.carrier := by
  obtain ⟨y₀, hy₀⟩ := F.nonempty
  have hu_norm : ‖facetNormal P F‖ = 1 := norm_facetNormal P F
  have hu_ne : facetNormal P F ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hvspan_le : vectorSpan ℝ F.carrier ≤ (ℝ ∙ facetNormal P F)ᗮ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hy₀, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub]
    have hz1 := inner_facetNormal_eq_on_facet P F hz
    have hy01 := inner_facetNormal_eq_on_facet P F hy₀
    have hsub : z - y₀ = (z - boundaryCenter P) - (y₀ - boundaryCenter P) := by abel
    rw [hsub, inner_sub_right, hz1, hy01, sub_self]
  have hdim1 : finrank ℝ (vectorSpan ℝ F.carrier) = d - 1 := by
    have := F.finrank_add_one; omega
  have hdim2 : finrank ℝ (ℝ ∙ facetNormal P F)ᗮ = d - 1 := by
    have h1 := (ℝ ∙ facetNormal P F).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at h1
    omega
  have hvspan_eq : vectorSpan ℝ F.carrier = (ℝ ∙ facetNormal P F)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hvspan_le (hdim1.trans hdim2.symm)
  have hdiff_orth : y -ᵥ y₀ ∈ (affineSpan ℝ F.carrier).direction := by
    rw [direction_affineSpan, hvspan_eq, Submodule.mem_orthogonal_singleton_iff_inner_right,
      vsub_eq_sub]
    have hy01 := inner_facetNormal_eq_on_facet P F hy₀
    have hsub : y - y₀ = (y - boundaryCenter P) - (y₀ - boundaryCenter P) := by abel
    rw [hsub, inner_sub_right, hy_eq, hy01, sub_self]
  have hy_aff : y ∈ affineSpan ℝ F.carrier := by
    have hvadd := AffineSubspace.vadd_mem_of_mem_direction hdiff_orth
      (subset_affineSpan ℝ F.carrier hy₀)
    rwa [vsub_vadd] at hvadd
  obtain ⟨ℓ, hℓ⟩ := F.isExposed F.nonempty
  have hy₀_mem : y₀ ∈ {z ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy₀
  have hℓ_on : Set.EqOn ℓ.toLinearMap.toAffineMap (AffineMap.const ℝ (Euc d) (ℓ y₀)) F.carrier :=
    fun z hz ↦ by
      have hz_mem : z ∈ {x ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ x} := hℓ ▸ hz
      exact le_antisymm (hy₀_mem.2 z hz_mem.1) (hz_mem.2 y₀ hy₀_mem.1)
  have hℓ_y : ℓ y = ℓ y₀ := AffineMap.eqOn_affineSpan hℓ_on hy_aff
  rw [hℓ]
  exact ⟨hyP, fun w hw ↦ (hy₀_mem.2 w hw).trans_eq hℓ_y.symm⟩

/-- Positive radius `r_cone > 0` around a vertex `v` within which `P.carrier - v` coincides with
the intersection of active facet half-spaces and avoids all inactive facets. -/
private theorem exists_vertex_cone_ball (hd : 1 ≤ d) (v : P.Vertex) :
    ∃ r_cone : ℝ, 0 < r_cone ∧
      ∀ w : Euc d, ‖w‖ < r_cone →
        ((v.1 + w ∈ P.carrier ↔ ∀ F ∈ activeFacets P v, ⟪facetNormal P F, w⟫ ≤ 0) ∧
          ∀ G ∈ P.facets, G ∉ activeFacets P v → v.1 + w ∉ G.carrier) := by
  classical
  let inactive := P.facets.filter fun G ↦ G ∉ activeFacets P v
  have hgap : ∀ G ∈ inactive,
      0 < facetSupport P G - ⟪facetNormal P G, v.1 - boundaryCenter P⟫ := by
    intro G hG
    have hnot : v.1 ∉ G.carrier := by
      have := (Finset.mem_filter.mp hG).2
      rwa [mem_activeFacets_iff] at this
    have hle := inner_facetNormal_le_on_carrier P G v.2.1
    have hne : ⟪facetNormal P G, v.1 - boundaryCenter P⟫ ≠ facetSupport P G :=
      fun heq ↦ hnot (bg_mem_facet_of_inner_facetNormal_eq P G v.2.1 heq)
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  let r_cone : ℝ :=
    if hne : inactive.Nonempty then
      inactive.inf' hne fun G ↦ facetSupport P G - ⟪facetNormal P G, v.1 - boundaryCenter P⟫
    else 1
  have hr_pos : 0 < r_cone := by
    dsimp only [r_cone]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr hgap
    · exact zero_lt_one
  refine ⟨r_cone, hr_pos, fun w hw ↦ ?_⟩
  have hinact_lt : ∀ G : P.Facet, G ∈ P.facets → G ∉ activeFacets P v →
      ⟪facetNormal P G, (v.1 + w) - boundaryCenter P⟫ < facetSupport P G := by
    intro G hGP hG_not
    have hG_in : G ∈ inactive := Finset.mem_filter.mpr ⟨hGP, hG_not⟩
    have hne : inactive.Nonempty := ⟨G, hG_in⟩
    have hr_le : r_cone ≤ facetSupport P G - ⟪facetNormal P G, v.1 - boundaryCenter P⟫ := by
      dsimp only [r_cone]
      split_ifs
      exact Finset.inf'_le _ hG_in
    have hsub : (v.1 + w) - boundaryCenter P = (v.1 - boundaryCenter P) + w := by abel
    have hin_w : ⟪facetNormal P G, w⟫ ≤ ‖w‖ := by
      calc ⟪facetNormal P G, w⟫ ≤ ‖facetNormal P G‖ * ‖w‖ := real_inner_le_norm _ _
        _ = ‖w‖ := by rw [norm_facetNormal, one_mul]
    rw [hsub, inner_add_right]
    linarith
  refine ⟨⟨fun hmem F hF ↦ ?_, fun hall ↦ ?_⟩, fun G hGP hG_not hmemG ↦ ?_⟩
  · have hle := inner_facetNormal_le_on_carrier P F hmem
    have heq := inner_facetNormal_eq_on_facet P F ((mem_activeFacets_iff P v F).mp hF)
    have hsub : (v.1 + w) - boundaryCenter P = (v.1 - boundaryCenter P) + w := by abel
    rw [hsub, inner_add_right, heq] at hle
    linarith
  · rw [carrier_eq_inter_facetHalfspaces P hd]
    intro F hFP
    by_cases hFa : F ∈ activeFacets P v
    · have heq := inner_facetNormal_eq_on_facet P F ((mem_activeFacets_iff P v F).mp hFa)
      have hsub : (v.1 + w) - boundaryCenter P = (v.1 - boundaryCenter P) + w := by abel
      rw [hsub, inner_add_right, heq]
      linarith [hall F hFa]
    · exact (hinact_lt F hFP hFa).le
  · exact (hinact_lt G hGP hG_not).ne (inner_facetNormal_eq_on_facet P G hmemG)

/-- Exact half-space representation of `polytopeTangentCone P v`:
$C_v(P) = \{w \in \mathbb{R}^d :
  \forall F \in \mathcal{F}_v(P),\, \langle u_F, w\rangle \le 0\}$. -/
theorem polytopeTangentCone_eq_halfspaces (hd : 1 ≤ d) (v : P.Vertex) :
    polytopeTangentCone P v =
      {w : Euc d | ∀ F ∈ activeFacets P v, ⟪facetNormal P F, w⟫ ≤ 0} := by
  set H : Set (Euc d) := {w : Euc d | ∀ F ∈ activeFacets P v, ⟪facetNormal P F, w⟫ ≤ 0}
  have hH_closed : IsClosed H := by
    have h_eq : H = ⋂ F ∈ activeFacets P v, {w : Euc d | ⟪facetNormal P F, w⟫ ≤ 0} := by
      ext w; simp [H]
    rw [h_eq]
    exact isClosed_biInter fun F _ ↦ isClosed_le (continuous_const.inner continuous_id)
      continuous_const
  apply Subset.antisymm
  · refine closure_minimal ?_ hH_closed
    rintro w hw
    simp only [mem_iUnion, mem_image] at hw
    obtain ⟨t, ht, y, hyP, rfl⟩ := hw
    intro F hF
    have hy_le := inner_facetNormal_le_on_carrier P F hyP
    have hv_eq := inner_facetNormal_eq_on_facet P F ((mem_activeFacets_iff P v F).mp hF)
    have hsub : y - v.1 = (y - boundaryCenter P) - (v.1 - boundaryCenter P) := by abel
    rw [inner_smul_right, hsub, inner_sub_right, hv_eq]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)
  · obtain ⟨r_cone, hr_pos, hcone⟩ := exists_vertex_cone_ball P hd v
    intro w hw
    let t : ℝ := (‖w‖ + 1) / (r_cone / 2)
    have ht_pos : 0 < t := by positivity
    have htw_norm : ‖t⁻¹ • w‖ < r_cone := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos]
      have h1 : t⁻¹ * (‖w‖ + 1) = r_cone / 2 := by
        dsimp only [t]
        field_simp [hr_pos.ne', (by positivity : (0 : ℝ) < ‖w‖ + 1).ne']
      have hle : t⁻¹ * ‖w‖ ≤ t⁻¹ * (‖w‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht_pos.le)
      linarith
    have htw_H : ∀ F ∈ activeFacets P v, ⟪facetNormal P F, t⁻¹ • w⟫ ≤ 0 := fun F hF ↦ by
      rw [inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) (hw F hF)
    have hyP : v.1 + t⁻¹ • w ∈ P.carrier := (hcone _ htw_norm).1.mpr htw_H
    refine subset_closure (Set.mem_iUnion₂.mpr ⟨t, ht_pos, v.1 + t⁻¹ • w, hyP, ?_⟩)
    dsimp only
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]

/-- Interior of `polytopeTangentCone P v`:
$\mathrm{int}\,C_v(P) = \{w : \forall F \in \mathcal{F}_v(P),\, \langle u_F, w\rangle < 0\}$. -/
private theorem interior_polytopeTangentCone_eq (hd : 1 ≤ d) (v : P.Vertex) :
    interior (polytopeTangentCone P v) =
      {w : Euc d | ∀ F ∈ activeFacets P v, ⟪facetNormal P F, w⟫ < 0} := by
  rw [polytopeTangentCone_eq_halfspaces P hd v]
  set U : Set (Euc d) := {w : Euc d | ∀ F ∈ activeFacets P v, ⟪facetNormal P F, w⟫ < 0}
  have hU_open : IsOpen U := by
    have h_eq : U = ⋂ F ∈ activeFacets P v, {w : Euc d | ⟪facetNormal P F, w⟫ < 0} := by
      ext w; simp [U]
    rw [h_eq]
    exact isOpen_biInter_finset fun F _ ↦
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
  apply Subset.antisymm
  · intro w hw F hF
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
    have hmem : w + (ε / 2) • facetNormal P F ∈
        {z : Euc d | ∀ G ∈ activeFacets P v, ⟪facetNormal P G, z⟫ ≤ 0} := by
      apply interior_subset (hball _)
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), norm_facetNormal, mul_one]
      exact half_lt_self hε
    have hle := hmem F hF
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_facetNormal,
      one_pow, mul_one] at hle
    linarith
  · exact interior_maximal (fun w hw F hF ↦ (hw F hF).le) hU_open

/-- Frontier of `polytopeTangentCone P v` as the finite union of active facet cones. -/
theorem frontier_polytopeTangentCone_eq_biUnion (hd : 1 ≤ d) (v : P.Vertex) :
    frontier (polytopeTangentCone P v) =
      ⋃ F ∈ activeFacets P v, {w ∈ polytopeTangentCone P v | ⟪facetNormal P F, w⟫ = 0} := by
  have hclosed : IsClosed (polytopeTangentCone P v) := isClosed_closure
  rw [frontier, hclosed.closure_eq, interior_polytopeTangentCone_eq P hd v,
    polytopeTangentCone_eq_halfspaces P hd v]
  ext w
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_forall, not_lt, mem_iUnion]
  constructor
  · rintro ⟨hw, F, hF, hge⟩
    exact ⟨F, hF, hw, le_antisymm (hw F hF) hge⟩
  · rintro ⟨F, hF, hw, heq⟩
    exact ⟨hw, F, hF, heq.ge⟩

/-- Decomposition of `sphericalVertexLink P v` across equatorial $(d - 2)$-spheres of active facets.
-/
theorem sphericalVertexLink_eq_biUnion (hd : 1 ≤ d) (v : P.Vertex) :
    sphericalVertexLink P v =
      ⋃ F ∈ activeFacets P v, (sphericalVertexLink P v ∩ equatorOfNormal (facetNormal P F)) := by
  ext w
  simp only [sphericalVertexLink, mem_inter_iff, Metric.mem_sphere, dist_zero_right,
    equatorOfNormal, Set.mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hw_fr, hw_norm⟩
    rw [frontier_polytopeTangentCone_eq_biUnion P hd v] at hw_fr
    obtain ⟨F, hF, hw_cone, hw_orth⟩ := Set.mem_iUnion₂.mp hw_fr
    refine ⟨F, hF, ⟨?_, hw_norm⟩, hw_norm, hw_orth⟩
    rw [frontier_polytopeTangentCone_eq_biUnion P hd v]
    exact Set.mem_iUnion₂.mpr ⟨F, hF, hw_cone, hw_orth⟩
  · rintro ⟨_, _, ⟨hw_fr, hw_norm⟩, _⟩
    exact ⟨hw_fr, hw_norm⟩

/-- **Strict Open-Hemisphere Containment of `polytopeTangentCone P v \ {0}`**:
because `{v.1}` is an exposed vertex of `P`, there exists a unit vector `u₀` such that
`⟪u₀, w⟫ < 0` for all nonzero `w ∈ polytopeTangentCone P v`. -/
theorem exists_hemisphere_normal_polytopeTangentCone (hd : 1 ≤ d) (v : P.Vertex) :
    ∃ u₀ : Euc d, ‖u₀‖ = 1 ∧ ∀ w ∈ polytopeTangentCone P v, w ≠ 0 → ⟪u₀, w⟫ < 0 := by
  classical
  obtain ⟨ℓ, hℓ⟩ := P.isExposed_singleton_vertex v (Set.singleton_nonempty v.1)
  let u_raw : Euc d := (InnerProductSpace.toDual ℝ (Euc d)).symm ℓ
  have hu_apply : ∀ z : Euc d, ⟪u_raw, z⟫ = ℓ z :=
    fun _ ↦ InnerProductSpace.toDual_symm_apply
  have hc_ne_v : boundaryCenter P ≠ v.1 := by
    intro hcv
    have hv_fr := P.vertex_mem_frontier hd v
    rw [← hcv, frontier] at hv_fr
    exact hv_fr.2 (boundaryCenter_mem_interior P)
  have hv_mem_exp : v.1 ∈ {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ z ≤ ℓ x} :=
    hℓ ▸ Set.mem_singleton v.1
  have hc_lt : ℓ (boundaryCenter P) < ℓ v.1 := by
    refine lt_of_le_of_ne (hv_mem_exp.2 _ (interior_subset (boundaryCenter_mem_interior P)))
      fun heq ↦ hc_ne_v ?_
    have hc_in : boundaryCenter P ∈ ({v.1} : Set (Euc d)) := by
      rw [hℓ]
      exact ⟨interior_subset (boundaryCenter_mem_interior P),
        fun z hz ↦ (hv_mem_exp.2 z hz).trans_eq heq.symm⟩
    exact Set.mem_singleton_iff.mp hc_in
  have hu_ne : u_raw ≠ 0 := by
    intro h0
    have : ℓ v.1 - ℓ (boundaryCenter P) = 0 := by
      rw [← map_sub, ← hu_apply, h0, inner_zero_left]
    linarith
  have hu_pos : 0 < ‖u_raw‖ := norm_pos_iff.mpr hu_ne
  let u₀ : Euc d := ‖u_raw‖⁻¹ • u_raw
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu_pos.ne']
  have hu₀_neg : ∀ z ∈ P.carrier, z ≠ v.1 → ⟪u₀, z - v.1⟫ < 0 := by
    intro z hzP hzv
    have hz_le : ℓ z ≤ ℓ v.1 := hv_mem_exp.2 z hzP
    have hz_ne : ℓ z ≠ ℓ v.1 := fun heq ↦ hzv (Set.mem_singleton_iff.mp (by
      rw [hℓ]
      exact ⟨hzP, fun w hw ↦ (hv_mem_exp.2 w hw).trans_eq heq.symm⟩))
    have hz_lt : ℓ z - ℓ v.1 < 0 := sub_neg.mpr (lt_of_le_of_ne hz_le hz_ne)
    dsimp only [u₀]
    rw [real_inner_smul_left, hu_apply, map_sub]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hu_pos) hz_lt
  let V' : Finset P.Vertex := (Finset.univ : Finset P.Vertex).erase v
  have hV'_ne : V'.Nonempty := by
    have hcard : 2 ≤ Fintype.card P.Vertex := P.card_vertex_ge_two hd
    have herase : V'.card + 1 = Fintype.card P.Vertex :=
      Finset.card_erase_add_one (Finset.mem_univ v)
    exact Finset.card_pos.mp (by omega)
  let δ : ℝ := V'.inf' hV'_ne fun u ↦ -⟪u₀, u.1 - v.1⟫ / ‖u.1 - v.1‖
  have hδ_pos : 0 < δ := by
    refine (Finset.lt_inf'_iff hV'_ne).mpr fun u hu ↦ ?_
    have huv : u.1 ≠ v.1 := fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)
    have hn : 0 < ‖u.1 - v.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    have hin : 0 < -⟪u₀, u.1 - v.1⟫ := neg_pos.mpr (hu₀_neg u.1 u.2.1 huv)
    exact div_pos hin hn
  -- Convex set `{y | ⟪u₀, y - v.1⟫ + δ * ‖y - v.1‖ ≤ 0}` contains all vertices of `P`:
  set S_δ : Set (Euc d) := {y : Euc d | ⟪u₀, y - v.1⟫ + δ * ‖y - v.1‖ ≤ 0}
  have hS_conv : Convex ℝ S_δ := by
    intro x hx y hy a b ha hb hab
    show ⟪u₀, (a • x + b • y) - v.1⟫ + δ * ‖(a • x + b • y) - v.1‖ ≤ 0
    have hsub : (a • x + b • y) - v.1 = a • (x - v.1) + b • (y - v.1) := by
      calc (a • x + b • y) - v.1 = a • x + b • y - (a + b) • v.1 := by rw [hab, one_smul]
        _ = a • (x - v.1) + b • (y - v.1) := by rw [add_smul, smul_sub, smul_sub]; abel
    have htri : ‖a • (x - v.1) + b • (y - v.1)‖ ≤ a * ‖x - v.1‖ + b * ‖y - v.1‖ := by
      calc ‖a • (x - v.1) + b • (y - v.1)‖
          ≤ ‖a • (x - v.1)‖ + ‖b • (y - v.1)‖ := norm_add_le _ _
        _ = a * ‖x - v.1‖ + b * ‖y - v.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : ⟪u₀, x - v.1⟫ + δ * ‖x - v.1‖ ≤ 0 := hx
    have hy' : ⟪u₀, y - v.1⟫ + δ * ‖y - v.1‖ ≤ 0 := hy
    nlinarith [mul_le_mul_of_nonneg_left htri hδ_pos.le]
  have hP_sub_S : P.carrier ⊆ S_δ := by
    rw [P.carrier_eq_convexHull_range_vertex]
    refine convexHull_min ?_ hS_conv
    rintro _ ⟨u, rfl⟩
    show ⟪u₀, u.1 - v.1⟫ + δ * ‖u.1 - v.1‖ ≤ 0
    by_cases huv : u = v
    · subst huv; simp
    · have hu_in : u ∈ V' := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
      have hδ_le : δ ≤ -⟪u₀, u.1 - v.1⟫ / ‖u.1 - v.1‖ := Finset.inf'_le _ hu_in
      have hn : 0 < ‖u.1 - v.1‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ huv (Subtype.ext h))
      have hmul := (le_div_iff₀ hn).mp hδ_le
      linarith
  have hcone_sub : polytopeTangentCone P v ⊆ {w : Euc d | ⟪u₀, w⟫ + δ * ‖w‖ ≤ 0} := by
    refine closure_minimal ?_ (isClosed_le
      ((continuous_const.inner continuous_id).add (continuous_const.mul continuous_norm))
      continuous_const)
    rintro w hw
    simp only [mem_iUnion, mem_image] at hw
    obtain ⟨t, ht, y, hyP, rfl⟩ := hw
    have hyS : ⟪u₀, y - v.1⟫ + δ * ‖y - v.1‖ ≤ 0 := hP_sub_S hyP
    show ⟪u₀, t • (y - v.1)⟫ + δ * ‖t • (y - v.1)‖ ≤ 0
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  refine ⟨u₀, hu₀_norm, fun w hw hw0 ↦ ?_⟩
  have hle : ⟪u₀, w⟫ + δ * ‖w‖ ≤ 0 := hcone_sub hw
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  nlinarith

/-- Open-hemisphere containment of `sphericalVertexLink P v`. -/
theorem exists_hemisphere_normal_sphericalVertexLink (hd : 1 ≤ d) (v : P.Vertex) :
    ∃ u₀ : Euc d, ‖u₀‖ = 1 ∧ ∀ w ∈ sphericalVertexLink P v, ⟪u₀, w⟫ < 0 := by
  obtain ⟨u₀, hu₀, hneg⟩ := exists_hemisphere_normal_polytopeTangentCone P hd v
  refine ⟨u₀, hu₀, fun w ⟨hw_fr, hw_sph⟩ ↦ hneg w (isClosed_closure.frontier_subset hw_fr) ?_⟩
  intro h0
  rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw_sph
  exact zero_ne_one hw_sph

end TangentConeAndCrofton

section CroftonProof

open scoped Pointwise
attribute [local instance] starRingOfComm

/-- **At-Most-2 Great-Circle Intersection Bound**:
for `P : ConvexPolytope (m + 1)` (`1 ≤ m`), `v : P.Vertex`, and any `g ∈ O(m + 1)` whose last
column `g e_last` is not orthogonal to any active facet normal of `v`, the great circle
`greatCircle g` meets `sphericalVertexLink P v` in at most `2` points. -/
private theorem encard_sphericalVertexLink_inter_greatCircle_le_two {m : ℕ} (hm : 1 ≤ m)
    (P : ConvexPolytope (m + 1)) (v : P.Vertex)
    {g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
    (hg : ∀ F ∈ activeFacets P v,
      ⟪facetNormal P F, (TauCeti.orthogonalGroupLastColumn m g : Euc (m + 1))⟫ ≠ 0) :
    (sphericalVertexLink P v ∩ greatCircle g).encard ≤ 2 := by
  have hd1 : 1 ≤ m + 1 := by omega
  obtain ⟨u₀, _, hu₀_neg⟩ := exists_hemisphere_normal_sphericalVertexLink P hd1 v
  set S := sphericalVertexLink P v ∩ greatCircle g
  by_contra hgt
  push Not at hgt
  -- Extract 3 pairwise distinct points `w₁, w₂, w₃ ∈ S`:
  have hS_ne1 : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.encard_empty] at hgt
    exact not_lt_of_ge zero_le_two hgt
  obtain ⟨w₁, hw₁⟩ := hS_ne1
  have hS_ne2 : (S \ {w₁}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle := (Set.encard_le_encard hemp).trans (by simp : ({w₁} : Set _).encard ≤ 2)
    exact not_lt_of_ge hle hgt
  obtain ⟨w₂, hw₂, hw₂₁⟩ := hS_ne2
  have hS_ne3 : (S \ {w₁, w₂}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle2 : ({w₁, w₂} : Set (Euc (m + 1))).encard ≤ 2 := by
      by_cases hw12 : w₁ = w₂
      · subst hw12; simp
      · rw [Set.encard_pair hw12]
    exact not_lt_of_ge ((Set.encard_le_encard hemp).trans hle2) hgt
  obtain ⟨w₃, hw₃, hw₃_not⟩ := hS_ne3
  have hw₃₁ : w₃ ≠ w₁ := fun h ↦ hw₃_not (Or.inl h)
  have hw₃₂ : w₃ ≠ w₂ := fun h ↦ hw₃_not (Or.inr h)
  let L := Matrix.UnitaryGroup.toLinearIsometryEquiv g
  set a : Euc (m + 1) := L (EuclideanSpace.single 0 1)
  set b : Euc (m + 1) := L (EuclideanSpace.single (Fin.last m) 1)
  have h0_ne : (0 : Fin (m + 1)) ≠ Fin.last m := by simp [Fin.ext_iff]; omega
  have ha_norm : ‖a‖ = 1 := by dsimp only [a]; rw [LinearIsometryEquiv.norm_map]; simp
  have hb_norm : ‖b‖ = 1 := by dsimp only [b]; rw [LinearIsometryEquiv.norm_map]; simp
  have hab_orth : ⟪a, b⟫ = 0 := by
    dsimp only [a, b]; rw [LinearIsometryEquiv.inner_map_map]
    simp [EuclideanSpace.inner_single_right, h0_ne]
  -- Rescale `w₁, w₂, w₃` onto the affine slice `{z ∈ span {a, b} | ⟪u₀, z⟫ = -1}`:
  let s : Fin 3 → ℝ := ![(-⟪u₀, w₁⟫), (-⟪u₀, w₂⟫), (-⟪u₀, w₃⟫)]
  let w_pt : Fin 3 → Euc (m + 1) := ![w₁, w₂, w₃]
  have hw_mem : ∀ i : Fin 3, w_pt i ∈ S := by
    intro i; fin_cases i <;> assumption
  have hs_pos : ∀ i : Fin 3, 0 < s i := by
    intro i
    fin_cases i
    · exact neg_pos.mpr (hu₀_neg w₁ hw₁.1)
    · exact neg_pos.mpr (hu₀_neg w₂ hw₂.1)
    · exact neg_pos.mpr (hu₀_neg w₃ hw₃.1)
  let z_pt : Fin 3 → Euc (m + 1) := fun i ↦ (s i)⁻¹ • w_pt i
  have hz_dist : Pairwise fun i j ↦ z_pt i ≠ z_pt j := by
    intro i j hij heq
    have hn_eq : (s i)⁻¹ = (s j)⁻¹ := by
      have h1 := congrArg norm heq
      have hni : ‖w_pt i‖ = 1 := (hw_mem i).2.1
      have hnj : ‖w_pt j‖ = 1 := (hw_mem j).2.1
      dsimp only [z_pt] at h1
      rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, abs_inv, abs_of_pos (hs_pos i), abs_of_pos (hs_pos j),
        hni, hnj, mul_one, mul_one] at h1
    have hsi_eq : s i = s j := inv_injective hn_eq
    have hw_eq : w_pt i = w_pt j := by
      calc w_pt i = s i • z_pt i := by
              dsimp only [z_pt]; rw [smul_smul, mul_inv_cancel₀ (hs_pos i).ne', one_smul]
        _ = s j • z_pt j := by rw [hsi_eq, heq]
        _ = w_pt j := by
              dsimp only [z_pt]; rw [smul_smul, mul_inv_cancel₀ (hs_pos j).ne', one_smul]
    fin_cases i <;> fin_cases j <;> simp_all [w_pt]
  have hz_u₀ : ∀ i : Fin 3, ⟪u₀, z_pt i⟫ = -1 := fun i ↦ by
    dsimp only [z_pt]
    rw [inner_smul_right]
    have hsi : ⟪u₀, w_pt i⟫ = -(s i) := by fin_cases i <;> simp [s, w_pt]
    rw [hsi, mul_neg, inv_mul_cancel₀ (hs_pos i).ne']
  have hz_cone : ∀ i : Fin 3, ∀ F ∈ activeFacets P v, ⟪facetNormal P F, z_pt i⟫ ≤ 0 := by
    intro i F hF
    have hw_cone : w_pt i ∈ polytopeTangentCone P v :=
      isClosed_closure.frontier_subset (hw_mem i).1.1
    rw [polytopeTangentCone_eq_halfspaces P hd1 v] at hw_cone
    dsimp only [z_pt]
    rw [inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hs_pos i).le) (hw_cone F hF)
  have hz_fr : ∀ i : Fin 3, ∃ F ∈ activeFacets P v, ⟪facetNormal P F, z_pt i⟫ = 0 := by
    intro i
    have hw_fr := (hw_mem i).1.1
    rw [frontier_polytopeTangentCone_eq_biUnion P hd1 v] at hw_fr
    obtain ⟨F, hF, _, horth⟩ := Set.mem_iUnion₂.mp hw_fr
    exact ⟨F, hF, by dsimp only [z_pt]; rw [inner_smul_right, horth, mul_zero]⟩
  have hz_span : ∀ i : Fin 3, z_pt i ∈ Submodule.span ℝ {a, b} := fun i ↦
    Submodule.smul_mem _ _ (hw_mem i).2.2
  -- Collinearity along `e_perp := ⟪u₀, b⟫ • a - ⟪u₀, a⟫ • b`:
  set ua : ℝ := ⟪u₀, a⟫
  set ub : ℝ := ⟪u₀, b⟫
  set e_perp : Euc (m + 1) := ub • a - ua • b
  have huab_pos : 0 < ua ^ 2 + ub ^ 2 := by
    obtain ⟨α₀, β₀, hw0⟩ := Submodule.mem_span_pair.mp hw₁.2.2
    have h0_neg : ⟪u₀, w₁⟫ < 0 := hu₀_neg w₁ hw₁.1
    rw [← hw0, inner_add_right, inner_smul_right, inner_smul_right] at h0_neg
    by_contra hle
    have hua0 : ua = 0 := by nlinarith
    have hub0 : ub = 0 := by nlinarith
    change α₀ * ua + β₀ * ub < 0 at h0_neg
    rw [hua0, hub0] at h0_neg
    linarith
  have hperp_col : ∀ y ∈ Submodule.span ℝ {a, b}, ⟪u₀, y⟫ = 0 →
      (ua ^ 2 + ub ^ 2) • y = (⟪a, y⟫ * ub - ⟪b, y⟫ * ua) • e_perp := by
    intro y hy hy0
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hy
    have ha_y : ⟪a, α • a + β • b⟫ = α := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        ha_norm, hab_orth]; ring
    have hba_orth : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab_orth]
    have hb_y : ⟪b, α • a + β • b⟫ = β := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, hba_orth,
        real_inner_self_eq_norm_sq, hb_norm]; ring
    have hy0' : α * ua + β * ub = 0 := by
      simpa [ua, ub, inner_add_right, inner_smul_right] using hy0
    rw [ha_y, hb_y]
    dsimp only [e_perp]
    have hc1 : (ua ^ 2 + ub ^ 2) * α - (α * ub - β * ua) * ub = 0 := by
      calc (ua ^ 2 + ub ^ 2) * α - (α * ub - β * ua) * ub
          = ua * (α * ua + β * ub) := by ring
        _ = 0 := by rw [hy0', mul_zero]
    have hc2 : (ua ^ 2 + ub ^ 2) * β + (α * ub - β * ua) * ua = 0 := by
      calc (ua ^ 2 + ub ^ 2) * β + (α * ub - β * ua) * ua
          = ub * (α * ua + β * ub) := by ring
        _ = 0 := by rw [hy0', mul_zero]
    rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, ← sub_eq_zero]
    calc ((ua ^ 2 + ub ^ 2) * α) • a + ((ua ^ 2 + ub ^ 2) * β) • b -
          (((α * ub - β * ua) * ub) • a - ((α * ub - β * ua) * ua) • b)
        = (((ua ^ 2 + ub ^ 2) * α - (α * ub - β * ua) * ub) • a) +
          (((ua ^ 2 + ub ^ 2) * β + (α * ub - β * ua) * ua) • b) := by module
      _ = 0 := by simp [hc1, hc2]
  let coord : Fin 3 → ℝ := fun i ↦ (⟪a, z_pt i⟫ * ub - ⟪b, z_pt i⟫ * ua) / (ua ^ 2 + ub ^ 2)
  have hz_diff : ∀ i j : Fin 3, z_pt i - z_pt j = (coord i - coord j) • e_perp := by
    intro i j
    have hy0 : ⟪u₀, z_pt i - z_pt j⟫ = 0 := by rw [inner_sub_right, hz_u₀ i, hz_u₀ j, sub_self]
    have hcol := hperp_col (z_pt i - z_pt j) (Submodule.sub_mem _ (hz_span i) (hz_span j)) hy0
    have hsmul := congrArg (fun v ↦ (ua ^ 2 + ub ^ 2)⁻¹ • v) hcol
    rw [smul_smul, inv_mul_cancel₀ huab_pos.ne', one_smul, smul_smul] at hsmul
    rw [hsmul]
    congr 1
    dsimp only [coord]
    rw [inner_sub_right, inner_sub_right]
    ring
  have hcoord_inj : Pairwise fun i j ↦ coord i ≠ coord j := by
    intro i j hij hc_eq
    have hdiff := hz_diff i j
    rw [hc_eq, sub_self, zero_smul, sub_eq_zero] at hdiff
    exact hz_dist hij hdiff
  -- Find `i_min, i_mid, i_max : Fin 3` with `coord i_min < coord i_mid < coord i_max`:
  have hex_ord : ∃ i_min i_mid i_max : Fin 3,
      coord i_min < coord i_mid ∧ coord i_mid < coord i_max := by
    have h01 := lt_or_gt_of_ne (hcoord_inj (by decide : (0 : Fin 3) ≠ 1))
    have h12 := lt_or_gt_of_ne (hcoord_inj (by decide : (1 : Fin 3) ≠ 2))
    have h02 := lt_or_gt_of_ne (hcoord_inj (by decide : (0 : Fin 3) ≠ 2))
    rcases h01 with h01 | h10 <;> rcases h12 with h12 | h21 <;> rcases h02 with h02 | h20
    · exact ⟨0, 1, 2, h01, h12⟩
    · linarith
    · exact ⟨0, 2, 1, h02, h21⟩
    · exact ⟨2, 0, 1, h20, h01⟩
    · exact ⟨1, 0, 2, h10, h02⟩
    · exact ⟨1, 2, 0, h12, h20⟩
    · linarith
    · exact ⟨2, 1, 0, h21, h10⟩
  obtain ⟨i_min, i_mid, i_max, hlt1, hlt2⟩ := hex_ord
  set θ : ℝ := (coord i_mid - coord i_min) / (coord i_max - coord i_min)
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hconv_mid : z_pt i_mid = (1 - θ) • z_pt i_min + θ • z_pt i_max := by
    have hd1_eq := hz_diff i_mid i_min
    have hd2_eq := hz_diff i_max i_min
    have hrel : z_pt i_mid - z_pt i_min = θ • (z_pt i_max - z_pt i_min) := by
      rw [hd1_eq, hd2_eq, smul_smul]
      congr 1
      dsimp only [θ]
      field_simp [(by linarith : coord i_max - coord i_min ≠ 0)]
    calc z_pt i_mid = z_pt i_min + (z_pt i_mid - z_pt i_min) := by abel
      _ = z_pt i_min + θ • (z_pt i_max - z_pt i_min) := by rw [hrel]
      _ = (1 - θ) • z_pt i_min + θ • z_pt i_max := by module
  obtain ⟨F, hF, hF_mid⟩ := hz_fr i_mid
  have hF_min_le := hz_cone i_min F hF
  have hF_max_le := hz_cone i_max F hF
  have hmid_lin : (1 - θ) * ⟪facetNormal P F, z_pt i_min⟫ +
      θ * ⟪facetNormal P F, z_pt i_max⟫ = 0 := by
    calc (1 - θ) * ⟪facetNormal P F, z_pt i_min⟫ + θ * ⟪facetNormal P F, z_pt i_max⟫
        = ⟪facetNormal P F, (1 - θ) • z_pt i_min⟫ + ⟪facetNormal P F, θ • z_pt i_max⟫ := by
            rw [← inner_smul_right, ← inner_smul_right]
      _ = ⟪facetNormal P F, (1 - θ) • z_pt i_min + θ • z_pt i_max⟫ :=
            (inner_add_right _ _ _).symm
      _ = ⟪facetNormal P F, z_pt i_mid⟫ := by rw [← hconv_mid]
      _ = 0 := hF_mid
  have hF_min0 : ⟪facetNormal P F, z_pt i_min⟫ = 0 := by nlinarith
  have hF_max0 : ⟪facetNormal P F, z_pt i_max⟫ = 0 := by nlinarith
  have hF_perp0 : ⟪facetNormal P F, e_perp⟫ = 0 := by
    have hdiff := congrArg (fun v ↦ ⟪facetNormal P F, v⟫) (hz_diff i_max i_min)
    rw [inner_sub_right, hF_max0, hF_min0, sub_self, inner_smul_right] at hdiff
    exact (mul_eq_zero.mp hdiff.symm).resolve_left (by linarith)
  -- Express `b + ub • z_pt i_min` as a scalar multiple of `e_perp`:
  have hb_orth_u₀ : ⟪u₀, b + ub • z_pt i_min⟫ = 0 := by
    rw [inner_add_right, inner_smul_right, hz_u₀ i_min]
    dsimp only [ub]
    ring
  have hb_span : b + ub • z_pt i_min ∈ Submodule.span ℝ {a, b} :=
    Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Submodule.smul_mem _ _ (hz_span i_min))
  have hb_col := congrArg (fun v ↦ ⟪facetNormal P F, v⟫) (hperp_col _ hb_span hb_orth_u₀)
  rw [inner_smul_right, inner_add_right, inner_smul_right, hF_min0, mul_zero, add_zero,
    inner_smul_right, hF_perp0, mul_zero] at hb_col
  have hF_b0 : ⟪facetNormal P F, b⟫ = 0 :=
    (mul_eq_zero.mp hb_col).resolve_left huab_pos.ne'
  have hF_last0 :
      ⟪facetNormal P F, (TauCeti.orthogonalGroupLastColumn m g : Euc (m + 1))⟫ = 0 := by
    rw [TauCeti.coe_orthogonalGroupLastColumn]
    exact hF_b0
  exact hg F hF hF_last0

/-- Disjointified spherical link pieces indexed by `(activeFacets P v).toList`. -/
private def disjointLinkPieces {d : ℕ} (P : ConvexPolytope d) (v : P.Vertex)
    (i : Fin (activeFacets P v).toList.length) : Set (Euc d) :=
  let L := (activeFacets P v).toList
  (sphericalVertexLink P v ∩ equatorOfNormal (facetNormal P (L.get i))) \
    ⋃ (j : Fin L.length) (_ : j < i),
      (sphericalVertexLink P v ∩ equatorOfNormal (facetNormal P (L.get j)))

private theorem disjointLinkPieces_props {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (v : P.Vertex) :
    let L := (activeFacets P v).toList
    (∀ i : Fin L.length, MeasurableSet (disjointLinkPieces P v i)) ∧
    (∀ i : Fin L.length,
      disjointLinkPieces P v i ⊆ equatorOfNormal (facetNormal P (L.get i))) ∧
    Pairwise (fun i j : Fin L.length ↦
      Disjoint (disjointLinkPieces P v i) (disjointLinkPieces P v j)) ∧
    (⋃ i : Fin L.length, disjointLinkPieces P v i) = sphericalVertexLink P v := by
  intro L
  have hclosed_piece : ∀ i : Fin L.length,
      IsClosed (sphericalVertexLink P v ∩ equatorOfNormal (facetNormal P (L.get i))) :=
    fun i ↦ (isClosed_sphericalVertexLink P v).inter (isClosed_equatorOfNormal _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    refine (hclosed_piece i).measurableSet.diff ?_
    exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      (hclosed_piece j).measurableSet
  · intro i
    exact Set.sdiff_subset.trans inter_subset_right
  · intro i j hij
    rw [Set.disjoint_left]
    intro w hwi hwj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hwj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hwi.1⟩)
    · exact hwi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hwj.1⟩)
  · apply Subset.antisymm
    · exact iUnion_subset fun i ↦ Set.sdiff_subset.trans inter_subset_left
    · intro w hw
      rw [sphericalVertexLink_eq_biUnion P hd v] at hw
      obtain ⟨F, hF, hwF⟩ := Set.mem_iUnion₂.mp hw
      have hF_list : F ∈ L := Finset.mem_toList.mpr hF
      obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.mp hF_list
      classical
      let S_idx : Finset (Fin L.length) :=
        Finset.univ.filter fun j ↦
          w ∈ sphericalVertexLink P v ∩ equatorOfNormal (facetNormal P (L.get j))
      have hS_ne : S_idx.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀ ▸ hwF⟩⟩
      let i_min := S_idx.min' hS_ne
      have hi_mem : w ∈ sphericalVertexLink P v ∩ equatorOfNormal (facetNormal P (L.get i_min)) :=
        (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).2
      refine Set.mem_iUnion.mpr ⟨i_min, hi_mem, ?_⟩
      intro hprev
      obtain ⟨j, hj_lt, hj_mem⟩ := Set.mem_iUnion₂.mp hprev
      have hj_in : j ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_mem⟩
      exact not_le_of_gt hj_lt (Finset.min'_le S_idx j hj_in)

/-- Finite disjoint additivity of `Set.encard` coerced to `ℝ≥0∞`. -/
private theorem encard_biUnion_finset_toENNReal {α ι : Type*} (s : Finset ι) (B : ι → Set α)
    (hdisj : (s : Set ι).PairwiseDisjoint B) :
    (((⋃ i ∈ s, B i).encard : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, ((B i).encard : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hdisj_s : (s : Set ι).PairwiseDisjoint B :=
        hdisj.subset (Finset.subset_insert a s)
      have hdisj_a : Disjoint (B a) (⋃ i ∈ s, B i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
      rw [Finset.set_biUnion_insert, Set.encard_union_eq hdisj_a, ENat.toENNReal_add,
        ih hdisj_s, Finset.sum_insert ha]

private theorem bg_lintegral_finset_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Spherical Crofton Vertex-Link Inequality (`thm_tangentCone_crofton_link`)**:
for every full-dimensional compact convex $d$-polytope `P` (`3 ≤ d`) and vertex `v : P.Vertex`,
$$\mathcal{H}^{d - 2}\bigl(\Sigma_v(\partial P)\bigr) \le \mathcal{H}^{d - 2}(S^{d - 2})
  = (d - 1)\,\omega_{d - 1}.$$ -/
theorem thm_tangentCone_crofton_link {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) (v : P.Vertex) :
    (μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v) ≤
      (μHE[d - 2] : Measure (Euc d)) (equatorSphere d) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm⟩
  have hm : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hd1 : 1 ≤ m + 1 := by omega
  set μG := TauCeti.orthogonalGroupMeasure (m + 1)
  obtain ⟨hD_meas, hD_sub, hD_disj, hD_union⟩ := disjointLinkPieces_props P hd1 v
  set L := (activeFacets P v).toList
  have hsub_idx : m + 1 - 2 = m - 1 := by omega
  rw [hsub_idx]
  -- Every equator `equatorOfNormal u` (`‖u‖ = 1`) has the same `μHE[m - 1]` measure as
  -- `equatorSphere (m + 1)`:
  set E_vol : ℝ≥0∞ := (μHE[m - 1] : Measure (Euc (m + 1))) (equatorSphere (m + 1))
  have hE_eq_real : E_vol = ENNReal.ofReal ((m : ℝ) * unitBallVolume m) := by
    have h := equatorSphere_euclideanHausdorffMeasure (d := m + 1) hd
    rw [hsub_idx] at h
    simpa using h
  have hE_pos_real : 0 < (m : ℝ) * unitBallVolume m :=
    mul_pos (by exact_mod_cast (by omega : 0 < m)) (unitBallVolume_pos m)
  have hE_ne0 : E_vol ≠ 0 := by
    rw [hE_eq_real]
    exact (ENNReal.ofReal_pos.mpr hE_pos_real).ne'
  have hE_top : E_vol ≠ ∞ := by
    rw [hE_eq_real]
    exact ENNReal.ofReal_ne_top
  have heq_vol : ∀ F : P.Facet,
      (μHE[m - 1] : Measure (Euc (m + 1))) (equatorOfNormal (facetNormal P F)) = E_vol := by
    intro F
    have h := equatorOfNormal_euclideanHausdorffMeasure (d := m + 1) hd (norm_facetNormal P F)
    rw [hsub_idx] at h
    simpa [hE_eq_real] using h
  -- Sum of `μHE[m - 1]` over disjoint pieces equals `μHE[m - 1] (sphericalVertexLink P v)`:
  have hlink_sum : (μHE[m - 1] : Measure (Euc (m + 1))) (sphericalVertexLink P v) =
      ∑ i : Fin L.length, (μHE[m - 1] : Measure (Euc (m + 1))) (disjointLinkPieces P v i) := by
    rw [← hD_union, measure_iUnion hD_disj hD_meas, tsum_fintype]
  have hlink_lt_top : (μHE[m - 1] : Measure (Euc (m + 1))) (sphericalVertexLink P v) < ∞ := by
    rw [hlink_sum]
    refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
    exact lt_of_le_of_lt (measure_mono (hD_sub i))
      (heq_vol (L.get i) ▸ hE_top.lt_top)
  -- Almost every `g ∈ O(m + 1)` avoids orthogonality with every active facet normal:
  set Bad : Set (Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :=
    ⋃ F ∈ activeFacets P v,
      {g | ⟪facetNormal P F, (TauCeti.orthogonalGroupLastColumn m g : Euc (m + 1))⟫ = 0}
  have hBad_null : μG Bad = 0 := by
    refine nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le (activeFacets P v) _).trans ?_)
    suffices h0 : ∀ F ∈ activeFacets P v,
        μG {g | ⟪facetNormal P F, (TauCeti.orthogonalGroupLastColumn m g : Euc (m + 1))⟫ = 0} = 0 by
      exact (Finset.sum_eq_zero h0).le
    exact fun F _ ↦ orthogonalGroupMeasure_inner_last_eq_zero hm1 (norm_facetNormal P F)
  -- Sum the single-equator Crofton identities over `i : Fin L.length`:
  have hsum_crofton :
      (∑ i : Fin L.length,
        ∫⁻ g, (((disjointLinkPieces P v i ∩ greatCircle g).encard : ℕ∞) : ℝ≥0∞) ∂μG) * E_vol =
      2 * μG Set.univ * (μHE[m - 1] : Measure (Euc (m + 1))) (sphericalVertexLink P v) := by
    rw [Finset.sum_mul, hlink_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← heq_vol (L.get i)]
    exact lintegral_encard_equator_inter_greatCircle hm1 (norm_facetNormal P (L.get i))
      (hD_sub i) (hD_meas i)
  -- Bound the LHS integral sum by `2 * μG Set.univ` via `encard ≤ 2` a.e.:
  have hsum_le :
      (∑ i : Fin L.length,
        ∫⁻ g, (((disjointLinkPieces P v i ∩ greatCircle g).encard : ℕ∞) : ℝ≥0∞) ∂μG) ≤
      2 * μG Set.univ := by
    have hpt_le : ∀ᵐ g ∂μG,
        (∑ i : Fin L.length,
          (((disjointLinkPieces P v i ∩ greatCircle g).encard : ℕ∞) : ℝ≥0∞)) ≤ 2 := by
      filter_upwards [compl_mem_ae_iff.mpr hBad_null] with g hg_good
      have hg_all : ∀ F ∈ activeFacets P v,
          ⟪facetNormal P F, (TauCeti.orthogonalGroupLastColumn m g : Euc (m + 1))⟫ ≠ 0 := by
        intro F hF h0
        exact hg_good (Set.mem_iUnion₂.mpr ⟨F, hF, h0⟩)
      have hdisj_g : ((Finset.univ : Finset (Fin L.length)) : Set (Fin L.length)).PairwiseDisjoint
          (fun i ↦ disjointLinkPieces P v i ∩ greatCircle g) := by
        intro i _ j _ hij
        exact (hD_disj hij).mono inter_subset_left inter_subset_left
      rw [← encard_biUnion_finset_toENNReal Finset.univ _ hdisj_g]
      have hunion_g : (⋃ i ∈ (Finset.univ : Finset (Fin L.length)),
          disjointLinkPieces P v i ∩ greatCircle g) =
          sphericalVertexLink P v ∩ greatCircle g := by
        simp only [Finset.mem_univ, iUnion_true]
        rw [← iUnion_inter, hD_union]
      rw [hunion_g]
      exact_mod_cast encard_sphericalVertexLink_inter_greatCircle_le_two hm1 P v hg_all
    let fn_meas : Fin L.length → Matrix.orthogonalGroup (Fin (m + 1)) ℝ → ℝ≥0∞ := fun i g ↦
      (disjointLinkPieces P v i).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (croftonPoint (facetNormal P (L.get i)) g) +
        (disjointLinkPieces P v i).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (-croftonPoint (facetNormal P (L.get i)) g)
    have hfn_m : ∀ i : Fin L.length, Measurable (fn_meas i) := fun i ↦
      ((measurable_const.indicator (hD_meas i)).comp
        (measurable_croftonPoint (facetNormal P (L.get i)))).add
        ((measurable_const.indicator (hD_meas i)).comp
          ((measurable_croftonPoint (facetNormal P (L.get i))).neg))
    have hfn_ae : ∀ i : Fin L.length,
        (fun g ↦ (((disjointLinkPieces P v i ∩ greatCircle g).encard : ℕ∞) : ℝ≥0∞)) =ᵐ[μG]
          fn_meas i := by
      intro i
      set u_i := facetNormal P (L.get i)
      have hu_i : ‖u_i‖ = 1 := norm_facetNormal P (L.get i)
      have hNi_null : μG {g | ⟪u_i, (TauCeti.orthogonalGroupLastColumn m g : Euc (m + 1))⟫ = 0} =
          0 :=
        orthogonalGroupMeasure_inner_last_eq_zero hm1 hu_i
      filter_upwards [compl_mem_ae_iff.mpr hNi_null] with g hg
      obtain ⟨hne_pm, hpair⟩ := equator_inter_greatCircle_eq_pair hm1 hu_i hg
      have hinter_eq : disjointLinkPieces P v i ∩ greatCircle g =
          disjointLinkPieces P v i ∩ {croftonPoint u_i g, -croftonPoint u_i g} := by
        calc disjointLinkPieces P v i ∩ greatCircle g
            = disjointLinkPieces P v i ∩ (equatorOfNormal u_i ∩ greatCircle g) := by
                rw [← inter_assoc, inter_eq_left.mpr (hD_sub i)]
          _ = disjointLinkPieces P v i ∩ {croftonPoint u_i g, -croftonPoint u_i g} := by
                rw [hpair]
      dsimp only [fn_meas]
      change (((disjointLinkPieces P v i ∩ greatCircle g).encard : ℕ∞) : ℝ≥0∞) =
        (disjointLinkPieces P v i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (croftonPoint u_i g) +
          (disjointLinkPieces P v i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (-croftonPoint u_i g)
      rw [hinter_eq]
      by_cases hp : croftonPoint u_i g ∈ disjointLinkPieces P v i <;>
        by_cases hnp : -croftonPoint u_i g ∈ disjointLinkPieces P v i
      · have hset : disjointLinkPieces P v i ∩ {croftonPoint u_i g, -croftonPoint u_i g} =
            {croftonPoint u_i g, -croftonPoint u_i g} :=
          inter_eq_right.mpr (by rintro z (rfl | rfl) <;> assumption)
        rw [hset, Set.encard_pair hne_pm, Set.indicator_of_mem hp, Set.indicator_of_mem hnp]
        norm_num
      · have hset : disjointLinkPieces P v i ∩ {croftonPoint u_i g, -croftonPoint u_i g} =
            {croftonPoint u_i g} := by
          ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨hzA, hzp⟩ ↦ hzp.resolve_right fun hzn ↦ hnp (hzn ▸ hzA),
            fun hzp ↦ ⟨hzp.symm ▸ hp, Or.inl hzp⟩⟩
        rw [hset, Set.encard_singleton, Set.indicator_of_mem hp, Set.indicator_of_notMem hnp]
        simp
      · have hset : disjointLinkPieces P v i ∩ {croftonPoint u_i g, -croftonPoint u_i g} =
            {-croftonPoint u_i g} := by
          ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨hzA, hzp⟩ ↦ hzp.resolve_left fun hzp1 ↦ hp (hzp1 ▸ hzA),
            fun hzn ↦ ⟨hzn.symm ▸ hnp, Or.inr hzn⟩⟩
        rw [hset, Set.encard_singleton, Set.indicator_of_notMem hp, Set.indicator_of_mem hnp]
        simp
      · have hset : disjointLinkPieces P v i ∩ {croftonPoint u_i g, -croftonPoint u_i g} = ∅ := by
          ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          rintro hzA (rfl | rfl)
          · exact hp hzA
          · exact hnp hzA
        rw [hset, Set.encard_empty, Set.indicator_of_notMem hp, Set.indicator_of_notMem hnp]
        simp
    have hsum_fn_ae :
        (fun g ↦ ∑ i : Fin L.length, fn_meas i g) =ᵐ[μG]
          fun g ↦ ∑ i : Fin L.length,
            (((disjointLinkPieces P v i ∩ greatCircle g).encard : ℕ∞) : ℝ≥0∞) := by
      filter_upwards [ae_all_iff.mpr hfn_ae] with g hg_eq
      exact Finset.sum_congr rfl fun i _ ↦ (hg_eq i).symm
    calc (∑ i : Fin L.length,
            ∫⁻ g, (((disjointLinkPieces P v i ∩ greatCircle g).encard : ℕ∞) : ℝ≥0∞) ∂μG)
        = ∑ i : Fin L.length, ∫⁻ g, fn_meas i g ∂μG :=
            Finset.sum_congr rfl fun i _ ↦ lintegral_congr_ae (hfn_ae i)
      _ = ∫⁻ g, (∑ i : Fin L.length, fn_meas i g) ∂μG :=
            (bg_lintegral_finset_sum μG Finset.univ fn_meas fun i _ ↦ hfn_m i).symm
      _ = ∫⁻ g, (∑ i : Fin L.length,
            (((disjointLinkPieces P v i ∩ greatCircle g).encard : ℕ∞) : ℝ≥0∞)) ∂μG :=
            lintegral_congr_ae hsum_fn_ae
      _ ≤ ∫⁻ _, (2 : ℝ≥0∞) ∂μG := lintegral_mono_ae hpt_le
      _ = 2 * μG Set.univ := by rw [lintegral_const]
  -- Conclude via `crofton_two_mul_le_iff` (`-- tier: T0`):
  have hmul_enn : 2 * μG Set.univ *
      (μHE[m - 1] : Measure (Euc (m + 1))) (sphericalVertexLink P v) ≤
      2 * μG Set.univ * E_vol := by
    rw [← hsum_crofton]
    exact mul_le_mul_of_nonneg_right hsum_le zero_le
  have hfin_rhs : 2 * μG Set.univ * E_vol ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μG _)) hE_top
  have hreal_ineq := ENNReal.toReal_mono hfin_rhs hmul_enn
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal_ineq
  have hμG_pos : 0 < (μG Set.univ).toReal := by
    rw [← measureReal_def]
    exact TauCeti.orthogonalGroupVolume_def (m + 1) ▸ TauCeti.orthogonalGroupVolume_pos (m + 1)
  have hreal_le :
      ((μHE[m - 1] : Measure (Euc (m + 1))) (sphericalVertexLink P v)).toReal ≤ E_vol.toReal :=
    crofton_two_mul_le_iff hμG_pos hreal_ineq
  exact (ENNReal.toReal_le_toReal hlink_lt_top.ne hE_top).mp hreal_le

/-- Raw Hausdorff-measure form (`μH[d - 2]`) of `thm_tangentCone_crofton_link` (`3 ≤ d`). -/
theorem thm_tangentCone_crofton_link_hausdorff {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (v : P.Vertex) :
    (μH[(d - 2 : ℕ)] : Measure (Euc d)) (sphericalVertexLink P v) ≤
      (μH[(d - 2 : ℕ)] : Measure (Euc d)) (equatorSphere d) := by
  have hle := thm_tangentCone_crofton_link P hd v
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (d - 2),
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hle
  set c : ℝ≥0∞ := volume (Metric.ball (0 : Euc (d - 2)) 1) / 2 ^ (d - 2)
  have hc0 : c ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero (d - 2)
  have hctop : c ≠ ∞ := EuclideanSpace.volume_ball_div_two_pow_ne_top (d - 2)
  calc (μH[(d - 2 : ℕ)] : Measure (Euc d)) (sphericalVertexLink P v)
      = c⁻¹ * (c * (μH[(d - 2 : ℕ)] : Measure (Euc d)) (sphericalVertexLink P v)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ ≤ c⁻¹ * (c * (μH[(d - 2 : ℕ)] : Measure (Euc d)) (equatorSphere d)) :=
          mul_le_mul_of_nonneg_left hle zero_le
    _ = (μH[(d - 2 : ℕ)] : Measure (Euc d)) (equatorSphere d) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-- Real-valued bound $\mathcal{H}^{d - 2}(\Sigma_v(\partial P)) \le (d - 1)\,\omega_{d - 1}$
(`3 ≤ d`). -/
theorem sphericalVertexLink_euclideanHausdorffMeasure_toReal_le {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (v : P.Vertex) :
    ((μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)).toReal ≤
      ((d : ℝ) - 1) * unitBallVolume (d - 1) := by
  have hle := thm_tangentCone_crofton_link P hd v
  have heq := equatorSphere_euclideanHausdorffMeasure hd
  rw [heq] at hle
  have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnn : 0 ≤ ((d : ℝ) - 1) * unitBallVolume (d - 1) :=
    mul_nonneg (by linarith) (unitBallVolume_pos (d - 1)).le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hnn)

/-- **Vertex-Cone Continuum Bishop–Gromov Inequality (`thm_boundary_bishopGromov_vertex_cone`,
eq. `eq:bg-cone-density`)**:
for every full-dimensional compact convex $d$-polytope `P` (`3 ≤ d`), every vertex `v : P.Vertex`,
and every `0 < ρ`,
$$\mathcal{H}^{d - 1}\bigl(B_{\partial P}(v, \rho)\bigr)
  \le \frac{\mathcal{H}^{d - 2}(\Sigma_v(\partial P))}{d - 1}\,\rho^{d - 1}
  \le \omega_{d - 1}\,\rho^{d - 1}.$$ -/
theorem thm_boundary_bishopGromov_vertex_cone {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (v : P.Vertex) {ρ : ℝ} (hρ : 0 < ρ) :
    (boundaryHausdorffMeasure P
        (Metric.closedBall (vertexBoundaryPoint P (by omega) v) ρ)).toReal ≤
      ((μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)).toReal /
        ((d : ℝ) - 1) * ρ ^ (d - 1) ∧
    ((μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)).toReal /
        ((d : ℝ) - 1) * ρ ^ (d - 1) ≤
      unitBallVolume (d - 1) * ρ ^ (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hrhs_ineq :
      ((μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)).toReal /
          ((d : ℝ) - 1) * ρ ^ (d - 1) ≤
        unitBallVolume (d - 1) * ρ ^ (d - 1) := by
    have hlink := sphericalVertexLink_euclideanHausdorffMeasure_toReal_le P hd v
    have hdiv : ((μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)).toReal /
        ((d : ℝ) - 1) ≤ unitBallVolume (d - 1) :=
      (div_le_iff₀ hd_sub_pos).mpr (by linarith)
    exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg hρ.le _)
  refine ⟨?_, hrhs_ineq⟩
  set v_bd := vertexBoundaryPoint P hd1 v
  have hnorm_le_dist : ∀ x : BoundaryPoint P, ‖x.val - v.1‖ ≤ dist x v_bd := fun x ↦ by
    have h1 := (BoundaryPoint.lipschitzWith_one_val P).dist_le_mul x v_bd
    simpa [v_bd, vertexBoundaryPoint, dist_eq_norm] using h1
  -- Singletons have zero `(d - 1)`-Hausdorff measure on `BoundaryPoint P`:
  have hsing_zero : boundaryHausdorffMeasure P {v_bd} = 0 := by
    by_contra hne
    have hpos : 0 < (boundaryHausdorffMeasure P {v_bd}).toReal :=
      ENNReal.toReal_pos hne
        (lt_of_le_of_lt (measure_mono (subset_univ _)) (boundaryArea_lt_top P hd2)).ne
    have hle_all : ∀ k : ℕ,
        (boundaryHausdorffMeasure P {v_bd}).toReal ≤
          unitBallVolume (d - 1) * (1 / ((k : ℝ) + 1)) ^ (d - 1) := by
      intro k
      have hrk : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      have hsub : ({v_bd} : Set (BoundaryPoint P)) ⊆ Metric.closedBall v_bd (1 / ((k : ℝ) + 1)) :=
        Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self hrk.le)
      have hfin : boundaryHausdorffMeasure P (Metric.closedBall v_bd (1 / ((k : ℝ) + 1))) ≠ ∞ :=
        (lt_of_le_of_lt (measure_mono (subset_univ _)) (boundaryArea_lt_top P hd2)).ne
      exact (ENNReal.toReal_mono hfin (measure_mono hsub)).trans
        (thm_boundary_bishopGromov_absolute P hd v_bd hrk)
    have htend0 : Tendsto
        (fun k : ℕ ↦ unitBallVolume (d - 1) * (1 / ((k : ℝ) + 1)) ^ (d - 1))
        atTop (𝓝 0) := by
      have hpow0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ (d - 1)) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : d - 1 ≠ 0)] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (d - 1)
      simpa using hpow0.const_mul (unitBallVolume (d - 1))
    exact not_le_of_gt hpos
      (le_of_tendsto_of_tendsto tendsto_const_nhds htend0 (Eventually.of_forall hle_all))
  -- Small cone radius `s := min ρ (r_cone / 2) > 0`:
  obtain ⟨r_cone, hr_cone_pos, hcone⟩ := exists_vertex_cone_ball P hd1 v
  set s : ℝ := min ρ (r_cone / 2)
  have hs_pos : 0 < s := lt_min hρ (half_pos hr_cone_pos)
  have hs_le_ρ : s ≤ ρ := min_le_left _ _
  have hs_lt_cone : s < r_cone :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_cone_pos)
  obtain ⟨hD_meas, hD_sub, hD_disj, hD_union⟩ := disjointLinkPieces_props P hd1 v
  set L := (activeFacets P v).toList
  -- Polar cone volume bound for any `0 < s' < s`:
  have hsmall_cone : ∀ {s' : ℝ}, 0 < s' → s' < s →
      (boundaryHausdorffMeasure P (Metric.closedBall v_bd s')).toReal ≤
        ((μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)).toReal /
          ((d : ℝ) - 1) * s ^ (d - 1) := by
    intro s' hs'0 hs's
    -- Cover `closedBall v_bd s'` by `{v_bd}` and pieces `Q i ⊆ facetSet P (L.get i)`:
    let Q : Fin L.length → Set (BoundaryPoint P) := fun i ↦
      {x : BoundaryPoint P | x ∈ Metric.closedBall v_bd s' ∧ x ≠ v_bd ∧
        ‖x.val - v.1‖⁻¹ • (x.val - v.1) ∈ disjointLinkPieces P v i}
    have hcb_cover : Metric.closedBall v_bd s' ⊆ {v_bd} ∪ ⋃ i : Fin L.length, Q i := by
      intro x hx
      by_cases hxv : x = v_bd
      · exact Or.inl hxv
      · right
        have hval_ne : x.val ≠ v.1 := fun h ↦ hxv (BoundaryPoint.ext h)
        have hnorm_pos : 0 < ‖x.val - v.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hval_ne)
        have hnorm_lt : ‖x.val - v.1‖ < r_cone :=
          (hnorm_le_dist x).trans_lt
            ((Metric.mem_closedBall.mp hx).trans_lt (hs's.trans hs_lt_cone))
        -- Show `x.val - v.1 ∈ frontier (polytopeTangentCone P v)`:
        obtain ⟨F, hFP, hxF⟩ := Set.mem_iUnion₂.mp
          (P.frontier_eq_biUnion_facets ▸ x.mem_frontier)
        have hFa : F ∈ activeFacets P v := by
          by_contra hnot
          have hx_eq : v.1 + (x.val - v.1) = x.val := add_sub_cancel _ _
          exact (hcone _ hnorm_lt).2 F hFP hnot (hx_eq.symm ▸ hxF)
        have hw_cone : x.val - v.1 ∈ polytopeTangentCone P v := by
          rw [polytopeTangentCone_eq_halfspaces P hd1 v]
          refine (hcone _ hnorm_lt).1.mp ?_
          rw [add_sub_cancel]
          exact P.isClosed.frontier_subset x.mem_frontier
        have hw_orth : ⟪facetNormal P F, x.val - v.1⟫ = 0 := by
          have h1 := inner_facetNormal_eq_on_facet P F hxF
          have h2 := inner_facetNormal_eq_on_facet P F ((mem_activeFacets_iff P v F).mp hFa)
          have hsub : x.val - v.1 = (x.val - boundaryCenter P) - (v.1 - boundaryCenter P) := by abel
          rw [hsub, inner_sub_right, h1, h2, sub_self]
        have hu_link : ‖x.val - v.1‖⁻¹ • (x.val - v.1) ∈ sphericalVertexLink P v := by
          refine ⟨?_, ?_⟩
          · rw [frontier_polytopeTangentCone_eq_biUnion P hd1 v]
            refine Set.mem_iUnion₂.mpr ⟨F, hFa, ?_, ?_⟩
            · rw [polytopeTangentCone_eq_halfspaces P hd1 v] at hw_cone ⊢
              exact fun G hG ↦ by
                rw [inner_smul_right]
                exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnorm_pos.le) (hw_cone G hG)
            · rw [inner_smul_right, hw_orth, mul_zero]
          · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
        rw [← hD_union] at hu_link
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu_link
        exact Set.mem_iUnion.mpr ⟨i, hx, hxv, hi⟩
    -- Bound `boundaryHausdorffMeasure P (Q i)` by the polar cone over `disjointLinkPieces P v i`:
    have hQ_le : ∀ i : Fin L.length,
        boundaryHausdorffMeasure P (Q i) ≤
          ENNReal.ofReal (s ^ (d - 1) / ((d : ℝ) - 1)) *
            (μHE[d - 2] : Measure (Euc d)) (disjointLinkPieces P v i) := by
      intro i
      set F := L.get i
      have hFa : F ∈ activeFacets P v := Finset.mem_toList.mp (List.get_mem L i)
      have hvF : v.1 ∈ F.carrier := (mem_activeFacets_iff P v F).mp hFa
      have hQ_facet : Q i ⊆ facetSet P F := by
        intro x ⟨_, hxv, hxi⟩
        have hval_ne : x.val ≠ v.1 := fun h ↦ hxv (BoundaryPoint.ext h)
        have hnorm_pos : 0 < ‖x.val - v.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hval_ne)
        have horth := (hD_sub i hxi).2
        rw [inner_smul_right] at horth
        have horth' : ⟪facetNormal P F, x.val - v.1⟫ = 0 :=
          (mul_eq_zero.mp horth).resolve_left (inv_ne_zero hnorm_pos.ne')
        have hv_eq := inner_facetNormal_eq_on_facet P F hvF
        have hsub : x.val - boundaryCenter P = (v.1 - boundaryCenter P) + (x.val - v.1) := by abel
        exact bg_mem_facet_of_inner_facetNormal_eq P F
          (P.isClosed.frontier_subset x.mem_frontier)
          (by rw [hsub, inner_add_right, hv_eq, horth', add_zero])
      rw [boundaryHausdorffMeasure_facet_subset_eq_euc P hd2 F hQ_facet]
      -- Pull back from `v.1 + (ℝ ∙ facetNormal P F)ᗮ` to `E_F := (ℝ ∙ facetNormal P F)ᗮ`:
      set uF := facetNormal P F
      have huF_norm : ‖uF‖ = 1 := norm_facetNormal P F
      have huF_ne : uF ≠ 0 := fun h ↦ by simp [h] at huF_norm
      set E_F := (ℝ ∙ uF)ᗮ
      have hdim_EF : finrank ℝ E_F = d - 1 := by
        have h1 := (ℝ ∙ uF).finrank_add_finrank_orthogonal
        rw [finrank_span_singleton huF_ne, finrank_euclideanSpace_fin] at h1
        change 1 + finrank ℝ E_F = d at h1
        omega
      let ψ_F : E_F → Euc d := fun y ↦ v.1 + (y : Euc d)
      have hψ_iso : Isometry ψ_F := (isometry_add_left v.1).comp E_F.subtypeₗᵢ.isometry
      set S_sph : Set (Metric.sphere (0 : E_F) 1) :=
        (fun z : Metric.sphere (0 : E_F) 1 ↦ (z.1 : Euc d)) ⁻¹' disjointLinkPieces P v i
      have hSsph_meas : MeasurableSet S_sph :=
        (hD_meas i).preimage (continuous_subtype_val.comp continuous_subtype_val).measurable
      have hQ_img_sub : BoundaryPoint.val '' Q i ⊆
          ψ_F '' (Ioo (0 : ℝ) s • (Subtype.val '' S_sph)) := by
        rintro _ ⟨x, ⟨hx_cb, hxv, hxi⟩, rfl⟩
        have hval_ne : x.val ≠ v.1 := fun h ↦ hxv (BoundaryPoint.ext h)
        set t := ‖x.val - v.1‖
        have ht_pos : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr hval_ne)
        have ht_lt : t < s :=
          (hnorm_le_dist x).trans_lt
            ((Metric.mem_closedBall.mp hx_cb).trans_lt hs's)
        have hw_orth : t⁻¹ • (x.val - v.1) ∈ E_F :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hD_sub i hxi).2
        let z : Metric.sphere (0 : E_F) 1 := ⟨⟨t⁻¹ • (x.val - v.1), hw_orth⟩, by
          rw [Metric.mem_sphere, dist_zero_right, ← E_F.subtypeₗᵢ.norm_map]
          change ‖t⁻¹ • (x.val - v.1)‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos,
            inv_mul_cancel₀ ht_pos.ne']⟩
        have hz_S : z ∈ S_sph := hxi
        refine ⟨t • z.1, ⟨t, ⟨ht_pos, ht_lt⟩, z.1, ⟨z, hz_S, rfl⟩, rfl⟩, ?_⟩
        dsimp only [ψ_F, z]
        rw [Submodule.coe_smul_of_tower, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul,
          add_sub_cancel]
      have hcone_vol :
          (μHE[d - 1] : Measure (Euc d)) (ψ_F '' (Ioo (0 : ℝ) s • (Subtype.val '' S_sph))) =
            ENNReal.ofReal (s ^ (d - 1) / ((d : ℝ) - 1)) *
              (μHE[d - 2] : Measure (Euc d)) (disjointLinkPieces P v i) := by
        rw [hψ_iso.euclideanHausdorffMeasure_image, ← hdim_EF,
          InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
        have hIoo : Ioo (0 : ℝ) s = s • Ioo (0 : ℝ) 1 := by
          ext x
          simp only [mem_Ioo, Set.mem_smul_set, smul_eq_mul]
          constructor
          · intro hx
            exact ⟨s⁻¹ * x, ⟨mul_pos (inv_pos.mpr hs_pos) hx.1,
              (inv_mul_lt_iff₀ hs_pos).mpr (by linarith [hx.2])⟩,
              mul_inv_cancel_left₀ hs_pos.ne' x⟩
          · rintro ⟨y, hy, rfl⟩
            exact ⟨mul_pos hs_pos hy.1, by nlinarith [hy.2]⟩
        have hdim_pos : 0 < finrank ℝ E_F := by omega
        have : Nontrivial E_F := Module.nontrivial_of_finrank_pos hdim_pos
        rw [hIoo, smul_assoc, Measure.addHaar_smul_of_nonneg volume hs_pos.le, hdim_EF]
        have htoSph := Measure.toSphere_apply' (volume : Measure E_F) hSsph_meas
        rw [hdim_EF] at htoSph
        have hfin_ne0 : ((d - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (by omega : d - 1 ≠ 0)
        have hfin_top : ((d - 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
        have hvol_unit : (volume : Measure E_F) (Ioo (0 : ℝ) 1 • (Subtype.val '' S_sph)) =
            ((d - 1 : ℕ) : ℝ≥0∞)⁻¹ * (volume : Measure E_F).toSphere S_sph := by
          rw [htoSph, ← mul_assoc, ENNReal.inv_mul_cancel hfin_ne0 hfin_top, one_mul]
        have hemb := MeasurableEmbedding.subtype_coe
          (isClosed_sphere (x := (0 : E_F)) (ε := 1)).measurableSet
        have hsub2 : finrank ℝ E_F - 1 = d - 2 := by omega
        have htoSph_eq : (volume : Measure E_F).toSphere S_sph =
            (μHE[d - 2] : Measure (Euc d)) (disjointLinkPieces P v i) := by
          rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, hsub2,
            hemb.comap_apply, ← E_F.subtypeₗᵢ.isometry.euclideanHausdorffMeasure_image]
          congr 1
          ext w
          simp only [mem_image, S_sph, mem_preimage]
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            exact hz
          · intro hw
            obtain ⟨hw_norm, hw_orth⟩ := hD_sub i hw
            let y : E_F := ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw_orth⟩
            exact ⟨y, ⟨⟨y, by
              rw [Metric.mem_sphere, dist_zero_right, ← E_F.subtypeₗᵢ.norm_map]
              exact hw_norm⟩, hw, rfl⟩, rfl⟩
        have hcast_d : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub hd1, Nat.cast_one]
        have hfactor : ENNReal.ofReal (s ^ (d - 1)) * ((d - 1 : ℕ) : ℝ≥0∞)⁻¹ =
            ENNReal.ofReal (s ^ (d - 1) / ((d : ℝ) - 1)) := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg hs_pos.le _),
            ENNReal.ofReal_inv_of_pos hd_sub_pos, ← hcast_d, ENNReal.ofReal_natCast]
        rw [hvol_unit, htoSph_eq, ← mul_assoc, hfactor]
      exact (measure_mono hQ_img_sub).trans_eq hcone_vol
    -- Combine outer subadditivity over `Fin L.length`:
    have hlink_sum : (μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v) =
        ∑ i : Fin L.length, (μHE[d - 2] : Measure (Euc d)) (disjointLinkPieces P v i) := by
      rw [← hD_union, measure_iUnion hD_disj hD_meas, tsum_fintype]
    have hmeas_le : boundaryHausdorffMeasure P (Metric.closedBall v_bd s') ≤
        ENNReal.ofReal (s ^ (d - 1) / ((d : ℝ) - 1)) *
          (μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v) := by
      calc boundaryHausdorffMeasure P (Metric.closedBall v_bd s')
          ≤ boundaryHausdorffMeasure P ({v_bd} ∪ ⋃ i : Fin L.length, Q i) :=
              measure_mono hcb_cover
        _ ≤ boundaryHausdorffMeasure P {v_bd} +
              boundaryHausdorffMeasure P (⋃ i : Fin L.length, Q i) :=
              measure_union_le _ _
        _ ≤ 0 + ∑ i : Fin L.length, boundaryHausdorffMeasure P (Q i) := by
              rw [hsing_zero]
              exact add_le_add le_rfl (measure_iUnion_fintype_le _ _)
        _ ≤ ∑ i : Fin L.length, ENNReal.ofReal (s ^ (d - 1) / ((d : ℝ) - 1)) *
              (μHE[d - 2] : Measure (Euc d)) (disjointLinkPieces P v i) := by
              rw [zero_add]
              exact Finset.sum_le_sum fun i _ ↦ hQ_le i
        _ = ENNReal.ofReal (s ^ (d - 1) / ((d : ℝ) - 1)) *
              (μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v) := by
              rw [← Finset.mul_sum, ← hlink_sum]
    have hlink_fin : (μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v) ≠ ∞ :=
      lt_of_le_of_lt (thm_tangentCone_crofton_link P hd v)
        (equatorSphere_euclideanHausdorffMeasure hd ▸ ENNReal.ofReal_lt_top) |>.ne
    have hrhs_fin : ENNReal.ofReal (s ^ (d - 1) / ((d : ℝ) - 1)) *
        (μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlink_fin
    have hreal := ENNReal.toReal_mono hrhs_fin hmeas_le
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hs_pos.le _) hd_sub_pos.le)] at hreal
    exact hreal.trans_eq (by ring)
  -- Combine with `thm_boundary_bishopGromov_relative_hausdorff` at `s'_k = s * (k + 1) / (k + 2)`
  -- and let `k → ∞`:
  let s_seq : ℕ → ℝ := fun k ↦ s * (((k : ℝ) + 1) / ((k : ℝ) + 2))
  have hs_seq_lim : Tendsto s_seq atTop (𝓝 s) := by
    have hq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have heq : (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) =
          fun k : ℕ ↦ 1 - 1 / (((k : ℝ) + 1) + 1) := by
        ext k
        field_simp [(by positivity : (k : ℝ) + 2 ≠ 0),
          (by positivity : ((k : ℝ) + 1) + 1 ≠ 0)]
        ring
      rw [heq]
      have h0 : Tendsto (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) + 1)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun k ↦ by
            dsimp only [Function.comp_apply]
            push_cast
            rfl
      simpa using tendsto_const_nhds.sub h0
    simpa using hq.const_mul s
  set C_link : ℝ :=
    ((μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)).toReal / ((d : ℝ) - 1)
  have hC_nn : 0 ≤ C_link := div_nonneg ENNReal.toReal_nonneg hd_sub_pos.le
  have hseq_bound : ∀ k : ℕ,
      (boundaryHausdorffMeasure P (Metric.closedBall v_bd ρ)).toReal ≤
        (ρ / s_seq k) ^ (d - 1) * (C_link * s ^ (d - 1)) := by
    intro k
    have hs0 : 0 < s_seq k := by dsimp only [s_seq]; positivity
    have hlt_s : s_seq k < s := by
      dsimp only [s_seq]
      have hlt1 : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    have hrel := thm_boundary_bishopGromov_relative_hausdorff P hd v_bd hs0
      (hlt_s.le.trans hs_le_ρ)
    exact hrel.trans (mul_le_mul_of_nonneg_left (hsmall_cone hs0 hlt_s)
      (pow_nonneg (div_nonneg hρ.le hs0.le) _))
  have htend_rhs : Tendsto
      (fun k : ℕ ↦ (ρ / s_seq k) ^ (d - 1) * (C_link * s ^ (d - 1)))
      atTop (𝓝 ((ρ / s) ^ (d - 1) * (C_link * s ^ (d - 1)))) := by
    have hdiv : Tendsto (fun k : ℕ ↦ ρ / s_seq k) atTop (𝓝 (ρ / s)) :=
      tendsto_const_nhds.div hs_seq_lim hs_pos.ne'
    exact (hdiv.pow (d - 1)).mul_const _
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs
    (Eventually.of_forall hseq_bound)
  refine hlim.trans_eq ?_
  rw [div_pow]
  field_simp [hs_pos.ne']

/-- Normalized vertex solid-angle density
$\theta_v := \mathcal{H}^{d - 2}(\Sigma_v(\partial P)) / \bigl((d - 1)\,\omega_{d - 1}\bigr)
\in (0, 1]$ at a vertex `v : P.Vertex` (`3 ≤ d`). -/
noncomputable def vertexSolidAngleDensity {d : ℕ} (P : ConvexPolytope d) (_hd : 3 ≤ d)
    (v : P.Vertex) : ℝ :=
  ((μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)).toReal /
    (((d : ℝ) - 1) * unitBallVolume (d - 1))

theorem unitBallVolume_mul_vertexSolidAngleDensity {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (v : P.Vertex) :
    unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v =
      ((μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)).toReal / ((d : ℝ) - 1) := by
  have hd_pos : (d : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hω_ne : unitBallVolume (d - 1) ≠ 0 := (unitBallVolume_pos (d - 1)).ne'
  unfold vertexSolidAngleDensity
  field_simp [hd_pos, hω_ne]

theorem vertexSolidAngleDensity_le_one {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (v : P.Vertex) :
    vertexSolidAngleDensity P hd v ≤ 1 := by
  have hd_pos : 0 < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hden_pos : 0 < ((d : ℝ) - 1) * unitBallVolume (d - 1) :=
    mul_pos hd_pos (unitBallVolume_pos (d - 1))
  unfold vertexSolidAngleDensity
  exact (div_le_one hden_pos).mpr (sphericalVertexLink_euclideanHausdorffMeasure_toReal_le P hd v)

private theorem conical_piece_measure_ge {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (v : P.Vertex) {r_cone : ℝ}
    (hcone : ∀ w : Euc d, ‖w‖ < r_cone →
      ((v.1 + w ∈ P.carrier ↔ ∀ F ∈ activeFacets P v, ⟪facetNormal P F, w⟫ ≤ 0) ∧
        ∀ G ∈ P.facets, G ∉ activeFacets P v → v.1 + w ∉ G.carrier))
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < r_cone)
    (i : Fin (activeFacets P v).toList.length) :
    ENNReal.ofReal (r ^ (d - 1) / ((d : ℝ) - 1)) *
        (μHE[d - 2] : Measure (Euc d)) (disjointLinkPieces P v i) ≤
      boundaryHausdorffMeasure P
        {x : BoundaryPoint P |
          x ∈ Metric.closedBall (vertexBoundaryPoint P (by omega) v) r ∧
          x ≠ vertexBoundaryPoint P (by omega) v ∧
          ‖x.val - v.1‖⁻¹ • (x.val - v.1) ∈ disjointLinkPieces P v i} := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨hD_meas, hD_sub, _, hD_union⟩ := disjointLinkPieces_props P hd1 v
  let F := (activeFacets P v).toList.get i
  have hFa : F ∈ activeFacets P v := Finset.mem_toList.mp (List.get_mem _ i)
  have hvF : v.1 ∈ F.carrier := (mem_activeFacets_iff P v F).mp hFa
  let v_bd := vertexBoundaryPoint P hd1 v
  let Q_i : Set (BoundaryPoint P) :=
    {x : BoundaryPoint P | x ∈ Metric.closedBall v_bd r ∧ x ≠ v_bd ∧
      ‖x.val - v.1‖⁻¹ • (x.val - v.1) ∈ disjointLinkPieces P v i}
  have hQ_facet : Q_i ⊆ facetSet P F := by
    intro x ⟨_, hxv, hxi⟩
    have hval_ne : x.val ≠ v.1 := fun h ↦ hxv (BoundaryPoint.ext h)
    have hnorm_pos : 0 < ‖x.val - v.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hval_ne)
    have horth := (hD_sub i hxi).2
    rw [inner_smul_right] at horth
    have horth' : ⟪facetNormal P F, x.val - v.1⟫ = 0 :=
      (mul_eq_zero.mp horth).resolve_left (inv_ne_zero hnorm_pos.ne')
    have hv_eq := inner_facetNormal_eq_on_facet P F hvF
    have hsub : x.val - boundaryCenter P = (v.1 - boundaryCenter P) + (x.val - v.1) := by abel
    exact bg_mem_facet_of_inner_facetNormal_eq P F
      (P.isClosed.frontier_subset x.mem_frontier)
      (by rw [hsub, inner_add_right, hv_eq, horth', add_zero])
  change ENNReal.ofReal (r ^ (d - 1) / ((d : ℝ) - 1)) *
      (μHE[d - 2] : Measure (Euc d)) (disjointLinkPieces P v i) ≤
    boundaryHausdorffMeasure P Q_i
  rw [boundaryHausdorffMeasure_facet_subset_eq_euc P hd2 F hQ_facet]
  set uF := facetNormal P F
  have huF_norm : ‖uF‖ = 1 := norm_facetNormal P F
  have huF_ne : uF ≠ 0 := fun h ↦ by simp [h] at huF_norm
  set E_F := (ℝ ∙ uF)ᗮ
  have hdim_EF : finrank ℝ E_F = d - 1 := by
    have h1 := (ℝ ∙ uF).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton huF_ne, finrank_euclideanSpace_fin] at h1
    change 1 + finrank ℝ E_F = d at h1
    omega
  let ψ_F : E_F → Euc d := fun y ↦ v.1 + (y : Euc d)
  have hψ_iso : Isometry ψ_F := (isometry_add_left v.1).comp E_F.subtypeₗᵢ.isometry
  set S_sph : Set (Metric.sphere (0 : E_F) 1) :=
    (fun z : Metric.sphere (0 : E_F) 1 ↦ (z.1 : Euc d)) ⁻¹' disjointLinkPieces P v i
  have hSsph_meas : MeasurableSet S_sph :=
    (hD_meas i).preimage (continuous_subtype_val.comp continuous_subtype_val).measurable
  have himg_sub : ψ_F '' (Ioo (0 : ℝ) r • (Subtype.val '' S_sph)) ⊆ BoundaryPoint.val '' Q_i := by
    rintro _ ⟨_, ⟨t, ⟨ht_pos, ht_lt⟩, _, ⟨z, hz_S, rfl⟩, rfl⟩, rfl⟩
    set u : Euc d := (z.1 : Euc d)
    obtain ⟨hu_norm, hu_orth⟩ := hD_sub i hz_S
    have hu_link : u ∈ sphericalVertexLink P v := hD_union ▸ Set.mem_iUnion_of_mem i hz_S
    have hu_cone : u ∈ polytopeTangentCone P v := isClosed_closure.frontier_subset hu_link.1
    rw [polytopeTangentCone_eq_halfspaces P hd1 v] at hu_cone
    have htu_norm : ‖t • u‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm, mul_one]
    have htu_lt : ‖t • u‖ < r_cone := htu_norm.trans_lt (ht_lt.trans hr_lt)
    have hyP : v.1 + t • u ∈ P.carrier := by
      refine (hcone (t • u) htu_lt).1.mpr fun G hG ↦ ?_
      rw [inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hu_cone G hG)
    have hyF : v.1 + t • u ∈ F.carrier := by
      have hv_eq := inner_facetNormal_eq_on_facet P F hvF
      have hsub : (v.1 + t • u) - boundaryCenter P = (v.1 - boundaryCenter P) + t • u := by abel
      exact bg_mem_facet_of_inner_facetNormal_eq P F hyP
        (by rw [hsub, inner_add_right, hv_eq, inner_smul_right, hu_orth, mul_zero, add_zero])
    let x_pt : BoundaryPoint P := ⟨v.1 + t • u, F.subset_frontier hyF⟩
    have hx_diff : x_pt.val - v.1 = t • u := add_sub_cancel_left v.1 (t • u)
    have hx_dist : dist x_pt v_bd = t := by
      have hd_eq := facet_segment_boundaryDist_eq_norm P hd2 F
        (show x_pt.val ∈ F.carrier from hyF) (show v_bd.val ∈ F.carrier from hvF)
      change dist x_pt v_bd = ‖x_pt.val - v.1‖ at hd_eq
      rw [hd_eq, hx_diff, htu_norm]
    have hx_ne : x_pt ≠ v_bd := fun heq ↦ by
      rw [heq, dist_self] at hx_dist
      exact ht_pos.ne hx_dist
    have hx_dir : ‖x_pt.val - v.1‖⁻¹ • (x_pt.val - v.1) ∈ disjointLinkPieces P v i := by
      rw [hx_diff, htu_norm, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
      exact hz_S
    refine ⟨x_pt, ⟨Metric.mem_closedBall.mpr (hx_dist.trans_le ht_lt.le), hx_ne, hx_dir⟩, ?_⟩
    dsimp only [x_pt, ψ_F, u]
    rw [Submodule.coe_smul_of_tower]
  have hcone_vol :
      (μHE[d - 1] : Measure (Euc d)) (ψ_F '' (Ioo (0 : ℝ) r • (Subtype.val '' S_sph))) =
        ENNReal.ofReal (r ^ (d - 1) / ((d : ℝ) - 1)) *
          (μHE[d - 2] : Measure (Euc d)) (disjointLinkPieces P v i) := by
    rw [hψ_iso.euclideanHausdorffMeasure_image, ← hdim_EF,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    have hIoo : Ioo (0 : ℝ) r = r • Ioo (0 : ℝ) 1 := by
      ext x
      simp only [mem_Ioo, Set.mem_smul_set, smul_eq_mul]
      constructor
      · intro hx
        exact ⟨r⁻¹ * x, ⟨mul_pos (inv_pos.mpr hr_pos) hx.1,
          (inv_mul_lt_iff₀ hr_pos).mpr (by linarith [hx.2])⟩,
          mul_inv_cancel_left₀ hr_pos.ne' x⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨mul_pos hr_pos hy.1, by nlinarith [hy.2]⟩
    have hdim_pos : 0 < finrank ℝ E_F := by omega
    have : Nontrivial E_F := Module.nontrivial_of_finrank_pos hdim_pos
    rw [hIoo, smul_assoc, Measure.addHaar_smul_of_nonneg volume hr_pos.le, hdim_EF]
    have htoSph := Measure.toSphere_apply' (volume : Measure E_F) hSsph_meas
    rw [hdim_EF] at htoSph
    have hfin_ne0 : ((d - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
    have hfin_top : ((d - 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hvol_unit : (volume : Measure E_F) (Ioo (0 : ℝ) 1 • (Subtype.val '' S_sph)) =
        ((d - 1 : ℕ) : ℝ≥0∞)⁻¹ * (volume : Measure E_F).toSphere S_sph := by
      rw [htoSph, ← mul_assoc, ENNReal.inv_mul_cancel hfin_ne0 hfin_top, one_mul]
    have hemb := MeasurableEmbedding.subtype_coe
      (isClosed_sphere (x := (0 : E_F)) (ε := 1)).measurableSet
    have hsub2 : finrank ℝ E_F - 1 = d - 2 := by omega
    have htoSph_eq : (volume : Measure E_F).toSphere S_sph =
        (μHE[d - 2] : Measure (Euc d)) (disjointLinkPieces P v i) := by
      rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, hsub2,
        hemb.comap_apply, ← E_F.subtypeₗᵢ.isometry.euclideanHausdorffMeasure_image]
      congr 1
      ext w
      simp only [mem_image, S_sph, mem_preimage]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact hz
      · intro hw
        obtain ⟨hw_norm, hw_orth⟩ := hD_sub i hw
        let y : E_F := ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw_orth⟩
        exact ⟨y, ⟨⟨y, by
          rw [Metric.mem_sphere, dist_zero_right, ← E_F.subtypeₗᵢ.norm_map]
          exact hw_norm⟩, hw, rfl⟩, rfl⟩
    have hcast_d : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd1, Nat.cast_one]
    have hfactor : ENNReal.ofReal (r ^ (d - 1)) * ((d - 1 : ℕ) : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (r ^ (d - 1) / ((d : ℝ) - 1)) := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg hr_pos.le _),
        ENNReal.ofReal_inv_of_pos hd_sub_pos, ← hcast_d, ENNReal.ofReal_natCast]
    rw [hvol_unit, htoSph_eq, ← mul_assoc, hfactor]
  exact hcone_vol ▸ measure_mono himg_sub

/-- **Exact Small-Radius Conical Ball Volume Formula (`lem_exact_conical_ball`)**:
for every full-dimensional compact convex $d$-polytope `P` (`3 ≤ d`) and every vertex
`v : P.Vertex`, there exists `r_star > 0` such that for all `0 < r ≤ r_star`,
$$\mathcal{H}^{d - 1}\bigl(B_{\partial P}(v, r)\bigr)
  = \omega_{d - 1}\,\theta_v\,r^{d - 1}
  = \frac{\mathcal{H}^{d - 2}(\Sigma_v(\partial P))}{d - 1}\,r^{d - 1}.$$ -/
theorem lem_exact_conical_ball {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) (v : P.Vertex) :
    ∃ r_star : ℝ, 0 < r_star ∧ ∀ {r : ℝ}, 0 < r → r ≤ r_star →
      (boundaryHausdorffMeasure P
          (Metric.closedBall (vertexBoundaryPoint P (by omega) v) r)).toReal =
        unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v * r ^ (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨r_cone, hr_cone_pos, hcone⟩ := exists_vertex_cone_ball P hd1 v
  refine ⟨r_cone / 2, half_pos hr_cone_pos, fun {r} hr_pos hr_le ↦ ?_⟩
  rw [unitBallVolume_mul_vertexSolidAngleDensity P hd v]
  apply le_antisymm (thm_boundary_bishopGromov_vertex_cone P hd v hr_pos).1
  have hr_lt : r < r_cone := lt_of_le_of_lt hr_le (half_lt_self hr_cone_pos)
  obtain ⟨hD_meas, _, hD_disj, hD_union⟩ := disjointLinkPieces_props P hd1 v
  set L := (activeFacets P v).toList
  set v_bd := vertexBoundaryPoint P hd1 v
  let φ_dir : BoundaryPoint P → Euc d := fun x ↦ ‖x.val - v.1‖⁻¹ • (x.val - v.1)
  have hφ_meas : Measurable φ_dir := by
    have hdiff_cont : Continuous (fun x : BoundaryPoint P ↦ x.val - v.1) :=
      (BoundaryPoint.lipschitzWith_one_val P).continuous.sub continuous_const
    exact hdiff_cont.norm.measurable.inv.smul hdiff_cont.measurable
  let Q : Fin L.length → Set (BoundaryPoint P) := fun i ↦
    {x : BoundaryPoint P | x ∈ Metric.closedBall v_bd r ∧ x ≠ v_bd ∧
      φ_dir x ∈ disjointLinkPieces P v i}
  have hQ_meas : ∀ i : Fin L.length, MeasurableSet (Q i) := fun i ↦
    measurableSet_closedBall.inter
      (isOpen_compl_singleton.measurableSet.inter ((hD_meas i).preimage hφ_meas))
  have hQ_disj : Pairwise (fun i j ↦ Disjoint (Q i) (Q j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hxi hxj ↦
      Set.disjoint_left.mp (hD_disj hij) hxi.2.2 hxj.2.2
  have hQ_sub : (⋃ i : Fin L.length, Q i) ⊆ Metric.closedBall v_bd r :=
    Set.iUnion_subset fun _ _ hx ↦ hx.1
  have hlink_sum : (μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v) =
      ∑ i : Fin L.length, (μHE[d - 2] : Measure (Euc d)) (disjointLinkPieces P v i) := by
    rw [← hD_union, measure_iUnion hD_disj hD_meas, tsum_fintype]
  have hmeas_ge : ENNReal.ofReal (r ^ (d - 1) / ((d : ℝ) - 1)) *
        (μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v) ≤
      boundaryHausdorffMeasure P (Metric.closedBall v_bd r) := by
    calc ENNReal.ofReal (r ^ (d - 1) / ((d : ℝ) - 1)) *
            (μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)
        = ∑ i : Fin L.length, ENNReal.ofReal (r ^ (d - 1) / ((d : ℝ) - 1)) *
            (μHE[d - 2] : Measure (Euc d)) (disjointLinkPieces P v i) := by
          rw [hlink_sum, Finset.mul_sum]
      _ ≤ ∑ i : Fin L.length, boundaryHausdorffMeasure P (Q i) :=
          Finset.sum_le_sum fun i _ ↦ conical_piece_measure_ge P hd v hcone hr_pos hr_lt i
      _ = boundaryHausdorffMeasure P (⋃ i : Fin L.length, Q i) := by
          rw [measure_iUnion hQ_disj hQ_meas, tsum_fintype]
      _ ≤ boundaryHausdorffMeasure P (Metric.closedBall v_bd r) := measure_mono hQ_sub
  have hcb_fin : boundaryHausdorffMeasure P (Metric.closedBall v_bd r) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (subset_univ _)) (boundaryArea_lt_top P hd2)).ne
  have hreal := ENNReal.toReal_mono hcb_fin hmeas_ge
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hr_pos.le _) hd_sub_pos.le)] at hreal
  exact (by ring :
    ((μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)).toReal /
      ((d : ℝ) - 1) * r ^ (d - 1) =
    r ^ (d - 1) / ((d : ℝ) - 1) *
      ((μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)).toReal).trans_le hreal

/-- Link-measure form of `lem_exact_conical_ball` (`3 ≤ d`). -/
theorem lem_exact_conical_ball_link {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) (v : P.Vertex) :
    ∃ r_star : ℝ, 0 < r_star ∧ ∀ {r : ℝ}, 0 < r → r ≤ r_star →
      (boundaryHausdorffMeasure P
          (Metric.closedBall (vertexBoundaryPoint P (by omega) v) r)).toReal =
        ((μHE[d - 2] : Measure (Euc d)) (sphericalVertexLink P v)).toReal /
          ((d : ℝ) - 1) * r ^ (d - 1) := by
  obtain ⟨r_star, hr_star, heq⟩ := lem_exact_conical_ball P hd v
  refine ⟨r_star, hr_star, fun {r} hr0 hr_le ↦ ?_⟩
  rw [heq hr0 hr_le, unitBallVolume_mul_vertexSolidAngleDensity P hd v]

theorem vertexSolidAngleDensity_pos {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) (v : P.Vertex) :
    0 < vertexSolidAngleDensity P hd v := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨r_star, hr_pos, heq⟩ := lem_exact_conical_ball P hd v
  have hvol_eq := heq hr_pos le_rfl
  have hm_pos : 0 < (boundaryMeasure P
      (Metric.closedBall (vertexBoundaryPoint P (by omega) v) r_star)).toReal :=
    boundaryMeasure_closedBall_pos P hd _ hr_pos
  rw [boundaryMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul, hvol_eq] at hm_pos
  have hfac_pos : 0 < (boundaryArea P)⁻¹.toReal * unitBallVolume (d - 1) * r_star ^ (d - 1) :=
    mul_pos (mul_pos (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (boundaryArea_lt_top P hd2).ne)
      (ENNReal.inv_ne_top.mpr (boundaryArea_pos P hd2).ne')) (unitBallVolume_pos (d - 1)))
      (pow_pos hr_pos _)
  have hprod_pos : 0 < ((boundaryArea P)⁻¹.toReal * unitBallVolume (d - 1) * r_star ^ (d - 1)) *
      vertexSolidAngleDensity P hd v := by
    linarith
  exact pos_of_mul_pos_right hprod_pos hfac_pos.le

end CroftonProof

end RoughRicciPolytopes

end
