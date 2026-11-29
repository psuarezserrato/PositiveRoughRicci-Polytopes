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

public import RoughRicciPolytopes.BoundaryRoughCD.IcosahedronAndNets
public import RoughRicciPolytopes.Doubling.TheoremC
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Data.EReal.Operations

/-!
# Synthetic Dimension Optimality on Spherical Nets and Geodesic Icosahedra (`W3`)

This module formalizes Section 6.3 (`prop:dimension-optimality-nets`,
`AlexandrovSpectralPolytopes-2026.tex` L2049–2147), establishing that the synthetic dimension
parameter $N = d - 1$ in `thm_calibrated_rough_curvature` (`MainTheorem D`) cannot be lowered to
any $N \in [1, d - 1)$ in general:

1. **Intermediate-Scale Ball-Growth Comparability & Glued-Coupling Obstruction Engine**:
   * `HasIntermediateEuclideanBallGrowth P x₀ ρ₁ c₀ ϑ` (`L2056–2060`):
     $$(1 - \vartheta)\,c_0\,r^{d - 1} \le \mu\bigl(B_{\partial P}(x_0, r)\bigr) \le
       (1 + \vartheta)\,c_0\,r^{d - 1} \qquad
       \forall r \in \bigl[\tfrac{1}{4}\rho_1, 2\rho_1\bigr].$$
   * `not_roughCD_of_vertex_cut_test`: unified finite-space optimal-transport / Rényi-entropy
     obstruction testing $\nu_0 := \delta_{v_*}$ against $\nu_1 := m_V(S_1)^{-1} m_V \restr S_1$
     at general $t \in (0, 1)$, bounding tail mass on $V \setminus S_{\mathrm{cut}}$ via the
     pointwise quadratic lower bound
     $(1 - t) a^2 + t b^2 - t(1 - t) w^2 \ge
       \min\{(\delta - (1 + t)\eta)^2,\,(1 - t)^2(t + \delta - \eta)^2\}\,\rho_1^2$ (`L2143`).
2. **General Intermediate-Scale Dimension-Optimality Criterion (`prop_dimension_optimality_nets`,
   L2051–2112)**:
   for every $d \ge 3$ and $N \in [1, d - 1)$ ($N' := \frac{1}{2}(N + d - 1)$), constructs
   $\vartheta_*(d, N) \in (0, 1)$ and $\eta_*(d, N, \vartheta) > 0$ such that intermediate-scale
   comparability together with
   $R_{\partial P}(P) / \rho_1 \le
     \eta_*(d, N, \vartheta)\,\min\{1, (c_0 \rho_1^{d-1})^{1/(N'-1)}\}$
   refutes `RoughCD (boundaryVertexMMS P hd1) (4 * boundaryVoronoiRadius P hd1) 0 N`.
3. **Unconditional Instantiation on Spherical $\varepsilon_n$-Nets
   (`prop_epsNet_satisfies_dimension_optimality`, L2063–2065, L2114–2123)**:
   tangent-plane projection comparability on `RoundSphere (d - 1) 0 1` yields intermediate-scale
   comparability at $\rho_1 = \sqrt{\varepsilon_n}$ with $\vartheta_n \to 0$ and
   $R_{\partial P_n} / \rho_1 \to 0$, and at a fixed mesoscopic scale $\rho_0(d, N) > 0$ refutes
   weak $4 R_{\partial P_n}\text{-}\mathsf{CD}(0, N)$ unconditionally for all sufficiently large
   $n$.
4. **Certified Finite Geodesic Icosahedral Witness $I_{32}$
   (`thm_I32_dimension_optimality_witness`, L2066–2069, L2125–2147)**:
   * bounded Voronoi cell-mass ratio $\rho_{\mathrm{vol}}(I_k) < 8.2$ for all $k \ge 1$;
   * Archimedes / Lambert exact spherical cap formula
     $\mathrm{vol}_{S^2}(B_{S^2}(u_0, \alpha)) = \sin^2(\alpha / 2)$ (`0 < α ≤ π`) and radial
     Jacobian cap sandwich
     $c_{32}^3 \sin^2(c_{32} r / 2) \le \mu_{32}(B_{\partial I_{32}}(x_0, r)) \le
       c_{32}^{-4} \sin^2(r / (2 c_{32}))$;
   * certified dyadic covering radius $R_{\partial I_{32}} \le 1.7787 \times 10^{-10} \le
     1.779 \times 10^{-10}$, tail mass $< 7.23 \times 10^{-7}$, numerical margin
     $< 0.04368 < 0.04416$, and unconditional refutation of both
     `RoughCD (boundaryVertexMMS (geodesicIcosahedron 32) _) (4 * R_32) 0 (3 / 2)`
     and `N = 1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric Topology Module
open scoped Classical ENNReal NNReal BigOperators RealInnerProductSpace Function Pointwise

namespace RoughRicciPolytopes

/-! ### 1. Intermediate-Scale Ball Growth & Unified Vertex-Cut Obstruction Engine -/

/-- Local intermediate-scale Euclidean ball-growth comparability on $[\frac{1}{4}\rho_1, 2\rho_1]$
(`AlexandrovSpectralPolytopes-2026.tex` L2056–2060):
$$(1 - \vartheta)\,c_0\,r^{d - 1} \le \mu\bigl(B_{\partial P}(x_0, r)\bigr) \le
  (1 + \vartheta)\,c_0\,r^{d - 1} \qquad \forall r \in \bigl[\tfrac{1}{4}\rho_1, 2\rho_1\bigr].$$ -/
def HasIntermediateEuclideanBallGrowth {d : ℕ} (P : ConvexPolytope d)
    (x₀ : BoundaryPoint P) (ρ₁ c₀ ϑ : ℝ) : Prop :=
  ∀ r ∈ Set.Icc (ρ₁ / 4) (2 * ρ₁),
    (1 - ϑ) * c₀ * r ^ (d - 1) ≤ (boundaryMeasure P (Metric.ball x₀ r)).toReal ∧
      (boundaryMeasure P (Metric.ball x₀ r)).toReal ≤ (1 + ϑ) * c₀ * r ^ (d - 1)

/-- Weighted concave power bound on a finite subset `S` of a discrete reference space `Y` with
strictly positive reference weights `m {y} > 0` (`1 < N'`):
$$\sum_{y \in S} m(\{y\})\,\Bigl(\frac{\nu(\{y\})}{m(\{y\})}\Bigr)^{1 - 1/N'} \le
  m(S)^{1/N'}\,\nu(S)^{1 - 1/N'}.$$ -/
private theorem weighted_finset_rpow_sum_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] (m ν : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure ν]
    (hm_pos : ∀ y : Y, 0 < m {y}) {N' : ℝ} (hN' : 1 < N') (S : Finset Y) :
    (∑ y ∈ S, (m {y}).toReal * ((ν {y}).toReal / (m {y}).toReal) ^ (1 - N'⁻¹)) ≤
      (∑ y ∈ S, (m {y}).toReal) ^ (N'⁻¹) *
        (∑ y ∈ S, (ν {y}).toReal) ^ (1 - N'⁻¹) := by
  have hN'_pos : 0 < N' := zero_lt_one.trans hN'
  set r := 1 - N'⁻¹
  have hr_pos : 0 < r := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN')
  have hr_le1 : r ≤ 1 := sub_le_self 1 (inv_nonneg.mpr hN'_pos.le)
  by_cases hS : S.Nonempty
  · set mS := ∑ y ∈ S, (m {y}).toReal
    set νS := ∑ y ∈ S, (ν {y}).toReal
    have hm_y_pos : ∀ y : Y, 0 < (m {y}).toReal := fun y ↦
      ENNReal.toReal_pos (hm_pos y).ne' (measure_ne_top m {y})
    have hmS_pos : 0 < mS := Finset.sum_pos (fun y _ ↦ hm_y_pos y) hS
    have hνS_nn : 0 ≤ νS := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hw_nn : ∀ y ∈ S, 0 ≤ (m {y}).toReal / mS := fun y _ ↦
      div_nonneg (hm_y_pos y).le hmS_pos.le
    have hw_sum : ∑ y ∈ S, (m {y}).toReal / mS = 1 := by
      rw [← Finset.sum_div, div_self hmS_pos.ne']
    have hconc := (Real.concaveOn_rpow hr_pos.le hr_le1).le_map_sum
      (t := S) (w := fun y ↦ (m {y}).toReal / mS)
      (p := fun y ↦ (ν {y}).toReal / (m {y}).toReal)
      hw_nn hw_sum (fun y _ ↦ mem_Ici.mpr (div_nonneg ENNReal.toReal_nonneg (hm_y_pos y).le))
    simp only [smul_eq_mul] at hconc
    have havg : (∑ y ∈ S, ((m {y}).toReal / mS) * ((ν {y}).toReal / (m {y}).toReal)) =
        νS / mS := by
      have hterm : ∀ y ∈ S, ((m {y}).toReal / mS) * ((ν {y}).toReal / (m {y}).toReal) =
          (ν {y}).toReal / mS := fun y _ ↦ by
        have hmy := (hm_y_pos y).ne'
        field_simp [hmy, hmS_pos.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    rw [havg, Real.div_rpow hνS_nn hmS_pos.le] at hconc
    have hlhs : ∑ y ∈ S, ((m {y}).toReal / mS) *
        ((ν {y}).toReal / (m {y}).toReal) ^ r =
        mS⁻¹ * ∑ y ∈ S, (m {y}).toReal * ((ν {y}).toReal / (m {y}).toReal) ^ r := by
      simp_rw [div_eq_inv_mul _ mS, mul_assoc, ← Finset.mul_sum]
    rw [hlhs] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hmS_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hmS_pos.ne', one_mul] at hmul
    refine hmul.trans_eq ?_
    have hm_exp : mS * (mS ^ r)⁻¹ = mS ^ (N'⁻¹) := by
      rw [← Real.rpow_neg hmS_pos.le,
        ← Real.rpow_one_add' hmS_pos.le (by dsimp only [r]; linarith [inv_pos.mpr hN'_pos])]
      dsimp only [r]; ring_nf
    calc mS * (νS ^ r / mS ^ r)
        = (mS * (mS ^ r)⁻¹) * νS ^ r := by ring
      _ = mS ^ (N'⁻¹) * νS ^ r := by rw [hm_exp]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [Real.zero_rpow (inv_ne_zero hN'_pos.ne'), Real.zero_rpow hr_pos.ne']

/-- **Unified Vertex-Cut Rough-Curvature Obstruction (`L2084–2112`, `L2141–2146`)**:
let $P \subset \mathbb{R}^d$ ($d \ge 3$) be a convex $d$-polytope, $x_0 \in \partial P$,
$\rho_1 > 0$, $t \in (0, 1)$, $\delta > 0$, and $\eta := R_{\partial P}(P) / \rho_1$. Suppose
$(1 + t)\eta < \delta$, $\eta < 1$, and there exist $m_1 > 0$ and $m_{\mathrm{cut}} \ge 0$ such
that:
* $\mu(B_{\partial P}(x_0, (1 - \eta)\rho_1)) \ge m_1$,
* $\mu(B_{\partial P}(x_0, (t + \delta + \eta)\rho_1)) \le m_{\mathrm{cut}}$, and
* for $1 \le N \le N'$ with $1 < N'$ and
  $$c_{\mathrm{quad}} :=
      \min\bigl\{(\delta - (1 + t)\eta)^2,\;(1 - t)^2(t + \delta - \eta)^2\bigr\},
    \qquad
    B_{\mathrm{tail}} := \frac{16 t(1 - t)(1 + \eta)\eta + 16 \eta^2}{c_{\mathrm{quad}}},$$
  one has $m_{\mathrm{cut}}^{1/N'} + B_{\mathrm{tail}}^{1 - 1/N'} \le t\,m_1^{1/N'}$.

Then `¬ RoughCD (boundaryVertexMMS P hd1) (4 * boundaryVoronoiRadius P hd1) 0 N`. -/
theorem not_roughCD_of_vertex_cut_test {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (x₀ : BoundaryPoint P) {ρ₁ t δ N N' m_S1_lb m_cut_ub : ℝ}
    (hρ₁ : 0 < ρ₁) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (_hδ : 0 < δ)
    (hN : 1 ≤ N) (hNN' : N ≤ N') (hN'1 : 1 < N')
    (hη_lt_δ : (1 + t) * (boundaryVoronoiRadius P (by omega) / ρ₁) < δ)
    (_hη_lt1 : boundaryVoronoiRadius P (by omega) / ρ₁ < 1)
    (hm_S1_pos : 0 < m_S1_lb) (_hm_cut_nn : 0 ≤ m_cut_ub)
    (hball_S1 : m_S1_lb ≤
      (boundaryMeasure P
        (Metric.ball x₀ ((1 - boundaryVoronoiRadius P (by omega) / ρ₁) * ρ₁))).toReal)
    (hball_cut :
      (boundaryMeasure P
        (Metric.ball x₀ ((t + δ + boundaryVoronoiRadius P (by omega) / ρ₁) * ρ₁))).toReal ≤
        m_cut_ub)
    (hent_ineq :
      let η := boundaryVoronoiRadius P (by omega) / ρ₁
      let c_quad := min ((δ - (1 + t) * η) ^ 2) ((1 - t) ^ 2 * (t + δ - η) ^ 2)
      let B_tail := (16 * t * (1 - t) * (1 + η) * η + 16 * η ^ 2) / c_quad
      m_cut_ub ^ (N'⁻¹) + B_tail ^ (1 - N'⁻¹) ≤ t * m_S1_lb ^ (N'⁻¹)) :
    ¬ RoughCD (boundaryVertexMMS P (by omega))
        (4 * boundaryVoronoiRadius P (by omega)) 0 N := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  -- Pure scalar quadratic & division helpers proved before introducing discrete/MMS bindings:
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hN'_pos : 0 < N' := zero_lt_one.trans hN'1
  have hquad_scalar : ∀ {η_v c_q a b w : ℝ},
      0 ≤ η_v → 0 < δ - (1 + t) * η_v → 0 < t + δ - η_v →
      c_q = min ((δ - (1 + t) * η_v) ^ 2) ((1 - t) ^ 2 * (t + δ - η_v) ^ 2) →
      0 ≤ a → 0 ≤ b → 0 ≤ w → w ≤ a + b →
      0 ≤ (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * w ^ 2 ∧
        ((t + δ - η_v) * ρ₁ ≤ a → w ≤ (1 + η_v) * ρ₁ →
          c_q * ρ₁ ^ 2 ≤ (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * w ^ 2) := by
    intro η_v c_q a b w _ hδ_s htδ_s hcq_def _ _ hw0 htri_w
    refine ⟨?_, fun ha_ge hw_le ↦ ?_⟩
    · have hw_sq : w ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hw0 htri_w 2
      have hid : (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * w ^ 2 =
          ((1 - t) * a - t * b) ^ 2 + t * (1 - t) * ((a + b) ^ 2 - w ^ 2) := by ring
      rw [hid]
      exact add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg ht.1.le h1t_pos.le) (sub_nonneg.mpr hw_sq))
    · rcases le_total w a with hwa | haw
      · have hw2 : w ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hw0 hwa 2
        have h1 : (1 - t) ^ 2 * a ^ 2 ≤
            (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * w ^ 2 := by
          have hb2 : 0 ≤ t * b ^ 2 := mul_nonneg ht.1.le (sq_nonneg b)
          have htw : t * (1 - t) * w ^ 2 ≤ t * (1 - t) * a ^ 2 :=
            mul_le_mul_of_nonneg_left hw2 (mul_nonneg ht.1.le h1t_pos.le)
          have hid : (1 - t) * a ^ 2 - t * (1 - t) * a ^ 2 = (1 - t) ^ 2 * a ^ 2 := by ring
          linarith
        have ha2 : ((t + δ - η_v) * ρ₁) ^ 2 ≤ a ^ 2 :=
          pow_le_pow_left₀ (mul_pos htδ_s hρ₁).le ha_ge 2
        rw [hcq_def]
        calc min ((δ - (1 + t) * η_v) ^ 2) ((1 - t) ^ 2 * (t + δ - η_v) ^ 2) * ρ₁ ^ 2
            ≤ (1 - t) ^ 2 * (t + δ - η_v) ^ 2 * ρ₁ ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ρ₁)
          _ = (1 - t) ^ 2 * ((t + δ - η_v) * ρ₁) ^ 2 := by ring
          _ ≤ (1 - t) ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left ha2 (sq_nonneg _)
          _ ≤ (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * w ^ 2 := h1
      · have hsub_le : w - a ≤ b := by linarith
        have hb2 : (w - a) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr haw) hsub_le 2
        have h1 : (a - t * w) ^ 2 ≤
            (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * w ^ 2 := by
          have hid : (1 - t) * a ^ 2 + t * (w - a) ^ 2 - t * (1 - t) * w ^ 2 =
              (a - t * w) ^ 2 := by ring
          linarith [mul_le_mul_of_nonneg_left hb2 ht.1.le]
        have hatw_ge : (δ - (1 + t) * η_v) * ρ₁ ≤ a - t * w := by
          have htw_le : t * w ≤ t * ((1 + η_v) * ρ₁) := mul_le_mul_of_nonneg_left hw_le ht.1.le
          have hid : (t + δ - η_v) * ρ₁ - t * ((1 + η_v) * ρ₁) =
              (δ - (1 + t) * η_v) * ρ₁ := by ring
          linarith
        have hatw_sq : ((δ - (1 + t) * η_v) * ρ₁) ^ 2 ≤ (a - t * w) ^ 2 :=
          pow_le_pow_left₀ (mul_pos hδ_s hρ₁).le hatw_ge 2
        rw [hcq_def]
        calc min ((δ - (1 + t) * η_v) ^ 2) ((1 - t) ^ 2 * (t + δ - η_v) ^ 2) * ρ₁ ^ 2
            ≤ (δ - (1 + t) * η_v) ^ 2 * ρ₁ ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ρ₁)
          _ = ((δ - (1 + t) * η_v) * ρ₁) ^ 2 := by ring
          _ ≤ (a - t * w) ^ 2 := hatw_sq
          _ ≤ (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * w ^ 2 := h1
  have hrhs_scalar : ∀ {η_v R_v W_d D₀ C_q ε' : ℝ},
      0 ≤ η_v → R_v = η_v * ρ₁ → W_d ≤ (1 + η_v) * ρ₁ →
      D₀ ≤ (t * W_d + 4 * R_v) ^ 2 → C_q ≤ ((1 - t) * W_d + 4 * R_v) ^ 2 + ε' →
      (1 - t) * D₀ + t * C_q - t * (1 - t) * W_d ^ 2 ≤
        (16 * t * (1 - t) * (1 + η_v) * η_v + 16 * η_v ^ 2) * ρ₁ ^ 2 + t * ε' := by
    intro η_v R_v W_d D₀ C_q ε' hη0 hRv hWd hD₀ hCq
    have hstep1 : (1 - t) * D₀ + t * C_q - t * (1 - t) * W_d ^ 2 ≤
        (1 - t) * (t * W_d + 4 * R_v) ^ 2 +
          t * (((1 - t) * W_d + 4 * R_v) ^ 2 + ε') - t * (1 - t) * W_d ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hD₀ h1t_pos.le,
        mul_le_mul_of_nonneg_left hCq ht.1.le]
    have hid_W : (1 - t) * (t * W_d + 4 * R_v) ^ 2 +
        t * (((1 - t) * W_d + 4 * R_v) ^ 2 + ε') - t * (1 - t) * W_d ^ 2 =
        16 * t * (1 - t) * W_d * R_v + 16 * R_v ^ 2 + t * ε' := by ring
    have hWR_le : 16 * t * (1 - t) * W_d * R_v + 16 * R_v ^ 2 ≤
        (16 * t * (1 - t) * (1 + η_v) * η_v + 16 * η_v ^ 2) * ρ₁ ^ 2 := by
      rw [hRv]
      have h1 : 16 * t * (1 - t) * W_d * (η_v * ρ₁) ≤
          16 * t * (1 - t) * ((1 + η_v) * ρ₁) * (η_v * ρ₁) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hWd
            (mul_nonneg (mul_nonneg (by norm_num) ht.1.le) h1t_pos.le))
          (mul_nonneg hη0 hρ₁.le)
      have hid2 : 16 * t * (1 - t) * ((1 + η_v) * ρ₁) * (η_v * ρ₁) + 16 * (η_v * ρ₁) ^ 2 =
          (16 * t * (1 - t) * (1 + η_v) * η_v + 16 * η_v ^ 2) * ρ₁ ^ 2 := by ring
      linarith
    linarith
  have hdiv_scalar : ∀ {η_v c_q B_t p : ℝ},
      0 < c_q → B_t = (16 * t * (1 - t) * (1 + η_v) * η_v + 16 * η_v ^ 2) / c_q →
      c_q * ρ₁ ^ 2 * p ≤ (16 * t * (1 - t) * (1 + η_v) * η_v + 16 * η_v ^ 2) * ρ₁ ^ 2 →
      p ≤ B_t := by
    intro η_v c_q B_t p hcq_pos hBt hprod
    rw [hBt, le_div_iff₀ hcq_pos]
    have hmul : (p * c_q) * ρ₁ ^ 2 ≤
        (16 * t * (1 - t) * (1 + η_v) * η_v + 16 * η_v ^ 2) * ρ₁ ^ 2 := by linarith
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hρ₁)
  set D_vor := boundaryVoronoiDiscretization P hd1
  set V := D_vor.NetCarrier
  set M_V := boundaryVertexMMS P hd1
  set R := boundaryVoronoiRadius P hd1
  have hR_nn : 0 ≤ R := boundaryVoronoiRadius_nonneg P hd1
  set η := R / ρ₁
  have hη_nn : 0 ≤ η := div_nonneg hR_nn hρ₁.le
  have hR_eq : R = η * ρ₁ := (div_mul_cancel₀ R hρ₁.ne').symm
  have hδ_sub_pos : 0 < δ - (1 + t) * η := sub_pos.mpr hη_lt_δ
  have htδ_sub_pos : 0 < t + δ - η := by
    have : 0 ≤ t * η := mul_nonneg ht.1.le hη_nn
    linarith [ht.1, hδ_sub_pos, this]
  set c_quad := min ((δ - (1 + t) * η) ^ 2) ((1 - t) ^ 2 * (t + δ - η) ^ 2)
  have hc_quad_pos : 0 < c_quad :=
    lt_min (sq_pos_of_pos hδ_sub_pos) (mul_pos (sq_pos_of_pos h1t_pos) (sq_pos_of_pos htδ_sub_pos))
  set B_tail := (16 * t * (1 - t) * (1 + η) * η + 16 * η ^ 2) / c_quad
  have : IsProbabilityMeasure M_V.reference := isProbabilityMeasure_boundaryVertexMMS P hd2
  have hm_pos : ∀ y : V, 0 < M_V.reference {y} := boundaryVertexMMS_singleton_pos P hd2
  -- Helper identifying `M_V.reference {D_vor.netPoint i}` with `boundaryMeasure P (D_vor.cell i)`:
  have hm_cell : ∀ u : V,
      M_V.reference {u} = boundaryMeasure P (D_vor.cell (D_vor.netEquiv.symm u)) := by
    intro u
    set i := D_vor.netEquiv.symm u
    have hu_eq : u = D_vor.netPoint i := by
      have h1 : D_vor.netEquiv i = u := Equiv.apply_symm_apply D_vor.netEquiv u
      exact Subtype.ext (congrArg Subtype.val h1).symm
    rw [hu_eq, show M_V = D_vor.discreteMMS from rfl, VoronoiDiscretization.discreteMMS,
      TauCeti.MetricMeasureSpace.reference_ofFinite, VoronoiDiscretization.discreteMeasure,
      VoronoiDiscretization.measure_finset_sum_apply]
    have hinj : Function.Injective D_vor.netPoint := fun a b hab ↦
      D_vor.pts.injective (congrArg Subtype.val hab)
    rw [Finset.sum_eq_single i]
    · simp only [smul_apply, Measure.dirac_apply' (D_vor.netPoint i) (measurableSet_singleton _),
        Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
      exact congrArg (fun μ ↦ μ (D_vor.cell i)) (reference_boundaryPolytopeMMS P)
    · intro j _ hji
      rw [smul_apply, Measure.dirac_apply' (D_vor.netPoint j) (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (hinj.ne hji)), smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hfinset_mass_eq : ∀ S : Finset V,
      (∑ u ∈ S, (M_V.reference {u}).toReal) =
        (boundaryMeasure P (⋃ u ∈ S, D_vor.cell (D_vor.netEquiv.symm u))).toReal := by
    intro S
    have hdisj : (S : Set V).PairwiseDisjoint (fun u ↦ D_vor.cell (D_vor.netEquiv.symm u)) :=
      fun u _ w _ huw ↦ D_vor.pairwise_disjoint_cell (D_vor.netEquiv.symm.injective.ne huw)
    rw [measure_biUnion_finset hdisj (fun u _ ↦ D_vor.measurableSet_cell _),
      ENNReal.toReal_sum (fun u _ ↦ measure_ne_top (boundaryMeasure P) _)]
    exact Finset.sum_congr rfl fun u _ ↦ congrArg ENNReal.toReal (hm_cell u)
  -- 1. Select `v_* : V` whose Voronoi cell contains `x₀`, so `dist v_*.1 x₀ ≤ R`:
  obtain ⟨i_star, hi_star⟩ := Set.mem_iUnion.mp (D_vor.iUnion_cell ▸ Set.mem_univ x₀)
  let v_star : V := D_vor.netPoint i_star
  have hdist_vstar : dist v_star.1 x₀ ≤ R := D_vor.dist_le_radius i_star x₀ hi_star
  -- 2. Define `S₁` and `S_cut` in `V` and establish their Voronoi-mass bounds:
  let S₁ : Finset V := Finset.univ.filter fun u : V ↦ dist x₀ u.1 ≤ ρ₁
  let S_cut : Finset V := Finset.univ.filter fun u : V ↦ dist x₀ u.1 < (t + δ) * ρ₁
  have hS₁_cover : Metric.ball x₀ ((1 - η) * ρ₁) ⊆
      ⋃ u ∈ S₁, D_vor.cell (D_vor.netEquiv.symm u) := by
    intro y hy
    have hy_lt : dist y x₀ < (1 - η) * ρ₁ := Metric.mem_ball.mp hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (D_vor.iUnion_cell ▸ Set.mem_univ y)
    let u : V := D_vor.netPoint j
    have huj : D_vor.netEquiv.symm u = j := by
      apply D_vor.netEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    have hduy : dist u.1 y ≤ R := D_vor.dist_le_radius j y hj
    have hu_S₁ : u ∈ S₁ := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ u, ?_⟩
      have htri := dist_triangle x₀ y u.1
      rw [dist_comm x₀ y, dist_comm y u.1] at htri
      linarith [hR_eq]
    exact Set.mem_iUnion₂.mpr ⟨u, hu_S₁, huj.symm ▸ hj⟩
  set m_S1 := ∑ u ∈ S₁, (M_V.reference {u}).toReal
  have hm_S1_ge : m_S1_lb ≤ m_S1 := by
    dsimp only [m_S1]
    rw [hfinset_mass_eq S₁]
    exact hball_S1.trans
      (ENNReal.toReal_mono (measure_ne_top (boundaryMeasure P) _) (measure_mono hS₁_cover))
  have hm_S1_pos' : 0 < m_S1 := hm_S1_pos.trans_le hm_S1_ge
  have hScut_sub : (⋃ u ∈ S_cut, D_vor.cell (D_vor.netEquiv.symm u)) ⊆
      Metric.ball x₀ ((t + δ + η) * ρ₁) := by
    intro y hy
    obtain ⟨u, hu_cut, hy_cell⟩ := Set.mem_iUnion₂.mp hy
    have hu_lt : dist x₀ u.1 < (t + δ) * ρ₁ := (Finset.mem_filter.mp hu_cut).2
    have hduy : dist u.1 y ≤ R := by
      have hpts : D_vor.pts (D_vor.netEquiv.symm u) = u.1 :=
        congrArg Subtype.val (Equiv.apply_symm_apply D_vor.netEquiv u)
      have h := D_vor.dist_le_radius (D_vor.netEquiv.symm u) y hy_cell
      rwa [hpts] at h
    rw [Metric.mem_ball, dist_comm]
    have htri := dist_triangle x₀ u.1 y
    linarith [hR_eq]
  set m_cut := ∑ u ∈ S_cut, (M_V.reference {u}).toReal
  have hm_cut_le : m_cut ≤ m_cut_ub := by
    dsimp only [m_cut]
    rw [hfinset_mass_eq S_cut]
    exact (ENNReal.toReal_mono (measure_ne_top (boundaryMeasure P) _)
      (measure_mono hScut_sub)).trans hball_cut
  -- 3. Construct endpoint laws `μ₀ = δ_{v_*}` and `μ₁ = m_V(S₁)⁻¹ m_V|_S₁` in `W₂(V)`:
  set μ₀ : TauCeti.WassersteinSpace 2 V := diracWasserstein v_star
  let ν₁_m : Measure V :=
    ∑ u ∈ S₁, ENNReal.ofReal ((M_V.reference {u}).toReal / m_S1) • Measure.dirac u
  have hν₁_apply_mem : ∀ {u : V}, u ∈ S₁ →
      ν₁_m {u} = ENNReal.ofReal ((M_V.reference {u}).toReal / m_S1) := by
    intro u hu
    rw [VoronoiDiscretization.measure_finset_sum_apply, Finset.sum_eq_single u]
    · simp [Measure.dirac_apply' u (measurableSet_singleton u)]
    · intro w _ hwu
      simp [Measure.dirac_apply' w (measurableSet_singleton u), hwu.symm]
    · intro hu'; exact (hu' hu).elim
  have hν₁_apply_notMem : ∀ {u : V}, u ∉ S₁ → ν₁_m {u} = 0 := by
    intro u hu
    rw [VoronoiDiscretization.measure_finset_sum_apply]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hwu : u ≠ w := fun h ↦ hu (h ▸ hw)
    simp [Measure.dirac_apply' w (measurableSet_singleton u), hwu]
  have hprob_ν₁ : IsProbabilityMeasure ν₁_m := by
    refine ⟨?_⟩
    rw [VoronoiDiscretization.measure_finset_sum_apply]
    simp only [smul_apply, MeasurableSet.univ, Measure.dirac_apply', indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun u _ ↦ div_nonneg ENNReal.toReal_nonneg hm_S1_pos'.le),
      ← Finset.sum_div, div_self hm_S1_pos'.ne', ENNReal.ofReal_one]
  let μ₁ : TauCeti.WassersteinSpace 2 V :=
    TauCeti.WassersteinSpace.mk ν₁_m.toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded v_star BoundedSpace.bounded_univ
        (.of_forall fun _ ↦ mem_univ _))
  have hμ₁_coe : ((μ₁ : ProbabilityMeasure V) : Measure V) = ν₁_m := by simp [μ₁]
  set W := dist μ₀ μ₁
  have hW_le : W ≤ (1 + η) * ρ₁ := by
    have hsq := dist_sq_diracWasserstein_eq_sum v_star μ₁
    rw [hμ₁_coe] at hsq
    have hle_each : ∀ z : V,
        (ν₁_m {z}).toReal * dist v_star z ^ 2 ≤
          (ν₁_m {z}).toReal * ((1 + η) * ρ₁) ^ 2 := by
      intro z
      by_cases hz : z ∈ S₁
      · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2) ENNReal.toReal_nonneg
        have hxz : dist x₀ z.1 ≤ ρ₁ := (Finset.mem_filter.mp hz).2
        have htri : dist v_star z ≤ dist v_star.1 x₀ + dist x₀ z.1 := dist_triangle v_star.1 x₀ z.1
        linarith [hdist_vstar, hR_eq]
      · rw [hν₁_apply_notMem hz]; simp
    have hsum_univ : ∑ z : V, (ν₁_m {z}).toReal = 1 := by
      have hu : (Set.univ : Set V) = ⋃ z ∈ (Finset.univ : Finset V), ({z} : Set V) := by ext; simp
      have h1 : (∑ z : V, ν₁_m {z}) = 1 := by
        rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
          (fun a _ ↦ measurableSet_singleton a), ← hu, measure_univ]
      rw [← ENNReal.toReal_sum fun z _ ↦ measure_ne_top ν₁_m {z}, h1, ENNReal.toReal_one]
    have hW2 : W ^ 2 ≤ ((1 + η) * ρ₁) ^ 2 := by
      calc W ^ 2 = ∑ z : V, (ν₁_m {z}).toReal * dist v_star z ^ 2 := hsq
        _ ≤ ∑ z : V, (ν₁_m {z}).toReal * ((1 + η) * ρ₁) ^ 2 :=
            Finset.sum_le_sum fun z _ ↦ hle_each z
        _ = (∑ z : V, (ν₁_m {z}).toReal) * ((1 + η) * ρ₁) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = ((1 + η) * ρ₁) ^ 2 := by rw [hsum_univ, one_mul]
    exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hW2
  -- 4. Assume `RoughCD M_V (4 * R) 0 N` and extract `η_t` at time `t`:
  intro hCD
  have hLCD := (roughLambdaCD_one_iff_roughCD_zero M_V hN).mpr hCD
  set ν₀_m := ((μ₀ : ProbabilityMeasure V) : Measure V)
  obtain ⟨hac₀, _, hR₀, _⟩ := finite_discrete_entropies M_V.reference ν₀_m hm_pos
  obtain ⟨hac₁, _, hR₁, _⟩ := finite_discrete_entropies M_V.reference
    ((μ₁ : ProbabilityMeasure V) : Measure V) hm_pos
  obtain ⟨η_t, _, _, hrough_one, hS_all⟩ := hLCD hac₀ hac₁
    (BoundedSpace.bounded_univ.subset (subset_univ _))
    (BoundedSpace.bounded_univ.subset (subset_univ _)) t ⟨ht.1.le, ht.2.le⟩
  have hrough : IsRoughIntermediate (4 * R) μ₀ μ₁ t η_t :=
    (isLambdaRoughIntermediate_one_iff (4 * R) μ₀ μ₁ t η_t).mp hrough_one
  set ν_η := ((η_t : ProbabilityMeasure V) : Measure V)
  set p_tail := ∑ y ∈ S_cutᶜ, (ν_η {y}).toReal
  have hp_tail_nn : 0 ≤ p_tail := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  -- 5. Bound `p_tail ≤ B_tail` via coupling infimum + pointwise quadratic bound (`L2143–2145`):
  have hp_tail_le : p_tail ≤ B_tail := by
    have hquad_prod : c_quad * ρ₁ ^ 2 * p_tail ≤
        (16 * t * (1 - t) * (1 + η) * η + 16 * η ^ 2) * ρ₁ ^ 2 := by
      refine le_of_forall_pos_lt_add fun ε_pos hε_pos ↦ ?_
      set ε' := ε_pos / 2
      have hε'_pos : 0 < ε' := half_pos hε_pos
      set U_rhs := (1 - t) * W + 4 * R
      have hU_nn : 0 ≤ U_rhs := by positivity
      set M_eps := Real.sqrt (U_rhs ^ 2 + ε')
      have hM_eps_gt : U_rhs < M_eps := by
        rw [← Real.sqrt_sq hU_nn]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      have hed_fin : TauCeti.wassersteinEDist 2 ν_η ν₁_m ≠ ∞ := by
        have h1 := TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod ν_η ν₁_m) 2
        have h2 : eLpNorm (fun z : V × V ↦ edist z.1 z.2) 2 (ν_η.prod ν₁_m) < ∞ := by
          rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
            measurable_edist.aemeasurable, lintegral_fintype]
          exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
            (ENNReal.sum_lt_top.mpr fun z _ ↦ ENNReal.mul_lt_top
              (ENNReal.rpow_lt_top_of_nonneg (by positivity) (edist_lt_top z.1 z.2).ne)
              (measure_lt_top _ _)).ne
        exact (h1.trans_lt h2).ne
      have hed_le_U : TauCeti.wassersteinEDist 2 ν_η ν₁_m ≤ ENNReal.ofReal U_rhs := by
        have hd_le : (TauCeti.wassersteinEDist 2 ν_η ν₁_m).toReal ≤ U_rhs := by
          have h2 := hrough.2
          rwa [TauCeti.WassersteinSpace.dist_def, hμ₁_coe] at h2
        rw [← ENNReal.ofReal_toReal hed_fin]
        exact ENNReal.ofReal_le_ofReal hd_le
      have hed_lt_M : TauCeti.wassersteinEDist 2 ν_η ν₁_m < ENNReal.ofReal M_eps :=
        hed_le_U.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hU_nn.trans_lt hM_eps_gt)).mpr hM_eps_gt)
      obtain ⟨q₂, hq₂, hq₂_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hed_lt_M
      have : IsProbabilityMeasure q₂ := hq₂.isProbabilityMeasure
      -- Sum of `q₂ {(y, z)}` over `z` and over `y`:
      have hq₂_row : ∀ y : V, (∑ z : V, (q₂ {(y, z)}).toReal) = (ν_η {y}).toReal := by
        intro y
        have hu : ({y} : Set V) ×ˢ (Set.univ : Set V) =
            ⋃ z ∈ (Finset.univ : Finset V), ({(y, z)} : Set (V × V)) := by
          ext ⟨a, b⟩; simp [eq_comm]
        have h1 : q₂ ({y} ×ˢ Set.univ) = ν_η {y} := by
          have hpre : (Prod.fst : V × V → V) ⁻¹' ({y} : Set V) = {y} ×ˢ Set.univ := by ext; simp
          rw [← hpre, ← Measure.fst_apply (measurableSet_singleton y), hq₂.fst_eq]
        rw [← h1, hu, measure_biUnion_finset
          (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr (fun h ↦ hab (Prod.mk.inj h).2))
          (fun a _ ↦ measurableSet_singleton _),
          ENNReal.toReal_sum fun z _ ↦ measure_ne_top q₂ _]
      have hq₂_col : ∀ z : V, (∑ y : V, (q₂ {(y, z)}).toReal) = (ν₁_m {z}).toReal := by
        intro z
        have hu : (Set.univ : Set V) ×ˢ ({z} : Set V) =
            ⋃ y ∈ (Finset.univ : Finset V), ({(y, z)} : Set (V × V)) := by
          ext ⟨a, b⟩; simp [eq_comm]
        have h1 : q₂ (Set.univ ×ˢ {z}) = ν₁_m {z} := by
          have hpre : (Prod.snd : V × V → V) ⁻¹' ({z} : Set V) = Set.univ ×ˢ {z} := by ext; simp
          rw [← hpre, ← Measure.snd_apply (measurableSet_singleton z), hq₂.snd_eq]
        rw [← h1, hu, measure_biUnion_finset
          (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr (fun h ↦ hab (Prod.mk.inj h).1))
          (fun a _ ↦ measurableSet_singleton _),
          ENNReal.toReal_sum fun y _ ↦ measure_ne_top q₂ _]
      have hq₂_zero_outside_S₁ : ∀ y z : V, z ∉ S₁ → (q₂ {(y, z)}).toReal = 0 := by
        intro y z hz
        have hcol := hq₂_col z
        rw [hν₁_apply_notMem hz, ENNReal.toReal_zero] at hcol
        exact le_antisymm
          ((Finset.single_le_sum (f := fun w : V ↦ (q₂ {(w, z)}).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y)).trans hcol.le)
          ENNReal.toReal_nonneg
      -- Bound `∑ p : V × V, (q₂ {p}).toReal * dist p.1 p.2 ^ 2 ≤ U_rhs ^ 2 + ε'`:
      have hq₂_cost : (∑ p : V × V, (q₂ {p}).toReal * dist p.1 p.2 ^ 2) ≤ U_rhs ^ 2 + ε' := by
        have hlt_sq := ENNReal.rpow_lt_rpow hq₂_lt (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        rw [TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) two_ne_zero ENNReal.ofNat_ne_top
          measurable_edist.aemeasurable] at hlt_sq
        simp only [ENNReal.toReal_ofNat, lintegral_fintype] at hlt_sq
        have hlhs_eq : (∑ p : V × V, edist p.1 p.2 ^ (2 : ℝ) * q₂ {p}) =
            ENNReal.ofReal (∑ p : V × V, (q₂ {p}).toReal * dist p.1 p.2 ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [edist_dist, ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg, mul_comm,
            ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top q₂ _)]
        have hrhs_eq : ENNReal.ofReal M_eps ^ (2 : ℝ) = ENNReal.ofReal (U_rhs ^ 2 + ε') := by
          rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
            Real.sq_sqrt (by positivity)]
        rw [hlhs_eq, hrhs_eq] at hlt_sq
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt_sq |>.le
      -- Marginal quadratic sums for `a = dist v_* p.1` and `w = dist v_* p.2`:
      have hsum_a : (∑ p : V × V, (q₂ {p}).toReal * dist v_star p.1 ^ 2) =
          dist μ₀ η_t ^ 2 := by
        rw [Fintype.sum_prod_type, dist_sq_diracWasserstein_eq_sum v_star η_t]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only
        rw [← Finset.sum_mul, hq₂_row y]
      have hsum_w : (∑ p : V × V, (q₂ {p}).toReal * dist v_star p.2 ^ 2) = W ^ 2 := by
        rw [Fintype.sum_prod_type_right, dist_sq_diracWasserstein_eq_sum v_star μ₁, hμ₁_coe]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        dsimp only
        rw [← Finset.sum_mul, hq₂_col z]
      -- Pointwise nonnegativity and `(S_cutᶜ ×ˢ S₁)` quadratic lower bound (`L2093`, `L2143`):
      let Q_pt : V × V → ℝ := fun p ↦
        (1 - t) * dist v_star p.1 ^ 2 + t * dist p.1 p.2 ^ 2 -
          t * (1 - t) * dist v_star p.2 ^ 2
      have hQ_nn : ∀ p : V × V, 0 ≤ Q_pt p := fun p ↦
        (hquad_scalar hη_nn hδ_sub_pos htδ_sub_pos rfl dist_nonneg dist_nonneg dist_nonneg
          (dist_triangle v_star p.1 p.2)).1
      have hQ_cut : ∀ y ∈ S_cutᶜ, ∀ z ∈ S₁, c_quad * ρ₁ ^ 2 ≤ Q_pt (y, z) := by
        intro y hy_compl z hz_S₁
        have hy_ge : (t + δ) * ρ₁ ≤ dist x₀ y.1 :=
          not_lt.mp (by simpa [S_cut] using hy_compl)
        have hz_le : dist x₀ z.1 ≤ ρ₁ := (Finset.mem_filter.mp hz_S₁).2
        have ha_ge : (t + δ - η) * ρ₁ ≤ dist v_star y := by
          have htri : dist x₀ y.1 ≤ dist x₀ v_star.1 + dist v_star.1 y.1 :=
            dist_triangle x₀ v_star.1 y.1
          rw [dist_comm x₀ v_star.1] at htri
          have hsub : dist x₀ y.1 - dist v_star.1 x₀ ≤ dist v_star.1 y.1 :=
            sub_le_iff_le_add'.mpr htri
          calc (t + δ - η) * ρ₁
              = (t + δ) * ρ₁ - η * ρ₁ := by ring
            _ = (t + δ) * ρ₁ - R := by rw [← hR_eq]
            _ ≤ dist x₀ y.1 - dist v_star.1 x₀ := sub_le_sub hy_ge hdist_vstar
            _ ≤ dist v_star y := hsub
        have hw_le : dist v_star z ≤ (1 + η) * ρ₁ := by
          calc dist v_star z
              ≤ dist v_star.1 x₀ + dist x₀ z.1 := dist_triangle v_star.1 x₀ z.1
            _ ≤ R + ρ₁ := add_le_add hdist_vstar hz_le
            _ = (1 + η) * ρ₁ := by rw [hR_eq]; ring
        exact (hquad_scalar hη_nn hδ_sub_pos htδ_sub_pos rfl dist_nonneg dist_nonneg dist_nonneg
          (dist_triangle v_star y z)).2 ha_ge hw_le
      -- Integrate `Q_pt` over `S_cutᶜ ×ˢ S₁ ⊆ Finset.univ`:
      have htail_mass_eq : (∑ p ∈ S_cutᶜ ×ˢ S₁, (q₂ {p}).toReal) = p_tail := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← hq₂_row y]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ S₁)]
        intro z _ hz
        exact hq₂_zero_outside_S₁ y z hz
      have hlhs_Q : c_quad * ρ₁ ^ 2 * p_tail ≤ ∑ p : V × V, (q₂ {p}).toReal * Q_pt p := by
        calc c_quad * ρ₁ ^ 2 * p_tail
            = ∑ p ∈ S_cutᶜ ×ˢ S₁, (q₂ {p}).toReal * (c_quad * ρ₁ ^ 2) := by
              rw [← Finset.sum_mul, htail_mass_eq, mul_comm]
          _ ≤ ∑ p ∈ S_cutᶜ ×ˢ S₁, (q₂ {p}).toReal * Q_pt p := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              obtain ⟨hy, hz⟩ := Finset.mem_product.mp hp
              exact mul_le_mul_of_nonneg_left (hQ_cut p.1 hy p.2 hz) ENNReal.toReal_nonneg
          _ ≤ ∑ p : V × V, (q₂ {p}).toReal * Q_pt p :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun p _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hQ_nn p)
      have hrhs_Q : (∑ p : V × V, (q₂ {p}).toReal * Q_pt p) ≤
          (16 * t * (1 - t) * (1 + η) * η + 16 * η ^ 2) * ρ₁ ^ 2 + t * ε' := by
        have hlin : (∑ p : V × V, (q₂ {p}).toReal * Q_pt p) =
            (1 - t) * (∑ p : V × V, (q₂ {p}).toReal * dist v_star p.1 ^ 2) +
              t * (∑ p : V × V, (q₂ {p}).toReal * dist p.1 p.2 ^ 2) -
              t * (1 - t) * (∑ p : V × V, (q₂ {p}).toReal * dist v_star p.2 ^ 2) := by
          simp only [Q_pt, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
        rw [hlin, hsum_a, hsum_w]
        exact hrhs_scalar hη_nn hR_eq hW_le (pow_le_pow_left₀ dist_nonneg hrough.1 2) hq₂_cost
      have hteps_lt : t * ε' < ε_pos := by
        calc t * ε' < 1 * ε' := mul_lt_mul_of_pos_right ht.2 hε'_pos
          _ = ε_pos / 2 := one_mul _
          _ < ε_pos := half_lt_self hε_pos
      exact hlhs_Q.trans_lt (hrhs_Q.trans_lt (add_lt_add_of_le_of_lt le_rfl hteps_lt))
    exact hdiv_scalar hc_quad_pos rfl hquad_prod
  -- 6. Split Rényi sum of `η_t` across `S_cut` and `S_cutᶜ` and contradict `hS_all N' hNN'`:
  obtain ⟨_, _, hRη, _⟩ := finite_discrete_entropies M_V.reference ν_η hm_pos
  have hexp_pos : 0 < 1 - N'⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'1)
  have hSη_sum_le :
      (∑ y : V, (M_V.reference {y}).toReal *
          ((ν_η {y}).toReal / (M_V.reference {y}).toReal) ^ (1 - N'⁻¹)) ≤
        t * m_S1 ^ (N'⁻¹) := by
    have hsplit : (∑ y : V, (M_V.reference {y}).toReal *
        ((ν_η {y}).toReal / (M_V.reference {y}).toReal) ^ (1 - N'⁻¹)) =
        (∑ y ∈ S_cut, (M_V.reference {y}).toReal *
          ((ν_η {y}).toReal / (M_V.reference {y}).toReal) ^ (1 - N'⁻¹)) +
        (∑ y ∈ S_cutᶜ, (M_V.reference {y}).toReal *
          ((ν_η {y}).toReal / (M_V.reference {y}).toReal) ^ (1 - N'⁻¹)) :=
      (Finset.sum_add_sum_compl S_cut _).symm
    have hj_cut := weighted_finset_rpow_sum_le M_V.reference ν_η hm_pos hN'1 S_cut
    have hj_tail := weighted_finset_rpow_sum_le M_V.reference ν_η hm_pos hN'1 S_cutᶜ
    have hprob_sum : ∀ {μ : Measure V} [IsProbabilityMeasure μ] (T : Finset V),
        ∑ y ∈ T, (μ {y}).toReal ≤ 1 := by
      intro μ _ T
      have hle_univ : (∑ y ∈ T, (μ {y}).toReal) ≤ ∑ y : V, (μ {y}).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          fun _ _ _ ↦ ENNReal.toReal_nonneg
      have huniv : ∑ y : V, (μ {y}).toReal = 1 := by
        have hu : (Set.univ : Set V) = ⋃ y ∈ (Finset.univ : Finset V), ({y} : Set V) := by
          ext; simp
        have h1 : (∑ y : V, μ {y}) = 1 := by
          rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
            (fun a _ ↦ measurableSet_singleton a), ← hu, measure_univ]
        rw [← ENNReal.toReal_sum fun y _ ↦ measure_ne_top μ {y}, h1, ENNReal.toReal_one]
      exact hle_univ.trans_eq huniv
    have hcut_term : (∑ y ∈ S_cut, (M_V.reference {y}).toReal) ^ (N'⁻¹) *
        (∑ y ∈ S_cut, (ν_η {y}).toReal) ^ (1 - N'⁻¹) ≤ m_cut_ub ^ (N'⁻¹) := by
      have h1 : (∑ y ∈ S_cut, (ν_η {y}).toReal) ^ (1 - N'⁻¹) ≤ 1 :=
        Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          (hprob_sum S_cut) hexp_pos.le
      have h2 : m_cut ^ (N'⁻¹) ≤ m_cut_ub ^ (N'⁻¹) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          hm_cut_le (inv_nonneg.mpr hN'_pos.le)
      calc m_cut ^ (N'⁻¹) * (∑ y ∈ S_cut, (ν_η {y}).toReal) ^ (1 - N'⁻¹)
          ≤ m_cut ^ (N'⁻¹) * 1 := mul_le_mul_of_nonneg_left h1
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) _)
        _ = m_cut ^ (N'⁻¹) := mul_one _
        _ ≤ m_cut_ub ^ (N'⁻¹) := h2
    have htail_term : (∑ y ∈ S_cutᶜ, (M_V.reference {y}).toReal) ^ (N'⁻¹) *
        p_tail ^ (1 - N'⁻¹) ≤ B_tail ^ (1 - N'⁻¹) := by
      have h1 : (∑ y ∈ S_cutᶜ, (M_V.reference {y}).toReal) ^ (N'⁻¹) ≤ 1 :=
        Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          (hprob_sum S_cutᶜ) (inv_nonneg.mpr hN'_pos.le)
      have h2 : p_tail ^ (1 - N'⁻¹) ≤ B_tail ^ (1 - N'⁻¹) :=
        Real.rpow_le_rpow hp_tail_nn hp_tail_le hexp_pos.le
      calc (∑ y ∈ S_cutᶜ, (M_V.reference {y}).toReal) ^ (N'⁻¹) * p_tail ^ (1 - N'⁻¹)
          ≤ 1 * B_tail ^ (1 - N'⁻¹) := mul_le_mul h1 h2
            (Real.rpow_nonneg hp_tail_nn _) zero_le_one
        _ = B_tail ^ (1 - N'⁻¹) := one_mul _
    have hm_S1_mono : t * m_S1_lb ^ (N'⁻¹) ≤ t * m_S1 ^ (N'⁻¹) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hm_S1_pos.le hm_S1_ge (inv_nonneg.mpr hN'_pos.le)) ht.1.le
    rw [hsplit]
    exact (add_le_add (hj_cut.trans hcut_term) (hj_tail.trans htail_term)).trans
      (hent_ineq.trans hm_S1_mono)
  -- 7. Evaluate endpoint Rényi entropies `S_{N'}(μ₀ | m_V)` and `S_{N'}(μ₁ | m_V)`:
  have hm_vstar_pos : 0 < (M_V.reference {v_star}).toReal :=
    ENNReal.toReal_pos (hm_pos v_star).ne' (measure_ne_top M_V.reference _)
  have hS₀_eq : TauCeti.renyiEntropy N' M_V.reference ν₀_m =
      -((ENNReal.ofReal ((M_V.reference {v_star}).toReal ^ (N'⁻¹)) : ℝ≥0∞) : EReal) := by
    rw [hR₀ hN'_pos, finite_discrete_renyi_sum_eq_one_sub_inv _ _ hm_pos hN'1]
    congr 2
    rw [Finset.sum_eq_single v_star]
    · have hv0 : ν₀_m {v_star} = 1 := by simp [ν₀_m, μ₀]
      have h1_exp_ne : 1 + -(1 - N'⁻¹) ≠ 0 := by
        rw [show 1 + -(1 - N'⁻¹) = N'⁻¹ by ring]
        exact inv_ne_zero hN'_pos.ne'
      rw [hv0, ENNReal.toReal_one, one_div, Real.inv_rpow hm_vstar_pos.le,
        ← Real.rpow_neg hm_vstar_pos.le,
        ← Real.rpow_one_add' hm_vstar_pos.le h1_exp_ne]
      ring_nf
    · intro y _ hyv
      have hy0 : (ν₀_m {y}).toReal = 0 := by
        simp [ν₀_m, μ₀, Measure.dirac_apply' _ (measurableSet_singleton _), hyv.symm]
      rw [hy0, zero_div, Real.zero_rpow hexp_pos.ne', mul_zero]
    · intro hv; exact (hv (Finset.mem_univ v_star)).elim
  have hS₁_eq : TauCeti.renyiEntropy N' M_V.reference ((μ₁ : ProbabilityMeasure V) : Measure V) =
      -((ENNReal.ofReal (m_S1 ^ (N'⁻¹)) : ℝ≥0∞) : EReal) := by
    rw [hR₁ hN'_pos, finite_discrete_renyi_sum_eq_one_sub_inv _ _ hm_pos hN'1, hμ₁_coe]
    congr 2
    have hsplit : (∑ y : V, (M_V.reference {y}).toReal *
        ((ν₁_m {y}).toReal / (M_V.reference {y}).toReal) ^ (1 - N'⁻¹)) =
        ∑ y ∈ S₁, (M_V.reference {y}).toReal *
          ((ν₁_m {y}).toReal / (M_V.reference {y}).toReal) ^ (1 - N'⁻¹) := by
      rw [← Finset.sum_subset (Finset.subset_univ S₁)]
      intro y _ hy
      rw [hν₁_apply_notMem hy, ENNReal.toReal_zero, zero_div, Real.zero_rpow hexp_pos.ne', mul_zero]
    rw [hsplit]
    have heach : ∀ y ∈ S₁, (M_V.reference {y}).toReal *
        ((ν₁_m {y}).toReal / (M_V.reference {y}).toReal) ^ (1 - N'⁻¹) =
        (M_V.reference {y}).toReal * (m_S1 ^ (1 - N'⁻¹))⁻¹ := by
      intro y hy
      have hmy_pos : 0 < (M_V.reference {y}).toReal :=
        ENNReal.toReal_pos (hm_pos y).ne' (measure_ne_top M_V.reference _)
      rw [hν₁_apply_mem hy, ENNReal.toReal_ofReal (div_nonneg hmy_pos.le hm_S1_pos'.le),
        div_right_comm, div_self hmy_pos.ne', one_div, Real.inv_rpow hm_S1_pos'.le]
    have h1_exp_ne : 1 + -(1 - N'⁻¹) ≠ 0 := by
      rw [show 1 + -(1 - N'⁻¹) = N'⁻¹ by ring]
      exact inv_ne_zero hN'_pos.ne'
    rw [Finset.sum_congr rfl heach, ← Finset.sum_mul, ← Real.rpow_neg hm_S1_pos'.le]
    congr 1
    change m_S1 * m_S1 ^ (-(1 - N'⁻¹)) = m_S1 ^ (N'⁻¹)
    rw [← Real.rpow_one_add' hm_S1_pos'.le h1_exp_ne]
    ring_nf
  have hSN' := hS_all N' hNN'
  rw [hRη hN'_pos, finite_discrete_renyi_sum_eq_one_sub_inv _ _ hm_pos hN'1,
    hS₀_eq, hS₁_eq,
    ← EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul h1t_pos.le ht.1.le,
    EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at hSN'
  rw [← ENNReal.ofReal_mul h1t_pos.le, ← ENNReal.ofReal_mul ht.1.le,
    ← ENNReal.ofReal_add
      (mul_nonneg h1t_pos.le (Real.rpow_nonneg hm_vstar_pos.le _))
      (mul_nonneg ht.1.le (Real.rpow_nonneg hm_S1_pos'.le _)),
    ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _))] at hSN'
  have hstrict_pos : 0 < (1 - t) * (M_V.reference {v_star}).toReal ^ (N'⁻¹) :=
    mul_pos h1t_pos (Real.rpow_pos_of_pos hm_vstar_pos _)
  exact not_lt_of_ge (hSN'.trans hSη_sum_le) (lt_add_of_pos_left _ hstrict_pos)

/-! ### 2. Part (1): General Intermediate-Scale Dimension-Optimality Criterion (`L2051–2112`) -/

/-- **Proposition `prop_dimension_optimality_nets` (`prop:dimension-optimality-nets(1)`,
`AlexandrovSpectralPolytopes-2026.tex` L2051–2112)**:
fix $d \ge 3$ and $N \in [1, d - 1)$, and set $N' := \frac{1}{2}(N + d - 1) \in (1, d - 1)$.
There exist $\vartheta_*(d, N) \in (0, 1)$ and, for every $\vartheta \in (0, \vartheta_*(d, N))$, a
constant $\eta_*(d, N, \vartheta) > 0$ such that for every convex $d$-polytope
$P \subset \mathbb{R}^d$ admitting $x_0 \in \partial P$, $\rho_1 > 0$, and $c_0 > 0$ with
`HasIntermediateEuclideanBallGrowth P x₀ ρ₁ c₀ ϑ` and
$$R_{\partial P}(P) / \rho_1 \le
  \eta_*(d, N, \vartheta)\,\min\bigl\{1,\,(c_0\,\rho_1^{d - 1})^{1 / (N' - 1)}\bigr\},$$
the boundary-vertex space `(boundaryVertexMMS P hd1)` fails weak
$4 R_{\partial P}(P)\text{-}\mathsf{CD}(0, N)$. -/
theorem prop_dimension_optimality_nets {d : ℕ} (hd : 3 ≤ d) {N : ℝ}
    (hN_ge1 : 1 ≤ N) (hN_lt : N < (d : ℝ) - 1) :
    let hd1 : 1 ≤ d := by omega
    let N' := (N + (d : ℝ) - 1) / 2
    ∃ (ϑ_star : ℝ) (η_star : ℝ → ℝ),
      ϑ_star ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ ϑ ∈ Set.Ioo (0 : ℝ) ϑ_star, 0 < η_star ϑ) ∧
      ∀ ϑ ∈ Set.Ioo (0 : ℝ) ϑ_star,
        ∀ (P : ConvexPolytope d) (x₀ : BoundaryPoint P) {ρ₁ c₀ : ℝ},
          0 < ρ₁ → 0 < c₀ →
          HasIntermediateEuclideanBallGrowth P x₀ ρ₁ c₀ ϑ →
          boundaryVoronoiRadius P hd1 / ρ₁ ≤
            η_star ϑ * min 1 ((c₀ * ρ₁ ^ (d - 1)) ^ (1 / (N' - 1))) →
          ¬ RoughCD (boundaryVertexMMS P hd1) (4 * boundaryVoronoiRadius P hd1) 0 N := by
  have hd1 : 1 ≤ d := by omega
  set N' := (N + (d : ℝ) - 1) / 2
  have hN'_gt1 : 1 < N' := by dsimp only [N']; linarith
  have hN'_lt_d1 : N' < (d : ℝ) - 1 := by dsimp only [N']; linarith
  have hNN' : N ≤ N' := by dsimp only [N']; linarith
  have hN'_pos : 0 < N' := zero_lt_one.trans hN'_gt1
  set α_exp := ((d : ℝ) - 1) / N'
  have hα_gt1 : 1 < α_exp := (one_lt_div hN'_pos).mpr hN'_lt_d1
  have hα_nn : 0 ≤ α_exp := zero_le_one.trans hα_gt1.le
  -- Step 1: Pick opaque `δ ∈ (0, 1 / 8)` with `0 < f_δ δ` (preventing `Metric.continuousAt_iff`
  -- let-expansion during arithmetic):
  let f_δ : ℝ → ℝ := fun δ ↦ (1 / 2 : ℝ) * (1 - δ) ^ α_exp - (1 / 2 + 2 * δ) ^ α_exp
  obtain ⟨δ, hδ_pos, hδ_lt_eighth, hf_δ_pos⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧ 0 < f_δ δ := by
    have hf_δ_cont : ContinuousAt f_δ 0 := by
      have hc1 : Continuous (fun δ : ℝ ↦ (1 - δ) ^ α_exp) :=
        (Real.continuous_rpow_const hα_nn).comp (continuous_const.sub continuous_id)
      have hc2 : Continuous (fun δ : ℝ ↦ (1 / 2 + 2 * δ) ^ α_exp) :=
        (Real.continuous_rpow_const hα_nn).comp
          (continuous_const.add (continuous_const.mul continuous_id))
      exact ((continuous_const.mul hc1).sub hc2).continuousAt
    have hf_δ_0 : 0 < f_δ 0 := by
      dsimp only [f_δ]
      simp only [sub_zero, mul_zero, add_zero, Real.one_rpow, mul_one]
      have hlt : (1 / 2 : ℝ) ^ α_exp < (1 / 2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hα_gt1
      rw [Real.rpow_one] at hlt
      linarith
    obtain ⟨r_δ, hr_δ_pos, hr_δ_ball⟩ :=
      Metric.continuousAt_iff.mp hf_δ_cont (f_δ 0 / 2) (half_pos hf_δ_0)
    let δ₀ := min (1 / 16 : ℝ) (r_δ / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (half_pos hr_δ_pos)
    refine ⟨δ₀, hδ₀_pos, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have hdist : dist δ₀ 0 < r_δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hr_δ_pos)
    have hb := hr_δ_ball hdist
    rw [Real.dist_eq] at hb
    linarith [(abs_lt.mp hb).1]
  -- Step 2: Pick opaque `ϑ_star ∈ (0, 1)` so `γ_fn ϑ > 0` on `(0, ϑ_star)` (`L2074–2077`)
  let γ_fn : ℝ → ℝ := fun ϑ ↦
    (1 / 2 : ℝ) * (1 - ϑ) ^ (N'⁻¹) * (1 - δ) ^ α_exp -
      (1 + ϑ) ^ (N'⁻¹) * (1 / 2 + 2 * δ) ^ α_exp
  obtain ⟨ϑ_star, hϑ_star_mem, hγ_pos⟩ :
      ∃ ϑ_star : ℝ, ϑ_star ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ ϑ ∈ Set.Ioo (0 : ℝ) ϑ_star, 0 < γ_fn ϑ := by
    have hγ_cont : ContinuousAt γ_fn 0 := by
      have hinv_nn : 0 ≤ N'⁻¹ := inv_nonneg.mpr hN'_pos.le
      have hc1 : Continuous (fun ϑ : ℝ ↦ (1 - ϑ) ^ (N'⁻¹)) :=
        (Real.continuous_rpow_const hinv_nn).comp (continuous_const.sub continuous_id)
      have hc2 : Continuous (fun ϑ : ℝ ↦ (1 + ϑ) ^ (N'⁻¹)) :=
        (Real.continuous_rpow_const hinv_nn).comp (continuous_const.add continuous_id)
      exact (((continuous_const.mul hc1).mul continuous_const).sub
        (hc2.mul continuous_const)).continuousAt
    have hγ_0 : 0 < γ_fn 0 := by
      dsimp only [γ_fn]
      simp only [sub_zero, add_zero, Real.one_rpow, mul_one, one_mul]
      exact hf_δ_pos
    obtain ⟨r_ϑ, hr_ϑ_pos, hr_ϑ_ball⟩ :=
      Metric.continuousAt_iff.mp hγ_cont (γ_fn 0 / 2) (half_pos hγ_0)
    let ϑ₀ := min (1 / 2 : ℝ) (r_ϑ / 2)
    refine ⟨ϑ₀, ⟨lt_min (by norm_num) (half_pos hr_ϑ_pos),
      (min_le_left _ _).trans_lt (by norm_num)⟩, fun ϑ hϑ ↦ ?_⟩
    have hdist : dist ϑ 0 < r_ϑ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hϑ.1]
      exact hϑ.2.trans ((min_le_right _ _).trans_lt (half_lt_self hr_ϑ_pos))
    have hb := hr_ϑ_ball hdist
    rw [Real.dist_eq] at hb
    linarith [(abs_lt.mp hb).1]
  -- Step 3: Define `η_*(ϑ) := min (δ / 8) ((δ ^ 2 / 256) * γ_fn ϑ ^ (N' / (N' - 1)))` (`L2112`)
  let η_star : ℝ → ℝ := fun ϑ ↦
    min (δ / 8) ((δ ^ 2 / 256) * max (γ_fn ϑ) 0 ^ (N' / (N' - 1)))
  refine ⟨ϑ_star, η_star, hϑ_star_mem, ?_, ?_⟩
  · intro ϑ hϑ
    dsimp only [η_star]
    rw [max_eq_left (hγ_pos ϑ hϑ).le]
    exact lt_min (by positivity)
      (mul_pos (by positivity) (Real.rpow_pos_of_pos (hγ_pos ϑ hϑ) _))
  · intro ϑ hϑ P x₀ ρ₁ c₀ hρ₁ hc₀ hgrowth hη_le
    set η := boundaryVoronoiRadius P hd1 / ρ₁
    have hη_nn : 0 ≤ η := div_nonneg (boundaryVoronoiRadius_nonneg P hd1) hρ₁.le
    have hγ₀_pos : 0 < γ_fn ϑ := hγ_pos ϑ hϑ
    have hη_star_eq : η_star ϑ =
        min (δ / 8) ((δ ^ 2 / 256) * γ_fn ϑ ^ (N' / (N' - 1))) := by
      dsimp only [η_star]; rw [max_eq_left hγ₀_pos.le]
    have hmin_le1 : min (1 : ℝ) ((c₀ * ρ₁ ^ (d - 1)) ^ (1 / (N' - 1))) ≤ 1 := min_le_left _ _
    have hmin_pos : 0 < min (1 : ℝ) ((c₀ * ρ₁ ^ (d - 1)) ^ (1 / (N' - 1))) :=
      lt_min zero_lt_one (Real.rpow_pos_of_pos (mul_pos hc₀ (pow_pos hρ₁ _)) _)
    have hη_star_pos : 0 < η_star ϑ := by
      rw [hη_star_eq]
      exact lt_min (by positivity) (mul_pos (by positivity) (Real.rpow_pos_of_pos hγ₀_pos _))
    have hη_le_star : η ≤ η_star ϑ :=
      hη_le.trans (mul_le_of_le_one_right hη_star_pos.le hmin_le1)
    have hη_le_δ8 : η ≤ δ / 8 := hη_le_star.trans (by rw [hη_star_eq]; exact min_le_left _ _)
    have h1t_η : (1 + (1 / 2 : ℝ)) * η < δ := by linarith
    have hη_lt1 : η < 1 := by linarith
    have hϑ_lt1 : ϑ < 1 := hϑ.2.trans hϑ_star_mem.2
    -- Apply `HasIntermediateEuclideanBallGrowth` at `(1 - η) * ρ₁` and `(1/2 + δ + η) * ρ₁`:
    have hr₁_mem : (1 - η) * ρ₁ ∈ Set.Icc (ρ₁ / 4) (2 * ρ₁) :=
      ⟨by nlinarith, by nlinarith⟩
    have hr₂_mem : ((1 / 2 : ℝ) + δ + η) * ρ₁ ∈ Set.Icc (ρ₁ / 4) (2 * ρ₁) :=
      ⟨by nlinarith, by nlinarith⟩
    have h1δ_le : 1 - δ ≤ 1 - η := by linarith
    set m_S1_lb := (1 - ϑ) * c₀ * ((1 - δ) * ρ₁) ^ (d - 1)
    set m_cut_ub := (1 + ϑ) * c₀ * ((1 / 2 + 2 * δ) * ρ₁) ^ (d - 1)
    have hm_S1_pos : 0 < m_S1_lb := by
      dsimp only [m_S1_lb]
      have : 0 < 1 - ϑ := by linarith
      have : 0 < 1 - δ := by linarith
      positivity
    have hm_cut_pos : 0 < m_cut_ub := by
      dsimp only [m_cut_ub]
      have : 0 < 1 + ϑ := by linarith [hϑ.1]
      positivity
    have hball_S1 : m_S1_lb ≤ (boundaryMeasure P (Metric.ball x₀ ((1 - η) * ρ₁))).toReal := by
      have h1 := (hgrowth ((1 - η) * ρ₁) hr₁_mem).1
      have hpow : ((1 - δ) * ρ₁) ^ (d - 1) ≤ ((1 - η) * ρ₁) ^ (d - 1) :=
        pow_le_pow_left₀ (by nlinarith) (mul_le_mul_of_nonneg_right h1δ_le hρ₁.le) _
      have hfac : 0 ≤ (1 - ϑ) * c₀ := mul_nonneg (by linarith) hc₀.le
      exact (mul_le_mul_of_nonneg_left hpow hfac).trans h1
    have hball_cut :
        (boundaryMeasure P (Metric.ball x₀ (((1 / 2 : ℝ) + δ + η) * ρ₁))).toReal ≤ m_cut_ub := by
      have h2 := (hgrowth (((1 / 2 : ℝ) + δ + η) * ρ₁) hr₂_mem).2
      have hpow : (((1 / 2 : ℝ) + δ + η) * ρ₁) ^ (d - 1) ≤ ((1 / 2 + 2 * δ) * ρ₁) ^ (d - 1) :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hρ₁.le) _
      have hfac : 0 ≤ (1 + ϑ) * c₀ := mul_nonneg (by linarith [hϑ.1]) hc₀.le
      exact h2.trans (mul_le_mul_of_nonneg_left hpow hfac)
    -- Verify `m_cut_ub ^ (1/N') + B_tail ^ (1 - 1/N') ≤ (1/2) * m_S1_lb ^ (1/N')` first:
    have hent_ok :
        let c_quad := min ((δ - (1 + (1 / 2 : ℝ)) * η) ^ 2)
          ((1 - (1 / 2 : ℝ)) ^ 2 * ((1 / 2 : ℝ) + δ - η) ^ 2)
        let B_tail :=
          (16 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (1 + η) * η + 16 * η ^ 2) / c_quad
        m_cut_ub ^ (N'⁻¹) + B_tail ^ (1 - N'⁻¹) ≤ (1 / 2 : ℝ) * m_S1_lb ^ (N'⁻¹) := by
      dsimp only
      set c_quad := min ((δ - (1 + (1 / 2 : ℝ)) * η) ^ 2)
        ((1 - (1 / 2 : ℝ)) ^ 2 * ((1 / 2 : ℝ) + δ - η) ^ 2)
      set B_tail :=
        (16 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (1 + η) * η + 16 * η ^ 2) / c_quad
      have hc_quad_ge : δ ^ 2 / 4 ≤ c_quad := by
        refine le_min ?_ ?_
        · have h1 : δ / 2 ≤ δ - (1 + (1 / 2 : ℝ)) * η := by linarith
          have hsq := pow_le_pow_left₀ (by positivity) h1 2
          linarith
        · have h1 : δ ≤ (1 / 2 : ℝ) + δ - η := by linarith
          have hsq := pow_le_pow_left₀ hδ_pos.le h1 2
          linarith
      have hB_le : B_tail ≤ 128 * η / δ ^ 2 := by
        have hη_lt1' : η ≤ 1 := by linarith [hη_le_δ8, hδ_lt_eighth]
        have hη_sq_le : η ^ 2 ≤ η := by
          have := mul_le_mul_of_nonneg_left hη_lt1' hη_nn
          rwa [← sq, mul_one] at this
        have hnum : 16 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (1 + η) * η + 16 * η ^ 2 ≤
            24 * η := by linarith
        have hc_pos : 0 < δ ^ 2 / 4 := by positivity
        calc B_tail
            ≤ (24 * η) / c_quad :=
              div_le_div_of_nonneg_right hnum (hc_pos.trans_le hc_quad_ge).le
          _ ≤ (24 * η) / (δ ^ 2 / 4) :=
              div_le_div_of_nonneg_left (by positivity) hc_pos hc_quad_ge
          _ = 96 * η / δ ^ 2 := by ring
          _ ≤ 128 * η / δ ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg δ)
      set K_vol := c₀ * ρ₁ ^ (d - 1)
      have hK_pos : 0 < K_vol := mul_pos hc₀ (pow_pos hρ₁ _)
      have h128_le : 128 * η / δ ^ 2 ≤
          (1 / 2 : ℝ) * (γ_fn ϑ * K_vol ^ (N'⁻¹)) ^ (N' / (N' - 1)) := by
        have hη_bound : η ≤ (δ ^ 2 / 256) * γ_fn ϑ ^ (N' / (N' - 1)) *
            K_vol ^ (1 / (N' - 1)) := by
          have h1 : η_star ϑ ≤ (δ ^ 2 / 256) * γ_fn ϑ ^ (N' / (N' - 1)) := by
            rw [hη_star_eq]; exact min_le_right _ _
          have h2 : min (1 : ℝ) (K_vol ^ (1 / (N' - 1))) ≤ K_vol ^ (1 / (N' - 1)) :=
            min_le_right _ _
          exact hη_le.trans (mul_le_mul h1 h2 hmin_pos.le (by positivity))
        have hK_exp : (K_vol ^ (N'⁻¹)) ^ (N' / (N' - 1)) = K_vol ^ (1 / (N' - 1)) := by
          rw [← Real.rpow_mul hK_pos.le]
          congr 1
          have hsub_ne : N' - 1 ≠ 0 := (sub_pos.mpr hN'_gt1).ne'
          field_simp [hN'_pos.ne', hsub_ne]
        rw [Real.mul_rpow hγ₀_pos.le (Real.rpow_nonneg hK_pos.le _), hK_exp]
        rw [div_le_iff₀ (sq_pos_of_pos hδ_pos)]
        linarith
      have hexp_eq : (N' / (N' - 1)) * (1 - N'⁻¹) = 1 := by
        have hsub_ne : N' - 1 ≠ 0 := (sub_pos.mpr hN'_gt1).ne'
        field_simp [hN'_pos.ne', hsub_ne]
      have hexp_pos : 0 < 1 - N'⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'_gt1)
      have hB_rpow : B_tail ^ (1 - N'⁻¹) ≤ γ_fn ϑ * K_vol ^ (N'⁻¹) := by
        have hB_nn : 0 ≤ B_tail :=
          div_nonneg (by positivity) (by linarith [hc_quad_ge, sq_pos_of_pos hδ_pos])
        calc B_tail ^ (1 - N'⁻¹)
            ≤ (128 * η / δ ^ 2) ^ (1 - N'⁻¹) := Real.rpow_le_rpow hB_nn hB_le hexp_pos.le
          _ ≤ ((1 / 2 : ℝ) * (γ_fn ϑ * K_vol ^ (N'⁻¹)) ^ (N' / (N' - 1))) ^ (1 - N'⁻¹) :=
              Real.rpow_le_rpow (by positivity) h128_le hexp_pos.le
          _ = (1 / 2 : ℝ) ^ (1 - N'⁻¹) *
                ((γ_fn ϑ * K_vol ^ (N'⁻¹)) ^ (N' / (N' - 1))) ^ (1 - N'⁻¹) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (1 / 2 : ℝ) ^ (1 - N'⁻¹) * (γ_fn ϑ * K_vol ^ (N'⁻¹)) := by
              rw [← Real.rpow_mul (by positivity), hexp_eq, Real.rpow_one]
          _ ≤ 1 * (γ_fn ϑ * K_vol ^ (N'⁻¹)) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_one (by norm_num) (by norm_num) hexp_pos.le)
                (by positivity)
          _ = γ_fn ϑ * K_vol ^ (N'⁻¹) := one_mul _
      have hcast_d : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd1, Nat.cast_one]
      have hpow_α : ∀ {s : ℝ}, 0 < s → (s ^ (d - 1)) ^ (N'⁻¹) = s ^ α_exp := fun {s} hs ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, hcast_d]
        dsimp only [α_exp]; ring_nf
      have h1ϑ_pos : 0 < 1 + ϑ := by linarith [hϑ.1]
      have h1ϑ_pos' : 0 < 1 - ϑ := sub_pos.mpr hϑ_lt1
      have hhalf_2δ_pos : 0 < (1 / 2 : ℝ) + 2 * δ := by linarith [hδ_pos]
      have h1_sub_δ_pos : 0 < 1 - δ := by linarith [hδ_lt_eighth]
      have hm_cut_rpow : m_cut_ub ^ (N'⁻¹) =
          (1 + ϑ) ^ (N'⁻¹) * (1 / 2 + 2 * δ) ^ α_exp * K_vol ^ (N'⁻¹) := by
        have hm_eq : m_cut_ub = (1 + ϑ) * (1 / 2 + 2 * δ) ^ (d - 1) * K_vol := by
          dsimp only [m_cut_ub, K_vol]; rw [mul_pow]; ring
        rw [hm_eq, Real.mul_rpow (mul_pos h1ϑ_pos (pow_pos hhalf_2δ_pos _)).le hK_pos.le,
          Real.mul_rpow h1ϑ_pos.le (pow_pos hhalf_2δ_pos _).le, hpow_α hhalf_2δ_pos]
      have hm_S1_rpow : (1 / 2 : ℝ) * m_S1_lb ^ (N'⁻¹) =
          (1 / 2 : ℝ) * (1 - ϑ) ^ (N'⁻¹) * (1 - δ) ^ α_exp * K_vol ^ (N'⁻¹) := by
        have hm_eq : m_S1_lb = (1 - ϑ) * (1 - δ) ^ (d - 1) * K_vol := by
          dsimp only [m_S1_lb, K_vol]; rw [mul_pow]; ring
        rw [hm_eq, Real.mul_rpow (mul_pos h1ϑ_pos' (pow_pos h1_sub_δ_pos _)).le hK_pos.le,
          Real.mul_rpow h1ϑ_pos'.le (pow_pos h1_sub_δ_pos _).le, hpow_α h1_sub_δ_pos]
        ring
      rw [hm_cut_rpow, hm_S1_rpow]
      have hsum_eq : (1 + ϑ) ^ (N'⁻¹) * (1 / 2 + 2 * δ) ^ α_exp * K_vol ^ (N'⁻¹) +
          γ_fn ϑ * K_vol ^ (N'⁻¹) =
          (1 / 2 : ℝ) * (1 - ϑ) ^ (N'⁻¹) * (1 - δ) ^ α_exp * K_vol ^ (N'⁻¹) := by
        dsimp only [γ_fn]; ring
      linarith [hB_rpow]
    exact not_roughCD_of_vertex_cut_test P hd x₀ hρ₁ ⟨by norm_num, by norm_num⟩ hδ_pos
      hN_ge1 hNN' hN'_gt1 h1t_η hη_lt1 hm_S1_pos hm_cut_pos.le hball_S1 hball_cut hent_ok

/-! ### 3. Part (2): Spherical Cap Sandwich & $\varepsilon_n$-Net Instantiation (`L2114–2123`) -/

/-- Tangent-plane projection comparability for geodesic open balls on `RoundSphere (d - 1) 0 1`
(`3 ≤ d`, `0 < r < π / 2`, `L2120`):
$$\frac{\omega_{d - 1}}{\mathcal{H}^{d - 1}(S^{d - 1})}\,(\sin r)^{d - 1}
  \le \mathrm{vol}_{S^{d - 1}}\bigl(B_{S^{d - 1}}(u_0, r)\bigr)
  \le \frac{\omega_{d - 1}}{\mathcal{H}^{d - 1}(S^{d - 1})}\,(\tan r)^{d - 1}.$$ -/
theorem unitSphereProbMeasure_ball_sin_tan_bounds {d : ℕ} (hd : 3 ≤ d)
    (u₀ : RoundSphere (d - 1) 0 1) {r : ℝ} (hr0 : 0 < r) (hr_pi2 : r < Real.pi / 2) :
    let c_d := unitBallVolume (d - 1) / TauCeti.roundSphereVolume (d - 1)
    c_d * Real.sin r ^ (d - 1) ≤ (unitSphereProbMeasure d (Metric.ball u₀ r)).toReal ∧
      (unitSphereProbMeasure d (Metric.ball u₀ r)).toReal ≤ c_d * Real.tan r ^ (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd_sub1 : 1 ≤ d - 1 := by omega
  have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith, hr_pi2⟩
  -- Identify `u₀` in `Euc d` and take an isometry `φ_W : Euc (d - 1) ≃ₗᵢ[ℝ] (ℝ ∙ v₀)ᗮ`:
  let v₀ : Euc d := eucSuccEquiv d hd1 u₀.val
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    simp [RoundSphere.val]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv₀_norm; exact zero_ne_one hv₀_norm
  set W := (ℝ ∙ v₀)ᗮ
  have hdim_W : finrank ℝ W = d - 1 := by
    have h1 := (ℝ ∙ v₀).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv₀_ne, finrank_euclideanSpace_fin] at h1
    change 1 + finrank ℝ W = d at h1
    omega
  let φ_W : Euc (d - 1) ≃ₗᵢ[ℝ] W :=
    ((stdOrthonormalBasis ℝ W).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim_W))).symm
  -- Express `Cap := eucSuccEquiv d hd1 '' (RoundSphere.coeEuc '' Metric.ball u₀ r)`:
  set Cap : Set (Euc d) := eucSuccEquiv d hd1 '' (RoundSphere.coeEuc '' Metric.ball u₀ r)
  have hRS_eq_Cap : roundSphereMeasure (d - 1) 0 1 (Metric.ball u₀ r) =
      (μHE[d - 1] : Measure (Euc d)) Cap := by
    rw [roundSphereMeasure_apply, ← (eucSuccEquiv d hd1).isometry.euclideanHausdorffMeasure_image]
  have hCap_iff : ∀ z : Euc d, z ∈ Cap ↔ ‖z‖ = 1 ∧ Real.cos r < ⟪z, v₀⟫ := by
    intro z
    constructor
    · rintro ⟨_, ⟨u, hu_ball, rfl⟩, rfl⟩
      have hw_norm : ‖RoundSphere.coeEuc u‖ = 1 := mem_sphere_zero_iff_norm.mp u.toSphere.2
      have hz_norm : ‖eucSuccEquiv d hd1 (RoundSphere.coeEuc u)‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map, hw_norm]
      have hdist : dist u u₀ < r := Metric.mem_ball.mp hu_ball
      rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul] at hdist
      have hang_eq : InnerProductGeometry.angle (u.val - 0) (u₀.val - 0) =
          InnerProductGeometry.angle (eucSuccEquiv d hd1 (RoundSphere.coeEuc u)) v₀ := by
        simp [v₀, RoundSphere.val, RoundSphere.coeEuc, InnerProductGeometry.angle]
      rw [hang_eq] at hdist
      have hcos_lt := Real.cos_lt_cos_of_nonneg_of_le_pi
        (InnerProductGeometry.angle_nonneg _ _) (by linarith [Real.pi_pos]) hdist
      rw [InnerProductGeometry.cos_angle, hz_norm, hv₀_norm, mul_one, div_one] at hcos_lt
      exact ⟨hz_norm, hcos_lt⟩
    · rintro ⟨hz_norm, hcos_lt⟩
      let w : Euc ((d - 1) + 1) := (eucSuccEquiv d hd1).symm z
      have hw_norm : ‖w‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hz_norm]
      let u : RoundSphere (d - 1) 0 1 :=
        RoundSphere.ofSphere ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
      refine ⟨w, ⟨u, ?_, rfl⟩, LinearIsometryEquiv.apply_symm_apply _ z⟩
      rw [Metric.mem_ball, RoundSphere.dist_eq_mul_angle one_pos, one_mul]
      have hang_eq : InnerProductGeometry.angle (u.val - 0) (u₀.val - 0) =
          InnerProductGeometry.angle z v₀ := by
        have hwz : eucSuccEquiv d hd1 w = z := LinearIsometryEquiv.apply_symm_apply _ z
        have := (eucSuccEquiv d hd1).inner_map_map w u₀.val
        simp [u, v₀, RoundSphere.val, InnerProductGeometry.angle, hw_norm, ← hwz]
      rw [hang_eq]
      by_contra hge
      push Not at hge
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi hr0.le
        (InnerProductGeometry.angle_le_pi z v₀) hge
      rw [InnerProductGeometry.cos_angle, hz_norm, hv₀_norm, mul_one, div_one] at hle
      linarith
  -- Orthogonal projection `π_W : Euc d → Euc (d - 1)` (`1`-Lipschitz) and inverse graph `ψ_W`:
  let π_W : Euc d → Euc (d - 1) := fun z ↦
    φ_W.symm ⟨z - ⟪z, v₀⟫ • v₀, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hv₀_norm, one_pow, mul_one, sub_self]⟩
  have hπ_lip : LipschitzWith 1 π_W := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub,
      LinearIsometryEquiv.norm_map]
    change ‖(z₁ - ⟪z₁, v₀⟫ • v₀) - (z₂ - ⟪z₂, v₀⟫ • v₀)‖ ≤ ‖z₁ - z₂‖
    have hsub : (z₁ - ⟪z₁, v₀⟫ • v₀) - (z₂ - ⟪z₂, v₀⟫ • v₀) =
        (z₁ - z₂) - ⟪z₁ - z₂, v₀⟫ • v₀ := by
      rw [inner_sub_left, sub_smul]; abel
    rw [hsub]
    have hpyth : ‖(z₁ - z₂) - ⟪z₁ - z₂, v₀⟫ • v₀‖ ^ 2 + ⟪z₁ - z₂, v₀⟫ ^ 2 = ‖z₁ - z₂‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one, sq_abs,
        inner_smul_right]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ⟪z₁ - z₂, v₀⟫])
  let ψ_W : Euc (d - 1) → Euc d := fun y ↦
    (φ_W y : Euc d) + Real.sqrt (1 - ‖y‖ ^ 2) • v₀
  have hφ_orth : ∀ y : Euc (d - 1), ⟪(φ_W y : Euc d), v₀⟫ = 0 := fun y ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (φ_W y).2
  have hπ_Cap : π_W '' Cap = Metric.ball (0 : Euc (d - 1)) (Real.sin r) := by
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨z, hz_Cap, rfl⟩
      obtain ⟨hz_norm, hcos_lt⟩ := (hCap_iff z).mp hz_Cap
      have hnorm_sq : ‖π_W z‖ ^ 2 = 1 - ⟪z, v₀⟫ ^ 2 := by
        dsimp only [π_W]
        rw [LinearIsometryEquiv.norm_map]
        change ‖z - ⟪z, v₀⟫ • v₀‖ ^ 2 = 1 - ⟪z, v₀⟫ ^ 2
        rw [norm_sub_sq_real, hz_norm, norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one, sq_abs,
          inner_smul_right]
        ring
      have hcos_sq : Real.cos r ^ 2 < ⟪z, v₀⟫ ^ 2 :=
        pow_lt_pow_left₀ hcos_lt hcos_pos.le (by decide)
      have hlt_sq : ‖π_W z‖ ^ 2 < Real.sin r ^ 2 := by
        linarith [hnorm_sq, Real.sin_sq_add_cos_sq r, hcos_sq]
      exact (sq_lt_sq₀ (norm_nonneg _) hsin_pos.le).mp hlt_sq
    · intro hy_lt
      have hy_sq : ‖y‖ ^ 2 < Real.sin r ^ 2 := pow_lt_pow_left₀ hy_lt (norm_nonneg y) (by decide)
      have h1_y_pos : Real.cos r ^ 2 < 1 - ‖y‖ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq r, hy_sq]
      have hsqrt_gt : Real.cos r < Real.sqrt (1 - ‖y‖ ^ 2) := by
        rw [← Real.sqrt_sq hcos_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h1_y_pos
      refine ⟨ψ_W y, (hCap_iff (ψ_W y)).mpr ⟨?_, ?_⟩, ?_⟩
      · have hsq : ‖ψ_W y‖ ^ 2 = 1 ^ 2 := by
          dsimp only [ψ_W]
          rw [norm_add_sq_real, Submodule.norm_coe, LinearIsometryEquiv.norm_map,
            norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one, sq_abs,
            Real.sq_sqrt (by linarith [sq_nonneg (Real.cos r)]),
            inner_smul_right, hφ_orth y]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      · dsimp only [ψ_W]
        rw [inner_add_left, hφ_orth y, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hv₀_norm, one_pow, mul_one]
        exact hsqrt_gt
      · have h_in : ⟪ψ_W y, v₀⟫ = Real.sqrt (1 - ‖y‖ ^ 2) := by
          dsimp only [ψ_W]
          rw [inner_add_left, hφ_orth y, zero_add, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hv₀_norm, one_pow, mul_one]
        dsimp only [π_W]
        apply φ_W.injective
        rw [LinearIsometryEquiv.apply_symm_apply]
        apply Subtype.ext
        change ψ_W y - ⟪ψ_W y, v₀⟫ • v₀ = (φ_W y : Euc d)
        rw [h_in]
        exact add_sub_cancel_right _ _
  have hψ_ball : ψ_W '' Metric.ball (0 : Euc (d - 1)) (Real.sin r) = Cap := by
    ext z
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨y, hy_lt, rfl⟩
      have hy_sq : ‖y‖ ^ 2 < Real.sin r ^ 2 := pow_lt_pow_left₀ hy_lt (norm_nonneg y) two_ne_zero
      have h1_y_pos : Real.cos r ^ 2 < 1 - ‖y‖ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq r, hy_sq]
      have hsqrt_gt : Real.cos r < Real.sqrt (1 - ‖y‖ ^ 2) := by
        rw [← Real.sqrt_sq hcos_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h1_y_pos
      refine (hCap_iff (ψ_W y)).mpr ⟨?_, ?_⟩
      · have hsq : ‖ψ_W y‖ ^ 2 = 1 ^ 2 := by
          dsimp only [ψ_W]
          rw [norm_add_sq_real, Submodule.norm_coe, LinearIsometryEquiv.norm_map,
            norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one, sq_abs,
            Real.sq_sqrt (by linarith [sq_nonneg (Real.cos r)]),
            inner_smul_right, hφ_orth y]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      · dsimp only [ψ_W]
        rw [inner_add_left, hφ_orth y, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hv₀_norm, one_pow, mul_one]
        exact hsqrt_gt
    · intro hz_Cap
      obtain ⟨hz_norm, hcos_lt⟩ := (hCap_iff z).mp hz_Cap
      have hy_mem : π_W z ∈ Metric.ball (0 : Euc (d - 1)) (Real.sin r) :=
        hπ_Cap ▸ ⟨z, hz_Cap, rfl⟩
      refine ⟨π_W z, by simpa [Metric.mem_ball] using hy_mem, ?_⟩
      have hnorm_sq : ‖z - ⟪z, v₀⟫ • v₀‖ ^ 2 = 1 - ⟪z, v₀⟫ ^ 2 := by
        rw [norm_sub_sq_real, hz_norm, norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one, sq_abs,
          inner_smul_right]
        ring
      have h1 : 1 - ‖π_W z‖ ^ 2 = ⟪z, v₀⟫ ^ 2 := by
        dsimp only [π_W]
        rw [LinearIsometryEquiv.norm_map]
        change 1 - ‖z - ⟪z, v₀⟫ • v₀‖ ^ 2 = ⟪z, v₀⟫ ^ 2
        linarith
      have hφ_π : (φ_W (π_W z) : Euc d) = z - ⟪z, v₀⟫ • v₀ := by
        dsimp only [π_W]
        rw [LinearIsometryEquiv.apply_symm_apply]
      dsimp only [ψ_W]
      rw [hφ_π, h1, Real.sqrt_sq (hcos_pos.trans hcos_lt).le, sub_add_cancel]
  -- `ψ_W` is `(cos r)⁻¹`-Lipschitz on `Metric.ball 0 (sin r)`:
  have hψ_lip : LipschitzOnWith ((Real.cos r)⁻¹).toNNReal ψ_W
      (Metric.ball (0 : Euc (d - 1)) (Real.sin r)) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hcos_pos.le), dist_eq_norm, dist_eq_norm]
    have hy₁_lt : ‖y₁‖ < Real.sin r := by simpa [Metric.mem_ball] using hy₁
    have hy₂_lt : ‖y₂‖ < Real.sin r := by simpa [Metric.mem_ball] using hy₂
    have hy₁_sq : ‖y₁‖ ^ 2 < Real.sin r ^ 2 :=
      pow_lt_pow_left₀ hy₁_lt (norm_nonneg y₁) two_ne_zero
    have hy₂_sq : ‖y₂‖ ^ 2 < Real.sin r ^ 2 :=
      pow_lt_pow_left₀ hy₂_lt (norm_nonneg y₂) two_ne_zero
    have h1_y₁ : Real.cos r ^ 2 < 1 - ‖y₁‖ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq r, hy₁_sq]
    have h1_y₂ : Real.cos r ^ 2 < 1 - ‖y₂‖ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq r, hy₂_sq]
    set s₁ := Real.sqrt (1 - ‖y₁‖ ^ 2)
    set s₂ := Real.sqrt (1 - ‖y₂‖ ^ 2)
    have hs₁_gt : Real.cos r < s₁ := by
      rw [← Real.sqrt_sq hcos_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1_y₁
    have hs₂_gt : Real.cos r < s₂ := by
      rw [← Real.sqrt_sq hcos_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1_y₂
    have hs_sum_pos : 0 < s₁ + s₂ := by linarith
    have hs_diff_eq : (s₁ - s₂) * (s₁ + s₂) = ‖y₂‖ ^ 2 - ‖y₁‖ ^ 2 := by
      have h1 : s₁ ^ 2 = 1 - ‖y₁‖ ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg (Real.cos r)])
      have h2 : s₂ ^ 2 = 1 - ‖y₂‖ ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg (Real.cos r)])
      linarith [show (s₁ - s₂) * (s₁ + s₂) = s₁ ^ 2 - s₂ ^ 2 by ring]
    have habs_s : |s₁ - s₂| ≤ Real.tan r * ‖y₁ - y₂‖ := by
      have h1 : |s₁ - s₂| * (2 * Real.cos r) ≤ |s₁ - s₂| * (s₁ + s₂) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h2 : |s₁ - s₂| * (s₁ + s₂) = |‖y₂‖ - ‖y₁‖| * (‖y₂‖ + ‖y₁‖) := by
        rw [← abs_of_pos hs_sum_pos, ← abs_mul, hs_diff_eq,
          show ‖y₂‖ ^ 2 - ‖y₁‖ ^ 2 = (‖y₂‖ - ‖y₁‖) * (‖y₂‖ + ‖y₁‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have h3 : |‖y₂‖ - ‖y₁‖| * (‖y₂‖ + ‖y₁‖) ≤ ‖y₁ - y₂‖ * (2 * Real.sin r) := by
        have htri_n : |‖y₂‖ - ‖y₁‖| ≤ ‖y₁ - y₂‖ := by
          rw [abs_sub_comm]; exact abs_norm_sub_norm_le y₁ y₂
        exact mul_le_mul htri_n (by linarith)
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      have h4 : |s₁ - s₂| ≤ ‖y₁ - y₂‖ * Real.sin r / Real.cos r :=
        (le_div_iff₀ hcos_pos).mpr (by linarith)
      exact h4.trans_eq (by rw [Real.tan_eq_sin_div_cos]; ring)
    have hdiff_ψ : ψ_W y₁ - ψ_W y₂ = (φ_W (y₁ - y₂) : Euc d) + (s₁ - s₂) • v₀ := by
      dsimp only [ψ_W]; rw [map_sub, Submodule.coe_sub, sub_smul]; abel
    have hnorm_sq : ‖ψ_W y₁ - ψ_W y₂‖ ^ 2 ≤ ((Real.cos r)⁻¹ * ‖y₁ - y₂‖) ^ 2 := by
      rw [hdiff_ψ, norm_add_sq_real, Submodule.norm_coe, LinearIsometryEquiv.norm_map,
        norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one, inner_smul_right, hφ_orth (y₁ - y₂)]
      have hsq_s : |s₁ - s₂| ^ 2 ≤ (Real.tan r * ‖y₁ - y₂‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs_s 2
      have htan_id : 1 + Real.tan r ^ 2 = (Real.cos r)⁻¹ ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow]
        field_simp [hcos_pos.ne']
        linarith [Real.sin_sq_add_cos_sq r]
      nlinarith [sq_nonneg ‖y₁ - y₂‖]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
  -- Volume of `Metric.ball (0 : Euc (d - 1)) (Real.sin r)`:
  have hvol_ball : (μHE[d - 1] : Measure (Euc (d - 1)))
      (Metric.ball (0 : Euc (d - 1)) (Real.sin r)) =
      ENNReal.ofReal (unitBallVolume (d - 1) * Real.sin r ^ (d - 1)) := by
    have hdim_euc : finrank ℝ (Euc (d - 1)) = d - 1 := finrank_euclideanSpace_fin
    have heq_vol : (μHE[d - 1] : Measure (Euc (d - 1))) = volume := by
      have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc (d - 1))
      rwa [hdim_euc] at h
    rw [heq_vol, Measure.addHaar_ball_of_pos volume (0 : Euc (d - 1)) hsin_pos,
      hdim_euc, ← ennreal_ofReal_unitBallVolume (d - 1),
      ← ENNReal.ofReal_mul (pow_nonneg hsin_pos.le _), mul_comm]
  have hlo_H : ENNReal.ofReal (unitBallVolume (d - 1) * Real.sin r ^ (d - 1)) ≤
      roundSphereMeasure (d - 1) 0 1 (Metric.ball u₀ r) := by
    rw [hRS_eq_Cap, ← hvol_ball, ← hπ_Cap]
    simpa using hπ_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (d - 1)
  have hhi_H : roundSphereMeasure (d - 1) 0 1 (Metric.ball u₀ r) ≤
      ENNReal.ofReal (unitBallVolume (d - 1) * Real.tan r ^ (d - 1)) := by
    rw [hRS_eq_Cap, ← hψ_ball]
    refine (hψ_lip.euclideanHausdorffMeasure_image_le (d - 1)).trans_eq ?_
    have hcoe : (((Real.cos r)⁻¹).toNNReal : ℝ≥0∞) = ENNReal.ofReal ((Real.cos r)⁻¹) := rfl
    rw [hvol_ball, hcoe, ← ENNReal.ofReal_pow (inv_nonneg.mpr hcos_pos.le),
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hcos_pos.le) _)]
    congr 1
    rw [Real.tan_eq_sin_div_cos, div_pow]
    ring
  -- Divide by `roundSphereMeasure (d - 1) 0 1 Set.univ = ofReal (roundSphereVolume (d - 1))`:
  have hvol_S_pos : 0 < TauCeti.roundSphereVolume (d - 1) :=
    TauCeti.roundSphereVolume_pos (d - 1)
  have huniv_S : roundSphereMeasure (d - 1) 0 1 Set.univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (d - 1)) := by
    simpa using roundSphereMeasure_univ (d - 1) 0 one_pos
  have hprob_eq : (unitSphereProbMeasure d (Metric.ball u₀ r)).toReal =
      (roundSphereMeasure (d - 1) 0 1 (Metric.ball u₀ r)).toReal /
        TauCeti.roundSphereVolume (d - 1) := by
    rw [unitSphereProbMeasure, smul_apply, smul_eq_mul, huniv_S, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hvol_S_pos.le, div_eq_inv_mul]
  have hfin_cap : roundSphereMeasure (d - 1) 0 1 (Metric.ball u₀ r) ≠ ∞ :=
    (hhi_H.trans_lt ENNReal.ofReal_lt_top).ne
  rw [hprob_eq]
  refine ⟨?_, ?_⟩
  · have h1 := ENNReal.toReal_mono hfin_cap hlo_H
    rw [ENNReal.toReal_ofReal (mul_nonneg (unitBallVolume_pos _).le (pow_nonneg hsin_pos.le _))]
      at h1
    exact (div_le_div_of_nonneg_right h1 hvol_S_pos.le).trans_eq' (by ring)
  · have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi_H
    have htan_nn : 0 ≤ Real.tan r := by rw [Real.tan_eq_sin_div_cos]; positivity
    rw [ENNReal.toReal_ofReal (mul_nonneg (unitBallVolume_pos _).le (pow_nonneg htan_nn _))] at h2
    exact (div_le_div_of_nonneg_right h2 hvol_S_pos.le).trans_eq (by ring)

/-- **Unconditional Spherical $\varepsilon_n$-Net Realization
(`prop_epsNet_satisfies_dimension_optimality`, `prop:dimension-optimality-nets(2)`,
`AlexandrovSpectralPolytopes-2026.tex` L2063–2065, L2114–2123)**:
for any sequence of spherical $\varepsilon_n$-net polytopes `P : ℕ → ConvexPolytope d` (`3 ≤ d`,
`1 ≤ N`, `N < d - 1`) with vertices on $S^{d - 1}$ and `0 < ε n`, `ε n → 0`, setting
$c_d := \omega_{d - 1} / \mathcal{H}^{d - 1}(S^{d - 1})$:
1. **Mesoscopic scale $\rho_1(n) = \sqrt{\varepsilon_n}$ (`L2064`, `L2121`)**: there exists
   `ϑ : ℕ → ℝ` with `Tendsto ϑ atTop (𝓝 0)` and
   `Tendsto (fun n ↦ boundaryVoronoiRadius (P n) hd1 / Real.sqrt (ε n)) atTop (𝓝 0)` such that
   eventually every $x_0 \in \partial P_n$ satisfies
   `HasIntermediateEuclideanBallGrowth (P n) x₀ (Real.sqrt (ε n)) c_d (ϑ n)`.
2. **Unconditional refutation of weak $4 R_{\partial P_n}\text{-}\mathsf{CD}(0, N)$ (`L2065`,
   `L2122–2123`)**: there exists a fixed mesoscopic scale $\rho_0 > 0$ such that for all
   sufficiently large $n$, every $x_0 \in \partial P_n$ satisfies the hypotheses of
   `prop_dimension_optimality_nets` and `(boundaryVertexMMS (P n) hd1)` fails weak
   $4 R_{\partial P_n}\text{-}\mathsf{CD}(0, N)$. -/
theorem prop_epsNet_satisfies_dimension_optimality {d : ℕ} (hd : 3 ≤ d) {N : ℝ}
    (hN_ge1 : 1 ≤ N) (hN_lt : N < (d : ℝ) - 1)
    (P : ℕ → ConvexPolytope d) (ε : ℕ → ℝ)
    (hSphere : ∀ n (v : (P n).Vertex), ‖v.1‖ = 1)
    (hε_pos : ∀ n, 0 < ε n) (hε_tend : Tendsto ε atTop (𝓝 0))
    (hNet : ∀ n (u : RoundSphere (d - 1) 0 1), ∃ v : (P n).Vertex,
      dist u (RoundSphere.ofSphere ⟨(eucSuccEquiv d (by omega)).symm v.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hSphere n v]⟩) ≤ ε n) :
    let hd1 : 1 ≤ d := by omega
    let c_d := unitBallVolume (d - 1) / TauCeti.roundSphereVolume (d - 1)
    (∃ ϑ : ℕ → ℝ,
      Tendsto ϑ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ boundaryVoronoiRadius (P n) hd1 / Real.sqrt (ε n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x₀ : BoundaryPoint (P n),
        HasIntermediateEuclideanBallGrowth (P n) x₀ (Real.sqrt (ε n)) c_d (ϑ n)) ∧
    (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ᶠ n in atTop,
      ¬ RoughCD (boundaryVertexMMS (P n) hd1)
          (4 * boundaryVoronoiRadius (P n) hd1) 0 N) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set c_d := unitBallVolume (d - 1) / TauCeti.roundSphereVolume (d - 1)
  have hc_d_pos : 0 < c_d := div_pos (unitBallVolume_pos _) (TauCeti.roundSphereVolume_pos _)
  -- Elementary `sin u / u ≥ cos u` on `(0, π / 2)` (via `sin x - x cos x` monotone):
  have hsin_ge_mul_cos : ∀ {u : ℝ}, 0 < u → u < Real.pi / 2 → u * Real.cos u ≤ Real.sin u := by
    intro u hu0 hu_pi2
    have hd_f : ∀ x ∈ Icc 0 u, HasDerivAt (fun x ↦ Real.sin x - x * Real.cos x)
        (x * Real.sin x) x := fun x _ ↦
      ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv
        (by ring)
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x hx ↦ (hd_f x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd_f x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hd_f x (interior_subset hx)).deriv]
        rw [interior_Icc] at hx
        exact mul_nonneg hx.1.le
          (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le
            (by linarith [hx.2, hu_pi2, Real.pi_pos])))
    have h0 := hm ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
    simpa using h0
  -- Uniform ball-ratio envelope on `P_n` whenever `ε_n < π / 4` and `2 * ρ / cos(ε_n) < π / 2`:
  have hnet_ball_growth : ∀ (n : ℕ) {ρ : ℝ},
      ε n < Real.pi / 4 → 0 < ρ → 2 * ρ / Real.cos (ε n) < Real.pi / 2 →
      let c_ε := Real.cos (ε n)
      let θ_lo := 1 - c_ε ^ (2 * d - 1) * Real.cos (2 * ρ) ^ (d - 1)
      let θ_hi := (c_ε ^ (3 * d - 3) * Real.cos (2 * ρ / c_ε) ^ (d - 1))⁻¹ - 1
      ∀ x₀ : BoundaryPoint (P n),
        HasIntermediateEuclideanBallGrowth (P n) x₀ ρ c_d (max θ_lo θ_hi) := by
    intro n ρ hε_lt hρ_pos h2ρ_lt c_ε θ_lo θ_hi x₀ r hr
    obtain ⟨h0_n, hsub1_n, hcos_le_cn, _, _⟩ :=
      sphericalEpsNet_inball_and_voronoiRadius hd2 (P n) (hSphere n) (hε_pos n)
        (hε_lt.trans (by linarith [Real.pi_pos])) (hNet n)
    have hc_le1_n := (inscribed_diam_and_sturm_bounds (P n) hd2 h0_n hsub1_n).1
    set c_n := minInscribedSupport (P n) hd1 h0_n
    have hc_ε_pos : 0 < c_ε := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hε_pos n, Real.pi_pos], hε_lt.trans (by linarith [Real.pi_pos])⟩
    have hc_n_pos : 0 < c_n := hc_ε_pos.trans_le hcos_le_cn
    have hr_pos : 0 < r := (div_pos hρ_pos (by norm_num)).trans_le hr.1
    set projS := originRadialHomeomorph (P n) hd2 h0_n
    set u₀ := projS x₀
    -- Inclusion `Metric.ball u₀ (c_n * r) ⊆ projS '' Metric.ball x₀ r ⊆ Metric.ball u₀ (r / c_n)`:
    have hinc_lo : Metric.ball u₀ (c_n * r) ⊆ projS '' Metric.ball x₀ r := by
      intro u hu
      have hdu : dist u₀ u < c_n * r := by simpa [Metric.mem_ball, dist_comm] using hu
      refine ⟨projS.symm u, ?_, Homeomorph.apply_symm_apply projS u⟩
      rw [Metric.mem_ball, dist_comm]
      have hbi := (inscribed_originRadialProj_biLipschitz (P n) hd2 h0_n hsub1_n
        x₀ (projS.symm u)).2
      rw [Homeomorph.apply_symm_apply] at hbi
      have hlt : c_n⁻¹ * dist u₀ u < c_n⁻¹ * (c_n * r) :=
        mul_lt_mul_of_pos_left hdu (inv_pos.mpr hc_n_pos)
      rw [inv_mul_cancel_left₀ hc_n_pos.ne'] at hlt
      exact hbi.trans_lt hlt
    have hinc_hi : projS '' Metric.ball x₀ r ⊆ Metric.ball u₀ (r / c_n) := by
      rintro _ ⟨x, hx, rfl⟩
      have hdx : dist x₀ x < r := by simpa [Metric.mem_ball, dist_comm] using hx
      rw [Metric.mem_ball, dist_comm]
      have hbi := (inscribed_originRadialProj_biLipschitz (P n) hd2 h0_n hsub1_n x₀ x).1
      exact (lt_div_iff₀ hc_n_pos).mpr (by rw [mul_comm]; exact hbi.trans_lt hdx)
    have hsand := (inscribed_boundaryMeasure_sandwich (P n) hd2 h0_n hsub1_n
      (measurableSet_ball : MeasurableSet (Metric.ball x₀ r))).2
    have hdiv_ge : 2 * ρ ≤ 2 * ρ / c_ε :=
      le_div_self (by positivity) hc_ε_pos (hcos_le_cn.trans hc_le1_n)
    have hcn_r_lt : c_n * r < Real.pi / 2 := by
      have h1 : c_n * r ≤ 1 * (2 * ρ) := mul_le_mul hc_le1_n hr.2 hr_pos.le zero_le_one
      linarith
    have hr_div_lt : r / c_n < Real.pi / 2 := by
      have h1 : r / c_n ≤ (2 * ρ) / c_ε :=
        div_le_div₀ (by positivity) hr.2 hc_ε_pos hcos_le_cn
      exact h1.trans_lt h2ρ_lt
    have hcap_lo := (unitSphereProbMeasure_ball_sin_tan_bounds hd u₀
      (mul_pos hc_n_pos hr_pos) hcn_r_lt).1
    have hcap_hi := (unitSphereProbMeasure_ball_sin_tan_bounds hd u₀
      (div_pos hr_pos hc_n_pos) hr_div_lt).2
    have : IsProbabilityMeasure (unitSphereProbMeasure d) :=
      isProbabilityMeasure_unitSphereProbMeasure hd2
    have : IsProbabilityMeasure (boundaryMeasure (P n)) :=
      isProbabilityMeasure_boundaryMeasure (P n) hd2
    refine ⟨?_, ?_⟩
    · -- Lower bound:
      have hm_lo : c_n ^ d * (unitSphereProbMeasure d (Metric.ball u₀ (c_n * r))).toReal ≤
          (boundaryMeasure (P n) (Metric.ball x₀ r)).toReal := by
        have h1 := ENNReal.toReal_mono (measure_ne_top _ _)
          ((mul_le_mul_of_nonneg_left (measure_mono hinc_lo) zero_le).trans hsand.1)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc_n_pos.le d)] at h1
      have hcos2_pos : 0 < Real.cos (2 * ρ) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [h2ρ_lt, hdiv_ge]⟩
      have hsin_lb : c_n * r * Real.cos (2 * ρ) ≤ Real.sin (c_n * r) := by
        have hcos_mono : Real.cos (2 * ρ) ≤ Real.cos (c_n * r) := by
          have hle : c_n * r ≤ 2 * ρ := by nlinarith [hc_le1_n, hr.2]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
            (by linarith [h2ρ_lt, hdiv_ge, Real.pi_pos]) hle
        exact (mul_le_mul_of_nonneg_left hcos_mono (by positivity)).trans
          (hsin_ge_mul_cos (mul_pos hc_n_pos hr_pos) hcn_r_lt)
      have hpow_sin : (c_ε * r * Real.cos (2 * ρ)) ^ (d - 1) ≤ Real.sin (c_n * r) ^ (d - 1) := by
        have h1 : c_ε * r * Real.cos (2 * ρ) ≤ c_n * r * Real.cos (2 * ρ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcos_le_cn hr_pos.le)
            hcos2_pos.le
        exact pow_le_pow_left₀ (by positivity) (h1.trans hsin_lb) _
      have hpow_cd : c_ε ^ d ≤ c_n ^ d := pow_le_pow_left₀ hc_ε_pos.le hcos_le_cn d
      have hθ_ge : 1 - max θ_lo θ_hi ≤ c_ε ^ (2 * d - 1) * Real.cos (2 * ρ) ^ (d - 1) := by
        linarith [le_max_left θ_lo θ_hi]
      calc (1 - max θ_lo θ_hi) * c_d * r ^ (d - 1)
          ≤ (c_ε ^ (2 * d - 1) * Real.cos (2 * ρ) ^ (d - 1)) * c_d * r ^ (d - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hθ_ge hc_d_pos.le) (pow_nonneg hr_pos.le _)
        _ = c_ε ^ d * (c_d * (c_ε * r * Real.cos (2 * ρ)) ^ (d - 1)) := by
            have hd_add : d + (d - 1) = 2 * d - 1 := by omega
            rw [mul_pow, mul_pow, ← hd_add, pow_add]; ring
        _ ≤ c_n ^ d * (c_d * Real.sin (c_n * r) ^ (d - 1)) :=
            mul_le_mul hpow_cd (mul_le_mul_of_nonneg_left hpow_sin hc_d_pos.le)
              (by positivity) (pow_nonneg hc_n_pos.le d)
        _ ≤ c_n ^ d * (unitSphereProbMeasure d (Metric.ball u₀ (c_n * r))).toReal :=
            mul_le_mul_of_nonneg_left hcap_lo (pow_nonneg hc_n_pos.le d)
        _ ≤ (boundaryMeasure (P n) (Metric.ball x₀ r)).toReal := hm_lo
    · -- Upper bound:
      have hm_hi : (boundaryMeasure (P n) (Metric.ball x₀ r)).toReal ≤
          (c_n ^ (2 * (d - 1)))⁻¹ *
            (unitSphereProbMeasure d (Metric.ball u₀ (r / c_n))).toReal := by
        have h1 := ENNReal.toReal_mono
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne
          (hsand.2.trans (mul_le_mul_of_nonneg_left (measure_mono hinc_hi) zero_le))
        rw [ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hc_n_pos.le _))] at h1
        exact h1
      have hcos_2ρ_pos : 0 < Real.cos (2 * ρ / c_ε) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos hρ_pos hc_ε_pos], h2ρ_lt⟩
      have htan_ub : Real.tan (r / c_n) ≤ r / (c_ε * Real.cos (2 * ρ / c_ε)) := by
        rw [Real.tan_eq_sin_div_cos]
        have hsin_le : Real.sin (r / c_n) ≤ r / c_n := Real.sin_le (by positivity)
        have hcos_ge : Real.cos (2 * ρ / c_ε) ≤ Real.cos (r / c_n) := by
          have hle : r / c_n ≤ 2 * ρ / c_ε :=
            div_le_div₀ (by positivity) hr.2 hc_ε_pos hcos_le_cn
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
            (by linarith [Real.pi_pos]) hle
        have hden_le : c_ε * Real.cos (2 * ρ / c_ε) ≤ c_n * Real.cos (r / c_n) :=
          mul_le_mul hcos_le_cn hcos_ge hcos_2ρ_pos.le hc_n_pos.le
        calc Real.sin (r / c_n) / Real.cos (r / c_n)
            ≤ (r / c_n) / Real.cos (r / c_n) :=
              div_le_div_of_nonneg_right hsin_le (hcos_2ρ_pos.trans_le hcos_ge).le
          _ = r / (c_n * Real.cos (r / c_n)) := div_div _ _ _
          _ ≤ r / (c_ε * Real.cos (2 * ρ / c_ε)) :=
              div_le_div_of_nonneg_left hr_pos.le (mul_pos hc_ε_pos hcos_2ρ_pos) hden_le
      have htan_nn : 0 ≤ Real.tan (r / c_n) := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_nonneg (Real.sin_pos_of_pos_of_lt_pi (div_pos hr_pos hc_n_pos)
          (by linarith [Real.pi_pos])).le
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos hr_pos hc_n_pos], hr_div_lt⟩).le
      have hinv_cn : (c_n ^ (2 * (d - 1)))⁻¹ ≤ (c_ε ^ (2 * (d - 1)))⁻¹ :=
        inv_anti₀ (pow_pos hc_ε_pos _) (pow_le_pow_left₀ hc_ε_pos.le hcos_le_cn _)
      have hθ_le : (c_ε ^ (3 * d - 3) * Real.cos (2 * ρ / c_ε) ^ (d - 1))⁻¹ ≤
          1 + max θ_lo θ_hi := by
        linarith [le_max_right θ_lo θ_hi]
      calc (boundaryMeasure (P n) (Metric.ball x₀ r)).toReal
          ≤ (c_n ^ (2 * (d - 1)))⁻¹ * (c_d * Real.tan (r / c_n) ^ (d - 1)) :=
            hm_hi.trans (mul_le_mul_of_nonneg_left hcap_hi
              (inv_nonneg.mpr (pow_nonneg hc_n_pos.le _)))
        _ ≤ (c_ε ^ (2 * (d - 1)))⁻¹ *
              (c_d * (r / (c_ε * Real.cos (2 * ρ / c_ε))) ^ (d - 1)) :=
            mul_le_mul hinv_cn
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htan_nn htan_ub _) hc_d_pos.le)
              (by positivity) (by positivity)
        _ = (c_ε ^ (3 * d - 3) * Real.cos (2 * ρ / c_ε) ^ (d - 1))⁻¹ * c_d * r ^ (d - 1) := by
            have hd_mul : 2 * (d - 1) + (d - 1) = 3 * d - 3 := by omega
            rw [div_pow, mul_pow, div_eq_mul_inv, mul_inv, ← hd_mul, pow_add, mul_inv]
            ring
        _ ≤ (1 + max θ_lo θ_hi) * c_d * r ^ (d - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_le hc_d_pos.le)
              (pow_nonneg hr_pos.le _)
  -- Prove Part (2a) (`ρ_n = √(ε n)`) and Part (2b) (fixed `ρ₀ > 0`):
  have htend_sqrt : Tendsto (fun n ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hε_tend
  have htend_cos_ε : Tendsto (fun n ↦ Real.cos (ε n)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hε_tend
  refine ⟨?_, ?_⟩
  · -- Part (2a): `ρ₁(n) = √(ε n)`
    let ϑ_seq : ℕ → ℝ := fun n ↦
      let c_ε := Real.cos (ε n)
      let ρ := Real.sqrt (ε n)
      max (1 - c_ε ^ (2 * d - 1) * Real.cos (2 * ρ) ^ (d - 1))
        ((c_ε ^ (3 * d - 3) * Real.cos (2 * ρ / c_ε) ^ (d - 1))⁻¹ - 1)
    have htend_2ρ : Tendsto (fun n ↦ 2 * Real.sqrt (ε n)) atTop (𝓝 0) := by
      simpa using htend_sqrt.const_mul 2
    have htend_2ρ_div : Tendsto (fun n ↦ 2 * Real.sqrt (ε n) / Real.cos (ε n)) atTop (𝓝 0) := by
      simpa only [zero_div, Pi.div_def] using htend_2ρ.div htend_cos_ε one_ne_zero
    have htend_ϑ : Tendsto ϑ_seq atTop (𝓝 0) := by
      have ht1 : Tendsto (fun n ↦
          1 - Real.cos (ε n) ^ (2 * d - 1) * Real.cos (2 * Real.sqrt (ε n)) ^ (d - 1))
          atTop (𝓝 0) := by
        have hc2 : Tendsto (fun n ↦ Real.cos (2 * Real.sqrt (ε n))) atTop (𝓝 1) := by
          simpa [Function.comp_def, Real.cos_zero] using
            (Real.continuous_cos.tendsto 0).comp htend_2ρ
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((htend_cos_ε.pow (2 * d - 1)).mul (hc2.pow (d - 1)))
      have ht2 : Tendsto (fun n ↦
          (Real.cos (ε n) ^ (3 * d - 3) *
            Real.cos (2 * Real.sqrt (ε n) / Real.cos (ε n)) ^ (d - 1))⁻¹ - 1)
          atTop (𝓝 0) := by
        have hc2 : Tendsto (fun n ↦ Real.cos (2 * Real.sqrt (ε n) / Real.cos (ε n)))
            atTop (𝓝 1) := by
          simpa [Function.comp_def, Real.cos_zero] using
            (Real.continuous_cos.tendsto 0).comp htend_2ρ_div
        have hprod : Tendsto (fun n ↦
            Real.cos (ε n) ^ (3 * d - 3) *
              Real.cos (2 * Real.sqrt (ε n) / Real.cos (ε n)) ^ (d - 1)) atTop (𝓝 1) := by
          simpa using (htend_cos_ε.pow (3 * d - 3)).mul (hc2.pow (d - 1))
        simpa using (hprod.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa [ϑ_seq] using ht1.max ht2
    have htend_R_div :
        Tendsto (fun n ↦ boundaryVoronoiRadius (P n) hd1 / Real.sqrt (ε n)) atTop (𝓝 0) := by
      have hev_R : ∀ᶠ n in atTop,
          boundaryVoronoiRadius (P n) hd1 / Real.sqrt (ε n) ≤ Real.sqrt (ε n) := by
        filter_upwards [hε_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2))]
          with n hε_lt
        obtain ⟨_, _, _, hR_sin, hsin_ε⟩ :=
          sphericalEpsNet_inball_and_voronoiRadius hd2 (P n) (hSphere n) (hε_pos n) hε_lt (hNet n)
        have hR_le : boundaryVoronoiRadius (P n) hd1 ≤ ε n := hR_sin.trans hsin_ε
        have hsq_pos : 0 < Real.sqrt (ε n) := Real.sqrt_pos.mpr (hε_pos n)
        calc boundaryVoronoiRadius (P n) hd1 / Real.sqrt (ε n)
            ≤ ε n / Real.sqrt (ε n) := div_le_div_of_nonneg_right hR_le hsq_pos.le
          _ = Real.sqrt (ε n) := by
              rw [div_eq_iff hsq_pos.ne', ← sq, Real.sq_sqrt (hε_pos n).le]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_sqrt
        (Eventually.of_forall fun n ↦ div_nonneg (boundaryVoronoiRadius_nonneg (P n) hd1)
          (Real.sqrt_nonneg _)) hev_R
    refine ⟨ϑ_seq, htend_ϑ, htend_R_div, ?_⟩
    filter_upwards [hε_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 4)),
      htend_2ρ_div.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2))]
      with n hε_lt h2ρ_lt x₀
    exact hnet_ball_growth n hε_lt (Real.sqrt_pos.mpr (hε_pos n)) h2ρ_lt x₀
  · -- Part (2b): Fixed mesoscopic scale `ρ₀ > 0` refuting `RoughCD` eventually (`L2122–2123`)
    obtain ⟨ϑ_star, η_star, hϑ_star, hη_star_pos, hrefute⟩ :=
      prop_dimension_optimality_nets hd hN_ge1 hN_lt
    set ϑ₀ := ϑ_star / 2
    have hϑ₀_mem : ϑ₀ ∈ Set.Ioo (0 : ℝ) ϑ_star :=
      ⟨half_pos hϑ_star.1, half_lt_self hϑ_star.1⟩
    -- Choose `ρ₀ > 0` small enough that at `ε = 0`, spherical distortion `< ϑ₀ / 2`:
    let g_sph : ℝ → ℝ := fun ρ ↦
      max (1 - Real.cos (2 * ρ) ^ (d - 1)) ((Real.cos (2 * ρ) ^ (d - 1))⁻¹ - 1)
    have hg_cont : ContinuousAt g_sph 0 := by
      have hc : ContinuousAt (fun ρ : ℝ ↦ Real.cos (2 * ρ) ^ (d - 1)) 0 := by
        have h1 : Continuous (fun ρ : ℝ ↦ Real.cos (2 * ρ) ^ (d - 1)) := by fun_prop
        exact h1.continuousAt
      have hc_val : Real.cos (2 * (0 : ℝ)) ^ (d - 1) = 1 := by simp
      exact (continuousAt_const.sub hc).max ((hc.inv₀ (by rw [hc_val]; exact one_ne_zero)).sub
        continuousAt_const)
    have hg_0 : g_sph 0 = 0 := by simp [g_sph]
    obtain ⟨r_ρ, hr_ρ_pos, hr_ρ_ball⟩ :=
      Metric.continuousAt_iff.mp hg_cont (ϑ₀ / 2) (half_pos hϑ₀_mem.1)
    set ρ₀ := min (Real.pi / 16) (r_ρ / 2)
    have hρ₀_pos : 0 < ρ₀ := lt_min (by positivity) (half_pos hr_ρ_pos)
    have hg_ρ₀_lt : g_sph ρ₀ < ϑ₀ / 2 := by
      have hdist : dist ρ₀ 0 < r_ρ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hρ₀_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hr_ρ_pos)
      have hb := hr_ρ_ball hdist
      rw [hg_0, Real.dist_eq, sub_zero] at hb
      exact (abs_lt.mp hb).2
    -- As `n → ∞`, `θ_n(ρ₀) → g_sph ρ₀ < ϑ₀ / 2 < ϑ₀` and `R_n / ρ₀ ≤ ε_n / ρ₀ → 0`:
    let θ_ρ₀ : ℕ → ℝ := fun n ↦
      let c_ε := Real.cos (ε n)
      max (1 - c_ε ^ (2 * d - 1) * Real.cos (2 * ρ₀) ^ (d - 1))
        ((c_ε ^ (3 * d - 3) * Real.cos (2 * ρ₀ / c_ε) ^ (d - 1))⁻¹ - 1)
    have htend_θ_ρ₀ : Tendsto θ_ρ₀ atTop (𝓝 (g_sph ρ₀)) := by
      have hdiv_c : Tendsto (fun n ↦ 2 * ρ₀ / Real.cos (ε n)) atTop (𝓝 (2 * ρ₀)) := by
        simpa only [div_one, Pi.div_def] using
          (tendsto_const_nhds (x := 2 * ρ₀)).div htend_cos_ε one_ne_zero
      have hcos_div : Tendsto (fun n ↦ Real.cos (2 * ρ₀ / Real.cos (ε n)))
          atTop (𝓝 (Real.cos (2 * ρ₀))) :=
        (Real.continuous_cos.tendsto (2 * ρ₀)).comp hdiv_c
      have ht1 : Tendsto (fun n ↦
          1 - Real.cos (ε n) ^ (2 * d - 1) * Real.cos (2 * ρ₀) ^ (d - 1))
          atTop (𝓝 (1 - Real.cos (2 * ρ₀) ^ (d - 1))) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((htend_cos_ε.pow (2 * d - 1)).mul_const (Real.cos (2 * ρ₀) ^ (d - 1)))
      have hcos2_ne : Real.cos (2 * ρ₀) ^ (d - 1) ≠ 0 := by
        have hpos : 0 < Real.cos (2 * ρ₀) := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hρ₀_pos, Real.pi_pos],
           by linarith [min_le_left (Real.pi / 16) (r_ρ / 2), Real.pi_pos]⟩
        exact (pow_pos hpos _).ne'
      have ht2 : Tendsto (fun n ↦
          (Real.cos (ε n) ^ (3 * d - 3) * Real.cos (2 * ρ₀ / Real.cos (ε n)) ^ (d - 1))⁻¹ - 1)
          atTop (𝓝 ((Real.cos (2 * ρ₀) ^ (d - 1))⁻¹ - 1)) := by
        have hprod : Tendsto (fun n ↦
            Real.cos (ε n) ^ (3 * d - 3) * Real.cos (2 * ρ₀ / Real.cos (ε n)) ^ (d - 1))
            atTop (𝓝 (Real.cos (2 * ρ₀) ^ (d - 1))) := by
          simpa using (htend_cos_ε.pow (3 * d - 3)).mul (hcos_div.pow (d - 1))
        exact (hprod.inv₀ hcos2_ne).sub (tendsto_const_nhds (x := (1 : ℝ)))
      exact ht1.max ht2
    set N' := (N + (d : ℝ) - 1) / 2
    set thresh := η_star ϑ₀ * min 1 ((c_d * ρ₀ ^ (d - 1)) ^ (1 / (N' - 1)))
    have hthresh_pos : 0 < thresh :=
      mul_pos (hη_star_pos ϑ₀ hϑ₀_mem)
        (lt_min zero_lt_one (Real.rpow_pos_of_pos (mul_pos hc_d_pos (pow_pos hρ₀_pos _)) _))
    have h2ρ₀_c_tend : Tendsto (fun n ↦ 2 * ρ₀ / Real.cos (ε n)) atTop (𝓝 (2 * ρ₀)) := by
      simpa only [div_one, Pi.div_def] using
        (tendsto_const_nhds (x := 2 * ρ₀)).div htend_cos_ε one_ne_zero
    have h2ρ₀_lt : 2 * ρ₀ < Real.pi / 2 := by
      linarith [min_le_left (Real.pi / 16) (r_ρ / 2), Real.pi_pos]
    refine ⟨ρ₀, hρ₀_pos, ?_⟩
    filter_upwards [
      hε_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 4)),
      hε_tend.eventually (gt_mem_nhds (mul_pos hthresh_pos hρ₀_pos)),
      h2ρ₀_c_tend.eventually (gt_mem_nhds h2ρ₀_lt),
      htend_θ_ρ₀.eventually (gt_mem_nhds (hg_ρ₀_lt.trans (half_lt_self hϑ₀_mem.1)))]
      with n hε_pi4 hε_thresh h2ρ_c hθ_lt_ϑ₀
    obtain ⟨x₀⟩ := BoundaryPoint.nonempty (P n) hd1
    have hgrowth_θ := hnet_ball_growth n hε_pi4 hρ₀_pos h2ρ_c x₀
    have hgrowth_ϑ₀ : HasIntermediateEuclideanBallGrowth (P n) x₀ ρ₀ c_d ϑ₀ := by
      intro r hr
      obtain ⟨hlo, hhi⟩ := hgrowth_θ r hr
      have hr_nn : 0 ≤ c_d * r ^ (d - 1) :=
        mul_nonneg hc_d_pos.le (pow_nonneg ((div_pos hρ₀_pos (by norm_num)).le.trans hr.1) _)
      refine ⟨?_, ?_⟩
      · calc (1 - ϑ₀) * c_d * r ^ (d - 1)
            = (1 - ϑ₀) * (c_d * r ^ (d - 1)) := by ring
          _ ≤ (1 - θ_ρ₀ n) * (c_d * r ^ (d - 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) hr_nn
          _ = (1 - θ_ρ₀ n) * c_d * r ^ (d - 1) := by ring
          _ ≤ (boundaryMeasure (P n) (Metric.ball x₀ r)).toReal := hlo
      · calc (boundaryMeasure (P n) (Metric.ball x₀ r)).toReal
            ≤ (1 + θ_ρ₀ n) * c_d * r ^ (d - 1) := hhi
          _ = (1 + θ_ρ₀ n) * (c_d * r ^ (d - 1)) := by ring
          _ ≤ (1 + ϑ₀) * (c_d * r ^ (d - 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) hr_nn
          _ = (1 + ϑ₀) * c_d * r ^ (d - 1) := by ring
    obtain ⟨_, _, _, hR_sin, hsin_ε⟩ :=
      sphericalEpsNet_inball_and_voronoiRadius hd2 (P n) (hSphere n) (hε_pos n)
        (hε_pi4.trans (by linarith [Real.pi_pos])) (hNet n)
    have hR_div : boundaryVoronoiRadius (P n) hd1 / ρ₀ ≤ thresh :=
      (div_le_iff₀ hρ₀_pos).mpr ((hR_sin.trans hsin_ε).trans hε_thresh.le)
    exact hrefute ϑ₀ hϑ₀_mem (P n) x₀ hρ₀_pos hc_d_pos hgrowth_ϑ₀ hR_div

/-! ### 4. Bounded Voronoi Mass Ratio $\rho_{\mathrm{vol}}(I_k) < 8.2$ (`L2067`, `L2125–2132`) -/

private theorem volume_rect2_euc {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (_h₂ : a₂ ≤ b₂) :
    volume {x : Euc 2 | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} =
      ENNReal.ofReal ((b₁ - a₁) * (b₂ - a₂)) := by
  let R_pi : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
    if i = 0 then Set.Icc a₁ b₁ else Set.Icc a₂ b₂
  have hpre : (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' R_pi =
      {x : Euc 2 | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} := by
    ext x
    simp only [R_pi, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, Set.mem_ofPred_eq]
  have hm_pi : MeasurableSet R_pi := MeasurableSet.univ_pi fun i ↦ by
    split_ifs <;> exact measurableSet_Icc
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm_pi.nullMeasurableSet]
  dsimp only [R_pi]
  rw [MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Real.volume_Icc,
    ENNReal.ofReal_mul (sub_nonneg.mpr h₁)]

private theorem volume_stdSimplex2_ge :
    ENNReal.ofReal (1519 / 3200 : ℝ) ≤
      volume {x : Euc 2 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1599 / 1600} := by
  let S : Set (Euc 2) := {x : Euc 2 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1599 / 1600}
  let rect : ℕ → Set (Euc 2) := fun j ↦
    {x : Euc 2 | x 0 ∈ Set.Icc ((j : ℝ) / 32) (((j : ℝ) + 49 / 50) / 32) ∧
      x 1 ∈ Set.Icc 0 ((31 - (j : ℝ)) / 32)}
  have hmeas : ∀ j ∈ Finset.range 32, MeasurableSet (rect j) := fun j _ ↦
    ((isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurableSet
  have hdisj : ∀ i ∈ Finset.range 32, ∀ j ∈ Finset.range 32, i ≠ j →
      Disjoint (rect i) (rect j) := by
    intro i _ j _ hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hi1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith [hxi.1.2, hxj.1.1]
    · have hj1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      linarith [hxj.1.2, hxi.1.1]
  have hsub : (⋃ j ∈ Finset.range 32, rect j) ⊆ S := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    refine ⟨by linarith [hxj.1.1], hxj.2.1, ?_⟩
    linarith [hxj.1.2, hxj.2.2]
  have hvol_j : ∀ j ∈ Finset.range 32,
      volume (rect j) = ENNReal.ofReal ((49 / 1600 : ℝ) * ((31 - (j : ℝ)) / 32)) := by
    intro j hj
    have hj_le : (j : ℝ) ≤ 31 := by
      have : j < 32 := Finset.mem_range.mp hj
      exact_mod_cast (by omega : j ≤ 31)
    rw [volume_rect2_euc (by linarith) (by linarith)]
    congr 1; ring
  calc ENNReal.ofReal (1519 / 3200 : ℝ)
      = ∑ j ∈ Finset.range 32, ENNReal.ofReal ((49 / 1600 : ℝ) * ((31 - (j : ℝ)) / 32)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj ↦ by
            have : (j : ℝ) ≤ 31 := by
              have := Finset.mem_range.mp hj; exact_mod_cast (by omega : j ≤ 31)
            positivity)]
          congr 1
          norm_num [Finset.sum_range_succ]
    _ = ∑ j ∈ Finset.range 32, volume (rect j) :=
          (Finset.sum_congr rfl hvol_j).symm
    _ = volume (⋃ j ∈ Finset.range 32, rect j) :=
          (measure_biUnion_finset hdisj hmeas).symm
    _ ≤ volume S := measure_mono hsub

private theorem unitBallVolume_two_and_unitDisk_volume :
    unitBallVolume 2 = Real.pi ∧
      (volume : Measure (Euc 2)) (Metric.ball (0 : Euc 2) 1) = ENNReal.ofReal Real.pi := by
  have : Nontrivial (Euc 2) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; decide)
  have hvol : (volume : Measure (Euc 2)) (Metric.ball (0 : Euc 2) 1) = ENNReal.ofReal Real.pi := by
    rw [InnerProductSpace.volume_ball, finrank_euclideanSpace_fin,
      Real.sq_sqrt Real.pi_pos.le, show ((2 : ℕ) : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two]
    simp [ENNReal.ofReal_one]
  refine ⟨?_, hvol⟩
  unfold unitBallVolume
  rw [hvol, ENNReal.toReal_ofReal Real.pi_pos.le]

private theorem geodesicIcosahedron_voronoiCell_upper_and_sep (k : ℕ) :
    let P := geodesicIcosahedron k
    let M := icosahedronMesh k
    let s_k := icoSMin k
    let S_k := icoSMax k
    (∀ w : P.Vertex,
      (boundaryHausdorffMeasure P (vertexVoronoiCell P (by decide) w)).toReal ≤
        (4 * Real.pi / 3) * S_k ^ 2) ∧
    (∀ (t : M.Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
      let v_p := M.pos (M.triVert t r)
      let w₁ := M.pos (M.triVert t i)
      let w₂ := M.pos (M.triVert t j)
      let a := ‖w₁ - v_p‖
      let b := ‖w₂ - v_p‖
      2 * s_k ≤ a ∧ a ≤ 2 * S_k ∧
      2 * s_k ≤ b ∧ b ≤ 2 * S_k ∧
      (71 / 100 : ℝ) ^ 2 * (a ^ 2 * b ^ 2) ≤ a ^ 2 * b ^ 2 - ⟪w₁ - v_p, w₂ - v_p⟫ ^ 2 ∧
      ∀ y ∈ segment ℝ w₁ w₂, (71 / 50 : ℝ) * s_k ≤ ‖y - v_p‖) ∧
    (∀ {v u : P.Vertex}, u ≠ v →
      (71 / 50 : ℝ) * s_k ≤
        dist (vertexBoundaryPoint P (by decide) v) (vertexBoundaryPoint P (by decide) u)) := by
  set P := geodesicIcosahedron k
  set M := icosahedronMesh k
  obtain ⟨_, _, _, _, _, _, ⟨eF, heF⟩, _, _, _, _, _, hR_ub, _⟩ :=
    geodesicIcosahedron_structure k
  obtain ⟨hs_pos, _, _, _, hrho_lt32, _, hchords⟩ := icoRec_bounds_and_mesh_halfChords k
  obtain ⟨hac_all, _⟩ := icosahedronMesh_acute_and_support k
  set s_k := icoSMin k
  set S_k := icoSMax k
  have hS_lt_rho : S_k < (32 / 25 : ℝ) * s_k := (div_lt_iff₀ hs_pos).mp hrho_lt32
  -- 1. Upper bound on every Voronoi cell `(boundaryHausdorffMeasure P A_w).toReal ≤ (4π/3) S_k^2`:
  have hcell_ub : ∀ w : P.Vertex,
      (boundaryHausdorffMeasure P (vertexVoronoiCell P (by decide) w)).toReal ≤
        (4 * Real.pi / 3) * S_k ^ 2 := by
    intro w
    set R := boundaryVoronoiRadius P (by decide)
    have hR_pos : 0 < R := boundaryVoronoiRadius_pos P (by decide)
    have hsub_cb : vertexVoronoiCell P (by decide) w ⊆
        Metric.closedBall (vertexBoundaryPoint P (by decide) w) R := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_comm]
      exact dist_le_radius_of_mem_vertexVoronoiCell P (by decide) hx
    have hfin_cb : boundaryHausdorffMeasure P
        (Metric.closedBall (vertexBoundaryPoint P (by decide) w) R) ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) (boundaryArea_lt_top P (by decide))).ne
    have hmono := ENNReal.toReal_mono hfin_cb (measure_mono hsub_cb)
    have hcone := (thm_boundary_bishopGromov_vertex_cone P (by decide) w hR_pos).1
    rw [← unitBallVolume_mul_vertexSolidAngleDensity P (by decide) w,
      unitBallVolume_two_and_unitDisk_volume.1] at hcone
    have hθ1 : vertexSolidAngleDensity P (by decide) w ≤ 1 :=
      vertexSolidAngleDensity_le_one P (by decide) w
    have hR2 : R ^ 2 ≤ (4 / 3 : ℝ) * S_k ^ 2 := by
      have h1 := pow_le_pow_left₀ hR_pos.le hR_ub 2
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)] at h1
      linarith
    calc (boundaryHausdorffMeasure P (vertexVoronoiCell P (by decide) w)).toReal
        ≤ (boundaryHausdorffMeasure P
            (Metric.closedBall (vertexBoundaryPoint P (by decide) w) R)).toReal := hmono
      _ ≤ Real.pi * vertexSolidAngleDensity P (by decide) w * R ^ 2 := hcone
      _ ≤ Real.pi * 1 * ((4 / 3 : ℝ) * S_k ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hθ1 Real.pi_pos.le) hR2
            (sq_nonneg R) (by positivity)
      _ = (4 * Real.pi / 3) * S_k ^ 2 := by ring
  -- Pure scalar cosine-law helper (keeps `icosahedronMesh` / `icoSMin` out of `nlinarith`):
  have hcos_law_scalar : ∀ {s a b c inp : ℝ},
      0 ≤ s → 2 * s ≤ a → a ≤ (64 / 25 : ℝ) * s →
      2 * s ≤ b → b ≤ (64 / 25 : ℝ) * s → 2 * s ≤ c →
      2 * inp = a ^ 2 + b ^ 2 - c ^ 2 →
      inp ≤ (7 / 10 : ℝ) * (a * b) := by
    intro s a b c inp hs ha1 ha2 hb1 hb2 hc1 hlaw
    have hc2_ge : (2 * s) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hc1 2
    have hid : (7 / 5 : ℝ) * (a * b) - (a ^ 2 + b ^ 2 - 4 * s ^ 2) =
        (212 / 3125 : ℝ) * s ^ 2 +
          ((64 / 25 : ℝ) * s - a) * (a - 2 * s) +
          ((64 / 25 : ℝ) * s - b) * (b - 2 * s) +
          (122 / 125 : ℝ) * s * ((64 / 25 : ℝ) * s - a) +
          (122 / 125 : ℝ) * s * ((64 / 25 : ℝ) * s - b) +
          (7 / 5 : ℝ) * ((64 / 25 : ℝ) * s - a) * ((64 / 25 : ℝ) * s - b) := by ring
    have hu : 0 ≤ (64 / 25 : ℝ) * s - a := sub_nonneg.mpr ha2
    have hv : 0 ≤ (64 / 25 : ℝ) * s - b := sub_nonneg.mpr hb2
    have hx : 0 ≤ a - 2 * s := sub_nonneg.mpr ha1
    have hy : 0 ≤ b - 2 * s := sub_nonneg.mpr hb1
    have hnn : 0 ≤ (7 / 5 : ℝ) * (a * b) - (a ^ 2 + b ^ 2 - 4 * s ^ 2) := by
      rw [hid]; positivity
    have h4s : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
    linarith
  -- 2. Acute triangle angle & altitude lower bounds on every mesh triangle `t : M.Tri`:
  --    `cos θ ≤ 1423 / 2048 < 7 / 10`, `sin θ > 71 / 100`, opposite-edge dist `≥ (71/50) * s_k`.
  have htri_angle_alt : ∀ (t : M.Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
      let v_p := M.pos (M.triVert t r)
      let w₁ := M.pos (M.triVert t i)
      let w₂ := M.pos (M.triVert t j)
      let a := ‖w₁ - v_p‖
      let b := ‖w₂ - v_p‖
      2 * s_k ≤ a ∧ a ≤ 2 * S_k ∧
      2 * s_k ≤ b ∧ b ≤ 2 * S_k ∧
      (71 / 100 : ℝ) ^ 2 * (a ^ 2 * b ^ 2) ≤ a ^ 2 * b ^ 2 - ⟪w₁ - v_p, w₂ - v_p⟫ ^ 2 ∧
      ∀ y ∈ segment ℝ w₁ w₂, (71 / 50 : ℝ) * s_k ≤ ‖y - v_p‖ := by
    intro t i j r hir hjr hij v_p w₁ w₂ a b
    have hc_a := hchords t i r hir
    have hc_b := hchords t j r hjr
    have hc_c := hchords t i j hij
    set c := ‖w₁ - w₂‖
    have ha_lo : 2 * s_k ≤ a := by linarith [hc_a.1]
    have ha_hi : a ≤ 2 * S_k := by linarith [hc_a.2]
    have hb_lo : 2 * s_k ≤ b := by linarith [hc_b.1]
    have hb_hi : b ≤ 2 * S_k := by linarith [hc_b.2]
    have hc_lo : 2 * s_k ≤ c := by linarith [hc_c.1]
    have hc_hi : c ≤ 2 * S_k := by linarith [hc_c.2]
    have hc_pos : 0 < c := (by positivity : 0 < 2 * s_k).trans_le hc_lo
    -- Law of cosines `2 * ⟪w₁ - v_p, w₂ - v_p⟫ = a ^ 2 + b ^ 2 - c ^ 2`:
    have hlaw : 2 * ⟪w₁ - v_p, w₂ - v_p⟫ = a ^ 2 + b ^ 2 - c ^ 2 := by
      have hdiff : w₁ - w₂ = (w₁ - v_p) - (w₂ - v_p) := by abel
      have hnsq : c ^ 2 = a ^ 2 - 2 * ⟪w₁ - v_p, w₂ - v_p⟫ + b ^ 2 := by
        dsimp only [c, a, b]
        rw [hdiff, norm_sub_sq_real]
      linarith
    have hin_pos : 0 < ⟪w₁ - v_p, w₂ - v_p⟫ := (hac_all t i j r hir hjr hij).2.1
    have hin_le_7_10 : ⟪w₁ - v_p, w₂ - v_p⟫ ≤ (7 / 10 : ℝ) * (a * b) :=
      hcos_law_scalar hs_pos.le ha_lo (by linarith [ha_hi, hS_lt_rho])
        hb_lo (by linarith [hb_hi, hS_lt_rho]) hc_lo hlaw
    have hsin_sq_scalar : ∀ {x y inp : ℝ}, 0 ≤ inp → inp ≤ (7 / 10 : ℝ) * (x * y) →
        (71 / 100 : ℝ) ^ 2 * (x ^ 2 * y ^ 2) ≤ x ^ 2 * y ^ 2 - inp ^ 2 := by
      intro x y inp hinp0 hinp_le
      have hsq : inp ^ 2 ≤ ((7 / 10 : ℝ) * (x * y)) ^ 2 := pow_le_pow_left₀ hinp0 hinp_le 2
      have hcmp : ((71 / 100 : ℝ) ^ 2 + (7 / 10 : ℝ) ^ 2) * (x ^ 2 * y ^ 2) ≤
          1 * (x ^ 2 * y ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (sq_nonneg x) (sq_nonneg y))
      have hmul : ((7 / 10 : ℝ) * (x * y)) ^ 2 = (7 / 10 : ℝ) ^ 2 * (x ^ 2 * y ^ 2) := by ring
      linarith
    have hgram_lb : (71 / 100 : ℝ) ^ 2 * (a ^ 2 * b ^ 2) ≤
        a ^ 2 * b ^ 2 - ⟪w₁ - v_p, w₂ - v_p⟫ ^ 2 :=
      hsin_sq_scalar hin_pos.le hin_le_7_10
    refine ⟨ha_lo, ha_hi, hb_lo, hb_hi, hgram_lb, ?_⟩
    -- Opposite-edge altitude: complete the square along `y = w₁ + α • (w₂ - w₁)`:
    intro y hy_seg
    rw [segment_eq_image] at hy_seg
    obtain ⟨α, _, rfl⟩ := hy_seg
    have hrew_y : ((1 - α) • w₁ + α • w₂) - v_p = (w₁ - v_p) + α • (w₂ - w₁) := by module
    have hin_i_pos : 0 < ⟪v_p - w₁, w₂ - w₁⟫ := (hac_all t r j i hir.symm hij.symm hjr.symm).2.1
    have hlaw_i : 2 * ⟪v_p - w₁, w₂ - w₁⟫ = a ^ 2 + c ^ 2 - b ^ 2 := by
      have h1 : v_p - w₂ = (v_p - w₁) - (w₂ - w₁) := by abel
      have hnsq : b ^ 2 = ‖v_p - w₁‖ ^ 2 - 2 * ⟪v_p - w₁, w₂ - w₁⟫ + ‖w₂ - w₁‖ ^ 2 := by
        have hb' : b = ‖v_p - w₂‖ := norm_sub_rev w₂ v_p
        rw [hb', h1, norm_sub_sq_real]
      have ha' : ‖v_p - w₁‖ = a := norm_sub_rev v_p w₁
      have hc' : ‖w₂ - w₁‖ = c := norm_sub_rev w₂ w₁
      rw [ha', hc'] at hnsq
      linarith
    have hin_i_le : ⟪v_p - w₁, w₂ - w₁⟫ ≤ (7 / 10 : ℝ) * (a * c) :=
      hcos_law_scalar hs_pos.le ha_lo (by linarith [ha_hi, hS_lt_rho])
        hc_lo (by linarith [hc_hi, hS_lt_rho]) hb_lo hlaw_i
    have hsin_i : (71 / 100 : ℝ) ^ 2 * (a ^ 2 * c ^ 2) ≤
        a ^ 2 * c ^ 2 - ⟪v_p - w₁, w₂ - w₁⟫ ^ 2 :=
      hsin_sq_scalar hin_i_pos.le hin_i_le
    have hsq_alt : ((71 / 50 : ℝ) * s_k) ^ 2 ≤ ‖(w₁ - v_p) + α • (w₂ - w₁)‖ ^ 2 := by
      have hnorm_c : ‖w₂ - w₁‖ = c := norm_sub_rev w₂ w₁
      have hin_neg : ⟪w₁ - v_p, w₂ - w₁⟫ = -⟪v_p - w₁, w₂ - w₁⟫ := by
        rw [← neg_sub v_p w₁, inner_neg_left]
      have hnsq : ‖(w₁ - v_p) + α • (w₂ - w₁)‖ ^ 2 =
          a ^ 2 - 2 * α * ⟪v_p - w₁, w₂ - w₁⟫ + α ^ 2 * c ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hnorm_c, mul_pow, sq_abs,
          inner_smul_right, hin_neg]
        dsimp only [a]; ring
      have hcomp : c ^ 2 * (a ^ 2 - 2 * α * ⟪v_p - w₁, w₂ - w₁⟫ + α ^ 2 * c ^ 2) =
          (α * c ^ 2 - ⟪v_p - w₁, w₂ - w₁⟫) ^ 2 +
            (a ^ 2 * c ^ 2 - ⟪v_p - w₁, w₂ - w₁⟫ ^ 2) := by ring
      have ha2_ge : (2 * s_k) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha_lo 2
      have hmul_c2 : c ^ 2 * ((71 / 50 : ℝ) * s_k) ^ 2 ≤
          c ^ 2 * ‖(w₁ - v_p) + α • (w₂ - w₁)‖ ^ 2 := by
        rw [hnsq, hcomp]
        have h1 : c ^ 2 * ((71 / 50 : ℝ) * s_k) ^ 2 =
            (71 / 100 : ℝ) ^ 2 * ((2 * s_k) ^ 2 * c ^ 2) := by ring
        have h2 : (71 / 100 : ℝ) ^ 2 * ((2 * s_k) ^ 2 * c ^ 2) ≤
            (71 / 100 : ℝ) ^ 2 * (a ^ 2 * c ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ha2_ge (sq_nonneg c)) (by norm_num)
        have hsq_nn := sq_nonneg (α * c ^ 2 - ⟪v_p - w₁, w₂ - w₁⟫)
        linarith
      exact le_of_mul_le_mul_left hmul_c2 (sq_pos_of_pos hc_pos)
    rw [hrew_y]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_alt
  -- 3. Vertex separation `dist v_bd u_bd ≥ (71 / 50) * s_k` for all `u ≠ v`:
  have hsep_ge : ∀ {v u : P.Vertex}, u ≠ v →
      (71 / 50 : ℝ) * s_k ≤
        dist (vertexBoundaryPoint P (by decide) v) (vertexBoundaryPoint P (by decide) u) := by
    intro v u huv
    set v_bd := vertexBoundaryPoint P (by decide) v
    set u_bd := vertexBoundaryPoint P (by decide) u
    by_cases hu_act : ∃ F ∈ activeFacets P v, u.1 ∈ F.carrier
    · -- `u` lies in an active triangle `F = eF t` containing `v`:
      obtain ⟨F, hFa, huF⟩ := hu_act
      let t := eF.symm F
      have hFt : eF t = F := Equiv.apply_symm_apply eF F
      have hvF : v.1 ∈ F.carrier := (mem_activeFacets_iff P v F).mp hFa
      have hv_mem_t : v.1 ∈ Set.range (fun i : Fin 3 ↦ M.pos (M.triVert t i)) := by
        have hv_verts : v ∈ F.vertices := (F.mem_vertices_iff v).mpr hvF
        rw [← (heF t).2, hFt]
        exact ⟨v, hv_verts, rfl⟩
      have hu_mem_t : u.1 ∈ Set.range (fun i : Fin 3 ↦ M.pos (M.triVert t i)) := by
        have hu_verts : u ∈ F.vertices := (F.mem_vertices_iff u).mpr huF
        rw [← (heF t).2, hFt]
        exact ⟨u, hu_verts, rfl⟩
      obtain ⟨r, hr_v⟩ := hv_mem_t
      obtain ⟨i, hi_u⟩ := hu_mem_t
      have hir : i ≠ r := fun h ↦ huv (Subtype.ext (hi_u.symm.trans (h ▸ hr_v)))
      have hchord := (hchords t i r hir).1
      have hnorm_uv : 2 * s_k ≤ ‖u.1 - v.1‖ := by
        rw [← hi_u, ← hr_v]; linarith
      have hd_ge_norm : ‖u.1 - v.1‖ ≤ dist v_bd u_bd := by
        have h1 := (BoundaryPoint.lipschitzWith_one_val P).dist_le_mul u_bd v_bd
        rw [NNReal.coe_one, one_mul, dist_comm u_bd v_bd] at h1
        simpa [v_bd, u_bd, vertexBoundaryPoint, dist_eq_norm] using h1
      linarith
    · -- `u` lies outside all active facets of `v`: every frontier path crosses an opposite edge!
      push Not at hu_act
      rw [BoundaryPoint.boundaryDist_eq_intrinsicEDist_toReal (by decide : 2 ≤ 3) v_bd u_bd]
      have hed_ge : ENNReal.ofReal ((71 / 50 : ℝ) * s_k) ≤
          TauCeti.intrinsicEDist v_bd.toFrontier u_bd.toFrontier := by
        rw [TauCeti.le_intrinsicEDist_iff]
        intro γ
        let U_star : Set ↥(frontier P.carrier) :=
          {z | ∃ F ∈ activeFacets P v, z.1 ∈ F.carrier}
        let U_out : Set ↥(frontier P.carrier) :=
          {z | ∃ G ∈ P.facets, G ∉ activeFacets P v ∧ z.1 ∈ G.carrier}
        have hU_star_closed : IsClosed U_star := by
          have heq : U_star = ⋃ F ∈ activeFacets P v, Subtype.val ⁻¹' F.carrier := by
            ext z; simp [U_star]
          rw [heq]
          exact isClosed_biUnion_finset fun F _ ↦ F.isClosed.preimage continuous_subtype_val
        have hU_out_closed : IsClosed U_out := by
          have heq : U_out = ⋃ G ∈ P.facets.filter (· ∉ activeFacets P v),
              Subtype.val ⁻¹' G.carrier := by
            ext z; simp [U_out, and_assoc]
          rw [heq]
          exact isClosed_biUnion_finset fun G _ ↦ G.isClosed.preimage continuous_subtype_val
        have hcover_fr : (Set.univ : Set (unitInterval)) ⊆
            (γ ⁻¹' U_star) ∪ (γ ⁻¹' U_out) := by
          intro τ _
          let z_euc : Euc 3 := (γ τ).1
          have hmem : z_euc ∈ frontier P.carrier := (γ τ).2
          rw [P.frontier_eq_biUnion_facets] at hmem
          obtain ⟨F, hFP, hzF⟩ := Set.mem_iUnion₂.mp hmem
          by_cases hFa : F ∈ activeFacets P v
          · exact Or.inl ⟨F, hFa, hzF⟩
          · exact Or.inr ⟨F, hFP, hFa, hzF⟩
        have h0_star : (0 : unitInterval) ∈ Set.univ ∩ (γ ⁻¹' U_star) := by
          refine ⟨mem_univ _, ?_⟩
          rw [Set.mem_preimage, γ.source]
          let z_euc : Euc 3 := v_bd.1
          have hmem : z_euc ∈ frontier P.carrier := v_bd.mem_frontier
          rw [P.frontier_eq_biUnion_facets] at hmem
          obtain ⟨F, _, hvF⟩ := Set.mem_iUnion₂.mp hmem
          exact ⟨F, (mem_activeFacets_iff P v F).mpr hvF, hvF⟩
        have h1_out : (1 : unitInterval) ∈ Set.univ ∩ (γ ⁻¹' U_out) := by
          refine ⟨mem_univ _, ?_⟩
          rw [Set.mem_preimage, γ.target]
          let z_euc : Euc 3 := u_bd.1
          have hmem : z_euc ∈ frontier P.carrier := u_bd.mem_frontier
          rw [P.frontier_eq_biUnion_facets] at hmem
          obtain ⟨G, hGP, huG⟩ := Set.mem_iUnion₂.mp hmem
          exact ⟨G, hGP, fun hGa ↦ hu_act G hGa huG, huG⟩
        have hinter_ne := isPreconnected_closed_iff.mp isPreconnected_univ
          (γ ⁻¹' U_star) (γ ⁻¹' U_out)
          (hU_star_closed.preimage γ.continuous) (hU_out_closed.preimage γ.continuous)
          hcover_fr ⟨0, h0_star⟩ ⟨1, h1_out⟩
        obtain ⟨τ_star, _, ⟨F, hFa, hyF⟩, ⟨G, _, hG_not, hyG⟩⟩ := hinter_ne
        set y := (γ τ_star).1
        -- `y ∈ F ∩ G` with `v ∈ F` and `v ∉ G` lies on the opposite edge of `F`!
        let t := eF.symm F
        have hFt : eF t = F := Equiv.apply_symm_apply eF F
        have hvF : v.1 ∈ F.carrier := (mem_activeFacets_iff P v F).mp hFa
        have hv_mem_t : v.1 ∈ Set.range (fun i : Fin 3 ↦ M.pos (M.triVert t i)) := by
          have hv_verts : v ∈ F.vertices := (F.mem_vertices_iff v).mpr hvF
          rw [← (heF t).2, hFt]
          exact ⟨v, hv_verts, rfl⟩
        obtain ⟨r, hr_v⟩ := hv_mem_t
        dsimp only at hr_v
        have hy_conv : y ∈ convexHull ℝ (Set.range fun i : Fin 3 ↦ M.pos (M.triVert t i)) := by
          rwa [← (heF t).1, hFt]
        rw [convexHull_range_eq_exists_affineCombination] at hy_conv
        obtain ⟨s_fin, w_bary, hw_nn, hw_sum, hy_bary⟩ := hy_conv
        let β : Fin 3 → ℝ := fun i ↦ if i ∈ s_fin then w_bary i else 0
        have hβ_nn : ∀ i : Fin 3, 0 ≤ β i := fun i ↦ by
          dsimp only [β]; split_ifs with hi; exact hw_nn i hi; exact le_rfl
        have hβ_sum : ∑ i : Fin 3, β i = 1 := by
          dsimp only [β]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
          exact hw_sum
        have hy_sum : y = ∑ i : Fin 3, β i • M.pos (M.triVert t i) := by
          rw [← hy_bary, Finset.affineCombination_eq_linear_combination s_fin _ _ hw_sum]
          dsimp only [β]
          rw [← Finset.sum_subset (Finset.subset_univ s_fin)]
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          · intro i _ hi; simp [hi]
        -- Since `G` is exposed by `facetNormal P G` and `v.1 ∉ G.carrier`, `β r = 0`:
        have hβr_zero : β r = 0 := by
          by_contra hβr_ne
          have hβr_pos : 0 < β r := lt_of_le_of_ne (hβ_nn r) (Ne.symm hβr_ne)
          have hv_not_G : v.1 ∉ G.carrier := fun hvG ↦
            hG_not ((mem_activeFacets_iff P v G).mpr hvG)
          have hv_lt : ⟪facetNormal P G, v.1 - boundaryCenter P⟫ < facetSupport P G := by
            refine lt_of_le_of_ne (inner_facetNormal_le_on_carrier P G v.2.1) fun heq ↦ hv_not_G ?_
            obtain ⟨y₀, hy₀⟩ := G.nonempty
            have hu_norm : ‖facetNormal P G‖ = 1 := norm_facetNormal P G
            have hu_ne : facetNormal P G ≠ 0 := fun h ↦ by simp [h] at hu_norm
            have hvspan_le : vectorSpan ℝ G.carrier ≤ (ℝ ∙ facetNormal P G)ᗮ := by
              rw [vectorSpan_eq_span_vsub_set_right ℝ hy₀, Submodule.span_le]
              rintro _ ⟨z, hz, rfl⟩
              dsimp only
              rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub]
              have hz1 := inner_facetNormal_eq_on_facet P G hz
              have hy01 := inner_facetNormal_eq_on_facet P G hy₀
              have hsub : z - y₀ = (z - boundaryCenter P) - (y₀ - boundaryCenter P) := by abel
              rw [hsub, inner_sub_right, hz1, hy01, sub_self]
            have hdim1 : finrank ℝ (vectorSpan ℝ G.carrier) = 3 - 1 := by
              have := G.finrank_add_one; omega
            have hdim2 : finrank ℝ (ℝ ∙ facetNormal P G)ᗮ = 3 - 1 := by
              have h1 := (ℝ ∙ facetNormal P G).finrank_add_finrank_orthogonal
              rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at h1
              omega
            have hvspan_eq : vectorSpan ℝ G.carrier = (ℝ ∙ facetNormal P G)ᗮ :=
              Submodule.eq_of_le_of_finrank_eq hvspan_le (hdim1.trans hdim2.symm)
            have hdiff_orth : v.1 -ᵥ y₀ ∈ (affineSpan ℝ G.carrier).direction := by
              rw [direction_affineSpan, hvspan_eq,
                Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub]
              have hy01 := inner_facetNormal_eq_on_facet P G hy₀
              have hsub : v.1 - y₀ = (v.1 - boundaryCenter P) - (y₀ - boundaryCenter P) := by abel
              rw [hsub, inner_sub_right, heq, hy01, sub_self]
            have hv_aff : v.1 ∈ affineSpan ℝ G.carrier := by
              have hvadd := AffineSubspace.vadd_mem_of_mem_direction hdiff_orth
                (subset_affineSpan ℝ G.carrier hy₀)
              rwa [vsub_vadd] at hvadd
            obtain ⟨ℓ, hℓ⟩ := G.isExposed G.nonempty
            have hy₀_mem : y₀ ∈ {z ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy₀
            have hℓ_on : Set.EqOn ℓ.toLinearMap.toAffineMap
                (AffineMap.const ℝ (Euc 3) (ℓ y₀)) G.carrier := fun z hz ↦ by
              have hz_mem : z ∈ {x ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ x} := hℓ ▸ hz
              exact le_antisymm (hy₀_mem.2 z hz_mem.1) (hz_mem.2 y₀ hy₀_mem.1)
            have hℓ_v : ℓ v.1 = ℓ y₀ := AffineMap.eqOn_affineSpan hℓ_on hv_aff
            rw [hℓ]
            exact ⟨v.2.1, fun w hw ↦ (hy₀_mem.2 w hw).trans_eq hℓ_v.symm⟩
          have hy_eq : ⟪facetNormal P G, y - boundaryCenter P⟫ = facetSupport P G :=
            inner_facetNormal_eq_on_facet P G hyG
          have hall_le : ∀ i : Fin 3,
              ⟪facetNormal P G, M.pos (M.triVert t i) - boundaryCenter P⟫ ≤ facetSupport P G := by
            intro i
            have hi_mem : M.pos (M.triVert t i) ∈ P.carrier := by
              refine F.subset_carrier ?_
              rw [← hFt, (heF t).1]
              exact subset_convexHull ℝ _ ⟨i, rfl⟩
            exact inner_facetNormal_le_on_carrier P G hi_mem
          have hy_sub : y - boundaryCenter P =
              ∑ i : Fin 3, β i • (M.pos (M.triVert t i) - boundaryCenter P) := by
            rw [hy_sum]
            simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hβ_sum, one_smul]
          have hstrict_sum :
              ⟪facetNormal P G, y - boundaryCenter P⟫ <
                ∑ i : Fin 3, β i * facetSupport P G := by
            rw [hy_sub, inner_sum]
            refine Finset.sum_lt_sum
              (fun i _ ↦ by
                rw [inner_smul_right]
                exact mul_le_mul_of_nonneg_left (hall_le i) (hβ_nn i))
              ⟨r, Finset.mem_univ r, ?_⟩
            rw [inner_smul_right, hr_v]
            exact mul_lt_mul_of_pos_left hv_lt hβr_pos
          rw [← Finset.sum_mul, hβ_sum, one_mul] at hstrict_sum
          linarith
        -- With `β r = 0`, `y` lies on `segment ℝ (pos (nextFin3 r)) (pos (prevFin3 r))`:
        have hy_seg : y ∈ segment ℝ (M.pos (M.triVert t (nextFin3 r)))
            (M.pos (M.triVert t (prevFin3 r))) := by
          have hcyc_3 : ∀ f : Fin 3 → Euc 3,
              (∑ i : Fin 3, f i) = f r + f (nextFin3 r) + f (prevFin3 r) := fun f ↦ by
            rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) r with rfl | rfl | rfl
            · rw [Fin.sum_univ_three]; rfl
            · rw [Fin.sum_univ_three]; dsimp only [nextFin3, prevFin3]; abel
            · rw [Fin.sum_univ_three]; dsimp only [nextFin3, prevFin3]; abel
          have hcyc_R : ∀ f : Fin 3 → ℝ,
              (∑ i : Fin 3, f i) = f r + f (nextFin3 r) + f (prevFin3 r) := fun f ↦ by
            rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) r with rfl | rfl | rfl
            · rw [Fin.sum_univ_three]; rfl
            · rw [Fin.sum_univ_three]; dsimp only [nextFin3, prevFin3]; ring
            · rw [Fin.sum_univ_three]; dsimp only [nextFin3, prevFin3]; ring
          rw [hcyc_R] at hβ_sum
          rw [hβr_zero, zero_add] at hβ_sum
          rw [hy_sum, hcyc_3, hβr_zero, zero_smul, zero_add]
          exact ⟨β (nextFin3 r), β (prevFin3 r), hβ_nn _, hβ_nn _, hβ_sum, rfl⟩
        have hnr : nextFin3 r ≠ r := (by decide : ∀ x : Fin 3, nextFin3 x ≠ x) r
        have hpr : prevFin3 r ≠ r := (by decide : ∀ x : Fin 3, prevFin3 x ≠ x) r
        have hnp : nextFin3 r ≠ prevFin3 r := (by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) r
        have halt_y := (htri_angle_alt t (nextFin3 r) (prevFin3 r) r hnr hpr hnp).2.2.2.2.2 y hy_seg
        rw [hr_v] at halt_y
        have hed_var : edist (γ 0) (γ τ_star) ≤ eVariationOn γ Set.univ :=
          eVariationOn.edist_le γ (mem_univ 0) (mem_univ τ_star)
        have hed_yv : ENNReal.ofReal ((71 / 50 : ℝ) * s_k) ≤ edist (γ 0) (γ τ_star) := by
          rw [γ.source, edist_dist, Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
          exact ENNReal.ofReal_le_ofReal halt_y
        exact hed_yv.trans hed_var
      exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
        (ENNReal.toReal_mono (intrinsicEDist_frontier_ne_top P (by decide) _ _) hed_ge)
  exact ⟨hcell_ub, htri_angle_alt, hsep_ge⟩

/-- **Uniform Bounded Voronoi Mass Ratio on Dyadic Geodesic Icosahedra (`L2067`, `L2125–2132`)**:
for every $k \in \mathbb{N}$ (in particular every $k \ge 1$), the Voronoi cell-mass ratio
`voronoiMassRatio (geodesicIcosahedron k) (by decide)` is strictly less than $8.2$. -/
theorem voronoiMassRatio_geodesicIcosahedron_lt (k : ℕ) :
    voronoiMassRatio (geodesicIcosahedron k) (by decide) < 82 / 10 := by
  set P := geodesicIcosahedron k
  set M := icosahedronMesh k
  obtain ⟨_, _, _, hverts_eq, _, _, ⟨eF, heF⟩, _, _, _, _, _, _, _⟩ :=
    geodesicIcosahedron_structure k
  obtain ⟨hs_pos, hs_le_S, _, _, hrho_lt32, _, _⟩ := icoRec_bounds_and_mesh_halfChords k
  obtain ⟨hcell_ub, htri_angle_alt, hsep_ge⟩ := geodesicIcosahedron_voronoiCell_upper_and_sep k
  set s_k := icoSMin k
  set S_k := icoSMax k
  have hS_pos : 0 < S_k := hs_pos.trans_le hs_le_S
  have hS_lt_rho : S_k < (32 / 25 : ℝ) * s_k := (div_lt_iff₀ hs_pos).mp hrho_lt32
  -- 4. Lower bound on every Voronoi cell `(boundaryHausdorffMeasure P A_v).toReal`:
  --    in each of the `≥ 5` active triangles `F` containing `v`, inscribe the corner triangle of
  --    side `r₀ = (71 / 100) * s_k`!
  set r₀ := (71 / 100 : ℝ) * s_k
  have hr₀_pos : 0 < r₀ := by positivity
  have hcell_lb : ∀ v : P.Vertex,
      5 * ((1519 / 3200 : ℝ) * ((71 / 100 : ℝ) ^ 3 * s_k ^ 2)) ≤
        (boundaryHausdorffMeasure P (vertexVoronoiCell P (by decide) v)).toReal := by
    intro v
    let v_euc : Euc 3 := v.1
    have hv_in : v_euc ∈ P.vertices := v.2
    rw [hverts_eq] at hv_in
    obtain ⟨v_m, hv_m⟩ := hv_in
    -- Identify the set of triangles `T_v` of `M` incident to `v_m`:
    let T_v : Finset M.Tri := Finset.univ.filter fun t : M.Tri ↦ ∃ r : Fin 3, M.triVert t r = v_m
    have hcard_Tv : 5 ≤ T_v.card := by
      let P_v : Finset (M.Tri × Fin 3) :=
        Finset.univ.filter fun p : M.Tri × Fin 3 ↦ M.triVert p.1 p.2 = v_m
      have himg : P_v.image Prod.fst = T_v := by
        ext t
        simp [P_v, T_v]
      have hinj_fst : Set.InjOn Prod.fst (P_v : Set (M.Tri × Fin 3)) := by
        rintro ⟨t₁, r₁⟩ h1 ⟨t₂, r₂⟩ h2 ht
        dsimp only at ht
        subst ht
        have hr1 : M.triVert t₁ r₁ = v_m := (Finset.mem_filter.mp h1).2
        have hr2 : M.triVert t₁ r₂ = v_m := (Finset.mem_filter.mp h2).2
        exact Prod.ext rfl (M.basic_props.1 t₁ (hr1.trans hr2.symm))
      rw [← himg, Finset.card_image_of_injOn hinj_fst]
      exact M.vert_deg_ge_five v_m
    -- For each `t ∈ T_v`, `eF t ∈ P.facets` and `A_v ∩ facetSet P (eF t)` contains the affine
    -- corner image of `{x : Euc 2 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1599 / 1600}`:
    have htri_lb : ∀ t ∈ T_v,
        ENNReal.ofReal ((1519 / 3200 : ℝ) * ((71 / 100 : ℝ) ^ 3 * s_k ^ 2)) ≤
          boundaryHausdorffMeasure P
            (vertexVoronoiCell P (by decide) v ∩ facetSet P (eF t)) := by
      intro t ht
      obtain ⟨r, hr_vm⟩ := (Finset.mem_filter.mp ht).2
      have hpos_r : M.pos (M.triVert t r) = v.1 := (congrArg M.pos hr_vm).trans hv_m
      set i := nextFin3 r
      set j := prevFin3 r
      have hir : i ≠ r := (by decide : ∀ x : Fin 3, nextFin3 x ≠ x) r
      have hjr : j ≠ r := (by decide : ∀ x : Fin 3, prevFin3 x ≠ x) r
      have hij : i ≠ j := (by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) r
      obtain ⟨ha_lo, _, hb_lo, _, hgram_lb, _⟩ := htri_angle_alt t i j r hir hjr hij
      set w₁ := M.pos (M.triVert t i)
      set w₂ := M.pos (M.triVert t j)
      set a := ‖w₁ - M.pos (M.triVert t r)‖
      set b := ‖w₂ - M.pos (M.triVert t r)‖
      have ha_pos : 0 < a := (by positivity : 0 < 2 * s_k).trans_le ha_lo
      have hb_pos : 0 < b := (by positivity : 0 < 2 * s_k).trans_le hb_lo
      set u₀ : Euc 3 := (r₀ / a) • (w₁ - v.1)
      set u₁ : Euc 3 := (r₀ / b) • (w₂ - v.1)
      have hu₀_norm : ‖u₀‖ = r₀ := by
        dsimp only [u₀]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr₀_pos ha_pos), ← hpos_r,
          show ‖w₁ - M.pos (M.triVert t r)‖ = a from rfl, div_mul_cancel₀ _ ha_pos.ne']
      have hu₁_norm : ‖u₁‖ = r₀ := by
        dsimp only [u₁]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr₀_pos hb_pos), ← hpos_r,
          show ‖w₂ - M.pos (M.triVert t r)‖ = b from rfl, div_mul_cancel₀ _ hb_pos.ne']
      let b2 := EuclideanSpace.basisFun (Fin 2) ℝ
      let L_lin : Euc 2 →ₗ[ℝ] Euc 3 :=
        (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.smulRight u₀ +
          (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.smulRight u₁
      let L_clm : Euc 2 →L[ℝ] Euc 3 := L_lin.toContinuousLinearMap
      let ψ : Euc 2 → Euc 3 := fun x ↦ v.1 + L_clm x
      have hψ_apply : ∀ x : Euc 2, ψ x = v.1 + x 0 • u₀ + x 1 • u₁ := fun x ↦ by
        simp [ψ, L_clm, L_lin, add_assoc]
      -- Gram determinant & `normDet` of `L_clm`:
      have hLb0 : L_lin (b2 0) = u₀ := by simp [L_lin, b2]
      have hLb1 : L_lin (b2 1) = u₁ := by simp [L_lin, b2]
      have hdet_gram : L_lin.normDet ^ 2 = r₀ ^ 4 - ⟪u₀, u₁⟫ ^ 2 := by
        have hsq := L_lin.normDet_sq_eq_det_gram b2
        simp only [RCLike.ofReal_real_eq_id, id] at hsq
        rw [hsq, Matrix.det_fin_two]
        simp only [Matrix.gram_apply, Fin.isValue, hLb0, hLb1,
          real_inner_self_eq_norm_sq, hu₀_norm, hu₁_norm, real_inner_comm u₀ u₁]
        ring
      have hdet_lb_sq : ((71 / 100 : ℝ) ^ 3 * s_k ^ 2) ^ 2 ≤ L_lin.normDet ^ 2 := by
        have hin_u : ⟪u₀, u₁⟫ = (r₀ ^ 2 / (a * b)) *
            ⟪w₁ - M.pos (M.triVert t r), w₂ - M.pos (M.triVert t r)⟫ := by
          dsimp only [u₀, u₁]
          rw [hpos_r, real_inner_smul_left, inner_smul_right]
          ring
        rw [hdet_gram, hin_u]
        have hrew : r₀ ^ 4 - ((r₀ ^ 2 / (a * b)) *
            ⟪w₁ - M.pos (M.triVert t r), w₂ - M.pos (M.triVert t r)⟫) ^ 2 =
            (r₀ ^ 4 / (a ^ 2 * b ^ 2)) *
              (a ^ 2 * b ^ 2 - ⟪w₁ - M.pos (M.triVert t r), w₂ - M.pos (M.triVert t r)⟫ ^ 2) := by
          field_simp [ha_pos.ne', hb_pos.ne']
        rw [hrew]
        have hmul := mul_le_mul_of_nonneg_left hgram_lb
          (div_nonneg (pow_nonneg hr₀_pos.le 4) (mul_nonneg (sq_nonneg a) (sq_nonneg b)))
        refine le_trans (le_of_eq ?_) hmul
        dsimp only [r₀]
        field_simp [ha_pos.ne', hb_pos.ne']
      have hdet_lb : (71 / 100 : ℝ) ^ 3 * s_k ^ 2 ≤ L_lin.normDet :=
        (sq_le_sq₀ (by positivity) L_lin.normDet_nonneg).mp hdet_lb_sq
      have hdet_pos : 0 < L_lin.normDet :=
        (by positivity : 0 < (71 / 100 : ℝ) ^ 3 * s_k ^ 2).trans_le hdet_lb
      have hL_inj : Function.Injective L_clm :=
        LinearMap.ker_eq_bot.mp
          (not_not.mp (mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hdet_pos.ne'))
      have hψ_inj : Function.Injective ψ := fun x₁ x₂ h ↦ hL_inj (add_left_cancel h)
      have hψ_fderiv : ∀ x : Euc 2, fderiv ℝ ψ x = L_clm := fun x ↦
        ((L_clm.hasFDerivAt (x := x)).const_add v.1).fderiv
      let S₂ : Set (Euc 2) := {x : Euc 2 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1599 / 1600}
      have hS₂_meas : MeasurableSet S₂ := by
        have h1 : IsClosed {x : Euc 2 | 0 ≤ x 0} :=
          isClosed_Ici.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous
        have h2 : IsClosed {x : Euc 2 | 0 ≤ x 1} :=
          isClosed_Ici.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
        have h3 : IsClosed {x : Euc 2 | x 0 + x 1 ≤ 1599 / 1600} :=
          isClosed_Iic.preimage
            ((EuclideanSpace.proj (0 : Fin 2)).continuous.add
              (EuclideanSpace.proj (1 : Fin 2)).continuous)
        exact (h1.inter (h2.inter h3)).measurableSet
      -- Show `ψ '' S₂ ⊆ BoundaryPoint.val '' (vertexVoronoiCell P _ v ∩ facetSet P (eF t))`:
      have himg_sub : ψ '' S₂ ⊆
          BoundaryPoint.val '' (vertexVoronoiCell P (by decide) v ∩ facetSet P (eF t)) := by
        rintro _ ⟨x, ⟨hx0, hx1, hx_sum⟩, rfl⟩
        have hc0_nn : 0 ≤ x 0 * (r₀ / a) := mul_nonneg hx0 (div_nonneg hr₀_pos.le ha_pos.le)
        have hc1_nn : 0 ≤ x 1 * (r₀ / b) := mul_nonneg hx1 (div_nonneg hr₀_pos.le hb_pos.le)
        have hr₀_div_a : r₀ / a ≤ 71 / 200 := by
          have : r₀ / (2 * s_k) = 71 / 200 := by dsimp [r₀]; field_simp [hs_pos.ne']; ring
          rw [← this]
          exact div_le_div_of_nonneg_left hr₀_pos.le (by positivity) ha_lo
        have hr₀_div_b : r₀ / b ≤ 71 / 200 := by
          have : r₀ / (2 * s_k) = 71 / 200 := by dsimp [r₀]; field_simp [hs_pos.ne']; ring
          rw [← this]
          exact div_le_div_of_nonneg_left hr₀_pos.le (by positivity) hb_lo
        have hcsum_le1 : x 0 * (r₀ / a) + x 1 * (r₀ / b) ≤ 1 := by
          linarith only [mul_le_mul_of_nonneg_left hr₀_div_a hx0,
            mul_le_mul_of_nonneg_left hr₀_div_b hx1, hx_sum]
        have hψ_F : ψ x ∈ (eF t).carrier := by
          rw [(heF t).1]
          have hcomb : ψ x =
              (1 - (x 0 * (r₀ / a) + x 1 * (r₀ / b))) • M.pos (M.triVert t r) +
                (x 0 * (r₀ / a)) • w₁ + (x 1 * (r₀ / b)) • w₂ := by
            rw [hψ_apply x]; dsimp only [u₀, u₁]; rw [hpos_r]; module
          rw [hcomb]
          let w_fn : Fin 3 → ℝ := fun idx ↦
            if idx = r then 1 - (x 0 * (r₀ / a) + x 1 * (r₀ / b))
            else if idx = i then x 0 * (r₀ / a)
            else x 1 * (r₀ / b)
          have hcyc_3 : ∀ f : Fin 3 → Euc 3,
              (∑ idx : Fin 3, f idx) = f r + f i + f j := fun f ↦ by
            dsimp only [i, j]
            rcases (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) r with rfl | rfl | rfl
            · rw [Fin.sum_univ_three]; rfl
            · rw [Fin.sum_univ_three]; dsimp only [nextFin3, prevFin3]; abel
            · rw [Fin.sum_univ_three]; dsimp only [nextFin3, prevFin3]; abel
          have hcyc_R : ∀ f : Fin 3 → ℝ,
              (∑ idx : Fin 3, f idx) = f r + f i + f j := fun f ↦ by
            dsimp only [i, j]
            rcases (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) r with rfl | rfl | rfl
            · rw [Fin.sum_univ_three]; rfl
            · rw [Fin.sum_univ_three]; dsimp only [nextFin3, prevFin3]; ring
            · rw [Fin.sum_univ_three]; dsimp only [nextFin3, prevFin3]; ring
          have hw_r : w_fn r = 1 - (x 0 * (r₀ / a) + x 1 * (r₀ / b)) := by simp [w_fn]
          have hw_i : w_fn i = x 0 * (r₀ / a) := by simp [w_fn, hir]
          have hw_j : w_fn j = x 1 * (r₀ / b) := by simp [w_fn, hjr, hij.symm]
          have hsum_eq : (1 - (x 0 * (r₀ / a) + x 1 * (r₀ / b))) • M.pos (M.triVert t r) +
              (x 0 * (r₀ / a)) • w₁ + (x 1 * (r₀ / b)) • w₂ =
              ∑ idx : Fin 3, w_fn idx • M.pos (M.triVert t idx) := by
            rw [hcyc_3, hw_r, hw_i, hw_j]
          rw [hsum_eq]
          refine (convex_convexHull ℝ _).sum_mem ?_ ?_
            (fun idx _ ↦ subset_convexHull ℝ _ ⟨idx, rfl⟩)
          · intro idx _
            rcases (by decide : ∀ a_idx b_idx : Fin 3,
                a_idx = b_idx ∨ a_idx = nextFin3 b_idx ∨ a_idx = prevFin3 b_idx) idx r
              with rfl | h1 | h2
            · rw [hw_r]; linarith only [hcsum_le1]
            · change idx = i at h1; subst h1; rw [hw_i]; exact hc0_nn
            · change idx = j at h2; subst h2; rw [hw_j]; exact hc1_nn
          · rw [hcyc_R, hw_r, hw_i, hw_j]; ring
        let y_bd : BoundaryPoint P := ⟨ψ x, (eF t).subset_frontier hψ_F⟩
        have hy_dist_v :
            dist y_bd (vertexBoundaryPoint P (by decide) v) ≤ (1599 / 1600 : ℝ) * r₀ := by
          have hvF : v.1 ∈ (eF t).carrier := by
            rw [(heF t).1, ← hpos_r]
            exact subset_convexHull ℝ _ ⟨r, rfl⟩
          have hd_eq := facet_segment_boundaryDist_eq_norm P (by decide) (eF t)
            (x := y_bd) (y := vertexBoundaryPoint P (by decide) v) hψ_F hvF
          change dist y_bd (vertexBoundaryPoint P (by decide) v) = ‖ψ x - v.1‖ at hd_eq
          rw [hd_eq, hψ_apply x,
            show v.1 + x 0 • u₀ + x 1 • u₁ - v.1 = x 0 • u₀ + x 1 • u₁ by abel]
          calc ‖x 0 • u₀ + x 1 • u₁‖
              ≤ ‖x 0 • u₀‖ + ‖x 1 • u₁‖ := norm_add_le _ _
            _ = x 0 * r₀ + x 1 * r₀ := by
                rw [norm_smul (x 0) u₀, norm_smul (x 1) u₁, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg hx0, abs_of_nonneg hx1, hu₀_norm, hu₁_norm]
            _ = (x 0 + x 1) * r₀ := (add_mul _ _ _).symm
            _ ≤ (1599 / 1600 : ℝ) * r₀ := mul_le_mul_of_nonneg_right hx_sum hr₀_pos.le
        -- Strict Voronoi cell membership `y_bd ∈ vertexVoronoiCell P _ v`:
        have hy_vor : y_bd ∈ vertexVoronoiCell P (by decide) v := by
          have hstrict : ∀ idx_v : Fin (Fintype.card P.Vertex),
              idx_v ≠ Fintype.equivFin P.Vertex v →
              dist y_bd (vertexBoundaryEmbedding P (by decide) (Fintype.equivFin P.Vertex v)) <
                dist y_bd (vertexBoundaryEmbedding P (by decide) idx_v) := by
            intro idx_v hne
            set u := (Fintype.equivFin P.Vertex).symm idx_v
            have huv : u ≠ v := fun h ↦ hne (by subst h; simp [u])
            have hsep := hsep_ge huv
            have htri := dist_triangle (vertexBoundaryPoint P (by decide) v) y_bd
              (vertexBoundaryPoint P (by decide) u)
            rw [dist_comm (vertexBoundaryPoint P (by decide) v) y_bd] at htri
            rw [vertexBoundaryEmbedding_equivFin]
            change dist y_bd (vertexBoundaryPoint P (by decide) v) <
              dist y_bd (vertexBoundaryPoint P (by decide) u)
            have hr₀_two : 2 * r₀ = (71 / 50 : ℝ) * s_k := by dsimp [r₀]; ring
            linarith [hy_dist_v, hr₀_pos, hsep, htri, hr₀_two]
          refine ⟨fun idx_v ↦ ?_, fun idx_v hlt ↦ hstrict idx_v hlt.ne⟩
          by_cases h : idx_v = Fintype.equivFin P.Vertex v
          · subst h; exact le_rfl
          · exact (hstrict idx_v h).le
        exact ⟨y_bd, ⟨hy_vor, hψ_F⟩, rfl⟩
      rw [boundaryHausdorffMeasure_facet_subset_eq_euc P (by decide) (eF t) inter_subset_right]
      have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
        hS₂_meas (fun x _ ↦ (L_clm.hasFDerivAt (x := x)).const_add v.1 |>.differentiableAt)
        (fun x _ ↦ by rw [hψ_fderiv x]; exact hL_inj) hψ_inj.injOn
      have hconst_det : ∀ x ∈ S₂,
          ENNReal.ofReal ((fderiv ℝ ψ x).normDet) = ENNReal.ofReal L_lin.normDet := fun x _ ↦ by
        rw [hψ_fderiv x]; rfl
      rw [setLIntegral_congr_fun hS₂_meas hconst_det, setLIntegral_const,
        finrank_euclideanSpace_fin] at harea
      calc ENNReal.ofReal ((1519 / 3200 : ℝ) * ((71 / 100 : ℝ) ^ 3 * s_k ^ 2))
          = ENNReal.ofReal ((71 / 100 : ℝ) ^ 3 * s_k ^ 2) * ENNReal.ofReal (1519 / 3200 : ℝ) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
        _ ≤ ENNReal.ofReal L_lin.normDet * volume S₂ :=
            mul_le_mul (ENNReal.ofReal_le_ofReal hdet_lb) volume_stdSimplex2_ge
              zero_le zero_le
        _ = (μHE[2] : Measure (Euc 3)) (ψ '' S₂) := harea
        _ ≤ (μHE[2] : Measure (Euc 3))
              (BoundaryPoint.val '' (vertexVoronoiCell P (by decide) v ∩ facetSet P (eF t))) :=
            measure_mono himg_sub
    -- Sum `htri_lb` over `t ∈ T_v` (`eF '' T_v ⊆ P.facets`):
    have hsum_facets := boundaryHausdorffMeasure_apply_eq_sum_facets P (by decide)
      (vertexVoronoiCell P (by decide) v)
    have himg_Tv_sub : T_v.image eF ⊆ P.facets := fun F _ ↦ Finset.mem_univ F
    have hsum_ge : ENNReal.ofReal (5 * ((1519 / 3200 : ℝ) * ((71 / 100 : ℝ) ^ 3 * s_k ^ 2))) ≤
        boundaryHausdorffMeasure P (vertexVoronoiCell P (by decide) v) := by
      rw [hsum_facets]
      calc ENNReal.ofReal (5 * ((1519 / 3200 : ℝ) * ((71 / 100 : ℝ) ^ 3 * s_k ^ 2)))
          ≤ ENNReal.ofReal ((T_v.card : ℝ) *
              ((1519 / 3200 : ℝ) * ((71 / 100 : ℝ) ^ 3 * s_k ^ 2))) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
            exact_mod_cast hcard_Tv
        _ = ∑ _t ∈ T_v,
              ENNReal.ofReal ((1519 / 3200 : ℝ) * ((71 / 100 : ℝ) ^ 3 * s_k ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ∑ t ∈ T_v, boundaryHausdorffMeasure P
              (vertexVoronoiCell P (by decide) v ∩ facetSet P (eF t)) :=
            Finset.sum_le_sum htri_lb
        _ = ∑ F ∈ T_v.image eF, boundaryHausdorffMeasure P
              (vertexVoronoiCell P (by decide) v ∩ facetSet P F) :=
            (Finset.sum_image (f := fun F ↦ boundaryHausdorffMeasure P
              (vertexVoronoiCell P (by decide) v ∩ facetSet P F))
              fun _ _ _ _ h ↦ eF.injective h).symm
        _ ≤ ∑ F ∈ P.facets, boundaryHausdorffMeasure P
              (vertexVoronoiCell P (by decide) v ∩ facetSet P F) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_Tv_sub fun _ _ _ ↦ zero_le
    have hfin_v : boundaryHausdorffMeasure P (vertexVoronoiCell P (by decide) v) ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) (boundaryArea_lt_top P (by decide))).ne
    exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le (ENNReal.toReal_mono hfin_v hsum_ge)
  -- 5. Combine `hcell_ub` and `hcell_lb` to prove `voronoiMassRatio P _ < 82 / 10`:
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P (by decide)).ne' (boundaryArea_lt_top P (by decide)).ne
  have hmass_eq : ∀ w : P.Vertex,
      vertexVoronoiMass P (by decide) w * (boundaryArea P).toReal =
        (boundaryHausdorffMeasure P (vertexVoronoiCell P (by decide) w)).toReal := by
    intro w
    unfold vertexVoronoiMass
    rw [boundaryMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    field_simp [hA_pos.ne']
  obtain ⟨v_max, _, hv_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (vertexVoronoiMass P (by decide))
  obtain ⟨v_min, _, hv_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (vertexVoronoiMass P (by decide))
  have hmax_eq : maxVoronoiMass P (by decide) = vertexVoronoiMass P (by decide) v_max := hv_max
  have hmin_eq : minVoronoiMass P (by decide) = vertexVoronoiMass P (by decide) v_min := hv_min
  have hmin_pos : 0 < minVoronoiMass P (by decide) := minVoronoiMass_pos P (by decide)
  rw [voronoiMassRatio, div_lt_iff₀ hmin_pos]
  have hmul_A : maxVoronoiMass P (by decide) * (boundaryArea P).toReal <
      (82 / 10 : ℝ) * (minVoronoiMass P (by decide) * (boundaryArea P).toReal) := by
    rw [hmax_eq, hmin_eq, hmass_eq v_max, hmass_eq v_min]
    have hub := hcell_ub v_max
    have hlb := hcell_lb v_min
    have hpi_lt : Real.pi < (31416 : ℝ) / 10000 :=
      Real.pi_lt_d6.trans (by norm_num)
    have hS2_lt : S_k ^ 2 < (32 / 25 : ℝ) ^ 2 * s_k ^ 2 := by
      have h := pow_lt_pow_left₀ hS_lt_rho hS_pos.le two_ne_zero
      rwa [mul_pow] at h
    have hub' : (4 * Real.pi / 3) * S_k ^ 2 <
        (4 * ((31416 : ℝ) / 10000) / 3) * ((32 / 25 : ℝ) ^ 2 * s_k ^ 2) := by
      have h1 : (4 * Real.pi / 3) * S_k ^ 2 ≤ (4 * ((31416 : ℝ) / 10000) / 3) * S_k ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hpi_lt]) (sq_nonneg S_k)
      exact h1.trans_lt (mul_lt_mul_of_pos_left hS2_lt (by norm_num))
    have hnum_cmp : (4 * ((31416 : ℝ) / 10000) / 3) * (32 / 25 : ℝ) ^ 2 <
        (82 / 10 : ℝ) * (5 * ((1519 / 3200 : ℝ) * (71 / 100 : ℝ) ^ 3)) := by norm_num
    have hmul_sk : (4 * ((31416 : ℝ) / 10000) / 3) * ((32 / 25 : ℝ) ^ 2 * s_k ^ 2) <
        (82 / 10 : ℝ) * (5 * ((1519 / 3200 : ℝ) * ((71 / 100 : ℝ) ^ 3 * s_k ^ 2))) := by
      calc (4 * ((31416 : ℝ) / 10000) / 3) * ((32 / 25 : ℝ) ^ 2 * s_k ^ 2)
          = ((4 * ((31416 : ℝ) / 10000) / 3) * (32 / 25 : ℝ) ^ 2) * s_k ^ 2 := by ring
        _ < ((82 / 10 : ℝ) * (5 * ((1519 / 3200 : ℝ) * (71 / 100 : ℝ) ^ 3))) * s_k ^ 2 :=
            mul_lt_mul_of_pos_right hnum_cmp (sq_pos_of_pos hs_pos)
        _ = (82 / 10 : ℝ) * (5 * ((1519 / 3200 : ℝ) * ((71 / 100 : ℝ) ^ 3 * s_k ^ 2))) := by ring
    exact (hub.trans_lt (hub'.trans hmul_sk)).trans_le (mul_le_mul_of_nonneg_left hlb (by norm_num))
  exact lt_of_mul_lt_mul_right (by linarith [hmul_A]) hA_pos.le

/-! ### 5. Exact $S^2$ Cap Formula & Finite Witness $I_{32}$ (`L2066–2069`, `L2134–2147`) -/

/-- **Archimedes / Lambert Azimuthal Equal-Area Spherical Cap Formula on $S^2$ (`L2137`)**:
for every center `u₀ : RoundSphere 2 0 1`, total $2$-dimensional Hausdorff measure on $S^2$ is
`roundSphereMeasure 2 0 1 Set.univ = ENNReal.ofReal (4 * Real.pi)`, and for every radius
$\alpha \in (0, \pi]$,
$$\mathrm{vol}_{S^2}\bigl(B_{S^2}(u_0, \alpha)\bigr) = \sin^2(\alpha / 2).$$ -/
theorem unitSphereProbMeasure_dim3_ball_eq_sin_half_sq (u₀ : RoundSphere 2 0 1) :
    roundSphereMeasure 2 0 1 Set.univ = ENNReal.ofReal (4 * Real.pi) ∧
      ∀ {α : ℝ}, 0 < α → α ≤ Real.pi →
        unitSphereProbMeasure 3 (Metric.ball u₀ α) =
          ENNReal.ofReal (Real.sin (α / 2) ^ 2) := by
  let hiso := eucSuccEquiv 3 (by decide)
  let v₀ : Euc 3 := hiso u₀.val
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    simp [RoundSphere.val]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv₀_norm; exact zero_ne_one hv₀_norm
  set W := (ℝ ∙ v₀)ᗮ
  have hdim_W : finrank ℝ W = 2 := by
    have h1 := (ℝ ∙ v₀).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv₀_ne, finrank_euclideanSpace_fin] at h1
    change 1 + finrank ℝ W = 3 at h1
    omega
  let φ_W : Euc 2 ≃ₗᵢ[ℝ] W :=
    ((stdOrthonormalBasis ℝ W).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim_W))).symm
  let b2 := EuclideanSpace.basisFun (Fin 2) ℝ
  let w₀ : Euc 3 := (φ_W (b2 0) : Euc 3)
  let w₁ : Euc 3 := (φ_W (b2 1) : Euc 3)
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
    exact b2.orthonormal.1 0
  have hw₁_norm : ‖w₁‖ = 1 := by
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
    exact b2.orthonormal.1 1
  have hw₀₁ : ⟪w₀, w₁⟫ = 0 := by
    change ⟪(φ_W (b2 0) : W), (φ_W (b2 1) : W)⟫ = 0
    rw [LinearIsometryEquiv.inner_map_map]
    exact b2.orthonormal.2 (by decide)
  have hw₀v : ⟪w₀, v₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (φ_W (b2 0)).2
  have hw₁v : ⟪w₁, v₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (φ_W (b2 1)).2
  have hw₁₀ : ⟪w₁, w₀⟫ = 0 := by rw [real_inner_comm, hw₀₁]
  have hvw₀ : ⟪v₀, w₀⟫ = 0 := by rw [real_inner_comm, hw₀v]
  have hvw₁ : ⟪v₀, w₁⟫ = 0 := by rw [real_inner_comm, hw₁v]
  have hin_basis3 : ∀ a₀ a₁ c d₀ d₁ e : ℝ,
      ⟪a₀ • w₀ + a₁ • w₁ + c • v₀, d₀ • w₀ + d₁ • w₁ + e • v₀⟫ =
        a₀ * d₀ + a₁ * d₁ + c * e := fun a₀ a₁ c d₀ d₁ e ↦ by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hw₀_norm, hw₁_norm, hv₀_norm, hw₀₁, hw₁₀, hw₀v, hvw₀,
      hw₁v, hvw₁]
    ring
  have hnorm_sq_basis3 : ∀ a₀ a₁ c : ℝ,
      ‖a₀ • w₀ + a₁ • w₁ + c • v₀‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + c ^ 2 := fun a₀ a₁ c ↦ by
    rw [← real_inner_self_eq_norm_sq, hin_basis3]
    ring
  have hφ_expand : ∀ y : Euc 2, (φ_W y : Euc 3) = y 0 • w₀ + y 1 • w₁ := fun y ↦ by
    have hy_eq : y = y 0 • b2 0 + y 1 • b2 1 := by
      ext i; fin_cases i <;> simp [b2]
    conv_lhs => rw [hy_eq]
    rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
  -- Lambert azimuthal equal-area parameterization `lam : Euc 2 → Euc 3` on `Metric.ball 0 2`:
  let sq2 : Euc 2 → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
  have hsq2_eq_norm : ∀ x : Euc 2, sq2 x = ‖x‖ ^ 2 := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [sq2, Real.norm_eq_abs, sq_abs]
  let s_fn : Euc 2 → ℝ := fun x ↦ Real.sqrt (1 - (1 / 4 : ℝ) * sq2 x)
  let lam : Euc 2 → Euc 3 := fun x ↦
    (s_fn x * x 0) • w₀ + (s_fn x * x 1) • w₁ + (1 - (1 / 2 : ℝ) * sq2 x) • v₀
  have hs_pos_on : ∀ {x : Euc 2}, x ∈ Metric.ball (0 : Euc 2) 2 →
      0 < 1 - (1 / 4 : ℝ) * sq2 x ∧ 0 < s_fn x ∧ s_fn x ^ 2 = 1 - (1 / 4 : ℝ) * sq2 x := by
    intro x hx
    have hnorm_lt : ‖x‖ < 2 := by simpa [Metric.mem_ball] using hx
    have hsq_lt : sq2 x < 4 := by
      rw [hsq2_eq_norm]
      exact (pow_lt_pow_left₀ hnorm_lt (norm_nonneg x) two_ne_zero).trans_eq (by norm_num)
    have hrad : 0 < 1 - (1 / 4 : ℝ) * sq2 x := by linarith
    exact ⟨hrad, Real.sqrt_pos.mpr hrad, Real.sq_sqrt hrad.le⟩
  -- Derivative & unit Jacobian `normDet = 1` on `Metric.ball (0 : Euc 2) 2`:
  let p₀ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hlam_fderiv : ∀ x ∈ Metric.ball (0 : Euc 2) 2,
      DifferentiableAt ℝ lam x ∧
      Function.Injective (fderiv ℝ lam x) ∧
      (fderiv ℝ lam x).normDet = 1 := by
    intro x hx
    obtain ⟨hrad_pos, hs_pos, hs_sq⟩ := hs_pos_on hx
    set s := s_fn x
    let A₀ : Euc 3 :=
      (s - x 0 ^ 2 / (4 * s)) • w₀ + (-x 0 * x 1 / (4 * s)) • w₁ + (-x 0) • v₀
    let A₁ : Euc 3 :=
      (-x 0 * x 1 / (4 * s)) • w₀ + (s - x 1 ^ 2 / (4 * s)) • w₁ + (-x 1) • v₀
    let L_x : Euc 2 →L[ℝ] Euc 3 := p₀.smulRight A₀ + p₁.smulRight A₁
    have hp₀ : HasFDerivAt (fun y : Euc 2 ↦ y 0) p₀ x := p₀.hasFDerivAt
    have hp₁ : HasFDerivAt (fun y : Euc 2 ↦ y 1) p₁ x := p₁.hasFDerivAt
    have hsq2_d : HasFDerivAt sq2 ((2 * x 0) • p₀ + (2 * x 1) • p₁) x :=
      ((hp₀.pow 2).add (hp₁.pow 2)).congr_fderiv (by ext u; simp [p₀, p₁])
    have hrad_d : HasFDerivAt (fun y ↦ 1 - (1 / 4 : ℝ) * sq2 y)
        ((-x 0 / 2) • p₀ + (-x 1 / 2) • p₁) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub (hsq2_d.const_mul (1 / 4 : ℝ))).congr_fderiv
        (by ext u; simp [p₀, p₁]; ring)
    have hs_d : HasFDerivAt s_fn
        ((-x 0 / (4 * s)) • p₀ + (-x 1 / (4 * s)) • p₁) x :=
      (hrad_d.sqrt hrad_pos.ne').congr_fderiv
        (by ext u; simp [p₀, p₁, s, s_fn]; field_simp [hs_pos.ne']; ring)
    have hg₀ : HasFDerivAt (fun y ↦ s_fn y * y 0)
        ((s - x 0 ^ 2 / (4 * s)) • p₀ + (-x 0 * x 1 / (4 * s)) • p₁) x :=
      (hs_d.mul hp₀).congr_fderiv
        (by ext u; simp [p₀, p₁]; field_simp [hs_pos.ne']; ring)
    have hg₁ : HasFDerivAt (fun y ↦ s_fn y * y 1)
        ((-x 0 * x 1 / (4 * s)) • p₀ + (s - x 1 ^ 2 / (4 * s)) • p₁) x :=
      (hs_d.mul hp₁).congr_fderiv
        (by ext u; simp [p₀, p₁]; field_simp [hs_pos.ne']; ring)
    have hg₂ : HasFDerivAt (fun y ↦ 1 - (1 / 2 : ℝ) * sq2 y)
        ((-x 0) • p₀ + (-x 1) • p₁) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub (hsq2_d.const_mul (1 / 2 : ℝ))).congr_fderiv
        (by ext u; simp [p₀, p₁]; ring)
    have hlam_d : HasFDerivAt lam L_x x :=
      (((hg₀.smul_const w₀).add (hg₁.smul_const w₁)).add (hg₂.smul_const v₀)).congr_fderiv
        (by ext u i; simp [L_x, A₀, A₁, p₀, p₁]; ring)
    -- Gram matrix of `(L_x (b2 0), L_x (b2 1)) = (A₀, A₁)` has determinant `1`:
    have hLb0 : (L_x : Euc 2 →ₗ[ℝ] Euc 3) (b2 0) = A₀ := by simp [L_x, p₀, p₁, b2]
    have hLb1 : (L_x : Euc 2 →ₗ[ℝ] Euc 3) (b2 1) = A₁ := by simp [L_x, p₀, p₁, b2]
    have h4s2 : 4 * s ^ 2 = 4 - x 0 ^ 2 - x 1 ^ 2 := by
      dsimp only [sq2] at hs_sq; linarith
    have hg00 : 16 * s ^ 2 * ⟪A₀, A₀⟫ = 16 - x 1 ^ 2 * (8 - x 0 ^ 2 - x 1 ^ 2) := by
      dsimp only [A₀]; rw [hin_basis3]
      have h1 : 16 * s ^ 2 *
          ((s - x 0 ^ 2 / (4 * s)) * (s - x 0 ^ 2 / (4 * s)) +
            (-x 0 * x 1 / (4 * s)) * (-x 0 * x 1 / (4 * s)) + (-x 0) * (-x 0)) =
          (4 * s ^ 2 - x 0 ^ 2) ^ 2 + x 0 ^ 2 * x 1 ^ 2 + 4 * (4 * s ^ 2) * x 0 ^ 2 := by
        field_simp [hs_pos.ne']; ring
      rw [h1, h4s2]; ring
    have hg11 : 16 * s ^ 2 * ⟪A₁, A₁⟫ = 16 - x 0 ^ 2 * (8 - x 0 ^ 2 - x 1 ^ 2) := by
      dsimp only [A₁]; rw [hin_basis3]
      have h1 : 16 * s ^ 2 *
          ((-x 0 * x 1 / (4 * s)) * (-x 0 * x 1 / (4 * s)) +
            (s - x 1 ^ 2 / (4 * s)) * (s - x 1 ^ 2 / (4 * s)) + (-x 1) * (-x 1)) =
          x 0 ^ 2 * x 1 ^ 2 + (4 * s ^ 2 - x 1 ^ 2) ^ 2 + 4 * (4 * s ^ 2) * x 1 ^ 2 := by
        field_simp [hs_pos.ne']; ring
      rw [h1, h4s2]; ring
    have hg01 : 16 * s ^ 2 * ⟪A₀, A₁⟫ = x 0 * x 1 * (8 - x 0 ^ 2 - x 1 ^ 2) := by
      dsimp only [A₀, A₁]; rw [hin_basis3]
      have h1 : 16 * s ^ 2 *
          ((s - x 0 ^ 2 / (4 * s)) * (-x 0 * x 1 / (4 * s)) +
            (-x 0 * x 1 / (4 * s)) * (s - x 1 ^ 2 / (4 * s)) + (-x 0) * (-x 1)) =
          x 0 * x 1 * (2 * (4 * s ^ 2) + x 0 ^ 2 + x 1 ^ 2) := by
        field_simp [hs_pos.ne']; ring
      rw [h1, h4s2]; ring
    have hdet_sq : (L_x : Euc 2 →ₗ[ℝ] Euc 3).normDet ^ 2 = 1 ^ 2 := by
      have hsq := (L_x : Euc 2 →ₗ[ℝ] Euc 3).normDet_sq_eq_det_gram b2
      simp only [RCLike.ofReal_real_eq_id, id] at hsq
      rw [hsq, Matrix.det_fin_two]
      simp only [Matrix.gram_apply, Fin.isValue, hLb0, hLb1, real_inner_comm A₀ A₁]
      have hmul : 256 * s ^ 4 * (⟪A₀, A₀⟫ * ⟪A₁, A₁⟫ - ⟪A₀, A₁⟫ * ⟪A₀, A₁⟫) =
          256 * s ^ 4 * 1 ^ 2 := by
        calc 256 * s ^ 4 * (⟪A₀, A₀⟫ * ⟪A₁, A₁⟫ - ⟪A₀, A₁⟫ * ⟪A₀, A₁⟫)
            = (16 * s ^ 2 * ⟪A₀, A₀⟫) * (16 * s ^ 2 * ⟪A₁, A₁⟫) -
                (16 * s ^ 2 * ⟪A₀, A₁⟫) ^ 2 := by ring
          _ = 16 * (4 - x 0 ^ 2 - x 1 ^ 2) ^ 2 := by rw [hg00, hg11, hg01]; ring
          _ = 256 * s ^ 4 * 1 ^ 2 := by rw [← h4s2]; ring
      exact mul_left_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 256) (pow_pos hs_pos 4)).ne' hmul
    have hdet1 : (L_x : Euc 2 →ₗ[ℝ] Euc 3).normDet = 1 :=
      (sq_eq_sq₀ (L_x : Euc 2 →ₗ[ℝ] Euc 3).normDet_nonneg zero_le_one).mp hdet_sq
    have hL_inj : Function.Injective L_x :=
      LinearMap.ker_eq_bot.mp
        (not_not.mp (mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr
          (by rw [hdet1]; exact one_ne_zero)))
    rw [hlam_d.fderiv]
    exact ⟨hlam_d.differentiableAt, hL_inj, hdet1⟩
  -- Injectivity of `lam` on `Metric.ball (0 : Euc 2) 2`:
  have hlam_inj : Set.InjOn lam (Metric.ball (0 : Euc 2) 2) := by
    intro x hx y hy hxy
    have hinv : ⟪lam x, v₀⟫ = ⟪lam y, v₀⟫ := congrArg (fun z ↦ ⟪z, v₀⟫) hxy
    have hinw₀ : ⟪lam x, w₀⟫ = ⟪lam y, w₀⟫ := congrArg (fun z ↦ ⟪z, w₀⟫) hxy
    have hinw₁ : ⟪lam x, w₁⟫ = ⟪lam y, w₁⟫ := congrArg (fun z ↦ ⟪z, w₁⟫) hxy
    have h1 : ⟪lam x, v₀⟫ = 1 - (1 / 2 : ℝ) * sq2 x := by
      dsimp only [lam]
      simpa using hin_basis3 (s_fn x * x 0) (s_fn x * x 1) (1 - (1 / 2 : ℝ) * sq2 x) 0 0 1
    have h2 : ⟪lam y, v₀⟫ = 1 - (1 / 2 : ℝ) * sq2 y := by
      dsimp only [lam]
      simpa using hin_basis3 (s_fn y * y 0) (s_fn y * y 1) (1 - (1 / 2 : ℝ) * sq2 y) 0 0 1
    have hsq_eq : sq2 x = sq2 y := by linarith
    have hs_eq : s_fn x = s_fn y := by dsimp only [s_fn]; rw [hsq_eq]
    have hs_pos : 0 < s_fn x := (hs_pos_on hx).2.1
    have hx0_eq : s_fn x * x 0 = s_fn y * y 0 := by
      have ha : ⟪lam x, w₀⟫ = s_fn x * x 0 := by
        dsimp only [lam]
        simpa using hin_basis3 (s_fn x * x 0) (s_fn x * x 1) (1 - (1 / 2 : ℝ) * sq2 x) 1 0 0
      have hb : ⟪lam y, w₀⟫ = s_fn y * y 0 := by
        dsimp only [lam]
        simpa using hin_basis3 (s_fn y * y 0) (s_fn y * y 1) (1 - (1 / 2 : ℝ) * sq2 y) 1 0 0
      linarith
    have hx1_eq : s_fn x * x 1 = s_fn y * y 1 := by
      have ha : ⟪lam x, w₁⟫ = s_fn x * x 1 := by
        dsimp only [lam]
        simpa using hin_basis3 (s_fn x * x 0) (s_fn x * x 1) (1 - (1 / 2 : ℝ) * sq2 x) 0 1 0
      have hb : ⟪lam y, w₁⟫ = s_fn y * y 1 := by
        dsimp only [lam]
        simpa using hin_basis3 (s_fn y * y 0) (s_fn y * y 1) (1 - (1 / 2 : ℝ) * sq2 y) 0 1 0
      linarith
    rw [← hs_eq] at hx0_eq hx1_eq
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hs_pos.ne' hx0_eq
    · exact mul_left_cancel₀ hs_pos.ne' hx1_eq
  -- Cap measure formula `roundSphereMeasure 2 0 1 (Metric.ball u₀ α) = 4π sin²(α/2)` (`0 < α ≤ π`):
  have hcap_rs : ∀ {α : ℝ}, 0 < α → α ≤ Real.pi →
      roundSphereMeasure 2 0 1 (Metric.ball u₀ α) =
        ENNReal.ofReal (4 * Real.pi * Real.sin (α / 2) ^ 2) := by
    intro α hα0 hα_pi
    have hsin_pos : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hsin_le1 : Real.sin (α / 2) ≤ 1 := Real.sin_le_one (α / 2)
    have hcos_half : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (α / 2)
      have h2 := Real.sin_sq_add_cos_sq (α / 2)
      rw [show 2 * (α / 2) = α by ring] at h1
      linarith
    set B₂ := Metric.ball (0 : Euc 2) (2 * Real.sin (α / 2))
    have hB₂_sub : B₂ ⊆ Metric.ball (0 : Euc 2) 2 :=
      Metric.ball_subset_ball (by linarith)
    set Cap := hiso '' (RoundSphere.coeEuc '' Metric.ball u₀ α)
    have hRS_eq : roundSphereMeasure 2 0 1 (Metric.ball u₀ α) =
        (μHE[2] : Measure (Euc 3)) Cap := by
      rw [roundSphereMeasure_apply, ← hiso.isometry.euclideanHausdorffMeasure_image]
    -- Characterize `Cap = {z : Euc 3 | ‖z‖ = 1 ∧ Real.cos α < ⟪z, v₀⟫}` for all `0 < α ≤ π`:
    have hCap_iff : ∀ z : Euc 3, z ∈ Cap ↔ ‖z‖ = 1 ∧ Real.cos α < ⟪z, v₀⟫ := by
      intro z
      constructor
      · rintro ⟨_, ⟨u, hu_b, rfl⟩, rfl⟩
        have hw_n : ‖RoundSphere.coeEuc u‖ = 1 := mem_sphere_zero_iff_norm.mp u.toSphere.2
        have hz_n : ‖hiso (RoundSphere.coeEuc u)‖ = 1 := by
          rw [LinearIsometryEquiv.norm_map, hw_n]
        have hd : dist u u₀ < α := Metric.mem_ball.mp hu_b
        rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul] at hd
        have hang : InnerProductGeometry.angle (u.val - 0) (u₀.val - 0) =
            InnerProductGeometry.angle (hiso (RoundSphere.coeEuc u)) v₀ := by
          simp [v₀, hiso, RoundSphere.val, RoundSphere.coeEuc, InnerProductGeometry.angle]
        rw [hang] at hd
        have hcos_lt := Real.cos_lt_cos_of_nonneg_of_le_pi
          (InnerProductGeometry.angle_nonneg _ _) hα_pi hd
        rw [InnerProductGeometry.cos_angle, hz_n, hv₀_norm, mul_one, div_one] at hcos_lt
        exact ⟨hz_n, hcos_lt⟩
      · rintro ⟨hz_n, hcos_lt⟩
        let w : Euc 3 := hiso.symm z
        have hw_n : ‖w‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hz_n]
        let u : RoundSphere 2 0 1 :=
          RoundSphere.ofSphere ⟨w, mem_sphere_zero_iff_norm.mpr hw_n⟩
        refine ⟨w, ⟨u, ?_, rfl⟩, LinearIsometryEquiv.apply_symm_apply _ z⟩
        rw [Metric.mem_ball, RoundSphere.dist_eq_mul_angle one_pos, one_mul]
        have hang : InnerProductGeometry.angle (u.val - 0) (u₀.val - 0) =
            InnerProductGeometry.angle z v₀ := by
          have hwz : hiso w = z := LinearIsometryEquiv.apply_symm_apply _ z
          have := hiso.inner_map_map w u₀.val
          simp [u, v₀, RoundSphere.val, InnerProductGeometry.angle, hw_n, ← hwz]
        rw [hang]
        by_contra hge
        push Not at hge
        have hle := Real.cos_le_cos_of_nonneg_of_le_pi hα0.le
          (InnerProductGeometry.angle_le_pi z v₀) hge
        rw [InnerProductGeometry.cos_angle, hz_n, hv₀_norm, mul_one, div_one] at hle
        linarith
    -- Show `lam '' B₂ = Cap`:
    have himg_eq : lam '' B₂ = Cap := by
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hxB, rfl⟩
        obtain ⟨_, _, hs_sq⟩ := hs_pos_on (hB₂_sub hxB)
        have hx_lt : ‖x‖ < 2 * Real.sin (α / 2) := by simpa [B₂, Metric.mem_ball] using hxB
        have hsq_lt : sq2 x < 4 * Real.sin (α / 2) ^ 2 := by
          rw [hsq2_eq_norm]
          exact (pow_lt_pow_left₀ hx_lt (norm_nonneg x) two_ne_zero).trans_eq (by ring)
        refine (hCap_iff (lam x)).mpr ⟨?_, ?_⟩
        · have hnsq : ‖lam x‖ ^ 2 = 1 ^ 2 := by
            dsimp only [lam]
            rw [hnorm_sq_basis3]
            have h1 : (s_fn x * x 0) ^ 2 + (s_fn x * x 1) ^ 2 = s_fn x ^ 2 * sq2 x := by
              dsimp only [sq2]; ring
            rw [h1, hs_sq]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hnsq
        · have hin : ⟪lam x, v₀⟫ = 1 - (1 / 2 : ℝ) * sq2 x := by
            dsimp only [lam]
            simpa using hin_basis3 (s_fn x * x 0) (s_fn x * x 1) (1 - (1 / 2 : ℝ) * sq2 x) 0 0 1
          rw [hin, hcos_half]; linarith
      · intro hz_Cap
        obtain ⟨hz_n, hcos_lt⟩ := (hCap_iff z).mp hz_Cap
        set c := ⟪z, v₀⟫
        have hc_gt_m1 : -1 < c := by
          have : -1 ≤ Real.cos α := Real.neg_one_le_cos α
          linarith
        have hc_le1 : c ≤ 1 :=
          (real_inner_le_norm z v₀).trans_eq (by rw [hz_n, hv₀_norm, mul_one])
        have h1c_pos : 0 < 1 + c := by linarith
        let y_orth : Euc 2 := φ_W.symm ⟨z - c • v₀, by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hv₀_norm]
          dsimp only [c]; ring⟩
        have hy_sq : sq2 y_orth = 1 - c ^ 2 := by
          rw [hsq2_eq_norm, LinearIsometryEquiv.norm_map]
          change ‖z - c • v₀‖ ^ 2 = 1 - c ^ 2
          rw [norm_sub_sq_real, hz_n, norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one, sq_abs,
            inner_smul_right]
          dsimp only [c]; ring
        let x : Euc 2 := Real.sqrt (2 / (1 + c)) • y_orth
        have hx_sq : sq2 x = 2 * (1 - c) := by
          dsimp only [sq2, x]
          simp only [PiLp.smul_apply, smul_eq_mul, mul_pow,
            Real.sq_sqrt (div_nonneg zero_le_two h1c_pos.le)]
          have : y_orth 0 ^ 2 + y_orth 1 ^ 2 = 1 - c ^ 2 := hy_sq
          have hfac : (2 / (1 + c)) * (y_orth 0 ^ 2 + y_orth 1 ^ 2) = 2 * (1 - c) := by
            rw [this]; field_simp [h1c_pos.ne']; ring
          linarith
        have hx_mem : x ∈ B₂ := by
          rw [Metric.mem_ball, dist_zero_right]
          have hsq : ‖x‖ ^ 2 < (2 * Real.sin (α / 2)) ^ 2 := by
            rw [← hsq2_eq_norm, hx_sq]
            linarith [hcos_half, hcos_lt]
          exact (sq_lt_sq₀ (norm_nonneg x) (by positivity)).mp hsq
        refine ⟨x, hx_mem, ?_⟩
        have hs_x : s_fn x = Real.sqrt ((1 + c) / 2) := by
          dsimp only [s_fn]
          rw [hx_sq]
          congr 1; ring
        have hprod_one : s_fn x * Real.sqrt (2 / (1 + c)) = 1 := by
          have hmul1 : ((1 + c) / 2) * (2 / (1 + c)) = 1 := by field_simp [h1c_pos.ne']
          rw [hs_x, ← Real.sqrt_mul (div_nonneg h1c_pos.le zero_le_two), hmul1, Real.sqrt_one]
        have hx0_s : s_fn x * x 0 = y_orth 0 := by
          have hx0_val : x 0 = Real.sqrt (2 / (1 + c)) * y_orth 0 := rfl
          rw [hx0_val, ← mul_assoc, hprod_one, one_mul]
        have hx1_s : s_fn x * x 1 = y_orth 1 := by
          have hx1_val : x 1 = Real.sqrt (2 / (1 + c)) * y_orth 1 := rfl
          rw [hx1_val, ← mul_assoc, hprod_one, one_mul]
        have hφ_y : y_orth 0 • w₀ + y_orth 1 • w₁ = z - c • v₀ := by
          rw [← hφ_expand y_orth]
          dsimp only [y_orth]
          rw [LinearIsometryEquiv.apply_symm_apply]
        dsimp only [lam]
        rw [hx0_s, hx1_s, hφ_y, hx_sq]
        have hc_part : 1 - (1 / 2 : ℝ) * (2 * (1 - c)) = c := by ring
        rw [hc_part, sub_add_cancel]
    -- Apply area formula `lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image` on `B₂`:
    have hB₂_meas : MeasurableSet B₂ := measurableSet_ball
    have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
      hB₂_meas (fun x hx ↦ (hlam_fderiv x (hB₂_sub hx)).1)
      (fun x hx ↦ (hlam_fderiv x (hB₂_sub hx)).2.1) (hlam_inj.mono hB₂_sub)
    have hdet_one : ∀ x ∈ B₂,
        ENNReal.ofReal ((fderiv ℝ lam x).normDet) = 1 := fun x hx ↦ by
      rw [(hlam_fderiv x (hB₂_sub hx)).2.2, ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun hB₂_meas hdet_one, setLIntegral_one,
      finrank_euclideanSpace_fin] at harea
    have hvol_B₂ : volume B₂ = ENNReal.ofReal (4 * Real.pi * Real.sin (α / 2) ^ 2) := by
      rw [Measure.addHaar_ball_of_pos volume (0 : Euc 2) (mul_pos two_pos hsin_pos),
        finrank_euclideanSpace_fin, ← ennreal_ofReal_unitBallVolume 2,
        unitBallVolume_two_and_unitDisk_volume.1, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [hRS_eq, ← himg_eq, ← harea, hvol_B₂]
  -- Deduce `roundSphereMeasure 2 0 1 Set.univ = 4π` from `α = π` + singleton null complement:
  have huniv_4pi : roundSphereMeasure 2 0 1 Set.univ = ENNReal.ofReal (4 * Real.pi) := by
    let u_anti : RoundSphere 2 0 1 := RoundSphere.ofSphere ⟨hiso.symm (-v₀), by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_neg, hv₀_norm]⟩
    have hcover : (Set.univ : Set (RoundSphere 2 0 1)) ⊆
        Metric.ball u₀ Real.pi ∪ {u_anti} := by
      intro u _
      by_cases hlt : dist u u₀ < Real.pi
      · exact Or.inl hlt
      · refine Or.inr (Set.mem_singleton_iff.mpr ?_)
        push Not at hlt
        set z := hiso u.val
        have hz_n : ‖z‖ = 1 := by
          dsimp only [z]
          rw [LinearIsometryEquiv.norm_map]
          simp [RoundSphere.val]
        have hd_eq : dist u u₀ = InnerProductGeometry.angle z v₀ := by
          rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul]
          simp [z, v₀, hiso, RoundSphere.val, InnerProductGeometry.angle]
        have hang_pi : InnerProductGeometry.angle z v₀ = Real.pi :=
          le_antisymm (InnerProductGeometry.angle_le_pi z v₀) (hd_eq ▸ hlt)
        have hin_m1 : ⟪z, v₀⟫ = -1 := by
          have hc := InnerProductGeometry.cos_angle z v₀
          rw [hang_pi, Real.cos_pi, hz_n, hv₀_norm, mul_one, div_one] at hc
          exact hc.symm
        have hsum_sq : ‖z + v₀‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hz_n, hv₀_norm, hin_m1]; ring
        have hz_eq : z = -v₀ := eq_neg_of_add_eq_zero_left
          (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_sq))
        apply RoundSphere.ext; apply Subtype.ext
        exact hiso.injective (by simpa [z, u_anti, RoundSphere.val] using hz_eq)
    have hnull_anti : roundSphereMeasure 2 0 1 {u_anti} = 0 := by
      rw [roundSphereMeasure_apply]
      let c_map : Euc 2 → Euc 3 := fun _ ↦ RoundSphere.coeEuc u_anti
      have hlip_c : LipschitzWith 1 c_map := LipschitzWith.const' _
      have himg_0 : c_map '' ({0} : Set (Euc 2)) = RoundSphere.coeEuc '' {u_anti} := by
        ext y; simp [c_map]
      have h0_vol : (μHE[2] : Measure (Euc 2)) ({0} : Set (Euc 2)) = 0 := by
        have hdim2 : finrank ℝ (Euc 2) = 2 := finrank_euclideanSpace_fin
        have heq := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc 2)
        rw [hdim2] at heq
        rw [heq]; simp
      have hle := hlip_c.lipschitzOnWith.euclideanHausdorffMeasure_image_le 2
        (s := ({0} : Set (Euc 2)))
      rw [himg_0, h0_vol, mul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    have hball_pi : roundSphereMeasure 2 0 1 (Metric.ball u₀ Real.pi) =
        ENNReal.ofReal (4 * Real.pi) := by
      rw [hcap_rs Real.pi_pos le_rfl, Real.sin_pi_div_two, one_pow, mul_one]
    apply le_antisymm
    · calc roundSphereMeasure 2 0 1 Set.univ
          ≤ roundSphereMeasure 2 0 1 (Metric.ball u₀ Real.pi ∪ {u_anti}) := measure_mono hcover
        _ ≤ roundSphereMeasure 2 0 1 (Metric.ball u₀ Real.pi) +
              roundSphereMeasure 2 0 1 {u_anti} := measure_union_le _ _
        _ = ENNReal.ofReal (4 * Real.pi) := by rw [hball_pi, hnull_anti, add_zero]
    · exact hball_pi ▸ measure_mono (subset_univ _)
  refine ⟨huniv_4pi, fun {α} hα0 hα_pi ↦ ?_⟩
  rw [unitSphereProbMeasure, smul_apply, smul_eq_mul, huniv_4pi, hcap_rs hα0 hα_pi]
  have h4pi_pos : 0 < 4 * Real.pi := by positivity
  have hne0 : ENNReal.ofReal (4 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr h4pi_pos).ne'
  rw [ENNReal.ofReal_mul h4pi_pos.le, ← mul_assoc,
    ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]

/-- **Radial Jacobian Spherical-Cap Sandwich on Dyadic Geodesic Icosahedra (`L2137`)**:
for every $k \in \mathbb{N}$, $x_0 \in \partial I_k$, and $r \in (0, c_k \pi]$
($c_k := \text{`icoInballRadius k`}$),
$$c_k^3\,\sin^2\Bigl(\frac{c_k r}{2}\Bigr) \le
  \mu_k\bigl(B_{\partial I_k}(x_0, r)\bigr) \le
  c_k^{-4}\,\sin^2\Bigl(\frac{r}{2 c_k}\Bigr).$$ -/
theorem geodesicIcosahedron_ball_measure_sandwich (k : ℕ)
    (x₀ : BoundaryPoint (geodesicIcosahedron k)) {r : ℝ}
    (hr0 : 0 < r) (hr_pi : r ≤ icoInballRadius k * Real.pi) :
    icoInballRadius k ^ 3 * Real.sin (icoInballRadius k * r / 2) ^ 2 ≤
        (boundaryMeasure (geodesicIcosahedron k) (Metric.ball x₀ r)).toReal ∧
      (boundaryMeasure (geodesicIcosahedron k) (Metric.ball x₀ r)).toReal ≤
        (icoInballRadius k ^ 4)⁻¹ * Real.sin (r / (2 * icoInballRadius k)) ^ 2 := by
  obtain ⟨_, h0_int, hsub1, _, _, _, _, _, _, _, _, _, _, hsupp_d⟩ :=
    geodesicIcosahedron_structure k
  obtain ⟨hs_pos, hs_le, hS_lt, _, _, _⟩ := icoRec_lyapunov_bounds k
  set c_k := icoInballRadius k
  have hck_pos : 0 < c_k := by
    dsimp only [c_k, icoInballRadius]
    refine Real.sqrt_pos.mpr ?_
    have := pow_lt_pow_left₀ hS_lt (hs_pos.le.trans hs_le) two_ne_zero
    linarith
  set c_P := minInscribedSupport (geodesicIcosahedron k) (by decide) h0_int
  have hc_ge : c_k ≤ c_P := (hsupp_d h0_int).1
  have hc_le1 : c_P ≤ 1 :=
    (inscribed_diam_and_sturm_bounds (geodesicIcosahedron k) (by decide) h0_int hsub1).1
  have hcP_pos : 0 < c_P := hck_pos.trans_le hc_ge
  set projS := originRadialHomeomorph (geodesicIcosahedron k) (by decide) h0_int
  set u₀ := projS x₀
  -- Ball inclusions under `projS`:
  have hinc_lo : Metric.ball u₀ (c_P * r) ⊆ projS '' Metric.ball x₀ r := by
    intro u hu
    have hdu : dist u₀ u < c_P * r := by simpa [Metric.mem_ball, dist_comm] using hu
    refine ⟨projS.symm u, ?_, Homeomorph.apply_symm_apply projS u⟩
    rw [Metric.mem_ball, dist_comm]
    have hbi := (inscribed_originRadialProj_biLipschitz (geodesicIcosahedron k) (by decide)
      h0_int hsub1 x₀ (projS.symm u)).2
    rw [Homeomorph.apply_symm_apply] at hbi
    have hlt : c_P⁻¹ * dist u₀ u < c_P⁻¹ * (c_P * r) :=
      mul_lt_mul_of_pos_left hdu (inv_pos.mpr hcP_pos)
    rw [inv_mul_cancel_left₀ hcP_pos.ne'] at hlt
    exact hbi.trans_lt hlt
  have hinc_hi : projS '' Metric.ball x₀ r ⊆ Metric.ball u₀ (r / c_P) := by
    rintro _ ⟨x, hx, rfl⟩
    have hdx : dist x₀ x < r := by simpa [Metric.mem_ball, dist_comm] using hx
    rw [Metric.mem_ball, dist_comm]
    have hbi := (inscribed_originRadialProj_biLipschitz (geodesicIcosahedron k) (by decide)
      h0_int hsub1 x₀ x).1
    exact (lt_div_iff₀ hcP_pos).mpr (by rw [mul_comm]; exact hbi.trans_lt hdx)
  have hsand := (inscribed_boundaryMeasure_sandwich (geodesicIcosahedron k) (by decide)
    h0_int hsub1 (measurableSet_ball : MeasurableSet (Metric.ball x₀ r))).2
  obtain ⟨_, hcap_u₀⟩ := unitSphereProbMeasure_dim3_ball_eq_sin_half_sq u₀
  have hcPr_pi : c_P * r ≤ Real.pi := by
    calc c_P * r ≤ 1 * (c_k * Real.pi) := mul_le_mul hc_le1 hr_pi hr0.le zero_le_one
      _ ≤ 1 * (1 * Real.pi) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hc_ge.trans hc_le1) Real.pi_pos.le) zero_le_one
      _ = Real.pi := by ring
  have hr_cP_pi : r / c_P ≤ Real.pi := by
    calc r / c_P ≤ r / c_k := div_le_div_of_nonneg_left hr0.le hck_pos hc_ge
      _ ≤ (c_k * Real.pi) / c_k := div_le_div_of_nonneg_right hr_pi hck_pos.le
      _ = Real.pi := mul_div_cancel_left₀ Real.pi hck_pos.ne'
  have : IsProbabilityMeasure (boundaryMeasure (geodesicIcosahedron k)) :=
    isProbabilityMeasure_boundaryMeasure (geodesicIcosahedron k) (by decide)
  refine ⟨?_, ?_⟩
  · have hm_lo : ENNReal.ofReal (c_P ^ 3 * Real.sin (c_P * r / 2) ^ 2) ≤
        boundaryMeasure (geodesicIcosahedron k) (Metric.ball x₀ r) := by
      rw [ENNReal.ofReal_mul (pow_nonneg hcP_pos.le 3), ← hcap_u₀ (mul_pos hcP_pos hr0) hcPr_pi]
      exact (mul_le_mul_of_nonneg_left (measure_mono hinc_lo) zero_le).trans hsand.1
    have hreal_lo := (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top _ _) hm_lo)
    have hsin_le : Real.sin (c_k * r / 2) ≤ Real.sin (c_P * r / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [mul_pos hck_pos hr0, Real.pi_pos])
        (by linarith only [hcPr_pi, Real.pi_pos])
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_ge hr0.le) zero_le_two)
    have hsin_nn : 0 ≤ Real.sin (c_k * r / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by linarith only [mul_le_mul_of_nonneg_right hc_ge hr0.le, hcPr_pi, Real.pi_pos])).le
    exact (mul_le_mul (pow_le_pow_left₀ hck_pos.le hc_ge 3)
      (pow_le_pow_left₀ hsin_nn hsin_le 2) (sq_nonneg _) (pow_nonneg hcP_pos.le 3)).trans hreal_lo
  · have hm_hi : boundaryMeasure (geodesicIcosahedron k) (Metric.ball x₀ r) ≤
        ENNReal.ofReal ((c_P ^ 4)⁻¹ * Real.sin (r / (2 * c_P)) ^ 2) := by
      have hhalf_eq : (r / c_P) / 2 = r / (2 * c_P) := by ring
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hcP_pos.le 4)), ← hhalf_eq,
        ← hcap_u₀ (div_pos hr0 hcP_pos) hr_cP_pi]
      exact hsand.2.trans (mul_le_mul_of_nonneg_left (measure_mono hinc_hi) zero_le)
    have hreal_hi := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_hi).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    have hdiv_le : r / (2 * c_P) ≤ r / (2 * c_k) :=
      div_le_div_of_nonneg_left hr0.le (mul_pos two_pos hck_pos)
        (mul_le_mul_of_nonneg_left hc_ge zero_le_two)
    have hr_ck_pi : r / c_k ≤ Real.pi :=
      (div_le_div_of_nonneg_right hr_pi hck_pos.le).trans_eq
        (mul_div_cancel_left₀ Real.pi hck_pos.ne')
    have hsin_le : Real.sin (r / (2 * c_P)) ≤ Real.sin (r / (2 * c_k)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [div_pos hr0 (mul_pos two_pos hcP_pos), Real.pi_pos])
        (by have hh : r / (2 * c_k) = (r / c_k) / 2 := by ring
            linarith only [hh, hr_ck_pi, Real.pi_pos]) hdiv_le
    have hsin_nn : 0 ≤ Real.sin (r / (2 * c_P)) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by have hh : r / (2 * c_P) = (r / c_P) / 2 := by ring
            linarith only [hh, hr_cP_pi, Real.pi_pos])).le
    have hinv_le : (c_P ^ 4)⁻¹ ≤ (c_k ^ 4)⁻¹ :=
      inv_anti₀ (pow_pos hck_pos 4) (pow_le_pow_left₀ hck_pos.le hc_ge 4)
    exact hreal_hi.trans (mul_le_mul hinv_le (pow_le_pow_left₀ hsin_nn hsin_le 2)
      (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg hck_pos.le 4)))

private theorem geodesicIcosahedron32_radius_and_inball :
    let P₃₂ := geodesicIcosahedron 32
    let R₃₂ := boundaryVoronoiRadius P₃₂ (by decide)
    let c₃₂ := icoInballRadius 32
    R₃₂ ≤ (17787 : ℝ) / 10 ^ 14 ∧
    R₃₂ ≤ (1779 : ℝ) / 10 ^ 13 ∧
    1 - (16 : ℝ) / 10 ^ 21 < c₃₂ ∧
    c₃₂ ≤ 1 ∧
    1 - (1 : ℝ) / 10 ^ 10 ≤ c₃₂ := by
  set P₃₂ := geodesicIcosahedron 32
  set R₃₂ := boundaryVoronoiRadius P₃₂ (by decide)
  set c₃₂ := icoInballRadius 32
  -- 1. Telescope `icoSMax` from `k = 4` (`thm_icosahedron_half_chord_table`) to `k = 32`:
  obtain ⟨_, _, _, _, _, hS4_lt, _⟩ := (thm_icosahedron_half_chord_table).2.2.2.2
  have hS5_le : icoSMax 5 ≤ (2066864 : ℝ) / 10 ^ 8 := by
    obtain ⟨hs4, hle4, _, _, _, _⟩ := icoRec_lyapunov_bounds 4
    have hS4_nn : 0 ≤ icoSMax 4 := hs4.le.trans hle4
    have hS4_sq : icoSMax 4 ^ 2 ≤ ((41302 : ℝ) / 1000000) ^ 2 :=
      pow_le_pow_left₀ hS4_nn hS4_lt.le 2
    have h1_S4 : 0 < 1 - icoSMax 4 ^ 2 := by linarith
    have hS5_sq : icoSMax 5 ^ 2 ≤ ((2066864 : ℝ) / 10 ^ 8) ^ 2 := by
      have heq : icoSMax 5 ^ 2 = icoSMax 4 ^ 2 / (4 * (1 - icoSMax 4 ^ 2)) := by
        change (icoSMax 4 / (2 * Real.sqrt (1 - icoSMax 4 ^ 2))) ^ 2 = _
        rw [div_pow, mul_pow, Real.sq_sqrt h1_S4.le]
        ring
      rw [heq, div_le_iff₀ (by positivity)]
      have hcmp : ((41302 : ℝ) / 1000000) ^ 2 ≤
          ((2066864 : ℝ) / 10 ^ 8) ^ 2 * (4 * (1 - ((41302 : ℝ) / 1000000) ^ 2)) := by norm_num
      linarith [hS4_sq, hcmp]
    obtain ⟨hs5, hle5, _, _, _, _⟩ := icoRec_lyapunov_bounds 5
    exact (sq_le_sq₀ (hs5.le.trans hle5) (by norm_num)).mp hS5_sq
  -- Step factor `1 / √(1 - t) ≤ 1 + (5003 / 10000) * t` on `[0, (2067 / 10^5)^2]`:
  have hinv_sqrt_le : ∀ {s : ℝ}, 0 ≤ s → s ≤ (2067 : ℝ) / 10 ^ 5 →
      s / (2 * Real.sqrt (1 - s ^ 2)) ≤ (s / 2) * (1 + (5003 / 10000 : ℝ) * s ^ 2) := by
    intro s hs0 hs_hi
    set t := s ^ 2
    have ht0 : 0 ≤ t := sq_nonneg s
    have ht_hi : t ≤ ((2067 : ℝ) / 10 ^ 5) ^ 2 := pow_le_pow_left₀ hs0 hs_hi 2
    have h1t_pos : 0 < 1 - t := by linarith
    have hpoly : 1 ≤ (1 - t) * (1 + (5003 / 10000 : ℝ) * t) ^ 2 := by
      have ht2_hi : t ^ 2 ≤ (((2067 : ℝ) / 10 ^ 5) ^ 2) ^ 2 := pow_le_pow_left₀ ht0 ht_hi 2
      have hid : (1 - t) * (1 + (5003 / 10000 : ℝ) * t) ^ 2 - 1 =
          t * ((6 / 10000 : ℝ) - (5003 / 10000 : ℝ) * (14997 / 10000 : ℝ) * t -
            (5003 / 10000 : ℝ) ^ 2 * t ^ 2) := by ring
      have hlin : 0 ≤ (6 / 10000 : ℝ) - (5003 / 10000 : ℝ) * (14997 / 10000 : ℝ) * t -
          (5003 / 10000 : ℝ) ^ 2 * t ^ 2 := by linarith [ht_hi, ht2_hi]
      exact sub_nonneg.mp (hid ▸ mul_nonneg ht0 hlin)
    have hsq_le : 1 ≤ Real.sqrt (1 - t) * (1 + (5003 / 10000 : ℝ) * t) := by
      have h1 := Real.sqrt_le_sqrt hpoly
      rwa [Real.sqrt_one, Real.sqrt_mul h1t_pos.le,
        Real.sqrt_sq (by positivity)] at h1
    rw [div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr h1t_pos))]
    calc s = s * 1 := (mul_one s).symm
      _ ≤ s * (Real.sqrt (1 - t) * (1 + (5003 / 10000 : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hsq_le hs0
      _ = (s / 2) * (1 + (5003 / 10000 : ℝ) * s ^ 2) * (2 * Real.sqrt (1 - s ^ 2)) := by
          dsimp only [t]; ring
  -- Coarse geometric decay `icoSMax (5 + n) ≤ (2067 / 10^5) * (501 / 1000) ^ n`:
  have hS_coarse : ∀ n : ℕ,
      icoSMax (5 + n) ≤ ((2067 : ℝ) / 10 ^ 5) * ((501 : ℝ) / 1000) ^ n := by
    intro n
    induction n with
    | zero => simpa using hS5_le.trans (by norm_num)
    | succ n ih =>
      have hm_eq : 5 + (n + 1) = (5 + n) + 1 := by omega
      obtain ⟨hsm, hlem, _, _, _, _⟩ := icoRec_lyapunov_bounds (5 + n)
      have hSm_nn : 0 ≤ icoSMax (5 + n) := hsm.le.trans hlem
      have hpow_le1 : ((501 : ℝ) / 1000) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hSm_hi : icoSMax (5 + n) ≤ (2067 : ℝ) / 10 ^ 5 :=
        ih.trans (mul_le_of_le_one_right (by norm_num) hpow_le1)
      have hstep : icoSMax ((5 + n) + 1) =
          icoSMax (5 + n) / (2 * Real.sqrt (1 - icoSMax (5 + n) ^ 2)) := by
        rcases h : 5 + n with _ | m
        · omega
        · rfl
      rw [hm_eq, hstep]
      have h1 := hinv_sqrt_le hSm_nn hSm_hi
      have hfac_le : (1 + (5003 / 10000 : ℝ) * icoSMax (5 + n) ^ 2) / 2 ≤ 501 / 1000 := by
        have hsq : icoSMax (5 + n) ^ 2 ≤ ((2067 : ℝ) / 10 ^ 5) ^ 2 :=
          pow_le_pow_left₀ hSm_nn hSm_hi 2
        linarith
      calc icoSMax (5 + n) / (2 * Real.sqrt (1 - icoSMax (5 + n) ^ 2))
          ≤ icoSMax (5 + n) * ((1 + (5003 / 10000 : ℝ) * icoSMax (5 + n) ^ 2) / 2) :=
            h1.trans_eq (by ring)
        _ ≤ (((2067 : ℝ) / 10 ^ 5) * ((501 : ℝ) / 1000) ^ n) * (501 / 1000) :=
            mul_le_mul ih hfac_le (by positivity) (by positivity)
        _ = ((2067 : ℝ) / 10 ^ 5) * ((501 : ℝ) / 1000) ^ (n + 1) := by rw [pow_succ]; ring
  -- Telescoping dyadic bound `2 ^ n * icoSMax (5 + n) ≤ (2067486 - 622 * (252/1000)^n) / 10^8`:
  have hS_tel : ∀ n : ℕ,
      (2 : ℝ) ^ n * icoSMax (5 + n) ≤
        ((2067486 : ℝ) / 10 ^ 8) - ((622 : ℝ) / 10 ^ 8) * ((252 : ℝ) / 1000) ^ n := by
    intro n
    induction n with
    | zero => simpa using hS5_le.trans (by norm_num)
    | succ n ih =>
      have hm_eq : 5 + (n + 1) = (5 + n) + 1 := by omega
      obtain ⟨hsm, hlem, _, _, _, _⟩ := icoRec_lyapunov_bounds (5 + n)
      have hSm_nn : 0 ≤ icoSMax (5 + n) := hsm.le.trans hlem
      have hpow_le1 : ((501 : ℝ) / 1000) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hSm_hi : icoSMax (5 + n) ≤ (2067 : ℝ) / 10 ^ 5 :=
        (hS_coarse n).trans (mul_le_of_le_one_right (by norm_num) hpow_le1)
      have hstep : icoSMax ((5 + n) + 1) =
          icoSMax (5 + n) / (2 * Real.sqrt (1 - icoSMax (5 + n) ^ 2)) := by
        rcases h : 5 + n with _ | m
        · omega
        · rfl
      have h1 := hinv_sqrt_le hSm_nn hSm_hi
      have hsq_n : icoSMax (5 + n) ^ 2 ≤
          ((2067 : ℝ) / 10 ^ 5) ^ 2 * ((252 : ℝ) / 1000) ^ n := by
        have hc_sq := pow_le_pow_left₀ hSm_nn (hS_coarse n) 2
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul] at hc_sq
        have hq : (((501 : ℝ) / 1000) ^ 2) ^ n ≤ ((252 : ℝ) / 1000) ^ n :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) n
        exact hc_sq.trans (mul_le_mul_of_nonneg_left hq (by norm_num))
      set q_n := ((252 : ℝ) / 1000) ^ n
      have hqn_nn : 0 ≤ q_n := by positivity
      rw [hm_eq, hstep, pow_succ]
      calc ((2 : ℝ) ^ n * 2) * (icoSMax (5 + n) / (2 * Real.sqrt (1 - icoSMax (5 + n) ^ 2)))
          ≤ ((2 : ℝ) ^ n * 2) *
              ((icoSMax (5 + n) / 2) * (1 + (5003 / 10000 : ℝ) * icoSMax (5 + n) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((2 : ℝ) ^ n * icoSMax (5 + n)) *
              (1 + (5003 / 10000 : ℝ) * icoSMax (5 + n) ^ 2) := by ring
        _ ≤ (((2067486 : ℝ) / 10 ^ 8) - ((622 : ℝ) / 10 ^ 8) * q_n) *
              (1 + (5003 / 10000 : ℝ) * (((2067 : ℝ) / 10 ^ 5) ^ 2 * q_n)) :=
            mul_le_mul ih (by linarith [hsq_n]) (by positivity)
              (by linarith [ih, mul_nonneg (pow_nonneg zero_le_two n) hSm_nn])
        _ ≤ ((2067486 : ℝ) / 10 ^ 8) - ((622 : ℝ) / 10 ^ 8) * (q_n * (252 / 1000)) := by
            nlinarith [sq_nonneg q_n]
        _ = ((2067486 : ℝ) / 10 ^ 8) -
              ((622 : ℝ) / 10 ^ 8) * ((252 : ℝ) / 1000) ^ (n + 1) := by
            have hpow_q : q_n * (252 / 1000) = ((252 : ℝ) / 1000) ^ (n + 1) :=
              (pow_succ ((252 : ℝ) / 1000) n).symm
            rw [hpow_q]
  have hS32_le : icoSMax 32 ≤ ((2067486 : ℝ) / 10 ^ 8) / (2 : ℝ) ^ 27 := by
    have h27 := hS_tel 27
    have h32_eq : 5 + 27 = 32 := rfl
    rw [h32_eq] at h27
    rw [le_div_iff₀ (by positivity), mul_comm]
    have hpos_q : 0 ≤ ((622 : ℝ) / 10 ^ 8) * ((252 : ℝ) / 1000) ^ 27 := by positivity
    linarith
  have hsq3_gt : (17320508 : ℝ) / 10 ^ 7 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17320508 / 10 ^ 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hR32_ub_raw : R₃₂ ≤ 2 * icoSMax 32 / Real.sqrt 3 :=
    (geodesicIcosahedron_structure 32).2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hs32_pos, hs32_le, _, _, _, _⟩ := icoRec_lyapunov_bounds 32
  have hS32_nn : 0 ≤ icoSMax 32 := hs32_pos.le.trans hs32_le
  have hR32_le_17787 : R₃₂ ≤ (17787 : ℝ) / 10 ^ 14 := by
    calc R₃₂ ≤ 2 * icoSMax 32 / Real.sqrt 3 := hR32_ub_raw
      _ ≤ 2 * (((2067486 : ℝ) / 10 ^ 8) / (2 : ℝ) ^ 27) / ((17320508 : ℝ) / 10 ^ 7) := by
          have h1 : 2 * icoSMax 32 / Real.sqrt 3 ≤
              2 * (((2067486 : ℝ) / 10 ^ 8) / (2 : ℝ) ^ 27) / Real.sqrt 3 :=
            div_le_div_of_nonneg_right (by linarith [hS32_le]) (Real.sqrt_nonneg 3)
          exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq3_gt.le)
      _ ≤ (17787 : ℝ) / 10 ^ 14 := by norm_num
  have hR32_le_1779 : R₃₂ ≤ (1779 : ℝ) / 10 ^ 13 := hR32_le_17787.trans (by norm_num)
  -- 2. Inball support bound `1 - 16 / 10^21 < c₃₂ ≤ 1`:
  have hc32_gt : 1 - (16 : ℝ) / 10 ^ 21 < c₃₂ := by
    dsimp only [c₃₂, icoInballRadius]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 - 16 / 10 ^ 21)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have hsq : icoSMax 32 ^ 2 ≤ (((2067486 : ℝ) / 10 ^ 8) / (2 : ℝ) ^ 27) ^ 2 :=
      pow_le_pow_left₀ hS32_nn hS32_le 2
    linarith [show (1 - (16 : ℝ) / 10 ^ 21) ^ 2 <
      1 - (4 / 3 : ℝ) * (((2067486 : ℝ) / 10 ^ 8) / (2 : ℝ) ^ 27) ^ 2 by norm_num]
  have hc32_le1 : c₃₂ ≤ 1 := by
    dsimp only [c₃₂, icoInballRadius]
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (icoSMax 32)])
  have hc32_ge_10 : 1 - (1 : ℝ) / 10 ^ 10 ≤ c₃₂ :=
    (by norm_num : (1 : ℝ) - 1 / 10 ^ 10 ≤ 1 - 16 / 10 ^ 21).trans hc32_gt.le
  exact ⟨hR32_le_17787, hR32_le_1779, hc32_gt, hc32_le1, hc32_ge_10⟩

private theorem geodesicIcosahedron32_ball_growth :
    ∀ x₀ : BoundaryPoint (geodesicIcosahedron 32),
      HasIntermediateEuclideanBallGrowth (geodesicIcosahedron 32) x₀ (7 / 10)
        ((2305529 : ℝ) / 10 ^ 7) ((815859 : ℝ) / 10 ^ 7) := by
  set P₃₂ := geodesicIcosahedron 32
  set c₃₂ := icoInballRadius 32
  obtain ⟨_, _, _, hc32_le1, hc32_ge_10⟩ := geodesicIcosahedron32_radius_and_inball
  -- 3. Antitonicity of `sin u / u` on `(0, π)` and Taylor polynomial enclosures:
  have hsinc_anti : AntitoneOn (fun u : ℝ ↦ Real.sin u / u) (Set.Ioo 0 Real.pi) := by
    have hd_sinc : ∀ u : ℝ, u ≠ 0 →
        HasDerivAt (fun x ↦ Real.sin x / x) ((u * Real.cos u - Real.sin u) / u ^ 2) u :=
      fun u hu ↦ ((Real.hasDerivAt_sin u).div (hasDerivAt_id' u) hu).congr_deriv
        (by field_simp [hu])
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 Real.pi)
      (fun u hu ↦ (hd_sinc u hu.1.ne').continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd_sinc u (interior_subset hu).1.ne').differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ioo] at hu
    rw [(hd_sinc u hu.1.ne').deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg u)
    rcases lt_or_ge u (Real.pi / 2) with hlt | hge
    · -- `u * cos u ≤ sin u` on `(0, π / 2)` by `monotoneOn_of_deriv_nonneg`:
      have hd_g : ∀ x : ℝ, HasDerivAt (fun x ↦ Real.sin x - x * Real.cos x)
          (x * Real.sin x) x := fun x ↦
        ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv
          (by ring)
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun x _ ↦ (hd_g x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hd_g x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hd_g x).deriv]
          exact mul_nonneg hx.1.le
            (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le
              (by linarith [hx.2, hu.2, Real.pi_pos])))
      have h0 := hm ⟨le_rfl, hu.1.le⟩ ⟨hu.1.le, le_rfl⟩ hu.1.le
      simp only [Real.sin_zero, zero_mul, sub_zero] at h0
      linarith
    · have hcos_np : Real.cos u ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (hu.2.le.trans (by linarith [Real.pi_pos]))
      have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
      nlinarith [hu.1]
  -- Generic integration-of-inequality helper on `[0, ∞)` for alternating Taylor bounds:
  have hint_le : ∀ {f g f' g' : ℝ → ℝ},
      f 0 ≤ g 0 →
      (∀ x : ℝ, HasDerivAt f (f' x) x) →
      (∀ x : ℝ, HasDerivAt g (g' x) x) →
      (∀ x : ℝ, 0 ≤ x → f' x ≤ g' x) →
      ∀ x : ℝ, 0 ≤ x → f x ≤ g x := by
    intro f g f' g' h0 hdf hdg hle x hx
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t _ ↦ ((hdg t).sub (hdf t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hdg t).sub (hdf t)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [((hdg t).sub (hdf t)).deriv]
        exact sub_nonneg.mpr (hle t ht.1.le))
    have h := hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    simp only [Pi.sub_apply] at h
    linarith
  have hd_poly : ∀ {n : ℕ}, 1 ≤ n → ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ t ^ n / (n.factorial : ℝ))
        (x ^ (n - 1) / ((n - 1).factorial : ℝ)) x := by
    intro n hn x
    have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      rcases n with _ | m
      · omega
      · simp [Nat.factorial_succ]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (((hasDerivAt_pow n x).div_const (n.factorial : ℝ)).congr_deriv
      (by rw [hfac]; field_simp [hn_ne, hfac_ne]))
  have hc0_le : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 := fun x _ ↦ Real.cos_le_one x
  have hs1_le : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x :=
    hint_le (by simp) Real.hasDerivAt_sin (fun x ↦ hasDerivAt_id' x) hc0_le
  have hc2_ge : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x :=
    hint_le (by norm_num)
      (fun x ↦ (hasDerivAt_const x (1 : ℝ)).sub (hd_poly (by decide : 1 ≤ 2) x))
      Real.hasDerivAt_cos
      (fun x hx ↦ by norm_num [Nat.factorial]; linarith [hs1_le x hx])
  have hs3_ge : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x :=
    hint_le (by norm_num)
      (fun x ↦ (hasDerivAt_id' x).sub (hd_poly (by decide : 1 ≤ 3) x))
      Real.hasDerivAt_sin
      (fun x hx ↦ by norm_num [Nat.factorial]; linarith [hc2_ge x hx])
  have hc4_le : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 :=
    hint_le (by norm_num) Real.hasDerivAt_cos
      (fun x ↦ ((hasDerivAt_const x (1 : ℝ)).sub (hd_poly (by decide : 1 ≤ 2) x)).add
        (hd_poly (by decide : 1 ≤ 4) x))
      (fun x hx ↦ by norm_num [Nat.factorial]; linarith [hs3_ge x hx])
  have hs5_le : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 :=
    hint_le (by norm_num) Real.hasDerivAt_sin
      (fun x ↦ ((hasDerivAt_id' x).sub (hd_poly (by decide : 1 ≤ 3) x)).add
        (hd_poly (by decide : 1 ≤ 5) x))
      (fun x hx ↦ by norm_num [Nat.factorial]; linarith [hc4_le x hx])
  have hc6_ge : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x :=
    hint_le (by norm_num)
      (fun x ↦ (((hasDerivAt_const x (1 : ℝ)).sub (hd_poly (by decide : 1 ≤ 2) x)).add
        (hd_poly (by decide : 1 ≤ 4) x)).sub (hd_poly (by decide : 1 ≤ 6) x))
      Real.hasDerivAt_cos
      (fun x hx ↦ by norm_num [Nat.factorial]; linarith [hs5_le x hx])
  have hs7_ge : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x :=
    hint_le (by norm_num)
      (fun x ↦ (((hasDerivAt_id' x).sub (hd_poly (by decide : 1 ≤ 3) x)).add
        (hd_poly (by decide : 1 ≤ 5) x)).sub (hd_poly (by decide : 1 ≤ 7) x))
      Real.hasDerivAt_sin
      (fun x hx ↦ by norm_num [Nat.factorial]; linarith [hc6_ge x hx])
  have hc8_le : ∀ x : ℝ, 0 ≤ x →
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 :=
    hint_le (by norm_num) Real.hasDerivAt_cos
      (fun x ↦ ((((hasDerivAt_const x (1 : ℝ)).sub (hd_poly (by decide : 1 ≤ 2) x)).add
        (hd_poly (by decide : 1 ≤ 4) x)).sub (hd_poly (by decide : 1 ≤ 6) x)).add
        (hd_poly (by decide : 1 ≤ 8) x))
      (fun x hx ↦ by norm_num [Nat.factorial]; linarith [hs7_ge x hx])
  have hs9_le : ∀ x : ℝ, 0 ≤ x →
      Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 :=
    hint_le (by norm_num) Real.hasDerivAt_sin
      (fun x ↦ ((((hasDerivAt_id' x).sub (hd_poly (by decide : 1 ≤ 3) x)).add
        (hd_poly (by decide : 1 ≤ 5) x)).sub (hd_poly (by decide : 1 ≤ 7) x)).add
        (hd_poly (by decide : 1 ≤ 9) x))
      (fun x hx ↦ by norm_num [Nat.factorial]; linarith [hc8_le x hx])
  have hc10_ge : ∀ x : ℝ, 0 ≤ x →
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤
        Real.cos x :=
    hint_le (by norm_num)
      (fun x ↦ (((((hasDerivAt_const x (1 : ℝ)).sub (hd_poly (by decide : 1 ≤ 2) x)).add
        (hd_poly (by decide : 1 ≤ 4) x)).sub (hd_poly (by decide : 1 ≤ 6) x)).add
        (hd_poly (by decide : 1 ≤ 8) x)).sub (hd_poly (by decide : 1 ≤ 10) x))
      Real.hasDerivAt_cos
      (fun x hx ↦ by norm_num [Nat.factorial]; linarith [hs9_le x hx])
  have hs11_ge : ∀ x : ℝ, 0 ≤ x →
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤
        Real.sin x :=
    hint_le (by norm_num)
      (fun x ↦ (((((hasDerivAt_id' x).sub (hd_poly (by decide : 1 ≤ 3) x)).add
        (hd_poly (by decide : 1 ≤ 5) x)).sub (hd_poly (by decide : 1 ≤ 7) x)).add
        (hd_poly (by decide : 1 ≤ 9) x)).sub (hd_poly (by decide : 1 ≤ 11) x))
      Real.hasDerivAt_sin
      (fun x hx ↦ by norm_num [Nat.factorial]; linarith [hc10_ge x hx])
  -- Rational brackets for `sin (7 / 10) / (7 / 10)` and `sin (7 / 80) / (7 / 80)`:
  have hsinc_7_10 : (9203109 : ℝ) / 10 ^ 7 ≤ Real.sin (7 / 10) / (7 / 10) := by
    have h1 := hs11_ge (7 / 10) (by norm_num)
    rw [le_div_iff₀ (by norm_num)]
    linarith [show ((9203109 : ℝ) / 10 ^ 7) * (7 / 10) ≤
      (7 / 10 : ℝ) - (7 / 10) ^ 3 / 6 + (7 / 10) ^ 5 / 120 - (7 / 10) ^ 7 / 5040 +
        (7 / 10) ^ 9 / 362880 - (7 / 10) ^ 11 / 39916800 by norm_num]
  have hsinc_7_80 : Real.sin (7 / 80) / (7 / 80) ≤ (9987245 : ℝ) / 10 ^ 7 := by
    have h1 := hs5_le (7 / 80) (by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    linarith [show (7 / 80 : ℝ) - (7 / 80) ^ 3 / 6 + (7 / 80) ^ 5 / 120 ≤
      ((9987245 : ℝ) / 10 ^ 7) * (7 / 80) by norm_num]
  -- 4. Prove `HasIntermediateEuclideanBallGrowth P₃₂ x₀ (7 / 10) c₀ ϑ`:
  set c₀ : ℝ := (2305529 : ℝ) / 10 ^ 7
  set ϑ : ℝ := (815859 : ℝ) / 10 ^ 7
  have hpi_gt_3 : (314 : ℝ) / 100 < Real.pi :=
    (by norm_num : (314 : ℝ) / 100 < 3.141592).trans Real.pi_gt_d6
  have hc32_pos : 0 < c₃₂ := (by norm_num : (0 : ℝ) < 1 - 1 / 10 ^ 10).trans_le hc32_ge_10
  have hgrowth_I32 : ∀ x₀ : BoundaryPoint P₃₂,
      HasIntermediateEuclideanBallGrowth P₃₂ x₀ (7 / 10) c₀ ϑ := by
    intro x₀ r hr
    have hr_lo : (7 : ℝ) / 40 ≤ r := by linarith only [hr.1]
    have hr_hi : r ≤ (7 : ℝ) / 5 := by linarith only [hr.2]
    have hr_pos : 0 < r := (by norm_num : (0 : ℝ) < 7 / 40).trans_le hr_lo
    have hr_le_cpi : r ≤ c₃₂ * Real.pi := by
      have hcmp_r : (7 : ℝ) / 5 ≤ (1 - (1 : ℝ) / 10 ^ 10) * ((314 : ℝ) / 100) := by norm_num
      exact hr_hi.trans
        (hcmp_r.trans (mul_le_mul hc32_ge_10 hpi_gt_3.le (by norm_num) hc32_pos.le))
    obtain ⟨hcap_lo, hcap_hi⟩ := geodesicIcosahedron_ball_measure_sandwich 32 x₀ hr_pos hr_le_cpi
    refine ⟨?_, ?_⟩
    · -- Lower bound via `c₃₂ * r / 2 ≤ 7 / 10` and `hsinc_anti`:
      set u := c₃₂ * r / 2
      have hu_pos : 0 < u := by positivity
      have hu_le : u ≤ 7 / 10 := by
        calc u = c₃₂ * r / 2 := rfl
          _ ≤ (1 * (7 / 5 : ℝ)) / 2 := div_le_div_of_nonneg_right
              (mul_le_mul hc32_le1 hr_hi hr_pos.le zero_le_one) zero_le_two
          _ = 7 / 10 := by norm_num
      have hsinc_u : (9203109 : ℝ) / 10 ^ 7 ≤ Real.sin u / u :=
        hsinc_7_10.trans (hsinc_anti ⟨hu_pos, by linarith only [hu_le, hpi_gt_3]⟩
          ⟨by norm_num, by linarith only [hpi_gt_3]⟩ hu_le)
      have hsin_sq : (((9203109 : ℝ) / 10 ^ 7) ^ 2 / 4) * c₃₂ ^ 2 * r ^ 2 ≤
          Real.sin u ^ 2 := by
        have h1 : ((9203109 : ℝ) / 10 ^ 7) * u ≤ Real.sin u :=
          (le_div_iff₀ hu_pos).mp hsinc_u
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        refine le_trans (le_of_eq ?_) hsq
        dsimp only [u]; ring
      have hc5_ge : (1 - (1 : ℝ) / 10 ^ 10) ^ 5 ≤ c₃₂ ^ 5 :=
        pow_le_pow_left₀ (by norm_num) hc32_ge_10 5
      have hrat_lo : (1 - ϑ) * c₀ ≤
          ((1 - (1 : ℝ) / 10 ^ 10) ^ 5 / 4) * ((9203109 : ℝ) / 10 ^ 7) ^ 2 := by
        dsimp only [ϑ, c₀]; norm_num
      have hstep : (1 - ϑ) * c₀ * r ^ (3 - 1) ≤ c₃₂ ^ 3 * Real.sin u ^ 2 := by
        change (1 - ϑ) * c₀ * r ^ 2 ≤ c₃₂ ^ 3 * Real.sin u ^ 2
        calc (1 - ϑ) * c₀ * r ^ 2
            ≤ (((1 - (1 : ℝ) / 10 ^ 10) ^ 5 / 4) * ((9203109 : ℝ) / 10 ^ 7) ^ 2) * r ^ 2 :=
              mul_le_mul_of_nonneg_right hrat_lo (sq_nonneg r)
          _ ≤ (c₃₂ ^ 5 / 4 * ((9203109 : ℝ) / 10 ^ 7) ^ 2) * r ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hc5_ge (by norm_num)) (by norm_num))
                (sq_nonneg r)
          _ = c₃₂ ^ 3 * ((((9203109 : ℝ) / 10 ^ 7) ^ 2 / 4) * c₃₂ ^ 2 * r ^ 2) := by ring
          _ ≤ c₃₂ ^ 3 * Real.sin u ^ 2 :=
              mul_le_mul_of_nonneg_left hsin_sq (pow_nonneg hc32_pos.le 3)
      exact hstep.trans hcap_lo
    · -- Upper bound via `7 / 80 ≤ r / (2 * c₃₂)` and `hsinc_anti`:
      set v := r / (2 * c₃₂)
      have hv_ge : (7 : ℝ) / 80 ≤ v := by
        dsimp only [v]
        calc (7 : ℝ) / 80 = ((7 : ℝ) / 40) / 2 := by norm_num
          _ ≤ r / 2 := div_le_div_of_nonneg_right hr_lo zero_le_two
          _ ≤ r / (2 * c₃₂) := div_le_div_of_nonneg_left hr_pos.le (by positivity)
              (by linarith only [hc32_le1])
      have hv_lt_pi : v < Real.pi := by
        dsimp only [v]
        have hv_ub : r / (2 * c₃₂) ≤ (7 / 5 : ℝ) / (2 * (1 - (1 : ℝ) / 10 ^ 10)) :=
          div_le_div₀ (by norm_num) hr_hi (by norm_num) (by linarith only [hc32_ge_10])
        have hv_cmp : (7 / 5 : ℝ) / (2 * (1 - (1 : ℝ) / 10 ^ 10)) < 314 / 100 := by norm_num
        exact hv_ub.trans_lt (hv_cmp.trans hpi_gt_3)
      have hsinc_v : Real.sin v / v ≤ (9987245 : ℝ) / 10 ^ 7 :=
        (hsinc_anti ⟨by norm_num, by linarith only [hpi_gt_3]⟩
          ⟨(by norm_num : (0 : ℝ) < 7 / 80).trans_le hv_ge, hv_lt_pi⟩ hv_ge).trans hsinc_7_80
      have hv_pos : 0 < v := (by norm_num : (0 : ℝ) < 7 / 80).trans_le hv_ge
      have hsin_v_pos : 0 ≤ Real.sin v :=
        (Real.sin_pos_of_pos_of_lt_pi hv_pos hv_lt_pi).le
      have hsin_sq : Real.sin v ^ 2 ≤
          (((9987245 : ℝ) / 10 ^ 7) ^ 2 / (4 * c₃₂ ^ 2)) * r ^ 2 := by
        have h1 : Real.sin v ≤ ((9987245 : ℝ) / 10 ^ 7) * v :=
          (div_le_iff₀ hv_pos).mp hsinc_v
        have hsq := pow_le_pow_left₀ hsin_v_pos h1 2
        refine hsq.trans_eq ?_
        dsimp only [v]; field_simp [hc32_pos.ne']; ring
      have hc6_inv : (c₃₂ ^ 6)⁻¹ ≤ ((1 - (1 : ℝ) / 10 ^ 10) ^ 6)⁻¹ :=
        inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hc32_ge_10 6)
      have hrat_hi : (((9987245 : ℝ) / 10 ^ 7) ^ 2 / 4) *
          ((1 - (1 : ℝ) / 10 ^ 10) ^ 6)⁻¹ ≤ (1 + ϑ) * c₀ := by
        dsimp only [ϑ, c₀]; norm_num
      change (boundaryMeasure P₃₂ (Metric.ball x₀ r)).toReal ≤ (1 + ϑ) * c₀ * r ^ 2
      calc (boundaryMeasure P₃₂ (Metric.ball x₀ r)).toReal
          ≤ (c₃₂ ^ 4)⁻¹ * Real.sin v ^ 2 := hcap_hi
        _ ≤ (c₃₂ ^ 4)⁻¹ * ((((9987245 : ℝ) / 10 ^ 7) ^ 2 / (4 * c₃₂ ^ 2)) * r ^ 2) :=
            mul_le_mul_of_nonneg_left hsin_sq (inv_nonneg.mpr (pow_nonneg hc32_pos.le 4))
        _ = ((((9987245 : ℝ) / 10 ^ 7) ^ 2 / 4) * (c₃₂ ^ 6)⁻¹) * r ^ 2 := by
            field_simp [hc32_pos.ne']
        _ ≤ ((((9987245 : ℝ) / 10 ^ 7) ^ 2 / 4) *
              ((1 - (1 : ℝ) / 10 ^ 10) ^ 6)⁻¹) * r ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc6_inv (by norm_num)) (sq_nonneg r)
        _ ≤ (1 + ϑ) * c₀ * r ^ 2 := mul_le_mul_of_nonneg_right hrat_hi (sq_nonneg r)
  exact hgrowth_I32

/-- **Theorem `thm_I32_dimension_optimality_witness` (`prop:dimension-optimality-nets(3)`,
`AlexandrovSpectralPolytopes-2026.tex` L2066–2069, L2125–2147)**:
concrete finite geodesic icosahedral witness $I_{32} := \text{`geodesicIcosahedron 32`}$
($|V_{32}| = 10 \cdot 4^{32} + 2$) refuting weak $4 R_{\partial I_{32}}\text{-}\mathsf{CD}(0, 3/2)$
and weak $4 R_{\partial I_{32}}\text{-}\mathsf{CD}(0, 1)$ while $\rho_{\mathrm{vol}}(I_k) < 8.2$ for
every $k \ge 1$:
1. **Uniform bounded Voronoi mass ratio (`L2067`, `L2132`)**:
   `∀ k ≥ 1, voronoiMassRatio (geodesicIcosahedron k) _ < 82 / 10`;
2. **Certified covering radius & inball height at $k_* = 32$ (`L2068`, `L2134–2135`)**:
   `boundaryVoronoiRadius (geodesicIcosahedron 32) _ ≤ 17787 / 10 ^ 14 ≤ 1779 / 10 ^ 13` and
   `1 - 16 / 10 ^ 21 < icoInballRadius 32 ≤ 1`;
3. **Radial Jacobian spherical-cap sandwich (`L2137`)**:
   for all $x_0 \in \partial I_{32}$ and $r \in (0, c_{32} \pi]$,
   $c_{32}^3 \sin^2(c_{32} r / 2) \le \mu_{32}(B_{\partial I_{32}}(x_0, r)) \le
     c_{32}^{-4} \sin^2(r / (2 c_{32}))$;
4. **Certified mesoscopic growth, tail mass $< 7.23 \times 10^{-7}$, and entropy gap
   $< 0.04368 < 0.04416$ (`L2140–2146`)**;
5. **Unconditional refutation of weak $4 R_{\partial I_{32}}\text{-}\mathsf{CD}(0, N)$ for all
   $N \in [1, 3 / 2]$ (in particular $N = 3 / 2$ and $N = 1$)**. -/
theorem thm_I32_dimension_optimality_witness :
    let P₃₂ := geodesicIcosahedron 32
    let R₃₂ := boundaryVoronoiRadius P₃₂ (by decide)
    let c₃₂ := icoInballRadius 32
    let η₃₂ := R₃₂ / (7 / 10 : ℝ)
    let c_quad₃₂ := min (((3 / 100 : ℝ) - (1 + (1 / 5 : ℝ)) * η₃₂) ^ 2)
      ((1 - (1 / 5 : ℝ)) ^ 2 * ((1 / 5 : ℝ) + (3 / 100 : ℝ) - η₃₂) ^ 2)
    let B_tail₃₂ :=
      (16 * (1 / 5 : ℝ) * (1 - (1 / 5 : ℝ)) * (1 + η₃₂) * η₃₂ + 16 * η₃₂ ^ 2) / c_quad₃₂
    (∀ k : ℕ, 1 ≤ k → voronoiMassRatio (geodesicIcosahedron k) (by decide) < 82 / 10) ∧
    (R₃₂ ≤ (17787 : ℝ) / 10 ^ 14 ∧ R₃₂ ≤ (1779 : ℝ) / 10 ^ 13) ∧
    (1 - (16 : ℝ) / 10 ^ 21 < c₃₂ ∧ c₃₂ ≤ 1) ∧
    (∀ (x₀ : BoundaryPoint P₃₂) {r : ℝ}, 0 < r → r ≤ c₃₂ * Real.pi →
      c₃₂ ^ 3 * Real.sin (c₃₂ * r / 2) ^ 2 ≤ (boundaryMeasure P₃₂ (Metric.ball x₀ r)).toReal ∧
        (boundaryMeasure P₃₂ (Metric.ball x₀ r)).toReal ≤
          (c₃₂ ^ 4)⁻¹ * Real.sin (r / (2 * c₃₂)) ^ 2) ∧
    (∃ (c₀ ϑ : ℝ),
      c₀ = (2305529 : ℝ) / 10 ^ 7 ∧
      0 < ϑ ∧ ϑ < (81586 : ℝ) / 10 ^ 6 ∧
      (∀ x₀ : BoundaryPoint P₃₂, HasIntermediateEuclideanBallGrowth P₃₂ x₀ (7 / 10) c₀ ϑ) ∧
      η₃₂ ≤ (2541 : ℝ) / 10 ^ 13 ∧
      B_tail₃₂ < (723 : ℝ) / 10 ^ 9 ∧
      (1 + ϑ) ^ (2 / 3 : ℝ) *
          (((1 / 5 : ℝ) + 3 / 100 + η₃₂) ^ 2 * c₀ * (7 / 10 : ℝ) ^ 2) ^ (2 / 3 : ℝ) +
          B_tail₃₂ ^ (1 / 3 : ℝ) < (4368 : ℝ) / 100000 ∧
      (4416 : ℝ) / 100000 <
        (1 / 5 : ℝ) * (1 - ϑ) ^ (2 / 3 : ℝ) *
          ((1 - η₃₂) ^ 2 * c₀ * (7 / 10 : ℝ) ^ 2) ^ (2 / 3 : ℝ)) ∧
    ¬ RoughCD (boundaryVertexMMS P₃₂ (by decide)) (4 * R₃₂) 0 (3 / 2) ∧
    ¬ RoughCD (boundaryVertexMMS P₃₂ (by decide)) (4 * R₃₂) 0 1 ∧
    (∀ N ∈ Set.Icc (1 : ℝ) (3 / 2),
      ¬ RoughCD (boundaryVertexMMS P₃₂ (by decide)) (4 * R₃₂) 0 N) := by
  set P₃₂ := geodesicIcosahedron 32
  set R₃₂ := boundaryVoronoiRadius P₃₂ (by decide)
  set c₃₂ := icoInballRadius 32
  obtain ⟨hR32_le_17787, hR32_le_1779, hc32_gt, hc32_le1, hc32_ge_10⟩ :=
    geodesicIcosahedron32_radius_and_inball
  set c₀ : ℝ := (2305529 : ℝ) / 10 ^ 7
  set ϑ : ℝ := (815859 : ℝ) / 10 ^ 7
  have hgrowth_I32 : ∀ x₀ : BoundaryPoint P₃₂,
      HasIntermediateEuclideanBallGrowth P₃₂ x₀ (7 / 10) c₀ ϑ :=
    geodesicIcosahedron32_ball_growth
  -- 5. Verify `η₃₂ ≤ 2.541e-10`, `B_tail₃₂ < 7.23e-7`, and `< 0.04368 < 0.04416 < ...`:
  set η₃₂ := R₃₂ / (7 / 10 : ℝ)
  have hη_nn : 0 ≤ η₃₂ := div_nonneg (boundaryVoronoiRadius_nonneg P₃₂ (by decide)) (by norm_num)
  let η_ub : ℝ := (2541 : ℝ) / 10 ^ 13
  have hη_le : η₃₂ ≤ η_ub := by
    dsimp only [η₃₂, η_ub]
    exact (div_le_div_of_nonneg_right hR32_le_17787 (by norm_num)).trans (by norm_num)
  set c_quad₃₂ := min (((3 / 100 : ℝ) - (1 + (1 / 5 : ℝ)) * η₃₂) ^ 2)
    ((1 - (1 / 5 : ℝ)) ^ 2 * ((1 / 5 : ℝ) + (3 / 100 : ℝ) - η₃₂) ^ 2)
  set B_tail₃₂ :=
    (16 * (1 / 5 : ℝ) * (1 - (1 / 5 : ℝ)) * (1 + η₃₂) * η₃₂ + 16 * η₃₂ ^ 2) / c_quad₃₂
  let cq_lb : ℝ := ((3 / 100 : ℝ) - (6 / 5 : ℝ) * η_ub) ^ 2
  have hcq_ge : cq_lb ≤ c_quad₃₂ := by
    refine le_min ?_ ?_
    · exact pow_le_pow_left₀ (by dsimp [η_ub]; norm_num)
        (by dsimp [η_ub] at hη_le ⊢; linarith only [hη_le]) 2
    · have h1 : (4 / 5 : ℝ) * ((23 / 100 : ℝ) - η_ub) ≤
          (4 / 5 : ℝ) * ((23 / 100 : ℝ) - η₃₂) := by
        dsimp only [η_ub] at hη_le ⊢; linarith only [hη_le]
      have hsq := pow_le_pow_left₀ (by dsimp [η_ub]; norm_num) h1 2
      have hcmp : cq_lb ≤ ((4 / 5 : ℝ) * ((23 / 100 : ℝ) - η_ub)) ^ 2 := by
        dsimp [cq_lb, η_ub]; norm_num
      exact hcmp.trans (hsq.trans_eq (by ring))
  have hB_nn : 0 ≤ B_tail₃₂ :=
    div_nonneg (by positivity)
      ((by dsimp [cq_lb, η_ub]; norm_num : (0 : ℝ) < cq_lb).trans_le hcq_ge).le
  have hB_le_rat : B_tail₃₂ ≤
      (16 * (1 / 5 : ℝ) * (4 / 5 : ℝ) * (1 + η_ub) * η_ub + 16 * η_ub ^ 2) / cq_lb := by
    have hnum : 16 * (1 / 5 : ℝ) * (1 - (1 / 5 : ℝ)) * (1 + η₃₂) * η₃₂ + 16 * η₃₂ ^ 2 ≤
        16 * (1 / 5 : ℝ) * (4 / 5 : ℝ) * (1 + η_ub) * η_ub + 16 * η_ub ^ 2 := by
      have h1 : 16 * (1 / 5 : ℝ) * (1 - (1 / 5 : ℝ)) = 16 * (1 / 5 : ℝ) * (4 / 5 : ℝ) := by
        norm_num
      rw [h1]
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hη_le) (by norm_num))
          hη_le hη_nn (by dsimp [η_ub]; norm_num))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη_nn hη_le 2) (by norm_num))
    have hcq_pos : 0 < cq_lb := by dsimp [cq_lb, η_ub]; norm_num
    exact (div_le_div_of_nonneg_right hnum (hcq_pos.trans_le hcq_ge).le).trans
      (div_le_div_of_nonneg_left (by dsimp [η_ub]; norm_num) hcq_pos hcq_ge)
  have hB_lt_723 : B_tail₃₂ < (723 : ℝ) / 10 ^ 9 :=
    hB_le_rat.trans_lt (by dsimp [cq_lb, η_ub]; norm_num)
  -- Rational cube helpers for `rpow` (`2 / 3` and `1 / 3`):
  have hrpow_23_lt : ∀ {A q : ℝ}, 0 ≤ A → 0 < q → A ^ 2 < q ^ 3 → A ^ (2 / 3 : ℝ) < q := by
    intro A q hA hq hlt
    rw [← (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hA _) hq.le (by norm_num : (0 : ℝ) < 3)),
      ← Real.rpow_mul hA, show (2 / 3 : ℝ) * 3 = 2 by norm_num, Real.rpow_two,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hlt
  have hrpow_13_lt : ∀ {B q : ℝ}, 0 ≤ B → 0 < q → B < q ^ 3 → B ^ (1 / 3 : ℝ) < q := by
    intro B q hB hq hlt
    rw [← (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hB _) hq.le (by norm_num : (0 : ℝ) < 3)),
      ← Real.rpow_mul hB, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hlt
  have hlt_rpow_23 : ∀ {A q : ℝ}, 0 ≤ A → 0 ≤ q → q ^ 3 < A ^ 2 → q < A ^ (2 / 3 : ℝ) := by
    intro A q hA hq hlt
    rw [← (Real.rpow_lt_rpow_iff hq (Real.rpow_nonneg hA _) (by norm_num : (0 : ℝ) < 3)),
      ← Real.rpow_mul hA, show (2 / 3 : ℝ) * 3 = 2 by norm_num, Real.rpow_two,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hlt
  set m_cut_ub := (1 + ϑ) * c₀ * (((1 / 5 : ℝ) + 3 / 100 + η₃₂) * (7 / 10 : ℝ)) ^ 2
  set m_S1_lb := (1 - ϑ) * c₀ * ((1 - η₃₂) * (7 / 10 : ℝ)) ^ 2
  have hm_cut_eq : (1 + ϑ) ^ (2 / 3 : ℝ) *
      (((1 / 5 : ℝ) + 3 / 100 + η₃₂) ^ 2 * c₀ * (7 / 10 : ℝ) ^ 2) ^ (2 / 3 : ℝ) =
      m_cut_ub ^ (2 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by dsimp [ϑ]; norm_num) (by positivity)]
    congr 1; dsimp only [m_cut_ub]; ring
  have hm_S1_eq : (1 - ϑ) ^ (2 / 3 : ℝ) *
      ((1 - η₃₂) ^ 2 * c₀ * (7 / 10 : ℝ) ^ 2) ^ (2 / 3 : ℝ) =
      m_S1_lb ^ (2 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by dsimp [ϑ]; norm_num) (by positivity)]
    congr 1; dsimp only [m_S1_lb]; ring
  have hm_cut_lt : m_cut_ub ^ (2 / 3 : ℝ) < (34702 : ℝ) / 10 ^ 6 := by
    refine hrpow_23_lt (by dsimp [m_cut_ub, ϑ, c₀]; positivity) (by norm_num) ?_
    have hle : m_cut_ub ≤ (1 + ϑ) * c₀ * (((23 / 100 : ℝ) + η_ub) * (7 / 10 : ℝ)) ^ 2 := by
      dsimp only [m_cut_ub]
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [ϑ, c₀]; norm_num)
      exact pow_le_pow_left₀ (by positivity)
        (by dsimp [η_ub] at hη_le ⊢; linarith only [hη_le]) 2
    have hsq := pow_le_pow_left₀ (by dsimp [m_cut_ub, ϑ, c₀]; positivity) hle 2
    exact hsq.trans_lt (by dsimp [ϑ, c₀, η_ub]; norm_num)
  have hB_rpow_lt : B_tail₃₂ ^ (1 / 3 : ℝ) < (8976 : ℝ) / 10 ^ 6 := by
    refine hrpow_13_lt hB_nn (by norm_num) ?_
    exact hB_le_rat.trans_lt (by dsimp [cq_lb, η_ub]; norm_num)
  have hlhs_lt_4368 :
      (1 + ϑ) ^ (2 / 3 : ℝ) *
          (((1 / 5 : ℝ) + 3 / 100 + η₃₂) ^ 2 * c₀ * (7 / 10 : ℝ) ^ 2) ^ (2 / 3 : ℝ) +
          B_tail₃₂ ^ (1 / 3 : ℝ) < (4368 : ℝ) / 100000 := by
    rw [hm_cut_eq]
    exact (add_lt_add hm_cut_lt hB_rpow_lt).trans (by norm_num)
  have hrhs_gt_4416 :
      (4416 : ℝ) / 100000 <
        (1 / 5 : ℝ) * (1 - ϑ) ^ (2 / 3 : ℝ) *
          ((1 - η₃₂) ^ 2 * c₀ * (7 / 10 : ℝ) ^ 2) ^ (2 / 3 : ℝ) := by
    have hm_S1_ge : (1 - ϑ) * c₀ * ((1 - η_ub) * (7 / 10 : ℝ)) ^ 2 ≤ m_S1_lb := by
      dsimp only [m_S1_lb]
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [ϑ, c₀]; norm_num)
      exact pow_le_pow_left₀ (by dsimp [η_ub]; norm_num)
        (by dsimp [η_ub] at hη_le ⊢; linarith only [hη_le]) 2
    have hm_S1_nn : 0 ≤ m_S1_lb :=
      (by dsimp [ϑ, c₀, η_ub]; norm_num : (0 : ℝ) ≤ _).trans hm_S1_ge
    have hgt : (2208 : ℝ) / 10000 < m_S1_lb ^ (2 / 3 : ℝ) := by
      refine hlt_rpow_23 hm_S1_nn (by norm_num) ?_
      have hsq := pow_le_pow_left₀ (by dsimp [ϑ, c₀, η_ub]; norm_num) hm_S1_ge 2
      exact (by dsimp [ϑ, c₀, η_ub]; norm_num :
        ((2208 : ℝ) / 10000) ^ 3 < _).trans_le hsq
    calc (4416 : ℝ) / 100000
        = (1 / 5 : ℝ) * ((2208 : ℝ) / 10000) := by norm_num
      _ < (1 / 5 : ℝ) * m_S1_lb ^ (2 / 3 : ℝ) := mul_lt_mul_of_pos_left hgt (by norm_num)
      _ = (1 / 5 : ℝ) * (1 - ϑ) ^ (2 / 3 : ℝ) *
            ((1 - η₃₂) ^ 2 * c₀ * (7 / 10 : ℝ) ^ 2) ^ (2 / 3 : ℝ) := by
          rw [mul_assoc, hm_S1_eq]
  -- 6. Apply `not_roughCD_of_vertex_cut_test` via direct cap bound `sin v ≤ v` at `r_cut`:
  have hrefute_all : ∀ N ∈ Set.Icc (1 : ℝ) (3 / 2),
      ¬ RoughCD (boundaryVertexMMS P₃₂ (by decide)) (4 * R₃₂) 0 N := by
    intro N hN
    obtain ⟨x₀⟩ := BoundaryPoint.nonempty P₃₂ (by decide)
    have hη_lt_100 : η₃₂ < 1 / 100 := hη_le.trans_lt (by dsimp [η_ub]; norm_num)
    have hr1_mem : (1 - η₃₂) * (7 / 10 : ℝ) ∈
        Set.Icc ((7 / 10 : ℝ) / 4) (2 * (7 / 10 : ℝ)) :=
      ⟨by linarith only [hη_lt_100], by linarith only [hη_nn]⟩
    have hm_S1_pos : 0 < m_S1_lb := by
      have : (0 : ℝ) < 1 - η₃₂ := by linarith only [hη_lt_100]
      dsimp only [m_S1_lb, ϑ, c₀]; positivity
    have hball_S1 : m_S1_lb ≤
        (boundaryMeasure P₃₂ (Metric.ball x₀ ((1 - η₃₂) * (7 / 10 : ℝ)))).toReal :=
      (hgrowth_I32 x₀ _ hr1_mem).1
    -- Direct spherical-cap upper bound at `r_cut = (1/5 + 3/100 + η₃₂) * (7 / 10)`:
    set r_cut := ((1 / 5 : ℝ) + 3 / 100 + η₃₂) * (7 / 10 : ℝ)
    let m_cut2 := (1 / 4 : ℝ) * ((1 - (1 : ℝ) / 10 ^ 10) ^ 6)⁻¹ * r_cut ^ 2
    have hc32_pos : 0 < c₃₂ := (by norm_num : (0 : ℝ) < 1 - 1 / 10 ^ 10).trans_le hc32_ge_10
    have hrcut_pos : 0 < r_cut := by dsimp [r_cut]; positivity
    have hball_cut2 : (boundaryMeasure P₃₂ (Metric.ball x₀ r_cut)).toReal ≤ m_cut2 := by
      have hpi_gt_3 : (314 : ℝ) / 100 < Real.pi :=
        (by norm_num : (314 : ℝ) / 100 < 3.141592).trans Real.pi_gt_d6
      have hrcut_le_cpi : r_cut ≤ c₃₂ * Real.pi := by
        have h1 : r_cut ≤ (24 / 100 : ℝ) * (7 / 10 : ℝ) := by
          dsimp only [r_cut]; linarith only [hη_lt_100]
        have h2 : (24 / 100 : ℝ) * (7 / 10 : ℝ) ≤
            (1 - (1 : ℝ) / 10 ^ 10) * ((314 : ℝ) / 100) := by norm_num
        exact h1.trans (h2.trans (mul_le_mul hc32_ge_10 hpi_gt_3.le (by norm_num) hc32_pos.le))
      have hcap := (geodesicIcosahedron_ball_measure_sandwich 32 x₀ hrcut_pos hrcut_le_cpi).2
      have hv_lt_pi : r_cut / (2 * c₃₂) < Real.pi := by
        have h1 : r_cut / (2 * c₃₂) ≤
            ((24 / 100 : ℝ) * (7 / 10 : ℝ)) / (2 * (1 - (1 : ℝ) / 10 ^ 10)) :=
          div_le_div₀ (by norm_num)
            (by dsimp only [r_cut]; linarith only [hη_lt_100])
            (by norm_num) (by linarith only [hc32_ge_10])
        exact h1.trans_lt ((by norm_num : _ < (314 : ℝ) / 100).trans hpi_gt_3)
      have hsin_nn : 0 ≤ Real.sin (r_cut / (2 * c₃₂)) :=
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) hv_lt_pi).le
      have hsin_sq : Real.sin (r_cut / (2 * c₃₂)) ^ 2 ≤ (r_cut / (2 * c₃₂)) ^ 2 :=
        pow_le_pow_left₀ hsin_nn (Real.sin_le (by positivity)) 2
      have hc6_inv : (c₃₂ ^ 6)⁻¹ ≤ ((1 - (1 : ℝ) / 10 ^ 10) ^ 6)⁻¹ :=
        inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hc32_ge_10 6)
      calc (boundaryMeasure P₃₂ (Metric.ball x₀ r_cut)).toReal
          ≤ (c₃₂ ^ 4)⁻¹ * Real.sin (r_cut / (2 * c₃₂)) ^ 2 := hcap
        _ ≤ (c₃₂ ^ 4)⁻¹ * (r_cut / (2 * c₃₂)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsin_sq (inv_nonneg.mpr (pow_nonneg hc32_pos.le 4))
        _ = (1 / 4 : ℝ) * (c₃₂ ^ 6)⁻¹ * r_cut ^ 2 := by field_simp [hc32_pos.ne']; ring
        _ ≤ m_cut2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc6_inv (by norm_num)) (sq_nonneg r_cut)
    have hm_cut2_lt : m_cut2 ^ (2 / 3 : ℝ) < (3477 : ℝ) / 10 ^ 5 := by
      refine hrpow_23_lt (by dsimp [m_cut2]; positivity) (by norm_num) ?_
      have hle : m_cut2 ≤ (1 / 4 : ℝ) * ((1 - (1 : ℝ) / 10 ^ 10) ^ 6)⁻¹ *
          (((23 / 100 : ℝ) + η_ub) * (7 / 10 : ℝ)) ^ 2 := by
        dsimp only [m_cut2, r_cut]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact pow_le_pow_left₀ (by positivity)
          (by dsimp [η_ub] at hη_le ⊢; linarith only [hη_le]) 2
      have hsq := pow_le_pow_left₀ (by dsimp [m_cut2]; positivity) hle 2
      exact hsq.trans_lt (by dsimp [η_ub]; norm_num)
    refine not_roughCD_of_vertex_cut_test P₃₂ (by decide) x₀ (by norm_num : (0 : ℝ) < 7 / 10)
      ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) < 3 / 100) hN.1 hN.2
      (by norm_num : (1 : ℝ) < 3 / 2)
      (by change (1 + 1 / 5) * η₃₂ < 3 / 100; linarith only [hη_lt_100])
      (by change η₃₂ < 1; linarith only [hη_lt_100])
      hm_S1_pos (by dsimp [m_cut2]; positivity) hball_S1 hball_cut2 ?_
    change m_cut2 ^ (((3 / 2 : ℝ))⁻¹) + B_tail₃₂ ^ (1 - ((3 / 2 : ℝ))⁻¹) ≤
      (1 / 5 : ℝ) * m_S1_lb ^ (((3 / 2 : ℝ))⁻¹)
    rw [show ((3 / 2 : ℝ))⁻¹ = 2 / 3 by norm_num, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num,
      ← hm_S1_eq, ← mul_assoc]
    exact ((add_lt_add hm_cut2_lt hB_rpow_lt).trans (by norm_num)).le.trans hrhs_gt_4416.le
  exact ⟨fun k _ ↦ voronoiMassRatio_geodesicIcosahedron_lt k,
    ⟨hR32_le_17787, hR32_le_1779⟩,
    ⟨hc32_gt, hc32_le1⟩,
    fun x₀ _ hr0 hrpi ↦ geodesicIcosahedron_ball_measure_sandwich 32 x₀ hr0 hrpi,
    ⟨c₀, ϑ, rfl, by dsimp [ϑ]; norm_num, by dsimp [ϑ]; norm_num, hgrowth_I32,
      hη_le, hB_lt_723, hlhs_lt_4368, hrhs_gt_4416⟩,
    hrefute_all (3 / 2) ⟨by norm_num, le_rfl⟩,
    hrefute_all 1 ⟨le_rfl, by norm_num⟩,
    hrefute_all⟩

end RoughRicciPolytopes

end
