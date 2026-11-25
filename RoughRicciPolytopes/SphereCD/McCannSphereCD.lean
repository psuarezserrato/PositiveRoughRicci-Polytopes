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

public import RoughRicciPolytopes.SphereCD.CircleCD
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.Convex.MongeAmpere.Decomposition
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.MeasureTheory.OptimalTransport.Duality.Attainment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic

/-!
# Unconditional `CD((N - 1) / r ^ 2, N)` and `CD((N - 1) / r ^ 2, ∞)` on Round Spheres (`M3`)

This module establishes Sturm's synthetic curvature-dimension conditions unconditionally on round
spheres $S^N(c, r) \subset \mathbb{R}^{N+1}$ (`1 ≤ N`, `0 < r`), without any external geometric
typeclasses:

* `unitSphere_curvatureDimension`: `(SphereMMS N 0 1 one_pos).CurvatureDimension (N - 1) N`
  for `2 ≤ N`.
* `sphere_curvatureDimension`:
  `(SphereMMS N c r hr).CurvatureDimension ((N - 1 : ℝ) / r ^ 2) N` for `1 ≤ N` and `0 < r`.
* `sphere_curvatureDimensionInfinity`:
  `(SphereMMS N c r hr).CurvatureDimensionInfinity ((N - 1 : ℝ) / r ^ 2)` for `1 ≤ N` and `0 < r`.

The higher-dimensional unit-sphere theorem (`2 ≤ N`) uses an ambient radial-cone formulation in
`Euc (N + 1)` that completely avoids manifold chart transitions and Levi-Civita connections:
1. `roundSphereMeasure N 0 1` equals `(N + 1) • (volume.restrict (Shell N)).map radProj`, reducing
   spherical change-of-variables and critical-value nullity for `T_t` to Mathlib's Euclidean
   Jacobian theorem and equal-dimensional Sard lemma on `1`-homogeneous radial extensions.
2. Reversible Kantorovich duality and McCann's antipodal exclusion (`2 ≤ N`) yield optimal
   exponential transport `T_1(x) = exp_x(-∇φ_rad(x))` with `‖∇φ_rad(x)‖ < π` a.e. and injectivity
   of `T_t` (`0 < t ≤ 1`) on a full-measure transport set.
3. Local `2`-homogeneous semi-concavity on open convex cones + Alexandrov's theorem + Minkowski's
   determinant inequality (`LinearMap.IsPositive.det_rpow_add_det_rpow_le`) + spherical distortion
   dimension monotonicity yield Rényi entropy convexity for all `N' ≥ N`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Module Asymptotics
open scoped Classical ENNReal NNReal BigOperators Topology RealInnerProductSpace unitInterval
open scoped Gradient Pointwise

namespace RoughRicciPolytopes

/-! ### 1. Spherical Distortion Comparison and Dimension Monotonicity -/

section SphericalDistortionComparison

private theorem sin_sub_mul_cos_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) :
    0 ≤ Real.sin u - u * Real.cos u := by
  have hd : ∀ x ∈ Icc 0 Real.pi, HasDerivAt (fun x ↦ Real.sin x - x * Real.cos x)
      (x * Real.sin x) x := fun x _ ↦
    ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv
      (by ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hd x (interior_subset hx)).deriv]
      rw [interior_Icc] at hx
      exact mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le))
  have h0 := hm ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0, hupi⟩ hu0
  simpa using h0

private theorem two_mul_sub_three_sin_cos_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) :
    0 ≤ 2 * u - 3 * Real.sin u * Real.cos u + u * (Real.cos u ^ 2 - Real.sin u ^ 2) := by
  let g : ℝ → ℝ := fun x ↦
    2 * x - 3 * Real.sin x * Real.cos x + x * (Real.cos x ^ 2 - Real.sin x ^ 2)
  have hd : ∀ x ∈ Icc 0 Real.pi, HasDerivAt g
      (4 * Real.sin x * (Real.sin x - x * Real.cos x)) x := fun x _ ↦ by
    have hcs : HasDerivAt (fun x ↦ Real.cos x ^ 2 - Real.sin x ^ 2)
        (-4 * Real.sin x * Real.cos x) x :=
      (((Real.hasDerivAt_cos x).pow 2).sub ((Real.hasDerivAt_sin x).pow 2)).congr_deriv (by ring)
    have hsc : HasDerivAt (fun x ↦ Real.sin x * Real.cos x)
        (Real.cos x ^ 2 - Real.sin x ^ 2) x :=
      ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).congr_deriv (by ring)
    have hbase := (((hasDerivAt_id' x).const_mul 2).sub (hsc.const_mul 3)).add
      ((hasDerivAt_id' x).mul hcs)
    refine (hbase.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      dsimp only [g, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)).congr_deriv ?_
    have hsq := Real.sin_sq_add_cos_sq x
    linear_combination -2 * hsq
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hd x (interior_subset hx)).deriv]
      rw [interior_Icc] at hx
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
      have hsub := sin_sub_mul_cos_nonneg hx.1.le hx.2.le
      positivity)
  have h0 := hm ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0, hupi⟩ hu0
  simpa [g] using h0

private theorem sq_add_mul_sin_cos_sub_two_sin_sq_nonneg {u : ℝ} (hu0 : 0 ≤ u)
    (hupi : u ≤ Real.pi) :
    0 ≤ u ^ 2 + u * Real.sin u * Real.cos u - 2 * Real.sin u ^ 2 := by
  let h : ℝ → ℝ := fun x ↦ x ^ 2 + x * Real.sin x * Real.cos x - 2 * Real.sin x ^ 2
  have hd : ∀ x ∈ Icc 0 Real.pi, HasDerivAt h
      (2 * x - 3 * Real.sin x * Real.cos x + x * (Real.cos x ^ 2 - Real.sin x ^ 2)) x :=
    fun x _ ↦ by
      have hsc : HasDerivAt (fun x ↦ Real.sin x * Real.cos x)
          (Real.cos x ^ 2 - Real.sin x ^ 2) x :=
        ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).congr_deriv (by ring)
      have hxsc : HasDerivAt (fun x ↦ x * (Real.sin x * Real.cos x))
          (Real.sin x * Real.cos x + x * (Real.cos x ^ 2 - Real.sin x ^ 2)) x :=
        (((hasDerivAt_id' x).mul hsc).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      have hbase := ((hasDerivAt_pow 2 x).add hxsc).sub
        (((Real.hasDerivAt_sin x).pow 2).const_mul 2)
      refine (hbase.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      simp only [h, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
      ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hd x (interior_subset hx)).deriv]
      rw [interior_Icc] at hx
      exact two_mul_sub_three_sin_cos_nonneg hx.1.le hx.2.le)
  have h0 := hm ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0, hupi⟩ hu0
  simpa [h] using h0

private theorem monotoneOn_sin_sub_mul_cos_div :
    MonotoneOn (fun u ↦ (Real.sin u - u * Real.cos u) / (u ^ 2 * Real.sin u)) (Ioo 0 Real.pi) := by
  have hd : ∀ x ∈ Ioo 0 Real.pi,
      HasDerivAt (fun u ↦ (Real.sin u - u * Real.cos u) / (u ^ 2 * Real.sin u))
        ((x * (x ^ 2 + x * Real.sin x * Real.cos x - 2 * Real.sin x ^ 2)) /
          (x ^ 2 * Real.sin x) ^ 2) x := fun x hx ↦ by
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have hden_ne : x ^ 2 * Real.sin x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx.1.ne') hsin.ne'
    have hnum : HasDerivAt (fun u ↦ Real.sin u - u * Real.cos u) (x * Real.sin x) x :=
      ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv
        (by ring)
    have hden : HasDerivAt (fun u ↦ u ^ 2 * Real.sin u)
        (2 * x * Real.sin x + x ^ 2 * Real.cos x) x :=
      ((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_sin x)).congr_deriv (by ring)
    refine (hnum.div hden hden_ne).congr_deriv ?_
    congr 1
    have hsq := Real.sin_sq_add_cos_sq x
    linear_combination x ^ 3 * hsq
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 Real.pi)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ ?_)
  have hx' : x ∈ Ioo 0 Real.pi := interior_subset hx
  rw [(hd x hx').deriv]
  exact div_nonneg
    (mul_nonneg hx'.1.le (sq_add_mul_sin_cos_sub_two_sin_sq_nonneg hx'.1.le hx'.2.le))
    (sq_nonneg _)

/-- Fundamental 1D spherical distortion comparison: for `0 < s ≤ 1`, `0 < α ≤ 1`, and
`0 < θ < π`, `(sin (s * α * θ) / (s * sin (α * θ))) ≤ (sin (s * θ) / (s * sin θ)) ^ (α ^ 2)`. -/
private theorem sin_mul_div_le_rpow_sin_mul_div {s α θ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    Real.sin (s * (α * θ)) / (s * Real.sin (α * θ)) ≤
      (Real.sin (s * θ) / (s * Real.sin θ)) ^ (α ^ 2) := by
  have hαθ0 : 0 < α * θ := mul_pos hα0 hθ0
  have hαθpi : α * θ < Real.pi := (mul_le_of_le_one_left hθ0.le hα1).trans_lt hθpi
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hsin_αθ : 0 < Real.sin (α * θ) := Real.sin_pos_of_pos_of_lt_pi hαθ0 hαθpi
  let F : ℝ → ℝ := fun r ↦
    Real.log (Real.sin (r * (α * θ)) / (r * Real.sin (α * θ))) -
      α ^ 2 * Real.log (Real.sin (r * θ) / (r * Real.sin θ))
  have hd : ∀ r ∈ Icc s 1, HasDerivAt F
      (r * α ^ 2 * θ ^ 2 *
        ((Real.sin (r * θ) - r * θ * Real.cos (r * θ)) / ((r * θ) ^ 2 * Real.sin (r * θ)) -
          (Real.sin (r * (α * θ)) - r * (α * θ) * Real.cos (r * (α * θ))) /
            ((r * (α * θ)) ^ 2 * Real.sin (r * (α * θ))))) r := fun r hr ↦ by
    have hr0 : 0 < r := hs0.trans_le hr.1
    have hr1 : r ≤ 1 := hr.2
    have hrθ0 : 0 < r * θ := mul_pos hr0 hθ0
    have hrθpi : r * θ < Real.pi := (mul_le_of_le_one_left hθ0.le hr1).trans_lt hθpi
    have hrαθ0 : 0 < r * (α * θ) := mul_pos hr0 hαθ0
    have hrαθpi : r * (α * θ) < Real.pi := (mul_le_of_le_one_left hαθ0.le hr1).trans_lt hαθpi
    have hs_rθ : 0 < Real.sin (r * θ) := Real.sin_pos_of_pos_of_lt_pi hrθ0 hrθpi
    have hs_rαθ : 0 < Real.sin (r * (α * θ)) := Real.sin_pos_of_pos_of_lt_pi hrαθ0 hrαθpi
    have hlog_u : ∀ {u : ℝ}, 0 < u → u < Real.pi →
        HasDerivAt (fun z ↦ Real.log (Real.sin (z * u) / (z * Real.sin u)))
          ((r * u * Real.cos (r * u) - Real.sin (r * u)) / (r * Real.sin (r * u))) r := by
      intro u hu0 hupi
      have hru0 : 0 < r * u := mul_pos hr0 hu0
      have hrupi : r * u < Real.pi := (mul_le_of_le_one_left hu0.le hr1).trans_lt hupi
      have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hupi
      have hsru : 0 < Real.sin (r * u) := Real.sin_pos_of_pos_of_lt_pi hru0 hrupi
      have hmul : HasDerivAt (fun z ↦ z * u) u r := by
        simpa using (hasDerivAt_id' r).mul_const u
      have hq : HasDerivAt (fun z ↦ Real.sin (z * u) / (z * Real.sin u))
          ((u * Real.cos (r * u) * (r * Real.sin u) - Real.sin (r * u) * Real.sin u) /
            (r * Real.sin u) ^ 2) r := by
        refine (hmul.sin.div ((hasDerivAt_id' r).mul_const (Real.sin u))
          (mul_pos hr0 hsu).ne').congr_deriv ?_
        ring
      refine (hq.log (div_pos hsru (mul_pos hr0 hsu)).ne').congr_deriv ?_
      have hr_ne : r ≠ 0 := hr0.ne'
      have hsu_ne : Real.sin u ≠ 0 := hsu.ne'
      have hsru_ne : Real.sin (r * u) ≠ 0 := hsru.ne'
      field_simp
    refine ((hlog_u hαθ0 hαθpi).sub ((hlog_u hθ0 hθpi).const_mul (α ^ 2))).congr_deriv ?_
    have hr_ne : r ≠ 0 := hr0.ne'
    have hα_ne : α ≠ 0 := hα0.ne'
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    have hs1_ne : Real.sin (r * θ) ≠ 0 := hs_rθ.ne'
    have hs2_ne : Real.sin (r * (α * θ)) ≠ 0 := hs_rαθ.ne'
    field_simp
    ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc s 1)
    (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      have hr' : r ∈ Icc s 1 := interior_subset hr
      rw [(hd r hr').deriv]
      have hr0 : 0 < r := hs0.trans_le hr'.1
      have hrθ_mem : r * θ ∈ Ioo 0 Real.pi :=
        ⟨mul_pos hr0 hθ0, (mul_le_of_le_one_left hθ0.le hr'.2).trans_lt hθpi⟩
      have hrαθ_mem : r * (α * θ) ∈ Ioo 0 Real.pi :=
        ⟨mul_pos hr0 hαθ0, (mul_le_of_le_one_left hαθ0.le hr'.2).trans_lt hαθpi⟩
      have hle_arg : r * (α * θ) ≤ r * θ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr0.le hα1) hθ0.le
      have hmono := monotoneOn_sin_sub_mul_cos_div hrαθ_mem hrθ_mem hle_arg
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hmono))
  have hFs_le : F s ≤ F 1 := hm ⟨le_rfl, hs1⟩ ⟨hs1, le_rfl⟩ hs1
  have hF1 : F 1 = 0 := by
    dsimp only [F]
    rw [one_mul, one_mul, one_mul, one_mul, div_self hsin_αθ.ne', div_self hsin_θ.ne',
      Real.log_one, mul_zero, sub_zero]
  rw [hF1] at hFs_le
  have hq1_pos : 0 < Real.sin (s * (α * θ)) / (s * Real.sin (α * θ)) :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hs0 hαθ0)
      ((mul_le_of_le_one_left hαθ0.le hs1).trans_lt hαθpi)) (mul_pos hs0 hsin_αθ)
  have hq2_pos : 0 < Real.sin (s * θ) / (s * Real.sin θ) :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hs0 hθ0)
      ((mul_le_of_le_one_left hθ0.le hs1).trans_lt hθpi)) (mul_pos hs0 hsin_θ)
  have hlog_le : Real.log (Real.sin (s * (α * θ)) / (s * Real.sin (α * θ))) ≤
      α ^ 2 * Real.log (Real.sin (s * θ) / (s * Real.sin θ)) := sub_nonpos.mp hFs_le
  rw [Real.rpow_def_of_pos hq2_pos, ← Real.exp_log hq1_pos,
    mul_comm (Real.log (Real.sin (s * θ) / (s * Real.sin θ))) (α ^ 2)]
  exact Real.exp_le_exp.mpr hlog_le

/-- Explicit real formula for `TauCeti.distortionTau (N - 1) N' s θ` when `2 ≤ N`, `N ≤ N'`,
`0 ≤ s ≤ 1`, and `0 ≤ θ < π`. -/
private theorem distortionTau_sphere_eq_ofReal {N : ℕ} (hN : 2 ≤ N) {N' s θ : ℝ}
    (hN' : (N : ℝ) ≤ N') (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    let α := Real.sqrt (((N : ℝ) - 1) / (N' - 1))
    TauCeti.distortionTau ((N : ℝ) - 1) N' s θ =
      ENNReal.ofReal (if θ = 0 then s
        else s ^ (1 / N') * (Real.sin (s * (α * θ)) / Real.sin (α * θ)) ^ (1 - 1 / N')) := by
  intro α
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN'1 : 1 < N' := by linarith
  have hm_pos : 0 < N' - 1 := by linarith
  have hK_pos : 0 < (N : ℝ) - 1 := by linarith
  have hK_le_m : (N : ℝ) - 1 ≤ N' - 1 := by linarith
  have hbound : ((N : ℝ) - 1) * θ ^ 2 < (N' - 1) * Real.pi ^ 2 := by
    have h1 : θ ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ hθpi hθ0 two_ne_zero
    calc ((N : ℝ) - 1) * θ ^ 2 < ((N : ℝ) - 1) * Real.pi ^ 2 :=
          mul_lt_mul_of_pos_left h1 hK_pos
      _ ≤ (N' - 1) * Real.pi ^ 2 := mul_le_mul_of_nonneg_right hK_le_m (sq_nonneg _)
  rw [TauCeti.distortionTau_of_one_lt hN'1 hbound]
  have hexp1_nn : 0 ≤ 1 / N' := by positivity
  have hexp2_nn : 0 ≤ 1 - 1 / N' := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · rw [ite_eq_left rfl, TauCeti.distortionSigma_zero_right,
      ENNReal.ofReal_rpow_of_nonneg hs0 hexp1_nn,
      ENNReal.ofReal_rpow_of_nonneg hs0 hexp2_nn,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0 _)]
    congr 1
    rcases hs0.eq_or_lt with rfl | hs_pos
    · have hsum_pos : 1 / N' + (1 - 1 / N') = 1 := by ring
      rw [← Real.rpow_add' le_rfl (by linarith), hsum_pos, Real.rpow_one]
    · rw [← Real.rpow_add hs_pos, add_sub_cancel, Real.rpow_one]
  · rw [ite_eq_right hθ_pos.ne']
    have hKθ_pos : 0 < ((N : ℝ) - 1) * θ ^ 2 := mul_pos hK_pos (sq_pos_of_pos hθ_pos)
    rw [TauCeti.distortionSigma_of_pos hKθ_pos hbound]
    have hsqrt_eq : Real.sqrt (((N : ℝ) - 1) * θ ^ 2 / (N' - 1)) = α * θ := by
      rw [mul_div_right_comm, Real.sqrt_mul (div_nonneg hK_pos.le hm_pos.le),
        Real.sqrt_sq hθ_pos.le]
    rw [hsqrt_eq]
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hK_pos hm_pos)
    have hα_le1 : α ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one hm_pos).mpr hK_le_m)
    have hαθ_pos : 0 < α * θ := mul_pos hα_pos hθ_pos
    have hαθ_pi : α * θ < Real.pi := (mul_le_of_le_one_left hθ_pos.le hα_le1).trans_lt hθpi
    have hsin_pos : 0 < Real.sin (α * θ) := Real.sin_pos_of_pos_of_lt_pi hαθ_pos hαθ_pi
    have hs_sin_nn : 0 ≤ Real.sin (s * (α * θ)) / Real.sin (α * θ) :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hs0 hαθ_pos.le)
        ((mul_le_of_le_one_left hαθ_pos.le hs1).trans hαθ_pi.le)) hsin_pos.le
    rw [ENNReal.ofReal_rpow_of_nonneg hs0 hexp1_nn,
      ENNReal.ofReal_rpow_of_nonneg hs_sin_nn hexp2_nn,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0 _)]

private theorem distortionTau_sphere_zero_time {N : ℕ} (hN : 2 ≤ N) {N' θ : ℝ}
    (hN' : (N : ℝ) ≤ N') (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    TauCeti.distortionTau ((N : ℝ) - 1) N' 0 θ = 0 := by
  rw [distortionTau_sphere_eq_ofReal hN hN' le_rfl zero_le_one hθ0 hθpi]
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN'_pos : (1 : ℝ) / N' ≠ 0 := one_div_ne_zero (by linarith)
  split_ifs
  · simp
  · rw [Real.zero_rpow hN'_pos, zero_mul, ENNReal.ofReal_zero]

private theorem distortionTau_sphere_one_time {N : ℕ} (hN : 2 ≤ N) {N' θ : ℝ}
    (hN' : (N : ℝ) ≤ N') (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    TauCeti.distortionTau ((N : ℝ) - 1) N' 1 θ = 1 := by
  rw [distortionTau_sphere_eq_ofReal hN hN' zero_le_one le_rfl hθ0 hθpi]
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hm_pos : 0 < N' - 1 := by linarith
  have hK_pos : 0 < (N : ℝ) - 1 := by linarith
  have hK_le_m : (N : ℝ) - 1 ≤ N' - 1 := by linarith
  split_ifs with hθ
  · simp
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ)
    set α := Real.sqrt (((N : ℝ) - 1) / (N' - 1))
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hK_pos hm_pos)
    have hα_le1 : α ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((div_le_one hm_pos).mpr hK_le_m)
    have hsin_pos : 0 < Real.sin (α * θ) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hα_pos hθ_pos)
      ((mul_le_of_le_one_left hθ_pos.le hα_le1).trans_lt hθpi)
    rw [Real.one_rpow, one_mul, one_mul, div_self hsin_pos.ne', Real.one_rpow, ENNReal.ofReal_one]

private theorem distortionTau_sphere_toReal_le_rpow {N : ℕ} (hN : 2 ≤ N) {N' s θ : ℝ}
    (hN' : (N : ℝ) ≤ N') (hs0 : 0 < s) (hs1 : s ≤ 1) (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    0 < (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) s θ).toReal ∧
      (TauCeti.distortionTau ((N : ℝ) - 1) N' s θ).toReal ≤
        s * ((TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) s θ).toReal / s) ^ ((N : ℝ) / N') := by
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hN'_pos : 0 < N' := by linarith
  have hm_pos : 0 < N' - 1 := by linarith
  have hK_pos : 0 < (N : ℝ) - 1 := by linarith
  have hK_le_m : (N : ℝ) - 1 ≤ N' - 1 := by linarith
  rw [distortionTau_sphere_eq_ofReal hN le_rfl hs0.le hs1 hθ0 hθpi,
    distortionTau_sphere_eq_ofReal hN hN' hs0.le hs1 hθ0 hθpi]
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · simp only [↓reduceIte, ENNReal.toReal_ofReal hs0.le, div_self hs0.ne', Real.one_rpow, mul_one]
    exact ⟨hs0, le_rfl⟩
  · simp only [hθ_pos.ne', ↓reduceIte]
    have hαN : Real.sqrt (((N : ℝ) - 1) / ((N : ℝ) - 1)) = 1 := by
      rw [div_self hK_pos.ne', Real.sqrt_one]
    set α := Real.sqrt (((N : ℝ) - 1) / (N' - 1))
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hK_pos hm_pos)
    have hα_le1 : α ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((div_le_one hm_pos).mpr hK_le_m)
    have hα_sq : α ^ 2 = ((N : ℝ) - 1) / (N' - 1) :=
      Real.sq_sqrt (div_nonneg hK_pos.le hm_pos.le)
    have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθpi
    have hsin_sθ : 0 < Real.sin (s * θ) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hs0 hθ_pos)
      ((mul_le_of_le_one_left hθ_pos.le hs1).trans_lt hθpi)
    have hαθ_pos : 0 < α * θ := mul_pos hα_pos hθ_pos
    have hαθ_pi : α * θ < Real.pi := (mul_le_of_le_one_left hθ_pos.le hα_le1).trans_lt hθpi
    have hsin_αθ : 0 < Real.sin (α * θ) := Real.sin_pos_of_pos_of_lt_pi hαθ_pos hαθ_pi
    have hsin_sαθ : 0 < Real.sin (s * (α * θ)) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos hs0 hαθ_pos) ((mul_le_of_le_one_left hαθ_pos.le hs1).trans_lt hαθ_pi)
    rw [hαN, one_mul]
    have hvN_pos : 0 < s ^ (1 / (N : ℝ)) * (Real.sin (s * θ) / Real.sin θ) ^ (1 - 1 / (N : ℝ)) :=
      mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos (div_pos hsin_sθ hsin_θ) _)
    have hvN'_pos : 0 < s ^ (1 / N') *
        (Real.sin (s * (α * θ)) / Real.sin (α * θ)) ^ (1 - 1 / N') :=
      mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos (div_pos hsin_sαθ hsin_αθ) _)
    rw [ENNReal.toReal_ofReal hvN_pos.le, ENNReal.toReal_ofReal hvN'_pos.le]
    refine ⟨hvN_pos, ?_⟩
    set Q_N := Real.sin (s * θ) / (s * Real.sin θ)
    set Q_N' := Real.sin (s * (α * θ)) / (s * Real.sin (α * θ))
    have hQN_pos : 0 < Q_N := div_pos hsin_sθ (mul_pos hs0 hsin_θ)
    have hQN'_pos : 0 < Q_N' := div_pos hsin_sαθ (mul_pos hs0 hsin_αθ)
    have hrewrite : ∀ {M : ℝ} (hM : 0 < M) {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
        (hsin_u : 0 < Real.sin u) (hsin_su : 0 < Real.sin (s * u)),
        s ^ (1 / M) * (Real.sin (s * u) / Real.sin u) ^ (1 - 1 / M) =
          s * (Real.sin (s * u) / (s * Real.sin u)) ^ (1 - 1 / M) := by
      intro M hM u _ _ hsu hssu
      have hq_eq : Real.sin (s * u) / Real.sin u = s * (Real.sin (s * u) / (s * Real.sin u)) := by
        have hs_ne : s ≠ 0 := hs0.ne'
        have hsu_ne : Real.sin u ≠ 0 := hsu.ne'
        field_simp
      rw [hq_eq, Real.mul_rpow hs0.le (div_pos hssu (mul_pos hs0 hsu)).le, ← mul_assoc,
        ← Real.rpow_add hs0, add_sub_cancel, Real.rpow_one]
    rw [hrewrite hN_pos hθ_pos hθpi hsin_θ hsin_sθ,
      hrewrite hN'_pos hαθ_pos hαθ_pi hsin_αθ hsin_sαθ,
      mul_div_cancel_left₀ _ hs0.ne', ← Real.rpow_mul hQN_pos.le]
    have hexp_eq : (1 - 1 / (N : ℝ)) * ((N : ℝ) / N') = α ^ 2 * (1 - 1 / N') := by
      rw [hα_sq]
      have h1 : (N : ℝ) ≠ 0 := hN_pos.ne'
      have h2 : N' ≠ 0 := hN'_pos.ne'
      have h3 : N' - 1 ≠ 0 := hm_pos.ne'
      field_simp
    rw [hexp_eq, Real.rpow_mul hQN_pos.le]
    have hexp2_nn : 0 ≤ 1 - 1 / N' := by
      rw [sub_nonneg, div_le_one hN'_pos]; linarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hQN'_pos.le
        (sin_mul_div_le_rpow_sin_mul_div hs0 hs1 hα_pos hα_le1 hθ_pos hθpi) hexp2_nn) hs0.le

/-- **Dimension Monotonicity of Spherical CEMS Jacobian Bound (`N ≤ N'`)**: if `J_t > 0` and
`J_1 > 0` satisfy the `N`-dimensional spherical Jacobian concavity inequality at `0 < t < 1` and
`0 ≤ θ < π`, then they satisfy the `N'`-dimensional inequality for every `N' ≥ N`. -/
private theorem distortionTau_sphere_dim_mono {N : ℕ} (hN : 2 ≤ N) {N' t θ J_t J_1 : ℝ}
    (hN' : (N : ℝ) ≤ N') (ht0 : 0 < t) (ht1 : t < 1) (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi)
    (hJt : 0 < J_t) (hJ1 : 0 < J_1)
    (hN_ineq : (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) (1 - t) θ).toReal +
      (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t θ).toReal * J_1 ^ (N : ℝ)⁻¹ ≤
      J_t ^ (N : ℝ)⁻¹) :
    (TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) θ).toReal +
      (TauCeti.distortionTau ((N : ℝ) - 1) N' t θ).toReal * J_1 ^ N'⁻¹ ≤ J_t ^ N'⁻¹ := by
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hN'_pos : 0 < N' := by linarith
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht1
  have h1mt_le1 : 1 - t ≤ 1 := sub_le_self 1 ht0.le
  set β : ℝ := (N : ℝ) / N'
  have hβ0 : 0 < β := div_pos hN_pos hN'_pos
  have hβ1 : β ≤ 1 := (div_le_one hN'_pos).mpr hN'
  obtain ⟨hτ0_pos, hτ0_le⟩ :=
    distortionTau_sphere_toReal_le_rpow hN hN' h1mt_pos h1mt_le1 hθ0 hθpi
  obtain ⟨hτ1_pos, hτ1_le⟩ :=
    distortionTau_sphere_toReal_le_rpow hN hN' ht0 ht1.le hθ0 hθpi
  set a₀ : ℝ := (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) (1 - t) θ).toReal / (1 - t)
  set a₁ : ℝ := ((TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t θ).toReal / t) * J_1 ^ (N : ℝ)⁻¹
  have ha₀_nn : 0 ≤ a₀ := div_nonneg hτ0_pos.le h1mt_pos.le
  have ha₁_nn : 0 ≤ a₁ := mul_nonneg (div_nonneg hτ1_pos.le ht0.le) (Real.rpow_nonneg hJ1.le _)
  have hcomb_eq : (1 - t) * a₀ + t * a₁ =
      (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) (1 - t) θ).toReal +
        (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t θ).toReal * J_1 ^ (N : ℝ)⁻¹ := by
    dsimp only [a₀, a₁]
    rw [mul_div_cancel₀ _ h1mt_pos.ne', ← mul_assoc, mul_div_cancel₀ _ ht0.ne']
  have hconc := (Real.concaveOn_rpow hβ0.le hβ1).2 (mem_Ici.mpr ha₀_nn) (mem_Ici.mpr ha₁_nn)
    h1mt_pos.le ht0.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconc
  have hrpow_mono : ((1 - t) * a₀ + t * a₁) ^ β ≤ (J_t ^ (N : ℝ)⁻¹) ^ β :=
    Real.rpow_le_rpow (by positivity) (hcomb_eq.trans_le hN_ineq) hβ0.le
  have hJt_pow : (J_t ^ (N : ℝ)⁻¹) ^ β = J_t ^ N'⁻¹ := by
    rw [← Real.rpow_mul hJt.le, inv_mul_eq_div, div_div_cancel_left₀ hN_pos.ne']
  have hJ1_pow : (J_1 ^ (N : ℝ)⁻¹) ^ β = J_1 ^ N'⁻¹ := by
    rw [← Real.rpow_mul hJ1.le, inv_mul_eq_div, div_div_cancel_left₀ hN_pos.ne']
  have ha₁_pow : t * a₁ ^ β =
      (t * ((TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t θ).toReal / t) ^ β) * J_1 ^ N'⁻¹ := by
    dsimp only [a₁]
    rw [Real.mul_rpow (div_nonneg hτ1_pos.le ht0.le) (Real.rpow_nonneg hJ1.le _), hJ1_pow,
      mul_assoc]
  calc (TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) θ).toReal +
        (TauCeti.distortionTau ((N : ℝ) - 1) N' t θ).toReal * J_1 ^ N'⁻¹
      ≤ (1 - t) * a₀ ^ β +
          (t * ((TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t θ).toReal / t) ^ β) *
            J_1 ^ N'⁻¹ :=
        add_le_add hτ0_le (mul_le_mul_of_nonneg_right hτ1_le (Real.rpow_nonneg hJ1.le _))
    _ = (1 - t) * a₀ ^ β + t * a₁ ^ β := by rw [← ha₁_pow]
    _ ≤ ((1 - t) * a₀ + t * a₁) ^ β := hconc
    _ ≤ J_t ^ N'⁻¹ := hrpow_mono.trans_eq hJt_pow

end SphericalDistortionComparison

/-! ### 2. Ambient Radial-Cone Surface Measure and Euclidean Jacobian Bridge -/

section AmbientRadialConeMeasureAndJacobian

/-- Open punctured unit ball `Shell N := {z ∈ Euc (N + 1) | 0 < ‖z‖ ∧ ‖z‖ < 1}`. -/
def Shell (N : ℕ) : Set (Euc (N + 1)) :=
  {z : Euc (N + 1) | 0 < ‖z‖ ∧ ‖z‖ < 1}

private theorem isOpen_Shell (N : ℕ) : IsOpen (Shell N) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem measurableSet_Shell (N : ℕ) : MeasurableSet (Shell N) :=
  (isOpen_Shell N).measurableSet

/-- Radial projection `Euc (N + 1) → RoundSphere N 0 1`, sending `z ≠ 0` to `‖z‖⁻¹ • z` and `0` to
the first standard basis vector. -/
def radProj {N : ℕ} (z : Euc (N + 1)) : RoundSphere N 0 1 :=
  if hz : z = 0 then
    RoundSphere.ofSphere ⟨EuclideanSpace.single 0 1, by simp⟩
  else
    RoundSphere.ofSphere ⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

@[simp]
private theorem coeEuc_radProj_of_ne_zero {N : ℕ} {z : Euc (N + 1)} (hz : z ≠ 0) :
    (radProj z).coeEuc = ‖z‖⁻¹ • z := by
  simp [radProj, hz, RoundSphere.coeEuc]

@[simp]
private theorem radProj_coeEuc {N : ℕ} (x : RoundSphere N 0 1) :
    radProj x.coeEuc = x := by
  have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  have hx_ne : x.coeEuc ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
  apply RoundSphere.ext; apply Subtype.ext
  change (radProj x.coeEuc).coeEuc = x.coeEuc
  rw [coeEuc_radProj_of_ne_zero hx_ne, hx_norm, inv_one, one_smul]

private theorem radProj_smul_of_pos {N : ℕ} {r : ℝ} (hr : 0 < r) {z : Euc (N + 1)} (hz : z ≠ 0) :
    radProj (r • z) = radProj z := by
  have hrz : r • z ≠ 0 := smul_ne_zero hr.ne' hz
  apply RoundSphere.ext; apply Subtype.ext
  change (radProj (r • z)).coeEuc = (radProj z).coeEuc
  rw [coeEuc_radProj_of_ne_zero hrz, coeEuc_radProj_of_ne_zero hz, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, mul_inv, mul_smul, smul_comm r⁻¹ ‖z‖⁻¹ (r • z), inv_smul_smul₀ hr.ne']

private theorem continuousOn_radProj_ne_zero (N : ℕ) :
    ContinuousOn (radProj (N := N)) {w : Euc (N + 1) | w ≠ 0} := by
  let g : {w : Euc (N + 1) | w ≠ 0} → Metric.sphere (0 : Euc (N + 1)) 1 :=
    fun w ↦ ⟨‖w.1‖⁻¹ • w.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr w.2)]⟩
  have hg_cont : Continuous g :=
    Continuous.subtype_mk
      ((continuous_subtype_val.norm.inv₀ (fun w ↦ norm_ne_zero_iff.mpr w.2)).smul
        continuous_subtype_val) _
  refine continuousOn_iff_continuous_domRestrict.mpr
    ((RoundSphere.continuous_ofSphere.comp hg_cont).congr fun w ↦ ?_)
  simp [Set.domRestrict, radProj, show w.1 ≠ 0 from w.2, g]

private theorem continuousAt_radProj {N : ℕ} {z : Euc (N + 1)} (hz : z ≠ 0) :
    ContinuousAt (radProj (N := N)) z :=
  ((continuousOn_radProj_ne_zero N) z hz).continuousAt (isOpen_ne.mem_nhds hz)

private theorem measurable_radProj (N : ℕ) :
    Measurable (radProj (N := N)) := by
  classical
  have hopen : IsOpen {w : Euc (N + 1) | w ≠ 0} := isOpen_ne
  have hm_sub : Measurable (fun w : {w : Euc (N + 1) | w ≠ 0} ↦ radProj w.1) :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_radProj_ne_zero N)).measurable
  intro s hs
  have hsplit : radProj ⁻¹' s =
      (if radProj (0 : Euc (N + 1)) ∈ s then {(0 : Euc (N + 1))} else ∅) ∪
        ((Subtype.val : {w : Euc (N + 1) | w ≠ 0} → Euc (N + 1)) ''
          ((fun w : {w : Euc (N + 1) | w ≠ 0} ↦ radProj w.1) ⁻¹' s)) := by
    ext z
    by_cases hz : z = 0
    · subst hz
      by_cases h0 : radProj (0 : Euc (N + 1)) ∈ s <;> simp [h0]
    · simp [hz]
  rw [hsplit]
  refine MeasurableSet.union (by split_ifs <;> simp) ?_
  exact (MeasurableEmbedding.subtype_coe hopen.measurableSet).measurableSet_image.mpr (hm_sub hs)

private theorem Ioo_smul_coeEuc_image_eq {N : ℕ} (s : Set (RoundSphere N 0 1)) :
    Ioo (0 : ℝ) 1 • (RoundSphere.coeEuc '' s) = radProj ⁻¹' s ∩ Shell N := by
  ext z
  simp only [Shell, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨x, hxs, rfl⟩, rfl⟩
    have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
    have hx_ne : x.coeEuc ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
    rw [radProj_smul_of_pos hr0 hx_ne, radProj_coeEuc, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr0, hx_norm, mul_one]
    exact ⟨hxs, hr0, hr1⟩
  · rintro ⟨hzs, hz0, hz1⟩
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp hz0.ne'
    refine ⟨‖z‖, ⟨hz0, hz1⟩, (radProj z).coeEuc, ⟨radProj z, hzs, rfl⟩, ?_⟩
    dsimp only
    rw [coeEuc_radProj_of_ne_zero hzne, smul_inv_smul₀ hz0.ne']

/-- Fundamental identity relating `roundSphereMeasure N 0 1` to Lebesgue `volume` on `Shell N`. -/
theorem roundSphereMeasure_apply_eq_volume_shell {N : ℕ} {s : Set (RoundSphere N 0 1)}
    (hs : MeasurableSet s) :
    roundSphereMeasure N 0 1 s = (N + 1 : ℝ≥0∞) * volume (radProj ⁻¹' s ∩ Shell N) := by
  rw [roundSphereMeasure_zero_one_eq_map_toSphere,
    (RoundSphere.measurableEquivSphere N 0 1).symm.map_apply s]
  set S_sph : Set (Metric.sphere (0 : Euc (N + 1)) 1) :=
    (RoundSphere.measurableEquivSphere N 0 1).symm ⁻¹' s
  have hS_meas : MeasurableSet S_sph :=
    hs.preimage (RoundSphere.measurableEquivSphere N 0 1).symm.measurable
  rw [Measure.toSphere_apply' _ hS_meas, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
  have himg_eq : ((Subtype.val : Metric.sphere (0 : Euc (N + 1)) 1 → Euc (N + 1)) '' S_sph) =
      RoundSphere.coeEuc '' s := by
    ext z
    constructor
    · rintro ⟨y, hys, rfl⟩
      exact ⟨RoundSphere.ofSphere y, hys, rfl⟩
    · rintro ⟨x, hxs, rfl⟩
      refine ⟨x.toSphere, ?_, rfl⟩
      change RoundSphere.ofSphere x.toSphere ∈ s
      rwa [show RoundSphere.ofSphere x.toSphere = x by cases x; rfl]
  rw [himg_eq, Ioo_smul_coeEuc_image_eq]

theorem roundSphereMeasure_eq_smul_map_radProj (N : ℕ) :
    roundSphereMeasure N 0 1 = (N + 1 : ℝ≥0∞) • (volume.restrict (Shell N)).map radProj := by
  ext s hs
  rw [roundSphereMeasure_apply_eq_volume_shell hs, smul_apply,
    Measure.map_apply (measurable_radProj N) hs,
    Measure.restrict_apply (hs.preimage (measurable_radProj N)), smul_eq_mul]

/-- Polar-coordinate Fubini slice lemma: for any `volume`-null Borel set `M ⊆ Euc (N + 1)`, there
exists a radius `r₀ ∈ (0, 1)` such that `roundSphereMeasure N 0 1 {x | r₀ • x.coeEuc ∈ M} = 0`. -/
private theorem exists_radius_null_slice {N : ℕ} {M : Set (Euc (N + 1))} (hM : MeasurableSet M)
    (hvol : volume M = 0) :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, roundSphereMeasure N 0 1 {x | r₀ • x.coeEuc ∈ M} = 0 := by
  let U_nz : Set (Euc (N + 1)) := ({0}ᶜ : Set (Euc (N + 1)))
  have hU_meas : MeasurableSet U_nz := (measurableSet_singleton 0).compl
  let e := homeomorphUnitSphereProd (Euc (N + 1))
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Euc (N + 1)))
  have hdim_sub : Module.finrank ℝ (Euc (N + 1)) - 1 = N := by
    rw [finrank_euclideanSpace_fin]; omega
  rw [hdim_sub] at hmp
  let P_set : Set (Metric.sphere (0 : Euc (N + 1)) 1 × Ioi (0 : ℝ)) :=
    e.symm ⁻¹' (Subtype.val ⁻¹' M)
  have hP_meas : MeasurableSet P_set :=
    (hM.preimage measurable_subtype_coe).preimage e.symm.measurable
  have hcomap_zero : (volume.comap (Subtype.val : U_nz → Euc (N + 1))) (Subtype.val ⁻¹' M) = 0 := by
    rw [(MeasurableEmbedding.subtype_coe hU_meas).comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) hvol
  have hprod_zero :
      ((volume : Measure (Euc (N + 1))).toSphere.prod (Measure.volumeIoiPow N)) P_set = 0 := by
    rw [← hmp.map_eq, Measure.map_apply e.continuous.measurable hP_meas]
    have hpre_eq : e ⁻¹' P_set = Subtype.val ⁻¹' M := by
      ext z; simp [P_set]
    rw [hpre_eq]
    exact hcomap_zero
  rw [Measure.prod_apply_symm hP_meas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hP_meas)] at hprod_zero
  have hpos_Iio : Measure.volumeIoiPow N (Iio ⟨1, mem_Ioi.mpr one_pos⟩) ≠ 0 := by
    rw [Measure.volumeIoiPow_apply_Iio]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hnot_all : ¬ ∀ r : Ioi (0 : ℝ),
      ¬ (r ∈ Iio ⟨1, mem_Ioi.mpr one_pos⟩ ∧
        (volume : Measure (Euc (N + 1))).toSphere ((Prod.mk · r) ⁻¹' P_set) = 0) := by
    intro hall
    apply hpos_Iio
    refine measure_mono_null (fun r hr ↦ ?_) (ae_iff.mp hprod_zero)
    intro hzero
    exact hall r ⟨hr, hzero⟩
  push Not at hnot_all
  obtain ⟨⟨r₀, hr₀_pos⟩, hr₀_lt1, hts_zero⟩ := hnot_all
  refine ⟨r₀, ⟨hr₀_pos, hr₀_lt1⟩, ?_⟩
  rw [roundSphereMeasure_zero_one_eq_map_toSphere,
    (RoundSphere.measurableEquivSphere N 0 1).symm.map_apply]
  refine measure_mono_null (fun u hu ↦ ?_) hts_zero
  change e.symm (u, ⟨r₀, hr₀_pos⟩) ∈ Subtype.val ⁻¹' M
  exact hu

/-- Any subset `s` of `RoundSphere N 0 1` (not necessarily measurable) whose radial cone in
`Shell N` has Lebesgue `volume` zero has `roundSphereMeasure N 0 1 s = 0`. -/
private theorem roundSphereMeasure_eq_zero_of_cone_null {N : ℕ} {s : Set (RoundSphere N 0 1)}
    (hvol : volume (radProj ⁻¹' s ∩ Shell N) = 0) :
    roundSphereMeasure N 0 1 s = 0 := by
  let M := toMeasurable volume (radProj ⁻¹' s ∩ Shell N)
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM_vol : volume M = 0 := by rw [measure_toMeasurable, hvol]
  obtain ⟨r₀, ⟨hr₀_pos, hr₀_lt1⟩, hr₀_null⟩ := exists_radius_null_slice hM_meas hM_vol
  refine measure_mono_null (fun x hx ↦ ?_) hr₀_null
  apply subset_toMeasurable volume (radProj ⁻¹' s ∩ Shell N)
  have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  have hx_ne : x.coeEuc ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
  refine ⟨?_, ?_⟩
  · change radProj (r₀ • x.coeEuc) ∈ s
    rwa [radProj_smul_of_pos hr₀_pos hx_ne, radProj_coeEuc]
  · simp only [Shell, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, hx_norm,
      mul_one]
    exact ⟨hr₀_pos, hr₀_lt1⟩

/-- Explicit orthogonal projection `Euc (N + 1) →L[ℝ] (ℝ ∙ e)ᗮ` sending `h` to
`h - ⟪‖e‖⁻¹ • e, h⟫ • (‖e‖⁻¹ • e)` (`id` when `e = 0`). -/
def unitTanProj {N : ℕ} (e : Euc (N + 1)) : Euc (N + 1) →L[ℝ] (ℝ ∙ e)ᗮ :=
  let u : Euc (N + 1) := ‖e‖⁻¹ • e
  let L : Euc (N + 1) →L[ℝ] Euc (N + 1) :=
    ContinuousLinearMap.id ℝ (Euc (N + 1)) - (innerSL ℝ u).smulRight u
  { toLinearMap :=
      { toFun := fun h ↦ ⟨L h, by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          dsimp only [L, u]
          simp only [sub_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
            inner_sub_right, inner_smul_right, real_inner_smul_left,
            real_inner_self_eq_norm_sq]
          by_cases he : e = 0
          · simp [he]
          · have hne : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
            field_simp [hne]; ring⟩
        map_add' := fun h₁ h₂ ↦ Subtype.ext (L.map_add h₁ h₂)
        map_smul' := fun c h ↦ Subtype.ext (L.map_smul c h) }
    cont := L.continuous.subtype_mk _ }

private theorem coe_unitTanProj_of_norm_one {N : ℕ} {e : Euc (N + 1)} (he : ‖e‖ = 1)
    (h : Euc (N + 1)) :
    (unitTanProj e h : Euc (N + 1)) = h - ⟪e, h⟫ • e := by
  change h - ⟪‖e‖⁻¹ • e, h⟫ • (‖e‖⁻¹ • e) = h - ⟪e, h⟫ • e
  rw [he, inv_one, one_smul]

private theorem unitTanProj_eq_self_of_mem {N : ℕ} {e : Euc (N + 1)} (he : ‖e‖ = 1)
    (u : (ℝ ∙ e)ᗮ) :
    unitTanProj e u = u := by
  apply Subtype.ext
  rw [coe_unitTanProj_of_norm_one he, Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2,
    zero_smul, sub_zero]

private theorem unitTanProj_smul_self {N : ℕ} {e : Euc (N + 1)} (he : ‖e‖ = 1) (a : ℝ) :
    unitTanProj e (a • e) = 0 := by
  apply Subtype.ext
  rw [coe_unitTanProj_of_norm_one he, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow,
    mul_one, sub_self, Submodule.coe_zero]

private theorem inner_unitTanProj_left {N : ℕ} {e : Euc (N + 1)} (he : ‖e‖ = 1)
    (w : Euc (N + 1)) (u : (ℝ ∙ e)ᗮ) :
    ⟪unitTanProj e w, u⟫ = ⟪w, (u : Euc (N + 1))⟫ := by
  change ⟪(unitTanProj e w : Euc (N + 1)), (u : Euc (N + 1))⟫ = _
  rw [coe_unitTanProj_of_norm_one he, inner_sub_left, real_inner_smul_left,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2, mul_zero, sub_zero]

/-- Orthogonal splitting `Euc (N + 1) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ e)ᗮ)` along a unit vector `e`. -/
private def orthoSplitLIE {N : ℕ} (e : Euc (N + 1)) (he : ‖e‖ = 1) :
    Euc (N + 1) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ e)ᗮ) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun h ↦ WithLp.toLp 2 (⟪e, h⟫, unitTanProj e h)
      map_add' := fun h₁ h₂ ↦ by
        apply (WithLp.equiv 2 (ℝ × (ℝ ∙ e)ᗮ)).injective
        ext <;> simp [inner_add_right]
      map_smul' := fun c h ↦ by
        apply (WithLp.equiv 2 (ℝ × (ℝ ∙ e)ᗮ)).injective
        ext <;> simp [inner_smul_right]
      invFun := fun p ↦ (WithLp.ofLp p).1 • e + ((WithLp.ofLp p).2 : Euc (N + 1))
      left_inv := fun h ↦ by
        dsimp only [WithLp.ofLp_toLp]
        rw [coe_unitTanProj_of_norm_one he]; abel
      right_inv := fun p ↦ by
        apply (WithLp.equiv 2 (ℝ × (ℝ ∙ e)ᗮ)).injective
        rcases p with ⟨a, u⟩
        have heu : ⟪e, (u : Euc (N + 1))⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
        ext
        · simp [inner_add_right, inner_smul_right, he, heu]
        · simp [map_add, unitTanProj_smul_self he, unitTanProj_eq_self_of_mem he] }
    (fun h ↦ by
      have horth : ⟪⟪e, h⟫ • e, (unitTanProj e h : Euc (N + 1))⟫ = 0 := by
        rw [real_inner_smul_left,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (unitTanProj e h).2, mul_zero]
      have hdecomp : h = ⟪e, h⟫ • e + (unitTanProj e h : Euc (N + 1)) := by
        rw [coe_unitTanProj_of_norm_one he]; abel
      have hsq : ‖WithLp.toLp 2 (⟪e, h⟫, unitTanProj e h)‖ ^ 2 = ‖h‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        conv_rhs => rw [hdecomp, norm_add_sq_real, horth]
        rw [norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
        simp
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))
    (fun p ↦ by
      rcases p with ⟨a, u⟩
      have heu : ⟪e, (u : Euc (N + 1))⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
      have hsq : ‖a • e + (u : Euc (N + 1))‖ ^ 2 = ‖WithLp.toLp 2 (a, u)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, norm_add_sq_real, real_inner_smul_left, heu,
          norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
        simp
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))

/-- Ambient continuous linear map `h ↦ ⟪e₁, h⟫ • e₂ + ι (A (P_{e₁ᗮ} h))` associated to unit vectors
`e₁, e₂`, a linear isometry `ι : (ℝ ∙ e₁)ᗮ →ₗᵢ[ℝ] Euc (N + 1)` orthogonal to `e₂`, and a tangential
operator `A : (ℝ ∙ e₁)ᗮ →L[ℝ] (ℝ ∙ e₁)ᗮ`. -/
def ambientExtCLM {N : ℕ} (e₁ e₂ : Euc (N + 1)) (ι : (ℝ ∙ e₁)ᗮ →ₗᵢ[ℝ] Euc (N + 1))
    (A : (ℝ ∙ e₁)ᗮ →L[ℝ] (ℝ ∙ e₁)ᗮ) : Euc (N + 1) →L[ℝ] Euc (N + 1) :=
  (innerSL ℝ e₁).smulRight e₂ +
    ι.toContinuousLinearMap.comp (A.comp (unitTanProj e₁))

/-- The determinant magnitude of `ambientExtCLM e₁ e₂ ι A` equals `|A.det|` on `(ℝ ∙ e₁)ᗮ`. -/
theorem abs_det_ambientExtCLM {N : ℕ} {e₁ e₂ : Euc (N + 1)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (ι : (ℝ ∙ e₁)ᗮ →ₗᵢ[ℝ] Euc (N + 1)) (hι_orth : ∀ u, ⟪e₂, ι u⟫ = 0)
    (A : (ℝ ∙ e₁)ᗮ →L[ℝ] (ℝ ∙ e₁)ᗮ) :
    |(ambientExtCLM e₁ e₂ ι A).det| = |A.det| := by
  let D := ambientExtCLM e₁ e₂ ι A
  let bE := stdOrthonormalBasis ℝ (Euc (N + 1))
  let bW := stdOrthonormalBasis ℝ (ℝ ∙ e₁)ᗮ
  have hD_normDet : D.toLinearMap.normDet = |D.det| := by
    rw [D.toLinearMap.normDet_eq_norm_det_toMatrix bE bE, LinearMap.det_toMatrix, Real.norm_eq_abs]
  have hA_normDet : A.toLinearMap.normDet = |A.det| := by
    rw [A.toLinearMap.normDet_eq_norm_det_toMatrix bW bW, LinearMap.det_toMatrix, Real.norm_eq_abs]
  rw [← hD_normDet, ← hA_normDet]
  let L : (ℝ ∙ e₁)ᗮ →ₗ[ℝ] Euc (N + 1) := ι.toLinearMap.comp A.toLinearMap
  have hL_normDet : L.normDet = A.toLinearMap.normDet := by
    have hsq : L.normDet ^ 2 = A.toLinearMap.normDet ^ 2 := by
      have h1 := L.normDet_sq_eq_det_gram bW
      have h2 := A.toLinearMap.normDet_sq_eq_det_gram bW
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h1 h2
      rw [h1, h2]
      congr 1
      ext i j
      simp [L, Matrix.gram_apply, ι.inner_map_map]
    exact (sq_eq_sq₀ L.normDet_nonneg A.toLinearMap.normDet_nonneg).mp hsq
  let C : WithLp 2 (ℝ × (ℝ ∙ e₁)ᗮ) →ₗ[ℝ] Euc (N + 1) :=
    (LinearMap.toSpanSingleton ℝ (Euc (N + 1)) e₂).coprod L ∘ₗ
      (WithLp.linearEquiv 2 ℝ (ℝ × (ℝ ∙ e₁)ᗮ)).toLinearMap
  have hC_normDet : C.normDet = L.normDet :=
    LinearMap.normDet_toSpanSingleton_coprod he₂ (fun u ↦ hι_orth (A u))
  let Ψ := orthoSplitLIE e₁ he₁
  have hD_eq : D.toLinearMap = C ∘ₗ Ψ.toLinearMap := by
    apply LinearMap.ext; intro h
    dsimp [D, ambientExtCLM, C, L, Ψ, orthoSplitLIE, LinearIsometryEquiv.ofBounds]
    simp
  have hCΨ_normDet : (C ∘ₗ Ψ.toLinearMap).normDet = C.normDet := by
    let bP := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × (ℝ ∙ e₁)ᗮ))
    let bE' := bP.map Ψ.symm
    have hsq : (C ∘ₗ Ψ.toLinearMap).normDet ^ 2 = C.normDet ^ 2 := by
      have h1 := (C ∘ₗ Ψ.toLinearMap).normDet_sq_eq_det_gram bE'
      have h2 := C.normDet_sq_eq_det_gram bP
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h1 h2
      rw [h1, h2]
      congr 1
      ext i j
      simp [bE', Matrix.gram_apply]
    exact (sq_eq_sq₀ (C ∘ₗ Ψ.toLinearMap).normDet_nonneg C.normDet_nonneg).mp hsq
  rw [hD_eq, hCΨ_normDet, hC_normDet, hL_normDet]

private theorem hasFDerivAt_norm_sq_real {N : ℕ} (z : Euc (N + 1)) :
    HasFDerivAt (fun w : Euc (N + 1) ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z :=
  ((hasFDerivAt_id z).norm_sq).congr_fderiv (by
    apply ContinuousLinearMap.ext; intro h; simp [two_smul])

private theorem hasFDerivAt_norm_of_ne_zero {N : ℕ} {z : Euc (N + 1)} (hz : z ≠ 0) :
    HasFDerivAt (fun w : Euc (N + 1) ↦ ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : HasFDerivAt (fun w : Euc (N + 1) ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z :=
    hasFDerivAt_norm_sq_real z
  have hsqrt := hsq.sqrt (pow_ne_zero 2 hpos.ne')
  have heq : (fun w : Euc (N + 1) ↦ Real.sqrt (‖w‖ ^ 2)) = fun w ↦ ‖w‖ := by
    ext w; exact Real.sqrt_sq (norm_nonneg w)
  rw [heq, Real.sqrt_sq hpos.le] at hsqrt
  refine hsqrt.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro h
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hpos.ne']

private theorem hasFDerivAt_normInvSmul {N : ℕ} {z : Euc (N + 1)} (hz : z ≠ 0) :
    let u := ‖z‖⁻¹ • z
    HasFDerivAt (fun w : Euc (N + 1) ↦ ‖w‖⁻¹ • w)
      (‖z‖⁻¹ • ((ℝ ∙ u)ᗮ.subtypeL.comp (unitTanProj u))) z := by
  intro u
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hinv := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt z (hasFDerivAt_norm_of_ne_zero hz)
  refine (hinv.smul (hasFDerivAt_id z)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro h
  simp only [Function.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.subtype_apply, innerSL_apply_apply,
    coe_unitTanProj_of_norm_one hu_norm, smul_sub]
  dsimp only [u]
  rw [real_inner_smul_left]
  simp only [smul_smul, sub_eq_add_neg, ← neg_smul, sq, mul_inv]
  congr 2
  ring

/-- `1`-homogeneous radial extension of a map `T : RoundSphere N 0 1 → RoundSphere N 0 1`. -/
def radialExt {N : ℕ} (T : RoundSphere N 0 1 → RoundSphere N 0 1) (z : Euc (N + 1)) :
    Euc (N + 1) :=
  ‖z‖ • (T (radProj z)).coeEuc

private theorem radialExt_image_cone {N : ℕ} (T : RoundSphere N 0 1 → RoundSphere N 0 1)
    (s : Set (RoundSphere N 0 1)) :
    radialExt T '' (radProj ⁻¹' s ∩ Shell N) = radProj ⁻¹' (T '' s) ∩ Shell N := by
  ext w
  simp only [Shell, mem_image, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hzs, hz0, hz1⟩, rfl⟩
    have hy_norm : ‖(T (radProj z)).coeEuc‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (T (radProj z)).toSphere.2
    have hy_ne : (T (radProj z)).coeEuc ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hy_norm]; exact one_ne_zero)
    dsimp only [radialExt]
    rw [radProj_smul_of_pos hz0 hy_ne, radProj_coeEuc, norm_smul, Real.norm_eq_abs,
      abs_of_pos hz0, hy_norm, mul_one]
    exact ⟨⟨radProj z, hzs, rfl⟩, hz0, hz1⟩
  · rintro ⟨⟨x, hxs, hTx⟩, hw0, hw1⟩
    let z : Euc (N + 1) := ‖w‖ • x.coeEuc
    have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
    have hx_ne : x.coeEuc ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
    have hrad_z : radProj z = x := by
      dsimp only [z]; rw [radProj_smul_of_pos hw0 hx_ne, radProj_coeEuc]
    have hz_norm : ‖z‖ = ‖w‖ := by
      dsimp only [z]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw0, hx_norm, mul_one]
    have hwne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
    refine ⟨z, ⟨hrad_z ▸ hxs, hz_norm ▸ hw0, hz_norm ▸ hw1⟩, ?_⟩
    dsimp only [radialExt]
    rw [hrad_z, hz_norm, hTx, coeEuc_radProj_of_ne_zero hwne, smul_inv_smul₀ hw0.ne']

private theorem injOn_radialExt {N : ℕ} {T : RoundSphere N 0 1 → RoundSphere N 0 1}
    {S : Set (RoundSphere N 0 1)} (hinj : InjOn T S) :
    InjOn (radialExt T) (radProj ⁻¹' S ∩ Shell N) := by
  rintro z₁ ⟨hz₁S, hz₁0, _⟩ z₂ ⟨hz₂S, hz₂0, _⟩ heq
  have hy₁_norm : ‖(T (radProj z₁)).coeEuc‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (T (radProj z₁)).toSphere.2
  have hy₂_norm : ‖(T (radProj z₂)).coeEuc‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (T (radProj z₂)).toSphere.2
  have hnorm_eq : ‖z₁‖ = ‖z₂‖ := by
    have hn := congrArg norm heq
    dsimp only [radialExt] at hn
    rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hz₁0,
      abs_of_pos hz₂0, hy₁_norm, hy₂_norm, mul_one, mul_one] at hn
  have hy₁_ne : (T (radProj z₁)).coeEuc ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hy₁_norm]; exact one_ne_zero)
  have hy₂_ne : (T (radProj z₂)).coeEuc ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hy₂_norm]; exact one_ne_zero)
  have hrad_eq : T (radProj z₁) = T (radProj z₂) := by
    have hr := congrArg radProj heq
    dsimp only [radialExt] at hr
    rwa [radProj_smul_of_pos hz₁0 hy₁_ne, radProj_smul_of_pos hz₂0 hy₂_ne, radProj_coeEuc,
      radProj_coeEuc] at hr
  have hx_eq : radProj z₁ = radProj z₂ := hinj hz₁S hz₂S hrad_eq
  have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp hz₁0.ne'
  have hz₂_ne : z₂ ≠ 0 := norm_ne_zero_iff.mp hz₂0.ne'
  calc z₁ = ‖z₁‖ • (radProj z₁).coeEuc := by
        rw [coeEuc_radProj_of_ne_zero hz₁_ne, smul_inv_smul₀ hz₁0.ne']
    _ = ‖z₂‖ • (radProj z₂).coeEuc := by rw [hnorm_eq, hx_eq]
    _ = z₂ := by rw [coeEuc_radProj_of_ne_zero hz₂_ne, smul_inv_smul₀ hz₂0.ne']

/-- Chain-rule derivative of `radialExt T` on `radProj ⁻¹' S ∩ Shell N`: it depends only on
`x = radProj z`, completely independent of the radius `‖z‖ ∈ (0, 1)`. -/
private theorem hasFDerivWithinAt_radialExt {N : ℕ} {T : RoundSphere N 0 1 → RoundSphere N 0 1}
    {S : Set (RoundSphere N 0 1)} {x : RoundSphere N 0 1}
    {L : Euc (N + 1) →L[ℝ] Euc (N + 1)}
    (hL : HasFDerivWithinAt (fun w ↦ (T (radProj w)).coeEuc) L (RoundSphere.coeEuc '' S) x.coeEuc)
    {z : Euc (N + 1)} (hz : z ∈ radProj ⁻¹' S ∩ Shell N) (hrad : radProj z = x) :
    HasFDerivWithinAt (radialExt T)
      ((innerSL ℝ x.coeEuc).smulRight (T x).coeEuc +
        L.comp ((ℝ ∙ x.coeEuc)ᗮ.subtypeL.comp (unitTanProj x.coeEuc)))
      (radProj ⁻¹' S ∩ Shell N) z := by
  have hz0 : 0 < ‖z‖ := hz.2.1
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp hz0.ne'
  have hu_eq : ‖z‖⁻¹ • z = x.coeEuc := by
    rw [← coeEuc_radProj_of_ne_zero hzne, hrad]
  have hmaps : MapsTo (fun w : Euc (N + 1) ↦ ‖w‖⁻¹ • w) (radProj ⁻¹' S ∩ Shell N)
      (RoundSphere.coeEuc '' S) := by
    rintro w ⟨hwS, hw0, _⟩
    have hwne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
    exact ⟨radProj w, hwS, coeEuc_radProj_of_ne_zero hwne⟩
  have hnorm_deriv : HasFDerivWithinAt (fun w : Euc (N + 1) ↦ ‖w‖) (innerSL ℝ x.coeEuc)
      (radProj ⁻¹' S ∩ Shell N) z := by
    have hd := (hasFDerivAt_norm_of_ne_zero hzne).hasFDerivWithinAt (s := radProj ⁻¹' S ∩ Shell N)
    refine hd.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro h
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      ← hu_eq, real_inner_smul_left]
  have hproj_deriv : HasFDerivWithinAt (fun w : Euc (N + 1) ↦ ‖w‖⁻¹ • w)
      (‖z‖⁻¹ • ((ℝ ∙ x.coeEuc)ᗮ.subtypeL.comp (unitTanProj x.coeEuc)))
      (radProj ⁻¹' S ∩ Shell N) z := by
    have hd : HasFDerivWithinAt (fun w : Euc (N + 1) ↦ ‖w‖⁻¹ • w)
        (‖z‖⁻¹ • ((ℝ ∙ (‖z‖⁻¹ • z))ᗮ.subtypeL.comp (unitTanProj (‖z‖⁻¹ • z))))
        (radProj ⁻¹' S ∩ Shell N) z :=
      (hasFDerivAt_normInvSmul hzne).hasFDerivWithinAt
    rwa [hu_eq] at hd
  have hcomp : HasFDerivWithinAt (fun w : Euc (N + 1) ↦ (T (radProj (‖w‖⁻¹ • w))).coeEuc)
      (L.comp (‖z‖⁻¹ • ((ℝ ∙ x.coeEuc)ᗮ.subtypeL.comp (unitTanProj x.coeEuc))))
      (radProj ⁻¹' S ∩ Shell N) z := by
    have hL' : HasFDerivWithinAt (fun w ↦ (T (radProj w)).coeEuc) L (RoundSphere.coeEuc '' S)
        (‖z‖⁻¹ • z) := by rwa [hu_eq]
    exact HasFDerivWithinAt.comp z (f := fun w : Euc (N + 1) ↦ ‖w‖⁻¹ • w) hL' hproj_deriv hmaps
  have hprod := hnorm_deriv.smul hcomp
  have hcongr_fn : radialExt T =ᶠ[𝓝[radProj ⁻¹' S ∩ Shell N] z]
      fun w ↦ ‖w‖ • (T (radProj (‖w‖⁻¹ • w))).coeEuc := by
    filter_upwards [self_mem_nhdsWithin] with w ⟨_, hw0, _⟩
    have hwne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
    dsimp only [radialExt]
    rw [radProj_smul_of_pos (inv_pos.mpr hw0) hwne]
  refine (hprod.congr_of_eventuallyEq hcongr_fn ?_).congr_fderiv ?_
  · change ‖z‖ • (T (radProj z)).coeEuc = ‖z‖ • (T (radProj (‖z‖⁻¹ • z))).coeEuc
    rw [radProj_smul_of_pos (inv_pos.mpr hz0) hzne]
  · apply ContinuousLinearMap.ext; intro h
    rw [hu_eq, radProj_coeEuc]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, map_smul, smul_smul, mul_inv_cancel₀ hz0.ne', one_smul]
    exact add_comm _ _

/-- Spherical change-of-variables formula for measurable test functions `g` and measurable Jacobian
`J` agreeing with `ENNReal.ofReal |(D_amb x).det|` on `S`. -/
private theorem spherical_measurable_image_and_withDensity {N : ℕ}
    {T : RoundSphere N 0 1 → RoundSphere N 0 1} (hT : Measurable T)
    {S : Set (RoundSphere N 0 1)} (hinj : InjOn T S)
    {D_amb : RoundSphere N 0 1 → (Euc (N + 1) →L[ℝ] Euc (N + 1))}
    (hD : ∀ x ∈ S, ∀ z ∈ radProj ⁻¹' S ∩ Shell N, radProj z = x →
      HasFDerivWithinAt (radialExt T) (D_amb x) (radProj ⁻¹' S ∩ Shell N) z)
    {J : RoundSphere N 0 1 → ℝ≥0∞} (hJm : Measurable J)
    (hJ_eq : ∀ x ∈ S, J x = ENNReal.ofReal |(D_amb x).det|)
    {s : Set (RoundSphere N 0 1)} (hs : MeasurableSet s) (hsS : s ⊆ S) :
    MeasurableSet (T '' s) ∧ ∀ g : RoundSphere N 0 1 → ℝ≥0∞, Measurable g →
      (roundSphereMeasure N 0 1).withDensity g (T '' s) =
        ∫⁻ x in s, J x * g (T x) ∂(roundSphereMeasure N 0 1) := by
  set cone_s := radProj ⁻¹' s ∩ Shell N
  have hcone_s_meas : MeasurableSet cone_s :=
    (hs.preimage (measurable_radProj N)).inter (measurableSet_Shell N)
  have hcone_sub : cone_s ⊆ radProj ⁻¹' S ∩ Shell N :=
    inter_subset_inter_left _ (preimage_mono hsS)
  have hfderiv_s : ∀ z ∈ cone_s,
      HasFDerivWithinAt (radialExt T) (D_amb (radProj z)) cone_s z := fun z hz ↦
    (hD (radProj z) (hsS hz.1) z (hcone_sub hz) rfl).mono hcone_sub
  have hinj_s : InjOn (radialExt T) cone_s := (injOn_radialExt hinj).mono hcone_sub
  have himg_cone_meas : MeasurableSet (radialExt T '' cone_s) :=
    measurable_image_of_fderivWithin hcone_s_meas hfderiv_s hinj_s
  rw [radialExt_image_cone] at himg_cone_meas
  let halfEmb : RoundSphere N 0 1 → Euc (N + 1) := fun y ↦ (1 / 2 : ℝ) • y.coeEuc
  have hhalf_meas : Measurable halfEmb :=
    RoundSphere.measurableEmbedding_coeEuc.measurable.const_smul (1 / 2 : ℝ)
  have hpre_half : halfEmb ⁻¹' (radProj ⁻¹' (T '' s) ∩ Shell N) = T '' s := by
    ext y
    have hy_norm : ‖y.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp y.toSphere.2
    have hy_ne : y.coeEuc ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; exact one_ne_zero)
    simp only [halfEmb, Shell, mem_preimage, mem_inter_iff, mem_ofPred_eq,
      radProj_smul_of_pos (by norm_num : (0 : ℝ) < 1 / 2) hy_ne, radProj_coeEuc,
      norm_smul, Real.norm_eq_abs, hy_norm, mul_one]
    norm_num
  have hTs_meas : MeasurableSet (T '' s) := hpre_half ▸ himg_cone_meas.preimage hhalf_meas
  refine ⟨hTs_meas, fun g hg ↦ ?_⟩
  rw [withDensity_apply _ hTs_meas, roundSphereMeasure_eq_smul_map_radProj, Measure.restrict_smul,
    Measure.restrict_smul, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
    smul_eq_mul]
  congr 1
  rw [Measure.restrict_map (measurable_radProj N) hTs_meas,
    lintegral_map hg (measurable_radProj N),
    Measure.restrict_restrict (hTs_meas.preimage (measurable_radProj N)),
    Measure.restrict_map (measurable_radProj N) hs,
    lintegral_map (f := fun x ↦ J x * g (T x)) (hJm.mul (hg.comp hT)) (measurable_radProj N),
    Measure.restrict_restrict (hs.preimage (measurable_radProj N))]
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hcone_s_meas hfderiv_s
    hinj_s (fun w ↦ g (radProj w))
  rw [radialExt_image_cone] at hjac
  rw [hjac]
  refine setLIntegral_congr_fun hcone_s_meas fun z ⟨hzs, hz0, _⟩ ↦ ?_
  have hy_norm : ‖(T (radProj z)).coeEuc‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (T (radProj z)).toSphere.2
  have hy_ne : (T (radProj z)).coeEuc ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hy_norm]; exact one_ne_zero)
  dsimp only [radialExt]
  rw [radProj_smul_of_pos hz0 hy_ne, radProj_coeEuc, ← hJ_eq (radProj z) (hsS hzs)]

/-- Measurable-`g` version of pushforward absolute continuity and density integral change of
variables on a sigma-finite space `ρ`. -/
private theorem map_restrict_absCont_and_lintegral_comp_rnDeriv {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [SigmaFinite ρ] {T : X → X} (hT : Measurable T) {S : Set X}
    (hSm : MeasurableSet S) (hinj : InjOn T S)
    (himage : ∀ s, MeasurableSet s → s ⊆ S → MeasurableSet (T '' s)) {J : X → ℝ≥0∞}
    (hJm : Measurable J) (hJ : ∀ x ∈ S, J x ≠ 0 ∧ J x ≠ ∞)
    (hcov : ∀ s, MeasurableSet s → s ⊆ S → ∀ g : X → ℝ≥0∞, Measurable g →
      ρ.withDensity g (T '' s) = ∫⁻ x in s, J x * g (T x) ∂ρ)
    {μ : Measure X} [SFinite μ] (hμ : μ ≪ ρ) :
    (μ.restrict S).map T ≪ ρ ∧
      (∀ᵐ x ∂ρ, x ∈ S → ((μ.restrict S).map T).rnDeriv ρ (T x) = μ.rnDeriv ρ x / J x) ∧
      ∀ {Φ : ℝ≥0∞ → ℝ≥0∞}, Measurable Φ → Φ 0 = 0 →
        ∫⁻ y, Φ (((μ.restrict S).map T).rnDeriv ρ y) ∂ρ =
          ∫⁻ x in S, J x * Φ (μ.rnDeriv ρ x / J x) ∂ρ := by
  have hac : (μ.restrict S).map T ≪ ρ := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hρA ↦ ?_
    set s := T ⁻¹' A ∩ S
    have hs : MeasurableSet s := (hT hA).inter hSm
    have hint : ∫⁻ x in s, J x ∂ρ = 0 := by
      have himg := hcov s hs inter_subset_right 1 measurable_const
      rw [withDensity_one, measure_mono_null ((image_preimage_subset T A).trans'
        (image_mono inter_subset_left)) hρA] at himg
      simpa using himg.symm
    have hρs : ρ s = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (((setLIntegral_eq_zero_iff hs hJm).mp hint).mono
        fun x hx hxs ↦ (hJ x hxs.2).1 (hx hxs))
    rw [Measure.map_apply hT hA, Measure.restrict_apply (hT hA)]
    exact hμ hρs
  set ν := (μ.restrict S).map T
  set g := ν.rnDeriv ρ
  have hν : ρ.withDensity g = ν := Measure.withDensity_rnDeriv_eq _ _ hac
  have hrest_eq : μ.restrict S = ρ.withDensity (S.indicator fun x ↦ J x * g (T x)) := by
    ext s hs
    have hsS : MeasurableSet (s ∩ S) := hs.inter hSm
    have hTs := himage _ hsS inter_subset_right
    calc μ.restrict S s = ν (T '' (s ∩ S)) := by
          rw [Measure.restrict_apply hs, Measure.map_apply hT hTs,
            Measure.restrict_apply (hT hTs), hinj.preimage_image_inter inter_subset_right]
      _ = ρ.withDensity g (T '' (s ∩ S)) := by rw [hν]
      _ = ∫⁻ x in s ∩ S, J x * g (T x) ∂ρ :=
          hcov _ hsS inter_subset_right g (Measure.measurable_rnDeriv ν ρ)
      _ = _ := by rw [withDensity_apply _ hs, setLIntegral_indicator hSm, inter_comm S s]
  have hJac : ∀ᵐ x ∂ρ, x ∈ S → g (T x) = μ.rnDeriv ρ x / J x := by
    have h₁ := Measure.rnDeriv_restrict μ ρ hSm
    rw [hrest_eq] at h₁
    filter_upwards [h₁.symm.trans (Measure.rnDeriv_withDensity ρ
      ((hJm.mul ((Measure.measurable_rnDeriv ν ρ).comp hT)).indicator hSm))] with x hx hxS
    rw [indicator_of_mem hxS, indicator_of_mem hxS] at hx
    rw [ENNReal.eq_div_iff (hJ x hxS).1 (hJ x hxS).2, hx]
  refine ⟨hac, hJac, fun {Φ} hΦm hΦ0 ↦ ?_⟩
  have hTS := himage S hSm subset_rfl
  have hg0 : ∀ᵐ y ∂ρ, y ∈ (T '' S)ᶜ → g y = 0 := by
    have hνc : ν (T '' S)ᶜ = 0 := by
      rw [Measure.map_apply hT hTS.compl, Measure.restrict_apply (hT hTS.compl)]
      exact measure_mono_null (fun x hx ↦ (hx.1 (mem_image_of_mem T hx.2)).elim) measure_empty
    rw [← setLIntegral_eq_zero_iff hTS.compl (Measure.measurable_rnDeriv ν ρ),
      ← withDensity_apply _ hTS.compl, hν, hνc]
  calc ∫⁻ y, Φ (g y) ∂ρ = ∫⁻ y, (T '' S).indicator (fun y ↦ Φ (g y)) y ∂ρ := by
        refine lintegral_congr_ae (hg0.mono fun y hy ↦ ?_)
        by_cases hyS : y ∈ T '' S
        · rw [indicator_of_mem hyS]
        · simp [indicator_of_notMem hyS, hy hyS, hΦ0]
    _ = ∫⁻ x in S, J x * Φ (g (T x)) ∂ρ := by
        rw [lintegral_indicator hTS, ← withDensity_apply _ hTS]
        exact hcov S hSm subset_rfl (fun y ↦ Φ (g y)) (hΦm.comp (Measure.measurable_rnDeriv ν ρ))
    _ = ∫⁻ x in S, J x * Φ (μ.rnDeriv ρ x / J x) ∂ρ :=
        setLIntegral_congr_fun_ae hSm (hJac.mono fun x hx hxS ↦ by rw [hx hxS])

/-- Equal-dimensional Sard theorem on `RoundSphere N 0 1`: any subset `s_zero ⊆ S` on which
`(D_amb x).det = 0` is mapped to a `roundSphereMeasure N 0 1`-null set. -/
private theorem spherical_null_image_of_det_zero {N : ℕ}
    {T : RoundSphere N 0 1 → RoundSphere N 0 1} {S : Set (RoundSphere N 0 1)}
    {D_amb : RoundSphere N 0 1 → (Euc (N + 1) →L[ℝ] Euc (N + 1))}
    (hD : ∀ x ∈ S, ∀ z ∈ radProj ⁻¹' S ∩ Shell N, radProj z = x →
      HasFDerivWithinAt (radialExt T) (D_amb x) (radProj ⁻¹' S ∩ Shell N) z)
    {s_zero : Set (RoundSphere N 0 1)} (hs_sub : s_zero ⊆ S)
    (hdet0 : ∀ x ∈ s_zero, (D_amb x).det = 0) :
    roundSphereMeasure N 0 1 (T '' s_zero) = 0 := by
  apply roundSphereMeasure_eq_zero_of_cone_null
  rw [← radialExt_image_cone]
  set cone_z := radProj ⁻¹' s_zero ∩ Shell N
  have hcone_sub : cone_z ⊆ radProj ⁻¹' S ∩ Shell N :=
    inter_subset_inter_left _ (preimage_mono hs_sub)
  refine TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin volume rfl
    (f' := fun z ↦ D_amb (radProj z))
    (fun z hz ↦ (hD (radProj z) (hs_sub hz.1) z (hcone_sub hz) rfl).mono hcone_sub)
    (fun z hz hsurj ↦ ?_)
  have hinj_lin : Function.Injective (D_amb (radProj z)).toLinearMap :=
    LinearMap.injective_iff_surjective.mpr hsurj
  have hdet_ne : (D_amb (radProj z)).det ≠ 0 := by
    change (D_amb (radProj z)).toLinearMap.det ≠ 0
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
    exact hinj_lin
  exact hdet_ne (hdet0 (radProj z) hz.1)

end AmbientRadialConeMeasureAndJacobian

/-! ### 3. Spherical Exponential Map, Antipodal Exclusion, and Reversible McCann Transport -/

section SphericalExpAndMcCannMap

private theorem dist_unitSphere_le_pi {N : ℕ} (x y : RoundSphere N 0 1) :
    dist x y ≤ Real.pi := by
  have h := RoundSphere.dist_le_pi_mul_radius zero_le_one x y
  rwa [one_mul] at h

/-- Ambient spherical exponential formula `cos ‖v‖ • p + sinc ‖v‖ • v`. -/
def expVec {N : ℕ} (p v : Euc (N + 1)) : Euc (N + 1) :=
  Real.cos ‖v‖ • p + Real.sinc ‖v‖ • v

private theorem norm_expVec_eq_one {N : ℕ} {p v : Euc (N + 1)} (hp : ‖p‖ = 1) (hpv : ⟪p, v⟫ = 0) :
    ‖expVec p v‖ = 1 := by
  have hsq : ‖expVec p v‖ ^ 2 = 1 := by
    dsimp only [expVec]
    rw [norm_add_sq_real, real_inner_smul_left, inner_smul_right, hpv, mul_zero, mul_zero,
      mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hp, mul_one,
      mul_pow, sq_abs, sq_abs]
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      rw [Real.sinc_of_ne_zero hvn, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hvn)]
      exact Real.cos_sq_add_sin_sq ‖v‖
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (expVec p v)])

/-- Spherical exponential map `RoundSphere N 0 1` along any ambient vector `v` (automatically
projected onto `(ℝ ∙ x.coeEuc)ᗮ`). -/
def expSphere {N : ℕ} (x : RoundSphere N 0 1) (v : Euc (N + 1)) : RoundSphere N 0 1 :=
  let v_tan : Euc (N + 1) := (unitTanProj x.coeEuc v : Euc (N + 1))
  RoundSphere.ofSphere ⟨expVec x.coeEuc v_tan, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_expVec_eq_one (mem_sphere_zero_iff_norm.mp x.toSphere.2)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (unitTanProj x.coeEuc v).2)⟩

private theorem coeEuc_expSphere_of_orth {N : ℕ} (x : RoundSphere N 0 1) {v : Euc (N + 1)}
    (hv : ⟪x.coeEuc, v⟫ = 0) :
    (expSphere x v).coeEuc = expVec x.coeEuc v := by
  have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  have hproj : (unitTanProj x.coeEuc v : Euc (N + 1)) = v := by
    rw [coe_unitTanProj_of_norm_one hx_norm, hv, zero_smul, sub_zero]
  change expVec x.coeEuc (unitTanProj x.coeEuc v : Euc (N + 1)) = expVec x.coeEuc v
  rw [hproj]

private theorem dist_expSphere_eq_norm {N : ℕ} (x : RoundSphere N 0 1) {v : Euc (N + 1)}
    (hv : ⟪x.coeEuc, v⟫ = 0) (hle : ‖v‖ ≤ Real.pi) :
    dist x (expSphere x v) = ‖v‖ := by
  have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  rw [RoundSphere.dist_eq_mul_arccos one_pos, one_mul, sub_zero, sub_zero, inv_one, one_smul,
    one_smul]
  change Real.arccos ⟪x.coeEuc, (expSphere x v).coeEuc⟫ = ‖v‖
  rw [coeEuc_expSphere_of_orth x hv]
  dsimp only [expVec]
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hx_norm,
    hv, one_pow, mul_one, mul_zero, add_zero]
  exact Real.arccos_cos (norm_nonneg v) hle

private theorem dist_expSphere_smul_eq {N : ℕ} (x : RoundSphere N 0 1) {v : Euc (N + 1)}
    (hv : ⟪x.coeEuc, v⟫ = 0) (hle : ‖v‖ ≤ Real.pi) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (expSphere x (s • v)) (expSphere x (t • v)) = |s - t| * ‖v‖ := by
  have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  have hsv : ⟪x.coeEuc, s • v⟫ = 0 := by rw [inner_smul_right, hv, mul_zero]
  have htv : ⟪x.coeEuc, t • v⟫ = 0 := by rw [inner_smul_right, hv, mul_zero]
  rw [RoundSphere.dist_eq_mul_arccos one_pos, one_mul, sub_zero, sub_zero, inv_one, one_smul,
    one_smul]
  change Real.arccos ⟪(expSphere x (s • v)).coeEuc, (expSphere x (t • v)).coeEuc⟫ = |s - t| * ‖v‖
  rw [coeEuc_expSphere_of_orth x hsv, coeEuc_expSphere_of_orth x htv]
  have habs_st : |s - t| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
  by_cases hv0 : v = 0
  · simp [hv0, expVec, hx_norm]
  · have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let w : Euc (N + 1) := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvn_pos,
        inv_mul_cancel₀ hvn_pos.ne']
    have hxw : ⟪x.coeEuc, w⟫ = 0 := by dsimp only [w]; rw [inner_smul_right, hv, mul_zero]
    have hexp_eq : ∀ {r : ℝ} (hr : 0 ≤ r),
        expVec x.coeEuc (r • v) = Real.cos (r * ‖v‖) • x.coeEuc + Real.sin (r * ‖v‖) • w := by
      intro r hr
      dsimp only [expVec, w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      rcases hr.eq_or_lt with rfl | hr_pos
      · simp
      · have hrn : r * ‖v‖ ≠ 0 := (mul_pos hr_pos hvn_pos).ne'
        rw [Real.sinc_of_ne_zero hrn, smul_smul, smul_smul]
        congr 2
        field_simp [hvn_pos.ne']
    rw [hexp_eq hs.1, hexp_eq ht.1]
    have hinner : ⟪Real.cos (s * ‖v‖) • x.coeEuc + Real.sin (s * ‖v‖) • w,
        Real.cos (t * ‖v‖) • x.coeEuc + Real.sin (t * ‖v‖) • w⟫ =
        Real.cos (|s - t| * ‖v‖) := by
      have hwx : ⟪w, x.coeEuc⟫ = 0 := by rw [real_inner_comm, hxw]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hx_norm, hw_norm, hxw, hwx]
      have hcos_sub : Real.cos (s * ‖v‖) * Real.cos (t * ‖v‖) +
          Real.sin (s * ‖v‖) * Real.sin (t * ‖v‖) = Real.cos ((s - t) * ‖v‖) := by
        rw [sub_mul, Real.cos_sub]
      have habs_cos : Real.cos (|s - t| * ‖v‖) = Real.cos ((s - t) * ‖v‖) := by
        rcases le_or_gt 0 (s - t) with hst | hst
        · rw [abs_of_nonneg hst]
        · rw [abs_of_neg hst, neg_mul, Real.cos_neg]
      linarith
    rw [hinner]
    exact Real.arccos_cos (mul_nonneg (abs_nonneg _) hvn_pos.le)
      ((mul_le_of_le_one_left hvn_pos.le habs_st).trans hle)

/-- Smoothness of `v ↦ Real.cos ‖v‖` everywhere on `Euc (N + 1)` (including `v = 0`). -/
private theorem hasFDerivAt_cos_norm {N : ℕ} (v : Euc (N + 1)) :
    HasFDerivAt (fun w : Euc (N + 1) ↦ Real.cos ‖w‖) ((-Real.sinc ‖v‖) • innerSL ℝ v) v := by
  by_cases hv : v = 0
  · subst hv
    simp only [norm_zero, Real.sinc_zero, neg_one_smul, map_zero, neg_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Euc (N + 1)) (mul_pos two_pos hε)] with h hh
    rw [mem_ball_zero_iff] at hh
    simp only [zero_add, norm_zero, Real.cos_zero, zero_apply, sub_zero, Real.norm_eq_abs]
    have hcos_low : 1 - ‖h‖ ^ 2 / 2 ≤ Real.cos ‖h‖ := by
      have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ Real.cos x - (1 - x ^ 2 / 2))
          (x - Real.sin x) x := fun x _ ↦
        ((Real.hasDerivAt_cos x).sub ((hasDerivAt_const x 1).sub
          ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring)
      have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hd x (interior_subset hx)).deriv]; rw [interior_Ici] at hx
          linarith [Real.sin_le (le_of_lt hx)])
      have h0 := hm (le_rfl : (0 : ℝ) ∈ Ici 0) (norm_nonneg h) (norm_nonneg h)
      simp only [Real.cos_zero] at h0; linarith
    have habs : |Real.cos ‖h‖ - 1| = 1 - Real.cos ‖h‖ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one ‖h‖))]
    rw [habs]
    nlinarith [norm_nonneg h]
  · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hd := (Real.hasDerivAt_cos ‖v‖).comp_hasFDerivAt v (hasFDerivAt_norm_of_ne_zero hv)
    refine hd.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro h
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      Real.sinc_of_ne_zero hvn]
    ring

/-- Smoothness of `v ↦ Real.sinc ‖v‖` everywhere on `Euc (N + 1)` (including `v = 0`). -/
private theorem hasFDerivAt_sinc_norm {N : ℕ} (v : Euc (N + 1)) :
    HasFDerivAt (fun w : Euc (N + 1) ↦ Real.sinc ‖w‖)
      (((‖v‖ * Real.cos ‖v‖ - Real.sin ‖v‖) / ‖v‖ ^ 3) • innerSL ℝ v) v := by
  by_cases hv : v = 0
  · subst hv
    simp only [map_zero, smul_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Euc (N + 1)) (mul_pos (by norm_num : (0 : ℝ) < 6) hε)]
      with h hh
    rw [mem_ball_zero_iff] at hh
    simp only [zero_add, norm_zero, Real.sinc_zero, zero_apply, sub_zero, Real.norm_eq_abs]
    have hsinc_low : 1 - ‖h‖ ^ 2 / 6 ≤ Real.sinc ‖h‖ := by
      by_cases hh0 : h = 0
      · simp [hh0]
      · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
        rw [Real.sinc_of_ne_zero hpos.ne', le_div_iff₀ hpos]
        have hsin_low : ‖h‖ - ‖h‖ ^ 3 / 6 ≤ Real.sin ‖h‖ := by
          have hf1 : ∀ u, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := fun u hu ↦ by
            have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ Real.cos x - (1 - x ^ 2 / 2))
                (x - Real.sin x) x := fun x _ ↦
              ((Real.hasDerivAt_cos x).sub ((hasDerivAt_const x 1).sub
                ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring)
            have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
              (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
              (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
              (fun x hx ↦ by
                rw [(hd x (interior_subset hx)).deriv]; rw [interior_Ici] at hx
                linarith [Real.sin_le (le_of_lt hx)])
            have h0 := hm (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
            simp only [Real.cos_zero] at h0; linarith
          have hd2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ Real.sin x - (x - x ^ 3 / 6))
              (Real.cos x - (1 - x ^ 2 / 2)) x := fun x _ ↦
            ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub
              ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring)
          have hm2 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun x hx ↦ (hd2 x hx).continuousAt.continuousWithinAt)
            (fun x hx ↦ (hd2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
            (fun x hx ↦ by
              rw [(hd2 x (interior_subset hx)).deriv]; rw [interior_Ici] at hx
              linarith [hf1 x (le_of_lt hx)])
          have h0 := hm2 (le_rfl : (0 : ℝ) ∈ Ici 0) hpos.le hpos.le
          simp only [Real.sin_zero] at h0; linarith
        linarith [show (1 - ‖h‖ ^ 2 / 6) * ‖h‖ = ‖h‖ - ‖h‖ ^ 3 / 6 by ring]
    have habs : |Real.sinc ‖h‖ - 1| = 1 - Real.sinc ‖h‖ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sinc_le_one ‖h‖))]
    rw [habs]
    nlinarith [norm_nonneg h]
  · have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hvn : ‖v‖ ≠ 0 := hvn_pos.ne'
    have hsinc_d : HasDerivAt Real.sinc ((‖v‖ * Real.cos ‖v‖ - Real.sin ‖v‖) / ‖v‖ ^ 2) ‖v‖ := by
      have hdiv : HasDerivAt (fun r : ℝ ↦ Real.sin r / r)
          ((Real.cos ‖v‖ * ‖v‖ - Real.sin ‖v‖ * 1) / ‖v‖ ^ 2) ‖v‖ :=
        (Real.hasDerivAt_sin ‖v‖).div (hasDerivAt_id' ‖v‖) hvn
      refine (hdiv.congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ne (x := (0 : ℝ))).mem_nhds hvn] with r hr
      exact Real.sinc_of_ne_zero hr
    have hd := hsinc_d.comp_hasFDerivAt v (hasFDerivAt_norm_of_ne_zero hv)
    refine hd.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro h
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hvn]

/-- Antipodal point `-x` on `RoundSphere N 0 1`. -/
private def antipode {N : ℕ} (x : RoundSphere N 0 1) : RoundSphere N 0 1 :=
  RoundSphere.ofSphere ⟨-x.coeEuc, by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp x.toSphere.2⟩

private theorem coeEuc_antipode {N : ℕ} (x : RoundSphere N 0 1) :
    (antipode x).coeEuc = -x.coeEuc := rfl

/-- Orthogonality of the radial gradient `∇ (φ ∘ radProj)` at unit vectors. -/
private theorem inner_coeEuc_gradient_rad_eq_zero {N : ℕ} {φ : RoundSphere N 0 1 → ℝ}
    {x : RoundSphere N 0 1} (hd : DifferentiableAt ℝ (fun z ↦ φ (radProj z)) x.coeEuc) :
    ⟪x.coeEuc, (∇ fun z ↦ φ (radProj z)) x.coeEuc⟫ = 0 := by
  have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  have hx_ne : x.coeEuc ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
  have hray : HasDerivAt (fun r : ℝ ↦ r • x.coeEuc) x.coeEuc 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x.coeEuc
  have hcomp : HasDerivAt (fun r : ℝ ↦ φ (radProj (r • x.coeEuc)))
      (⟪(∇ fun z ↦ φ (radProj z)) x.coeEuc, x.coeEuc⟫) 1 := by
    have h1 : HasFDerivAt (fun z ↦ φ (radProj z))
        ((InnerProductSpace.toDual ℝ (Euc (N + 1))) ((∇ fun z ↦ φ (radProj z)) x.coeEuc))
        ((1 : ℝ) • x.coeEuc) := by
      rw [one_smul]
      exact hd.hasGradientAt.hasFDerivAt
    exact h1.comp_hasDerivAt 1 hray
  have hconst : (fun r : ℝ ↦ φ (radProj (r • x.coeEuc))) =ᶠ[𝓝 (1 : ℝ)]
      fun _ ↦ φ x := by
    filter_upwards [Ioi_mem_nhds one_pos] with r (hr : 0 < r)
    rw [radProj_smul_of_pos hr hx_ne, radProj_coeEuc]
  have h0 : HasDerivAt (fun _ : ℝ ↦ φ x) 0 1 := hasDerivAt_const 1 (φ x)
  have heq := hcomp.unique (h0.congr_of_eventuallyEq hconst)
  rwa [real_inner_comm] at heq

/-- **McCann's Antipodal Exclusion & Exponential Formula (`2 ≤ N`)**: at any differentiability
point `x` of `φ ∘ radProj` where `φ + ψ ≤ dist^2 / 2` and `φ x + ψ y = dist x y ^ 2 / 2`, we have
`y ≠ antipode x`, `dist x y = ‖(∇ (φ ∘ radProj)) x.coeEuc‖ < π`, and
`y = expSphere x (-(∇ (φ ∘ radProj)) x.coeEuc)`. -/
private theorem mccann_contact_eq_expSphere {N : ℕ} (hN : 2 ≤ N)
    {φ ψ : RoundSphere N 0 1 → ℝ}
    (hfeas : ∀ x' y', φ x' + ψ y' ≤ dist x' y' ^ 2 / 2)
    {x y : RoundSphere N 0 1}
    (hd : DifferentiableAt ℝ (fun z ↦ φ (radProj z)) x.coeEuc)
    (hcontact : φ x + ψ y = dist x y ^ 2 / 2) :
    let V := (∇ fun z ↦ φ (radProj z)) x.coeEuc
    dist x y = ‖V‖ ∧ ‖V‖ < Real.pi ∧ y = expSphere x (-V) := by
  intro V
  have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  have hy_norm : ‖y.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp y.toSphere.2
  have hx_ne : x.coeEuc ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
  have hV_orth : ⟪x.coeEuc, V⟫ = 0 := inner_coeEuc_gradient_rad_eq_zero hd
  have hexp_zero_vec : ∀ v : Euc (N + 1), expSphere x ((0 : ℝ) • v) = x := fun v ↦ by
    apply RoundSphere.ext; apply Subtype.ext
    change (expSphere x ((0 : ℝ) • v)).coeEuc = x.coeEuc
    rw [zero_smul, coeEuc_expSphere_of_orth x (inner_zero_right _)]
    simp [expVec]
  -- Great-circle directional derivative inequality for any unit `u ∈ (ℝ ∙ x.coeEuc)ᗮ`.
  have hgc_deriv : ∀ {u : Euc (N + 1)}, ‖u‖ = 1 → ⟪x.coeEuc, u⟫ = 0 →
      ∀ s : ℝ, φ (expSphere x (s • u)) - φ x ≤
        dist (expSphere x (s • u)) y ^ 2 / 2 - dist x y ^ 2 / 2 := by
    intro u _ _ s
    linarith [hfeas (expSphere x (s • u)) y, hcontact]
  have hgc_curve : ∀ {u : Euc (N + 1)}, ‖u‖ = 1 → ⟪x.coeEuc, u⟫ = 0 →
      HasDerivAt (fun s : ℝ ↦ φ (expSphere x (s • u))) ⟪V, u⟫ 0 := by
    intro u hu hxu
    let γ : ℝ → Euc (N + 1) := fun s ↦ Real.cos s • x.coeEuc + Real.sin s • u
    have hγ_d : HasDerivAt γ u 0 := by
      have h1 := ((Real.hasDerivAt_cos 0).smul_const x.coeEuc).add
        ((Real.hasDerivAt_sin 0).smul_const u)
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hγ0 : γ 0 = x.coeEuc := by simp [γ]
    have hcomp : HasDerivAt (fun s ↦ φ (radProj (γ s))) ⟪V, u⟫ 0 := by
      have hfd := hd.hasGradientAt.hasFDerivAt
      rw [← hγ0] at hfd
      exact (hfd.comp_hasDerivAt 0 hγ_d).congr_deriv (by simp [hγ0, V])
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    have hγ_norm : ‖γ s‖ = 1 := by
      have hsq : ‖γ s‖ ^ 2 = 1 := by
        dsimp only [γ]
        rw [norm_add_sq_real, real_inner_smul_left, inner_smul_right, hxu, mul_zero, mul_zero,
          mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx_norm,
          hu, mul_one, mul_one, sq_abs, sq_abs]
        exact Real.cos_sq_add_sin_sq s
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (γ s)])
    dsimp only [Function.comp_apply]
    congr 1
    apply RoundSphere.ext; apply Subtype.ext
    change (expSphere x (s • u)).coeEuc = (radProj (γ s)).coeEuc
    have hγ_ne : γ s ≠ 0 := norm_ne_zero_iff.mp (by rw [hγ_norm]; exact one_ne_zero)
    rw [coeEuc_radProj_of_ne_zero hγ_ne, hγ_norm, inv_one, one_smul,
      coeEuc_expSphere_of_orth x (by rw [inner_smul_right, hxu, mul_zero])]
    dsimp only [expVec, γ]
    rw [norm_smul, Real.norm_eq_abs, hu, mul_one, Real.cos_abs]
    by_cases hs0 : s = 0
    · simp [hs0]
    · have habs_ne : |s| ≠ 0 := abs_ne_zero.mpr hs0
      rw [Real.sinc_of_ne_zero habs_ne, smul_smul]
      rcases lt_or_gt_of_ne hs0 with hneg | hpos
      · rw [abs_of_neg hneg, Real.sin_neg, neg_div_neg_eq, div_mul_cancel₀ _ hs0]
      · rw [abs_of_pos hpos, div_mul_cancel₀ _ hs0]
  -- Step 1: Exclude `y = antipode x` using `finrank (ℝ ∙ x.coeEuc)ᗮ = N ≥ 2 > 0`.
  have hy_ne_antipode : y ≠ antipode x := by
    intro hy_anti
    have hdim : Module.finrank ℝ (ℝ ∙ x.coeEuc)ᗮ = N := by
      have h1 := (ℝ ∙ x.coeEuc).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hx_ne, finrank_euclideanSpace_fin] at h1
      omega
    have : Nontrivial (ℝ ∙ x.coeEuc)ᗮ := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
    obtain ⟨u_sub, hu_norm⟩ := exists_norm_eq (ℝ ∙ x.coeEuc)ᗮ zero_le_one
    have hxu : ⟪x.coeEuc, u_sub.1⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp u_sub.2
    have hu1 : ‖u_sub.1‖ = 1 := hu_norm
    have hd_anti : ∀ s : ℝ, |s| ≤ Real.pi →
        dist (expSphere x (s • u_sub.1)) (antipode x) = Real.pi - |s| := by
      intro s hs
      rw [RoundSphere.dist_eq_mul_arccos one_pos, one_mul, sub_zero, sub_zero, inv_one, one_smul,
        one_smul]
      change Real.arccos ⟪(expSphere x (s • u_sub.1)).coeEuc, (antipode x).coeEuc⟫ = Real.pi - |s|
      rw [coeEuc_expSphere_of_orth x (by rw [inner_smul_right, hxu, mul_zero]), coeEuc_antipode]
      dsimp only [expVec]
      rw [norm_smul, Real.norm_eq_abs, hu1, mul_one, inner_neg_right, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hx_norm, real_inner_comm x.coeEuc u_sub.1, hxu, one_pow,
        mul_one, mul_zero, mul_zero, add_zero, ← Real.cos_pi_sub]
      exact Real.arccos_cos (sub_nonneg.mpr hs) (sub_le_self Real.pi (abs_nonneg s))
    have hd0 : dist x (antipode x) = Real.pi := by
      have h := hd_anti 0 (by simp [Real.pi_pos.le])
      rwa [hexp_zero_vec, abs_zero, sub_zero] at h
    have hlim_pos := (hgc_curve hu1 hxu).tendsto_slope_zero_right
    have hev_pos : (fun s : ℝ ↦ s⁻¹ • (φ (expSphere x ((0 + s) • u_sub.1)) -
        φ (expSphere x ((0 : ℝ) • u_sub.1)))) ≤ᶠ[𝓝[>] (0 : ℝ)]
        fun s ↦ -Real.pi + s / 2 := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s ⟨hs0, hspi⟩
      rw [zero_add, hexp_zero_vec]
      have hinc := hgc_deriv hu1 hxu s
      rw [hy_anti, hd0, hd_anti s (by rw [abs_of_pos hs0]; exact hspi.le),
        abs_of_pos hs0] at hinc
      rw [smul_eq_mul, inv_mul_le_iff₀ hs0]
      nlinarith
    have hlim_rhs : Tendsto (fun s : ℝ ↦ -Real.pi + s / 2) (𝓝[>] 0) (𝓝 (-Real.pi)) := by
      have hc : Continuous fun s : ℝ ↦ -Real.pi + s / 2 := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hle1 : ⟪V, u_sub.1⟫ ≤ -Real.pi := le_of_tendsto_of_tendsto hlim_pos hlim_rhs hev_pos
    -- Repeat with `-u_sub.1`!
    have hnu1 : ‖-u_sub.1‖ = 1 := by rw [norm_neg, hu1]
    have hxnu : ⟪x.coeEuc, -u_sub.1⟫ = 0 := by rw [inner_neg_right, hxu, neg_zero]
    have hlim_neg := (hgc_curve hnu1 hxnu).tendsto_slope_zero_right
    have hd_anti_neg : ∀ s : ℝ, |s| ≤ Real.pi →
        dist (expSphere x (s • (-u_sub.1))) (antipode x) = Real.pi - |s| := by
      intro s hs
      simpa [smul_neg, ← neg_smul] using hd_anti (-s) (by simpa using hs)
    have hev_neg : (fun s : ℝ ↦ s⁻¹ • (φ (expSphere x ((0 + s) • (-u_sub.1))) -
        φ (expSphere x ((0 : ℝ) • (-u_sub.1))))) ≤ᶠ[𝓝[>] (0 : ℝ)]
        fun s ↦ -Real.pi + s / 2 := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s ⟨hs0, hspi⟩
      rw [zero_add, hexp_zero_vec]
      have hinc := hgc_deriv hnu1 hxnu s
      rw [hy_anti, hd0, hd_anti_neg s (by rw [abs_of_pos hs0]; exact hspi.le),
        abs_of_pos hs0] at hinc
      rw [smul_eq_mul, inv_mul_le_iff₀ hs0]
      nlinarith
    have hle2 : ⟪V, -u_sub.1⟫ ≤ -Real.pi := le_of_tendsto_of_tendsto hlim_neg hlim_rhs hev_neg
    rw [inner_neg_right] at hle2
    linarith [Real.pi_pos]
  -- Step 2: Since `y ≠ antipode x`, `θ := dist x y < π`, and differentiating at `0` fixes `V`.
  set θ := dist x y
  have hθ_nn : 0 ≤ θ := dist_nonneg
  have hθ_le_pi : θ ≤ Real.pi := dist_unitSphere_le_pi x y
  have hθ_lt_pi : θ < Real.pi := by
    refine lt_of_le_of_ne hθ_le_pi fun hθ_eq ↦ hy_ne_antipode ?_
    have hcos_eq : Real.arccos ⟪x.coeEuc, y.coeEuc⟫ = Real.pi := by
      have hd_arccos := RoundSphere.dist_eq_mul_arccos (N := N) (c := 0) one_pos x y
      simpa [RoundSphere.coeEuc, RoundSphere.val, θ] using hd_arccos.symm.trans hθ_eq
    have habs_xy : |⟪x.coeEuc, y.coeEuc⟫| ≤ 1 := by
      simpa [hx_norm, hy_norm] using abs_real_inner_le_norm x.coeEuc y.coeEuc
    have hinner_neg1 : ⟪x.coeEuc, y.coeEuc⟫ = -1 := by
      have := congrArg Real.cos hcos_eq
      rwa [Real.cos_arccos (abs_le.mp habs_xy).1 (abs_le.mp habs_xy).2, Real.cos_pi] at this
    have hnorm_sum : ‖y.coeEuc + x.coeEuc‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hy_norm, hx_norm, real_inner_comm, hinner_neg1]; ring
    apply RoundSphere.ext; apply Subtype.ext
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sum))
  -- Compute `⟪V, u⟫` for every unit `u ∈ (ℝ ∙ x.coeEuc)ᗮ`.
  rcases eq_or_ne x y with rfl | hxy
  · -- Case `y = x` (`θ = 0`): `dist (expSphere x (s • u)) x ^ 2 / 2 = s ^ 2 / 2` near `0`.
    have hθ0 : θ = 0 := dist_self x
    have hV0 : V = 0 := by
      by_contra hV_ne
      have hVn_pos : 0 < ‖V‖ := norm_pos_iff.mpr hV_ne
      let u : Euc (N + 1) := ‖V‖⁻¹ • V
      have hu1 : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hVn_pos,
          inv_mul_cancel₀ hVn_pos.ne']
      have hxu : ⟪x.coeEuc, u⟫ = 0 := by dsimp only [u]; rw [inner_smul_right, hV_orth, mul_zero]
      have hlim := (hgc_curve hu1 hxu).tendsto_slope_zero_right
      have hev : (fun s : ℝ ↦ s⁻¹ • (φ (expSphere x ((0 + s) • u)) -
          φ (expSphere x ((0 : ℝ) • u)))) ≤ᶠ[𝓝[>] (0 : ℝ)] fun s ↦ s / 2 := by
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s ⟨hs0, hspi⟩
        rw [zero_add, hexp_zero_vec]
        have hinc := hgc_deriv hu1 hxu s
        have hd_s : dist (expSphere x (s • u)) x = s := by
          rw [dist_comm, dist_expSphere_eq_norm x (by rw [inner_smul_right, hxu, mul_zero])]
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hu1, mul_one]
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hu1, mul_one]; exact hspi.le
        rw [hθ0, hd_s] at hinc
        rw [smul_eq_mul, inv_mul_le_iff₀ hs0]
        linarith
      have hlim_zero : Tendsto (fun s : ℝ ↦ s / 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun s : ℝ ↦ s / 2 := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hle0 : ⟪V, u⟫ ≤ 0 := le_of_tendsto_of_tendsto hlim hlim_zero hev
      have hVu : ⟪V, u⟫ = ‖V‖ := by
        dsimp only [u]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hVn_pos.ne']
      linarith
    rw [hθ0, hV0, norm_zero]
    refine ⟨rfl, Real.pi_pos, ?_⟩
    apply RoundSphere.ext; apply Subtype.ext
    change x.coeEuc = (expSphere x (-0)).coeEuc
    rw [neg_zero, coeEuc_expSphere_of_orth x (inner_zero_right _)]
    simp [expVec]
  · -- Case `y ≠ x` (`0 < θ < π`): `y.coeEuc = cos θ • x.coeEuc + sin θ • w` for unit `w ⊥ x`.
    have hyx : y ≠ x := hxy.symm
    have hθ_pos : 0 < θ := dist_pos.mpr hxy
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    have hinner_xy : ⟪x.coeEuc, y.coeEuc⟫ = Real.cos θ := by
      have hd_arccos := RoundSphere.dist_eq_mul_arccos (N := N) (c := 0) one_pos x y
      simp only [one_mul, sub_zero, inv_one, one_smul, RoundSphere.val] at hd_arccos
      have habs_xy : |⟪x.coeEuc, y.coeEuc⟫| ≤ 1 := by
        simpa [hx_norm, hy_norm] using abs_real_inner_le_norm x.coeEuc y.coeEuc
      change θ = Real.arccos ⟪x.coeEuc, y.coeEuc⟫ at hd_arccos
      rw [hd_arccos, Real.cos_arccos (abs_le.mp habs_xy).1 (abs_le.mp habs_xy).2]
    let w : Euc (N + 1) := (Real.sin θ)⁻¹ • (y.coeEuc - Real.cos θ • x.coeEuc)
    have hw_norm : ‖w‖ = 1 := by
      have hsq : ‖y.coeEuc - Real.cos θ • x.coeEuc‖ ^ 2 = Real.sin θ ^ 2 := by
        rw [norm_sub_sq_real, hy_norm, norm_smul, Real.norm_eq_abs, hx_norm, mul_one, sq_abs,
          inner_smul_right, real_inner_comm x.coeEuc y.coeEuc, hinner_xy]
        linarith [Real.sin_sq_add_cos_sq θ]
      have hn : ‖y.coeEuc - Real.cos θ • x.coeEuc‖ = Real.sin θ :=
        (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp hsq
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_pos, hn,
        inv_mul_cancel₀ hsin_pos.ne']
    have hxw : ⟪x.coeEuc, w⟫ = 0 := by
      dsimp only [w]
      rw [inner_smul_right, inner_sub_right, hinner_xy, inner_smul_right,
        real_inner_self_eq_norm_sq, hx_norm]
      ring
    have hy_decomp : y.coeEuc = Real.cos θ • x.coeEuc + Real.sin θ • w := by
      dsimp only [w]; rw [smul_inv_smul₀ hsin_pos.ne']; abel
    have hVu_le : ∀ {u : Euc (N + 1)}, ‖u‖ = 1 → ⟪x.coeEuc, u⟫ = 0 →
        ⟪V, u⟫ ≤ -θ * ⟪w, u⟫ := by
      intro u hu1 hxu
      let α_fn : ℝ → ℝ := fun s ↦
        Real.cos s * Real.cos θ + Real.sin s * Real.sin θ * ⟪w, u⟫
      have hα0 : α_fn 0 = Real.cos θ := by simp [α_fn]
      have hα_lt1 : |Real.cos θ| < 1 := by
        rw [abs_lt]
        exact ⟨by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le le_rfl hθ_lt_pi,
          Real.cos_pi],
          by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_lt_pi.le hθ_pos,
          Real.cos_zero]⟩
      have hα_d : HasDerivAt α_fn (Real.sin θ * ⟪w, u⟫) 0 := by
        have hd1 := ((Real.hasDerivAt_cos 0).mul_const (Real.cos θ)).add
          (((Real.hasDerivAt_sin 0).mul_const (Real.sin θ)).mul_const ⟪w, u⟫)
        exact (hd1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have hdist_d : HasDerivAt (fun s ↦ Real.arccos (α_fn s) ^ 2 / 2) (-θ * ⟪w, u⟫) 0 := by
        have harc : HasDerivAt (fun s ↦ Real.arccos (α_fn s))
            (-(Real.sin θ * ⟪w, u⟫) / Real.sqrt (1 - α_fn 0 ^ 2)) 0 := by
          have h1 := (Real.hasDerivAt_arccos (hα0.symm ▸ (abs_lt.mp hα_lt1).1.ne')
            (hα0.symm ▸ (abs_lt.mp hα_lt1).2.ne)).comp 0 hα_d
          exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
            (by simp [div_eq_inv_mul])
        have hsq_sin : Real.sqrt (1 - α_fn 0 ^ 2) = Real.sin θ := by
          rw [hα0, ← Real.sin_sq, Real.sqrt_sq hsin_pos.le]
        have harc0 : Real.arccos (α_fn 0) = θ := by
          rw [hα0, Real.arccos_cos hθ_pos.le hθ_lt_pi.le]
        have hp := ((harc.pow 2).div_const 2).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
        rw [hsq_sin, harc0] at hp
        refine hp.congr_deriv ?_
        field_simp [hsin_pos.ne']
        ring
      have hdist_eq_ev : (fun s : ℝ ↦ Real.arccos (α_fn s) ^ 2 / 2) =ᶠ[𝓝 (0 : ℝ)]
          fun s ↦ dist (expSphere x (s • u)) y ^ 2 / 2 := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos] with s _
        rw [RoundSphere.dist_eq_mul_arccos one_pos, one_mul, sub_zero, sub_zero, inv_one,
          one_smul, one_smul]
        change _ = (Real.arccos ⟪(expSphere x (s • u)).coeEuc, y.coeEuc⟫) ^ 2 / 2
        rw [coeEuc_expSphere_of_orth x (by rw [inner_smul_right, hxu, mul_zero])]
        have hexp_s : expVec x.coeEuc (s • u) = Real.cos s • x.coeEuc + Real.sin s • u := by
          dsimp only [expVec]
          rw [norm_smul, Real.norm_eq_abs, hu1, mul_one, Real.cos_abs]
          by_cases hs0 : s = 0
          · simp [hs0]
          · rw [Real.sinc_of_ne_zero (abs_ne_zero.mpr hs0), smul_smul]
            rcases lt_or_gt_of_ne hs0 with hneg | hpos
            · rw [abs_of_neg hneg, Real.sin_neg, neg_div_neg_eq, div_mul_cancel₀ _ hs0]
            · rw [abs_of_pos hpos, div_mul_cancel₀ _ hs0]
        have hux : ⟪u, x.coeEuc⟫ = 0 := by rw [real_inner_comm, hxu]
        have huw : ⟪u, w⟫ = ⟪w, u⟫ := real_inner_comm w u
        rw [hexp_s]
        conv_rhs => rw [hy_decomp]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, hx_norm, hxw, hux, huw]
        congr 3
        dsimp only [α_fn]
        ring
      have hlim_lhs := (hgc_curve hu1 hxu).tendsto_slope_zero_right
      have hlim_rhs := (hdist_d.congr_of_eventuallyEq hdist_eq_ev.symm).tendsto_slope_zero_right
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs0 : 0 < s)
      rw [zero_add, hexp_zero_vec, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hgc_deriv hu1 hxu s) (inv_nonneg.mpr hs0.le)
    -- Deduce `V = -θ • w`!
    have hV_eq : V = -(θ • w) := by
      have hdiff_orth : ⟪x.coeEuc, V + θ • w⟫ = 0 := by
        rw [inner_add_right, hV_orth, inner_smul_right, hxw, mul_zero, add_zero]
      by_contra hne
      have hdiff_ne : V + θ • w ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)
      have hn_pos : 0 < ‖V + θ • w‖ := norm_pos_iff.mpr hdiff_ne
      let u : Euc (N + 1) := ‖V + θ • w‖⁻¹ • (V + θ • w)
      have hu1 : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos,
          inv_mul_cancel₀ hn_pos.ne']
      have hxu : ⟪x.coeEuc, u⟫ = 0 := by dsimp only [u]; rw [inner_smul_right, hdiff_orth, mul_zero]
      have hle := hVu_le hu1 hxu
      have hpos_in : ⟪V + θ • w, u⟫ = ‖V + θ • w‖ := by
        dsimp only [u]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hn_pos.ne']
      rw [inner_add_left, real_inner_smul_left] at hpos_in
      linarith
    have hV_norm : ‖V‖ = θ := by
      rw [hV_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos, hw_norm, mul_one]
    refine ⟨hV_norm.symm, hV_norm ▸ hθ_lt_pi, ?_⟩
    apply RoundSphere.ext; apply Subtype.ext
    change y.coeEuc = (expSphere x (-V)).coeEuc
    rw [hV_eq, neg_neg, coeEuc_expSphere_of_orth x (by rw [inner_smul_right, hxw, mul_zero])]
    dsimp only [expVec]
    have hnw : ‖θ • w‖ = θ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos, hw_norm, mul_one]
    rw [hnw, Real.sinc_of_ne_zero hθ_pos.ne', smul_smul, div_mul_cancel₀ _ hθ_pos.ne', ← hy_decomp]

/-- **Injectivity of McCann's Displacement Interpolation `T_t` (`0 < t < 1`)**: if `(x_i, y_i)` are
in the Kantorovich dual contact set (`φ + ψ ≤ dist^2 / 2` with equality on `(x_i, y_i)`),
`y_i = expSphere x_i (-V_i)` with `⟪x_i, V_i⟫ = 0` and `‖V_i‖ < π`, and
`expSphere x₁ (-(t • V₁)) = expSphere x₂ (-(t • V₂))` for `0 < t < 1`, then `x₁ = x₂`. -/
private theorem mccann_injOn_interpolant {N : ℕ} {φ ψ : RoundSphere N 0 1 → ℝ}
    (hfeas : ∀ x' y', φ x' + ψ y' ≤ dist x' y' ^ 2 / 2)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {x₁ x₂ : RoundSphere N 0 1} {V₁ V₂ : Euc (N + 1)}
    (hV₁_orth : ⟪x₁.coeEuc, V₁⟫ = 0) (hV₂_orth : ⟪x₂.coeEuc, V₂⟫ = 0)
    (hV₁_lt : ‖V₁‖ < Real.pi) (hV₂_lt : ‖V₂‖ < Real.pi)
    (hc₁ : φ x₁ + ψ (expSphere x₁ (-V₁)) = dist x₁ (expSphere x₁ (-V₁)) ^ 2 / 2)
    (hc₂ : φ x₂ + ψ (expSphere x₂ (-V₂)) = dist x₂ (expSphere x₂ (-V₂)) ^ 2 / 2)
    (heq_z : expSphere x₁ (-(t • V₁)) = expSphere x₂ (-(t • V₂))) :
    x₁ = x₂ := by
  set y₁ := expSphere x₁ (-V₁)
  set y₂ := expSphere x₂ (-V₂)
  set z := expSphere x₁ (-(t • V₁))
  set θ₁ := ‖V₁‖
  set θ₂ := ‖V₂‖
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have hnV₁_orth : ⟪x₁.coeEuc, -V₁⟫ = 0 := by rw [inner_neg_right, hV₁_orth, neg_zero]
  have hnV₂_orth : ⟪x₂.coeEuc, -V₂⟫ = 0 := by rw [inner_neg_right, hV₂_orth, neg_zero]
  have hnV₁_le : ‖-V₁‖ ≤ Real.pi := by rw [norm_neg]; exact hV₁_lt.le
  have hnV₂_le : ‖-V₂‖ ≤ Real.pi := by rw [norm_neg]; exact hV₂_lt.le
  have hd_x₁y₁ : dist x₁ y₁ = θ₁ := by
    have h := dist_expSphere_eq_norm x₁ hnV₁_orth hnV₁_le
    rwa [norm_neg] at h
  have hd_x₂y₂ : dist x₂ y₂ = θ₂ := by
    have h := dist_expSphere_eq_norm x₂ hnV₂_orth hnV₂_le
    rwa [norm_neg] at h
  have hexp_zero : ∀ u : RoundSphere N 0 1, ∀ v : Euc (N + 1), expSphere u ((0 : ℝ) • v) = u := by
    intro u v
    apply RoundSphere.ext; apply Subtype.ext
    change (expSphere u ((0 : ℝ) • v)).coeEuc = u.coeEuc
    rw [zero_smul, coeEuc_expSphere_of_orth u (inner_zero_right _)]
    simp [expVec]
  have hd_x₁z : dist x₁ z = t * θ₁ := by
    have h := dist_expSphere_smul_eq x₁ hnV₁_orth hnV₁_le ⟨le_rfl, zero_le_one⟩ ht_Icc
    rw [hexp_zero, smul_neg, zero_sub, abs_neg, abs_of_pos ht0, norm_neg] at h
    exact h
  have hd_zy₁ : dist z y₁ = (1 - t) * θ₁ := by
    have h := dist_expSphere_smul_eq x₁ hnV₁_orth hnV₁_le ht_Icc ⟨zero_le_one, le_rfl⟩
    rw [one_smul, smul_neg, show |t - 1| = 1 - t by rw [abs_sub_comm, abs_of_pos h1mt],
      norm_neg] at h
    exact h
  have hd_x₂z : dist x₂ z = t * θ₂ := by
    have h := dist_expSphere_smul_eq x₂ hnV₂_orth hnV₂_le ⟨le_rfl, zero_le_one⟩ ht_Icc
    rw [hexp_zero, smul_neg, ← heq_z, zero_sub, abs_neg, abs_of_pos ht0, norm_neg] at h
    exact h
  have hd_zy₂ : dist z y₂ = (1 - t) * θ₂ := by
    have h := dist_expSphere_smul_eq x₂ hnV₂_orth hnV₂_le ht_Icc ⟨zero_le_one, le_rfl⟩
    rw [one_smul, smul_neg, ← heq_z, show |t - 1| = 1 - t by rw [abs_sub_comm, abs_of_pos h1mt],
      norm_neg] at h
    exact h
  -- 2-cyclical monotonicity + triangle inequality through `z`.
  have hcyc : dist x₁ y₁ ^ 2 + dist x₂ y₂ ^ 2 ≤ dist x₁ y₂ ^ 2 + dist x₂ y₁ ^ 2 := by
    linarith [hfeas x₁ y₂, hfeas x₂ y₁, hc₁, hc₂]
  have htri₁ : dist x₁ y₂ ≤ t * θ₁ + (1 - t) * θ₂ :=
    (dist_triangle x₁ z y₂).trans (by rw [hd_x₁z, hd_zy₂])
  have htri₂ : dist x₂ y₁ ≤ t * θ₂ + (1 - t) * θ₁ :=
    (dist_triangle x₂ z y₁).trans (by rw [hd_x₂z, hd_zy₁])
  have htri₁_sq : dist x₁ y₂ ^ 2 ≤ (t * θ₁ + (1 - t) * θ₂) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg htri₁ 2
  have htri₂_sq : dist x₂ y₁ ^ 2 ≤ (t * θ₂ + (1 - t) * θ₁) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg htri₂ 2
  rw [hd_x₁y₁, hd_x₂y₂] at hcyc
  have hident : (t * θ₁ + (1 - t) * θ₂) ^ 2 + (t * θ₂ + (1 - t) * θ₁) ^ 2 =
      θ₁ ^ 2 + θ₂ ^ 2 - 2 * t * (1 - t) * (θ₁ - θ₂) ^ 2 := by ring
  have hdiff_zero : (θ₁ - θ₂) ^ 2 ≤ 0 := by
    have hprod_pos : 0 < 2 * t * (1 - t) := by positivity
    nlinarith [hcyc, htri₁_sq, htri₂_sq, hident]
  have hθ_eq : θ₁ = θ₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hdiff_zero (sq_nonneg _)))
  rw [hθ_eq] at hd_x₁z hd_zy₁ htri₁ htri₂ htri₁_sq htri₂_sq hcyc
  have hsum_θ : t * θ₂ + (1 - t) * θ₂ = θ₂ := by ring
  rw [hsum_θ] at htri₁ htri₂ htri₁_sq htri₂_sq
  have hd_x₁y₂_eq : dist x₁ y₂ = θ₂ := by
    have hsq_eq : dist x₁ y₂ ^ 2 = θ₂ ^ 2 := by nlinarith
    exact (sq_eq_sq₀ dist_nonneg (norm_nonneg V₂)).mp hsq_eq
  have hθ₂_nn : 0 ≤ θ₂ := norm_nonneg V₂
  rcases hθ₂_nn.eq_or_lt with hθ0 | hθ_pos
  · -- `θ₂ = 0`: `x₁ = z = x₂`.
    have hd1 : dist x₁ z = 0 := by rw [hd_x₁z, ← hθ0, mul_zero]
    have hd2 : dist x₂ z = 0 := by rw [hd_x₂z, ← hθ0, mul_zero]
    exact (dist_eq_zero.mp hd1).trans (dist_eq_zero.mp hd2).symm
  · -- `0 < θ₂ < π`: `x₁`, `z`, `y₂` and `x₂`, `z`, `y₂` are collinear along the unique geodesic!
    have hz_norm : ‖z.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp z.toSphere.2
    have htθ_pos : 0 < t * θ₂ := mul_pos ht0 hθ_pos
    have htθ_pi : t * θ₂ < Real.pi := (mul_lt_of_lt_one_left hθ_pos ht1).trans hV₂_lt
    have h1mtθ_pos : 0 < (1 - t) * θ₂ := mul_pos h1mt hθ_pos
    have h1mtθ_pi : (1 - t) * θ₂ < Real.pi :=
      (mul_lt_of_lt_one_left hθ_pos (by linarith)).trans hV₂_lt
    have hsin_t : 0 < Real.sin (t * θ₂) := Real.sin_pos_of_pos_of_lt_pi htθ_pos htθ_pi
    have hsin_1mt : 0 < Real.sin ((1 - t) * θ₂) :=
      Real.sin_pos_of_pos_of_lt_pi h1mtθ_pos h1mtθ_pi
    have hinner_of_dist : ∀ a b : RoundSphere N 0 1,
        ⟪a.coeEuc, b.coeEuc⟫ = Real.cos (dist a b) := by
      intro a b
      have ha : ‖a.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp a.toSphere.2
      have hb : ‖b.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp b.toSphere.2
      have habs : |⟪a.coeEuc, b.coeEuc⟫| ≤ 1 := by
        simpa [ha, hb] using abs_real_inner_le_norm a.coeEuc b.coeEuc
      have hd := RoundSphere.dist_eq_mul_arccos (N := N) (c := 0) one_pos a b
      simp only [one_mul, sub_zero, inv_one, one_smul, RoundSphere.val] at hd
      change dist a b = Real.arccos ⟪a.coeEuc, b.coeEuc⟫ at hd
      rw [hd, Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]
    let u₁ : Euc (N + 1) := (Real.sin (t * θ₂))⁻¹ • (x₁.coeEuc - Real.cos (t * θ₂) • z.coeEuc)
    let u₂ : Euc (N + 1) := (Real.sin (t * θ₂))⁻¹ • (x₂.coeEuc - Real.cos (t * θ₂) • z.coeEuc)
    let v₂ : Euc (N + 1) :=
      (Real.sin ((1 - t) * θ₂))⁻¹ • (y₂.coeEuc - Real.cos ((1 - t) * θ₂) • z.coeEuc)
    have hunit_decomp : ∀ {p : RoundSphere N 0 1} {α : ℝ} (hsin : 0 < Real.sin α)
        (hd_pz : dist p z = α) (u : Euc (N + 1))
        (_ : u = (Real.sin α)⁻¹ • (p.coeEuc - Real.cos α • z.coeEuc)),
        ‖u‖ = 1 ∧ ⟪z.coeEuc, u⟫ = 0 ∧ p.coeEuc = Real.cos α • z.coeEuc + Real.sin α • u := by
      intro p α hsin hd_pz u hu_def
      subst hu_def
      have hp_norm : ‖p.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp p.toSphere.2
      have hinner_pz : ⟪p.coeEuc, z.coeEuc⟫ = Real.cos α := by
        rw [hinner_of_dist p z, hd_pz]
      have hsq : ‖p.coeEuc - Real.cos α • z.coeEuc‖ ^ 2 = Real.sin α ^ 2 := by
        rw [norm_sub_sq_real, hp_norm, norm_smul, Real.norm_eq_abs, hz_norm, mul_one, sq_abs,
          inner_smul_right, hinner_pz]
        linarith [Real.sin_sq_add_cos_sq α]
      have hn : ‖p.coeEuc - Real.cos α • z.coeEuc‖ = Real.sin α :=
        (sq_eq_sq₀ (norm_nonneg _) hsin.le).mp hsq
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin, hn, inv_mul_cancel₀ hsin.ne']
      · rw [inner_smul_right, inner_sub_right, real_inner_comm p.coeEuc z.coeEuc, hinner_pz,
          inner_smul_right, real_inner_self_eq_norm_sq, hz_norm]; ring
      · rw [smul_inv_smul₀ hsin.ne']; abel
    obtain ⟨hu₁_norm, hzu₁, hx₁_eq⟩ := hunit_decomp hsin_t hd_x₁z u₁ rfl
    obtain ⟨hu₂_norm, hzu₂, hx₂_eq⟩ := hunit_decomp hsin_t hd_x₂z u₂ rfl
    obtain ⟨hv₂_norm, hzv₂, hy₂_eq⟩ := hunit_decomp hsin_1mt (by rw [dist_comm, hd_zy₂]) v₂ rfl
    have hu_eq_neg : ∀ {p : RoundSphere N 0 1} {u v : Euc (N + 1)},
        ‖u‖ = 1 → ⟪z.coeEuc, u⟫ = 0 →
        ‖v‖ = 1 → ⟪z.coeEuc, v⟫ = 0 →
        p.coeEuc = Real.cos (t * θ₂) • z.coeEuc + Real.sin (t * θ₂) • u →
        y₂.coeEuc = Real.cos ((1 - t) * θ₂) • z.coeEuc + Real.sin ((1 - t) * θ₂) • v →
        dist p y₂ = θ₂ → u = -v := by
      intro p u v hu_n hzu hv_n hzv hp_eq hy₂_v hd_py₂
      have hin := hinner_of_dist p y₂
      have huz : ⟪u, z.coeEuc⟫ = 0 := by rw [real_inner_comm, hzu]
      rw [hd_py₂, hp_eq, hy₂_v] at hin
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hz_norm, hzv, huz, one_pow, mul_one, mul_zero,
        add_zero, zero_add] at hin
      have hcos_add : Real.cos θ₂ = Real.cos (t * θ₂) * Real.cos ((1 - t) * θ₂) -
          Real.sin (t * θ₂) * Real.sin ((1 - t) * θ₂) := by
        rw [← Real.cos_add, hsum_θ]
      have hprod_pos : 0 < Real.sin (t * θ₂) * Real.sin ((1 - t) * θ₂) := mul_pos hsin_t hsin_1mt
      have hinner_uv : ⟪u, v⟫ = -1 := by
        have h1 : (Real.sin (t * θ₂) * Real.sin ((1 - t) * θ₂)) * ⟪u, v⟫ =
            (Real.sin (t * θ₂) * Real.sin ((1 - t) * θ₂)) * (-1) := by linarith
        exact mul_left_cancel₀ hprod_pos.ne' h1
      have hsum_sq : ‖u + v‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hu_n, hv_n, hinner_uv]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_sq))
    have hu₁_v : u₁ = -v₂ := hu_eq_neg hu₁_norm hzu₁ hv₂_norm hzv₂ hx₁_eq hy₂_eq hd_x₁y₂_eq
    have hu₂_v : u₂ = -v₂ := hu_eq_neg hu₂_norm hzu₂ hv₂_norm hzv₂ hx₂_eq hy₂_eq hd_x₂y₂
    apply RoundSphere.ext; apply Subtype.ext
    change x₁.coeEuc = x₂.coeEuc
    rw [hx₁_eq, hx₂_eq, hu₁_v, hu₂_v]

end SphericalExpAndMcCannMap

/-! ### 4. Local `2`-Homogeneous Semi-Concavity on Open Convex Cones and Alexandrov Hessian -/

section LocalSemiConcavityAndAlexandrov

/-- Open convex cone `{z ∈ Euc (N + 1) | c₀ * ‖z‖ < ⟪z, e⟫}` around a unit direction `e`
(`0 < c₀ < 1`). -/
private def coneSet {N : ℕ} (e : Euc (N + 1)) (c₀ : ℝ) : Set (Euc (N + 1)) :=
  {z : Euc (N + 1) | c₀ * ‖z‖ < ⟪z, e⟫}

private theorem isOpen_coneSet {N : ℕ} (e : Euc (N + 1)) (c₀ : ℝ) :
    IsOpen (coneSet e c₀) :=
  isOpen_lt (continuous_const.mul continuous_norm) (continuous_id.inner continuous_const)

private theorem ne_zero_of_mem_coneSet {N : ℕ} {e : Euc (N + 1)} {c₀ : ℝ} (_hc₀ : 0 < c₀)
    {z : Euc (N + 1)} (hz : z ∈ coneSet e c₀) : z ≠ 0 := by
  rintro rfl
  simp [coneSet] at hz

private theorem smul_mem_coneSet {N : ℕ} {e : Euc (N + 1)} {c₀ r : ℝ} (hr : 0 < r)
    {z : Euc (N + 1)} (hz : z ∈ coneSet e c₀) : r • z ∈ coneSet e c₀ := by
  simp only [coneSet, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    real_inner_smul_left] at hz ⊢
  nlinarith

private theorem convex_coneSet {N : ℕ} (e : Euc (N + 1)) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Convex ℝ (coneSet e c₀) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [coneSet, mem_ofPred_eq] at hz₁ hz₂ ⊢
  have hnorm_le : ‖a • z₁ + b • z₂‖ ≤ a * ‖z₁‖ + b * ‖z₂‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb])
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_smul, zero_add, one_smul, zero_mul, one_mul] at hnorm_le ⊢
    exact (mul_le_mul_of_nonneg_left hnorm_le hc₀.le).trans_lt hz₂
  · calc c₀ * ‖a • z₁ + b • z₂‖ ≤ c₀ * (a * ‖z₁‖ + b * ‖z₂‖) :=
          mul_le_mul_of_nonneg_left hnorm_le hc₀.le
      _ = a * (c₀ * ‖z₁‖) + b * (c₀ * ‖z₂‖) := by ring
      _ < a * ⟪z₁, e⟫ + b * ⟪z₂, e⟫ :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁ ha_pos)
            (mul_le_mul_of_nonneg_left hz₂.le hb)

/-- Elementary `arctan` bounds on `[0, ∞)` for the half-angle distance representation. -/
private theorem div_one_add_sq_le_arctan_and_le_self {r : ℝ} (hr : 0 ≤ r) :
    r / (1 + r ^ 2) ≤ Real.arctan r ∧ Real.arctan r ≤ r := by
  have hd1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ Real.arctan x - x / (1 + x ^ 2))
      (2 * x ^ 2 / (1 + x ^ 2) ^ 2) x := fun x _ ↦ by
    have hden : 1 + x ^ 2 ≠ 0 := by positivity
    have hden_d : HasDerivAt (fun x ↦ 1 + x ^ 2) (2 * x) x :=
      (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hq := (hasDerivAt_id' x).div hden_d hden
    refine ((Real.hasDerivAt_arctan x).sub hq).congr_deriv ?_
    field_simp [hden]
    ring
  have hm1 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd1 x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd1 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hd1 x (interior_subset hx)).deriv]; positivity)
  have h1 := hm1 (le_rfl : (0 : ℝ) ∈ Ici 0) hr hr
  have hd2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ x - Real.arctan x)
      (x ^ 2 / (1 + x ^ 2)) x := fun x _ ↦ by
    have hden : 1 + x ^ 2 ≠ 0 := by positivity
    refine ((hasDerivAt_id' x).sub (Real.hasDerivAt_arctan x)).congr_deriv ?_
    field_simp [hden]
    ring
  have hm2 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd2 x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hd2 x (interior_subset hx)).deriv]; positivity)
  have h2 := hm2 (le_rfl : (0 : ℝ) ∈ Ici 0) hr hr
  simp only [Real.arctan_zero, zero_div, sub_zero] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Scalar profile `κ(r) = 4 * arctan r / (r * (1 + r ^ 2))` (`κ 0 = 4`) of `∇(2 arctan² ‖w‖)`. -/
private def kappaAtan (r : ℝ) : ℝ :=
  if r = 0 then 4 else 4 * Real.arctan r / (r * (1 + r ^ 2))

private theorem kappaAtan_bounds_and_lipschitz :
    (∀ r : ℝ, 0 ≤ r → 0 ≤ kappaAtan r ∧ kappaAtan r ≤ 4) ∧
      ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → |kappaAtan r₁ - kappaAtan r₂| ≤ 8 * |r₁ - r₂| := by
  let α_atn : ℝ → ℝ := fun r ↦ if r = 0 then 1 else Real.arctan r / r
  let β_atn : ℝ → ℝ := fun r ↦ 4 / (1 + r ^ 2)
  have hκ_eq : ∀ r, kappaAtan r = α_atn r * β_atn r := by
    intro r
    by_cases hr : r = 0
    · simp [kappaAtan, α_atn, β_atn, hr]
    · simp only [kappaAtan, α_atn, β_atn, hr, ↓reduceIte]
      have hd : 1 + r ^ 2 ≠ 0 := by positivity
      field_simp [hr, hd]
  have hα_bds : ∀ r, 0 ≤ r → (1 + r ^ 2)⁻¹ ≤ α_atn r ∧ α_atn r ≤ 1 := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hpos
    · simp [α_atn]
    · simp only [α_atn, hpos.ne', ↓reduceIte]
      obtain ⟨hl, hu⟩ := div_one_add_sq_le_arctan_and_le_self hpos.le
      refine ⟨?_, (div_le_one hpos).mpr hu⟩
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hpos]
      have h1 := (div_le_iff₀ (by positivity : 0 < 1 + r ^ 2)).mp hl
      linarith
  have hα_cont : ContinuousOn α_atn (Ici 0) := by
    intro r hr
    rcases (mem_Ici.mp hr).eq_or_lt with rfl | hpos
    · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
      refine ⟨min 1 (Real.sqrt ε), lt_min one_pos (Real.sqrt_pos.mpr hε), fun x hx hxd ↦ ?_⟩
      rw [Real.dist_eq, show α_atn 0 = 1 by simp [α_atn]]
      obtain ⟨hl, hu⟩ := hα_bds x hx
      have hx_nn : 0 ≤ x := hx
      rw [Real.dist_0_eq_abs, abs_of_nonneg hx_nn] at hxd
      have hx_sq : x ^ 2 < ε := by
        have hlt : x < Real.sqrt ε := hxd.trans_le (min_le_right _ _)
        nlinarith [Real.sq_sqrt hε.le, sq_nonneg x]
      have habs : |α_atn x - 1| = 1 - α_atn x := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu)]
      rw [habs]
      have h1 : 1 - (1 + x ^ 2)⁻¹ = x ^ 2 / (1 + x ^ 2) := by field_simp; ring
      have h2 : x ^ 2 / (1 + x ^ 2) ≤ x ^ 2 :=
        div_le_self (sq_nonneg x) (by linarith [sq_nonneg x])
      linarith
    · have hc : ContinuousAt (fun x ↦ Real.arctan x / x) r :=
        Real.continuous_arctan.continuousAt.div continuousAt_id hpos.ne'
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hpos] with x (hx : 0 < x)
      simp [α_atn, hx.ne']
  have hα_deriv : ∀ x > 0, HasDerivAt α_atn
      ((x / (1 + x ^ 2) - Real.arctan x) / x ^ 2) x := by
    intro x hx
    have hq := (Real.hasDerivAt_arctan x).div (hasDerivAt_id' x) hx.ne'
    refine (hq.congr_deriv ?_).congr_of_eventuallyEq ?_
    · have hd : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp [hd, hx.ne']
    · filter_upwards [Ioi_mem_nhds hx] with z (hz : 0 < z)
      simp [α_atn, hz.ne']
  have hα_lip : ∀ r₁ r₂, 0 ≤ r₁ → 0 ≤ r₂ → |α_atn r₁ - α_atn r₂| ≤ |r₁ - r₂| := by
    have hd_abs : ∀ x > 0, |(x / (1 + x ^ 2) - Real.arctan x) / x ^ 2| ≤ 1 := by
      intro x hx
      obtain ⟨hl, hu⟩ := div_one_add_sq_le_arctan_and_le_self hx.le
      rw [abs_div, abs_of_pos (sq_pos_of_pos hx), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl),
        div_le_one (sq_pos_of_pos hx)]
      have hdiff : x - x / (1 + x ^ 2) = x ^ 3 / (1 + x ^ 2) := by field_simp; ring
      have hle_x2 : x ^ 3 / (1 + x ^ 2) ≤ x ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        rcases le_or_gt x 1 with hx1 | hx1
        · have : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
          nlinarith [sq_nonneg x]
        · nlinarith [sq_nonneg (x - 1)]
      linarith
    have hm_plus := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuousOn_id.add hα_cont)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        exact ((hasDerivAt_id x).add (hα_deriv x hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [((hasDerivAt_id x).add (hα_deriv x hx)).deriv]
        linarith [(abs_le.mp (hd_abs x hx)).1])
    have hm_minus := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuousOn_id.sub hα_cont)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        exact ((hasDerivAt_id x).sub (hα_deriv x hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [((hasDerivAt_id x).sub (hα_deriv x hx)).deriv]
        linarith [(abs_le.mp (hd_abs x hx)).2])
    intro r₁ r₂ hr₁ hr₂
    rcases le_total r₁ r₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      have h1 := hm_plus hr₁ hr₂ hle
      have h2 := hm_minus hr₁ hr₂ hle
      dsimp only [Pi.add_apply, Pi.sub_apply, id_eq] at h1 h2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have h1 := hm_plus hr₂ hr₁ hle
      have h2 := hm_minus hr₂ hr₁ hle
      dsimp only [Pi.add_apply, Pi.sub_apply, id_eq] at h1 h2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hβ_lip : ∀ r₁ r₂, 0 ≤ r₁ → 0 ≤ r₂ → |β_atn r₁ - β_atn r₂| ≤ 4 * |r₁ - r₂| := by
    intro r₁ r₂ hr₁ hr₂
    dsimp only [β_atn]
    have hd1 : 0 < 1 + r₁ ^ 2 := by positivity
    have hd2 : 0 < 1 + r₂ ^ 2 := by positivity
    have hdiff : 4 / (1 + r₁ ^ 2) - 4 / (1 + r₂ ^ 2) =
        (r₂ - r₁) * (4 * (r₁ + r₂) / ((1 + r₁ ^ 2) * (1 + r₂ ^ 2))) := by
      field_simp [hd1.ne', hd2.ne']; ring
    rw [hdiff, abs_mul, abs_sub_comm]
    have hfac_le : |4 * (r₁ + r₂) / ((1 + r₁ ^ 2) * (1 + r₂ ^ 2))| ≤ 4 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (mul_pos hd1 hd2)]
      have hr₁_le : 2 * r₁ ≤ 1 + r₁ ^ 2 := by nlinarith [sq_nonneg (r₁ - 1)]
      have hr₂_le : 2 * r₂ ≤ 1 + r₂ ^ 2 := by nlinarith [sq_nonneg (r₂ - 1)]
      nlinarith [sq_nonneg r₁, sq_nonneg r₂]
    linarith [mul_le_mul_of_nonneg_left hfac_le (abs_nonneg (r₁ - r₂))]
  refine ⟨fun r hr ↦ ?_, fun r₁ r₂ hr₁ hr₂ ↦ ?_⟩
  · rw [hκ_eq]
    obtain ⟨hl, hu⟩ := hα_bds r hr
    have hβ_nn : 0 ≤ β_atn r := by dsimp only [β_atn]; positivity
    have hβ_le : β_atn r ≤ 4 := by
      dsimp only [β_atn]; exact div_le_self (by norm_num) (by linarith [sq_nonneg r])
    exact ⟨mul_nonneg (le_trans (by positivity) hl) hβ_nn,
      (mul_le_mul hu hβ_le hβ_nn zero_le_one).trans (by norm_num)⟩
  · rw [hκ_eq r₁, hκ_eq r₂]
    have hsplit : α_atn r₁ * β_atn r₁ - α_atn r₂ * β_atn r₂ =
        (α_atn r₁ - α_atn r₂) * β_atn r₁ + α_atn r₂ * (β_atn r₁ - β_atn r₂) := by ring
    rw [hsplit]
    obtain ⟨hl₂, hu₂⟩ := hα_bds r₂ hr₂
    have hα₂_abs : |α_atn r₂| ≤ 1 := by
      rw [abs_of_nonneg (le_trans (by positivity) hl₂)]; exact hu₂
    have hβ₁_abs : |β_atn r₁| ≤ 4 := by
      dsimp only [β_atn]
      rw [abs_of_nonneg (by positivity)]
      exact div_le_self (by norm_num) (by linarith [sq_nonneg r₁])
    calc |(α_atn r₁ - α_atn r₂) * β_atn r₁ + α_atn r₂ * (β_atn r₁ - β_atn r₂)|
        ≤ |(α_atn r₁ - α_atn r₂) * β_atn r₁| + |α_atn r₂ * (β_atn r₁ - β_atn r₂)| :=
          abs_add_le _ _
      _ = |α_atn r₁ - α_atn r₂| * |β_atn r₁| + |α_atn r₂| * |β_atn r₁ - β_atn r₂| := by
          rw [abs_mul, abs_mul]
      _ ≤ |r₁ - r₂| * 4 + 1 * (4 * |r₁ - r₂|) :=
          add_le_add (mul_le_mul (hα_lip r₁ r₂ hr₁ hr₂) hβ₁_abs (abs_nonneg _) (abs_nonneg _))
            (mul_le_mul hα₂_abs (hβ_lip r₁ r₂ hr₁ hr₂) (abs_nonneg _) zero_le_one)
      _ = 8 * |r₁ - r₂| := by ring

private theorem hasFDerivAt_two_arctan_norm_sq {N : ℕ} (w : Euc (N + 1)) :
    HasFDerivAt (fun v : Euc (N + 1) ↦ 2 * Real.arctan ‖v‖ ^ 2)
      (kappaAtan ‖w‖ • innerSL ℝ w) w := by
  by_cases hw : w = 0
  · subst hw
    simp only [map_zero, smul_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Euc (N + 1)) (half_pos hε)] with h hh
    rw [mem_ball_zero_iff] at hh
    simp only [zero_add, norm_zero, Real.arctan_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_apply, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    have hatn_le : |Real.arctan ‖h‖| ≤ ‖h‖ := by
      rw [abs_of_nonneg (Real.arctan_nonneg.mpr (norm_nonneg h))]
      exact (div_one_add_sq_le_arctan_and_le_self (norm_nonneg h)).2
    have hsq_le : Real.arctan ‖h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [← sq_abs (Real.arctan ‖h‖)]
      exact pow_le_pow_left₀ (abs_nonneg _) hatn_le 2
    have hh_mul : ‖h‖ ^ 2 ≤ (ε / 2) * ‖h‖ := by
      simpa only [sq] using mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    linarith
  · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hatn := (Real.hasDerivAt_arctan ‖w‖).comp_hasFDerivAt w (hasFDerivAt_norm_of_ne_zero hw)
    have hsq := (hatn.pow 2).const_mul 2
    refine hsq.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [kappaAtan, hwn_pos.ne', ↓reduceIte, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul, Function.comp_apply]
    have hd : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
    field_simp [hwn_pos.ne', hd]
    ring

/-- Half-angle formula on `RoundSphere N 0 1`: when `0 < 1 + ⟪u.coeEuc, y.coeEuc⟫`,
`dist u y ^ 2 / 2 = 2 * arctan ‖(1 + ⟪u, y⟫)⁻¹ • (u - ⟪u, y⟫ • y)‖ ^ 2`. -/
private theorem dist_sq_div_two_eq_two_arctan_sq {N : ℕ} {u y : RoundSphere N 0 1}
    (hden : 0 < 1 + ⟪u.coeEuc, y.coeEuc⟫) :
    dist u y ^ 2 / 2 =
      2 * Real.arctan
        ‖(1 + ⟪u.coeEuc, y.coeEuc⟫)⁻¹ • (u.coeEuc - ⟪u.coeEuc, y.coeEuc⟫ • y.coeEuc)‖ ^ 2 := by
  have hu_norm : ‖u.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp u.toSphere.2
  have hy_norm : ‖y.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp y.toSphere.2
  set θ := dist u y
  have hθ_nn : 0 ≤ θ := dist_nonneg
  have hθ_le_pi : θ ≤ Real.pi := dist_unitSphere_le_pi u y
  have hinner_cos : ⟪u.coeEuc, y.coeEuc⟫ = Real.cos θ := by
    have habs : |⟪u.coeEuc, y.coeEuc⟫| ≤ 1 := by
      simpa [hu_norm, hy_norm] using abs_real_inner_le_norm u.coeEuc y.coeEuc
    have hd := RoundSphere.dist_eq_mul_arccos (N := N) (c := 0) one_pos u y
    simp only [one_mul, sub_zero, inv_one, one_smul, RoundSphere.val] at hd
    change θ = Real.arccos ⟪u.coeEuc, y.coeEuc⟫ at hd
    rw [hd, Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]
  have hθ_lt_pi : θ < Real.pi := by
    refine lt_of_le_of_ne hθ_le_pi fun hpi ↦ ?_
    rw [hinner_cos, hpi, Real.cos_pi] at hden
    linarith
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn hθ_le_pi
  have hperp_norm : ‖u.coeEuc - ⟪u.coeEuc, y.coeEuc⟫ • y.coeEuc‖ = Real.sin θ := by
    have hsq : ‖u.coeEuc - ⟪u.coeEuc, y.coeEuc⟫ • y.coeEuc‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [norm_sub_sq_real, hu_norm, norm_smul, Real.norm_eq_abs, hy_norm, mul_one, sq_abs,
        inner_smul_right, hinner_cos]
      linarith [Real.sin_sq_add_cos_sq θ]
    exact (sq_eq_sq₀ (norm_nonneg _) hsin_nn).mp hsq
  have hhalf_lt : θ / 2 < Real.pi / 2 := by linarith
  have hhalf_gt : -(Real.pi / 2) < θ / 2 := by linarith [Real.pi_pos]
  have hcos_half : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨hhalf_gt, hhalf_lt⟩
  have htan_eq : (1 + Real.cos θ)⁻¹ * Real.sin θ = Real.tan (θ / 2) := by
    have htwo : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [htwo, Real.sin_two_mul, Real.cos_two_mul']
    have h1 : 1 + (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) = 2 * Real.cos (θ / 2) ^ 2 := by
      linear_combination -(Real.sin_sq_add_cos_sq (θ / 2))
    rw [h1, Real.tan_eq_sin_div_cos]
    field_simp [hcos_half.ne']
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hden, hperp_norm, hinner_cos, htan_eq,
    Real.arctan_tan hhalf_gt hhalf_lt]
  ring

/-- `1`-homogeneous Lipschitz extension lemma: if `H : Euc (N + 1) → Euc (N + 1)` satisfies
`H (r • u) = r • H u` (`0 < r`), `‖H u‖ ≤ B₀`, and `‖H u₁ - H u₂‖ ≤ L₀ * ‖u₁ - u₂‖` for unit
vectors in a cone `Ω`, then `‖H z₁ - H z₂‖ ≤ (B₀ + 2 * L₀) * ‖z₁ - z₂‖` on all of `Ω`. -/
private theorem lipschitz_of_one_homogeneous_on_unit {N : ℕ} {Ω : Set (Euc (N + 1))}
    (hΩ_ne : ∀ z ∈ Ω, z ≠ 0) (hΩ_smul : ∀ {r : ℝ}, 0 < r → ∀ {z : Euc (N + 1)}, z ∈ Ω → r • z ∈ Ω)
    {H : Euc (N + 1) → Euc (N + 1)} {B₀ L₀ : ℝ} (hB₀ : 0 ≤ B₀) (hL₀ : 0 ≤ L₀)
    (hhom : ∀ {r : ℝ}, 0 < r → ∀ {z : Euc (N + 1)}, z ∈ Ω → H (r • z) = r • H z)
    (hbd : ∀ {u : Euc (N + 1)}, u ∈ Ω → ‖u‖ = 1 → ‖H u‖ ≤ B₀)
    (hlip : ∀ {u₁ u₂ : Euc (N + 1)}, u₁ ∈ Ω → u₂ ∈ Ω → ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      ‖H u₁ - H u₂‖ ≤ L₀ * ‖u₁ - u₂‖)
    {z₁ z₂ : Euc (N + 1)} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) :
    ‖H z₁ - H z₂‖ ≤ (B₀ + 2 * L₀) * ‖z₁ - z₂‖ := by
  have hr₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr (hΩ_ne z₁ hz₁)
  have hr₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr (hΩ_ne z₂ hz₂)
  let u₁ : Euc (N + 1) := ‖z₁‖⁻¹ • z₁
  let u₂ : Euc (N + 1) := ‖z₂‖⁻¹ • z₂
  have hu₁_Ω : u₁ ∈ Ω := hΩ_smul (inv_pos.mpr hr₁) hz₁
  have hu₂_Ω : u₂ ∈ Ω := hΩ_smul (inv_pos.mpr hr₂) hz₂
  have hu₁_1 : ‖u₁‖ = 1 := by
    dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₁,
      inv_mul_cancel₀ hr₁.ne']
  have hu₂_1 : ‖u₂‖ = 1 := by
    dsimp only [u₂]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₂,
      inv_mul_cancel₀ hr₂.ne']
  have hz₁_eq : z₁ = ‖z₁‖ • u₁ := by dsimp only [u₁]; rw [smul_inv_smul₀ hr₁.ne']
  have hz₂_eq : z₂ = ‖z₂‖ • u₂ := by dsimp only [u₂]; rw [smul_inv_smul₀ hr₂.ne']
  have hHz₁ : H z₁ = ‖z₁‖ • H u₁ := by conv_lhs => rw [hz₁_eq]; exact hhom hr₁ hu₁_Ω
  have hHz₂ : H z₂ = ‖z₂‖ • H u₂ := by conv_lhs => rw [hz₂_eq]; exact hhom hr₂ hu₂_Ω
  have hsplit : ‖z₁‖ • H u₁ - ‖z₂‖ • H u₂ =
      (‖z₁‖ - ‖z₂‖) • H u₁ + ‖z₂‖ • (H u₁ - H u₂) := by module
  have hr₂_diff : ‖z₂‖ * ‖u₁ - u₂‖ ≤ 2 * ‖z₁ - z₂‖ := by
    have hvec : ‖z₂‖ • (u₁ - u₂) = (‖z₂‖ - ‖z₁‖) • u₁ + (z₁ - z₂) := by
      rw [smul_sub, sub_smul, ← hz₁_eq, ← hz₂_eq]; abel
    calc ‖z₂‖ * ‖u₁ - u₂‖ = ‖‖z₂‖ • (u₁ - u₂)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₂]
      _ = ‖(‖z₂‖ - ‖z₁‖) • u₁ + (z₁ - z₂)‖ := by rw [hvec]
      _ ≤ ‖(‖z₂‖ - ‖z₁‖) • u₁‖ + ‖z₁ - z₂‖ := norm_add_le _ _
      _ = |‖z₁‖ - ‖z₂‖| + ‖z₁ - z₂‖ := by
          rw [norm_smul, Real.norm_eq_abs, hu₁_1, mul_one, abs_sub_comm]
      _ ≤ ‖z₁ - z₂‖ + ‖z₁ - z₂‖ := add_le_add (abs_norm_sub_norm_le z₁ z₂) le_rfl
      _ = 2 * ‖z₁ - z₂‖ := by ring
  have _ := hB₀
  calc ‖H z₁ - H z₂‖ = ‖(‖z₁‖ - ‖z₂‖) • H u₁ + ‖z₂‖ • (H u₁ - H u₂)‖ := by
        rw [hHz₁, hHz₂, hsplit]
    _ ≤ ‖(‖z₁‖ - ‖z₂‖) • H u₁‖ + ‖‖z₂‖ • (H u₁ - H u₂)‖ := norm_add_le _ _
    _ = |‖z₁‖ - ‖z₂‖| * ‖H u₁‖ + ‖z₂‖ * ‖H u₁ - H u₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₂]
    _ ≤ ‖z₁ - z₂‖ * B₀ + ‖z₂‖ * (L₀ * ‖u₁ - u₂‖) :=
        add_le_add
          (mul_le_mul (abs_norm_sub_norm_le z₁ z₂) (hbd hu₁_Ω hu₁_1) (norm_nonneg _)
            (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hlip hu₁_Ω hu₂_Ω hu₁_1 hu₂_1) hr₂.le)
    _ = B₀ * ‖z₁ - z₂‖ + L₀ * (‖z₂‖ * ‖u₁ - u₂‖) := by ring
    _ ≤ B₀ * ‖z₁ - z₂‖ + L₀ * (2 * ‖z₁ - z₂‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hr₂_diff hL₀)
    _ = (B₀ + 2 * L₀) * ‖z₁ - z₂‖ := by ring

private theorem norm_sub_inner_smul_le {N : ℕ} {u : Euc (N + 1)} (hu : ‖u‖ = 1)
    (v : Euc (N + 1)) : ‖v - ⟪u, v⟫ • u‖ ≤ ‖v‖ := by
  have hsq : ‖v - ⟪u, v⟫ • u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
      inner_smul_right, real_inner_comm u v]
    nlinarith [sq_nonneg ⟪u, v⟫]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def coneUFn {N : ℕ} (z : Euc (N + 1)) : Euc (N + 1) := ‖z‖⁻¹ • z

private def coneDFn {N : ℕ} (y : RoundSphere N 0 1) (z : Euc (N + 1)) : ℝ :=
  1 + ⟪coneUFn z, y.coeEuc⟫

private def conePFn {N : ℕ} (y : RoundSphere N 0 1) (z : Euc (N + 1)) : Euc (N + 1) :=
  coneUFn z - ⟪coneUFn z, y.coeEuc⟫ • y.coeEuc

private def coneTauFn {N : ℕ} (y : RoundSphere N 0 1) (z : Euc (N + 1)) : Euc (N + 1) :=
  (coneDFn y z)⁻¹ • conePFn y z

private def coneHFn {N : ℕ} (y : RoundSphere N 0 1) (ψ_y : ℝ) (z : Euc (N + 1)) : ℝ :=
  ‖z‖ ^ 2 * (2 * Real.arctan ‖coneTauFn y z‖ ^ 2 - ψ_y)

private def coneDUOp {N : ℕ} (z : Euc (N + 1)) : Euc (N + 1) →L[ℝ] Euc (N + 1) :=
  ‖z‖⁻¹ • (ContinuousLinearMap.id ℝ (Euc (N + 1)) -
    (innerSL ℝ (coneUFn z)).smulRight (coneUFn z))

private def coneDPOp {N : ℕ} (y : RoundSphere N 0 1) (z : Euc (N + 1)) :
    Euc (N + 1) →L[ℝ] Euc (N + 1) :=
  (ContinuousLinearMap.id ℝ (Euc (N + 1)) -
    (innerSL ℝ y.coeEuc).smulRight y.coeEuc).comp (coneDUOp z)

private def coneDTauOp {N : ℕ} (y : RoundSphere N 0 1) (z : Euc (N + 1)) :
    Euc (N + 1) →L[ℝ] Euc (N + 1) :=
  (coneDFn y z)⁻¹ • coneDPOp y z -
    ((coneDFn y z) ^ 2)⁻¹ • (((innerSL ℝ y.coeEuc).comp (coneDUOp z)).smulRight (conePFn y z))

private def coneDPsiVec {N : ℕ} (w : Euc (N + 1)) : Euc (N + 1) :=
  kappaAtan ‖w‖ • w

private def coneDhOp {N : ℕ} (y : RoundSphere N 0 1) (ψ_y : ℝ) (z : Euc (N + 1)) :
    Euc (N + 1) →L[ℝ] ℝ :=
  (2 * (2 * Real.arctan ‖coneTauFn y z‖ ^ 2 - ψ_y)) • innerSL ℝ z +
    (‖z‖ ^ 2) • ((innerSL ℝ (coneDPsiVec (coneTauFn y z))).comp (coneDTauOp y z))

private def coneHVec {N : ℕ} (y : RoundSphere N 0 1) (ψ_y : ℝ) (z : Euc (N + 1)) : Euc (N + 1) :=
  (InnerProductSpace.toDual ℝ (Euc (N + 1))).symm (coneDhOp y ψ_y z)

private theorem cone_cost_hasFDerivAt_and_hom {N : ℕ} {e : Euc (N + 1)} {c₀ δ₀ : ℝ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀) (y : RoundSphere N 0 1) (ψ_y : ℝ)
    (hden_cone : ∀ z ∈ coneSet e c₀, δ₀ ≤ 1 + ⟪(radProj z).coeEuc, y.coeEuc⟫) :
    (∀ z ∈ coneSet e c₀, HasFDerivAt (coneHFn y ψ_y) (coneDhOp y ψ_y z) z) ∧
    (∀ {r : ℝ}, 0 < r → ∀ {z : Euc (N + 1)}, z ∈ coneSet e c₀ →
      coneHVec y ψ_y (r • z) = r • coneHVec y ψ_y z) := by
  constructor
  · intro z hz
    have hzne : z ≠ 0 := ne_zero_of_mem_coneSet hc₀ hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have hd_pos : 0 < coneDFn y z := by
      have hd_ge := hden_cone z hz
      rw [coeEuc_radProj_of_ne_zero hzne] at hd_ge
      exact lt_of_lt_of_le hδ₀ hd_ge
    have hdu : HasFDerivAt coneUFn (coneDUOp z) z := by
      have h1 := hasFDerivAt_normInvSmul hzne
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      have hu1 : ‖coneUFn z‖ = 1 := by
        dsimp only [coneUFn]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hz_pos,
          inv_mul_cancel₀ hz_pos.ne']
      simp only [coneDUOp, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        Submodule.coe_subtypeL, Submodule.subtype_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      change ‖z‖⁻¹ • (unitTanProj (coneUFn z) v : Euc (N + 1)) = _
      rw [coe_unitTanProj_of_norm_one hu1]
    have hin : HasFDerivAt (fun w ↦ ⟪coneUFn w, y.coeEuc⟫)
        ((innerSL ℝ y.coeEuc).comp (coneDUOp z)) z := by
      have h1 : HasFDerivAt (fun v : Euc (N + 1) ↦ ⟪y.coeEuc, v⟫) (innerSL ℝ y.coeEuc)
          (coneUFn z) := (innerSL ℝ y.coeEuc).hasFDerivAt
      refine (h1.comp z hdu).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      dsimp only [Function.comp_apply]
      exact real_inner_comm y.coeEuc (coneUFn w)
    have hdp : HasFDerivAt (conePFn y) (coneDPOp y z) z := by
      refine ((hdu.sub (hin.smul_const y.coeEuc)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp [coneDPOp]
    have hdd : HasFDerivAt (coneDFn y) ((innerSL ℝ y.coeEuc).comp (coneDUOp z)) z :=
      (((hasFDerivAt_const (1 : ℝ) z).add hin).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (zero_add _)
    have hdτ : HasFDerivAt (coneTauFn y) (coneDTauOp y z) z := by
      have hinv := (hasDerivAt_inv hd_pos.ne').comp_hasFDerivAt z hdd
      refine ((hinv.smul hdp).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp only [coneDTauOp, Function.comp_apply, neg_apply, sub_apply, add_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, smul_smul, neg_smul]
      abel
    have hΨ_comp : HasFDerivAt (fun w ↦ 2 * Real.arctan ‖coneTauFn y w‖ ^ 2 - ψ_y)
        ((innerSL ℝ (coneDPsiVec (coneTauFn y z))).comp (coneDTauOp y z)) z := by
      have h1 := (hasFDerivAt_two_arctan_norm_sq (coneTauFn y z)).comp z hdτ
      have h2 := (h1.sub_const ψ_y).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      refine h2.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp [coneDPsiVec]
    have hnsq := hasFDerivAt_norm_sq_real z
    refine ((hnsq.mul hΨ_comp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [coneDhOp, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  · intro r hr z hz
    have hzne : z ≠ 0 := ne_zero_of_mem_coneSet hc₀ hz
    apply ext_inner_right ℝ; intro v
    rw [real_inner_smul_left]
    simp only [coneHVec, InnerProductSpace.toDual_symm_apply]
    have hu_r : coneUFn (r • z) = coneUFn z := by
      dsimp only [coneUFn]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv, mul_smul, smul_comm r⁻¹ ‖z‖⁻¹,
        inv_smul_smul₀ hr.ne']
    have hd_r : coneDFn y (r • z) = coneDFn y z := by simp [coneDFn, hu_r]
    have hp_r : conePFn y (r • z) = conePFn y z := by simp [conePFn, hu_r]
    have hτ_r : coneTauFn y (r • z) = coneTauFn y z := by simp [coneTauFn, hd_r, hp_r]
    have hdu_r : coneDUOp (r • z) = r⁻¹ • coneDUOp z := by
      apply ContinuousLinearMap.ext; intro w
      simp [coneDUOp, hu_r, norm_smul, abs_of_pos hr, smul_smul, mul_comm]
    have hdp_r : coneDPOp y (r • z) = r⁻¹ • coneDPOp y z := by
      apply ContinuousLinearMap.ext; intro w; simp [coneDPOp, hdu_r, smul_sub]
    have hdτ_r : coneDTauOp y (r • z) = r⁻¹ • coneDTauOp y z := by
      apply ContinuousLinearMap.ext; intro w
      simp only [coneDTauOp, hd_r, hp_r, hdp_r, hdu_r, sub_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        inner_smul_right]
      module
    have _ := hzne
    simp only [coneDhOp, hτ_r, hdτ_r, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, map_smul, smul_eq_mul]
    field_simp [hr.ne']

private theorem cone_tau_unit_ests_and_lip {N : ℕ} {e : Euc (N + 1)} {c₀ δ₀ M_ψ : ℝ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀) {y : RoundSphere N 0 1} {ψ_y : ℝ} (hψ_le : |ψ_y| ≤ M_ψ)
    (hden_cone : ∀ z ∈ coneSet e c₀, δ₀ ≤ 1 + ⟪(radProj z).coeEuc, y.coeEuc⟫) :
    let M_τ : ℝ := 2 / δ₀
    let B_dτ : ℝ := 2 / δ₀ + 4 / δ₀ ^ 2
    let L_τ : ℝ := 2 / δ₀ + 4 / δ₀ ^ 2
    let L_dτ : ℝ := 14 / δ₀ + 36 / δ₀ ^ 2 + 24 / δ₀ ^ 3
    let B_dΨ : ℝ := 4 * M_τ
    let L_dΨ : ℝ := 8 * M_τ + 4
    (∀ {u : Euc (N + 1)}, u ∈ coneSet e c₀ → ‖u‖ = 1 →
      coneDFn y u ≥ δ₀ ∧ ‖conePFn y u‖ ≤ 2 ∧ ‖coneTauFn y u‖ ≤ M_τ ∧
        ‖coneDUOp u‖ ≤ 1 ∧ ‖coneDPOp y u‖ ≤ 1 ∧ ‖coneDTauOp y u‖ ≤ B_dτ ∧
        ‖coneDPsiVec (coneTauFn y u)‖ ≤ B_dΨ ∧
        |2 * Real.arctan ‖coneTauFn y u‖ ^ 2 - ψ_y| ≤ Real.pi ^ 2 / 2 + M_ψ) ∧
    (∀ {u₁ u₂ : Euc (N + 1)}, u₁ ∈ coneSet e c₀ → u₂ ∈ coneSet e c₀ → ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      ‖coneTauFn y u₁ - coneTauFn y u₂‖ ≤ L_τ * ‖u₁ - u₂‖ ∧
      ‖coneDTauOp y u₁ - coneDTauOp y u₂‖ ≤ L_dτ * ‖u₁ - u₂‖ ∧
      ‖coneDPsiVec (coneTauFn y u₁) - coneDPsiVec (coneTauFn y u₂)‖ ≤
        (L_dΨ * L_τ) * ‖u₁ - u₂‖) := by
  intro M_τ B_dτ L_τ L_dτ B_dΨ L_dΨ
  have hy_norm : ‖y.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp y.toSphere.2
  obtain ⟨hκ_bds, hκ_lip⟩ := kappaAtan_bounds_and_lipschitz
  have hunit_ests : ∀ {u : Euc (N + 1)}, u ∈ coneSet e c₀ → ‖u‖ = 1 →
      coneDFn y u ≥ δ₀ ∧ ‖conePFn y u‖ ≤ 2 ∧ ‖coneTauFn y u‖ ≤ M_τ ∧
        ‖coneDUOp u‖ ≤ 1 ∧ ‖coneDPOp y u‖ ≤ 1 ∧ ‖coneDTauOp y u‖ ≤ B_dτ ∧
        ‖coneDPsiVec (coneTauFn y u)‖ ≤ B_dΨ ∧
        |2 * Real.arctan ‖coneTauFn y u‖ ^ 2 - ψ_y| ≤ Real.pi ^ 2 / 2 + M_ψ := by
    intro u huΩ hu1
    have hu_ne : u ≠ 0 := ne_zero_of_mem_coneSet hc₀ huΩ
    have hu_eq : coneUFn u = u := by dsimp only [coneUFn]; rw [hu1, inv_one, one_smul]
    have hd_ge : δ₀ ≤ coneDFn y u := by
      have h1 := hden_cone u huΩ
      rwa [coeEuc_radProj_of_ne_zero hu_ne] at h1
    have hd_pos : 0 < coneDFn y u := lt_of_lt_of_le hδ₀ hd_ge
    have hp_le : ‖conePFn y u‖ ≤ 2 := by
      dsimp only [conePFn]; rw [hu_eq]
      calc ‖u - ⟪u, y.coeEuc⟫ • y.coeEuc‖ ≤ ‖u‖ + ‖⟪u, y.coeEuc⟫ • y.coeEuc‖ := norm_sub_le _ _
        _ = 1 + |⟪u, y.coeEuc⟫| := by rw [hu1, norm_smul, Real.norm_eq_abs, hy_norm, mul_one]
        _ ≤ 1 + 1 := add_le_add le_rfl
            (by simpa [hu1, hy_norm] using abs_real_inner_le_norm u y.coeEuc)
        _ = 2 := by norm_num
    have hτ_le : ‖coneTauFn y u‖ ≤ M_τ := by
      dsimp only [coneTauFn, M_τ]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, inv_mul_eq_div]
      exact div_le_div₀ zero_le_two hp_le hδ₀ hd_ge
    have hdu_le : ‖coneDUOp u‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      dsimp only [coneDUOp]
      rw [hu1, inv_one, one_smul, one_mul]
      simp only [sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hu_eq]
      exact norm_sub_inner_smul_le hu1 v
    have hdp_le : ‖coneDPOp y u‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      dsimp only [coneDPOp]
      simp only [ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      exact (norm_sub_inner_smul_le hy_norm (coneDUOp u v)).trans
        (((coneDUOp u).le_opNorm v).trans
          (by simpa using mul_le_mul_of_nonneg_right hdu_le (norm_nonneg v)))
    have hdτ_le : ‖coneDTauOp y u‖ ≤ B_dτ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      dsimp only [coneDTauOp, B_dτ]
      simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      have ht1 : ‖(coneDFn y u)⁻¹ • coneDPOp y u v‖ ≤ (2 / δ₀) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos]
        have h1 : (coneDFn y u)⁻¹ ≤ 1 / δ₀ :=
          one_div (coneDFn y u) ▸ one_div_le_one_div_of_le hδ₀ hd_ge
        have h2 : ‖coneDPOp y u v‖ ≤ ‖v‖ := ((coneDPOp y u).le_opNorm v).trans
          (by simpa using mul_le_mul_of_nonneg_right hdp_le (norm_nonneg v))
        calc (coneDFn y u)⁻¹ * ‖coneDPOp y u v‖ ≤ (1 / δ₀) * ‖v‖ :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ ≤ (2 / δ₀) * ‖v‖ := by gcongr; norm_num
      have ht2 : ‖((coneDFn y u) ^ 2)⁻¹ • ⟪y.coeEuc, coneDUOp u v⟫ • conePFn y u‖ ≤
          (4 / δ₀ ^ 2) * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
          abs_of_pos (sq_pos_of_pos hd_pos)]
        have h1 : ((coneDFn y u) ^ 2)⁻¹ ≤ 1 / δ₀ ^ 2 :=
          one_div ((coneDFn y u) ^ 2) ▸ one_div_le_one_div_of_le (sq_pos_of_pos hδ₀)
            (pow_le_pow_left₀ hδ₀.le hd_ge 2)
        have h2 : |⟪y.coeEuc, coneDUOp u v⟫| ≤ ‖v‖ :=
          (abs_real_inner_le_norm _ _).trans <| by
            rw [hy_norm, one_mul]
            exact ((coneDUOp u).le_opNorm v).trans
              (by simpa using mul_le_mul_of_nonneg_right hdu_le (norm_nonneg v))
        calc ((coneDFn y u) ^ 2)⁻¹ * (|⟪y.coeEuc, coneDUOp u v⟫| * ‖conePFn y u‖)
            ≤ (1 / δ₀ ^ 2) * (‖v‖ * 2) :=
              mul_le_mul h1 (mul_le_mul h2 hp_le (norm_nonneg _) (norm_nonneg v))
                (by positivity) (by positivity)
          _ ≤ (4 / δ₀ ^ 2) * ‖v‖ := by
              have : (1 / δ₀ ^ 2) * (‖v‖ * 2) = (2 / δ₀ ^ 2) * ‖v‖ := by ring
              rw [this]; gcongr; norm_num
      calc ‖(coneDFn y u)⁻¹ • coneDPOp y u v -
            ((coneDFn y u) ^ 2)⁻¹ • ⟪y.coeEuc, coneDUOp u v⟫ • conePFn y u‖
          ≤ ‖(coneDFn y u)⁻¹ • coneDPOp y u v‖ +
              ‖((coneDFn y u) ^ 2)⁻¹ • ⟪y.coeEuc, coneDUOp u v⟫ • conePFn y u‖ := norm_sub_le _ _
        _ ≤ (2 / δ₀) * ‖v‖ + (4 / δ₀ ^ 2) * ‖v‖ := add_le_add ht1 ht2
        _ = (2 / δ₀ + 4 / δ₀ ^ 2) * ‖v‖ := by ring
    have hdΨ_le : ‖coneDPsiVec (coneTauFn y u)‖ ≤ B_dΨ := by
      dsimp only [coneDPsiVec, B_dΨ]
      obtain ⟨hκ0, hκ4⟩ := hκ_bds ‖coneTauFn y u‖ (norm_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ0]
      exact mul_le_mul hκ4 hτ_le (norm_nonneg _) (by norm_num)
    have hval_le : |2 * Real.arctan ‖coneTauFn y u‖ ^ 2 - ψ_y| ≤ Real.pi ^ 2 / 2 + M_ψ := by
      have hatn_pi : |Real.arctan ‖coneTauFn y u‖| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have hsq : Real.arctan ‖coneTauFn y u‖ ^ 2 ≤ (Real.pi / 2) ^ 2 := by
        rw [← sq_abs (Real.arctan ‖coneTauFn y u‖)]
        exact pow_le_pow_left₀ (abs_nonneg _) hatn_pi 2
      calc |2 * Real.arctan ‖coneTauFn y u‖ ^ 2 - ψ_y|
          ≤ |2 * Real.arctan ‖coneTauFn y u‖ ^ 2| + |ψ_y| := abs_sub _ _
        _ ≤ 2 * (Real.pi / 2) ^ 2 + M_ψ := by
            rw [abs_of_nonneg (by positivity)]
            exact add_le_add (mul_le_mul_of_nonneg_left hsq zero_le_two) hψ_le
        _ = Real.pi ^ 2 / 2 + M_ψ := by ring
    exact ⟨hd_ge, hp_le, hτ_le, hdu_le, hdp_le, hdτ_le, hdΨ_le, hval_le⟩
  refine ⟨hunit_ests, fun {u₁ u₂} hu₁Ω hu₂Ω hu₁1 hu₂1 ↦ ?_⟩
  obtain ⟨hd₁, hp₁, hτ₁, hdu₁, hdp₁, _, _, _⟩ := hunit_ests hu₁Ω hu₁1
  obtain ⟨hd₂, _, _, hdu₂, _, _, _, _⟩ := hunit_ests hu₂Ω hu₂1
  have hu₁_eq : coneUFn u₁ = u₁ := by dsimp only [coneUFn]; rw [hu₁1, inv_one, one_smul]
  have hu₂_eq : coneUFn u₂ = u₂ := by dsimp only [coneUFn]; rw [hu₂1, inv_one, one_smul]
  have hd₁_pos : 0 < coneDFn y u₁ := lt_of_lt_of_le hδ₀ hd₁
  have hd₂_pos : 0 < coneDFn y u₂ := lt_of_lt_of_le hδ₀ hd₂
  have hd_lip : |coneDFn y u₁ - coneDFn y u₂| ≤ ‖u₁ - u₂‖ := by
    dsimp only [coneDFn]; rw [hu₁_eq, hu₂_eq]
    have : 1 + ⟪u₁, y.coeEuc⟫ - (1 + ⟪u₂, y.coeEuc⟫) = ⟪u₁ - u₂, y.coeEuc⟫ := by
      rw [inner_sub_left]; ring
    rw [this]
    simpa [hy_norm] using abs_real_inner_le_norm (u₁ - u₂) y.coeEuc
  have hinv_lip : |(coneDFn y u₁)⁻¹ - (coneDFn y u₂)⁻¹| ≤ (1 / δ₀ ^ 2) * ‖u₁ - u₂‖ := by
    have heq : (coneDFn y u₁)⁻¹ - (coneDFn y u₂)⁻¹ =
        (coneDFn y u₂ - coneDFn y u₁) / (coneDFn y u₁ * coneDFn y u₂) := by
      field_simp [hd₁_pos.ne', hd₂_pos.ne']
    rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hd₁_pos hd₂_pos)]
    calc |coneDFn y u₁ - coneDFn y u₂| / (coneDFn y u₁ * coneDFn y u₂)
        ≤ ‖u₁ - u₂‖ / δ₀ ^ 2 :=
          div_le_div₀ (norm_nonneg _) hd_lip (sq_pos_of_pos hδ₀)
            (by nlinarith [mul_le_mul hd₁ hd₂ hδ₀.le hd₁_pos.le])
      _ = (1 / δ₀ ^ 2) * ‖u₁ - u₂‖ := by ring
  have hp_lip : ‖conePFn y u₁ - conePFn y u₂‖ ≤ 2 * ‖u₁ - u₂‖ := by
    dsimp only [conePFn]; rw [hu₁_eq, hu₂_eq]
    have hsub : u₁ - ⟪u₁, y.coeEuc⟫ • y.coeEuc - (u₂ - ⟪u₂, y.coeEuc⟫ • y.coeEuc) =
        (u₁ - u₂) - ⟪u₁ - u₂, y.coeEuc⟫ • y.coeEuc := by rw [inner_sub_left, sub_smul]; abel
    rw [hsub]
    calc ‖(u₁ - u₂) - ⟪u₁ - u₂, y.coeEuc⟫ • y.coeEuc‖
        ≤ ‖u₁ - u₂‖ + ‖⟪u₁ - u₂, y.coeEuc⟫ • y.coeEuc‖ := norm_sub_le _ _
      _ ≤ ‖u₁ - u₂‖ + ‖u₁ - u₂‖ := add_le_add le_rfl (by
          rw [norm_smul, Real.norm_eq_abs, hy_norm, mul_one]
          simpa [hy_norm] using abs_real_inner_le_norm (u₁ - u₂) y.coeEuc)
      _ = 2 * ‖u₁ - u₂‖ := by ring
  have hτ_lip : ‖coneTauFn y u₁ - coneTauFn y u₂‖ ≤ L_τ * ‖u₁ - u₂‖ := by
    dsimp only [coneTauFn, L_τ]
    have hsp : (coneDFn y u₁)⁻¹ • conePFn y u₁ - (coneDFn y u₂)⁻¹ • conePFn y u₂ =
        ((coneDFn y u₁)⁻¹ - (coneDFn y u₂)⁻¹) • conePFn y u₁ +
          (coneDFn y u₂)⁻¹ • (conePFn y u₁ - conePFn y u₂) := by module
    rw [hsp]
    have hinv₂_le : (coneDFn y u₂)⁻¹ ≤ 1 / δ₀ :=
      one_div (coneDFn y u₂) ▸ one_div_le_one_div_of_le hδ₀ hd₂
    calc ‖((coneDFn y u₁)⁻¹ - (coneDFn y u₂)⁻¹) • conePFn y u₁ +
          (coneDFn y u₂)⁻¹ • (conePFn y u₁ - conePFn y u₂)‖
        ≤ |(coneDFn y u₁)⁻¹ - (coneDFn y u₂)⁻¹| * ‖conePFn y u₁‖ +
            (coneDFn y u₂)⁻¹ * ‖conePFn y u₁ - conePFn y u₂‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hd₂_pos)]
      _ ≤ ((1 / δ₀ ^ 2) * ‖u₁ - u₂‖) * 2 + (1 / δ₀) * (2 * ‖u₁ - u₂‖) :=
          add_le_add (mul_le_mul hinv_lip hp₁ (norm_nonneg _) (by positivity))
            (mul_le_mul hinv₂_le hp_lip (norm_nonneg _) (by positivity))
      _ ≤ (2 / δ₀ + 4 / δ₀ ^ 2) * ‖u₁ - u₂‖ := by
          have : ((1 / δ₀ ^ 2) * ‖u₁ - u₂‖) * 2 + (1 / δ₀) * (2 * ‖u₁ - u₂‖) =
              (2 / δ₀ + 2 / δ₀ ^ 2) * ‖u₁ - u₂‖ := by ring
          rw [this]; gcongr; norm_num
  have hdu_lip : ‖coneDUOp u₁ - coneDUOp u₂‖ ≤ 2 * ‖u₁ - u₂‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    dsimp only [coneDUOp]
    rw [hu₁1, hu₂1, inv_one, one_smul, one_smul, hu₁_eq, hu₂_eq]
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    have hsub : v - ⟪u₁, v⟫ • u₁ - (v - ⟪u₂, v⟫ • u₂) =
        ⟪u₂ - u₁, v⟫ • u₂ + ⟪u₁, v⟫ • (u₂ - u₁) := by
      rw [inner_sub_left, sub_smul, smul_sub]; abel
    rw [hsub]
    calc ‖⟪u₂ - u₁, v⟫ • u₂ + ⟪u₁, v⟫ • (u₂ - u₁)‖
        ≤ |⟪u₂ - u₁, v⟫| * ‖u₂‖ + |⟪u₁, v⟫| * ‖u₂ - u₁‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (‖u₂ - u₁‖ * ‖v‖) * 1 + (1 * ‖v‖) * ‖u₂ - u₁‖ :=
          add_le_add (mul_le_mul (abs_real_inner_le_norm _ _) (le_of_eq hu₂1) (norm_nonneg _)
              (by positivity))
            (mul_le_mul (hu₁1 ▸ abs_real_inner_le_norm u₁ v)
              le_rfl (norm_nonneg _) (by positivity))
      _ = 2 * ‖u₁ - u₂‖ * ‖v‖ := by rw [norm_sub_rev u₂ u₁]; ring
  have hdp_lip : ‖coneDPOp y u₁ - coneDPOp y u₂‖ ≤ 2 * ‖u₁ - u₂‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    dsimp only [coneDPOp]
    rw [← ContinuousLinearMap.comp_sub]
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    exact (norm_sub_inner_smul_le hy_norm ((coneDUOp u₁ - coneDUOp u₂) v)).trans
      (((coneDUOp u₁ - coneDUOp u₂).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hdu_lip (norm_nonneg v)))
  have hinv_sq_lip : |((coneDFn y u₁) ^ 2)⁻¹ - ((coneDFn y u₂) ^ 2)⁻¹| ≤
      (4 / δ₀ ^ 3) * ‖u₁ - u₂‖ := by
    have heq : ((coneDFn y u₁) ^ 2)⁻¹ - ((coneDFn y u₂) ^ 2)⁻¹ =
        ((coneDFn y u₁)⁻¹ - (coneDFn y u₂)⁻¹) * ((coneDFn y u₁)⁻¹ + (coneDFn y u₂)⁻¹) := by ring
    rw [heq, abs_mul]
    have hsum_inv : |(coneDFn y u₁)⁻¹ + (coneDFn y u₂)⁻¹| ≤ 2 / δ₀ := by
      rw [abs_of_pos (add_pos (inv_pos.mpr hd₁_pos) (inv_pos.mpr hd₂_pos))]
      have h1 : (coneDFn y u₁)⁻¹ ≤ 1 / δ₀ :=
        one_div (coneDFn y u₁) ▸ one_div_le_one_div_of_le hδ₀ hd₁
      have h2 : (coneDFn y u₂)⁻¹ ≤ 1 / δ₀ :=
        one_div (coneDFn y u₂) ▸ one_div_le_one_div_of_le hδ₀ hd₂
      exact (add_le_add h1 h2).trans_eq (by ring)
    calc |(coneDFn y u₁)⁻¹ - (coneDFn y u₂)⁻¹| * |(coneDFn y u₁)⁻¹ + (coneDFn y u₂)⁻¹|
        ≤ ((1 / δ₀ ^ 2) * ‖u₁ - u₂‖) * (2 / δ₀) :=
          mul_le_mul hinv_lip hsum_inv (abs_nonneg _) (by positivity)
      _ ≤ (4 / δ₀ ^ 3) * ‖u₁ - u₂‖ := by
          have : ((1 / δ₀ ^ 2) * ‖u₁ - u₂‖) * (2 / δ₀) = (2 / δ₀ ^ 3) * ‖u₁ - u₂‖ := by ring
          rw [this]; gcongr; norm_num
  have hdτ_lip : ‖coneDTauOp y u₁ - coneDTauOp y u₂‖ ≤ L_dτ * ‖u₁ - u₂‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    dsimp only [coneDTauOp, L_dτ]
    simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    set A₁ := (coneDFn y u₁)⁻¹ • coneDPOp y u₁ v
    set A₂ := (coneDFn y u₂)⁻¹ • coneDPOp y u₂ v
    set B₁ := ((coneDFn y u₁) ^ 2)⁻¹ • ⟪y.coeEuc, coneDUOp u₁ v⟫ • conePFn y u₁
    set B₂ := ((coneDFn y u₂) ^ 2)⁻¹ • ⟪y.coeEuc, coneDUOp u₂ v⟫ • conePFn y u₂
    have hA_diff : ‖A₁ - A₂‖ ≤ (2 / δ₀ + 1 / δ₀ ^ 2) * ‖u₁ - u₂‖ * ‖v‖ := by
      have hsp : A₁ - A₂ = ((coneDFn y u₁)⁻¹ - (coneDFn y u₂)⁻¹) • coneDPOp y u₁ v +
          (coneDFn y u₂)⁻¹ • (coneDPOp y u₁ - coneDPOp y u₂) v := by
        dsimp only [A₁, A₂]; rw [sub_apply, sub_smul, smul_sub]; abel
      rw [hsp]
      have hinv₂_le : (coneDFn y u₂)⁻¹ ≤ 1 / δ₀ :=
        one_div (coneDFn y u₂) ▸ one_div_le_one_div_of_le hδ₀ hd₂
      have hdp₁_v : ‖coneDPOp y u₁ v‖ ≤ ‖v‖ :=
        ((coneDPOp y u₁).le_opNorm v).trans <| by
          simpa using mul_le_mul_of_nonneg_right hdp₁ (norm_nonneg v)
      have hdp_sub_v : ‖(coneDPOp y u₁ - coneDPOp y u₂) v‖ ≤ 2 * ‖u₁ - u₂‖ * ‖v‖ :=
        ((coneDPOp y u₁ - coneDPOp y u₂).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hdp_lip (norm_nonneg v))
      calc ‖((coneDFn y u₁)⁻¹ - (coneDFn y u₂)⁻¹) • coneDPOp y u₁ v +
            (coneDFn y u₂)⁻¹ • (coneDPOp y u₁ - coneDPOp y u₂) v‖
          ≤ |(coneDFn y u₁)⁻¹ - (coneDFn y u₂)⁻¹| * ‖coneDPOp y u₁ v‖ +
              (coneDFn y u₂)⁻¹ * ‖(coneDPOp y u₁ - coneDPOp y u₂) v‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hd₂_pos)]
        _ ≤ ((1 / δ₀ ^ 2) * ‖u₁ - u₂‖) * ‖v‖ + (1 / δ₀) * (2 * ‖u₁ - u₂‖ * ‖v‖) :=
            add_le_add (mul_le_mul hinv_lip hdp₁_v (norm_nonneg _) (by positivity))
              (mul_le_mul hinv₂_le hdp_sub_v (norm_nonneg _) (by positivity))
        _ = (2 / δ₀ + 1 / δ₀ ^ 2) * ‖u₁ - u₂‖ * ‖v‖ := by ring
    have hB_diff : ‖B₁ - B₂‖ ≤ (6 / δ₀ ^ 2 + 8 / δ₀ ^ 3) * ‖u₁ - u₂‖ * ‖v‖ := by
      have hsp : B₁ - B₂ =
          (((coneDFn y u₁) ^ 2)⁻¹ - ((coneDFn y u₂) ^ 2)⁻¹) •
              (⟪y.coeEuc, coneDUOp u₁ v⟫ • conePFn y u₁) +
            ((coneDFn y u₂) ^ 2)⁻¹ • (⟪y.coeEuc, (coneDUOp u₁ - coneDUOp u₂) v⟫ • conePFn y u₁ +
              ⟪y.coeEuc, coneDUOp u₂ v⟫ • (conePFn y u₁ - conePFn y u₂)) := by
        dsimp only [B₁, B₂]
        simp only [sub_apply, inner_sub_right]
        module
      rw [hsp]
      have hinv₂_sq : ((coneDFn y u₂) ^ 2)⁻¹ ≤ 1 / δ₀ ^ 2 :=
        one_div ((coneDFn y u₂) ^ 2) ▸ one_div_le_one_div_of_le (sq_pos_of_pos hδ₀)
          (pow_le_pow_left₀ hδ₀.le hd₂ 2)
      have hin₁ : |⟪y.coeEuc, coneDUOp u₁ v⟫| ≤ ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans <| by
          rw [hy_norm, one_mul]
          exact ((coneDUOp u₁).le_opNorm v).trans
            (by simpa using mul_le_mul_of_nonneg_right hdu₁ (norm_nonneg v))
      have hin₂ : |⟪y.coeEuc, coneDUOp u₂ v⟫| ≤ ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans <| by
          rw [hy_norm, one_mul]
          exact ((coneDUOp u₂).le_opNorm v).trans
            (by simpa using mul_le_mul_of_nonneg_right hdu₂ (norm_nonneg v))
      have hin_sub : |⟪y.coeEuc, (coneDUOp u₁ - coneDUOp u₂) v⟫| ≤ 2 * ‖u₁ - u₂‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans (by
          rw [hy_norm, one_mul]
          exact ((coneDUOp u₁ - coneDUOp u₂).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right hdu_lip (norm_nonneg v)))
      have ht1 : ‖(((coneDFn y u₁) ^ 2)⁻¹ - ((coneDFn y u₂) ^ 2)⁻¹) •
          (⟪y.coeEuc, coneDUOp u₁ v⟫ • conePFn y u₁)‖ ≤ (8 / δ₀ ^ 3) * ‖u₁ - u₂‖ * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |((coneDFn y u₁) ^ 2)⁻¹ - ((coneDFn y u₂) ^ 2)⁻¹| *
              (|⟪y.coeEuc, coneDUOp u₁ v⟫| * ‖conePFn y u₁‖)
            ≤ ((4 / δ₀ ^ 3) * ‖u₁ - u₂‖) * (‖v‖ * 2) :=
              mul_le_mul hinv_sq_lip (mul_le_mul hin₁ hp₁ (norm_nonneg _) (norm_nonneg v))
                (by positivity) (by positivity)
          _ = (8 / δ₀ ^ 3) * ‖u₁ - u₂‖ * ‖v‖ := by ring
      have ht2 : ‖((coneDFn y u₂) ^ 2)⁻¹ •
          (⟪y.coeEuc, (coneDUOp u₁ - coneDUOp u₂) v⟫ • conePFn y u₁ +
            ⟪y.coeEuc, coneDUOp u₂ v⟫ • (conePFn y u₁ - conePFn y u₂))‖ ≤
          (6 / δ₀ ^ 2) * ‖u₁ - u₂‖ * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd₂_pos))]
        have hinner_sum : ‖⟪y.coeEuc, (coneDUOp u₁ - coneDUOp u₂) v⟫ • conePFn y u₁ +
            ⟪y.coeEuc, coneDUOp u₂ v⟫ • (conePFn y u₁ - conePFn y u₂)‖ ≤
            6 * ‖u₁ - u₂‖ * ‖v‖ := by
          calc ‖⟪y.coeEuc, (coneDUOp u₁ - coneDUOp u₂) v⟫ • conePFn y u₁ +
                ⟪y.coeEuc, coneDUOp u₂ v⟫ • (conePFn y u₁ - conePFn y u₂)‖
              ≤ |⟪y.coeEuc, (coneDUOp u₁ - coneDUOp u₂) v⟫| * ‖conePFn y u₁‖ +
                  |⟪y.coeEuc, coneDUOp u₂ v⟫| * ‖conePFn y u₁ - conePFn y u₂‖ := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ (2 * ‖u₁ - u₂‖ * ‖v‖) * 2 + ‖v‖ * (2 * ‖u₁ - u₂‖) :=
                add_le_add (mul_le_mul hin_sub hp₁ (norm_nonneg _) (by positivity))
                  (mul_le_mul hin₂ hp_lip (norm_nonneg _) (norm_nonneg v))
            _ = 6 * ‖u₁ - u₂‖ * ‖v‖ := by ring
        calc ((coneDFn y u₂) ^ 2)⁻¹ *
              ‖⟪y.coeEuc, (coneDUOp u₁ - coneDUOp u₂) v⟫ • conePFn y u₁ +
                ⟪y.coeEuc, coneDUOp u₂ v⟫ • (conePFn y u₁ - conePFn y u₂)‖
            ≤ (1 / δ₀ ^ 2) * (6 * ‖u₁ - u₂‖ * ‖v‖) :=
              mul_le_mul hinv₂_sq hinner_sum (norm_nonneg _) (by positivity)
          _ = (6 / δ₀ ^ 2) * ‖u₁ - u₂‖ * ‖v‖ := by ring
      exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    have heq_AB : (A₁ - B₁) - (A₂ - B₂) = (A₁ - A₂) - (B₁ - B₂) := by abel
    rw [heq_AB]
    calc ‖(A₁ - A₂) - (B₁ - B₂)‖ ≤ ‖A₁ - A₂‖ + ‖B₁ - B₂‖ := norm_sub_le _ _
      _ ≤ (2 / δ₀ + 1 / δ₀ ^ 2) * ‖u₁ - u₂‖ * ‖v‖ +
          (6 / δ₀ ^ 2 + 8 / δ₀ ^ 3) * ‖u₁ - u₂‖ * ‖v‖ := add_le_add hA_diff hB_diff
      _ ≤ (14 / δ₀ + 36 / δ₀ ^ 2 + 24 / δ₀ ^ 3) * ‖u₁ - u₂‖ * ‖v‖ := by
          have h1 : (2 / δ₀ + 1 / δ₀ ^ 2) + (6 / δ₀ ^ 2 + 8 / δ₀ ^ 3) ≤
              14 / δ₀ + 36 / δ₀ ^ 2 + 24 / δ₀ ^ 3 := by
            have hdiff : (14 / δ₀ + 36 / δ₀ ^ 2 + 24 / δ₀ ^ 3) -
                ((2 / δ₀ + 1 / δ₀ ^ 2) + (6 / δ₀ ^ 2 + 8 / δ₀ ^ 3)) =
                12 / δ₀ + 29 / δ₀ ^ 2 + 16 / δ₀ ^ 3 := by ring
            have hpos : 0 ≤ 12 / δ₀ + 29 / δ₀ ^ 2 + 16 / δ₀ ^ 3 := by positivity
            linarith only [hdiff, hpos]
          exact (by ring :
            (2 / δ₀ + 1 / δ₀ ^ 2) * ‖u₁ - u₂‖ * ‖v‖ +
              (6 / δ₀ ^ 2 + 8 / δ₀ ^ 3) * ‖u₁ - u₂‖ * ‖v‖ =
              ((2 / δ₀ + 1 / δ₀ ^ 2) + (6 / δ₀ ^ 2 + 8 / δ₀ ^ 3)) * ‖u₁ - u₂‖ * ‖v‖).trans_le
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (norm_nonneg (u₁ - u₂))) (norm_nonneg v))
  have hdΨ_lip : ‖coneDPsiVec (coneTauFn y u₁) - coneDPsiVec (coneTauFn y u₂)‖ ≤
      (L_dΨ * L_τ) * ‖u₁ - u₂‖ := by
    dsimp only [coneDPsiVec, L_dΨ]
    have hsp : kappaAtan ‖coneTauFn y u₁‖ • coneTauFn y u₁ -
        kappaAtan ‖coneTauFn y u₂‖ • coneTauFn y u₂ =
        (kappaAtan ‖coneTauFn y u₁‖ - kappaAtan ‖coneTauFn y u₂‖) • coneTauFn y u₁ +
          kappaAtan ‖coneTauFn y u₂‖ • (coneTauFn y u₁ - coneTauFn y u₂) := by module
    rw [hsp]
    obtain ⟨hκ0, hκ4⟩ := hκ_bds ‖coneTauFn y u₂‖ (norm_nonneg _)
    have hkl := hκ_lip ‖coneTauFn y u₁‖ ‖coneTauFn y u₂‖ (norm_nonneg _) (norm_nonneg _)
    calc ‖(kappaAtan ‖coneTauFn y u₁‖ - kappaAtan ‖coneTauFn y u₂‖) • coneTauFn y u₁ +
          kappaAtan ‖coneTauFn y u₂‖ • (coneTauFn y u₁ - coneTauFn y u₂)‖
        ≤ |kappaAtan ‖coneTauFn y u₁‖ - kappaAtan ‖coneTauFn y u₂‖| * ‖coneTauFn y u₁‖ +
            kappaAtan ‖coneTauFn y u₂‖ * ‖coneTauFn y u₁ - coneTauFn y u₂‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hκ0]
      _ ≤ (8 * ‖coneTauFn y u₁ - coneTauFn y u₂‖) * M_τ +
            4 * ‖coneTauFn y u₁ - coneTauFn y u₂‖ :=
          add_le_add (mul_le_mul (hkl.trans (mul_le_mul_of_nonneg_left
              (abs_norm_sub_norm_le _ _) (by norm_num))) hτ₁ (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right hκ4 (norm_nonneg _))
      _ = (8 * M_τ + 4) * ‖coneTauFn y u₁ - coneTauFn y u₂‖ := by ring
      _ ≤ (8 * M_τ + 4) * (L_τ * ‖u₁ - u₂‖) :=
          mul_le_mul_of_nonneg_left hτ_lip (by positivity)
      _ = ((8 * M_τ + 4) * L_τ) * ‖u₁ - u₂‖ := by ring
  exact ⟨hτ_lip, hdτ_lip, hdΨ_lip⟩

/-- Uniform semi-concavity of `z ↦ ‖z‖ ^ 2 * (dist (radProj z) y ^ 2 / 2 - ψ y)` on any convex
cone `Ω = coneSet e c₀` where `1 + ⟪(radProj z).coeEuc, y.coeEuc⟫ ≥ δ₀ > 0` and `|ψ y| ≤ M_ψ`. -/
private theorem exists_const_convexOn_cone_cost {N : ℕ} (e : Euc (N + 1)) {c₀ δ₀ M_ψ : ℝ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀) (hM_ψ : 0 ≤ M_ψ) :
    ∃ C > 0, ∀ (y : RoundSphere N 0 1) (ψ_y : ℝ), |ψ_y| ≤ M_ψ →
      (∀ z ∈ coneSet e c₀, δ₀ ≤ 1 + ⟪(radProj z).coeEuc, y.coeEuc⟫) →
      ConvexOn ℝ (coneSet e c₀)
        (fun z ↦ C * ‖z‖ ^ 2 / 2 - ‖z‖ ^ 2 * (dist (radProj z) y ^ 2 / 2 - ψ_y)) := by
  set M_τ : ℝ := 2 / δ₀
  set B_dτ : ℝ := 2 / δ₀ + 4 / δ₀ ^ 2
  set L_τ : ℝ := 2 / δ₀ + 4 / δ₀ ^ 2
  set L_dτ : ℝ := 14 / δ₀ + 36 / δ₀ ^ 2 + 24 / δ₀ ^ 3
  set B_dΨ : ℝ := 4 * M_τ
  set L_dΨ : ℝ := 8 * M_τ + 4
  set B₀ : ℝ := 2 * (Real.pi ^ 2 / 2 + M_ψ) + B_dΨ * B_dτ
  set L₀ : ℝ := 2 * (Real.pi ^ 2 / 2 + M_ψ) + 3 * B_dΨ * B_dτ +
    (L_dΨ * L_τ) * B_dτ + B_dΨ * L_dτ
  set C : ℝ := B₀ + 2 * L₀ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun y ψ_y hψ_le hden_cone ↦ ?_⟩
  set Ω := coneSet e c₀
  have hΩ_conv : Convex ℝ Ω := convex_coneSet e hc₀
  have hΩ_ne : ∀ z ∈ Ω, z ≠ 0 := fun z hz ↦ ne_zero_of_mem_coneSet hc₀ hz
  have hfn_eq_on : ∀ z ∈ Ω,
      C * ‖z‖ ^ 2 / 2 - ‖z‖ ^ 2 * (dist (radProj z) y ^ 2 / 2 - ψ_y) =
        C * ‖z‖ ^ 2 / 2 - coneHFn y ψ_y z := by
    intro z hz
    have hzne : z ≠ 0 := hΩ_ne z hz
    have hd_pos : 0 < 1 + ⟪(radProj z).coeEuc, y.coeEuc⟫ := lt_of_lt_of_le hδ₀ (hden_cone z hz)
    rw [dist_sq_div_two_eq_two_arctan_sq hd_pos, coeEuc_radProj_of_ne_zero hzne]
    rfl
  obtain ⟨hhas_fderiv, hH_hom⟩ := cone_cost_hasFDerivAt_and_hom hc₀ hδ₀ y ψ_y hden_cone
  obtain ⟨hunit_ests, hunit_lips⟩ := cone_tau_unit_ests_and_lip hc₀ hδ₀ hψ_le hden_cone
  obtain ⟨hκ_bds, _⟩ := kappaAtan_bounds_and_lipschitz
  have hDh_eq_inner : ∀ z v, coneDhOp y ψ_y z v = ⟪coneHVec y ψ_y z, v⟫ := fun z v ↦ by
    simp [coneHVec, InnerProductSpace.toDual_symm_apply]
  have hH_norm : ∀ z₁ z₂, ‖coneHVec y ψ_y z₁ - coneHVec y ψ_y z₂‖ =
      ‖coneDhOp y ψ_y z₁ - coneDhOp y ψ_y z₂‖ := fun z₁ z₂ ↦ by
    dsimp only [coneHVec]
    rw [← map_sub]
    exact (InnerProductSpace.toDual ℝ (Euc (N + 1))).symm.norm_map _
  have hH_bd_unit : ∀ {u : Euc (N + 1)}, u ∈ Ω → ‖u‖ = 1 → ‖coneHVec y ψ_y u‖ ≤ B₀ := by
    intro u huΩ hu1
    obtain ⟨_, _, _, _, _, hdτ_le, hdΨ_le, hval_le⟩ := hunit_ests huΩ hu1
    dsimp only [coneHVec]
    rw [(InnerProductSpace.toDual ℝ (Euc (N + 1))).symm.norm_map (coneDhOp y ψ_y u)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    dsimp only [coneDhOp, B₀]
    rw [hu1, one_pow, one_smul]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
    have ht1 : |2 * (2 * Real.arctan ‖coneTauFn y u‖ ^ 2 - ψ_y) * ⟪u, v⟫| ≤
        2 * (Real.pi ^ 2 / 2 + M_ψ) * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have h_in : |⟪u, v⟫| ≤ ‖v‖ := by simpa [hu1] using abs_real_inner_le_norm u v
      exact mul_le_mul (mul_le_mul_of_nonneg_left hval_le zero_le_two) h_in (abs_nonneg _)
        (by positivity)
    have ht2 : |⟪coneDPsiVec (coneTauFn y u), coneDTauOp y u v⟫| ≤ (B_dΨ * B_dτ) * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hdΨ_le (((coneDTauOp y u).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hdτ_le (norm_nonneg v)))
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hH_lip_unit : ∀ {u₁ u₂ : Euc (N + 1)}, u₁ ∈ Ω → u₂ ∈ Ω → ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      ‖coneHVec y ψ_y u₁ - coneHVec y ψ_y u₂‖ ≤ L₀ * ‖u₁ - u₂‖ := by
    intro u₁ u₂ hu₁Ω hu₂Ω hu₁1 hu₂1
    obtain ⟨_, _, hτ₁, _, _, hdτ₁, _, _⟩ := hunit_ests hu₁Ω hu₁1
    obtain ⟨_, _, hτ₂, _, _, _, hdΨ₂, hval₂_le⟩ := hunit_ests hu₂Ω hu₂1
    obtain ⟨hτ_lip, hdτ_lip, hdΨ_lip⟩ := hunit_lips hu₁Ω hu₂Ω hu₁1 hu₂1
    have hΨ_val_lip : |2 * Real.arctan ‖coneTauFn y u₁‖ ^ 2 -
        2 * Real.arctan ‖coneTauFn y u₂‖ ^ 2| ≤ (B_dΨ * B_dτ) * ‖u₁ - u₂‖ := by
      set w₁ := coneTauFn y u₁
      set w₂ := coneTauFn y u₂
      let seg : ℝ → Euc (N + 1) := fun s ↦ (1 - s) • w₁ + s • w₂
      have hseg_d : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun r ↦ 2 * Real.arctan ‖seg r‖ ^ 2)
            (⟪coneDPsiVec (seg s), w₂ - w₁⟫) s := fun s _ ↦ by
        have hsd : HasDerivAt seg (w₂ - w₁) s := by
          have h1 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).smul_const w₁).add
            ((hasDerivAt_id' s).smul_const w₂)
          refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
          simp only [zero_sub, neg_one_smul, one_smul]; abel
        have hcomp := (hasFDerivAt_two_arctan_norm_sq (seg s)).comp_hasDerivAt s hsd
        refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        simp only [coneDPsiVec, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
          real_inner_smul_left, smul_eq_mul]
      have hseg_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖coneDPsiVec (seg s)‖ ≤ B_dΨ := fun s hs ↦ by
        have h1ms : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
        have hseg_le : ‖seg s‖ ≤ M_τ := by
          dsimp only [seg]
          calc ‖(1 - s) • w₁ + s • w₂‖ ≤ (1 - s) * ‖w₁‖ + s * ‖w₂‖ :=
                (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
                  Real.norm_eq_abs, abs_of_nonneg h1ms, abs_of_nonneg hs.1])
            _ ≤ (1 - s) * M_τ + s * M_τ :=
                add_le_add (mul_le_mul_of_nonneg_left hτ₁ h1ms)
                  (mul_le_mul_of_nonneg_left hτ₂ hs.1)
            _ = M_τ := by ring
        dsimp only [coneDPsiVec, B_dΨ]
        obtain ⟨hκ0, hκ4⟩ := hκ_bds ‖seg s‖ (norm_nonneg _)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ0]
        exact mul_le_mul hκ4 hseg_le (norm_nonneg _) (by norm_num)
      have hm_up := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s hs ↦ ((hasDerivAt_id' s).const_mul (B_dΨ * ‖w₂ - w₁‖) |>.add (hseg_d s hs))
          |>.continuousAt.continuousWithinAt)
        (fun s hs ↦ ((hasDerivAt_id' s).const_mul (B_dΨ * ‖w₂ - w₁‖) |>.add
          (hseg_d s (interior_subset hs))) |>.differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hs' := interior_subset hs
          rw [(((hasDerivAt_id' s).const_mul (B_dΨ * ‖w₂ - w₁‖)).add (hseg_d s hs')).deriv]
          have hcs := (abs_real_inner_le_norm (coneDPsiVec (seg s)) (w₂ - w₁)).trans
            (mul_le_mul_of_nonneg_right (hseg_norm s hs') (norm_nonneg _))
          linarith [(abs_le.mp hcs).1])
      have hm_dn := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s hs ↦ ((hasDerivAt_id' s).const_mul (B_dΨ * ‖w₂ - w₁‖) |>.sub (hseg_d s hs))
          |>.continuousAt.continuousWithinAt)
        (fun s hs ↦ ((hasDerivAt_id' s).const_mul (B_dΨ * ‖w₂ - w₁‖) |>.sub
          (hseg_d s (interior_subset hs))) |>.differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hs' := interior_subset hs
          rw [(((hasDerivAt_id' s).const_mul (B_dΨ * ‖w₂ - w₁‖)).sub (hseg_d s hs')).deriv]
          have hcs := (abs_real_inner_le_norm (coneDPsiVec (seg s)) (w₂ - w₁)).trans
            (mul_le_mul_of_nonneg_right (hseg_norm s hs') (norm_nonneg _))
          linarith [(abs_le.mp hcs).2])
      have h1 := hm_up ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      have h2 := hm_dn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      simp only [Pi.add_apply, Pi.sub_apply, seg, sub_zero, one_smul, zero_smul, add_zero,
        sub_self, zero_add, mul_zero, mul_one] at h1 h2
      have hstep : |2 * Real.arctan ‖w₁‖ ^ 2 - 2 * Real.arctan ‖w₂‖ ^ 2| ≤ B_dΨ * ‖w₁ - w₂‖ := by
        rw [norm_sub_rev w₂ w₁] at h1 h2
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      calc |2 * Real.arctan ‖w₁‖ ^ 2 - 2 * Real.arctan ‖w₂‖ ^ 2|
          ≤ B_dΨ * (L_τ * ‖u₁ - u₂‖) :=
            hstep.trans (mul_le_mul_of_nonneg_left hτ_lip (by positivity))
        _ = (B_dΨ * B_dτ) * ‖u₁ - u₂‖ := by dsimp only [L_τ, B_dτ]; ring
    rw [hH_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    dsimp only [coneDhOp, L₀]
    rw [hu₁1, hu₂1, one_pow, one_smul, one_smul]
    simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
    set val₁ := 2 * Real.arctan ‖coneTauFn y u₁‖ ^ 2 - ψ_y
    set val₂ := 2 * Real.arctan ‖coneTauFn y u₂‖ ^ 2 - ψ_y
    have hval_diff : |val₁ - val₂| ≤ (B_dΨ * B_dτ) * ‖u₁ - u₂‖ := by
      simpa [val₁, val₂] using hΨ_val_lip
    have hsplit : (2 * val₁ * ⟪u₁, v⟫ + ⟪coneDPsiVec (coneTauFn y u₁), coneDTauOp y u₁ v⟫) -
        (2 * val₂ * ⟪u₂, v⟫ + ⟪coneDPsiVec (coneTauFn y u₂), coneDTauOp y u₂ v⟫) =
        2 * (val₁ - val₂) * ⟪u₁, v⟫ + 2 * val₂ * ⟪u₁ - u₂, v⟫ +
          ⟪coneDPsiVec (coneTauFn y u₁) - coneDPsiVec (coneTauFn y u₂), coneDTauOp y u₁ v⟫ +
          ⟪coneDPsiVec (coneTauFn y u₂), (coneDTauOp y u₁ - coneDTauOp y u₂) v⟫ := by
      rw [inner_sub_left, inner_sub_left, sub_apply, inner_sub_right]
      ring
    rw [hsplit]
    have h_t1 : |2 * (val₁ - val₂) * ⟪u₁, v⟫| ≤ 2 * (B_dΨ * B_dτ) * ‖u₁ - u₂‖ * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have hin : |⟪u₁, v⟫| ≤ ‖v‖ := by simpa [hu₁1] using abs_real_inner_le_norm u₁ v
      calc 2 * |val₁ - val₂| * |⟪u₁, v⟫|
          ≤ 2 * ((B_dΨ * B_dτ) * ‖u₁ - u₂‖) * ‖v‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hval_diff zero_le_two) hin (abs_nonneg _)
              (by positivity)
        _ = 2 * (B_dΨ * B_dτ) * ‖u₁ - u₂‖ * ‖v‖ := by ring
    have h_t2 : |2 * val₂ * ⟪u₁ - u₂, v⟫| ≤ 2 * (Real.pi ^ 2 / 2 + M_ψ) * ‖u₁ - u₂‖ * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      calc 2 * |val₂| * |⟪u₁ - u₂, v⟫|
          ≤ 2 * (Real.pi ^ 2 / 2 + M_ψ) * (‖u₁ - u₂‖ * ‖v‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hval₂_le zero_le_two)
              (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
        _ = 2 * (Real.pi ^ 2 / 2 + M_ψ) * ‖u₁ - u₂‖ * ‖v‖ := by ring
    have h_t3 : |⟪coneDPsiVec (coneTauFn y u₁) - coneDPsiVec (coneTauFn y u₂),
        coneDTauOp y u₁ v⟫| ≤ ((L_dΨ * L_τ) * B_dτ) * ‖u₁ - u₂‖ * ‖v‖ := by
      calc |⟪coneDPsiVec (coneTauFn y u₁) - coneDPsiVec (coneTauFn y u₂), coneDTauOp y u₁ v⟫|
          ≤ ‖coneDPsiVec (coneTauFn y u₁) - coneDPsiVec (coneTauFn y u₂)‖ *
              ‖coneDTauOp y u₁ v‖ := abs_real_inner_le_norm _ _
        _ ≤ ((L_dΨ * L_τ) * ‖u₁ - u₂‖) * (B_dτ * ‖v‖) :=
            mul_le_mul hdΨ_lip (((coneDTauOp y u₁).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right hdτ₁ (norm_nonneg v))) (norm_nonneg _) (by positivity)
        _ = ((L_dΨ * L_τ) * B_dτ) * ‖u₁ - u₂‖ * ‖v‖ := by ring
    have h_t4 : |⟪coneDPsiVec (coneTauFn y u₂), (coneDTauOp y u₁ - coneDTauOp y u₂) v⟫| ≤
        (B_dΨ * L_dτ) * ‖u₁ - u₂‖ * ‖v‖ := by
      calc |⟪coneDPsiVec (coneTauFn y u₂), (coneDTauOp y u₁ - coneDTauOp y u₂) v⟫|
          ≤ ‖coneDPsiVec (coneTauFn y u₂)‖ * ‖(coneDTauOp y u₁ - coneDTauOp y u₂) v‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ B_dΨ * (L_dτ * ‖u₁ - u₂‖ * ‖v‖) :=
            mul_le_mul hdΨ₂ (((coneDTauOp y u₁ - coneDTauOp y u₂).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right hdτ_lip (norm_nonneg v))) (norm_nonneg _)
              (by positivity)
        _ = (B_dΨ * L_dτ) * ‖u₁ - u₂‖ * ‖v‖ := by ring
    calc |2 * (val₁ - val₂) * ⟪u₁, v⟫ + 2 * val₂ * ⟪u₁ - u₂, v⟫ +
          ⟪coneDPsiVec (coneTauFn y u₁) - coneDPsiVec (coneTauFn y u₂), coneDTauOp y u₁ v⟫ +
          ⟪coneDPsiVec (coneTauFn y u₂), (coneDTauOp y u₁ - coneDTauOp y u₂) v⟫|
        ≤ |2 * (val₁ - val₂) * ⟪u₁, v⟫| + |2 * val₂ * ⟪u₁ - u₂, v⟫| +
            |⟪coneDPsiVec (coneTauFn y u₁) - coneDPsiVec (coneTauFn y u₂), coneDTauOp y u₁ v⟫| +
            |⟪coneDPsiVec (coneTauFn y u₂), (coneDTauOp y u₁ - coneDTauOp y u₂) v⟫| := by
          linarith [abs_add_le (2 * (val₁ - val₂) * ⟪u₁, v⟫ + 2 * val₂ * ⟪u₁ - u₂, v⟫ +
              ⟪coneDPsiVec (coneTauFn y u₁) - coneDPsiVec (coneTauFn y u₂), coneDTauOp y u₁ v⟫)
              ⟪coneDPsiVec (coneTauFn y u₂), (coneDTauOp y u₁ - coneDTauOp y u₂) v⟫,
            abs_add_le (2 * (val₁ - val₂) * ⟪u₁, v⟫ + 2 * val₂ * ⟪u₁ - u₂, v⟫)
              ⟪coneDPsiVec (coneTauFn y u₁) - coneDPsiVec (coneTauFn y u₂), coneDTauOp y u₁ v⟫,
            abs_add_le (2 * (val₁ - val₂) * ⟪u₁, v⟫) (2 * val₂ * ⟪u₁ - u₂, v⟫)]
      _ ≤ 2 * (B_dΨ * B_dτ) * ‖u₁ - u₂‖ * ‖v‖ +
            2 * (Real.pi ^ 2 / 2 + M_ψ) * ‖u₁ - u₂‖ * ‖v‖ +
            ((L_dΨ * L_τ) * B_dτ) * ‖u₁ - u₂‖ * ‖v‖ +
            (B_dΨ * L_dτ) * ‖u₁ - u₂‖ * ‖v‖ := by linarith
      _ ≤ (2 * (Real.pi ^ 2 / 2 + M_ψ) + 3 * B_dΨ * B_dτ +
            (L_dΨ * L_τ) * B_dτ + B_dΨ * L_dτ) * ‖u₁ - u₂‖ * ‖v‖ := by
          have : 0 ≤ B_dΨ * B_dτ * ‖u₁ - u₂‖ * ‖v‖ := by positivity
          linarith
  have hH_lip_all : ∀ {z₁ z₂ : Euc (N + 1)}, z₁ ∈ Ω → z₂ ∈ Ω →
      ‖coneHVec y ψ_y z₁ - coneHVec y ψ_y z₂‖ ≤ (B₀ + 2 * L₀) * ‖z₁ - z₂‖ := fun hz₁ hz₂ ↦
    lipschitz_of_one_homogeneous_on_unit hΩ_ne (fun {_} hr {_} hz ↦ smul_mem_coneSet hr hz)
      (by positivity) (by positivity) (fun {_} hr {_} hz ↦ hH_hom hr hz)
      (fun {_} hu hu1 ↦ hH_bd_unit hu hu1)
      (fun {_ _} hu₁ hu₂ h1 h2 ↦ hH_lip_unit hu₁ hu₂ h1 h2) hz₁ hz₂
  -- Deduce convexity of `z ↦ C * ‖z‖ ^ 2 / 2 - coneHFn y ψ_y z` on `Ω` from monotone derivative.
  have hconv_h : ConvexOn ℝ Ω (fun z ↦ C * ‖z‖ ^ 2 / 2 - coneHFn y ψ_y z) := by
    refine ⟨hΩ_conv, fun z₀ hz₀ z₁ hz₁ a b ha hb hab ↦ ?_⟩
    let γ : ℝ → Euc (N + 1) := fun s ↦ (1 - s) • z₀ + s • z₁
    have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Ω := fun s hs ↦
      hΩ_conv hz₀ hz₁ (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    let ϕ : ℝ → ℝ := fun s ↦ C * ‖γ s‖ ^ 2 / 2 - coneHFn y ψ_y (γ s)
    let ϕ' : ℝ → ℝ := fun s ↦ ⟪C • γ s - coneHVec y ψ_y (γ s), z₁ - z₀⟫
    have hϕ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ϕ (ϕ' s) s := fun s hs ↦ by
      have hγ_d : HasDerivAt γ (z₁ - z₀) s := by
        have h1 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).smul_const z₀).add
          ((hasDerivAt_id' s).smul_const z₁)
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        simp only [zero_sub, neg_one_smul, one_smul]; abel
      have hq_d : HasDerivAt (fun r ↦ C * ‖γ r‖ ^ 2 / 2) ⟪C • γ s, z₁ - z₀⟫ s := by
        have hnsq : HasFDerivAt (fun w : Euc (N + 1) ↦ C * ‖w‖ ^ 2 / 2)
            (C • innerSL ℝ (γ s)) (γ s) := by
          refine (((hasFDerivAt_norm_sq_real (γ s)).const_smul (C / 2)).congr_of_eventuallyEq
            (Eventually.of_forall fun w ↦ by
              dsimp only [Pi.smul_apply]; rw [smul_eq_mul]; ring)).congr_fderiv ?_
          apply ContinuousLinearMap.ext; intro v
          simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
        refine ((hnsq.comp_hasDerivAt s hγ_d).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        simp [real_inner_smul_left]
      have hh_d : HasDerivAt (fun r ↦ coneHFn y ψ_y (γ r)) ⟪coneHVec y ψ_y (γ s), z₁ - z₀⟫ s :=
        (((hhas_fderiv (γ s) (hγ_mem s hs)).comp_hasDerivAt s hγ_d).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (hDh_eq_inner (γ s) (z₁ - z₀))
      exact ((hq_d.sub hh_d).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [ϕ']; rw [inner_sub_left])
    have hϕ'_mono : MonotoneOn ϕ' (Icc 0 1) := by
      intro s₁ hs₁ s₂ hs₂ hle
      dsimp only [ϕ']
      have hsub : ϕ' s₂ - ϕ' s₁ =
          ⟪C • (γ s₂ - γ s₁) - (coneHVec y ψ_y (γ s₂) - coneHVec y ψ_y (γ s₁)), z₁ - z₀⟫ := by
        dsimp only [ϕ']; rw [← inner_sub_left]; congr 1; rw [smul_sub]; abel
      have hγ_diff : γ s₂ - γ s₁ = (s₂ - s₁) • (z₁ - z₀) := by
        dsimp only [γ]; module
      have hcs : |⟪coneHVec y ψ_y (γ s₂) - coneHVec y ψ_y (γ s₁), z₁ - z₀⟫| ≤
          (B₀ + 2 * L₀) * (s₂ - s₁) * ‖z₁ - z₀‖ ^ 2 := by
        calc |⟪coneHVec y ψ_y (γ s₂) - coneHVec y ψ_y (γ s₁), z₁ - z₀⟫|
            ≤ ‖coneHVec y ψ_y (γ s₂) - coneHVec y ψ_y (γ s₁)‖ * ‖z₁ - z₀‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ((B₀ + 2 * L₀) * ‖γ s₂ - γ s₁‖) * ‖z₁ - z₀‖ :=
              mul_le_mul_of_nonneg_right (hH_lip_all (hγ_mem s₂ hs₂) (hγ_mem s₁ hs₁))
                (norm_nonneg _)
          _ = (B₀ + 2 * L₀) * (s₂ - s₁) * ‖z₁ - z₀‖ ^ 2 := by
              rw [hγ_diff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
              ring
      have hpos_diff : 0 ≤
          ⟪C • (γ s₂ - γ s₁) - (coneHVec y ψ_y (γ s₂) - coneHVec y ψ_y (γ s₁)), z₁ - z₀⟫ := by
        rw [inner_sub_left, hγ_diff, smul_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hC_ge : B₀ + 2 * L₀ ≤ C := by dsimp only [C]; linarith
        nlinarith only [(abs_le.mp hcs).2, hC_ge, sub_nonneg.mpr hle, sq_nonneg ‖z₁ - z₀‖]
      linarith [hsub]
    have hderiv_mono : MonotoneOn (deriv ϕ) (interior (Icc 0 1)) := fun s₁ hs₁ s₂ hs₂ hle ↦ by
      rw [(hϕ_d s₁ (interior_subset hs₁)).deriv, (hϕ_d s₂ (interior_subset hs₂)).deriv]
      exact hϕ'_mono (interior_subset hs₁) (interior_subset hs₂) hle
    have hϕ_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) ϕ :=
      hderiv_mono.convexOn_of_deriv (convex_Icc 0 1)
        (fun s hs ↦ (hϕ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hϕ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    have ha_eq : a = 1 - b := by linarith
    have hγ_b : γ b = a • z₀ + b • z₁ := by dsimp only [γ]; rw [ha_eq]
    have h01 := hϕ_conv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h01 ⊢
    have hγ0 : γ 0 = z₀ := by simp [γ]
    have hγ1 : γ 1 = z₁ := by simp [γ]
    dsimp only [ϕ] at h01
    rw [hγ_b, hγ0, hγ1] at h01
    exact h01
  refine ⟨hΩ_conv, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  have hz_ab : a • z₁ + b • z₂ ∈ Ω := hΩ_conv hz₁ hz₂ ha hb hab
  dsimp only
  rw [hfn_eq_on _ hz_ab, hfn_eq_on _ hz₁, hfn_eq_on _ hz₂]
  exact hconv_h.2 hz₁ hz₂ ha hb hab

/-- `0`-homogeneity of Alexandrov's second-order expansion for a `2`-homogeneous extended-real
convex function `f` (`f (r • z) = r ^ 2 * f z` for `r > 0`) on an open cone `Ω`. -/
private theorem alexandrov_smul_of_two_homogeneous {N : ℕ} {Ω : Set (Euc (N + 1))}
    (hΩ_open : IsOpen Ω) (hΩ_smul : ∀ {r : ℝ}, 0 < r → ∀ {z : Euc (N + 1)}, z ∈ Ω → r • z ∈ Ω)
    {G : Euc (N + 1) → ℝ} (hG_hom : ∀ {r : ℝ}, 0 < r → ∀ z ∈ Ω, G (r • z) = r ^ 2 * G z)
    {r : ℝ} (hr : 0 < r) {z : Euc (N + 1)} (hz : z ∈ Ω)
    {A : Euc (N + 1) →L[ℝ] Euc (N + 1)} :
    let f : Euc (N + 1) → EReal := fun w ↦ if w ∈ Ω then (G w : EReal) else ⊤
    (∀ ε > 0, ∀ᶠ w' in 𝓝 (r • z), ∀ p' ∈ TauCeti.subdifferential (innerₗ (Euc (N + 1))) f w',
      ‖p' - (∇ fun w ↦ (f w).toReal) (r • z) - A (w' - r • z)‖ ≤ ε * ‖w' - r • z‖) →
    ∀ ε > 0, ∀ᶠ z' in 𝓝 z, ∀ q' ∈ TauCeti.subdifferential (innerₗ (Euc (N + 1))) f z',
      ‖q' - (∇ fun w ↦ (f w).toReal) z - A (z' - z)‖ ≤ ε * ‖z' - z‖ := by
  intro f hexp_rz ε hε
  have hf_bot : ∀ w, f w ≠ ⊥ := fun w ↦ by dsimp only [f]; split_ifs <;> simp
  have hf_toReal : ∀ w ∈ Ω, (f w).toReal = G w := fun w hw ↦ by simp [f, hw]
  -- Subdifferential scaling: `q' ∈ ∂f(z') ↔ r • q' ∈ ∂f(r • z')` for `z' ∈ Ω`.
  have hsub_smul : ∀ {z' : Euc (N + 1)} (hz' : z' ∈ Ω) {q' : Euc (N + 1)},
      q' ∈ TauCeti.subdifferential (innerₗ (Euc (N + 1))) f z' →
        r • q' ∈ TauCeti.subdifferential (innerₗ (Euc (N + 1))) f (r • z') := by
    intro z' hz' q' hq'
    have hrz' : r • z' ∈ Ω := hΩ_smul hr hz'
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ hf_bot
      (by simp [f, hz'])] at hq'
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ hf_bot
      (by simp [f, hrz'])]
    intro w' hw'
    have hw'Ω : w' ∈ Ω := by by_contra hnot; simp [f, hnot] at hw'
    have hinv_w' : r⁻¹ • w' ∈ Ω := hΩ_smul (inv_pos.mpr hr) hw'Ω
    have hstep := hq' (r⁻¹ • w') (by simp [f, hinv_w'])
    rw [hf_toReal z' hz', hf_toReal (r⁻¹ • w') hinv_w',
      hG_hom (inv_pos.mpr hr) w' hw'Ω] at hstep
    rw [hf_toReal (r • z') hrz', hf_toReal w' hw'Ω, hG_hom hr z' hz']
    simp only [innerₗ_apply_apply] at hstep ⊢
    have hvec : w' - r • z' = r • (r⁻¹ • w' - z') := by
      rw [smul_sub, smul_inv_smul₀ hr.ne']
    rw [hvec, real_inner_smul_left, inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg r)
    have h1 : r ^ 2 * (r⁻¹ ^ 2 * G w') = G w' := by field_simp [hr.ne']
    nlinarith
  -- Gradient scaling `(∇ f.toReal) (r • z) = r • (∇ f.toReal) z`.
  have hgrad_smul : (∇ fun w ↦ (f w).toReal) (r • z) = r • (∇ fun w ↦ (f w).toReal) z := by
    have hfn_ev : (fun w ↦ (f w).toReal) =ᶠ[𝓝 z] fun w ↦ r⁻¹ ^ 2 * (f (r • w)).toReal := by
      filter_upwards [hΩ_open.mem_nhds hz] with w hw
      rw [hf_toReal w hw, hf_toReal (r • w) (hΩ_smul hr hw), hG_hom hr w hw]
      field_simp [hr.ne']
    have hfderiv_scale : fderiv ℝ (fun w ↦ (f w).toReal) z =
        r⁻¹ ^ 2 • (fderiv ℝ (fun w ↦ (f w).toReal) (r • z)).comp
          (r • ContinuousLinearMap.id ℝ (Euc (N + 1))) := by
      rw [hfn_ev.fderiv_eq]
      have hlin : HasFDerivAt (fun w : Euc (N + 1) ↦ r • w)
          (r • ContinuousLinearMap.id ℝ (Euc (N + 1))) z :=
        (hasFDerivAt_id z).const_smul r
      by_cases hd : DifferentiableAt ℝ (fun w ↦ (f w).toReal) (r • z)
      · have hc := ((hd.hasFDerivAt.comp z hlin).const_smul (r⁻¹ ^ 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ smul_eq_mul _ _)
        exact hc.fderiv
      · have hnd : ¬ DifferentiableAt ℝ (fun w ↦ r⁻¹ ^ 2 * (f (r • w)).toReal) z := by
          intro hdz
          apply hd
          have hdz_mul : DifferentiableAt ℝ (fun w ↦ (f (r • w)).toReal) z := by
            refine (hdz.const_smul (r ^ 2)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
            dsimp only [Pi.smul_apply]; rw [smul_eq_mul]; field_simp [hr.ne']
          have hinv : HasFDerivAt (fun u : Euc (N + 1) ↦ r⁻¹ • u)
              (r⁻¹ • ContinuousLinearMap.id ℝ (Euc (N + 1))) (r • z) :=
            (hasFDerivAt_id (r • z)).const_smul r⁻¹
          have hrz_eq : r⁻¹ • (r • z) = z := inv_smul_smul₀ hr.ne' z
          have hd_comp := (hrz_eq ▸ hdz_mul).hasFDerivAt.comp (r • z) hinv
          exact (hd_comp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
            dsimp only [Function.comp_apply]
            rw [smul_inv_smul₀ hr.ne'])).differentiableAt
        rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
        simp
    apply ext_inner_right ℝ; intro v
    rw [real_inner_smul_left]
    change ⟪(∇ fun w ↦ (f w).toReal) (r • z), v⟫ = r * ⟪(∇ fun w ↦ (f w).toReal) z, v⟫
    simp only [gradient, InnerProductSpace.toDual_symm_apply]
    rw [hfderiv_scale]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    field_simp [hr.ne']
  have hcont_smul : Continuous fun z' : Euc (N + 1) ↦ r • z' := continuous_id.const_smul r
  filter_upwards [hΩ_open.mem_nhds hz, hcont_smul.continuousAt.preimage_mem_nhds (hexp_rz ε hε)]
    with z' hz'Ω hz'_exp q' hq'
  have hstep := hz'_exp (r • q') (hsub_smul hz'Ω hq')
  dsimp only at hstep
  have h1 : r • q' - (∇ fun w ↦ (f w).toReal) (r • z) - A (r • z' - r • z) =
      r • (q' - (∇ fun w ↦ (f w).toReal) z - A (z' - z)) := by
    rw [hgrad_smul, ← smul_sub r z' z, map_smul, ← smul_sub, ← smul_sub]
  have h2 : r • z' - r • z = r • (z' - z) := (smul_sub r z' z).symm
  rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hstep
  exact le_of_mul_le_mul_left (hstep.trans_eq (mul_left_comm ε r _)) hr

/-- Tangential model operator `M_y` on `(ℝ ∙ x.coeEuc)ᗮ` at `(x, y) ∈ K_contact`: `id` when
`y = x`, and `P_w + (θ cot θ) P_⊥` when `0 < θ = dist x y < π` (`y = cos θ • x + sin θ • w`). -/
private def tangentUpperOp {N : ℕ} (x y : RoundSphere N 0 1) :
    (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ :=
  if _hyx : y = x then
    ContinuousLinearMap.id ℝ (ℝ ∙ x.coeEuc)ᗮ
  else
    let θ := dist x y
    let w_euc : Euc (N + 1) := (Real.sin θ)⁻¹ • (y.coeEuc - Real.cos θ • x.coeEuc)
    let w : (ℝ ∙ x.coeEuc)ᗮ := unitTanProj x.coeEuc w_euc
    let P_w : (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ := (innerSL ℝ w).smulRight w
    P_w + (θ * (Real.cos θ / Real.sin θ)) • (ContinuousLinearMap.id ℝ (ℝ ∙ x.coeEuc)ᗮ - P_w)

private theorem isSymmetric_tangentUpperOp {N : ℕ} (x y : RoundSphere N 0 1) :
    (tangentUpperOp x y).toLinearMap.IsSymmetric := by
  intro u₁ u₂
  dsimp only [tangentUpperOp]
  split_ifs with hyx
  · rfl
  · simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.coe_id, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_coe, id_eq,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right]
    set w := unitTanProj x.coeEuc ((Real.sin (dist x y))⁻¹ •
      (y.coeEuc - Real.cos (dist x y) • x.coeEuc))
    rw [real_inner_comm w u₁]
    ring

/-- 1D second-order upper bound for `s ↦ dist (radProj (x + s • v)) y ^ 2 / 2` along any tangent
vector `v ∈ (ℝ ∙ x.coeEuc)ᗮ` when `dist x y < π`. -/
private theorem second_order_cost_tangent_line {N : ℕ} {x y : RoundSphere N 0 1}
    (hθ_pi : dist x y < Real.pi) {V : Euc (N + 1)}
    (hV_eq : y = expSphere x (-V)) (hV_orth : ⟪x.coeEuc, V⟫ = 0) (hV_norm : ‖V‖ = dist x y)
    (v : (ℝ ∙ x.coeEuc)ᗮ) :
    (fun s : ℝ ↦ dist (radProj (x.coeEuc + s • (v : Euc (N + 1)))) y ^ 2 / 2 -
      dist x y ^ 2 / 2 - s * ⟪V, (v : Euc (N + 1))⟫ -
      s ^ 2 / 2 * ⟪tangentUpperOp x y v, v⟫) =o[𝓝 0] fun s ↦ s ^ 2 := by
  -- Auxiliary Peano Taylor lemma from `HasDerivAt f (f' s) s` near `0` and `HasDerivAt f' d₂ 0`.
  have hpeano_1d : ∀ {g g' : ℝ → ℝ} {d₂ : ℝ},
      (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt g (g' s) s) → HasDerivAt g' d₂ 0 →
      (fun s ↦ g s - g 0 - s * g' 0 - s ^ 2 / 2 * d₂) =o[𝓝 0] fun s ↦ s ^ 2 := by
    intro g g' d₂ hg_d hg'_d
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hg_d
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hg'_d) hε)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₁ hδ₂)] with s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
    rcases eq_or_ne s 0 with rfl | hs_ne
    · simp
    · let r_fn : ℝ → ℝ := fun t ↦ g t - g 0 - t * g' 0 - t ^ 2 / 2 * d₂
      have hr_d : ∀ t, |t| ≤ |s| → HasDerivAt r_fn (g' t - g' 0 - t * d₂) t := by
        intro t ht
        have ht_lt : dist t 0 < δ₁ := by
          rw [Real.dist_0_eq_abs]
          exact ht.trans_lt (hs.trans_le (min_le_left _ _))
        exact (((((hball₁ ht_lt).sub_const (g 0)).sub
          ((hasDerivAt_id' t).mul_const (g' 0))).sub
          (((hasDerivAt_pow 2 t).div_const 2).mul_const d₂)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      have hbd_r' : ∀ t, |t| ≤ |s| → |g' t - g' 0 - t * d₂| ≤ ε * |s| := by
        intro t ht
        have ht_lt : dist t 0 < δ₂ := by
          rw [Real.dist_0_eq_abs]
          exact ht.trans_lt (hs.trans_le (min_le_right _ _))
        have hb := hball₂ ht_lt
        simp only [zero_add, Real.norm_eq_abs, smul_eq_mul] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left ht hε.le)
      rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · have habs_s : |s| = -s := abs_of_neg hs_neg
        have hm_up := monotoneOn_of_deriv_nonneg (convex_Icc s 0)
          (fun t ht ↦ ((hasDerivAt_id' t).const_mul (ε * |s|) |>.add
            (hr_d t (by rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2, habs_s]⟩)))
            |>.continuousAt.continuousWithinAt)
          (fun t ht ↦ ((hasDerivAt_id' t).const_mul (ε * |s|) |>.add
            (hr_d t (by
              have ht' := interior_subset ht
              rw [abs_le]; exact ⟨by linarith [ht'.1], by linarith [ht'.2, habs_s]⟩)))
            |>.differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have ht' := interior_subset ht
            have htab : |t| ≤ |s| := by
              rw [abs_le]; exact ⟨by linarith [ht'.1], by linarith [ht'.2, habs_s]⟩
            rw [(((hasDerivAt_id' t).const_mul (ε * |s|)).add (hr_d t htab)).deriv]
            linarith [(abs_le.mp (hbd_r' t htab)).1])
        have hm_dn := monotoneOn_of_deriv_nonneg (convex_Icc s 0)
          (fun t ht ↦ ((hasDerivAt_id' t).const_mul (ε * |s|) |>.sub
            (hr_d t (by rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2, habs_s]⟩)))
            |>.continuousAt.continuousWithinAt)
          (fun t ht ↦ ((hasDerivAt_id' t).const_mul (ε * |s|) |>.sub
            (hr_d t (by
              have ht' := interior_subset ht
              rw [abs_le]; exact ⟨by linarith [ht'.1], by linarith [ht'.2, habs_s]⟩)))
            |>.differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have ht' := interior_subset ht
            have htab : |t| ≤ |s| := by
              rw [abs_le]; exact ⟨by linarith [ht'.1], by linarith [ht'.2, habs_s]⟩
            rw [(((hasDerivAt_id' t).const_mul (ε * |s|)).sub (hr_d t htab)).deriv]
            linarith [(abs_le.mp (hbd_r' t htab)).2])
        have h1 := hm_up ⟨le_rfl, hs_neg.le⟩ ⟨hs_neg.le, le_rfl⟩ hs_neg.le
        have h2 := hm_dn ⟨le_rfl, hs_neg.le⟩ ⟨hs_neg.le, le_rfl⟩ hs_neg.le
        have hr0 : r_fn 0 = 0 := by simp [r_fn]
        simp only [Pi.add_apply, Pi.sub_apply, hr0, mul_zero, add_zero, sub_zero] at h1 h2
        dsimp only [r_fn] at h1 h2
        have hsq_s : ε * |s| * (-s) = ε * s ^ 2 := by rw [habs_s]; ring
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have habs_s : |s| = s := abs_of_pos hs_pos
        have hm_up := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          (fun t ht ↦ ((hasDerivAt_id' t).const_mul (ε * |s|) |>.add
            (hr_d t (by
              rw [abs_le]; exact ⟨by linarith [ht.1, habs_s], by linarith [ht.2, habs_s]⟩)))
            |>.continuousAt.continuousWithinAt)
          (fun t ht ↦ ((hasDerivAt_id' t).const_mul (ε * |s|) |>.add
            (hr_d t (by
              have ht' := interior_subset ht
              rw [abs_le]; exact ⟨by linarith [ht'.1, habs_s], by linarith [ht'.2, habs_s]⟩)))
            |>.differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have ht' := interior_subset ht
            have htab : |t| ≤ |s| := by
              rw [abs_le]; exact ⟨by linarith [ht'.1, habs_s], by linarith [ht'.2, habs_s]⟩
            rw [(((hasDerivAt_id' t).const_mul (ε * |s|)).add (hr_d t htab)).deriv]
            linarith [(abs_le.mp (hbd_r' t htab)).1])
        have hm_dn := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          (fun t ht ↦ ((hasDerivAt_id' t).const_mul (ε * |s|) |>.sub
            (hr_d t (by
              rw [abs_le]; exact ⟨by linarith [ht.1, habs_s], by linarith [ht.2, habs_s]⟩)))
            |>.continuousAt.continuousWithinAt)
          (fun t ht ↦ ((hasDerivAt_id' t).const_mul (ε * |s|) |>.sub
            (hr_d t (by
              have ht' := interior_subset ht
              rw [abs_le]; exact ⟨by linarith [ht'.1, habs_s], by linarith [ht'.2, habs_s]⟩)))
            |>.differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have ht' := interior_subset ht
            have htab : |t| ≤ |s| := by
              rw [abs_le]; exact ⟨by linarith [ht'.1, habs_s], by linarith [ht'.2, habs_s]⟩
            rw [(((hasDerivAt_id' t).const_mul (ε * |s|)).sub (hr_d t htab)).deriv]
            linarith [(abs_le.mp (hbd_r' t htab)).2])
        have h1 := hm_up ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos.le
        have h2 := hm_dn ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos.le
        have hr0 : r_fn 0 = 0 := by simp [r_fn]
        simp only [Pi.add_apply, Pi.sub_apply, hr0, mul_zero, add_zero, sub_zero] at h1 h2
        dsimp only [r_fn] at h1 h2
        have hsq_s : ε * |s| * s = ε * s ^ 2 := by rw [habs_s]; ring
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  have hy_norm : ‖y.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp y.toSphere.2
  have hxv : ⟪x.coeEuc, (v : Euc (N + 1))⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
  have hnorm_xsv : ∀ s : ℝ, ‖x.coeEuc + s • (v : Euc (N + 1))‖ =
      Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2) := by
    intro s
    have hsq : ‖x.coeEuc + s • (v : Euc (N + 1))‖ ^ 2 = 1 + s ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, hx_norm, inner_smul_right, hxv, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rcases eq_or_ne x y with rfl | hxy
  · -- Case `y = x`: `dist (radProj (x + s • v)) x ^ 2 / 2 = arctan (s * ‖v‖) ^ 2 / 2`!
    have hV0 : V = 0 := norm_eq_zero.mp (by rw [hV_norm, dist_self])
    have hM_x : ⟪tangentUpperOp x x v, v⟫ = ‖v‖ ^ 2 := by
      simp [tangentUpperOp]
    simp only [dist_self, hV0, inner_zero_left, mul_zero, sub_zero, zero_pow two_ne_zero,
      zero_div, hM_x]
    have heq_atn : ∀ s : ℝ, dist (radProj (x.coeEuc + s • (v : Euc (N + 1)))) x ^ 2 / 2 =
        Real.arctan (s * ‖v‖) ^ 2 / 2 := by
      intro s
      have hpos : 0 < Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hzne : x.coeEuc + s • (v : Euc (N + 1)) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hnorm_xsv]; exact hpos.ne')
      rw [RoundSphere.dist_eq_mul_arccos one_pos, one_mul, sub_zero, sub_zero, inv_one, one_smul,
        one_smul]
      change (Real.arccos ⟪(radProj (x.coeEuc + s • (v : Euc (N + 1)))).coeEuc, x.coeEuc⟫) ^ 2 /
        2 = _
      rw [coeEuc_radProj_of_ne_zero hzne, hnorm_xsv, real_inner_smul_left, inner_add_left,
        real_inner_self_eq_norm_sq, hx_norm, real_inner_smul_left,
        real_inner_comm x.coeEuc (v : Euc (N + 1)), hxv]
      simp only [one_pow, mul_zero, add_zero, mul_one]
      have hcos_atn : Real.cos (Real.arctan (|s| * ‖v‖)) =
          (Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2))⁻¹ := by
        rw [Real.cos_arctan, one_div]
        congr 2
        rw [mul_pow, sq_abs]
      have hatn_nn : 0 ≤ Real.arctan (|s| * ‖v‖) := Real.arctan_nonneg.mpr (by positivity)
      have hatn_pi : Real.arctan (|s| * ‖v‖) ≤ Real.pi :=
        (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])
      rw [← hcos_atn, Real.arccos_cos hatn_nn hatn_pi]
      have hsq_eq : Real.arctan (|s| * ‖v‖) ^ 2 = Real.arctan (s * ‖v‖) ^ 2 := by
        rcases le_or_gt 0 s with hs0 | hs0
        · rw [abs_of_nonneg hs0]
        · rw [abs_of_neg hs0, neg_mul, Real.arctan_neg, neg_sq]
      rw [hsq_eq]
    simp_rw [heq_atn]
    let g : ℝ → ℝ := fun s ↦ Real.arctan (s * ‖v‖) ^ 2 / 2
    let g' : ℝ → ℝ := fun s ↦ Real.arctan (s * ‖v‖) * ‖v‖ / (1 + (s * ‖v‖) ^ 2)
    have hg_d : ∀ s, HasDerivAt g (g' s) s := fun s ↦ by
      have hm : HasDerivAt (fun r ↦ r * ‖v‖) ‖v‖ s := by
        simpa using (hasDerivAt_id' s).mul_const ‖v‖
      have hat := (Real.hasDerivAt_arctan (s * ‖v‖)).comp s hm
      refine (((hat.pow 2).div_const 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp only [g', Function.comp_apply]; ring
    have hg'_d : HasDerivAt g' (‖v‖ ^ 2) 0 := by
      have hm : HasDerivAt (fun r ↦ r * ‖v‖) ‖v‖ 0 := by
        simpa using (hasDerivAt_id' 0).mul_const ‖v‖
      have hat := ((Real.hasDerivAt_arctan ((0 : ℝ) * ‖v‖)).comp 0 hm).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      have hnum := hat.mul_const ‖v‖
      have hden := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hm.pow 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      refine ((hnum.div hden (by norm_num)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp; ring
    have hp := hpeano_1d (Eventually.of_forall hg_d) hg'_d
    simpa [g, g'] using hp
  · -- Case `y ≠ x`: `0 < θ = dist x y < π`, so `⟪radProj (x + s • v), y⟫ ∈ (-1, 1)` near `s = 0`!
    have hyx : y ≠ x := hxy.symm
    set θ := dist x y
    have hθ_pos : 0 < θ := dist_pos.mpr hxy
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_pi
    have hinner_xy : ⟪x.coeEuc, y.coeEuc⟫ = Real.cos θ := by
      have habs : |⟪x.coeEuc, y.coeEuc⟫| ≤ 1 := by
        simpa [hx_norm, hy_norm] using abs_real_inner_le_norm x.coeEuc y.coeEuc
      have hd := RoundSphere.dist_eq_mul_arccos (N := N) (c := 0) one_pos x y
      simp only [one_mul, sub_zero, inv_one, one_smul, RoundSphere.val] at hd
      change θ = Real.arccos ⟪x.coeEuc, y.coeEuc⟫ at hd
      rw [hd, Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]
    let w_euc : Euc (N + 1) := (Real.sin θ)⁻¹ • (y.coeEuc - Real.cos θ • x.coeEuc)
    have hxw : ⟪x.coeEuc, w_euc⟫ = 0 := by
      dsimp only [w_euc]
      rw [inner_smul_right, inner_sub_right, hinner_xy, inner_smul_right,
        real_inner_self_eq_norm_sq, hx_norm]; ring
    have hw_norm : ‖w_euc‖ = 1 := by
      have hsq : ‖y.coeEuc - Real.cos θ • x.coeEuc‖ ^ 2 = Real.sin θ ^ 2 := by
        rw [norm_sub_sq_real, hy_norm, norm_smul, Real.norm_eq_abs, hx_norm, mul_one, sq_abs,
          inner_smul_right, real_inner_comm x.coeEuc y.coeEuc, hinner_xy]
        linarith [Real.sin_sq_add_cos_sq θ]
      have hn : ‖y.coeEuc - Real.cos θ • x.coeEuc‖ = Real.sin θ :=
        (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp hsq
      dsimp only [w_euc]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_pos, hn,
        inv_mul_cancel₀ hsin_pos.ne']
    have hy_decomp : y.coeEuc = Real.cos θ • x.coeEuc + Real.sin θ • w_euc := by
      dsimp only [w_euc]; rw [smul_inv_smul₀ hsin_pos.ne']; abel
    have hV_w : V = -(θ • w_euc) := by
      have hexp := congrArg RoundSphere.coeEuc hV_eq
      rw [coeEuc_expSphere_of_orth x (by rw [inner_neg_right, hV_orth, neg_zero]),
        hy_decomp] at hexp
      dsimp only [expVec] at hexp
      rw [norm_neg, hV_norm, Real.sinc_of_ne_zero hθ_pos.ne', smul_neg, ← neg_smul] at hexp
      have hsub := add_left_cancel hexp
      have h1 := congrArg (-(θ / Real.sin θ) • ·) hsub
      rw [smul_smul _ _ w_euc, smul_smul _ _ V] at h1
      have hc1 : -(θ / Real.sin θ) * -(Real.sin θ / θ) = 1 := by
        field_simp [hsin_pos.ne', hθ_pos.ne']
      have hc2 : -(θ / Real.sin θ) * Real.sin θ = -θ := by
        field_simp [hsin_pos.ne']
      rw [hc1, one_smul, hc2, neg_smul] at h1
      exact h1.symm
    let a_lin : ℝ := ⟪w_euc, (v : Euc (N + 1))⟫
    let ξ : ℝ → ℝ := fun s ↦
      (Real.cos θ + s * (Real.sin θ * a_lin)) / Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2)
    have hξ0 : ξ 0 = Real.cos θ := by simp [ξ]
    have hcos_Ioo : Real.cos θ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le le_rfl hθ_pi, Real.cos_pi],
        by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_pi.le hθ_pos, Real.cos_zero]⟩
    have hξ_cont : Continuous ξ := by
      refine Continuous.div (by fun_prop) (Real.continuous_sqrt.comp (by fun_prop)) fun s ↦ ?_
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have hξ_mem : ∀ᶠ s in 𝓝 (0 : ℝ), ξ s ∈ Ioo (-1 : ℝ) 1 :=
      hξ_cont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hξ0.symm ▸ hcos_Ioo))
    let ξ' : ℝ → ℝ := fun s ↦
      ((Real.sin θ * a_lin) * (1 + s ^ 2 * ‖v‖ ^ 2) -
        (Real.cos θ + s * (Real.sin θ * a_lin)) * (s * ‖v‖ ^ 2)) /
        (Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2) * (1 + s ^ 2 * ‖v‖ ^ 2))
    have hξ_d : ∀ s, HasDerivAt ξ (ξ' s) s := fun s ↦ by
      have hp_pos : 0 < 1 + s ^ 2 * ‖v‖ ^ 2 := by positivity
      have hsq_pos : 0 < Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2) := Real.sqrt_pos.mpr hp_pos
      have hnum : HasDerivAt (fun r ↦ Real.cos θ + r * (Real.sin θ * a_lin))
          (Real.sin θ * a_lin) s :=
        (((hasDerivAt_const s (Real.cos θ)).add
          ((hasDerivAt_id' s).mul_const (Real.sin θ * a_lin))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have hden_in : HasDerivAt (fun r ↦ 1 + r ^ 2 * ‖v‖ ^ 2) (2 * s * ‖v‖ ^ 2) s :=
        (((hasDerivAt_const s (1 : ℝ)).add
          ((hasDerivAt_pow 2 s).mul_const (‖v‖ ^ 2))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [mul_assoc])
      have hden := (hden_in.sqrt hp_pos.ne').congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      refine ((hnum.div hden hsq_pos.ne').congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp only [ξ']
      have hsq_eq : Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2) ^ 2 = 1 + s ^ 2 * ‖v‖ ^ 2 :=
        Real.sq_sqrt hp_pos.le
      field_simp [hsq_pos.ne', hp_pos.ne']
      rw [hsq_eq]
    have hξ'0 : ξ' 0 = Real.sin θ * a_lin := by simp [ξ']
    have hξ'_d0 : HasDerivAt ξ' (-(Real.cos θ * ‖v‖ ^ 2)) 0 := by
      have hp1 : HasDerivAt (fun s ↦ 1 + s ^ 2 * ‖v‖ ^ 2) 0 0 :=
        (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
          ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have hp2 : HasDerivAt (fun s ↦ Real.cos θ + s * (Real.sin θ * a_lin))
          (Real.sin θ * a_lin) 0 :=
        (((hasDerivAt_const (0 : ℝ) (Real.cos θ)).add
          ((hasDerivAt_id' (0 : ℝ)).mul_const (Real.sin θ * a_lin))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have hp3 : HasDerivAt (fun s ↦ s * ‖v‖ ^ 2) (‖v‖ ^ 2) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (‖v‖ ^ 2)
      have hnum : HasDerivAt (fun s ↦ (Real.sin θ * a_lin) * (1 + s ^ 2 * ‖v‖ ^ 2) -
          (Real.cos θ + s * (Real.sin θ * a_lin)) * (s * ‖v‖ ^ 2))
          (-(Real.cos θ * ‖v‖ ^ 2)) 0 :=
        (((hp1.const_mul (Real.sin θ * a_lin)).sub (hp2.mul hp3)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have hden : HasDerivAt (fun s ↦ Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2) * (1 + s ^ 2 * ‖v‖ ^ 2))
          0 0 :=
        (((hp1.sqrt (by positivity)).mul hp1).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      refine ((hnum.div hden (by norm_num)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp
    let g : ℝ → ℝ := fun s ↦ Real.arccos (ξ s) ^ 2 / 2
    let g' : ℝ → ℝ := fun s ↦ -Real.arccos (ξ s) * ξ' s / Real.sqrt (1 - ξ s ^ 2)
    have hg_d : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt g (g' s) s := by
      filter_upwards [hξ_mem] with s hs
      have harc := (Real.hasDerivAt_arccos hs.1.ne' hs.2.ne).comp s (hξ_d s)
      refine (((harc.pow 2).div_const 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp only [g', Function.comp_apply]; ring
    have hg0 : g 0 = θ ^ 2 / 2 := by
      dsimp only [g]; rw [hξ0, Real.arccos_cos hθ_pos.le hθ_pi.le]
    have hg'0 : g' 0 = ⟪V, (v : Euc (N + 1))⟫ := by
      dsimp only [g']
      rw [hξ0, hξ'0, Real.arccos_cos hθ_pos.le hθ_pi.le, ← Real.sin_sq,
        Real.sqrt_sq hsin_pos.le, hV_w, inner_neg_left, real_inner_smul_left]
      dsimp only [a_lin]
      field_simp [hsin_pos.ne']
    have hM_val : ⟪tangentUpperOp x y v, v⟫ =
        a_lin ^ 2 + θ * (Real.cos θ / Real.sin θ) * (‖v‖ ^ 2 - a_lin ^ 2) := by
      let w_sub : (ℝ ∙ x.coeEuc)ᗮ :=
        ⟨w_euc, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hxw⟩
      have hw_proj_sub : unitTanProj x.coeEuc w_euc = w_sub :=
        unitTanProj_eq_self_of_mem hx_norm w_sub
      have hM_eq : tangentUpperOp x y = (innerSL ℝ w_sub).smulRight w_sub +
          (θ * (Real.cos θ / Real.sin θ)) •
            (ContinuousLinearMap.id ℝ _ - (innerSL ℝ w_sub).smulRight w_sub) := by
        dsimp only [tangentUpperOp]
        rw [dite_eq_right hyx]
        change (let w' := unitTanProj x.coeEuc w_euc; _) = _
        rw [hw_proj_sub]
      have hw_sub_in : ⟪w_sub, v⟫ = a_lin := rfl
      rw [hM_eq]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        hw_sub_in, inner_add_left, real_inner_smul_left, inner_sub_left,
        real_inner_self_eq_norm_sq]
      ring
    have hg'_d0 : HasDerivAt g' ⟪tangentUpperOp x y v, v⟫ 0 := by
      have harc0 : HasDerivAt (fun s ↦ -Real.arccos (ξ s)) a_lin 0 := by
        have h1 := (((Real.hasDerivAt_arccos (hξ0.symm ▸ hcos_Ioo.1.ne')
          (hξ0.symm ▸ hcos_Ioo.2.ne)).comp 0 (hξ_d 0)).neg).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
        refine h1.congr_deriv ?_
        rw [hξ0, hξ'0, ← Real.sin_sq, Real.sqrt_sq hsin_pos.le]
        field_simp [hsin_pos.ne']
      have hnum0 : HasDerivAt (fun s ↦ -Real.arccos (ξ s) * ξ' s)
          (a_lin * (Real.sin θ * a_lin) + (-θ) * -(Real.cos θ * ‖v‖ ^ 2)) 0 := by
        have hv0 : -Real.arccos (ξ 0) = -θ := by rw [hξ0, Real.arccos_cos hθ_pos.le hθ_pi.le]
        exact ((harc0.mul hξ'_d0).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [hv0, hξ'0])
      have hden0 : HasDerivAt (fun s ↦ Real.sqrt (1 - ξ s ^ 2))
          (-(Real.cos θ * a_lin)) 0 := by
        have hp_in : HasDerivAt (fun s ↦ 1 - ξ s ^ 2)
            (-(2 * Real.cos θ * (Real.sin θ * a_lin))) 0 := by
          have hsq := ((hξ_d 0).pow 2)
          rw [hξ0, hξ'0] at hsq
          exact (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hsq).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
        have h1msq : 1 - ξ 0 ^ 2 = Real.sin θ ^ 2 := by rw [hξ0, ← Real.sin_sq]
        have hs := (hp_in.sqrt (by rw [h1msq]; exact (sq_pos_of_pos hsin_pos).ne'))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        refine hs.congr_deriv ?_
        rw [h1msq, Real.sqrt_sq hsin_pos.le]
        field_simp [hsin_pos.ne']
      have hden0_val : Real.sqrt (1 - ξ 0 ^ 2) = Real.sin θ := by
        rw [hξ0, ← Real.sin_sq, Real.sqrt_sq hsin_pos.le]
      refine ((hnum0.div hden0 (by rw [hden0_val]; exact hsin_pos.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [hden0_val, hξ0, hξ'0, Real.arccos_cos hθ_pos.le hθ_pi.le, hM_val]
      field_simp [hsin_pos.ne']
      ring
    have hcost_eq_g : ∀ s : ℝ,
        dist (radProj (x.coeEuc + s • (v : Euc (N + 1)))) y ^ 2 / 2 = g s := by
      intro s
      have hp_pos : 0 < Real.sqrt (1 + s ^ 2 * ‖v‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hzne : x.coeEuc + s • (v : Euc (N + 1)) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hnorm_xsv]; exact hp_pos.ne')
      rw [RoundSphere.dist_eq_mul_arccos one_pos, one_mul, sub_zero, sub_zero, inv_one, one_smul,
        one_smul]
      change (Real.arccos ⟪(radProj (x.coeEuc + s • (v : Euc (N + 1)))).coeEuc, y.coeEuc⟫) ^ 2 /
        2 = g s
      rw [coeEuc_radProj_of_ne_zero hzne, hnorm_xsv, hy_decomp]
      dsimp only [g, ξ, a_lin]
      congr 3
      have hvx : ⟪(v : Euc (N + 1)), x.coeEuc⟫ = 0 := by rw [real_inner_comm, hxv]
      have hvw : ⟪(v : Euc (N + 1)), w_euc⟫ = ⟪w_euc, (v : Euc (N + 1))⟫ :=
        real_inner_comm w_euc (v : Euc (N + 1))
      simp only [real_inner_smul_left, inner_add_left, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hx_norm, hxw, hvx, hvw]
      field_simp [hp_pos.ne']
      ring
    simp_rw [hcost_eq_g]
    have hp := hpeano_1d hg_d hg'_d0
    simpa [hg0, hg'0] using hp

private theorem spherical_dist_le_pi_mul_chordal {N : ℕ} (a b : RoundSphere N 0 1) :
    dist a b ≤ Real.pi * ‖a.coeEuc - b.coeEuc‖ := by
  have ha1 : ‖a.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp a.toSphere.2
  have hb1 : ‖b.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp b.toSphere.2
  set θ := dist a b
  have hθ0 : 0 ≤ θ := dist_nonneg
  have hθpi : θ ≤ Real.pi := dist_unitSphere_le_pi a b
  have hinner : ⟪a.coeEuc, b.coeEuc⟫ = Real.cos θ := by
    have habs : |⟪a.coeEuc, b.coeEuc⟫| ≤ 1 := by
      simpa [ha1, hb1] using abs_real_inner_le_norm a.coeEuc b.coeEuc
    have hd := RoundSphere.dist_eq_mul_arccos (N := N) (c := 0) one_pos a b
    simp only [one_mul, sub_zero, inv_one, one_smul, RoundSphere.val] at hd
    change θ = Real.arccos ⟪a.coeEuc, b.coeEuc⟫ at hd
    rw [hd, Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]
  have hchord_sq : ‖a.coeEuc - b.coeEuc‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [norm_sub_sq_real, ha1, hb1, one_pow, hinner]
    have htwo : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [htwo, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_half_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hchord : ‖a.coeEuc - b.coeEuc‖ = 2 * Real.sin (θ / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hsin_half_nn)).mp (by rw [hchord_sq]; ring)
  have hconc := Real.mul_sin_le_sin_mul (t := θ / Real.pi) (a := Real.pi / 2)
    (div_nonneg hθ0 Real.pi_pos.le) ((div_le_one Real.pi_pos).mpr hθpi)
    (by positivity) (by linarith [Real.pi_pos])
  rw [Real.sin_pi_div_two, mul_one,
    show θ / Real.pi * (Real.pi / 2) = θ / 2 by field_simp [Real.pi_pos.ne']] at hconc
  have h1 : θ ≤ Real.sin (θ / 2) * Real.pi := (div_le_iff₀ Real.pi_pos).mp hconc
  have h2 : 0 ≤ Real.pi * Real.sin (θ / 2) := mul_nonneg Real.pi_pos.le hsin_half_nn
  rw [hchord]
  linarith

private theorem ae_differentiableAt_rad_of_lipschitz {N : ℕ} {φ : RoundSphere N 0 1 → ℝ}
    (hφ_lip : ∀ x₁ x₂ : RoundSphere N 0 1, |φ x₁ - φ x₂| ≤ Real.pi * dist x₁ x₂) :
    roundSphereMeasure N 0 1 {x : RoundSphere N 0 1 |
      DifferentiableAt ℝ (fun z ↦ φ (radProj z)) x.coeEuc}ᶜ = 0 := by
  let φ_rad : Euc (N + 1) → ℝ := fun z ↦ φ (radProj z)
  let D_diff : Set (RoundSphere N 0 1) := {x | DifferentiableAt ℝ φ_rad x.coeEuc}
  have hdiff_hom : ∀ {r : ℝ}, 0 < r → ∀ x : RoundSphere N 0 1,
      DifferentiableAt ℝ φ_rad (r • x.coeEuc) ↔ DifferentiableAt ℝ φ_rad x.coeEuc := by
    intro r hr x
    have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
    have hx_ne : x.coeEuc ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
    constructor
    · intro hdr
      have hlin : DifferentiableAt ℝ (fun w : Euc (N + 1) ↦ r • w) x.coeEuc :=
        differentiableAt_id.const_smul r
      refine (hdr.comp x.coeEuc hlin).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ne (x := (0 : Euc (N + 1)))).mem_nhds hx_ne] with w hw
      dsimp only [Function.comp_apply, φ_rad]
      exact (congrArg φ (radProj_smul_of_pos hr hw)).symm
    · intro hdx
      have hlin : DifferentiableAt ℝ (fun w : Euc (N + 1) ↦ r⁻¹ • w) (r • x.coeEuc) :=
        differentiableAt_id.const_smul r⁻¹
      have hrx_eq : r⁻¹ • (r • x.coeEuc) = x.coeEuc := inv_smul_smul₀ hr.ne' x.coeEuc
      refine ((hrx_eq ▸ hdx).comp (r • x.coeEuc) hlin).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ne (x := (0 : Euc (N + 1)))).mem_nhds (smul_ne_zero hr.ne' hx_ne)]
        with w hw
      dsimp only [Function.comp_apply, φ_rad]
      exact (congrArg φ (radProj_smul_of_pos (inv_pos.mpr hr) hw)).symm
  apply roundSphereMeasure_eq_zero_of_cone_null
  have hcover : radProj ⁻¹' D_diffᶜ ∩ Shell N ⊆
      ⋃ k : ℕ, {z ∈ Metric.ball (0 : Euc (N + 1)) 1 \ Metric.closedBall 0 ((k + 2 : ℝ)⁻¹) |
        ¬ DifferentiableAt ℝ φ_rad z} := by
    rintro z ⟨hzD, hz0, hz1⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (‖z‖⁻¹)
    refine mem_iUnion.mpr ⟨k, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · simpa using hz1
    · rw [mem_closedBall_zero_iff, not_le]
      have hk2 : ‖z‖⁻¹ < (k + 2 : ℝ) := hk.trans (by linarith)
      exact (inv_lt_comm₀ hz0 (by positivity)).mp hk2
    · intro hdz
      apply hzD
      have hzne : z ≠ 0 := norm_ne_zero_iff.mp hz0.ne'
      have hz_eq : z = ‖z‖ • (radProj z).coeEuc := by
        rw [coeEuc_radProj_of_ne_zero hzne, smul_inv_smul₀ hz0.ne']
      exact (hdiff_hom hz0 (radProj z)).mp (hz_eq ▸ hdz)
  refine measure_mono_null hcover (measure_iUnion_null fun k ↦ ?_)
  set r_k : ℝ := (k + 2 : ℝ)⁻¹
  have hr_k_pos : 0 < r_k := by dsimp only [r_k]; positivity
  set U_k := Metric.ball (0 : Euc (N + 1)) 1 \ Metric.closedBall 0 r_k
  have hUk_open : IsOpen U_k := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hlip_Uk : LipschitzOnWith ⟨2 * (Real.pi ^ 2 / r_k), by positivity⟩ φ_rad U_k := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have hz₁_gt : r_k < ‖z₁‖ := by simpa [U_k, mem_closedBall_zero_iff] using hz₁.2
    have hz₂_gt : r_k < ‖z₂‖ := by simpa [U_k, mem_closedBall_zero_iff] using hz₂.2
    have hz₁_pos : 0 < ‖z₁‖ := hr_k_pos.trans hz₁_gt
    have hz₂_pos : 0 < ‖z₂‖ := hr_k_pos.trans hz₂_gt
    have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp hz₁_pos.ne'
    have hz₂_ne : z₂ ≠ 0 := norm_ne_zero_iff.mp hz₂_pos.ne'
    have hproj_lip : ‖(radProj z₁).coeEuc - (radProj z₂).coeEuc‖ ≤
        (2 / r_k) * ‖z₁ - z₂‖ := by
      rw [coeEuc_radProj_of_ne_zero hz₁_ne, coeEuc_radProj_of_ne_zero hz₂_ne]
      have hvec : ‖z₂‖ • (‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂) =
          (‖z₂‖ - ‖z₁‖) • (‖z₁‖⁻¹ • z₁) + (z₁ - z₂) := by
        rw [smul_sub, sub_smul, smul_inv_smul₀ hz₂_pos.ne', smul_inv_smul₀ hz₁_pos.ne']
        abel
      have hu₁_norm : ‖‖z₁‖⁻¹ • z₁‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hz₁_pos,
          inv_mul_cancel₀ hz₁_pos.ne']
      have hprod : ‖z₂‖ * ‖‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂‖ ≤ 2 * ‖z₁ - z₂‖ := by
        calc ‖z₂‖ * ‖‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂‖
            = ‖‖z₂‖ • (‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hz₂_pos]
          _ = ‖(‖z₂‖ - ‖z₁‖) • (‖z₁‖⁻¹ • z₁) + (z₁ - z₂)‖ := by rw [hvec]
          _ ≤ |‖z₂‖ - ‖z₁‖| * 1 + ‖z₁ - z₂‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, Real.norm_eq_abs, hu₁_norm]
          _ ≤ ‖z₁ - z₂‖ + ‖z₁ - z₂‖ := by
              rw [mul_one, abs_sub_comm]
              exact add_le_add (abs_norm_sub_norm_le z₁ z₂) le_rfl
          _ = 2 * ‖z₁ - z₂‖ := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hr_k_pos]
      calc ‖‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂‖ * r_k
          = r_k * ‖‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂‖ := mul_comm _ _
        _ ≤ ‖z₂‖ * ‖‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂‖ :=
            mul_le_mul_of_nonneg_right hz₂_gt.le (norm_nonneg _)
        _ ≤ 2 * ‖z₁ - z₂‖ := hprod
    rw [Real.dist_eq, dist_eq_norm]
    change |φ_rad z₁ - φ_rad z₂| ≤ 2 * (Real.pi ^ 2 / r_k) * ‖z₁ - z₂‖
    calc |φ_rad z₁ - φ_rad z₂|
        ≤ Real.pi * dist (radProj z₁) (radProj z₂) := hφ_lip _ _
      _ ≤ Real.pi * (Real.pi * ‖(radProj z₁).coeEuc - (radProj z₂).coeEuc‖) :=
          mul_le_mul_of_nonneg_left (spherical_dist_le_pi_mul_chordal _ _) Real.pi_pos.le
      _ ≤ Real.pi * (Real.pi * ((2 / r_k) * ‖z₁ - z₂‖)) := by gcongr
      _ = 2 * (Real.pi ^ 2 / r_k) * ‖z₁ - z₂‖ := by ring
  obtain ⟨g_ext, hg_lip, hg_eq⟩ := hlip_Uk.extend_finite_dimension
  have hae_g : ∀ᵐ z : Euc (N + 1) ∂volume, DifferentiableAt ℝ g_ext z :=
    hg_lip.ae_differentiableAt
  refine measure_eq_zero_iff_ae_notMem.mpr (hae_g.mono fun z hdz ⟨hzU, hnd⟩ ↦ hnd ?_)
  have hev : φ_rad =ᶠ[𝓝 z] g_ext :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_k, hUk_open.mem_nhds hzU, fun w hw ↦ hg_eq hw⟩
  exact hdz.congr_of_eventuallyEq hev

private theorem alexandrov_quad_le_tangentUpperOp {N : ℕ} (hN : 2 ≤ N)
    {φ ψ : RoundSphere N 0 1 → ℝ} (hfeas : ∀ x y, φ x + ψ y ≤ dist x y ^ 2 / 2)
    {x y : RoundSphere N 0 1} (hcontact : φ x + ψ y = dist x y ^ 2 / 2)
    (hx_diff : DifferentiableAt ℝ (fun z ↦ φ (radProj z)) x.coeEuc)
    {Ω : Set (Euc (N + 1))} (hΩ_open : IsOpen Ω) (hx_Ω : x.coeEuc ∈ Ω)
    {C : ℝ} (hconv : ConvexOn ℝ Ω (fun z ↦ C * ‖z‖ ^ 2 / 2 - ‖z‖ ^ 2 * φ (radProj z)))
    {A : Euc (N + 1) →L[ℝ] Euc (N + 1)}
    (hA_exp : ∀ ε > 0, ∀ᶠ w' in 𝓝 x.coeEuc,
      ∀ p' ∈ TauCeti.subdifferential (innerₗ (Euc (N + 1)))
          (fun z ↦ if z ∈ Ω then ((C * ‖z‖ ^ 2 / 2 - ‖z‖ ^ 2 * φ (radProj z) : ℝ) : EReal)
            else ⊤) w',
        ‖p' - (∇ fun w ↦
            (if w ∈ Ω then ((C * ‖w‖ ^ 2 / 2 - ‖w‖ ^ 2 * φ (radProj w) : ℝ) : EReal)
              else ⊤).toReal) x.coeEuc - A (w' - x.coeEuc)‖ ≤ ε * ‖w' - x.coeEuc‖)
    (hgrad_x : (∇ fun w ↦
        (if w ∈ Ω then ((C * ‖w‖ ^ 2 / 2 - ‖w‖ ^ 2 * φ (radProj w) : ℝ) : EReal)
          else ⊤).toReal) x.coeEuc =
      (C - 2 * φ x) • x.coeEuc - (∇ fun z ↦ φ (radProj z)) x.coeEuc)
    {B : (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ}
    (hB_inner : ∀ u₁ u₂ : (ℝ ∙ x.coeEuc)ᗮ,
      ⟪B u₁, u₂⟫ = (C - 2 * φ x) * ⟪u₁, u₂⟫ - ⟪A u₁, (u₂ : Euc (N + 1))⟫)
    (v : (ℝ ∙ x.coeEuc)ᗮ) :
    ⟪B v, v⟫ ≤ ⟪tangentUpperOp x y v, v⟫ := by
  let G_fn : Euc (N + 1) → ℝ := fun z ↦ C * ‖z‖ ^ 2 / 2 - ‖z‖ ^ 2 * φ (radProj z)
  let f_fn : Euc (N + 1) → EReal := fun z ↦ if z ∈ Ω then (G_fn z : EReal) else ⊤
  let V_x : Euc (N + 1) := (∇ fun z ↦ φ (radProj z)) x.coeEuc
  have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  obtain ⟨hV_dist, hV_lt_pi, hy_exp⟩ := mccann_contact_eq_expSphere hN hfeas hx_diff hcontact
  have hV_orth : ⟪x.coeEuc, V_x⟫ = 0 := inner_coeEuc_gradient_rad_eq_zero hx_diff
  have hxv : ⟪x.coeEuc, (v : Euc (N + 1))⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
  have hepi : Convex ℝ {p : Euc (N + 1) × ℝ | f_fn p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv
  have hbot : ∀ z, f_fn z ≠ ⊥ := fun z ↦ TauCeti.ite_ne_bot z
  have hne_sub : ∀ᶠ w' in 𝓝 x.coeEuc,
      (TauCeti.subdifferential (innerₗ (Euc (N + 1))) f_fn w').Nonempty := by
    refine TauCeti.eventually_nonempty_subdifferential hepi hbot ?_
    filter_upwards [hΩ_open.mem_nhds hx_Ω] with w hw
    simp [f_fn, hw]
  have hT_G := TauCeti.isLittleO_of_forall_mem_subdifferential_norm_sub_le hne_sub hA_exp
  have hcost_o := second_order_cost_tangent_line (hV_dist ▸ hV_lt_pi) hy_exp hV_orth
    hV_dist.symm v
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    by_contra hnot_le
    have hlt_bad : ⟪tangentUpperOp x y v, v⟫ < ⟪B v, v⟫ := lt_of_not_ge hnot_le
    set gap := ⟪B v, v⟫ - ⟪tangentUpperOp x y v, v⟫
    have hgap_pos : 0 < gap := sub_pos.mpr hlt_bad
    have hline_cont : Continuous fun s : ℝ ↦ x.coeEuc + s • (v : Euc (N + 1)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hline_at0 : Tendsto (fun s : ℝ ↦ x.coeEuc + s • (v : Euc (N + 1))) (𝓝 0)
        (𝓝 x.coeEuc) := by
      simpa using (hline_cont.continuousAt (x := 0)).tendsto
    have hε1 : 0 < gap / (8 * ‖v‖ ^ 2) := div_pos hgap_pos (by positivity)
    have hev_G := hline_at0.eventually
      ((Asymptotics.isLittleO_iff.mp hT_G hε1).and (hΩ_open.mem_nhds hx_Ω))
    have hev_c := Asymptotics.isLittleO_iff.mp hcost_o (by positivity : 0 < gap / 8)
    set K_rem : ℝ := ‖v‖ ^ 2 * (|⟪V_x, (v : Euc (N + 1))⟫| +
      (|⟪tangentUpperOp x y v, v⟫| / 2 + gap / 8) + 1)
    have hK_rem_pos : 0 < K_rem := by positivity
    have hev_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (r < 1 ∧ r < gap / (8 * K_rem)) ∧
        (x.coeEuc + r • (v : Euc (N + 1)) ∈ Ω) ∧
        (|(f_fn (x.coeEuc + r • (v : Euc (N + 1)))).toReal - (f_fn x.coeEuc).toReal -
            ⟪(∇ fun w ↦ (f_fn w).toReal) x.coeEuc, r • (v : Euc (N + 1))⟫ -
            ⟪A (r • (v : Euc (N + 1))), r • (v : Euc (N + 1))⟫ / 2| ≤
          (gap / (8 * ‖v‖ ^ 2)) * (r ^ 2 * ‖v‖ ^ 2)) ∧
        |dist (radProj (x.coeEuc + r • (v : Euc (N + 1)))) y ^ 2 / 2 - dist x y ^ 2 / 2 -
            r * ⟪V_x, (v : Euc (N + 1))⟫ - r ^ 2 / 2 * ⟪tangentUpperOp x y v, v⟫| ≤
          (gap / 8) * r ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos
        (div_pos hgap_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hK_rem_pos))),
        nhdsWithin_le_nhds hev_G, nhdsWithin_le_nhds hev_c]
        with r ⟨hr0, hr_min⟩ ⟨hG_r, hr_Ω⟩ hc_r
      refine ⟨⟨hr_min.trans_le (min_le_left _ _), hr_min.trans_le (min_le_right _ _)⟩,
        hr_Ω, ?_, ?_⟩
      · simp only [add_sub_cancel_left] at hG_r
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs,
          abs_of_pos hr0, Submodule.norm_coe, mul_pow] at hG_r
        exact hG_r
      · rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg r)] at hc_r
        exact hc_r
    obtain ⟨r, ⟨⟨hr1, hr_K⟩, hr_Ω, hr_G, hr_c⟩, hr0⟩ :=
      (hev_pos.and self_mem_nhdsWithin).exists
    change 0 < r at hr0
    have hf_r : (f_fn (x.coeEuc + r • (v : Euc (N + 1)))).toReal =
        G_fn (x.coeEuc + r • (v : Euc (N + 1))) := by simp [f_fn, hr_Ω]
    have hf_0 : (f_fn x.coeEuc).toReal = G_fn x.coeEuc := by simp [f_fn, hx_Ω]
    have hnsq_r : ‖x.coeEuc + r • (v : Euc (N + 1))‖ ^ 2 = 1 + r ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, hx_norm, inner_smul_right, hxv, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr0, Submodule.norm_coe]; ring
    have hG0 : G_fn x.coeEuc = C / 2 - φ x := by
      dsimp only [G_fn]; rw [hx_norm, radProj_coeEuc]; ring
    have hGr_ge : C * (1 + r ^ 2 * ‖v‖ ^ 2) / 2 -
        (1 + r ^ 2 * ‖v‖ ^ 2) *
          (dist (radProj (x.coeEuc + r • (v : Euc (N + 1)))) y ^ 2 / 2 - ψ y) ≤
        G_fn (x.coeEuc + r • (v : Euc (N + 1))) := by
      dsimp only [G_fn]
      rw [hnsq_r]
      have hle := hfeas (radProj (x.coeEuc + r • (v : Euc (N + 1)))) y
      have hpos_1 : 0 ≤ 1 + r ^ 2 * ‖v‖ ^ 2 := by positivity
      nlinarith only [hle, hpos_1]
    have hquad_A : ⟪A (r • (v : Euc (N + 1))), r • (v : Euc (N + 1))⟫ / 2 =
        r ^ 2 / 2 * ((C - 2 * φ x) * ‖v‖ ^ 2 - ⟪B v, v⟫) := by
      rw [map_smul, real_inner_smul_left, inner_smul_right]
      have hb_vv := hB_inner v v
      rw [real_inner_self_eq_norm_sq] at hb_vv
      have hA_vv : ⟪A v, (v : Euc (N + 1))⟫ = (C - 2 * φ x) * ‖v‖ ^ 2 - ⟪B v, v⟫ := by
        linarith only [hb_vv]
      rw [hA_vv]; ring
    set Δ_r := dist (radProj (x.coeEuc + r • (v : Euc (N + 1)))) y ^ 2 / 2 - dist x y ^ 2 / 2
    have hφx_eq : dist x y ^ 2 / 2 - ψ y = φ x := by linarith [hcontact]
    have hcost_sub : dist (radProj (x.coeEuc + r • (v : Euc (N + 1)))) y ^ 2 / 2 - ψ y =
        φ x + Δ_r := by dsimp only [Δ_r]; linarith [hφx_eq]
    have hΔ_upper : Δ_r ≤ r * ⟪V_x, (v : Euc (N + 1))⟫ +
        r ^ 2 / 2 * ⟪tangentUpperOp x y v, v⟫ + (gap / 8) * r ^ 2 := by
      linarith [(abs_le.mp hr_c).2]
    have hΔ_abs : |Δ_r| ≤ r * (|⟪V_x, (v : Euc (N + 1))⟫| +
        (|⟪tangentUpperOp x y v, v⟫| / 2 + gap / 8)) := by
      have h2 : |Δ_r| ≤ |r * ⟪V_x, (v : Euc (N + 1))⟫| +
          |r ^ 2 / 2 * ⟪tangentUpperOp x y v, v⟫| + (gap / 8) * r ^ 2 := by
        have := abs_sub_le Δ_r (r * ⟪V_x, (v : Euc (N + 1))⟫ +
          r ^ 2 / 2 * ⟪tangentUpperOp x y v, v⟫) 0
        rw [sub_zero, sub_zero, ← sub_sub] at this
        linarith [hr_c, abs_add_le (r * ⟪V_x, (v : Euc (N + 1))⟫)
          (r ^ 2 / 2 * ⟪tangentUpperOp x y v, v⟫)]
      rw [abs_mul, abs_of_pos hr0, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2 / 2)] at h2
      have hr2_le : r ^ 2 ≤ r := by nlinarith only [hr0, hr1]
      have hm_le : r ^ 2 / 2 * |⟪tangentUpperOp x y v, v⟫| ≤
          r * (|⟪tangentUpperOp x y v, v⟫| / 2) := by
        nlinarith only [hr2_le, abs_nonneg ⟪tangentUpperOp x y v, v⟫]
      have hg_le : (gap / 8) * r ^ 2 ≤ r * (gap / 8) := by nlinarith only [hr2_le, hgap_pos]
      linarith only [h2, hm_le, hg_le]
    have hr2_Δ : r ^ 2 * ‖v‖ ^ 2 * Δ_r ≤ (gap / 8) * r ^ 2 := by
      have h1 : r ^ 2 * ‖v‖ ^ 2 * |Δ_r| ≤ r ^ 3 * K_rem := by
        calc r ^ 2 * ‖v‖ ^ 2 * |Δ_r|
            ≤ r ^ 2 * ‖v‖ ^ 2 * (r * (|⟪V_x, (v : Euc (N + 1))⟫| +
                (|⟪tangentUpperOp x y v, v⟫| / 2 + gap / 8))) :=
              mul_le_mul_of_nonneg_left hΔ_abs (by positivity)
          _ ≤ r ^ 3 * K_rem := by
              have hid : r ^ 3 * K_rem - r ^ 2 * ‖v‖ ^ 2 * (r * (|⟪V_x, (v : Euc (N + 1))⟫| +
                  (|⟪tangentUpperOp x y v, v⟫| / 2 + gap / 8))) = r ^ 3 * ‖v‖ ^ 2 := by
                dsimp only [K_rem]; ring
              have hr3v : 0 < r ^ 3 * ‖v‖ ^ 2 := by positivity
              linarith only [hid, hr3v]
      have h2 : r ^ 3 * K_rem < (gap / 8) * r ^ 2 := by
        have hrk : r * K_rem < gap / 8 :=
          (lt_div_iff₀ hK_rem_pos).mp ((div_div gap 8 K_rem).symm ▸ hr_K)
        have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
        nlinarith only [hrk, hr2_pos]
      exact ((mul_le_mul_of_nonneg_left (le_abs_self Δ_r) (by positivity)).trans h1).trans h2.le
    rw [hf_r, hf_0, hG0, hquad_A] at hr_G
    have hsimp_G : (gap / (8 * ‖v‖ ^ 2)) * (r ^ 2 * ‖v‖ ^ 2) = (gap / 8) * r ^ 2 := by
      field_simp [hvn_pos.ne']
    rw [hsimp_G] at hr_G
    have hG_upper : G_fn (x.coeEuc + r • (v : Euc (N + 1))) ≤
        (C / 2 - φ x) +
          ⟪(∇ fun w ↦ (f_fn w).toReal) x.coeEuc, r • (v : Euc (N + 1))⟫ +
          r ^ 2 / 2 * ((C - 2 * φ x) * ‖v‖ ^ 2 - ⟪B v, v⟫) + (gap / 8) * r ^ 2 := by
      linarith [(abs_le.mp hr_G).2]
    have hgrad_rv : ⟪(∇ fun w ↦ (f_fn w).toReal) x.coeEuc, r • (v : Euc (N + 1))⟫ =
        -r * ⟪V_x, (v : Euc (N + 1))⟫ := by
      change ⟪(∇ fun w ↦
          (if w ∈ Ω then ((C * ‖w‖ ^ 2 / 2 - ‖w‖ ^ 2 * φ (radProj w) : ℝ) : EReal)
            else ⊤).toReal) x.coeEuc, r • (v : Euc (N + 1))⟫ = _
      rw [hgrad_x, inner_smul_right, inner_sub_left, real_inner_smul_left, hxv, mul_zero,
        zero_sub]
      dsimp only [V_x]; ring
    rw [hgrad_rv] at hG_upper
    rw [hcost_sub] at hGr_ge
    have hexpand_low : C * (1 + r ^ 2 * ‖v‖ ^ 2) / 2 -
        (1 + r ^ 2 * ‖v‖ ^ 2) * (φ x + Δ_r) =
        (C / 2 - φ x) + r ^ 2 / 2 * ((C - 2 * φ x) * ‖v‖ ^ 2) -
          Δ_r - r ^ 2 * ‖v‖ ^ 2 * Δ_r := by ring
    rw [hexpand_low] at hGr_ge
    have hcomb : gap / 2 * r ^ 2 ≤ (3 * gap / 8) * r ^ 2 := by
      dsimp only [gap]
      linarith only [hGr_ge, hG_upper, hΔ_upper, hr2_Δ]
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
    nlinarith only [hcomb, hr2_pos, hgap_pos]

/-- **Global Alexandrov Regularity Set on `RoundSphere N 0 1` (`2 ≤ N`)**: for any Kantorovich dual
potentials `(φ, ψ)` with `φ x = ⨅ y, (dist x y ^ 2 / 2 - ψ y)` and `ψ` continuous, there exists a
Borel set `S₀ ⊆ RoundSphere N 0 1` of full `roundSphereMeasure N 0 1` measure and an operator field
`D_V : RoundSphere N 0 1 → (Euc (N + 1) →L[ℝ] Euc (N + 1))` such that at every `x ∈ S₀`:
1. `DifferentiableAt ℝ (φ ∘ radProj) x.coeEuc`,
2. `HasFDerivWithinAt (fun w ↦ (∇ (φ ∘ radProj)) (radProj w).coeEuc) (D_V x) (coeEuc '' S₀)
   x.coeEuc`,
3. for every `h ∈ (ℝ ∙ x.coeEuc)ᗮ`, `⟪x.coeEuc, D_V x h⟫ = -⟪(∇ (φ ∘ radProj)) x.coeEuc, h⟫`,
4. `B x := P_{xᗮ} ∘ D_V x ∘ ι_{xᗮ}` is symmetric on `(ℝ ∙ x.coeEuc)ᗮ`, and for every `y` in the
   contact set `{y | φ x + ψ y = dist x y ^ 2 / 2}`, `(tangentUpperOp x y - B x).IsPositive`. -/
private theorem exists_alexandrov_regularity_set {N : ℕ} (hN : 2 ≤ N)
    {φ ψ : RoundSphere N 0 1 → ℝ}
    (hfeas : ∀ x y, φ x + ψ y ≤ dist x y ^ 2 / 2)
    (hφ_eq : ∀ x, φ x = ⨅ y, (dist x y ^ 2 / 2 - ψ y))
    (hψ_cont : Continuous ψ) :
    let φ_rad : Euc (N + 1) → ℝ := fun z ↦ φ (radProj z)
    let V : RoundSphere N 0 1 → Euc (N + 1) := fun x ↦ (∇ φ_rad) x.coeEuc
    ∃ (S₀ : Set (RoundSphere N 0 1))
      (D_V : RoundSphere N 0 1 → (Euc (N + 1) →L[ℝ] Euc (N + 1))),
      MeasurableSet S₀ ∧ roundSphereMeasure N 0 1 S₀ᶜ = 0 ∧
      (∀ x ∈ S₀, DifferentiableAt ℝ φ_rad x.coeEuc) ∧
      (∀ x ∈ S₀, HasFDerivWithinAt (fun w ↦ V (radProj w)) (D_V x)
        (RoundSphere.coeEuc '' S₀) x.coeEuc) ∧
      (∀ x ∈ S₀, ∀ h : (ℝ ∙ x.coeEuc)ᗮ, ⟪x.coeEuc, D_V x h⟫ = -⟪V x, h⟫) ∧
      ∀ x ∈ S₀,
        let B := (unitTanProj x.coeEuc).comp (D_V x |>.comp (ℝ ∙ x.coeEuc)ᗮ.subtypeL)
        B.toLinearMap.IsSymmetric ∧
          ∀ y : RoundSphere N 0 1, φ x + ψ y = dist x y ^ 2 / 2 →
            (tangentUpperOp x y - B).toLinearMap.IsPositive := by
  intro φ_rad V
  -- Step 1: `φ` is `π`-Lipschitz and continuous; `K_contact` is compact and projects onto `univ`.
  have hφ_lip : ∀ x₁ x₂ : RoundSphere N 0 1, |φ x₁ - φ x₂| ≤ Real.pi * dist x₁ x₂ := by
    have hle : ∀ x₁ x₂ : RoundSphere N 0 1, φ x₁ - φ x₂ ≤ Real.pi * dist x₁ x₂ := by
      intro x₁ x₂
      have hle_y : ∀ y, φ x₁ - Real.pi * dist x₁ x₂ ≤ dist x₂ y ^ 2 / 2 - ψ y := by
        intro y
        have h1 : φ x₁ ≤ dist x₁ y ^ 2 / 2 - ψ y := by linarith [hfeas x₁ y]
        have hd1 : dist x₁ y ≤ Real.pi := dist_unitSphere_le_pi x₁ y
        have hd2 : dist x₂ y ≤ Real.pi := dist_unitSphere_le_pi x₂ y
        have htri : dist x₁ y - dist x₂ y ≤ dist x₁ x₂ :=
          sub_le_iff_le_add.mpr (dist_triangle x₁ x₂ y)
        have hsum : 0 ≤ dist x₁ y + dist x₂ y ∧ dist x₁ y + dist x₂ y ≤ 2 * Real.pi :=
          ⟨add_nonneg dist_nonneg dist_nonneg, by linarith⟩
        have hprod : (dist x₁ y - dist x₂ y) * (dist x₁ y + dist x₂ y) ≤
            dist x₁ x₂ * (2 * Real.pi) := by
          rcases le_or_gt 0 (dist x₁ y - dist x₂ y) with hnn | hneg
          · exact mul_le_mul htri hsum.2 hsum.1 dist_nonneg
          · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg.le hsum.1) (by positivity)
        linarith [show dist x₁ y ^ 2 / 2 - dist x₂ y ^ 2 / 2 =
          (dist x₁ y - dist x₂ y) * (dist x₁ y + dist x₂ y) / 2 by ring]
      have : Nonempty (RoundSphere N 0 1) := RoundSphere.nonempty_of_nonneg zero_le_one
      linarith [hφ_eq x₂ ▸ le_ciInf hle_y]
    exact fun x₁ x₂ ↦ abs_sub_le_iff.mpr ⟨hle x₁ x₂, dist_comm x₁ x₂ ▸ hle x₂ x₁⟩
  have hφ_cont : Continuous φ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨Real.pi, Real.pi_pos.le⟩) fun x₁ x₂ ↦ by
      rw [Real.dist_eq]
      exact hφ_lip x₁ x₂).continuous
  have : Nonempty (RoundSphere N 0 1) := RoundSphere.nonempty_of_nonneg zero_le_one
  obtain ⟨M_ψ_raw, hM_ψ_raw⟩ := isCompact_univ.bddAbove_image
    (continuous_norm.comp hψ_cont).continuousOn
  set M_ψ : ℝ := max M_ψ_raw 0
  have hM_ψ_nn : 0 ≤ M_ψ := le_max_right _ _
  have hψ_bound : ∀ y, |ψ y| ≤ M_ψ := fun y ↦
    (hM_ψ_raw ⟨y, mem_univ y, rfl⟩).trans (le_max_left _ _)
  have hexists_contact : ∀ x : RoundSphere N 0 1, ∃ y : RoundSphere N 0 1,
      φ x + ψ y = dist x y ^ 2 / 2 := by
    intro x
    have hc : Continuous fun y : RoundSphere N 0 1 ↦ dist x y ^ 2 / 2 - ψ y :=
      (((continuous_const.dist continuous_id).pow 2).div_const 2).sub hψ_cont
    obtain ⟨y, -, hy_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    refine ⟨y, ?_⟩
    have hle : φ x ≤ dist x y ^ 2 / 2 - ψ y := by linarith [hfeas x y]
    have hge : dist x y ^ 2 / 2 - ψ y ≤ φ x := by
      rw [hφ_eq x]
      exact le_ciInf fun y' ↦ hy_min (mem_univ y')
    linarith
  let K_contact : Set (RoundSphere N 0 1 × RoundSphere N 0 1) :=
    {p | φ p.1 + ψ p.2 = dist p.1 p.2 ^ 2 / 2}
  have hK_compact : IsCompact K_contact :=
    (isClosed_eq ((hφ_cont.comp continuous_fst).add (hψ_cont.comp continuous_snd))
      (((continuous_fst.dist continuous_snd).pow 2).div_const 2)).isCompact
  have hK_nonempty : K_contact.Nonempty := by
    let x₀ : RoundSphere N 0 1 := Classical.arbitrary _
    obtain ⟨y₀, hy₀⟩ := hexists_contact x₀
    exact ⟨(x₀, y₀), hy₀⟩
  -- Step 2: Rademacher a.e. differentiability of `φ_rad` on `RoundSphere N 0 1`.
  let D_diff : Set (RoundSphere N 0 1) := {x | DifferentiableAt ℝ φ_rad x.coeEuc}
  have hD_diff_compl_null : roundSphereMeasure N 0 1 D_diffᶜ = 0 :=
    ae_differentiableAt_rad_of_lipschitz hφ_lip
  -- Step 3: Local `2`-homogeneous semi-concavity on an open convex cone around every `x₀ ∈ D_diff`.
  have hexists_cone_convex : ∀ x₀ ∈ D_diff, ∃ c₀ ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ConvexOn ℝ (coneSet x₀.coeEuc c₀) (fun z ↦ C * ‖z‖ ^ 2 / 2 - ‖z‖ ^ 2 * φ_rad z) := by
    intro x₀ hx₀_diff
    let sep_fn : RoundSphere N 0 1 × RoundSphere N 0 1 → ℝ :=
      fun p ↦ dist p.1 x₀ + (1 + ⟪p.1.coeEuc, p.2.coeEuc⟫)
    have hsep_cont : Continuous sep_fn :=
      (continuous_fst.dist continuous_const).add
        (continuous_const.add
          ((RoundSphere.continuous_toSphere.subtype_val.comp continuous_fst).inner
            (RoundSphere.continuous_toSphere.subtype_val.comp continuous_snd)))
    obtain ⟨p_min, hp_min_K, hp_min_le⟩ :=
      hK_compact.exists_isMinOn hK_nonempty hsep_cont.continuousOn
    have hm_pos : 0 < sep_fn p_min := by
      dsimp only [sep_fn]
      have hp1_norm : ‖p_min.1.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp p_min.1.toSphere.2
      have hp2_norm : ‖p_min.2.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp p_min.2.toSphere.2
      have h1_nn : 0 ≤ 1 + ⟪p_min.1.coeEuc, p_min.2.coeEuc⟫ := by
        have habs : |⟪p_min.1.coeEuc, p_min.2.coeEuc⟫| ≤ 1 := by
          simpa [hp1_norm, hp2_norm] using abs_real_inner_le_norm p_min.1.coeEuc p_min.2.coeEuc
        linarith [(abs_le.mp habs).1]
      rcases eq_or_ne p_min.1 x₀ with hx_eq | hx_ne
      · have hcontact_x₀ : φ x₀ + ψ p_min.2 = dist x₀ p_min.2 ^ 2 / 2 := hx_eq ▸ hp_min_K
        obtain ⟨hd_eq, hlt_pi, -⟩ := mccann_contact_eq_expSphere hN hfeas hx₀_diff hcontact_x₀
        have hd_lt : dist x₀ p_min.2 < Real.pi := hd_eq ▸ hlt_pi
        have hx₀_norm : ‖x₀.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x₀.toSphere.2
        have hin_cos : ⟪x₀.coeEuc, p_min.2.coeEuc⟫ = Real.cos (dist x₀ p_min.2) := by
          have habs : |⟪x₀.coeEuc, p_min.2.coeEuc⟫| ≤ 1 := by
            simpa [hx₀_norm, hp2_norm] using abs_real_inner_le_norm x₀.coeEuc p_min.2.coeEuc
          have hd := RoundSphere.dist_eq_mul_arccos (N := N) (c := 0) one_pos x₀ p_min.2
          simp only [one_mul, sub_zero, inv_one, one_smul, RoundSphere.val] at hd
          change dist x₀ p_min.2 = Real.arccos ⟪x₀.coeEuc, p_min.2.coeEuc⟫ at hd
          rw [hd, Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]
        have hcos_gt : -1 < Real.cos (dist x₀ p_min.2) := by
          rw [← Real.cos_pi]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi dist_nonneg le_rfl hd_lt
        rw [hx_eq, dist_self, zero_add, hin_cos]
        linarith
      · exact add_pos_of_pos_of_nonneg (dist_pos.mpr hx_ne) h1_nn
    set δ : ℝ := min (sep_fn p_min / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hm_pos) (by norm_num)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    set c₀ : ℝ := 1 - δ ^ 2 / 128
    have hc₀_Ioo : c₀ ∈ Ioo (0 : ℝ) 1 := by
      dsimp only [c₀]
      constructor
      · have : δ ^ 2 ≤ 1 / 4 := by nlinarith
        linarith
      · linarith [sq_pos_of_pos hδ_pos]
    -- Every `z ∈ coneSet x₀.coeEuc c₀` has `‖(radProj z).coeEuc - x₀.coeEuc‖ < δ / 8` and
    -- `dist (radProj z) x₀ < δ`.
    have hcone_close : ∀ z ∈ coneSet x₀.coeEuc c₀,
        ‖(radProj z).coeEuc - x₀.coeEuc‖ < δ / 8 ∧ dist (radProj z) x₀ < δ := by
      intro z hz
      have hzne : z ≠ 0 := ne_zero_of_mem_coneSet hc₀_Ioo.1 hz
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      have hu_norm : ‖(radProj z).coeEuc‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (radProj z).toSphere.2
      have hx₀_norm : ‖x₀.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x₀.toSphere.2
      have hin_gt : c₀ < ⟪(radProj z).coeEuc, x₀.coeEuc⟫ := by
        rw [coeEuc_radProj_of_ne_zero hzne, real_inner_smul_left]
        exact (lt_inv_mul_iff₀ hz_pos).mpr (mul_comm c₀ ‖z‖ ▸ hz)
      have hsq_lt : ‖(radProj z).coeEuc - x₀.coeEuc‖ ^ 2 < (δ / 8) ^ 2 := by
        rw [norm_sub_sq_real, hu_norm, hx₀_norm]
        dsimp only [c₀] at hin_gt
        linarith
      have hchord_lt : ‖(radProj z).coeEuc - x₀.coeEuc‖ < δ / 8 := by
        nlinarith [norm_nonneg ((radProj z).coeEuc - x₀.coeEuc)]
      refine ⟨hchord_lt, ?_⟩
      calc dist (radProj z) x₀ ≤ Real.pi * ‖(radProj z).coeEuc - x₀.coeEuc‖ :=
            spherical_dist_le_pi_mul_chordal _ _
        _ ≤ 4 * ‖(radProj z).coeEuc - x₀.coeEuc‖ :=
            mul_le_mul_of_nonneg_right Real.pi_le_four (norm_nonneg _)
        _ < δ := by linarith
    obtain ⟨C, hC_pos, hC_conv⟩ :=
      exists_const_convexOn_cone_cost x₀.coeEuc hc₀_Ioo.1 (half_pos hδ_pos) hM_ψ_nn
    refine ⟨c₀, hc₀_Ioo, C, hC_pos, convex_coneSet x₀.coeEuc hc₀_Ioo.1, ?_⟩
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    set z := a • z₁ + b • z₂
    have hz_mem : z ∈ coneSet x₀.coeEuc c₀ :=
      (convex_coneSet x₀.coeEuc hc₀_Ioo.1) hz₁ hz₂ ha hb hab
    obtain ⟨y', hy'_cont⟩ := hexists_contact (radProj z)
    have hy'_den : ∀ w ∈ coneSet x₀.coeEuc c₀,
        δ / 2 ≤ 1 + ⟪(radProj w).coeEuc, y'.coeEuc⟫ := by
      intro w hw
      obtain ⟨hz_ch, hz_d⟩ := hcone_close z hz_mem
      obtain ⟨hw_ch, _⟩ := hcone_close w hw
      have hsep_ge : 2 * δ ≤ dist (radProj z) x₀ + (1 + ⟪(radProj z).coeEuc, y'.coeEuc⟫) := by
        have h1 : sep_fn p_min ≤ sep_fn (radProj z, y') := hp_min_le hy'_cont
        have h2 : δ ≤ sep_fn p_min / 2 := min_le_left _ _
        dsimp only [sep_fn] at h1
        linarith
      have h1_z : δ < 1 + ⟪(radProj z).coeEuc, y'.coeEuc⟫ := by linarith
      have hy'_norm : ‖y'.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp y'.toSphere.2
      have hdiff_in : |⟪(radProj w).coeEuc - (radProj z).coeEuc, y'.coeEuc⟫| < δ / 4 := by
        calc |⟪(radProj w).coeEuc - (radProj z).coeEuc, y'.coeEuc⟫|
            ≤ ‖(radProj w).coeEuc - (radProj z).coeEuc‖ * 1 := by
              simpa [hy'_norm] using abs_real_inner_le_norm _ y'.coeEuc
          _ ≤ (‖(radProj w).coeEuc - x₀.coeEuc‖ + ‖x₀.coeEuc - (radProj z).coeEuc‖) * 1 := by
              gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < (δ / 8 + δ / 8) * 1 := by
              rw [norm_sub_rev x₀.coeEuc]
              linarith
          _ = δ / 4 := by ring
      have hin_eq : 1 + ⟪(radProj w).coeEuc, y'.coeEuc⟫ =
          (1 + ⟪(radProj z).coeEuc, y'.coeEuc⟫) +
            ⟪(radProj w).coeEuc - (radProj z).coeEuc, y'.coeEuc⟫ := by
        rw [inner_sub_left]; ring
      linarith [(abs_lt.mp hdiff_in).1]
    have hconv_y' := (hC_conv y' (ψ y') (hψ_bound y') hy'_den).2 hz₁ hz₂ ha hb hab
    simp only [smul_eq_mul] at hconv_y' ⊢
    have hφ_z : φ_rad z = dist (radProj z) y' ^ 2 / 2 - ψ y' := by dsimp only [φ_rad]; linarith
    have hφ_z₁ : φ_rad z₁ ≤ dist (radProj z₁) y' ^ 2 / 2 - ψ y' := by
      dsimp only [φ_rad]; linarith [hfeas (radProj z₁) y']
    have hφ_z₂ : φ_rad z₂ ≤ dist (radProj z₂) y' ^ 2 / 2 - ψ y' := by
      dsimp only [φ_rad]; linarith [hfeas (radProj z₂) y']
    have hg₁ : C * ‖z₁‖ ^ 2 / 2 - ‖z₁‖ ^ 2 * (dist (radProj z₁) y' ^ 2 / 2 - ψ y') ≤
        C * ‖z₁‖ ^ 2 / 2 - ‖z₁‖ ^ 2 * φ_rad z₁ := by
      nlinarith [sq_nonneg ‖z₁‖]
    have hg₂ : C * ‖z₂‖ ^ 2 / 2 - ‖z₂‖ ^ 2 * (dist (radProj z₂) y' ^ 2 / 2 - ψ y') ≤
        C * ‖z₂‖ ^ 2 / 2 - ‖z₂‖ ^ 2 * φ_rad z₂ := by
      nlinarith [sq_nonneg ‖z₂‖]
    dsimp only [z] at hφ_z
    rw [hφ_z]
    nlinarith
  -- Step 4: Countable basis of open convex cones covering `D_diff` + Alexandrov theorem on each.
  let seqPt : ℕ → RoundSphere N 0 1 := TopologicalSpace.denseSeq (RoundSphere N 0 1)
  have hdense_pt : DenseRange seqPt := TopologicalSpace.denseRange_denseSeq (RoundSphere N 0 1)
  let c_param : ℕ → ℝ := fun m ↦ 1 - (m + 2 : ℝ)⁻¹
  have hc_param_Ioo : ∀ m : ℕ, c_param m ∈ Ioo (0 : ℝ) 1 := fun m ↦ by
    dsimp only [c_param]
    have hm2 : (2 : ℝ) ≤ m + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hinv_le : (m + 2 : ℝ)⁻¹ ≤ 1 / 2 :=
      one_div (m + 2 : ℝ) ▸ one_div_le_one_div_of_le two_pos hm2
    exact ⟨by linarith, by linarith [show (0 : ℝ) < (m + 2 : ℝ)⁻¹ by positivity]⟩
  let Ω_idx : ℕ → Set (Euc (N + 1)) := fun k ↦
    coneSet (seqPt k.unpair.1).coeEuc (c_param k.unpair.2)
  let P_conv : ℕ → Prop := fun k ↦
    ∃ C > 0, ConvexOn ℝ (Ω_idx k) (fun z ↦ C * ‖z‖ ^ 2 / 2 - ‖z‖ ^ 2 * φ_rad z)
  have hcover_D_diff : ∀ x₀ ∈ D_diff, ∃ k : ℕ, P_conv k ∧ x₀.coeEuc ∈ Ω_idx k := by
    intro x₀ hx₀
    obtain ⟨c₀, hc₀_Ioo, C, hC_pos, hC_conv⟩ := hexists_cone_convex x₀ hx₀
    obtain ⟨m, hm_gt⟩ := exists_nat_gt ((4 / (1 - c₀)))
    have h1mc₀ : 0 < 1 - c₀ := sub_pos.mpr hc₀_Ioo.2
    have hinv_lt : (m + 2 : ℝ)⁻¹ < (1 - c₀) / 4 := by
      have hm2 : 4 / (1 - c₀) < m + 2 := hm_gt.trans (by linarith)
      rw [div_lt_iff₀ h1mc₀] at hm2
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      linarith
    have hinv_pos : 0 < (m + 2 : ℝ)⁻¹ := by positivity
    obtain ⟨_, ⟨p, rfl⟩, hp_dist⟩ :=
      Metric.mem_closure_iff.mp (hdense_pt x₀) ((m + 2 : ℝ)⁻¹) hinv_pos
    have hp_chord : ‖(seqPt p).coeEuc - x₀.coeEuc‖ < (m + 2 : ℝ)⁻¹ := by
      have hle := RoundSphere.chordal_dist_le_dist one_pos x₀ (seqPt p)
      change ‖x₀.coeEuc - (seqPt p).coeEuc‖ ≤ dist x₀ (seqPt p) at hle
      rw [norm_sub_rev]
      exact hle.trans_lt hp_dist
    let k := Nat.pair p m
    have hk1 : k.unpair.1 = p := congrArg Prod.fst (Nat.unpair_pair p m)
    have hk2 : k.unpair.2 = m := congrArg Prod.snd (Nat.unpair_pair p m)
    have hx₀_in : x₀.coeEuc ∈ Ω_idx k := by
      dsimp only [Ω_idx, coneSet, c_param]
      rw [hk1, hk2, mem_ofPred_eq]
      have hx₀_1 : ‖x₀.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x₀.toSphere.2
      have hp_1 : ‖(seqPt p).coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp (seqPt p).toSphere.2
      rw [hx₀_1, mul_one]
      have hsq : ‖(seqPt p).coeEuc - x₀.coeEuc‖ ^ 2 =
          2 - 2 * ⟪x₀.coeEuc, (seqPt p).coeEuc⟫ := by
        rw [norm_sub_sq_real, hp_1, hx₀_1, real_inner_comm]; ring
      have hlt_1 : (m + 2 : ℝ)⁻¹ < 1 := by
        have : (2 : ℝ) ≤ m + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        exact inv_lt_one_of_one_lt₀ (by linarith)
      have hsq_lt : ‖(seqPt p).coeEuc - x₀.coeEuc‖ ^ 2 < 2 * (m + 2 : ℝ)⁻¹ := by
        nlinarith [norm_nonneg ((seqPt p).coeEuc - x₀.coeEuc)]
      linarith
    have hsub_cone : Ω_idx k ⊆ coneSet x₀.coeEuc c₀ := by
      intro z hz
      dsimp only [Ω_idx, coneSet, c_param] at hz ⊢
      rw [hk1, hk2, mem_ofPred_eq] at hz
      rw [mem_ofPred_eq]
      have hin_diff : |⟪z, x₀.coeEuc - (seqPt p).coeEuc⟫| ≤ ‖z‖ * (m + 2 : ℝ)⁻¹ := by
        calc |⟪z, x₀.coeEuc - (seqPt p).coeEuc⟫|
            ≤ ‖z‖ * ‖x₀.coeEuc - (seqPt p).coeEuc‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖z‖ * (m + 2 : ℝ)⁻¹ := by
              rw [norm_sub_rev]
              exact mul_le_mul_of_nonneg_left hp_chord.le (norm_nonneg z)
      have hin_split : ⟪z, x₀.coeEuc⟫ =
          ⟪z, (seqPt p).coeEuc⟫ + ⟪z, x₀.coeEuc - (seqPt p).coeEuc⟫ := by
        rw [inner_sub_right]; ring
      have hz_pos : 0 < ‖z‖ :=
        norm_pos_iff.mpr (ne_zero_of_mem_coneSet (hc_param_Ioo m).1 hz)
      have hc₀_lt : c₀ < 1 - 2 * (m + 2 : ℝ)⁻¹ := by linarith
      have hmul_lt : c₀ * ‖z‖ < (1 - 2 * (m + 2 : ℝ)⁻¹) * ‖z‖ :=
        mul_lt_mul_of_pos_right hc₀_lt hz_pos
      linarith [(abs_le.mp hin_diff).1]
    exact ⟨k, ⟨C, hC_pos, hC_conv.subset hsub_cone (convex_coneSet _ (hc_param_Ioo _).1)⟩, hx₀_in⟩
  -- Choose `C_sel` for each `k` (`1` if `¬ P_conv k`).
  obtain ⟨C_sel, hC_sel⟩ : ∃ C_sel : ℕ → ℝ,
      ∀ k, P_conv k → 0 < C_sel k ∧
        ConvexOn ℝ (Ω_idx k) (fun z ↦ C_sel k * ‖z‖ ^ 2 / 2 - ‖z‖ ^ 2 * φ_rad z) :=
    ⟨fun k ↦ if hk : P_conv k then Classical.choose hk else 1, fun k hk ↦ by
      dsimp only; rw [dite_eq_left hk]; exact Classical.choose_spec hk⟩
  let G_sel : ℕ → Euc (N + 1) → ℝ := fun k z ↦
    C_sel k * ‖z‖ ^ 2 / 2 - ‖z‖ ^ 2 * φ_rad z
  let f_sel : ℕ → Euc (N + 1) → EReal := fun k z ↦
    if z ∈ Ω_idx k then (G_sel k z : EReal) else ⊤
  let AlexAt : ℕ → Euc (N + 1) → Prop := fun k z ↦
    ∃ A : Euc (N + 1) →L[ℝ] Euc (N + 1), A.IsPositive ∧
      ∀ ε > 0, ∀ᶠ w' in 𝓝 z, ∀ p' ∈ TauCeti.subdifferential (innerₗ (Euc (N + 1))) (f_sel k) w',
        ‖p' - (∇ fun w ↦ (f_sel k w).toReal) z - A (w' - z)‖ ≤ ε * ‖w' - z‖
  have hAlex_compl_vol_null : ∀ k : ℕ, P_conv k →
      volume {z ∈ Ω_idx k | ¬ AlexAt k z} = 0 := by
    intro k hk
    have hconv_k : ConvexOn ℝ (Ω_idx k) (G_sel k) := (hC_sel k hk).2
    have hepi : Convex ℝ {p : Euc (N + 1) × ℝ | f_sel k p.1 ≤ (p.2 : EReal)} :=
      TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv_k
    have hbot : ∀ z, f_sel k z ≠ ⊥ := fun z ↦ TauCeti.ite_ne_bot z
    have hae := TauCeti.ae_existsUnique_isPositive_forall_mem_subdifferential_norm_sub_le
      (μ := volume) hepi hbot
    refine measure_eq_zero_iff_ae_notMem.mpr (hae.mono fun z hz ⟨hzΩ, hnot⟩ ↦ hnot ?_)
    obtain ⟨A, hA_prop, -⟩ := hz (by simp [f_sel, hzΩ])
    exact ⟨A, hA_prop⟩
  let S_alex_raw : Set (RoundSphere N 0 1) :=
    {x ∈ D_diff | ∃ k : ℕ, P_conv k ∧ x.coeEuc ∈ Ω_idx k ∧ AlexAt k x.coeEuc}
  have hS_alex_compl_null : roundSphereMeasure N 0 1 S_alex_rawᶜ = 0 := by
    have hsub_compl : S_alex_rawᶜ ⊆ D_diffᶜ ∪ (D_diff \ S_alex_raw) := by
      intro x hx
      by_cases hxD : x ∈ D_diff
      · exact Or.inr ⟨hxD, hx⟩
      · exact Or.inl hxD
    refine measure_mono_null hsub_compl (measure_union_null hD_diff_compl_null ?_)
    apply roundSphereMeasure_eq_zero_of_cone_null
    have hcone_sub : radProj ⁻¹' (D_diff \ S_alex_raw) ∩ Shell N ⊆
        ⋃ k : ℕ, if P_conv k then {z ∈ Ω_idx k | ¬ AlexAt k z} else ∅ := by
      rintro z ⟨⟨hzD, hz_notS⟩, hz0, _⟩
      obtain ⟨k, hk_conv, hx_in_Ω⟩ := hcover_D_diff (radProj z) hzD
      refine mem_iUnion.mpr ⟨k, ?_⟩
      rw [ite_eq_left hk_conv]
      have hzne : z ≠ 0 := norm_ne_zero_iff.mp hz0.ne'
      have hz_eq : z = ‖z‖ • (radProj z).coeEuc := by
        rw [coeEuc_radProj_of_ne_zero hzne, smul_inv_smul₀ hz0.ne']
      have hz_in_Ω : z ∈ Ω_idx k :=
        hz_eq ▸ smul_mem_coneSet hz0 hx_in_Ω
      refine ⟨hz_in_Ω, fun ⟨A, hA_pos, hA_exp⟩ ↦ hz_notS ⟨hzD, k, hk_conv, hx_in_Ω, A, hA_pos, ?_⟩⟩
      have hG_hom : ∀ {r : ℝ}, 0 < r → ∀ w ∈ Ω_idx k, G_sel k (r • w) = r ^ 2 * G_sel k w := by
        intro r hr w hw
        have hw_ne : w ≠ 0 := ne_zero_of_mem_coneSet (hc_param_Ioo _).1 hw
        dsimp only [G_sel, φ_rad]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, radProj_smul_of_pos hr hw_ne]
        ring
      exact alexandrov_smul_of_two_homogeneous (isOpen_coneSet _ _)
        (fun {_} hr {_} hw ↦ smul_mem_coneSet hr hw) hG_hom hz0 hx_in_Ω (hz_eq ▸ hA_exp)
    refine measure_mono_null hcone_sub (measure_iUnion_null fun k ↦ ?_)
    by_cases hk : P_conv k
    · rw [ite_eq_left hk]; exact hAlex_compl_vol_null k hk
    · simp [hk]
  -- Define Borel `S₀ := (toMeasurable (roundSphereMeasure N 0 1) S_alex_rawᶜ)ᶜ`.
  let S₀ : Set (RoundSphere N 0 1) :=
    (toMeasurable (roundSphereMeasure N 0 1) S_alex_rawᶜ)ᶜ
  have hS₀_meas : MeasurableSet S₀ := (measurableSet_toMeasurable _ _).compl
  have hS₀_compl_null : roundSphereMeasure N 0 1 S₀ᶜ = 0 := by
    dsimp only [S₀]
    rw [compl_compl, measure_toMeasurable]
    exact hS_alex_compl_null
  have hS₀_sub : S₀ ⊆ S_alex_raw :=
    compl_subset_comm.mp (subset_toMeasurable _ _)
  -- Shared gradient formula for `(f_sel k ·).toReal` at any `u ∈ D_diff` with `u.coeEuc ∈ Ω_idx k`.
  have hgrad_G_unit : ∀ {k : ℕ}, P_conv k → ∀ {u : RoundSphere N 0 1},
      u ∈ D_diff → u.coeEuc ∈ Ω_idx k →
        HasGradientAt (fun w ↦ (f_sel k w).toReal)
          ((C_sel k - 2 * φ u) • u.coeEuc - V u) u.coeEuc ∧
        ((C_sel k - 2 * φ u) • u.coeEuc - V u) ∈
          TauCeti.subdifferential (innerₗ (Euc (N + 1))) (f_sel k) u.coeEuc := by
    intro k hk_conv u huD huΩ
    have hΩ_open : IsOpen (Ω_idx k) := isOpen_coneSet _ _
    have hconv_k : ConvexOn ℝ (Ω_idx k) (G_sel k) := (hC_sel k hk_conv).2
    have hepi_k : Convex ℝ {p : Euc (N + 1) × ℝ | f_sel k p.1 ≤ (p.2 : EReal)} :=
      TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv_k
    have hbot_k : ∀ z, f_sel k z ≠ ⊥ := fun z ↦ TauCeti.ite_ne_bot z
    have hnsq := hasFDerivAt_norm_sq_real u.coeEuc
    have hφ_fd : HasFDerivAt φ_rad (innerSL ℝ (V u)) u.coeEuc :=
      huD.hasGradientAt.hasFDerivAt
    have hG_fd : HasFDerivAt (G_sel k)
        (innerSL ℝ ((C_sel k - 2 * φ u) • u.coeEuc - V u)) u.coeEuc := by
      refine (((hnsq.const_smul (C_sel k / 2)).sub (hnsq.mul hφ_fd)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by
          dsimp only [G_sel, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
          ring)).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro h
      have hrad_u : φ_rad u.coeEuc = φ u := by dsimp only [φ_rad]; rw [radProj_coeEuc]
      have hu1 : ‖u.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp u.toSphere.2
      simp only [hrad_u, hu1, one_pow, add_apply, sub_apply,
        FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_sub_left,
        real_inner_smul_left, smul_eq_mul]
      ring
    have hev_eq : (fun w ↦ (f_sel k w).toReal) =ᶠ[𝓝 u.coeEuc] G_sel k := by
      filter_upwards [hΩ_open.mem_nhds huΩ] with w hw
      simp [f_sel, hw]
    have hgrad_at : HasGradientAt (fun w ↦ (f_sel k w).toReal)
        ((C_sel k - 2 * φ u) • u.coeEuc - V u) u.coeEuc :=
      hasGradientAt_iff_hasFDerivAt.mpr (hG_fd.congr_of_eventuallyEq hev_eq)
    refine ⟨hgrad_at, ?_⟩
    rw [← hgrad_at.gradient]
    exact TauCeti.gradient_toReal_mem_subdifferential hepi_k hbot_k
      (by simp [f_sel, huΩ]) hgrad_at.differentiableAt
  -- Construct `(k_sel, A_sel, D_V)` and prove all 4 properties!
  obtain ⟨k_sel, A_sel, D_V, hkA_spec⟩ :
      ∃ (k_sel : RoundSphere N 0 1 → ℕ)
        (A_sel : RoundSphere N 0 1 → (Euc (N + 1) →L[ℝ] Euc (N + 1)))
        (D_V : RoundSphere N 0 1 → (Euc (N + 1) →L[ℝ] Euc (N + 1))),
        ∀ x ∈ S₀,
          P_conv (k_sel x) ∧ x.coeEuc ∈ Ω_idx (k_sel x) ∧ (A_sel x).IsPositive ∧
          (∀ ε > 0, ∀ᶠ w' in 𝓝 x.coeEuc,
            ∀ p' ∈ TauCeti.subdifferential (innerₗ (Euc (N + 1))) (f_sel (k_sel x)) w',
              ‖p' - (∇ fun w ↦ (f_sel (k_sel x) w).toReal) x.coeEuc -
                  A_sel x (w' - x.coeEuc)‖ ≤ ε * ‖w' - x.coeEuc‖) ∧
          D_V x = (C_sel (k_sel x) - 2 * φ x) • ContinuousLinearMap.id ℝ (Euc (N + 1)) -
            ((2 : ℝ) • innerSL ℝ (V x)).smulRight x.coeEuc - A_sel x := by
    let k_fn : RoundSphere N 0 1 → ℕ := fun x ↦
      if hx : x ∈ S₀ then Classical.choose (hS₀_sub hx).2 else 0
    let A_fn : RoundSphere N 0 1 → (Euc (N + 1) →L[ℝ] Euc (N + 1)) := fun x ↦
      if hx : x ∈ S₀ then Classical.choose (Classical.choose_spec (hS₀_sub hx).2).2.2 else 0
    refine ⟨k_fn, A_fn, fun x ↦
      (C_sel (k_fn x) - 2 * φ x) • ContinuousLinearMap.id ℝ (Euc (N + 1)) -
        ((2 : ℝ) • innerSL ℝ (V x)).smulRight x.coeEuc - A_fn x, fun x hx ↦ ?_⟩
    have hk_eq : k_fn x = Classical.choose (hS₀_sub hx).2 := dite_eq_left hx
    have hA_eq : A_fn x = Classical.choose (Classical.choose_spec (hS₀_sub hx).2).2.2 :=
      dite_eq_left hx
    have hspec_k := Classical.choose_spec (hS₀_sub hx).2
    have hspec_A := Classical.choose_spec hspec_k.2.2
    dsimp only
    rw [hk_eq, hA_eq]
    exact ⟨hspec_k.1, hspec_k.2.1, hspec_A.1, hspec_A.2, rfl⟩
  refine ⟨S₀, D_V, hS₀_meas, hS₀_compl_null, fun x hx ↦ (hS₀_sub hx).1, ?_, ?_, ?_⟩
  · -- Property 2: `HasFDerivWithinAt (fun w ↦ V (radProj w)) (D_V x) (coeEuc '' S₀) x.coeEuc`.
    intro x hx
    obtain ⟨hk_conv, hx_Ω, _, hA_exp, hD_V_eq⟩ := hkA_spec x hx
    rw [hD_V_eq]
    set k := k_sel x
    set A := A_sel x
    have hΩ_open : IsOpen (Ω_idx k) := isOpen_coneSet _ _
    obtain ⟨hgrad_x, _⟩ := hgrad_G_unit hk_conv (hS₀_sub hx).1 hx_Ω
    -- Differentiability of `w ↦ (C_sel k - 2 * φ (radProj w)) • w` at `x.coeEuc`.
    have hlin_term : HasFDerivAt (fun w : Euc (N + 1) ↦ (C_sel k - 2 * φ_rad w) • w)
        ((C_sel k - 2 * φ x) • ContinuousLinearMap.id ℝ (Euc (N + 1)) -
          ((2 : ℝ) • innerSL ℝ (V x)).smulRight x.coeEuc) x.coeEuc := by
      have hsc : HasFDerivAt (fun w : Euc (N + 1) ↦ C_sel k - 2 * φ_rad w)
          (-((2 : ℝ) • innerSL ℝ (V x))) x.coeEuc := by
        have h1 : HasFDerivAt φ_rad (innerSL ℝ (V x)) x.coeEuc :=
          (hS₀_sub hx).1.hasGradientAt.hasFDerivAt
        exact (((hasFDerivAt_const (C_sel k) x.coeEuc).sub (h1.const_smul (2 : ℝ)))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
            dsimp only [Pi.sub_apply, Pi.smul_apply]; rw [smul_eq_mul])).congr_fderiv (zero_sub _)
      have hprod := (hsc.smul (hasFDerivAt_id x.coeEuc)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      have hφx : φ_rad x.coeEuc = φ x := by dsimp only [φ_rad]; rw [radProj_coeEuc]
      refine hprod.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro h
      simp only [hφx, add_apply, sub_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
        Pi.smul_apply, neg_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
        neg_smul, smul_eq_mul]
      abel
    -- First-order expansion of `w ↦ (C_sel k - 2 * φ_rad w) • w - V (radProj w)` along
    -- `coeEuc '' S₀` at `x.coeEuc`.
    have hsub_fderiv : HasFDerivWithinAt
        (fun w : Euc (N + 1) ↦ (C_sel k - 2 * φ_rad w) • w - V (radProj w)) A
        (RoundSphere.coeEuc '' S₀) x.coeEuc := by
      rw [hasFDerivWithinAt_iff_isLittleO]
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [nhdsWithin_le_nhds (hΩ_open.mem_nhds hx_Ω),
        nhdsWithin_le_nhds (hA_exp ε hε), self_mem_nhdsWithin]
        with w hwΩ hw_exp ⟨u, huS₀, hwu⟩
      subst hwu
      obtain ⟨_, hu_sub⟩ := hgrad_G_unit hk_conv (hS₀_sub huS₀).1 hwΩ
      have hstep := hw_exp _ hu_sub
      rw [hgrad_x.gradient] at hstep
      have hφu : φ_rad u.coeEuc = φ u := by dsimp only [φ_rad]; rw [radProj_coeEuc]
      have hφx : φ_rad x.coeEuc = φ x := by dsimp only [φ_rad]; rw [radProj_coeEuc]
      simpa [hφu, hφx, radProj_coeEuc] using hstep
    have hdiff := (hlin_term.hasFDerivWithinAt (s := RoundSphere.coeEuc '' S₀)).sub hsub_fderiv
    refine hdiff.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_) ?_
    · dsimp only [Pi.sub_apply]; abel
    · dsimp only [Pi.sub_apply]; abel
  · -- Property 3: `⟪x.coeEuc, D_V x h⟫ = -⟪V x, h⟫` for `h : (ℝ ∙ x.coeEuc)ᗮ`.
    intro x hx h
    obtain ⟨hk_conv, hx_Ω, hA_pos, hA_exp, hD_V_eq⟩ := hkA_spec x hx
    rw [hD_V_eq]
    set k := k_sel x
    set A := A_sel x
    have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
    have hx_ne : x.coeEuc ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
    have hxh : ⟪x.coeEuc, (h : Euc (N + 1))⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp h.2
    have hΩ_open : IsOpen (Ω_idx k) := isOpen_coneSet _ _
    have hconv_k : ConvexOn ℝ (Ω_idx k) (G_sel k) := (hC_sel k hk_conv).2
    have hepi_k : Convex ℝ {p : Euc (N + 1) × ℝ | f_sel k p.1 ≤ (p.2 : EReal)} :=
      TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv_k
    have hbot_k : ∀ z, f_sel k z ≠ ⊥ := fun z ↦ TauCeti.ite_ne_bot z
    -- Evaluate `A x.coeEuc` along the radial ray `r • x.coeEuc` (`r → 1⁺`)!
    have hgrad_ray : ∀ {r : ℝ}, 0 < r →
        HasGradientAt (fun w ↦ (f_sel k w).toReal)
          (r • ((C_sel k - 2 * φ x) • x.coeEuc - V x)) (r • x.coeEuc) := by
      intro r hr
      have hrx_Ω : r • x.coeEuc ∈ Ω_idx k := smul_mem_coneSet hr hx_Ω
      have hnsq := hasFDerivAt_norm_sq_real (r • x.coeEuc)
      have hφ_ray : HasFDerivAt φ_rad (r⁻¹ • innerSL ℝ (V x)) (r • x.coeEuc) := by
        have hlin : HasFDerivAt (fun w : Euc (N + 1) ↦ r⁻¹ • w)
            (r⁻¹ • ContinuousLinearMap.id ℝ (Euc (N + 1))) (r • x.coeEuc) :=
          (hasFDerivAt_id (r • x.coeEuc)).const_smul r⁻¹
        have hrx_eq : r⁻¹ • (r • x.coeEuc) = x.coeEuc := inv_smul_smul₀ hr.ne' x.coeEuc
        have h1 : HasFDerivAt φ_rad (innerSL ℝ (V x)) x.coeEuc :=
          (hS₀_sub hx).1.hasGradientAt.hasFDerivAt
        have hcomp := (hrx_eq ▸ h1).comp (r • x.coeEuc) hlin
        refine (hcomp.congr_of_eventuallyEq ?_).congr_fderiv ?_
        · filter_upwards [(isOpen_ne (x := (0 : Euc (N + 1)))).mem_nhds
            (smul_ne_zero hr.ne' hx_ne)] with w hw
          dsimp only [Function.comp_apply, φ_rad]
          exact (congrArg φ (radProj_smul_of_pos (inv_pos.mpr hr) hw)).symm
        · apply ContinuousLinearMap.ext; intro v; simp
      have hG_fd : HasFDerivAt (G_sel k)
          (innerSL ℝ (r • ((C_sel k - 2 * φ x) • x.coeEuc - V x))) (r • x.coeEuc) := by
        refine (((hnsq.const_smul (C_sel k / 2)).sub (hnsq.mul hφ_ray)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by
            dsimp only [G_sel, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
            ring)).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro v
        have hrad_rx : φ_rad (r • x.coeEuc) = φ x := by
          dsimp only [φ_rad]; rw [radProj_smul_of_pos hr hx_ne, radProj_coeEuc]
        simp only [hrad_rx, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hx_norm, mul_one,
          add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply,
          innerSL_apply_apply, real_inner_smul_left, inner_sub_left, smul_eq_mul]
        field_simp [hr.ne']
        ring
      have hev_eq : (fun w ↦ (f_sel k w).toReal) =ᶠ[𝓝 (r • x.coeEuc)] G_sel k := by
        filter_upwards [hΩ_open.mem_nhds hrx_Ω] with w hw
        simp [f_sel, hw]
      exact hasGradientAt_iff_hasFDerivAt.mpr (hG_fd.congr_of_eventuallyEq hev_eq)
    have hAx_eq : A x.coeEuc = (C_sel k - 2 * φ x) • x.coeEuc - V x := by
      by_contra hne
      set d_err := ‖(C_sel k - 2 * φ x) • x.coeEuc - V x - A x.coeEuc‖
      have hd_pos : 0 < d_err :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
      have hev := hA_exp (d_err / 2) (half_pos hd_pos)
      have hray_cont : Continuous fun r : ℝ ↦ r • x.coeEuc := continuous_id.smul continuous_const
      have hray_at1 : Tendsto (fun r : ℝ ↦ r • x.coeEuc) (𝓝[>] 1) (𝓝 x.coeEuc) := by
        simpa using (hray_cont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
      obtain ⟨r, hr_exp, hr_gt1⟩ := ((hray_at1.eventually hev).and self_mem_nhdsWithin).exists
      have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
      have hhr1 : 0 < r - 1 := sub_pos.mpr hr_gt1
      have hg_r := hgrad_ray hr_pos
      have hg_1 := hgrad_ray one_pos
      rw [one_smul, one_smul] at hg_1
      have hrx_Ω : r • x.coeEuc ∈ Ω_idx k := smul_mem_coneSet hr_pos hx_Ω
      have hsub_r : r • ((C_sel k - 2 * φ x) • x.coeEuc - V x) ∈
          TauCeti.subdifferential (innerₗ (Euc (N + 1))) (f_sel k) (r • x.coeEuc) := by
        rw [← hg_r.gradient]
        exact TauCeti.gradient_toReal_mem_subdifferential hepi_k hbot_k
          (by simp [f_sel, hrx_Ω]) hg_r.differentiableAt
      have hbd := hr_exp _ hsub_r
      rw [hg_1.gradient] at hbd
      have hvec1 : r • x.coeEuc - x.coeEuc = (r - 1) • x.coeEuc := by rw [sub_smul, one_smul]
      have hvec2 : r • ((C_sel k - 2 * φ x) • x.coeEuc - V x) -
          ((C_sel k - 2 * φ x) • x.coeEuc - V x) - A (r • x.coeEuc - x.coeEuc) =
          (r - 1) • (((C_sel k - 2 * φ x) • x.coeEuc - V x) - A x.coeEuc) := by
        rw [hvec1, map_smul]; module
      rw [hvec2, hvec1, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hhr1, hx_norm,
        mul_one] at hbd
      dsimp only [d_err] at hd_pos
      nlinarith
    have hsymm_A : ⟪x.coeEuc, A h⟫ = ⟪A x.coeEuc, (h : Euc (N + 1))⟫ :=
      (hA_pos.isSymmetric x.coeEuc h).symm
    simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx_norm, hxh, hsymm_A,
      hAx_eq, inner_sub_left, real_inner_smul_left]
    ring
  · -- Property 4: Symmetry of `B` and `(tangentUpperOp x y - B).toLinearMap.IsPositive`.
    intro x hx B
    have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
    obtain ⟨hk_conv, hx_Ω, hA_pos, hA_exp, hD_V_eq⟩ := hkA_spec x hx
    set k := k_sel x
    set A := A_sel x
    have hB_inner : ∀ u₁ u₂ : (ℝ ∙ x.coeEuc)ᗮ,
        ⟪B u₁, u₂⟫ = (C_sel k - 2 * φ x) * ⟪u₁, u₂⟫ - ⟪A u₁, (u₂ : Euc (N + 1))⟫ := by
      intro u₁ u₂
      have hx_u₂ : ⟪x.coeEuc, (u₂ : Euc (N + 1))⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp u₂.2
      dsimp only [B]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        inner_unitTanProj_left hx_norm, hD_V_eq]
      simp only [Submodule.coe_subtypeL, Submodule.subtype_apply, sub_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_sub_left, real_inner_smul_left, hx_u₂, mul_zero, sub_zero]
      rfl
    have hB_symm : B.toLinearMap.IsSymmetric := by
      intro u₁ u₂
      change ⟪B u₁, u₂⟫ = ⟪u₁, B u₂⟫
      rw [real_inner_comm (B u₂) u₁, hB_inner u₁ u₂, hB_inner u₂ u₁, real_inner_comm u₁ u₂]
      have hAs : ⟪A u₁, (u₂ : Euc (N + 1))⟫ = ⟪(u₁ : Euc (N + 1)), A u₂⟫ :=
        hA_pos.isSymmetric (u₁ : Euc (N + 1)) (u₂ : Euc (N + 1))
      rw [hAs, real_inner_comm (A u₂) (u₁ : Euc (N + 1))]
    refine ⟨hB_symm, fun y hcontact ↦ ?_⟩
    have hsub_symm : (tangentUpperOp x y - B).toLinearMap.IsSymmetric :=
      (isSymmetric_tangentUpperOp x y).sub hB_symm
    refine ⟨hsub_symm, fun v ↦ ?_⟩
    simp only [RCLike.re_to_real, ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply,
      ContinuousLinearMap.coe_coe, inner_sub_left, sub_nonneg]
    exact alexandrov_quad_le_tangentUpperOp hN hfeas hcontact (hS₀_sub hx).1 (isOpen_coneSet _ _)
      hx_Ω (hC_sel k hk_conv).2 hA_exp (hgrad_G_unit hk_conv (hS₀_sub hx).1 hx_Ω).1.gradient
      hB_inner v

end LocalSemiConcavityAndAlexandrov

/-! ### 5. CEMS Tangential Differential and Minkowski Determinant Bound -/

section CEMSJacobianInequality

/-- Determinant of a rank-one orthogonal projection combination `a • P_w + b • (id - P_w)` on an
`N`-dimensional real inner product space `W` (`2 ≤ N`, `‖w‖ = 1`). -/
private theorem det_rankOne_diag {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {N : ℕ} (hN : 2 ≤ N) (hdim : Module.finrank ℝ W = N)
    {w : W} (hw : ‖w‖ = 1) (a b : ℝ) :
    let P_w : W →L[ℝ] W := (innerSL ℝ w).smulRight w
    (a • P_w + b • (ContinuousLinearMap.id ℝ W - P_w)).toLinearMap.det = a * b ^ (N - 1) := by
  intro P_w
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hdim_orth : Module.finrank ℝ (ℝ ∙ w)ᗮ = N - 1 := by
    have h1 := (ℝ ∙ w).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hw_ne, hdim] at h1
    omega
  let b_sub := (stdOrthonormalBasis ℝ (ℝ ∙ w)ᗮ).reindex (finCongr hdim_orth)
  let v : Fin (N - 1 + 1) → W := Fin.cons w (fun j : Fin (N - 1) ↦ (b_sub j).1)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [v, hw]
      · simp only [v, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b_sub j').2
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [v, Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero i', ↓reduceIte]
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b_sub i').2
      · simp only [v, Fin.cons_succ, Fin.succ_inj]
        exact orthonormal_iff_ite.mp b_sub.orthonormal i' j'
  have hcard : Module.finrank ℝ W = Fintype.card (Fin (N - 1 + 1)) := by
    rw [Fintype.card_fin, hdim]; omega
  let bW : Module.Basis (Fin (N - 1 + 1)) ℝ W :=
    basisOfLinearIndependentOfCardEqFinrank hv_ortho.linearIndependent hcard.symm
  have hbW_apply : ∀ i, bW i = v i := fun i ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hv_ortho.linearIndependent hcard.symm) i
  let M := (a • P_w + b • (ContinuousLinearMap.id ℝ W - P_w)).toLinearMap
  have hMv : ∀ i : Fin (N - 1 + 1), M (bW i) = (if i = 0 then a else b) • bW i := by
    intro i
    rw [hbW_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [↓reduceIte, v, Fin.cons_zero, M, P_w, ContinuousLinearMap.toLinearMap_add,
        ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_sub,
        ContinuousLinearMap.coe_id, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.id_coe, id_eq, ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, real_inner_self_eq_norm_sq, hw, one_pow, one_smul, sub_self, smul_zero,
        add_zero]
    · have hw_bj : ⟪w, (b_sub j).1⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b_sub j).2
      simp only [Fin.succ_ne_zero, ↓reduceIte, v, Fin.cons_succ, M, P_w,
        ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.coe_id, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_coe, id_eq,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        hw_bj, zero_smul, smul_zero, sub_zero, zero_add]
  have hmat : LinearMap.toMatrix bW bW M =
      Matrix.diagonal (fun i : Fin (N - 1 + 1) ↦ if i = 0 then a else b) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hMv j, map_smul, bW.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [← LinearMap.det_toMatrix bW M, hmat, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

private theorem det_pos_of_isPositive_coercive {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {A Q : W →ₗ[ℝ] W}
    (hA : A.IsPositive) (hQ : Q.IsPositive) (hcoer : ∀ u : W, u ≠ 0 → 0 < ⟪A u, u⟫) :
    0 < (A + Q).det := by
  have hnn : 0 ≤ (A + Q).det := (hA.add hQ).det_nonneg
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ?_)
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff] at h0
  obtain ⟨u, hu_ker, hu_ne⟩ := h0
  have hAu : 0 < ⟪A u, u⟫ := hcoer u hu_ne
  have hQu : 0 ≤ ⟪Q u, u⟫ := by simpa using hQ.re_inner_nonneg_left u
  have hsum0 : ⟪(A + Q) u, u⟫ = 0 := by rw [LinearMap.mem_ker.mp hu_ker, inner_zero_left]
  rw [LinearMap.add_apply, inner_add_left] at hsum0
  linarith

private theorem hasFDerivWithinAt_expSphere_neg_smul {N : ℕ}
    {S₀ : Set (RoundSphere N 0 1)} {V : RoundSphere N 0 1 → Euc (N + 1)}
    {D_V : RoundSphere N 0 1 → (Euc (N + 1) →L[ℝ] Euc (N + 1))}
    (hV_orth_S₀ : ∀ u ∈ S₀, ⟪u.coeEuc, V u⟫ = 0)
    {x : RoundSphere N 0 1} (hx : x ∈ S₀)
    (hDV_fderiv : HasFDerivWithinAt (fun w ↦ V (radProj w)) (D_V x)
      (RoundSphere.coeEuc '' S₀) x.coeEuc)
    (t : ℝ) :
    let v₀ := -(t • V x)
    let dwt := -(t • D_V x)
    let L_raw := (((-Real.sinc ‖v₀‖) • innerSL ℝ v₀).comp dwt).smulRight x.coeEuc +
      Real.cos ‖v₀‖ • ContinuousLinearMap.id ℝ (Euc (N + 1)) +
      ((((‖v₀‖ * Real.cos ‖v₀‖ - Real.sin ‖v₀‖) / ‖v₀‖ ^ 3) • innerSL ℝ v₀).comp
        dwt).smulRight v₀ +
      Real.sinc ‖v₀‖ • dwt
    HasFDerivWithinAt (fun w ↦ (expSphere (radProj w) (-(t • V (radProj w)))).coeEuc)
      L_raw (RoundSphere.coeEuc '' S₀) x.coeEuc := by
  intro v₀ dwt L_raw
  let wt_fn : Euc (N + 1) → Euc (N + 1) := fun w ↦ -(t • V (radProj w))
  have hwt : HasFDerivWithinAt wt_fn dwt (RoundSphere.coeEuc '' S₀) x.coeEuc := by
    have h1 := ((hDV_fderiv.const_smul t).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl
    exact h1.congr_fderiv (by apply ContinuousLinearMap.ext; intro u; simp [dwt])
  have hwt0 : wt_fn x.coeEuc = v₀ := by dsimp only [wt_fn, v₀]; rw [radProj_coeEuc]
  have hc_d : HasFDerivWithinAt (fun w ↦ Real.cos ‖wt_fn w‖)
      (((-Real.sinc ‖v₀‖) • innerSL ℝ v₀).comp dwt)
      (RoundSphere.coeEuc '' S₀) x.coeEuc := by
    have h1 := hasFDerivAt_cos_norm v₀
    rw [← hwt0] at h1
    exact (h1.comp_hasFDerivWithinAt x.coeEuc hwt).congr_fderiv (by rw [hwt0])
  have hs_d : HasFDerivWithinAt (fun w ↦ Real.sinc ‖wt_fn w‖)
      ((((‖v₀‖ * Real.cos ‖v₀‖ - Real.sin ‖v₀‖) / ‖v₀‖ ^ 3) • innerSL ℝ v₀).comp dwt)
      (RoundSphere.coeEuc '' S₀) x.coeEuc := by
    have h1 := hasFDerivAt_sinc_norm v₀
    rw [← hwt0] at h1
    exact (h1.comp_hasFDerivWithinAt x.coeEuc hwt).congr_fderiv (by rw [hwt0])
  have hp1 := hc_d.smul (hasFDerivWithinAt_id x.coeEuc (RoundSphere.coeEuc '' S₀))
  have hp2 := hs_d.smul hwt
  rw [hwt0] at hp1 hp2
  have hsum := hp1.add hp2
  have hev_fn : (fun w ↦ (expSphere (radProj w) (-(t • V (radProj w)))).coeEuc) =ᶠ[
      𝓝[RoundSphere.coeEuc '' S₀] x.coeEuc]
      fun w ↦ Real.cos ‖wt_fn w‖ • w + Real.sinc ‖wt_fn w‖ • wt_fn w := by
    filter_upwards [self_mem_nhdsWithin] with w ⟨u, huS₀, hw_eq⟩
    subst hw_eq
    dsimp only [wt_fn]
    rw [radProj_coeEuc, coeEuc_expSphere_of_orth u
      (by rw [inner_neg_right, inner_smul_right, hV_orth_S₀ u huS₀, mul_zero, neg_zero])]
    rfl
  have hpt0 := hev_fn.self_of_nhdsWithin ⟨x, hx, rfl⟩
  refine (hsum.congr_of_eventuallyEq hev_fn hpt0).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro u
  dsimp only [L_raw]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, id_eq]
  abel

private theorem exists_cems_parallel_transport {N : ℕ}
    {T_fn : ℝ → RoundSphere N 0 1 → RoundSphere N 0 1}
    {x : RoundSphere N 0 1} {V_x : Euc (N + 1)}
    {D_Vx : Euc (N + 1) →L[ℝ] Euc (N + 1)}
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_pi : θ < Real.pi)
    (w : (ℝ ∙ x.coeEuc)ᗮ) (hw_norm : ‖w‖ = 1)
    (B P_op : (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ)
    (hB_eq : B = (innerSL ℝ w).smulRight w +
      (θ * (Real.cos θ / Real.sin θ)) •
        (ContinuousLinearMap.id ℝ (ℝ ∙ x.coeEuc)ᗮ - (innerSL ℝ w).smulRight w) - P_op)
    (hV_w : V_x = -(θ • (w : Euc (N + 1))))
    (hDV_w : ∀ h : (ℝ ∙ x.coeEuc)ᗮ, D_Vx h = (θ * ⟪w, h⟫) • x.coeEuc + (B h : Euc (N + 1)))
    (hTx_coe : ∀ {t : ℝ}, 0 ≤ t →
      (T_fn t x).coeEuc = Real.cos (t * θ) • x.coeEuc + Real.sin (t * θ) • (w : Euc (N + 1)))
    (L_raw : ℝ → Euc (N + 1) →L[ℝ] Euc (N + 1))
    (hL_raw_eq : ∀ t : ℝ, L_raw t =
      let v₀ := -(t • V_x)
      let dwt := -(t • D_Vx)
      (((-Real.sinc ‖v₀‖) • innerSL ℝ v₀).comp dwt).smulRight x.coeEuc +
        Real.cos ‖v₀‖ • ContinuousLinearMap.id ℝ (Euc (N + 1)) +
        ((((‖v₀‖ * Real.cos ‖v₀‖ - Real.sin ‖v₀‖) / ‖v₀‖ ^ 3) • innerSL ℝ v₀).comp
          dwt).smulRight v₀ +
        Real.sinc ‖v₀‖ • dwt)
    (A_fn : ℝ → (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ)
    (hA_fn_eq : ∀ t : ℝ, A_fn t =
      ((1 - t) • (innerSL ℝ w).smulRight w +
        (Real.sin ((1 - t) * θ) / Real.sin θ) •
          (ContinuousLinearMap.id ℝ (ℝ ∙ x.coeEuc)ᗮ - (innerSL ℝ w).smulRight w)) +
      (t • (innerSL ℝ w).smulRight w +
        (Real.sin (t * θ) / θ) •
          (ContinuousLinearMap.id ℝ (ℝ ∙ x.coeEuc)ᗮ - (innerSL ℝ w).smulRight w)).comp P_op) :
    ∃ I_iso : ℝ → (ℝ ∙ x.coeEuc)ᗮ →ₗᵢ[ℝ] Euc (N + 1),
      (∀ {t : ℝ}, 0 ≤ t → ∀ u : (ℝ ∙ x.coeEuc)ᗮ, ⟪(T_fn t x).coeEuc, I_iso t u⟫ = 0) ∧
      ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
        (L_raw t).comp (ℝ ∙ x.coeEuc)ᗮ.subtypeL =
          (I_iso t).toContinuousLinearMap.comp (A_fn t) := by
  have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_pi
  have hxw : ⟪x.coeEuc, (w : Euc (N + 1))⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  have hw_norm_euc : ‖(w : Euc (N + 1))‖ = 1 := by rw [Submodule.norm_coe, hw_norm]
  let dwt_op : ℝ → Euc (N + 1) →L[ℝ] Euc (N + 1) := fun t ↦ -(t • D_Vx)
  let P_w : (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ := (innerSL ℝ w).smulRight w
  let P_perp : (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ :=
    ContinuousLinearMap.id ℝ (ℝ ∙ x.coeEuc)ᗮ - P_w
  let e_rad : ℝ → Euc (N + 1) := fun t ↦
    -Real.sin (t * θ) • x.coeEuc + Real.cos (t * θ) • (w : Euc (N + 1))
  let I_lin : ℝ → (ℝ ∙ x.coeEuc)ᗮ →ₗ[ℝ] Euc (N + 1) := fun t ↦
    { toFun := fun u ↦ ⟪w, u⟫ • e_rad t + ((u : Euc (N + 1)) - ⟪w, u⟫ • (w : Euc (N + 1)))
      map_add' := fun u₁ u₂ ↦ by simp [inner_add_right, add_smul]; abel
      map_smul' := fun c u ↦ by simp [inner_smul_right, mul_smul, smul_add, smul_sub] }
  have hI_norm : ∀ t : ℝ, ∀ u : (ℝ ∙ x.coeEuc)ᗮ, ‖I_lin t u‖ = ‖u‖ := by
    intro t u
    have herad_norm : ‖e_rad t‖ ^ 2 = 1 := by
      dsimp only [e_rad]
      rw [norm_add_sq_real, real_inner_smul_left, inner_smul_right, hxw, mul_zero, mul_zero,
        mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx_norm,
        hw_norm_euc, mul_one, mul_one, sq_abs, sq_abs, neg_sq]
      exact Real.sin_sq_add_cos_sq (t * θ)
    have hu_perp_x : ⟪x.coeEuc, (u : Euc (N + 1)) - ⟪w, u⟫ • (w : Euc (N + 1))⟫ = 0 := by
      rw [inner_sub_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2,
        inner_smul_right, hxw, mul_zero, sub_zero]
    have hu_perp_w : ⟪(w : Euc (N + 1)), (u : Euc (N + 1)) - ⟪w, u⟫ • (w : Euc (N + 1))⟫ = 0 := by
      rw [inner_sub_right, Submodule.coe_inner, inner_smul_right, real_inner_self_eq_norm_sq,
        hw_norm_euc, one_pow, mul_one, sub_self]
    have horth_erad : ⟪e_rad t, (u : Euc (N + 1)) - ⟪w, u⟫ • (w : Euc (N + 1))⟫ = 0 := by
      dsimp only [e_rad]
      rw [inner_add_left, neg_smul, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
        hu_perp_x, hu_perp_w]
      ring
    have hperp_sq :
        ‖(u : Euc (N + 1)) - ⟪w, u⟫ • (w : Euc (N + 1))‖ ^ 2 = ‖u‖ ^ 2 - ⟪w, u⟫ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hw_norm_euc, mul_one, sq_abs,
        inner_smul_right, real_inner_comm (w : Euc (N + 1)) (u : Euc (N + 1)), Submodule.coe_inner,
        Submodule.norm_coe]
      ring
    have hsq : ‖I_lin t u‖ ^ 2 = ‖u‖ ^ 2 := by
      dsimp only [I_lin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_add_sq_real, real_inner_smul_left, horth_erad, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, herad_norm, mul_one, hperp_sq]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let I_iso : ℝ → (ℝ ∙ x.coeEuc)ᗮ →ₗᵢ[ℝ] Euc (N + 1) := fun t ↦
    { toLinearMap := I_lin t
      norm_map' := hI_norm t }
  have hI_orth : ∀ {t : ℝ}, 0 ≤ t → ∀ u : (ℝ ∙ x.coeEuc)ᗮ, ⟪(T_fn t x).coeEuc, I_iso t u⟫ = 0 := by
    intro t ht0 u
    rw [hTx_coe ht0]
    change ⟪Real.cos (t * θ) • x.coeEuc + Real.sin (t * θ) • (w : Euc (N + 1)),
      ⟪w, u⟫ • e_rad t + ((u : Euc (N + 1)) - ⟪w, u⟫ • (w : Euc (N + 1)))⟫ = 0
    dsimp only [e_rad]
    have hu_x : ⟪x.coeEuc, (u : Euc (N + 1))⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
    have hwx : ⟪(w : Euc (N + 1)), x.coeEuc⟫ = 0 := by rw [real_inner_comm, hxw]
    have hwu : ⟪w, u⟫ = ⟪(w : Euc (N + 1)), (u : Euc (N + 1))⟫ := rfl
    rw [hwu]
    simp only [neg_smul, inner_add_left, inner_add_right, inner_sub_right, inner_neg_right,
      real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hx_norm, hw_norm_euc,
      hxw, hwx, hu_x]
    ring
  have hI_apply : ∀ (s : ℝ) (u : (ℝ ∙ x.coeEuc)ᗮ), (I_iso s).toContinuousLinearMap u =
      ⟪w, u⟫ • (-Real.sin (s * θ) • x.coeEuc + Real.cos (s * θ) • (w : Euc (N + 1))) +
        ((u : Euc (N + 1)) - ⟪w, u⟫ • (w : Euc (N + 1))) := fun _ _ ↦ rfl
  have hPw_coe : ∀ u : (ℝ ∙ x.coeEuc)ᗮ, (P_w u : Euc (N + 1)) = ⟪w, u⟫ • (w : Euc (N + 1)) :=
    fun _ ↦ rfl
  have hPw_in : ∀ u : (ℝ ∙ x.coeEuc)ᗮ, ⟪w, P_w u⟫ = ⟪w, u⟫ := fun u ↦ by
    dsimp only [P_w]
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
  have hPperp_in : ∀ u : (ℝ ∙ x.coeEuc)ᗮ, ⟪w, P_perp u⟫ = 0 := fun u ↦ by
    simp [P_perp, inner_sub_right, hPw_in]
  have hPperp_coe : ∀ u : (ℝ ∙ x.coeEuc)ᗮ,
      (P_perp u : Euc (N + 1)) = (u : Euc (N + 1)) - ⟪w, u⟫ • (w : Euc (N + 1)) := fun _ ↦ rfl
  have hL_eq_I_A : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
      (L_raw t).comp (ℝ ∙ x.coeEuc)ᗮ.subtypeL =
        (I_iso t).toContinuousLinearMap.comp (A_fn t) := by
    intro t ⟨ht0, _⟩
    have hA_via_B : A_fn t =
        P_w.comp (ContinuousLinearMap.id ℝ (ℝ ∙ x.coeEuc)ᗮ - t • B) +
          P_perp.comp (Real.cos (t * θ) • ContinuousLinearMap.id ℝ (ℝ ∙ x.coeEuc)ᗮ -
            (Real.sin (t * θ) / θ) • B) := by
      rw [hA_fn_eq t]
      change ((1 - t) • P_w + (Real.sin ((1 - t) * θ) / Real.sin θ) • P_perp) +
        (t • P_w + (Real.sin (t * θ) / θ) • P_perp).comp P_op = _
      have hB_eq' : B = P_w + (θ * (Real.cos θ / Real.sin θ)) • P_perp - P_op := hB_eq
      rw [hB_eq']
      have hsin_sub : Real.sin ((1 - t) * θ) / Real.sin θ =
          Real.cos (t * θ) - (Real.sin (t * θ) / θ) * (θ * (Real.cos θ / Real.sin θ)) := by
        have h1 : (1 - t) * θ = θ - t * θ := by ring
        rw [h1, Real.sin_sub]
        field_simp [hsin_θ.ne', hθ_pos.ne']
      rw [hsin_sub]
      apply ContinuousLinearMap.ext; intro h
      simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.id_apply, P_perp, P_w,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_right,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw_norm]
      module
    apply ContinuousLinearMap.ext; intro h
    have htθ_pos : 0 < t * θ := mul_pos ht0 hθ_pos
    have hv₀_eq : -(t • V_x) = (t * θ) • (w : Euc (N + 1)) := by
      rw [hV_w, smul_neg, neg_neg, smul_smul]
    have hv₀_norm : ‖-(t • V_x)‖ = t * θ := by
      rw [hv₀_eq, norm_smul, Real.norm_eq_abs, abs_of_pos htθ_pos, hw_norm_euc, mul_one]
    have hdwt_h : dwt_op t h = -(t * θ * ⟪w, h⟫) • x.coeEuc - t • (B h : Euc (N + 1)) := by
      dsimp only [dwt_op]
      rw [neg_apply, FunLike.coe_smul, Pi.smul_apply, hDV_w h]
      module
    have hin_v₀_dwt : ⟪-(t • V_x), dwt_op t h⟫ = -(t ^ 2 * θ * ⟪w, B h⟫) := by
      have hwx : ⟪(w : Euc (N + 1)), x.coeEuc⟫ = 0 := by rw [real_inner_comm, hxw]
      rw [hv₀_eq, hdwt_h, real_inner_smul_left, inner_sub_right, inner_smul_right,
        inner_smul_right, hwx]
      change (t * θ) * (-(t * θ * ⟪w, h⟫) * 0 - t * ⟪w, B h⟫) = -(t ^ 2 * θ * ⟪w, B h⟫)
      ring
    have hc1 : -(Real.sin (t * θ) / (t * θ)) * -(t ^ 2 * θ * ⟪w, B h⟫) =
        t * Real.sin (t * θ) * ⟪w, B h⟫ := by
      field_simp [ht0.ne', hθ_pos.ne']
    have hc3 : ((t * θ * Real.cos (t * θ) - Real.sin (t * θ)) / (t * θ) ^ 3 *
          -(t ^ 2 * θ * ⟪w, B h⟫)) * (t * θ) =
        (Real.sin (t * θ) / θ - t * Real.cos (t * θ)) * ⟪w, B h⟫ := by
      field_simp [ht0.ne', hθ_pos.ne']; ring
    have hc4a : (Real.sin (t * θ) / (t * θ)) * -(t * θ * ⟪w, h⟫) =
        -(Real.sin (t * θ) * ⟪w, h⟫) := by
      field_simp [ht0.ne', hθ_pos.ne']
    have hc4b : (Real.sin (t * θ) / (t * θ)) * t = Real.sin (t * θ) / θ := by
      field_simp [ht0.ne', hθ_pos.ne']
    have hlhs : ((L_raw t).comp (ℝ ∙ x.coeEuc)ᗮ.subtypeL) h =
        (t * Real.sin (t * θ) * ⟪w, B h⟫) • x.coeEuc +
          Real.cos (t * θ) • (h : Euc (N + 1)) +
          ((Real.sin (t * θ) / θ - t * Real.cos (t * θ)) * ⟪w, B h⟫) • (w : Euc (N + 1)) +
          (-(Real.sin (t * θ) * ⟪w, h⟫) • x.coeEuc -
            (Real.sin (t * θ) / θ) • (B h : Euc (N + 1))) := by
      dsimp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply]
      rw [hL_raw_eq t]
      change ((((-Real.sinc ‖-(t • V_x)‖) • innerSL ℝ (-(t • V_x))).comp (dwt_op t)).smulRight
          x.coeEuc +
        Real.cos ‖-(t • V_x)‖ • ContinuousLinearMap.id ℝ (Euc (N + 1)) +
        ((((‖-(t • V_x)‖ * Real.cos ‖-(t • V_x)‖ - Real.sin ‖-(t • V_x)‖) /
            ‖-(t • V_x)‖ ^ 3) • innerSL ℝ (-(t • V_x))).comp (dwt_op t)).smulRight (-(t • V_x)) +
        Real.sinc ‖-(t • V_x)‖ • dwt_op t) (h : Euc (N + 1)) = _
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
        smul_eq_mul, hin_v₀_dwt, hv₀_norm, Real.sinc_of_ne_zero htθ_pos.ne']
      rw [hv₀_eq, hdwt_h, smul_sub, smul_smul, smul_smul, smul_smul, hc1, hc3, hc4a, hc4b]
    have hrhs : ((I_iso t).toContinuousLinearMap.comp (A_fn t)) h =
        (⟪w, h⟫ - t * ⟪w, B h⟫) •
            (-Real.sin (t * θ) • x.coeEuc + Real.cos (t * θ) • (w : Euc (N + 1))) +
          ((⟪w, h⟫ - t * ⟪w, B h⟫) • (w : Euc (N + 1)) +
            ((Real.cos (t * θ) • (h : Euc (N + 1)) -
                (Real.sin (t * θ) / θ) • (B h : Euc (N + 1))) -
              (Real.cos (t * θ) * ⟪w, h⟫ -
                (Real.sin (t * θ) / θ) * ⟪w, B h⟫) • (w : Euc (N + 1))) -
            (⟪w, h⟫ - t * ⟪w, B h⟫) • (w : Euc (N + 1))) := by
      rw [ContinuousLinearMap.comp_apply, hI_apply, hA_via_B]
      simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_sub_right,
        inner_smul_right, hPw_in, hPperp_in, add_zero, Submodule.coe_add, Submodule.coe_sub,
        Submodule.coe_smul_of_tower, hPw_coe, hPperp_coe]
    refine (hlhs.trans ?_).trans hrhs.symm
    module
  exact ⟨I_iso, hI_orth, hL_eq_I_A⟩

private theorem cems_operator_minkowski_bound {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : ℕ} (hN : 2 ≤ N)
    (hdim_W : Module.finrank ℝ W = N) {θ : ℝ} (hθ_pos : 0 < θ) (hθ_pi : θ < Real.pi)
    (w : W) (hw_norm : ‖w‖ = 1) (P_op : W →L[ℝ] W) (hP_pos : P_op.toLinearMap.IsPositive)
    (A_fn : ℝ → W →L[ℝ] W)
    (hA_fn_eq : ∀ t : ℝ, A_fn t =
      ((1 - t) • (innerSL ℝ w).smulRight w +
        (Real.sin ((1 - t) * θ) / Real.sin θ) •
          (ContinuousLinearMap.id ℝ W - (innerSL ℝ w).smulRight w)) +
      (t • (innerSL ℝ w).smulRight w +
        (Real.sin (t * θ) / θ) •
          (ContinuousLinearMap.id ℝ W - (innerSL ℝ w).smulRight w)).comp P_op) :
    0 ≤ (A_fn 1).det ∧
    ∀ t ∈ Ioo (0 : ℝ) 1,
      0 < (A_fn t).det ∧
      ((1 - t) * (Real.sin ((1 - t) * θ) / Real.sin θ) ^ (N - 1)) ^ (N : ℝ)⁻¹ +
        (t * (Real.sin (t * θ) / Real.sin θ) ^ (N - 1)) ^ (N : ℝ)⁻¹ *
          (A_fn 1).det ^ (N : ℝ)⁻¹ ≤
        (A_fn t).det ^ (N : ℝ)⁻¹ := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hdim_W]; omega)
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_pi
  let P_w : W →L[ℝ] W := (innerSL ℝ w).smulRight w
  let P_perp : W →L[ℝ] W := ContinuousLinearMap.id ℝ W - P_w
  have hPw_idem : P_w.comp P_w = P_w := by
    apply ContinuousLinearMap.ext; intro u
    dsimp only [P_w]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
  have hPw_Pperp : P_w.comp P_perp = 0 := by
    dsimp only [P_perp]
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, hPw_idem, sub_self]
  have hPperp_Pw : P_perp.comp P_w = 0 := by
    dsimp only [P_perp]
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, hPw_idem, sub_self]
  have hPperp_idem : P_perp.comp P_perp = P_perp := by
    dsimp only [P_perp]
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, hPw_idem]
    abel
  have hdiag_mul : ∀ a₁ b₁ a₂ b₂ : ℝ,
      (a₁ • P_w + b₁ • P_perp).comp (a₂ • P_w + b₂ • P_perp) =
        (a₁ * a₂) • P_w + (b₁ * b₂) • P_perp := by
    intro a₁ b₁ a₂ b₂
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hPw_idem, hPw_Pperp,
      hPperp_Pw, hPperp_idem]
    module
  have hdiag_id : (1 : ℝ) • P_w + (1 : ℝ) • P_perp = ContinuousLinearMap.id ℝ W := by
    dsimp only [P_perp]; simp
  have hdiag_symm : ∀ a b : ℝ, (a • P_w + b • P_perp).toLinearMap.IsSymmetric := by
    intro a b u₁ u₂
    simp only [P_perp, P_w, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.coe_id, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_coe, id_eq, ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      inner_smul_right, inner_sub_left, inner_sub_right]
    rw [real_inner_comm w u₁]
    ring
  let C_op : ℝ → W →L[ℝ] W := fun t ↦
    (1 - t) • P_w + (Real.sin ((1 - t) * θ) / Real.sin θ) • P_perp
  let S_op : ℝ → W →L[ℝ] W := fun t ↦
    t • P_w + (Real.sin (t * θ) / θ) • P_perp
  let R_op : ℝ → W →L[ℝ] W := fun t ↦
    Real.sqrt t • P_w + Real.sqrt (Real.sin (t * θ) / θ) • P_perp
  let R_inv : ℝ → W →L[ℝ] W := fun t ↦
    (Real.sqrt t)⁻¹ • P_w + (Real.sqrt (Real.sin (t * θ) / θ))⁻¹ • P_perp
  have hdet_sim : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
      (A_fn t).toLinearMap.det =
        ((C_op t).toLinearMap + (R_op t |>.comp (P_op.comp (R_op t))).toLinearMap).det ∧
      (R_op t |>.comp (P_op.comp (R_op t))).toLinearMap.IsPositive ∧
      (R_op t |>.comp (P_op.comp (R_op t))).toLinearMap.det =
        (t * (Real.sin (t * θ) / θ) ^ (N - 1)) * P_op.toLinearMap.det := by
    intro t ⟨ht0, ht1⟩
    have hst_pos : 0 < Real.sin (t * θ) / θ :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 hθ_pos)
        ((mul_le_of_le_one_left hθ_pos.le ht1).trans_lt hθ_pi)) hθ_pos
    have hsq_t : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have hsq_s : Real.sqrt (Real.sin (t * θ) / θ) * Real.sqrt (Real.sin (t * θ) / θ) =
        Real.sin (t * θ) / θ := Real.mul_self_sqrt hst_pos.le
    have hR_sq : (R_op t).comp (R_op t) = S_op t := by
      dsimp only [R_op, S_op]; rw [hdiag_mul, hsq_t, hsq_s]
    have hR_inv_l : (R_inv t).comp (R_op t) = ContinuousLinearMap.id ℝ W := by
      dsimp only [R_inv, R_op]
      rw [hdiag_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr ht0).ne',
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hst_pos).ne', hdiag_id]
    have hR_comm_C : (R_inv t).comp ((C_op t).comp (R_op t)) = C_op t := by
      dsimp only [R_inv, C_op, R_op]
      rw [hdiag_mul, hdiag_mul]
      congr 2 <;> field_simp [(Real.sqrt_pos.mpr ht0).ne', (Real.sqrt_pos.mpr hst_pos).ne']
    have hconj : (R_inv t).comp ((A_fn t).comp (R_op t)) =
        C_op t + (R_op t).comp (P_op.comp (R_op t)) := by
      rw [hA_fn_eq t]
      change (R_inv t).comp ((C_op t + (S_op t).comp P_op).comp (R_op t)) = _
      rw [ContinuousLinearMap.add_comp (C_op t) ((S_op t).comp P_op) (R_op t),
        ContinuousLinearMap.comp_add (R_inv t), hR_comm_C, ← hR_sq]
      simp only [ContinuousLinearMap.comp_assoc]
      rw [← ContinuousLinearMap.comp_assoc (R_inv t) (R_op t), hR_inv_l,
        ContinuousLinearMap.id_comp]
    have hdet_inv_R : (R_inv t).toLinearMap.det * (R_op t).toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp]
      change ((R_inv t).comp (R_op t)).toLinearMap.det = 1
      rw [hR_inv_l, ContinuousLinearMap.coe_id, LinearMap.det_id]
    have hdet_At : (A_fn t).toLinearMap.det =
        ((C_op t).toLinearMap + (R_op t |>.comp (P_op.comp (R_op t))).toLinearMap).det := by
      have hd := congrArg (fun L : W →L[ℝ] W ↦ L.toLinearMap.det) hconj
      change ((R_inv t).toLinearMap ∘ₗ (A_fn t).toLinearMap ∘ₗ (R_op t).toLinearMap).det = _ at hd
      rw [LinearMap.det_comp, LinearMap.det_comp, ← mul_assoc, mul_right_comm, hdet_inv_R,
        one_mul] at hd
      exact hd
    have hR_symm : (R_op t).toLinearMap.IsSymmetric := hdiag_symm _ _
    have hQ_pos : (R_op t |>.comp (P_op.comp (R_op t))).toLinearMap.IsPositive := by
      have hR_symm' : ∀ a b : W, ⟪R_op t a, b⟫ = ⟪a, R_op t b⟫ := hR_symm
      have hP_symm' : ∀ a b : W, ⟪P_op a, b⟫ = ⟪a, P_op b⟫ := hP_pos.isSymmetric
      refine ⟨fun u₁ u₂ ↦ ?_, fun u ↦ ?_⟩
      · change ⟪R_op t (P_op (R_op t u₁)), u₂⟫ = ⟪u₁, R_op t (P_op (R_op t u₂))⟫
        rw [hR_symm' _ u₂, hP_symm' (R_op t u₁) (R_op t u₂), ← hR_symm' u₁ _]
      · change 0 ≤ RCLike.re ⟪R_op t (P_op (R_op t u)), u⟫
        rw [RCLike.re_to_real, hR_symm' _ u]
        simpa using hP_pos.re_inner_nonneg_left (R_op t u)
    have hQ_det : (R_op t |>.comp (P_op.comp (R_op t))).toLinearMap.det =
        (t * (Real.sin (t * θ) / θ) ^ (N - 1)) * P_op.toLinearMap.det := by
      have h1 : (R_op t |>.comp (P_op.comp (R_op t))).toLinearMap.det =
          (R_op t).toLinearMap.det * (P_op.toLinearMap.det * (R_op t).toLinearMap.det) :=
        (LinearMap.det_comp (R_op t).toLinearMap (P_op.comp (R_op t)).toLinearMap).trans
          (congrArg ((R_op t).toLinearMap.det * ·)
            (LinearMap.det_comp P_op.toLinearMap (R_op t).toLinearMap))
      have h2 : ((R_op t).comp (R_op t)).toLinearMap.det =
          (R_op t).toLinearMap.det * (R_op t).toLinearMap.det :=
        LinearMap.det_comp (R_op t).toLinearMap (R_op t).toLinearMap
      have h3 : ((R_op t).comp (R_op t)).toLinearMap.det =
          t * (Real.sin (t * θ) / θ) ^ (N - 1) := by
        rw [hR_sq]
        dsimp only [S_op, P_perp]
        exact det_rankOne_diag hN hdim_W hw_norm t (Real.sin (t * θ) / θ)
      set dR := (R_op t).toLinearMap.det
      set dP := P_op.toLinearMap.det
      calc (R_op t |>.comp (P_op.comp (R_op t))).toLinearMap.det
          = dR * (dP * dR) := h1
        _ = dP * (dR * dR) := mul_left_comm dR dP dR
        _ = dP * ((R_op t).comp (R_op t)).toLinearMap.det := congrArg (dP * ·) h2.symm
        _ = dP * (t * (Real.sin (t * θ) / θ) ^ (N - 1)) := congrArg (dP * ·) h3
        _ = (t * (Real.sin (t * θ) / θ) ^ (N - 1)) * dP := mul_comm dP _
    exact ⟨hdet_At, hQ_pos, hQ_det⟩
  obtain ⟨hA1_eq, _, hQ1_det⟩ := hdet_sim ⟨one_pos, le_rfl⟩
  have hC1_zero : C_op 1 = 0 := by
    dsimp only [C_op]
    rw [sub_self, zero_smul, zero_mul, Real.sin_zero, zero_div, zero_smul, zero_add]
  have hA1_det : (A_fn 1).toLinearMap.det =
      (Real.sin θ / θ) ^ (N - 1) * P_op.toLinearMap.det := by
    rw [hA1_eq, hC1_zero, ContinuousLinearMap.toLinearMap_zero, zero_add, hQ1_det, one_mul,
      one_mul]
  have hA1_det_nn : 0 ≤ (A_fn 1).det := by
    change 0 ≤ (A_fn 1).toLinearMap.det
    rw [hA1_det]
    exact mul_nonneg (pow_nonneg (div_pos hsin_θ hθ_pos).le _) hP_pos.det_nonneg
  refine ⟨hA1_det_nn, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  obtain ⟨hAt_eq, hQt_pos, hQt_det⟩ := hdet_sim ⟨ht0, ht1.le⟩
  have hsin_1mt : 0 < Real.sin ((1 - t) * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos h1mt hθ_pos)
      ((mul_lt_of_lt_one_left hθ_pos (by linarith)).trans hθ_pi)
  have hsin_t : 0 < Real.sin (t * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 hθ_pos)
      ((mul_lt_of_lt_one_left hθ_pos ht1).trans hθ_pi)
  have hCt_pos : (C_op t).toLinearMap.IsPositive := by
    refine ⟨hdiag_symm _ _, fun u ↦ ?_⟩
    simp only [RCLike.re_to_real, C_op, P_perp, P_w, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.coe_id, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_coe, id_eq, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left,
      real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
    have hcs : ⟪w, u⟫ ^ 2 ≤ ‖u‖ ^ 2 := by
      have := abs_real_inner_le_norm w u
      rw [hw_norm, one_mul] at this
      rw [← sq_abs ⟪w, u⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hb_pos : 0 < Real.sin ((1 - t) * θ) / Real.sin θ := div_pos hsin_1mt hsin_θ
    nlinarith only [hcs, hb_pos, h1mt, sq_nonneg ⟪w, u⟫]
  have hCt_coer : ∀ u : W, u ≠ 0 → 0 < ⟪(C_op t).toLinearMap u, u⟫ := by
    intro u hu
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hcs : ⟪w, u⟫ ^ 2 ≤ ‖u‖ ^ 2 := by
      have := abs_real_inner_le_norm w u
      rw [hw_norm, one_mul] at this
      rw [← sq_abs ⟪w, u⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hb_pos : 0 < Real.sin ((1 - t) * θ) / Real.sin θ := div_pos hsin_1mt hsin_θ
    simp only [C_op, P_perp, P_w, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.coe_id, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_coe, id_eq, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left,
      real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, ← sq ⟪w, u⟫]
    by_cases hw_col : ⟪w, u⟫ ^ 2 = ‖u‖ ^ 2
    · rw [hw_col, sub_self, mul_zero, add_zero]; exact mul_pos h1mt hu_pos
    · have hlt : 0 < ‖u‖ ^ 2 - ⟪w, u⟫ ^ 2 := sub_pos.mpr (lt_of_le_of_ne hcs hw_col)
      have hprod_pos : 0 < (Real.sin ((1 - t) * θ) / Real.sin θ) * (‖u‖ ^ 2 - ⟪w, u⟫ ^ 2) :=
        mul_pos hb_pos hlt
      nlinarith only [hprod_pos, h1mt, sq_nonneg ⟪w, u⟫]
  have hAt_det_pos : 0 < (A_fn t).det := by
    change 0 < (A_fn t).toLinearMap.det
    rw [hAt_eq]
    exact det_pos_of_isPositive_coercive hCt_pos hQt_pos hCt_coer
  refine ⟨hAt_det_pos, ?_⟩
  have hmink := hCt_pos.det_rpow_add_det_rpow_le hQt_pos
  rw [hdim_W, ← hAt_eq] at hmink
  have hCt_det : (C_op t).toLinearMap.det =
      (1 - t) * (Real.sin ((1 - t) * θ) / Real.sin θ) ^ (N - 1) :=
    det_rankOne_diag hN hdim_W hw_norm _ _
  have hQt_A1 : (R_op t |>.comp (P_op.comp (R_op t))).toLinearMap.det =
      (t * (Real.sin (t * θ) / Real.sin θ) ^ (N - 1)) * (A_fn 1).det := by
    change _ = (t * (Real.sin (t * θ) / Real.sin θ) ^ (N - 1)) * (A_fn 1).toLinearMap.det
    rw [hQt_det, hA1_det]
    have hsθ_ne : Real.sin θ ≠ 0 := hsin_θ.ne'
    have hθ_ne : θ ≠ 0 := hθ_pos.ne'
    have hp_eq : (Real.sin (t * θ) / Real.sin θ) ^ (N - 1) * (Real.sin θ / θ) ^ (N - 1) =
        (Real.sin (t * θ) / θ) ^ (N - 1) := by
      rw [← mul_pow]
      congr 1
      field_simp
    linear_combination t * P_op.toLinearMap.det * hp_eq.symm
  have hQt_rpow : ((t * (Real.sin (t * θ) / Real.sin θ) ^ (N - 1)) ^ (N : ℝ)⁻¹) *
      (A_fn 1).det ^ (N : ℝ)⁻¹ =
      (R_op t |>.comp (P_op.comp (R_op t))).toLinearMap.det ^ (N : ℝ)⁻¹ := by
    rw [hQt_A1, Real.mul_rpow (mul_nonneg ht0.le (pow_nonneg (div_pos hsin_t hsin_θ).le _))
      hA1_det_nn]
  rw [← hCt_det, hQt_rpow]
  change _ ≤ (A_fn t).toLinearMap.det ^ (N : ℝ)⁻¹
  exact hmink

private theorem cems_jacobian_ne_case {N : ℕ} (hN : 2 ≤ N)
    {S₀ : Set (RoundSphere N 0 1)}
    {T_fn : ℝ → RoundSphere N 0 1 → RoundSphere N 0 1}
    {x : RoundSphere N 0 1} {V_x : Euc (N + 1)}
    {D_Vx : Euc (N + 1) →L[ℝ] Euc (N + 1)}
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_pi : θ < Real.pi)
    (w : (ℝ ∙ x.coeEuc)ᗮ) (hw_norm : ‖w‖ = 1)
    (B P_op : (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ)
    (hP_pos : P_op.toLinearMap.IsPositive)
    (hB_eq : B = (innerSL ℝ w).smulRight w +
      (θ * (Real.cos θ / Real.sin θ)) •
        (ContinuousLinearMap.id ℝ (ℝ ∙ x.coeEuc)ᗮ - (innerSL ℝ w).smulRight w) - P_op)
    (hV_w : V_x = -(θ • (w : Euc (N + 1))))
    (hDV_w : ∀ h : (ℝ ∙ x.coeEuc)ᗮ, D_Vx h = (θ * ⟪w, h⟫) • x.coeEuc + (B h : Euc (N + 1)))
    (hTx_coe : ∀ {t : ℝ}, 0 ≤ t →
      (T_fn t x).coeEuc = Real.cos (t * θ) • x.coeEuc + Real.sin (t * θ) • (w : Euc (N + 1)))
    (hL_raw_fderiv : ∀ t : ℝ,
      let v₀ := -(t • V_x)
      let dwt := -(t • D_Vx)
      HasFDerivWithinAt (fun z ↦ (T_fn t (radProj z)).coeEuc)
        ((((-Real.sinc ‖v₀‖) • innerSL ℝ v₀).comp dwt).smulRight x.coeEuc +
          Real.cos ‖v₀‖ • ContinuousLinearMap.id ℝ (Euc (N + 1)) +
          ((((‖v₀‖ * Real.cos ‖v₀‖ - Real.sin ‖v₀‖) / ‖v₀‖ ^ 3) • innerSL ℝ v₀).comp
            dwt).smulRight v₀ +
          Real.sinc ‖v₀‖ • dwt)
        (RoundSphere.coeEuc '' S₀) x.coeEuc) :
    ∃ D_amb : ℝ → (Euc (N + 1) →L[ℝ] Euc (N + 1)),
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ z ∈ radProj ⁻¹' S₀ ∩ Shell N, radProj z = x →
        HasFDerivWithinAt (radialExt (T_fn t)) (D_amb t) (radProj ⁻¹' S₀ ∩ Shell N) z) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        0 < |(D_amb t).det| ∧
        (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) (1 - t) θ).toReal +
          (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t θ).toReal *
            |(D_amb 1).det| ^ (N : ℝ)⁻¹ ≤
          |(D_amb t).det| ^ (N : ℝ)⁻¹ := by
  have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  have hx_ne : x.coeEuc ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_two.trans_le hN)
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_pi
  have hdim_W : Module.finrank ℝ (ℝ ∙ x.coeEuc)ᗮ = N := by
    have h1 := (ℝ ∙ x.coeEuc).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hx_ne, finrank_euclideanSpace_fin] at h1
    omega
  let dwt_op : ℝ → Euc (N + 1) →L[ℝ] Euc (N + 1) := fun t ↦ -(t • D_Vx)
  let L_raw : ℝ → Euc (N + 1) →L[ℝ] Euc (N + 1) := fun t ↦
    let v₀ := -(t • V_x)
    (((-Real.sinc ‖v₀‖) • innerSL ℝ v₀).comp (dwt_op t)).smulRight x.coeEuc +
      Real.cos ‖v₀‖ • ContinuousLinearMap.id ℝ (Euc (N + 1)) +
      ((((‖v₀‖ * Real.cos ‖v₀‖ - Real.sin ‖v₀‖) / ‖v₀‖ ^ 3) • innerSL ℝ v₀).comp
        (dwt_op t)).smulRight v₀ +
      Real.sinc ‖v₀‖ • dwt_op t
  let P_w : (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ := (innerSL ℝ w).smulRight w
  let P_perp : (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ :=
    ContinuousLinearMap.id ℝ (ℝ ∙ x.coeEuc)ᗮ - P_w
  let C_op : ℝ → (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ := fun t ↦
    (1 - t) • P_w + (Real.sin ((1 - t) * θ) / Real.sin θ) • P_perp
  let S_op : ℝ → (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ := fun t ↦
    t • P_w + (Real.sin (t * θ) / θ) • P_perp
  let A_fn : ℝ → (ℝ ∙ x.coeEuc)ᗮ →L[ℝ] (ℝ ∙ x.coeEuc)ᗮ := fun t ↦ C_op t + (S_op t).comp P_op
  obtain ⟨I_iso, hI_orth, hL_eq_I_A⟩ := exists_cems_parallel_transport hθ_pos hθ_pi w hw_norm
    B P_op hB_eq hV_w hDV_w hTx_coe L_raw (fun _ ↦ rfl) A_fn (fun _ ↦ rfl)
  obtain ⟨hA1_det_nn, hA_mink⟩ := cems_operator_minkowski_bound hN hdim_W hθ_pos hθ_pi w hw_norm
    P_op hP_pos A_fn (fun _ ↦ rfl)
  let D_amb : ℝ → Euc (N + 1) →L[ℝ] Euc (N + 1) := fun t ↦
    ambientExtCLM x.coeEuc (T_fn t x).coeEuc (I_iso t) (A_fn t)
  refine ⟨D_amb, ?_, ?_⟩
  · intro t ht z hz hrad
    have hd := hasFDerivWithinAt_radialExt (hL_raw_fderiv t) hz hrad
    refine hd.congr_fderiv ?_
    rw [← ContinuousLinearMap.comp_assoc, hL_eq_I_A ht]
    rfl
  · intro t ⟨ht0, ht1⟩
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have hTx_t_norm : ‖(T_fn t x).coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp (T_fn t x).toSphere.2
    have hTx_1_norm : ‖(T_fn 1 x).coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp (T_fn 1 x).toSphere.2
    have hdet_amb_t : |(D_amb t).det| = |(A_fn t).det| :=
      abs_det_ambientExtCLM hx_norm hTx_t_norm (I_iso t) (hI_orth ht0.le) (A_fn t)
    have hdet_amb_1 : |(D_amb 1).det| = |(A_fn 1).det| :=
      abs_det_ambientExtCLM hx_norm hTx_1_norm (I_iso 1) (hI_orth zero_le_one) (A_fn 1)
    obtain ⟨hAt_det_pos, hAt_ineq⟩ := hA_mink t ⟨ht0, ht1⟩
    rw [hdet_amb_t, abs_of_pos hAt_det_pos, hdet_amb_1, abs_of_nonneg hA1_det_nn]
    refine ⟨hAt_det_pos, ?_⟩
    have hsin_1mt : 0 < Real.sin ((1 - t) * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos h1mt hθ_pos)
        ((mul_lt_of_lt_one_left hθ_pos (by linarith)).trans hθ_pi)
    have hsin_t : 0 < Real.sin (t * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 hθ_pos)
        ((mul_lt_of_lt_one_left hθ_pos ht1).trans hθ_pi)
    have hN_sub1 : ((N - 1 : ℕ) : ℝ) / (N : ℝ) = 1 - 1 / (N : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_div, div_self hN_pos.ne']
    have hαN : Real.sqrt (((N : ℝ) - 1) / ((N : ℝ) - 1)) = 1 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hK_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      rw [div_self hK_pos.ne', Real.sqrt_one]
    have hτ_eval : ∀ {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
        (hsin_s : 0 < Real.sin (s * θ)),
        (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) s θ).toReal =
          (s * (Real.sin (s * θ) / Real.sin θ) ^ (N - 1)) ^ (N : ℝ)⁻¹ := by
      intro s hs0 hs1 hsin_s
      rw [distortionTau_sphere_eq_ofReal hN le_rfl hs0.le hs1.le hθ_pos.le hθ_pi,
        ite_eq_right hθ_pos.ne', hαN, one_mul]
      have hq_pos : 0 < Real.sin (s * θ) / Real.sin θ := div_pos hsin_s hsin_θ
      have hv_pos : 0 < s ^ (1 / (N : ℝ)) *
          (Real.sin (s * θ) / Real.sin θ) ^ (1 - 1 / (N : ℝ)) :=
        mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos hq_pos _)
      rw [ENNReal.toReal_ofReal hv_pos.le,
        Real.mul_rpow hs0.le (pow_nonneg hq_pos.le _), ← one_div,
        ← Real.rpow_natCast (Real.sin (s * θ) / Real.sin θ) (N - 1),
        ← Real.rpow_mul hq_pos.le, mul_one_div, hN_sub1]
    rw [hτ_eval h1mt (by linarith) hsin_1mt, hτ_eval ht0 ht1 hsin_t]
    exact hAt_ineq

/-- **CEMS Tangential Differential & Minkowski Determinant Bound (`2 ≤ N`)**: at any regular
point `x ∈ S₀` with `(x, y) ∈ K_contact` (`0 < t ≤ 1`), the ambient derivative `D_amb_t` of
`radialExt T_t` within `radProj ⁻¹' S₀ ∩ Shell N` has `|(D_amb_t).det| = A_t.det ≥ 0`, and for
`0 < t < 1` we have `0 < A_t.det` and
`τ_{N-1, N}^{(1-t)}(θ) + τ_{N-1, N}^{(t)}(θ) * |(D_amb_1).det| ^ (1/N) ≤
|(D_amb_t).det| ^ (1/N)`. -/
private theorem cems_ambient_jacobian_bound {N : ℕ} (hN : 2 ≤ N)
    {S₀ : Set (RoundSphere N 0 1)} {V : RoundSphere N 0 1 → Euc (N + 1)}
    {D_V : RoundSphere N 0 1 → (Euc (N + 1) →L[ℝ] Euc (N + 1))}
    (hV_orth_S₀ : ∀ u ∈ S₀, ⟪u.coeEuc, V u⟫ = 0)
    {x y : RoundSphere N 0 1} (hx : x ∈ S₀)
    (hDV_fderiv : HasFDerivWithinAt (fun w ↦ V (radProj w)) (D_V x)
      (RoundSphere.coeEuc '' S₀) x.coeEuc)
    (hDV_rad : ∀ h : (ℝ ∙ x.coeEuc)ᗮ, ⟪x.coeEuc, D_V x h⟫ = -⟪V x, h⟫)
    (hB_symm : ((unitTanProj x.coeEuc).comp
      ((D_V x).comp (ℝ ∙ x.coeEuc)ᗮ.subtypeL)).toLinearMap.IsSymmetric)
    (hP_pos : (tangentUpperOp x y -
      (unitTanProj x.coeEuc).comp
        ((D_V x).comp (ℝ ∙ x.coeEuc)ᗮ.subtypeL)).toLinearMap.IsPositive)
    (hy_exp : y = expSphere x (-V x)) (hV_norm : ‖V x‖ = dist x y) (hθ_pi : dist x y < Real.pi) :
    let T_fn : ℝ → RoundSphere N 0 1 → RoundSphere N 0 1 := fun s u ↦ expSphere u (-(s • V u))
    ∃ D_amb : ℝ → (Euc (N + 1) →L[ℝ] Euc (N + 1)),
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ z ∈ radProj ⁻¹' S₀ ∩ Shell N, radProj z = x →
        HasFDerivWithinAt (radialExt (T_fn t)) (D_amb t) (radProj ⁻¹' S₀ ∩ Shell N) z) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        0 < |(D_amb t).det| ∧
        (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) (1 - t) (dist x (T_fn 1 x))).toReal +
          (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t (dist x (T_fn 1 x))).toReal *
            |(D_amb 1).det| ^ (N : ℝ)⁻¹ ≤
          |(D_amb t).det| ^ (N : ℝ)⁻¹ := by
  intro T_fn
  have _ := hB_symm
  have hT1_eq_y : T_fn 1 x = y := by dsimp only [T_fn]; rw [one_smul, hy_exp]
  rw [hT1_eq_y]
  have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
  have hx_ne : x.coeEuc ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
  have hdim_W_raw : Module.finrank ℝ (ℝ ∙ x.coeEuc)ᗮ = N := by
    have h1 := (ℝ ∙ x.coeEuc).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hx_ne, finrank_euclideanSpace_fin] at h1
    omega
  set W_x := (ℝ ∙ x.coeEuc)ᗮ
  have hdim_W : Module.finrank ℝ W_x = N := hdim_W_raw
  have : Nontrivial W_x := Module.nontrivial_of_finrank_pos (by rw [hdim_W]; omega)
  set B : W_x →L[ℝ] W_x := (unitTanProj x.coeEuc).comp ((D_V x).comp W_x.subtypeL)
  set P_op : W_x →L[ℝ] W_x := tangentUpperOp x y - B
  let dwt_op : ℝ → Euc (N + 1) →L[ℝ] Euc (N + 1) := fun t ↦ -(t • D_V x)
  let L_raw : ℝ → Euc (N + 1) →L[ℝ] Euc (N + 1) := fun t ↦
    let v₀ := -(t • V x)
    (((-Real.sinc ‖v₀‖) • innerSL ℝ v₀).comp (dwt_op t)).smulRight x.coeEuc +
      Real.cos ‖v₀‖ • ContinuousLinearMap.id ℝ (Euc (N + 1)) +
      ((((‖v₀‖ * Real.cos ‖v₀‖ - Real.sin ‖v₀‖) / ‖v₀‖ ^ 3) • innerSL ℝ v₀).comp
        (dwt_op t)).smulRight v₀ +
      Real.sinc ‖v₀‖ • dwt_op t
  have hL_raw_fderiv : ∀ t : ℝ,
      HasFDerivWithinAt (fun w ↦ (T_fn t (radProj w)).coeEuc) (L_raw t)
        (RoundSphere.coeEuc '' S₀) x.coeEuc :=
    fun t ↦ hasFDerivWithinAt_expSphere_neg_smul hV_orth_S₀ hx hDV_fderiv t
  have hDV_decomp : ∀ h : W_x, D_V x h = -⟪V x, h⟫ • x.coeEuc + (B h : Euc (N + 1)) := by
    intro h
    dsimp only [B]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.subtype_apply, coe_unitTanProj_of_norm_one hx_norm,
      hDV_rad h]
    abel
  rcases eq_or_ne x y with rfl | hxy
  · -- Case `y = x`: `V x = 0`, `θ = 0`, `A_fn t = (1 - t) • id + t • P_op`.
    have hθ0 : dist x x = 0 := dist_self x
    have hVx0 : V x = 0 := norm_eq_zero.mp (by rw [hV_norm, hθ0])
    have hTx_eq : ∀ t : ℝ, T_fn t x = x := fun t ↦ by
      dsimp only [T_fn]; rw [hVx0, smul_zero, neg_zero]
      apply RoundSphere.ext; apply Subtype.ext
      change (expSphere x 0).coeEuc = x.coeEuc
      rw [coeEuc_expSphere_of_orth x (inner_zero_right _)]
      simp [expVec]
    have hPop_eq : P_op = ContinuousLinearMap.id ℝ W_x - B := by
      simp [P_op, tangentUpperOp]; rfl
    let A_fn : ℝ → W_x →L[ℝ] W_x := fun t ↦
      (1 - t) • ContinuousLinearMap.id ℝ W_x + t • P_op
    let ι₀ : W_x →ₗᵢ[ℝ] Euc (N + 1) := W_x.subtypeₗᵢ
    have hι₀_orth : ∀ u : W_x, ⟪x.coeEuc, ι₀ u⟫ = 0 := fun u ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
    let D_amb : ℝ → Euc (N + 1) →L[ℝ] Euc (N + 1) := fun t ↦
      ambientExtCLM x.coeEuc x.coeEuc ι₀ (A_fn t)
    have hL_eq_A : ∀ t : ℝ, (L_raw t).comp W_x.subtypeL =
        ι₀.toContinuousLinearMap.comp (A_fn t) := by
      intro t
      apply ContinuousLinearMap.ext; intro h
      have hDV_h : D_V x h = (B h : Euc (N + 1)) := by
        rw [hDV_decomp h, hVx0, inner_zero_left, neg_zero, zero_smul, zero_add]
      dsimp only [L_raw, dwt_op, A_fn, ι₀]
      rw [hPop_eq]
      simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, neg_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Submodule.coe_subtypeL,
        Submodule.subtype_apply, LinearIsometry.coe_toContinuousLinearMap,
        Submodule.coe_subtypeₗᵢ, hDV_h, hVx0, smul_zero, neg_zero, norm_zero, Real.cos_zero,
        Real.sinc_zero, inner_zero_left, zero_smul, one_smul, Submodule.coe_add,
        Submodule.coe_sub, Submodule.coe_smul_of_tower]
      generalize (B h : Euc (N + 1)) = bh, (h : Euc (N + 1)) = hv
      module
    refine ⟨D_amb, ?_, ?_⟩
    · intro t _ z hz hrad
      have hd := hasFDerivWithinAt_radialExt (hL_raw_fderiv t) hz hrad
      refine hd.congr_fderiv ?_
      rw [hTx_eq t, ← ContinuousLinearMap.comp_assoc, hL_eq_A t]
      rfl
    · intro t ⟨ht0, ht1⟩
      have h1mt : 0 < 1 - t := sub_pos.mpr ht1
      have hdet_amb_t : |(D_amb t).det| = |(A_fn t).det| :=
        abs_det_ambientExtCLM hx_norm hx_norm ι₀ hι₀_orth (A_fn t)
      have hdet_amb_1 : |(D_amb 1).det| = |(A_fn 1).det| :=
        abs_det_ambientExtCLM hx_norm hx_norm ι₀ hι₀_orth (A_fn 1)
      have hA1_eq : A_fn 1 = P_op := by ext u; simp [A_fn]
      have hA1_det_nn : 0 ≤ (A_fn 1).det := hA1_eq ▸ hP_pos.det_nonneg
      let C_lin : W_x →ₗ[ℝ] W_x := ((1 - t) • ContinuousLinearMap.id ℝ W_x).toLinearMap
      let Q_lin : W_x →ₗ[ℝ] W_x := (t • P_op).toLinearMap
      have hC_pos : C_lin.IsPositive :=
        ⟨fun u₁ u₂ ↦ by
          simp [C_lin, ContinuousLinearMap.toLinearMap_smul, real_inner_smul_left,
            inner_smul_right],
         fun u ↦ by
          simp only [RCLike.re_to_real, C_lin, ContinuousLinearMap.toLinearMap_smul,
            ContinuousLinearMap.coe_id, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
            real_inner_smul_left, real_inner_self_eq_norm_sq]
          positivity⟩
      have hQ_pos : Q_lin.IsPositive :=
        ⟨fun u₁ u₂ ↦ by
          simp only [Q_lin, ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply,
            real_inner_smul_left, inner_smul_right, hP_pos.isSymmetric u₁ u₂],
         fun u ↦ by
          simp only [RCLike.re_to_real, Q_lin, ContinuousLinearMap.toLinearMap_smul,
            LinearMap.smul_apply, real_inner_smul_left]
          exact mul_nonneg ht0.le (by simpa using hP_pos.re_inner_nonneg_left u)⟩
      have hAt_det_pos : 0 < (A_fn t).det := by
        change 0 < (C_lin + Q_lin).det
        refine det_pos_of_isPositive_coercive hC_pos hQ_pos fun u hu ↦ ?_
        simp only [C_lin, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
          LinearMap.smul_apply, LinearMap.id_coe, id_eq, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        exact mul_pos h1mt (sq_pos_of_pos (norm_pos_iff.mpr hu))
      rw [hdet_amb_t, abs_of_pos hAt_det_pos, hdet_amb_1, abs_of_nonneg hA1_det_nn, hA1_eq]
      refine ⟨hAt_det_pos, ?_⟩
      have hmink := hC_pos.det_rpow_add_det_rpow_le hQ_pos
      rw [hdim_W] at hmink
      have hC_det : C_lin.det ^ (N : ℝ)⁻¹ = 1 - t := by
        dsimp only [C_lin]
        rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
          hdim_W, LinearMap.det_id, mul_one,
          Real.pow_rpow_inv_natCast h1mt.le (by omega)]
      have hQ_det : Q_lin.det ^ (N : ℝ)⁻¹ = t * P_op.det ^ (N : ℝ)⁻¹ := by
        dsimp only [Q_lin]
        change (t • P_op.toLinearMap).det ^ (N : ℝ)⁻¹ = t * P_op.toLinearMap.det ^ (N : ℝ)⁻¹
        rw [LinearMap.det_smul, hdim_W, Real.mul_rpow (pow_nonneg ht0.le N) hP_pos.det_nonneg,
          Real.pow_rpow_inv_natCast ht0.le (by omega)]
      have hτ0 : (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) (1 - t) (dist x x)).toReal =
          1 - t := by
        rw [hθ0, distortionTau_sphere_eq_ofReal hN le_rfl h1mt.le (sub_le_self 1 ht0.le)
          le_rfl Real.pi_pos]
        simp [ENNReal.toReal_ofReal h1mt.le]
      have hτ1 : (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t (dist x x)).toReal = t := by
        rw [hθ0, distortionTau_sphere_eq_ofReal hN le_rfl ht0.le ht1.le le_rfl Real.pi_pos]
        simp [ENNReal.toReal_ofReal ht0.le]
      rw [hτ0, hτ1, ← hC_det, ← hQ_det]
      exact hmink
  · -- Case `y ≠ x`: prepare unit direction `w` and delegate to `cems_jacobian_ne_case`!
    have hyx : y ≠ x := hxy.symm
    set θ := dist x y
    have hθ_pos : 0 < θ := dist_pos.mpr hxy
    have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_pi
    have hy_norm : ‖y.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp y.toSphere.2
    have hinner_xy : ⟪x.coeEuc, y.coeEuc⟫ = Real.cos θ := by
      have habs : |⟪x.coeEuc, y.coeEuc⟫| ≤ 1 := by
        simpa [hx_norm, hy_norm] using abs_real_inner_le_norm x.coeEuc y.coeEuc
      have hd := RoundSphere.dist_eq_mul_arccos (N := N) (c := 0) one_pos x y
      simp only [one_mul, sub_zero, inv_one, one_smul, RoundSphere.val] at hd
      change θ = Real.arccos ⟪x.coeEuc, y.coeEuc⟫ at hd
      rw [hd, Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]
    let w_euc : Euc (N + 1) := (Real.sin θ)⁻¹ • (y.coeEuc - Real.cos θ • x.coeEuc)
    have hxw : ⟪x.coeEuc, w_euc⟫ = 0 := by
      dsimp only [w_euc]
      rw [inner_smul_right, inner_sub_right, hinner_xy, inner_smul_right,
        real_inner_self_eq_norm_sq, hx_norm]; ring
    have hw_norm_euc : ‖w_euc‖ = 1 := by
      have hsq : ‖y.coeEuc - Real.cos θ • x.coeEuc‖ ^ 2 = Real.sin θ ^ 2 := by
        rw [norm_sub_sq_real, hy_norm, norm_smul, Real.norm_eq_abs, hx_norm, mul_one, sq_abs,
          inner_smul_right, real_inner_comm x.coeEuc y.coeEuc, hinner_xy]
        linarith [Real.sin_sq_add_cos_sq θ]
      have hn : ‖y.coeEuc - Real.cos θ • x.coeEuc‖ = Real.sin θ :=
        (sq_eq_sq₀ (norm_nonneg _) hsin_θ.le).mp hsq
      dsimp only [w_euc]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_θ, hn,
        inv_mul_cancel₀ hsin_θ.ne']
    have hy_decomp : y.coeEuc = Real.cos θ • x.coeEuc + Real.sin θ • w_euc := by
      dsimp only [w_euc]; rw [smul_inv_smul₀ hsin_θ.ne']; abel
    have hV_w : V x = -(θ • w_euc) := by
      have hexp := congrArg RoundSphere.coeEuc hy_exp
      rw [coeEuc_expSphere_of_orth x (by rw [inner_neg_right, hV_orth_S₀ x hx, neg_zero]),
        hy_decomp] at hexp
      dsimp only [expVec] at hexp
      rw [norm_neg, hV_norm, Real.sinc_of_ne_zero hθ_pos.ne', smul_neg, ← neg_smul] at hexp
      have hsub := add_left_cancel hexp
      have h1 := congrArg (-(θ / Real.sin θ) • ·) hsub
      rw [smul_smul _ _ w_euc, smul_smul _ _ (V x)] at h1
      have hc1 : -(θ / Real.sin θ) * -(Real.sin θ / θ) = 1 := by
        field_simp [hsin_θ.ne', hθ_pos.ne']
      have hc2 : -(θ / Real.sin θ) * Real.sin θ = -θ := by
        field_simp [hsin_θ.ne']
      rw [hc1, one_smul, hc2, neg_smul] at h1
      exact h1.symm
    let w : W_x := ⟨w_euc, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hxw⟩
    have hw_norm : ‖w‖ = 1 := hw_norm_euc
    have hw_proj_eq : unitTanProj x.coeEuc w_euc = w :=
      unitTanProj_eq_self_of_mem hx_norm w
    have hM_eq : tangentUpperOp x y =
        (innerSL ℝ w).smulRight w +
          (θ * (Real.cos θ / Real.sin θ)) •
            (ContinuousLinearMap.id ℝ W_x - (innerSL ℝ w).smulRight w) := by
      dsimp only [tangentUpperOp]
      rw [dite_eq_right hyx]
      change (let w' := unitTanProj x.coeEuc w_euc; _) = _
      rw [hw_proj_eq]
    have hB_eq : B = (innerSL ℝ w).smulRight w +
        (θ * (Real.cos θ / Real.sin θ)) •
          (ContinuousLinearMap.id ℝ W_x - (innerSL ℝ w).smulRight w) - P_op := by
      dsimp only [P_op]; rw [hM_eq]; abel
    have hDV_w : ∀ h : W_x, D_V x h = (θ * ⟪w, h⟫) • x.coeEuc + (B h : Euc (N + 1)) := by
      intro h
      rw [hDV_decomp h, hV_w, inner_neg_left, real_inner_smul_left, neg_neg]
      rfl
    have hTx_coe : ∀ {t : ℝ}, 0 ≤ t →
        (T_fn t x).coeEuc = Real.cos (t * θ) • x.coeEuc + Real.sin (t * θ) • (w : Euc (N + 1)) := by
      intro t ht0
      dsimp only [T_fn]
      rw [hV_w, smul_neg, neg_neg, smul_smul,
        coeEuc_expSphere_of_orth x (by rw [inner_smul_right, hxw, mul_zero])]
      dsimp only [expVec]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hθ_pos.le), hw_norm_euc,
        mul_one]
      rcases ht0.eq_or_lt with rfl | ht_pos
      · simp
      · have htθ_ne : t * θ ≠ 0 := (mul_pos ht_pos hθ_pos).ne'
        rw [Real.sinc_of_ne_zero htθ_ne, smul_smul, div_mul_cancel₀ _ htθ_ne]
    exact cems_jacobian_ne_case hN hθ_pos hθ_pi w hw_norm B P_op hP_pos hB_eq hV_w hDV_w
      hTx_coe hL_raw_fderiv

end CEMSJacobianInequality

/-! ### 6. Unconditional `CD(N - 1, N)` on $S^N(0, 1)$ and Homothetic / `CD(K, ∞)` Consequences -/

section UnitSphereAndGeneralSphereCD

private theorem lipschitz_potential_continuous {N : ℕ} {f g : RoundSphere N 0 1 → ℝ}
    (hfg : ∀ a b, f a + g b ≤ dist a b ^ 2 / 2)
    (hf_inf : ∀ a, f a = ⨅ b, (dist a b ^ 2 / 2 - g b)) : Continuous f := by
  have : Nonempty (RoundSphere N 0 1) := RoundSphere.nonempty_of_nonneg zero_le_one
  have hle : ∀ a₁ a₂ : RoundSphere N 0 1, f a₁ - f a₂ ≤ Real.pi * dist a₁ a₂ := by
    intro a₁ a₂
    have hle_b : ∀ b, f a₁ - Real.pi * dist a₁ a₂ ≤ dist a₂ b ^ 2 / 2 - g b := fun b ↦ by
      have h1 : f a₁ ≤ dist a₁ b ^ 2 / 2 - g b := by linarith [hfg a₁ b]
      have hd1 : dist a₁ b ≤ Real.pi := dist_unitSphere_le_pi a₁ b
      have hd2 : dist a₂ b ≤ Real.pi := dist_unitSphere_le_pi a₂ b
      have htri : dist a₁ b - dist a₂ b ≤ dist a₁ a₂ :=
        sub_le_iff_le_add.mpr (dist_triangle a₁ a₂ b)
      have hsum : 0 ≤ dist a₁ b + dist a₂ b ∧ dist a₁ b + dist a₂ b ≤ 2 * Real.pi :=
        ⟨add_nonneg dist_nonneg dist_nonneg, by linarith⟩
      have hprod : (dist a₁ b - dist a₂ b) * (dist a₁ b + dist a₂ b) ≤
          dist a₁ a₂ * (2 * Real.pi) := by
        rcases le_or_gt 0 (dist a₁ b - dist a₂ b) with hnn | hneg
        · exact mul_le_mul htri hsum.2 hsum.1 dist_nonneg
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg.le hsum.1) (by positivity)
      linarith [show dist a₁ b ^ 2 / 2 - dist a₂ b ^ 2 / 2 =
        (dist a₁ b - dist a₂ b) * (dist a₁ b + dist a₂ b) / 2 by ring]
    linarith [hf_inf a₂ ▸ le_ciInf hle_b]
  exact (LipschitzWith.of_dist_le_mul (K := ⟨Real.pi, Real.pi_pos.le⟩) fun a₁ a₂ ↦ by
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨hle a₁ a₂, dist_comm a₁ a₂ ▸ hle a₂ a₁⟩).continuous

private theorem continuous_expSphere (N : ℕ) :
    Continuous fun p : RoundSphere N 0 1 × Euc (N + 1) ↦ expSphere p.1 p.2 := by
  let proj_tan : RoundSphere N 0 1 × Euc (N + 1) → Euc (N + 1) :=
    fun p ↦ p.2 - ⟪p.1.coeEuc, p.2⟫ • p.1.coeEuc
  have hcoe_cont : Continuous (RoundSphere.coeEuc (N := N) (c := 0) (r := 1)) :=
    RoundSphere.continuous_toSphere.subtype_val
  have hproj_cont : Continuous proj_tan :=
    continuous_snd.sub
      ((Continuous.inner (𝕜 := ℝ) (hcoe_cont.comp continuous_fst) continuous_snd).smul
        (hcoe_cont.comp continuous_fst))
  have hexp_cont : Continuous fun p : RoundSphere N 0 1 × Euc (N + 1) ↦
      expVec p.1.coeEuc (proj_tan p) :=
    ((Real.continuous_cos.comp hproj_cont.norm).smul (hcoe_cont.comp continuous_fst)).add
      ((Real.continuous_sinc.comp hproj_cont.norm).smul hproj_cont)
  have hproj_eq : ∀ p : RoundSphere N 0 1 × Euc (N + 1),
      (unitTanProj p.1.coeEuc p.2 : Euc (N + 1)) = proj_tan p := fun p ↦
    coe_unitTanProj_of_norm_one (mem_sphere_zero_iff_norm.mp p.1.toSphere.2) p.2
  refine (RoundSphere.continuous_ofSphere.comp (Continuous.subtype_mk hexp_cont ?_)).congr
    fun p ↦ ?_
  · intro p
    rw [← hproj_eq p, mem_sphere_zero_iff_norm]
    exact norm_expVec_eq_one (mem_sphere_zero_iff_norm.mp p.1.toSphere.2)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (unitTanProj p.1.coeEuc p.2).2)
  · apply RoundSphere.ext; apply Subtype.ext
    change expVec p.1.coeEuc (proj_tan p) = expVec p.1.coeEuc (unitTanProj p.1.coeEuc p.2)
    rw [hproj_eq p]

private theorem measurable_distortionTau_dist {N : ℕ} (hN : 2 ≤ N) {N' : ℝ}
    (hN' : (N : ℝ) ≤ N') (s : ℝ) :
    Measurable fun z : RoundSphere N 0 1 × RoundSphere N 0 1 ↦
      TauCeti.distortionTau ((N : ℝ) - 1) N' s (dist z.1 z.2) := by
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN'1 : 1 < N' := by linarith
  have hm_sig : Measurable fun θ : ℝ ↦
      TauCeti.distortionSigma ((N : ℝ) - 1) (N' - 1) s θ := by
    have hm0 : 0 < N' - 1 := by linarith
    have hq_m : Measurable fun θ : ℝ ↦ ((N : ℝ) - 1) * θ ^ 2 :=
      (continuous_const.mul (continuous_pow 2)).measurable
    have hr_pos : Measurable fun θ : ℝ ↦
        Real.sqrt (((N : ℝ) - 1) * θ ^ 2 / (N' - 1)) :=
      (Real.continuous_sqrt.comp
        ((continuous_const.mul (continuous_pow 2)).div_const (N' - 1))).measurable
    have hb_pos : Measurable fun θ : ℝ ↦
        ENNReal.ofReal (Real.sin (s * Real.sqrt (((N : ℝ) - 1) * θ ^ 2 / (N' - 1))) /
          Real.sin (Real.sqrt (((N : ℝ) - 1) * θ ^ 2 / (N' - 1)))) :=
      ENNReal.measurable_ofReal.comp
        ((Real.continuous_sin.measurable.comp (measurable_const.mul hr_pos)).div
          (Real.continuous_sin.measurable.comp hr_pos))
    have heq_fn : (fun θ : ℝ ↦ TauCeti.distortionSigma ((N : ℝ) - 1) (N' - 1) s θ) =
        fun θ ↦ if (N' - 1) * Real.pi ^ 2 ≤ ((N : ℝ) - 1) * θ ^ 2 then ⊤
          else if θ = 0 then ENNReal.ofReal s
          else ENNReal.ofReal (Real.sin (s * Real.sqrt (((N : ℝ) - 1) * θ ^ 2 / (N' - 1))) /
            Real.sin (Real.sqrt (((N : ℝ) - 1) * θ ^ 2 / (N' - 1)))) := by
      ext θ
      split_ifs with h1 h2
      · exact TauCeti.distortionSigma_eq_top_of_le hm0 h1
      · rw [h2]; exact TauCeti.distortionSigma_zero_right
      · have hpos : 0 < ((N : ℝ) - 1) * θ ^ 2 :=
          mul_pos (by linarith) (sq_pos_of_ne_zero h2)
        exact TauCeti.distortionSigma_of_pos hpos (lt_of_not_ge h1)
    rw [heq_fn]
    exact Measurable.ite (measurableSet_le measurable_const hq_m) measurable_const
      (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
        hb_pos)
  have heq_tau : (fun θ : ℝ ↦ TauCeti.distortionTau ((N : ℝ) - 1) N' s θ) =
      fun θ ↦ if (N' - 1) * Real.pi ^ 2 ≤ ((N : ℝ) - 1) * θ ^ 2 then ⊤
        else ENNReal.ofReal s ^ (1 / N') *
          TauCeti.distortionSigma ((N : ℝ) - 1) (N' - 1) s θ ^ (1 - 1 / N') := by
    ext θ
    split_ifs with hpi
    · exact TauCeti.distortionTau_eq_top_of_le hN'1 hpi
    · exact TauCeti.distortionTau_of_one_lt hN'1 (lt_of_not_ge hpi)
  have heq_comp : (fun z : RoundSphere N 0 1 × RoundSphere N 0 1 ↦
      TauCeti.distortionTau ((N : ℝ) - 1) N' s (dist z.1 z.2)) =
      (fun θ : ℝ ↦ if (N' - 1) * Real.pi ^ 2 ≤ ((N : ℝ) - 1) * θ ^ 2 then ⊤
        else ENNReal.ofReal s ^ (1 / N') *
          TauCeti.distortionSigma ((N : ℝ) - 1) (N' - 1) s θ ^ (1 - 1 / N')) ∘
        (fun z : RoundSphere N 0 1 × RoundSphere N 0 1 ↦ dist z.1 z.2) := by
    ext z; exact congrFun heq_tau (dist z.1 z.2)
  rw [heq_comp]
  exact (Measurable.ite (measurableSet_le measurable_const
    ((continuous_const.mul (continuous_pow 2)).measurable)) measurable_const
    (measurable_const.mul (hm_sig.pow_const _))).comp
    (continuous_fst.dist continuous_snd).measurable

private theorem exists_measurable_spherical_jacobian {N : ℕ}
    {T : RoundSphere N 0 1 → RoundSphere N 0 1}
    {D : RoundSphere N 0 1 → (Euc (N + 1) →L[ℝ] Euc (N + 1))}
    {S_sub : Set (RoundSphere N 0 1)} (hS_meas : MeasurableSet S_sub)
    (hfderiv : ∀ x ∈ S_sub, ∀ z ∈ radProj ⁻¹' S_sub ∩ Shell N, radProj z = x →
      HasFDerivWithinAt (radialExt T) (D x) (radProj ⁻¹' S_sub ∩ Shell N) z) :
    ∃ (J : RoundSphere N 0 1 → ℝ≥0∞) (S_out : Set (RoundSphere N 0 1)),
      Measurable J ∧ MeasurableSet S_out ∧ S_out ⊆ S_sub ∧
      roundSphereMeasure N 0 1 (S_sub \ S_out) = 0 ∧
      ∀ x ∈ S_out, J x = ENNReal.ofReal |(D x).det| := by
  set cone_sub := radProj ⁻¹' S_sub ∩ Shell N
  have hcone_meas : MeasurableSet cone_sub :=
    (hS_meas.preimage (measurable_radProj N)).inter (measurableSet_Shell N)
  have hfderiv_cone : ∀ z ∈ cone_sub,
      HasFDerivWithinAt (radialExt T) (D (radProj z)) cone_sub z :=
    fun z hz ↦ hfderiv (radProj z) hz.1 z hz rfl
  have hae_m := aemeasurable_ofReal_abs_det_fderivWithin (μ := volume) hcone_meas hfderiv_cone
  let J_euc : Euc (N + 1) → ℝ≥0∞ :=
    hae_m.mk (fun z ↦ ENNReal.ofReal |(D (radProj z)).det|)
  have hJ_euc_meas : Measurable J_euc := hae_m.measurable_mk
  let Bad_raw : Set (Euc (N + 1)) :=
    {z ∈ cone_sub | ENNReal.ofReal |(D (radProj z)).det| ≠ J_euc z}
  have hBad_vol : volume Bad_raw = 0 := by
    have hae_eq := (ae_restrict_iff' hcone_meas).mp hae_m.ae_eq_mk
    exact measure_eq_zero_iff_ae_notMem.mpr (hae_eq.mono fun z hz ⟨hzc, hne⟩ ↦ hne (hz hzc))
  let M_bad := toMeasurable volume Bad_raw
  obtain ⟨r₀, ⟨hr₀_pos, hr₀_lt1⟩, hr₀_null⟩ :=
    exists_radius_null_slice (measurableSet_toMeasurable volume Bad_raw)
      (by rw [measure_toMeasurable, hBad_vol])
  let J : RoundSphere N 0 1 → ℝ≥0∞ := fun x ↦ J_euc (r₀ • x.coeEuc)
  have hJ_meas : Measurable J :=
    hJ_euc_meas.comp (RoundSphere.measurableEmbedding_coeEuc.measurable.const_smul r₀)
  let S_bad_slice : Set (RoundSphere N 0 1) := {x | r₀ • x.coeEuc ∈ M_bad}
  have hS_bad_meas : MeasurableSet S_bad_slice :=
    (measurableSet_toMeasurable volume Bad_raw).preimage
      (RoundSphere.measurableEmbedding_coeEuc.measurable.const_smul r₀)
  let S_out : Set (RoundSphere N 0 1) := S_sub \ S_bad_slice
  refine ⟨J, S_out, hJ_meas, hS_meas.diff hS_bad_meas, sdiff_subset, ?_, ?_⟩
  · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hr₀_null
    exact by_contra fun hnot ↦ hx2 ⟨hx1, hnot⟩
  · intro x ⟨hx_sub, hx_not_M⟩
    have hx_norm : ‖x.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp x.toSphere.2
    have hx_ne : x.coeEuc ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
    have hrz_cone : r₀ • x.coeEuc ∈ cone_sub := by
      refine ⟨?_, ?_⟩
      · change radProj (r₀ • x.coeEuc) ∈ S_sub
        rwa [radProj_smul_of_pos hr₀_pos hx_ne, radProj_coeEuc]
      · simp only [Shell, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos,
          hx_norm, mul_one]
        exact ⟨hr₀_pos, hr₀_lt1⟩
    have hnot_bad : r₀ • x.coeEuc ∉ Bad_raw :=
      fun hb ↦ hx_not_M (subset_toMeasurable volume Bad_raw hb)
    have heq : ENNReal.ofReal |(D (radProj (r₀ • x.coeEuc))).det| =
        J_euc (r₀ • x.coeEuc) :=
      by_contra fun hne ↦ hnot_bad ⟨hrz_cone, hne⟩
    rw [radProj_smul_of_pos hr₀_pos hx_ne, radProj_coeEuc] at heq
    exact heq.symm

private theorem ennreal_pointwise_renyi_bound {N : ℕ} (hN : 2 ≤ N) {N' t θ r₀ j_t j_1 : ℝ}
    (hN' : (N : ℝ) ≤ N') (ht0 : 0 < t) (ht1 : t < 1) (hθ0 : 0 ≤ θ) (hθ_lt_pi : θ < Real.pi)
    (hr₀_pos : 0 < r₀) (hjt_pos : 0 < j_t) (hj1_pos : 0 < j_1)
    (hN_ineq : (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) (1 - t) θ).toReal +
      (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t θ).toReal * j_1 ^ (N : ℝ)⁻¹ ≤
      j_t ^ (N : ℝ)⁻¹) :
    ENNReal.ofReal r₀ *
      (TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) θ *
          (ENNReal.ofReal r₀) ^ (-N'⁻¹) +
        TauCeti.distortionTau ((N : ℝ) - 1) N' t θ *
          (ENNReal.ofReal r₀ / ENNReal.ofReal j_1) ^ (-N'⁻¹)) ≤
      ENNReal.ofReal j_t *
        ((ENNReal.ofReal r₀ / ENNReal.ofReal j_t) *
          (ENNReal.ofReal r₀ / ENNReal.ofReal j_t) ^ (-N'⁻¹)) := by
  have hN'_ineq := distortionTau_sphere_dim_mono hN hN' ht0 ht1 hθ0 hθ_lt_pi hjt_pos hj1_pos
    hN_ineq
  rw [← ENNReal.ofReal_div_of_pos hjt_pos, ← ENNReal.ofReal_div_of_pos hj1_pos]
  have hτ0_ofReal : TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) θ =
      ENNReal.ofReal ((TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) θ).toReal) := by
    refine (ENNReal.ofReal_toReal ?_).symm
    rw [distortionTau_sphere_eq_ofReal hN hN' (sub_pos.mpr ht1).le (sub_le_self 1 ht0.le)
      hθ0 hθ_lt_pi]
    exact ENNReal.ofReal_ne_top
  have hτ1_ofReal : TauCeti.distortionTau ((N : ℝ) - 1) N' t θ =
      ENNReal.ofReal ((TauCeti.distortionTau ((N : ℝ) - 1) N' t θ).toReal) := by
    refine (ENNReal.ofReal_toReal ?_).symm
    rw [distortionTau_sphere_eq_ofReal hN hN' ht0.le ht1.le hθ0 hθ_lt_pi]
    exact ENNReal.ofReal_ne_top
  rw [hτ0_ofReal, hτ1_ofReal]
  have hrpow_ofReal : ∀ {a : ℝ} (ha : 0 < a),
      (ENNReal.ofReal a) ^ (-N'⁻¹) = ENNReal.ofReal (a ^ (-N'⁻¹)) := fun {a} ha ↦ by
    rw [ENNReal.ofReal_rpow_of_pos ha]
  rw [hrpow_ofReal hr₀_pos, hrpow_ofReal (div_pos hr₀_pos hj1_pos),
    hrpow_ofReal (div_pos hr₀_pos hjt_pos)]
  set τ₀ := (TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) θ).toReal
  set τ₁ := (TauCeti.distortionTau ((N : ℝ) - 1) N' t θ).toReal
  have hτ0_nn : 0 ≤ τ₀ := ENNReal.toReal_nonneg
  have hτ1_nn : 0 ≤ τ₁ := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul hτ0_nn, ← ENNReal.ofReal_mul hτ1_nn,
    ← ENNReal.ofReal_add (mul_nonneg hτ0_nn (Real.rpow_nonneg hr₀_pos.le _))
      (mul_nonneg hτ1_nn (Real.rpow_nonneg (div_pos hr₀_pos hj1_pos).le _)),
    ← ENNReal.ofReal_mul hr₀_pos.le,
    ← ENNReal.ofReal_mul (div_pos hr₀_pos hjt_pos).le,
    ← ENNReal.ofReal_mul hjt_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlhs_alg : r₀ * (τ₀ * r₀ ^ (-N'⁻¹) + τ₁ * (r₀ / j_1) ^ (-N'⁻¹)) =
      (r₀ * r₀ ^ (-N'⁻¹)) * (τ₀ + τ₁ * j_1 ^ N'⁻¹) := by
    rw [Real.div_rpow hr₀_pos.le hj1_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg_one (_ ^ (-N'⁻¹)), ← Real.rpow_mul hj1_pos.le, neg_mul_neg, mul_one]
    ring
  have hrhs_alg : j_t * (r₀ / j_t * (r₀ / j_t) ^ (-N'⁻¹)) =
      (r₀ * r₀ ^ (-N'⁻¹)) * j_t ^ N'⁻¹ := by
    rw [Real.div_rpow hr₀_pos.le hjt_pos.le]
    have hjt_inv : j_t * (r₀ / j_t * (r₀ ^ (-N'⁻¹) / j_t ^ (-N'⁻¹))) =
        (r₀ * r₀ ^ (-N'⁻¹)) * (j_t ^ (-N'⁻¹))⁻¹ := by
      field_simp [hjt_pos.ne', (Real.rpow_pos_of_pos hjt_pos (-N'⁻¹)).ne']
    rw [hjt_inv, ← Real.rpow_neg_one (j_t ^ (-N'⁻¹)), ← Real.rpow_mul hjt_pos.le,
      neg_mul_neg, mul_one]
  rw [hlhs_alg, hrhs_alg]
  exact mul_le_mul_of_nonneg_left hN'_ineq (mul_nonneg hr₀_pos.le (Real.rpow_nonneg hr₀_pos.le _))

private def radGrad {N : ℕ} (φ : RoundSphere N 0 1 → ℝ) (x : RoundSphere N 0 1) : Euc (N + 1) :=
  (∇ fun z ↦ φ (radProj z)) x.coeEuc

private def mccannMap {N : ℕ} (φ : RoundSphere N 0 1 → ℝ) (t : ℝ)
    (x : RoundSphere N 0 1) : RoundSphere N 0 1 :=
  expSphere x (-(t • radGrad φ x))

private theorem exists_unitSphere_base_locus {N : ℕ} (hN : 2 ≤ N)
    {φ ψ : RoundSphere N 0 1 → ℝ}
    {ν₀ ν₁ : Measure (RoundSphere N 0 1)} [IsFiniteMeasure ν₀]
    (hac₀_m : ν₀ ≪ roundSphereMeasure N 0 1) (hac₁_m : ν₁ ≪ roundSphereMeasure N 0 1)
    {S₀_φ : Set (RoundSphere N 0 1)}
    {D_V_φ : RoundSphere N 0 1 → (Euc (N + 1) →L[ℝ] Euc (N + 1))}
    (hS₀_φ_diff : ∀ x ∈ S₀_φ, DifferentiableAt ℝ (fun z ↦ φ (radProj z)) x.coeEuc)
    (hS₀_φ_fderiv : ∀ x ∈ S₀_φ, HasFDerivWithinAt
      (fun w ↦ radGrad φ (radProj w)) (D_V_φ x) (RoundSphere.coeEuc '' S₀_φ) x.coeEuc)
    (hS₀_φ_rad : ∀ x ∈ S₀_φ, ∀ h : (ℝ ∙ x.coeEuc)ᗮ,
      ⟪x.coeEuc, D_V_φ x h⟫ = -⟪radGrad φ x, h⟫)
    (hS₀_φ_pos : ∀ x ∈ S₀_φ,
      let B := (unitTanProj x.coeEuc).comp (D_V_φ x |>.comp (ℝ ∙ x.coeEuc)ᗮ.subtypeL)
      B.toLinearMap.IsSymmetric ∧
        ∀ y : RoundSphere N 0 1, φ x + ψ y = dist x y ^ 2 / 2 →
          (tangentUpperOp x y - B).toLinearMap.IsPositive)
    {S_inv : Set (RoundSphere N 0 1)} (hS_inv_meas : MeasurableSet S_inv)
    (hS_inv_sub_φ : S_inv ⊆ S₀_φ)
    (hS_inv_contact : ∀ x ∈ S_inv,
      φ x + ψ (mccannMap φ 1 x) = dist x (mccannMap φ 1 x) ^ 2 / 2)
    (hS_inv_props : ∀ x ∈ S_inv,
      ⟪x.coeEuc, radGrad φ x⟫ = 0 ∧ dist x (mccannMap φ 1 x) = ‖radGrad φ x‖ ∧
        ‖radGrad φ x‖ < Real.pi)
    (hν₀_Sinv_compl : ν₀ S_invᶜ = 0)
    (hm_T1 : Measurable (mccannMap φ 1))
    (hν₁_eq_map : ν₁ = ν₀.map (mccannMap φ 1))
    (hinj_T1 : InjOn (mccannMap φ 1) S_inv) :
    ∃ (D_amb_sel : RoundSphere N 0 1 → ℝ → (Euc (N + 1) →L[ℝ] Euc (N + 1)))
      (S_base : Set (RoundSphere N 0 1)) (J_1 : RoundSphere N 0 1 → ℝ≥0∞),
      MeasurableSet S_base ∧ S_base ⊆ S_inv ∧ ν₀ S_baseᶜ = 0 ∧
      (∀ {S_sub : Set (RoundSphere N 0 1)}, S_sub ⊆ S_inv →
        ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S_sub, ∀ z ∈ radProj ⁻¹' S_sub ∩ Shell N, radProj z = x →
          HasFDerivWithinAt (radialExt (mccannMap φ t)) (D_amb_sel x t)
            (radProj ⁻¹' S_sub ∩ Shell N) z) ∧
      (∀ x ∈ S_inv, ∀ t ∈ Ioo (0 : ℝ) 1,
        0 < |(D_amb_sel x t).det| ∧
        (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) (1 - t) (dist x (mccannMap φ 1 x))).toReal +
          (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t (dist x (mccannMap φ 1 x))).toReal *
            |(D_amb_sel x 1).det| ^ (N : ℝ)⁻¹ ≤
          |(D_amb_sel x t).det| ^ (N : ℝ)⁻¹) ∧
      (∀ x ∈ S_base, J_1 x = ENNReal.ofReal |(D_amb_sel x 1).det|) ∧
      (∀ x ∈ S_base, J_1 x ≠ 0 ∧ J_1 x ≠ ∞) ∧
      (∀ᵐ x ∂roundSphereMeasure N 0 1, x ∈ S_base →
        ν₁.rnDeriv (roundSphereMeasure N 0 1) (mccannMap φ 1 x) =
          ν₀.rnDeriv (roundSphereMeasure N 0 1) x / J_1 x) := by
  set m_sph := roundSphereMeasure N 0 1
  have : IsFiniteMeasure m_sph := isFiniteMeasure_roundSphereMeasure N 0 one_pos
  have hν₀_rest_Sinv : ν₀.restrict S_inv = ν₀ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν₀_Sinv_compl)
  have hV_orth_S₀ : ∀ u ∈ S₀_φ, ⟪u.coeEuc, radGrad φ u⟫ = 0 :=
    fun u hu ↦ inner_coeEuc_gradient_rad_eq_zero (hS₀_φ_diff u hu)
  have hexists_D_amb : ∀ x ∈ S_inv,
      ∃ D_amb : ℝ → (Euc (N + 1) →L[ℝ] Euc (N + 1)),
        (∀ t ∈ Ioc (0 : ℝ) 1, ∀ z ∈ radProj ⁻¹' S₀_φ ∩ Shell N, radProj z = x →
          HasFDerivWithinAt (radialExt (mccannMap φ t)) (D_amb t)
            (radProj ⁻¹' S₀_φ ∩ Shell N) z) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1,
          0 < |(D_amb t).det| ∧
          (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) (1 - t)
              (dist x (mccannMap φ 1 x))).toReal +
            (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t
              (dist x (mccannMap φ 1 x))).toReal *
              |(D_amb 1).det| ^ (N : ℝ)⁻¹ ≤
            |(D_amb t).det| ^ (N : ℝ)⁻¹ := by
    intro x hx
    have hxφ : x ∈ S₀_φ := hS_inv_sub_φ hx
    obtain ⟨_, hd_eq, hlt_pi⟩ := hS_inv_props x hx
    obtain ⟨hB_symm, hP_pos_all⟩ := hS₀_φ_pos x hxφ
    have hy_exp : mccannMap φ 1 x = expSphere x (-radGrad φ x) := by
      dsimp only [mccannMap]; rw [one_smul]
    exact cems_ambient_jacobian_bound hN hV_orth_S₀ hxφ (hS₀_φ_fderiv x hxφ)
      (hS₀_φ_rad x hxφ) hB_symm (hP_pos_all (mccannMap φ 1 x) (hS_inv_contact x hx))
      hy_exp hd_eq.symm (hd_eq ▸ hlt_pi)
  obtain ⟨D_amb_sel, hD_amb_fderiv_S₀, hD_amb_ineq⟩ :
      ∃ D_amb_sel : RoundSphere N 0 1 → ℝ → (Euc (N + 1) →L[ℝ] Euc (N + 1)),
        (∀ x ∈ S_inv, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z ∈ radProj ⁻¹' S₀_φ ∩ Shell N, radProj z = x →
          HasFDerivWithinAt (radialExt (mccannMap φ t)) (D_amb_sel x t)
            (radProj ⁻¹' S₀_φ ∩ Shell N) z) ∧
        ∀ x ∈ S_inv, ∀ t ∈ Ioo (0 : ℝ) 1,
          0 < |(D_amb_sel x t).det| ∧
          (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) (1 - t)
              (dist x (mccannMap φ 1 x))).toReal +
            (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t
              (dist x (mccannMap φ 1 x))).toReal *
              |(D_amb_sel x 1).det| ^ (N : ℝ)⁻¹ ≤
            |(D_amb_sel x t).det| ^ (N : ℝ)⁻¹ := by
    refine ⟨fun x ↦ if hx : x ∈ S_inv then Classical.choose (hexists_D_amb x hx) else fun _ ↦ 0,
      fun x hx t ht z hz hrad ↦ ?_, fun x hx t ht ↦ ?_⟩
    · dsimp only
      rw [dite_eq_left hx]
      exact (Classical.choose_spec (hexists_D_amb x hx)).1 t ht z hz hrad
    · dsimp only
      rw [dite_eq_left hx]
      exact (Classical.choose_spec (hexists_D_amb x hx)).2 t ht
  have hD_amb_fderiv : ∀ {S_sub : Set (RoundSphere N 0 1)}, S_sub ⊆ S_inv →
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S_sub, ∀ z ∈ radProj ⁻¹' S_sub ∩ Shell N, radProj z = x →
        HasFDerivWithinAt (radialExt (mccannMap φ t)) (D_amb_sel x t)
          (radProj ⁻¹' S_sub ∩ Shell N) z := by
    intro S_sub hsub t ht x hx z hz hrad
    have hcone_mono : radProj ⁻¹' S_sub ∩ Shell N ⊆ radProj ⁻¹' S₀_φ ∩ Shell N :=
      inter_subset_inter_left _ (preimage_mono (hsub.trans hS_inv_sub_φ))
    exact (hD_amb_fderiv_S₀ x (hsub hx) t ht z (hcone_mono hz) hrad).mono hcone_mono
  obtain ⟨J_1, S_1_m, hJ1_meas, hS1_meas, hS1_sub, hS1_diff_null, hJ1_eq⟩ :=
    exists_measurable_spherical_jacobian hS_inv_meas
      (fun x hx z hz hrad ↦ hD_amb_fderiv subset_rfl 1 ⟨one_pos, le_rfl⟩ x hx z hz hrad)
  let S_zero : Set (RoundSphere N 0 1) := {x ∈ S_1_m | J_1 x = 0}
  have hS_zero_meas : MeasurableSet S_zero :=
    hS1_meas.inter (measurableSet_eq_fun hJ1_meas measurable_const)
  have hS_zero_sub : S_zero ⊆ S_1_m := fun _ hx ↦ hx.1
  have hm_T1_Szero : m_sph (mccannMap φ 1 '' S_zero) = 0 := by
    refine spherical_null_image_of_det_zero (S := S_1_m)
      (fun x hx z hz hrad ↦ hD_amb_fderiv hS1_sub 1 ⟨one_pos, le_rfl⟩ x hx z hz hrad)
      hS_zero_sub fun x ⟨hx1, hx0⟩ ↦ ?_
    have h1 := (hJ1_eq x hx1).symm.trans hx0
    rw [ENNReal.ofReal_eq_zero] at h1
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  have hν₀_Szero : ν₀ S_zero = 0 := by
    obtain ⟨himg_meas, _⟩ := spherical_measurable_image_and_withDensity hm_T1
      (hinj_T1.mono hS1_sub)
      (fun x hx z hz hrad ↦ hD_amb_fderiv hS1_sub 1 ⟨one_pos, le_rfl⟩ x hx z hz hrad)
      hJ1_meas hJ1_eq hS_zero_meas hS_zero_sub
    have hν₁_img : ν₁ (mccannMap φ 1 '' S_zero) = 0 := hac₁_m hm_T1_Szero
    rw [hν₁_eq_map, ← hν₀_rest_Sinv, Measure.map_apply hm_T1 himg_meas,
      Measure.restrict_apply (himg_meas.preimage hm_T1),
      hinj_T1.preimage_image_inter (hS_zero_sub.trans hS1_sub)] at hν₁_img
    exact hν₁_img
  let S_base : Set (RoundSphere N 0 1) := S_1_m \ S_zero
  have hS_base_meas : MeasurableSet S_base := hS1_meas.diff hS_zero_meas
  have hS_base_sub : S_base ⊆ S_inv := sdiff_subset.trans hS1_sub
  have hν₀_Sbase_compl : ν₀ S_baseᶜ = 0 := by
    have hsub : S_baseᶜ ⊆ S_invᶜ ∪ (S_inv \ S_1_m) ∪ S_zero := by
      intro x hx
      by_cases hx_inv : x ∈ S_inv
      · by_cases hx1 : x ∈ S_1_m
        · exact Or.inr (by_contra fun hz ↦ hx ⟨hx1, hz⟩)
        · exact Or.inl (Or.inr ⟨hx_inv, hx1⟩)
      · exact Or.inl (Or.inl hx_inv)
    refine measure_mono_null hsub (measure_union_null
      (measure_union_null hν₀_Sinv_compl (hac₀_m hS1_diff_null)) hν₀_Szero)
  have hν₀_rest_Sbase : ν₀.restrict S_base = ν₀ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν₀_Sbase_compl)
  have hJ1_pos_fin : ∀ x ∈ S_base, J_1 x ≠ 0 ∧ J_1 x ≠ ∞ := by
    intro x ⟨hx1, hx_nz⟩
    refine ⟨fun h0 ↦ hx_nz ⟨hx1, h0⟩, ?_⟩
    rw [hJ1_eq x hx1]
    exact ENNReal.ofReal_ne_top
  have hJac_endpoint : ∀ᵐ x ∂m_sph, x ∈ S_base →
      ν₁.rnDeriv m_sph (mccannMap φ 1 x) = ν₀.rnDeriv m_sph x / J_1 x := by
    have hcov_1 := fun s (hs : MeasurableSet s) (hsB : s ⊆ S_base) ↦
      spherical_measurable_image_and_withDensity hm_T1 (hinj_T1.mono hS_base_sub)
        (fun x hx z hz hrad ↦ hD_amb_fderiv hS_base_sub 1 ⟨one_pos, le_rfl⟩ x hx z hz hrad)
        hJ1_meas (fun x hx ↦ hJ1_eq x hx.1) hs hsB
    obtain ⟨_, hJac1, _⟩ := map_restrict_absCont_and_lintegral_comp_rnDeriv m_sph hm_T1
      hS_base_meas (hinj_T1.mono hS_base_sub) (fun s hs hsB ↦ (hcov_1 s hs hsB).1) hJ1_meas
      hJ1_pos_fin (fun s hs hsB ↦ (hcov_1 s hs hsB).2) hac₀_m
    rwa [hν₀_rest_Sbase, ← hν₁_eq_map] at hJac1
  exact ⟨D_amb_sel, S_base, J_1, hS_base_meas, hS_base_sub, hν₀_Sbase_compl, hD_amb_fderiv,
    hD_amb_ineq, fun x hx ↦ hJ1_eq x hx.1, hJ1_pos_fin, hJac_endpoint⟩

private theorem unitSphere_interior_time_cd_bound {N : ℕ} (hN : 2 ≤ N)
    {φ : RoundSphere N 0 1 → ℝ}
    {ν₀ ν₁ : Measure (RoundSphere N 0 1)} [IsFiniteMeasure ν₀]
    (hac₀_m : ν₀ ≪ roundSphereMeasure N 0 1)
    {q : Measure (RoundSphere N 0 1 × RoundSphere N 0 1)}
    (hm_Tmap : ∀ t : ℝ, Measurable (mccannMap φ t))
    (hq_eq_graph : q = ν₀.map (fun x ↦ (x, mccannMap φ 1 x)))
    {S_inv S_base : Set (RoundSphere N 0 1)}
    (hS_base_meas : MeasurableSet S_base) (hS_base_sub : S_base ⊆ S_inv)
    (hν₀_Sbase_compl : ν₀ S_baseᶜ = 0)
    (hdist_lt_pi : ∀ x ∈ S_inv, dist x (mccannMap φ 1 x) < Real.pi)
    (hinj_Tt : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → InjOn (mccannMap φ t) S_inv)
    {D_amb_sel : RoundSphere N 0 1 → ℝ → (Euc (N + 1) →L[ℝ] Euc (N + 1))}
    (hD_amb_fderiv : ∀ {S_sub : Set (RoundSphere N 0 1)}, S_sub ⊆ S_inv →
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S_sub, ∀ z ∈ radProj ⁻¹' S_sub ∩ Shell N, radProj z = x →
        HasFDerivWithinAt (radialExt (mccannMap φ t)) (D_amb_sel x t)
          (radProj ⁻¹' S_sub ∩ Shell N) z)
    (hD_amb_ineq : ∀ x ∈ S_inv, ∀ t ∈ Ioo (0 : ℝ) 1,
      0 < |(D_amb_sel x t).det| ∧
      (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) (1 - t) (dist x (mccannMap φ 1 x))).toReal +
        (TauCeti.distortionTau ((N : ℝ) - 1) (N : ℝ) t (dist x (mccannMap φ 1 x))).toReal *
          |(D_amb_sel x 1).det| ^ (N : ℝ)⁻¹ ≤
        |(D_amb_sel x t).det| ^ (N : ℝ)⁻¹)
    {J_1 : RoundSphere N 0 1 → ℝ≥0∞}
    (hJ1_eq_base : ∀ x ∈ S_base, J_1 x = ENNReal.ofReal |(D_amb_sel x 1).det|)
    (hJ1_pos_fin : ∀ x ∈ S_base, J_1 x ≠ 0 ∧ J_1 x ≠ ∞)
    (hJac_endpoint : ∀ᵐ x ∂roundSphereMeasure N 0 1, x ∈ S_base →
      ν₁.rnDeriv (roundSphereMeasure N 0 1) (mccannMap φ 1 x) =
        ν₀.rnDeriv (roundSphereMeasure N 0 1) x / J_1 x)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let m_sph := roundSphereMeasure N 0 1
    ν₀.map (mccannMap φ t) ≪ m_sph ∧
    ∀ N' : ℝ, (N : ℝ) ≤ N' →
      TauCeti.renyiEntropy N' m_sph (ν₀.map (mccannMap φ t)) ≤
        -((∫⁻ z, (TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) (dist z.1 z.2) *
              ν₀.rnDeriv m_sph z.1 ^ (-N'⁻¹) +
            TauCeti.distortionTau ((N : ℝ) - 1) N' t (dist z.1 z.2) *
              ν₁.rnDeriv m_sph z.2 ^ (-N'⁻¹)) ∂q : ℝ≥0∞) : EReal) := by
  intro m_sph
  have : IsFiniteMeasure m_sph := isFiniteMeasure_roundSphereMeasure N 0 one_pos
  obtain ⟨J_t, S_good, hJt_meas, hS_good_meas, hS_good_sub, hS_good_diff_null, hJt_eq⟩ :=
    exists_measurable_spherical_jacobian hS_base_meas
      (fun x hx z hz hrad ↦ hD_amb_fderiv hS_base_sub t ⟨ht0, ht1.le⟩ x hx z hz hrad)
  have hS_good_inv : S_good ⊆ S_inv := hS_good_sub.trans hS_base_sub
  have hν₀_Sgood_compl : ν₀ S_goodᶜ = 0 := by
    have hsub : S_goodᶜ ⊆ S_baseᶜ ∪ (S_base \ S_good) := by
      intro x hx
      by_cases hxb : x ∈ S_base
      · exact Or.inr ⟨hxb, hx⟩
      · exact Or.inl hxb
    exact measure_mono_null hsub (measure_union_null hν₀_Sbase_compl (hac₀_m hS_good_diff_null))
  have hν₀_rest_Sgood : ν₀.restrict S_good = ν₀ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν₀_Sgood_compl)
  have hJt_pos_fin : ∀ x ∈ S_good, J_t x ≠ 0 ∧ J_t x ≠ ∞ := by
    intro x hxg
    have hpos_real : 0 < |(D_amb_sel x t).det| :=
      (hD_amb_ineq x (hS_good_inv hxg) t ⟨ht0, ht1⟩).1
    rw [hJt_eq x hxg]
    exact ⟨(ENNReal.ofReal_pos.mpr hpos_real).ne', ENNReal.ofReal_ne_top⟩
  have hcov_t := fun s (hs : MeasurableSet s) (hsG : s ⊆ S_good) ↦
    spherical_measurable_image_and_withDensity (hm_Tmap t)
      ((hinj_Tt ⟨ht0, ht1.le⟩).mono hS_good_inv)
      (fun x hx z hz hrad ↦ hD_amb_fderiv hS_good_inv t ⟨ht0, ht1.le⟩ x hx z hz hrad)
      hJt_meas hJt_eq hs hsG
  obtain ⟨hac_t_raw, _, hlint_rn_t⟩ := map_restrict_absCont_and_lintegral_comp_rnDeriv m_sph
    (hm_Tmap t) hS_good_meas ((hinj_Tt ⟨ht0, ht1.le⟩).mono hS_good_inv)
    (fun s hs hsG ↦ (hcov_t s hs hsG).1) hJt_meas hJt_pos_fin
    (fun s hs hsG ↦ (hcov_t s hs hsG).2) hac₀_m
  rw [hν₀_rest_Sgood] at hac_t_raw hlint_rn_t
  refine ⟨hac_t_raw, fun N' hN' ↦ ?_⟩
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN'0 : 0 < N' := by linarith
  rw [TauCeti.renyiEntropy_eq_neg_lintegral hN'0,
    EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  let Φ : ℝ≥0∞ → ℝ≥0∞ := fun u ↦ u * u ^ (-N'⁻¹)
  have hΦ_meas : Measurable Φ := measurable_id.mul (measurable_id.pow_const _)
  have hΦ0 : Φ 0 = 0 := by dsimp only [Φ]; rw [zero_mul]
  rw [hlint_rn_t hΦ_meas hΦ0]
  have hmeas_q_integrand : Measurable fun z : RoundSphere N 0 1 × RoundSphere N 0 1 ↦
      TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) (dist z.1 z.2) *
          ν₀.rnDeriv m_sph z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau ((N : ℝ) - 1) N' t (dist z.1 z.2) *
          ν₁.rnDeriv m_sph z.2 ^ (-N'⁻¹) :=
    ((measurable_distortionTau_dist hN hN' (1 - t)).mul
      (((Measure.measurable_rnDeriv ν₀ m_sph).comp measurable_fst).pow_const _)).add
      ((measurable_distortionTau_dist hN hN' t).mul
        (((Measure.measurable_rnDeriv ν₁ m_sph).comp measurable_snd).pow_const _))
  have hrhs_eq_Sgood : ∫⁻ z, (TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) (dist z.1 z.2) *
        ν₀.rnDeriv m_sph z.1 ^ (-N'⁻¹) +
      TauCeti.distortionTau ((N : ℝ) - 1) N' t (dist z.1 z.2) *
        ν₁.rnDeriv m_sph z.2 ^ (-N'⁻¹)) ∂q =
      ∫⁻ x in S_good, ν₀.rnDeriv m_sph x *
        (TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) (dist x (mccannMap φ 1 x)) *
            ν₀.rnDeriv m_sph x ^ (-N'⁻¹) +
          TauCeti.distortionTau ((N : ℝ) - 1) N' t (dist x (mccannMap φ 1 x)) *
            ν₁.rnDeriv m_sph (mccannMap φ 1 x) ^ (-N'⁻¹)) ∂m_sph := by
    have hm_gr : Measurable fun x ↦ (x, mccannMap φ 1 x) :=
      measurable_id.prodMk (hm_Tmap 1)
    let G_x : RoundSphere N 0 1 → ℝ≥0∞ := fun x ↦
      TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) (dist x (mccannMap φ 1 x)) *
          ν₀.rnDeriv m_sph x ^ (-N'⁻¹) +
        TauCeti.distortionTau ((N : ℝ) - 1) N' t (dist x (mccannMap φ 1 x)) *
          ν₁.rnDeriv m_sph (mccannMap φ 1 x) ^ (-N'⁻¹)
    have hm_Gx : Measurable G_x := by
      have hm := hmeas_q_integrand.comp hm_gr
      dsimp only [Function.comp_def, G_x] at hm ⊢
      exact hm
    have hwd : ν₀.restrict S_good = (m_sph.restrict S_good).withDensity (ν₀.rnDeriv m_sph) := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν₀ m_sph hac₀_m]
      exact restrict_withDensity hS_good_meas _
    have h1 : ∫⁻ z, (TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) (dist z.1 z.2) *
          ν₀.rnDeriv m_sph z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau ((N : ℝ) - 1) N' t (dist z.1 z.2) *
          ν₁.rnDeriv m_sph z.2 ^ (-N'⁻¹)) ∂q = ∫⁻ x, G_x x ∂ν₀ := by
      rw [hq_eq_graph]
      refine (lintegral_map hmeas_q_integrand hm_gr).trans (lintegral_congr fun x ↦ ?_)
      dsimp only [G_x]
    have h2 : ∫⁻ x, G_x x ∂ν₀ = ∫⁻ x, G_x x ∂(ν₀.restrict S_good) :=
      congrArg (fun μ : Measure (RoundSphere N 0 1) ↦ ∫⁻ x, G_x x ∂μ) hν₀_rest_Sgood.symm
    have h3 : ∫⁻ x, G_x x ∂(ν₀.restrict S_good) =
        ∫⁻ x in S_good, ν₀.rnDeriv m_sph x *
          (TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - t) (dist x (mccannMap φ 1 x)) *
              ν₀.rnDeriv m_sph x ^ (-N'⁻¹) +
            TauCeti.distortionTau ((N : ℝ) - 1) N' t (dist x (mccannMap φ 1 x)) *
              ν₁.rnDeriv m_sph (mccannMap φ 1 x) ^ (-N'⁻¹)) ∂m_sph := by
      rw [hwd]
      refine (lintegral_withDensity_eq_lintegral_mul₀
        (Measure.measurable_rnDeriv ν₀ m_sph).aemeasurable hm_Gx.aemeasurable).trans
        (lintegral_congr fun x ↦ ?_)
      dsimp only [Pi.mul_apply, G_x]
    exact (h1.trans h2).trans h3
  rw [hrhs_eq_Sgood]
  refine lintegral_mono_ae ((ae_restrict_iff' hS_good_meas).mpr ?_)
  filter_upwards [ν₀.rnDeriv_lt_top m_sph, hJac_endpoint] with x hrn_lt hJac1_x hxg
  by_cases hrn0 : ν₀.rnDeriv m_sph x = 0
  · rw [hrn0, zero_mul]; exact zero_le
  · have hx_base : x ∈ S_base := hS_good_sub hxg
    have hx_inv : x ∈ S_inv := hS_good_inv hxg
    have hθ_lt_pi : dist x (mccannMap φ 1 x) < Real.pi := hdist_lt_pi x hx_inv
    set r₀ := (ν₀.rnDeriv m_sph x).toReal
    have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos hrn0 hrn_lt.ne
    have hrn_eq : ν₀.rnDeriv m_sph x = ENNReal.ofReal r₀ :=
      (ENNReal.ofReal_toReal hrn_lt.ne).symm
    set j_t := |(D_amb_sel x t).det|
    set j_1 := |(D_amb_sel x 1).det|
    have hjt_pos : 0 < j_t := (hD_amb_ineq x hx_inv t ⟨ht0, ht1⟩).1
    have hj1_pos : 0 < j_1 := by
      have hne := (hJ1_pos_fin x hx_base).1
      rw [hJ1_eq_base x hx_base] at hne
      exact ENNReal.ofReal_pos.mp (lt_of_le_of_ne zero_le hne.symm)
    have hJac_x := hJac1_x hx_base
    dsimp only [Φ]
    rw [hJac_x, hrn_eq, hJt_eq x hxg, hJ1_eq_base x hx_base]
    exact ennreal_pointwise_renyi_bound hN hN' ht0 ht1 dist_nonneg hθ_lt_pi hr₀_pos hjt_pos
      hj1_pos (hD_amb_ineq x hx_inv t ⟨ht0, ht1⟩).2

private theorem unitSphere_w2_geodesic {N : ℕ}
    {φ : RoundSphere N 0 1 → ℝ} (hm_Vφ : Measurable (radGrad φ))
    {μ₀ μ₁ : TauCeti.WassersteinSpace 2 (RoundSphere N 0 1)}
    {q : Measure (RoundSphere N 0 1 × RoundSphere N 0 1)}
    (hq_opt : TauCeti.IsOptimalCoupling
      (fun z : RoundSphere N 0 1 × RoundSphere N 0 1 ↦ edist z.1 z.2 ^ (2 : ℝ))
      q ((μ₀ : ProbabilityMeasure (RoundSphere N 0 1)) : Measure (RoundSphere N 0 1))
      ((μ₁ : ProbabilityMeasure (RoundSphere N 0 1)) : Measure (RoundSphere N 0 1)))
    (hq_eq_graph : q =
      ((μ₀ : ProbabilityMeasure (RoundSphere N 0 1)) : Measure (RoundSphere N 0 1)).map
        (fun x ↦ (x, mccannMap φ 1 x)))
    (hν₁_eq_map : ((μ₁ : ProbabilityMeasure (RoundSphere N 0 1)) : Measure (RoundSphere N 0 1)) =
      ((μ₀ : ProbabilityMeasure (RoundSphere N 0 1)) : Measure (RoundSphere N 0 1)).map
        (mccannMap φ 1))
    {S_inv : Set (RoundSphere N 0 1)}
    (hν₀_Sinv_compl :
      ((μ₀ : ProbabilityMeasure (RoundSphere N 0 1)) : Measure (RoundSphere N 0 1)) S_invᶜ = 0)
    (hS_inv_props : ∀ x ∈ S_inv,
      ⟪x.coeEuc, radGrad φ x⟫ = 0 ∧ dist x (mccannMap φ 1 x) = ‖radGrad φ x‖ ∧
        ‖radGrad φ x‖ < Real.pi) :
    ∃ γ : ℝ → TauCeti.WassersteinSpace 2 (RoundSphere N 0 1),
      TauCeti.IsGeodesicSegment γ μ₀ μ₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ((γ t : ProbabilityMeasure (RoundSphere N 0 1)) : Measure (RoundSphere N 0 1)) =
          ((μ₀ : ProbabilityMeasure (RoundSphere N 0 1)) : Measure (RoundSphere N 0 1)).map
            (mccannMap φ t) := by
  set ν₀ : Measure (RoundSphere N 0 1) :=
    ((μ₀ : ProbabilityMeasure (RoundSphere N 0 1)) : Measure (RoundSphere N 0 1))
  set ν₁ : Measure (RoundSphere N 0 1) :=
    ((μ₁ : ProbabilityMeasure (RoundSphere N 0 1)) : Measure (RoundSphere N 0 1))
  have : IsProbabilityMeasure ν₀ := inferInstance
  have : IsProbabilityMeasure ν₁ := inferInstance
  have hcont_expSphere := continuous_expSphere N
  have hc_x : Continuous (fun p : (RoundSphere N 0 1 × Euc (N + 1)) × I ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have hc_v : Continuous (fun p : (RoundSphere N 0 1 × Euc (N + 1)) × I ↦ p.1.2) :=
    continuous_snd.comp continuous_fst
  have hc_t : Continuous (fun p : (RoundSphere N 0 1 × Euc (N + 1)) × I ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hc_tv : Continuous (fun p : (RoundSphere N 0 1 × Euc (N + 1)) × I ↦ -((p.2 : ℝ) • p.1.2)) :=
    (hc_t.smul hc_v).neg
  let pairToPath : C(RoundSphere N 0 1 × Euc (N + 1), C(I, RoundSphere N 0 1)) :=
    ContinuousMap.curry ⟨_, hcont_expSphere.comp (hc_x.prodMk hc_tv)⟩
  let pathOf : RoundSphere N 0 1 → C(I, RoundSphere N 0 1) := fun x ↦ pairToPath (x, radGrad φ x)
  have hm_pathOf : Measurable pathOf :=
    pairToPath.continuous.measurable.comp (measurable_id.prodMk hm_Vφ)
  have hpathOf_apply : ∀ (x : RoundSphere N 0 1) (r : I),
      pathOf x r = mccannMap φ (r : ℝ) x := fun x r ↦ by
    dsimp only [pathOf, pairToPath, mccannMap]
    rw [ContinuousMap.curry_apply]
    dsimp only [ContinuousMap.coe_mk, Function.comp_apply, Pi.neg_apply, Pi.smul_apply]
  set η : Measure C(I, RoundSphere N 0 1) := ν₀.map pathOf
  have hη_geod : ∀ᵐ γ_p ∂η, γ_p ∈ TauCeti.geodesicPaths (RoundSphere N 0 1) := by
    refine (ae_map_iff (p := fun γ_p ↦ γ_p ∈ TauCeti.geodesicPaths (RoundSphere N 0 1))
      hm_pathOf.aemeasurable TauCeti.isClosed_geodesicPaths.measurableSet).mpr ?_
    filter_upwards [ae_iff.mpr hν₀_Sinv_compl] with x hx
    obtain ⟨horth, hd_eq, hlt_pi⟩ := hS_inv_props x hx
    have hnorm_le : ‖-radGrad φ x‖ ≤ Real.pi := by rw [norm_neg]; exact hlt_pi.le
    have hn_orth : ⟪x.coeEuc, -radGrad φ x⟫ = 0 := by rw [inner_neg_right, horth, neg_zero]
    rw [TauCeti.mem_geodesicPaths_iff]
    intro s t
    have heval : ∀ r : I, pathOf x r = expSphere x ((r : ℝ) • (-radGrad φ x)) := fun r ↦ by
      rw [hpathOf_apply x r]
      dsimp only [mccannMap]
      rw [smul_neg]
    rw [heval s, heval t, heval 0, heval 1]
    have h0_eq : expSphere x (((0 : I) : ℝ) • (-radGrad φ x)) = x := by
      apply RoundSphere.ext; apply Subtype.ext
      change (expSphere x ((0 : ℝ) • (-radGrad φ x))).coeEuc = x.coeEuc
      rw [zero_smul, coeEuc_expSphere_of_orth x (inner_zero_right _)]
      simp [expVec]
    have h1_eq : expSphere x (((1 : I) : ℝ) • (-radGrad φ x)) = mccannMap φ 1 x := by
      dsimp only [mccannMap, Icc.coe_one]
      rw [one_smul, one_smul]
    rw [h0_eq, h1_eq, hd_eq, dist_expSphere_smul_eq x hn_orth hnorm_le s.2 t.2, norm_neg]
  have hη_marg : ∀ t : I, η.timeMarginal t = ν₀.map (mccannMap φ t) := fun t ↦ by
    have hcomp : ((fun γ_p : C(I, RoundSphere N 0 1) ↦ γ_p t) ∘ pathOf) = mccannMap φ t :=
      funext fun x ↦ hpathOf_apply x t
    rw [Measure.timeMarginal_def, Measure.map_map (ContinuousMap.measurable_eval t) hm_pathOf,
      hcomp]
  have hT0_id : mccannMap φ 0 = id := by
    funext x
    dsimp only [mccannMap, id_eq]
    rw [zero_smul, neg_zero]
    apply RoundSphere.ext; apply Subtype.ext
    change (expSphere x 0).coeEuc = x.coeEuc
    rw [coeEuc_expSphere_of_orth x (inner_zero_right _)]
    simp [expVec]
  have hη_0 : η.timeMarginal 0 = ν₀ := by
    rw [hη_marg 0]; dsimp only [Icc.coe_zero]; rw [hT0_id, Measure.map_id]
  have hη_1 : η.timeMarginal 1 = ν₁ := by
    rw [hη_marg 1]; dsimp only [Icc.coe_one]; exact hν₁_eq_map.symm
  have hη_opt : eLpNorm (fun z : RoundSphere N 0 1 × RoundSphere N 0 1 ↦ edist z.1 z.2) 2
      η.endpointLaw = TauCeti.wassersteinEDist 2 ν₀ ν₁ := by
    have hcoup_end : TauCeti.IsCoupling η.endpointLaw ν₀ ν₁ := by
      rw [Measure.endpointLaw_def, ← hη_0, ← hη_1]
      exact η.isCoupling_map_timeMarginal 0 1
    have hend_eq_q : η.endpointLaw = q := by
      rw [Measure.endpointLaw_def,
        Measure.map_map ContinuousMap.measurable_endpoints hm_pathOf, hq_eq_graph]
      refine congrArg (fun f ↦ ν₀.map f) (funext fun x ↦ ?_)
      have h0 : pathOf x 0 = x := by
        rw [hpathOf_apply x 0]; dsimp only [Icc.coe_zero]; rw [hT0_id]; rfl
      have h1 : pathOf x 1 = mccannMap φ 1 x := hpathOf_apply x 1
      exact Prod.ext h0 h1
    have hlint_end : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂η.endpointLaw =
        TauCeti.transportCost (fun z : RoundSphere N 0 1 × RoundSphere N 0 1 ↦
          edist z.1 z.2 ^ (2 : ℝ)) ν₀ ν₁ := by
      rw [hend_eq_q, hq_opt.lintegral_eq]
    exact ((TauCeti.isOptimalCoupling_edist_rpow_iff (p := 2) measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top).mp
        ⟨hcoup_end, by simpa only [ENNReal.toReal_ofNat] using hlint_end⟩).2
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  obtain ⟨γ, hγ, hγ_marg⟩ :=
    TauCeti.WassersteinSpace.exists_isGeodesicSegment_timeMarginal hη_geod hη_0 hη_1 hη_opt
  exact ⟨γ, hγ, fun t ht ↦ (hγ_marg ⟨t, ht⟩).trans (hη_marg ⟨t, ht⟩)⟩

private theorem unitSphere_reversible_locus {N : ℕ} (hN : 2 ≤ N)
    {ν₀ ν₁ : Measure (RoundSphere N 0 1)}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hac₀_m : ν₀ ≪ roundSphereMeasure N 0 1) (hac₁_m : ν₁ ≪ roundSphereMeasure N 0 1) :
    ∃ (q : Measure (RoundSphere N 0 1 × RoundSphere N 0 1))
      (φ ψ : RoundSphere N 0 1 → ℝ)
      (S₀_φ : Set (RoundSphere N 0 1))
      (D_V_φ : RoundSphere N 0 1 → (Euc (N + 1) →L[ℝ] Euc (N + 1)))
      (S_inv : Set (RoundSphere N 0 1)),
      TauCeti.IsOptimalCoupling
        (fun z : RoundSphere N 0 1 × RoundSphere N 0 1 ↦ edist z.1 z.2 ^ (2 : ℝ)) q ν₀ ν₁ ∧
      q.map Prod.fst = ν₀ ∧ q.map Prod.snd = ν₁ ∧
      Measurable (radGrad φ) ∧ (∀ t : ℝ, Measurable (mccannMap φ t)) ∧
      (∀ x ∈ S₀_φ, DifferentiableAt ℝ (fun z ↦ φ (radProj z)) x.coeEuc) ∧
      (∀ x ∈ S₀_φ, HasFDerivWithinAt
        (fun w ↦ radGrad φ (radProj w)) (D_V_φ x) (RoundSphere.coeEuc '' S₀_φ) x.coeEuc) ∧
      (∀ x ∈ S₀_φ, ∀ h : (ℝ ∙ x.coeEuc)ᗮ, ⟪x.coeEuc, D_V_φ x h⟫ = -⟪radGrad φ x, h⟫) ∧
      (∀ x ∈ S₀_φ,
        let B := (unitTanProj x.coeEuc).comp (D_V_φ x |>.comp (ℝ ∙ x.coeEuc)ᗮ.subtypeL)
        B.toLinearMap.IsSymmetric ∧
          ∀ y : RoundSphere N 0 1, φ x + ψ y = dist x y ^ 2 / 2 →
            (tangentUpperOp x y - B).toLinearMap.IsPositive) ∧
      MeasurableSet S_inv ∧ S_inv ⊆ S₀_φ ∧
      (∀ x ∈ S_inv, φ x + ψ (mccannMap φ 1 x) = dist x (mccannMap φ 1 x) ^ 2 / 2) ∧
      (∀ x ∈ S_inv, ⟪x.coeEuc, radGrad φ x⟫ = 0 ∧ dist x (mccannMap φ 1 x) = ‖radGrad φ x‖ ∧
        ‖radGrad φ x‖ < Real.pi) ∧
      (∀ᵐ z ∂q, z.1 ∈ S_inv ∧ z.2 = mccannMap φ 1 z.1) ∧
      ν₀ S_invᶜ = 0 ∧
      q = ν₀.map (fun x ↦ (x, mccannMap φ 1 x)) ∧
      ν₁ = ν₀.map (mccannMap φ 1) ∧
      InjOn (mccannMap φ 1) S_inv ∧
      (∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → InjOn (mccannMap φ t) S_inv) := by
  let c_half : RoundSphere N 0 1 × RoundSphere N 0 1 → ℝ := fun z ↦ dist z.1 z.2 ^ 2 / 2
  have hc_cont : Continuous c_half := ((continuous_fst.dist continuous_snd).pow 2).div_const 2
  have hc_nn : ∀ z, 0 ≤ c_half z := fun z ↦ by dsimp only [c_half]; positivity
  have hc_bdd : BddAbove (range c_half) := by
    refine ⟨Real.pi ^ 2 / 2, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hd : dist z.1 z.2 ≤ Real.pi := dist_unitSphere_le_pi z.1 z.2
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hd 2) zero_le_two
  obtain ⟨q, φ, ψ, hcert, hφ_eq, hψ_eq⟩ :=
    TauCeti.exists_isDualCertificate_of_continuous (μ := ν₀) (ν := ν₁) hc_cont hc_nn hc_bdd
  have : IsProbabilityMeasure q := hcert.toIsCoupling.isProbabilityMeasure
  have hfeas : ∀ x y, φ x + ψ y ≤ dist x y ^ 2 / 2 :=
    (TauCeti.dualFeasible_ofReal_iff hc_nn φ ψ).mp hcert.dualFeasible
  have hfeas_symm : ∀ y x, ψ y + φ x ≤ dist y x ^ 2 / 2 := fun y x ↦ by
    rw [dist_comm, add_comm]; exact hfeas x y
  have hψ_eq_symm : ∀ y, ψ y = ⨅ x, (dist y x ^ 2 / 2 - φ x) := fun y ↦ by
    rw [hψ_eq y]; congr 1; ext x; rw [dist_comm]
  have hcost_two : ∀ z : RoundSphere N 0 1 × RoundSphere N 0 1,
      edist z.1 z.2 ^ (2 : ℝ) = ENNReal.ofReal 2 * ENNReal.ofReal (c_half z) := fun z ↦ by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two,
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1; dsimp only [c_half]; ring
  have hq_opt : TauCeti.IsOptimalCoupling
      (fun z : RoundSphere N 0 1 × RoundSphere N 0 1 ↦ edist z.1 z.2 ^ (2 : ℝ)) q ν₀ ν₁ := by
    refine TauCeti.isOptimalCoupling_iff.mpr ⟨hcert.toIsCoupling, fun q' hq' ↦ ?_⟩
    simp_rw [hcost_two]
    have hm_c : Measurable fun z ↦ ENNReal.ofReal (c_half z) :=
      ENNReal.measurable_ofReal.comp hc_cont.measurable
    rw [lintegral_const_mul _ hm_c, lintegral_const_mul _ hm_c]
    exact mul_le_mul_right (hcert.isOptimalCoupling.lintegral_le hq') _
  have hφ_cont : Continuous φ := lipschitz_potential_continuous hfeas hφ_eq
  have hψ_cont : Continuous ψ := lipschitz_potential_continuous hfeas_symm hψ_eq_symm
  obtain ⟨S₀_φ, D_V_φ, hS₀_φ_meas, hS₀_φ_null, hS₀_φ_diff, hS₀_φ_fderiv, hS₀_φ_rad,
    hS₀_φ_pos⟩ := exists_alexandrov_regularity_set hN hfeas hφ_eq hψ_cont
  obtain ⟨S₀_ψ, _, hS₀_ψ_meas, hS₀_ψ_null, hS₀_ψ_diff, _, _, _⟩ :=
    exists_alexandrov_regularity_set hN hfeas_symm hψ_eq_symm hφ_cont
  have hm_Vφ : Measurable (radGrad φ) :=
    (TauCeti.measurable_gradient (fun z ↦ φ (radProj z))).comp
      RoundSphere.measurableEmbedding_coeEuc.measurable
  have hcont_expSphere := continuous_expSphere N
  have hm_Tmap : ∀ t : ℝ, Measurable (mccannMap φ t) := fun t ↦ by
    have hm_arg : Measurable (fun x : RoundSphere N 0 1 ↦ (x, -(t • radGrad φ x))) :=
      measurable_id.prodMk ((hm_Vφ.const_smul t).neg)
    have hm_comp := hcont_expSphere.measurable.comp hm_arg
    dsimp only [Function.comp_def, mccannMap] at hm_comp ⊢
    exact hm_comp
  have hT1_def : ∀ u : RoundSphere N 0 1, mccannMap φ 1 u = expSphere u (-radGrad φ u) :=
    fun u ↦ by dsimp only [mccannMap]; rw [one_smul]
  have hT1_ψ : ∀ v : RoundSphere N 0 1, mccannMap ψ 1 v = expSphere v (-radGrad ψ v) :=
    fun v ↦ by dsimp only [mccannMap]; rw [one_smul]
  obtain ⟨S_inv, hS_inv_meas, hS_inv_mem⟩ :
      ∃ S_inv : Set (RoundSphere N 0 1), MeasurableSet S_inv ∧
        ∀ x, x ∈ S_inv ↔ x ∈ S₀_φ ∧ mccannMap φ 1 x ∈ S₀_ψ ∧
          φ x + ψ (mccannMap φ 1 x) = dist x (mccannMap φ 1 x) ^ 2 / 2 := by
    refine ⟨S₀_φ ∩ (mccannMap φ 1 ⁻¹' S₀_ψ ∩
      {x | φ x + ψ (mccannMap φ 1 x) = dist x (mccannMap φ 1 x) ^ 2 / 2}), ?_, fun _ ↦ Iff.rfl⟩
    refine hS₀_φ_meas.inter ((hS₀_ψ_meas.preimage (hm_Tmap 1)).inter ?_)
    have hm_eq := measurableSet_eq_fun
      (hφ_cont.measurable.add (hψ_cont.measurable.comp (hm_Tmap 1)))
      (hc_cont.measurable.comp (measurable_id.prodMk (hm_Tmap 1)))
    dsimp only [Function.comp_def, Pi.add_apply, c_half, id_eq] at hm_eq
    exact hm_eq
  have hq_fst : q.map Prod.fst = ν₀ := by rw [← hcert.toIsCoupling.fst_eq, Measure.fst]
  have hq_snd : q.map Prod.snd = ν₁ := by rw [← hcert.toIsCoupling.snd_eq, Measure.snd]
  have hae_q_Sinv : ∀ᵐ z ∂q, z.1 ∈ S_inv ∧ z.2 = mccannMap φ 1 z.1 := by
    have hq_φ : ∀ᵐ z ∂q, z.1 ∈ S₀_φ := by
      have h0 : ν₀ S₀_φᶜ = 0 := hac₀_m hS₀_φ_null
      rw [← hq_fst, Measure.map_apply measurable_fst hS₀_φ_meas.compl] at h0
      exact ae_iff.mpr h0
    have hq_ψ : ∀ᵐ z ∂q, z.2 ∈ S₀_ψ := by
      have h0 : ν₁ S₀_ψᶜ = 0 := hac₁_m hS₀_ψ_null
      rw [← hq_snd, Measure.map_apply measurable_snd hS₀_ψ_meas.compl] at h0
      exact ae_iff.mpr h0
    filter_upwards [hq_φ, hq_ψ, hcert.ae_mem_dualContactSet] with z hz1 hz2 hcont
    have hceq : φ z.1 + ψ z.2 = dist z.1 z.2 ^ 2 / 2 := by
      have h1 := TauCeti.toReal_eq_of_mem_dualContactSet hcont
      rw [ENNReal.toReal_ofReal (hc_nn z)] at h1
      dsimp only [c_half] at h1
      linarith
    obtain ⟨_, _, hy_eq⟩ := mccann_contact_eq_expSphere hN hfeas (hS₀_φ_diff z.1 hz1) hceq
    have hT1_eq : z.2 = mccannMap φ 1 z.1 := by rw [hT1_def z.1]; exact hy_eq
    exact ⟨(hS_inv_mem z.1).mpr ⟨hz1, hT1_eq ▸ hz2, hT1_eq ▸ hceq⟩, hT1_eq⟩
  have hν₀_Sinv_compl : ν₀ S_invᶜ = 0 := by
    rw [← hq_fst, Measure.map_apply measurable_fst hS_inv_meas.compl]
    exact ae_iff.mp (hae_q_Sinv.mono fun z hz ↦ hz.1)
  have hm_gr1 : Measurable (fun x : RoundSphere N 0 1 ↦ (x, mccannMap φ 1 x)) :=
    measurable_id.prodMk (hm_Tmap 1)
  have hq_eq_graph : q = ν₀.map (fun x ↦ (x, mccannMap φ 1 x)) := by
    ext E hE
    rw [Measure.map_apply hm_gr1 hE, ← hq_fst,
      Measure.map_apply measurable_fst (hE.preimage hm_gr1)]
    refine measure_congr (hae_q_Sinv.mono fun z ⟨_, hz2⟩ ↦ ?_)
    change (z ∈ E) ↔ ((z.1, mccannMap φ 1 z.1) ∈ E)
    conv_lhs => rw [← Prod.eta z, hz2]
  have hν₁_eq_map : ν₁ = ν₀.map (mccannMap φ 1) := by
    rw [← hq_snd, hq_eq_graph, Measure.map_map measurable_snd hm_gr1]
    rfl
  have hS_inv_props : ∀ x ∈ S_inv,
      ⟪x.coeEuc, radGrad φ x⟫ = 0 ∧ dist x (mccannMap φ 1 x) = ‖radGrad φ x‖ ∧
        ‖radGrad φ x‖ < Real.pi := by
    intro x hx
    obtain ⟨hxφ, _, hceq⟩ := (hS_inv_mem x).mp hx
    have horth := inner_coeEuc_gradient_rad_eq_zero (hS₀_φ_diff x hxφ)
    obtain ⟨hd_eq, hlt_pi, _⟩ := mccann_contact_eq_expSphere hN hfeas (hS₀_φ_diff x hxφ) hceq
    exact ⟨horth, hd_eq, hlt_pi⟩
  have hinj_T1 : InjOn (mccannMap φ 1) S_inv := by
    have hleft_inv : ∀ x ∈ S_inv, mccannMap ψ 1 (mccannMap φ 1 x) = x := by
      intro x hx
      obtain ⟨_, hyψ, hceq⟩ := (hS_inv_mem x).mp hx
      have hceq_symm : ψ (mccannMap φ 1 x) + φ x = dist (mccannMap φ 1 x) x ^ 2 / 2 := by
        rw [dist_comm, add_comm]; exact hceq
      obtain ⟨_, _, hx_eq⟩ :=
        mccann_contact_eq_expSphere hN hfeas_symm (hS₀_ψ_diff _ hyψ) hceq_symm
      rw [hT1_ψ (mccannMap φ 1 x)]
      exact hx_eq.symm
    intro x₁ hx₁ x₂ hx₂ heq
    calc x₁ = mccannMap ψ 1 (mccannMap φ 1 x₁) := (hleft_inv x₁ hx₁).symm
      _ = mccannMap ψ 1 (mccannMap φ 1 x₂) := by rw [heq]
      _ = x₂ := hleft_inv x₂ hx₂
  have hinj_Tt : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → InjOn (mccannMap φ t) S_inv := by
    intro t ⟨ht0, ht1⟩
    rcases ht1.eq_or_lt with rfl | ht_lt1
    · exact hinj_T1
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨ho₁, _, hlt₁⟩ := hS_inv_props x₁ hx₁
      obtain ⟨ho₂, _, hlt₂⟩ := hS_inv_props x₂ hx₂
      have hc₁ : φ x₁ + ψ (expSphere x₁ (-radGrad φ x₁)) =
          dist x₁ (expSphere x₁ (-radGrad φ x₁)) ^ 2 / 2 :=
        hT1_def x₁ ▸ ((hS_inv_mem x₁).mp hx₁).2.2
      have hc₂ : φ x₂ + ψ (expSphere x₂ (-radGrad φ x₂)) =
          dist x₂ (expSphere x₂ (-radGrad φ x₂)) ^ 2 / 2 :=
        hT1_def x₂ ▸ ((hS_inv_mem x₂).mp hx₂).2.2
      dsimp only [mccannMap, radGrad] at ho₁ ho₂ hlt₁ hlt₂ hc₁ hc₂ heq
      exact mccann_injOn_interpolant hfeas ht0 ht_lt1 ho₁ ho₂ hlt₁ hlt₂ hc₁ hc₂ heq
  exact ⟨q, φ, ψ, S₀_φ, D_V_φ, S_inv, hq_opt, hq_fst, hq_snd, hm_Vφ, hm_Tmap,
    hS₀_φ_diff, hS₀_φ_fderiv, hS₀_φ_rad, hS₀_φ_pos, hS_inv_meas,
    fun _ hx ↦ ((hS_inv_mem _).mp hx).1, fun _ hx ↦ ((hS_inv_mem _).mp hx).2.2,
    hS_inv_props, hae_q_Sinv, hν₀_Sinv_compl, hq_eq_graph, hν₁_eq_map, hinj_T1, hinj_Tt⟩

/-- **Unconditional Synthetic `CD(N - 1, N)` on the Unit Round Sphere (`2 ≤ N`)**:
`(SphereMMS N 0 1 one_pos)` satisfies Sturm's finite-dimensional curvature-dimension condition
`CurvatureDimension (N - 1) N`. -/
theorem unitSphere_curvatureDimension {N : ℕ} (hN : 2 ≤ N) :
    (SphereMMS N 0 1 one_pos).CurvatureDimension ((N : ℝ) - 1) (N : ℝ) := by
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff]
  intro μ₀ μ₁ hac₀ hac₁ _ _
  set ν₀ : Measure (RoundSphere N 0 1) := ((μ₀ : ProbabilityMeasure (RoundSphere N 0 1)) :
    Measure (RoundSphere N 0 1))
  set ν₁ : Measure (RoundSphere N 0 1) := ((μ₁ : ProbabilityMeasure (RoundSphere N 0 1)) :
    Measure (RoundSphere N 0 1))
  have : IsProbabilityMeasure ν₀ := inferInstance
  have : IsProbabilityMeasure ν₁ := inferInstance
  set m_sph : Measure (RoundSphere N 0 1) := roundSphereMeasure N 0 1
  have : IsFiniteMeasure m_sph := isFiniteMeasure_roundSphereMeasure N 0 one_pos
  have hac₀_m : ν₀ ≪ m_sph := by rw [SphereMMS_reference] at hac₀; exact hac₀
  have hac₁_m : ν₁ ≪ m_sph := by rw [SphereMMS_reference] at hac₁; exact hac₁
  obtain ⟨q, φ, ψ, S₀_φ, D_V_φ, S_inv, hq_opt, hq_fst, hq_snd, hm_Vφ, hm_Tmap,
    hS₀_φ_diff, hS₀_φ_fderiv, hS₀_φ_rad, hS₀_φ_pos, hS_inv_meas, hS_inv_sub_φ,
    hS_inv_contact, hS_inv_props, hae_q_Sinv, hν₀_Sinv_compl, hq_eq_graph, hν₁_eq_map,
    hinj_T1, hinj_Tt⟩ := unitSphere_reversible_locus hN hac₀_m hac₁_m
  obtain ⟨γ, hγ, hγ_marg⟩ := unitSphere_w2_geodesic hm_Vφ hq_opt hq_eq_graph hν₁_eq_map
    hν₀_Sinv_compl hS_inv_props
  obtain ⟨D_amb_sel, S_base, J_1, hS_base_meas, hS_base_sub, hν₀_Sbase_compl, hD_amb_fderiv,
    hD_amb_ineq, hJ1_eq_base, hJ1_pos_fin, hJac_endpoint⟩ :=
    exists_unitSphere_base_locus hN hac₀_m hac₁_m hS₀_φ_diff hS₀_φ_fderiv hS₀_φ_rad hS₀_φ_pos
      hS_inv_meas hS_inv_sub_φ hS_inv_contact hS_inv_props hν₀_Sinv_compl
      (hm_Tmap 1) hν₁_eq_map hinj_T1
  -- Step 6: Verify the `CD(N - 1, N)` geodesic convexity inequality for `t ∈ [0, 1]` and `N' ≥ N`.
  refine ⟨q, hq_opt, γ, hγ, fun t ht ↦ ?_⟩
  have hb_γt : Bornology.IsBounded
      ((γ t : ProbabilityMeasure (RoundSphere N 0 1)) : Measure (RoundSphere N 0 1)).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  have hγt_eq : ((γ t : ProbabilityMeasure (RoundSphere N 0 1)) : Measure (RoundSphere N 0 1)) =
      ν₀.map (mccannMap φ t) := hγ_marg t ht
  have hae_q_dist : ∀ᵐ z ∂q, dist z.1 z.2 < Real.pi := by
    filter_upwards [hae_q_Sinv] with z ⟨hz_inv, hz2⟩
    obtain ⟨_, hd_eq, hlt_pi⟩ := hS_inv_props z.1 hz_inv
    rwa [hz2, hd_eq]
  rcases ht.1.eq_or_lt with rfl | ht0
  · have hγ0_ν₀ : ((γ 0 : ProbabilityMeasure (RoundSphere N 0 1)) :
        Measure (RoundSphere N 0 1)) = ν₀ := by rw [hγ.source]
    refine ⟨hγ0_ν₀ ▸ hac₀, hb_γt, fun N' hN' ↦ ?_⟩
    have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN'0 : 0 < N' := by linarith
    rw [hγ0_ν₀, SphereMMS_reference,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₀_m,
      EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine le_of_eq ?_
    set f_rn0 : RoundSphere N 0 1 → ℝ≥0∞ := fun x ↦ ν₀.rnDeriv m_sph x ^ (-N'⁻¹)
    have hm_f0 : Measurable f_rn0 := (Measure.measurable_rnDeriv ν₀ m_sph).pow_const _
    have hcongr : ∫⁻ z, (TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - 0) (dist z.1 z.2) *
          f_rn0 z.1 +
        TauCeti.distortionTau ((N : ℝ) - 1) N' 0 (dist z.1 z.2) *
          ν₁.rnDeriv m_sph z.2 ^ (-N'⁻¹)) ∂q =
        ∫⁻ z, f_rn0 z.1 ∂q := by
      refine lintegral_congr_ae (hae_q_dist.mono fun z hdz ↦ ?_)
      dsimp only
      rw [sub_zero, distortionTau_sphere_one_time hN hN' dist_nonneg hdz,
        distortionTau_sphere_zero_time hN hN' dist_nonneg hdz, one_mul, zero_mul, add_zero]
    have hf0 : ∫⁻ z, f_rn0 z.1 ∂q = ∫⁻ x, f_rn0 x ∂ν₀ := by
      rw [← hq_fst, lintegral_map hm_f0 measurable_fst]
    rw [hcongr, hf0]
  rcases ht.2.eq_or_lt with rfl | ht1
  · have hγ1_ν₁ : ((γ 1 : ProbabilityMeasure (RoundSphere N 0 1)) :
        Measure (RoundSphere N 0 1)) = ν₁ := by rw [hγ.target]
    refine ⟨hγ1_ν₁ ▸ hac₁, hb_γt, fun N' hN' ↦ ?_⟩
    have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN'0 : 0 < N' := by linarith
    rw [hγ1_ν₁, SphereMMS_reference,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₁_m,
      EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine le_of_eq ?_
    set f_rn1 : RoundSphere N 0 1 → ℝ≥0∞ := fun y ↦ ν₁.rnDeriv m_sph y ^ (-N'⁻¹)
    have hm_f1 : Measurable f_rn1 := (Measure.measurable_rnDeriv ν₁ m_sph).pow_const _
    have hcongr : ∫⁻ z, (TauCeti.distortionTau ((N : ℝ) - 1) N' (1 - 1) (dist z.1 z.2) *
          ν₀.rnDeriv m_sph z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau ((N : ℝ) - 1) N' 1 (dist z.1 z.2) *
          f_rn1 z.2) ∂q =
        ∫⁻ z, f_rn1 z.2 ∂q := by
      refine lintegral_congr_ae (hae_q_dist.mono fun z hdz ↦ ?_)
      dsimp only
      rw [sub_self, distortionTau_sphere_zero_time hN hN' dist_nonneg hdz,
        distortionTau_sphere_one_time hN hN' dist_nonneg hdz, zero_mul, one_mul, zero_add]
    have hf1 : ∫⁻ z, f_rn1 z.2 ∂q = ∫⁻ y, f_rn1 y ∂ν₁ := by
      rw [← hq_snd, lintegral_map hm_f1 measurable_snd]
    rw [hcongr, hf1]
  obtain ⟨hac_t_raw, hrenyi_t⟩ := unitSphere_interior_time_cd_bound hN hac₀_m hm_Tmap hq_eq_graph
    hS_base_meas hS_base_sub hν₀_Sbase_compl
    (fun x hx ↦ (hS_inv_props x hx).2.1 ▸ (hS_inv_props x hx).2.2) hinj_Tt hD_amb_fderiv
    hD_amb_ineq hJ1_eq_base hJ1_pos_fin hJac_endpoint ht0 ht1
  refine ⟨?_, hb_γt, fun N' hN' ↦ ?_⟩
  · rwa [SphereMMS_reference, hγt_eq]
  · rw [SphereMMS_reference, hγt_eq]
    exact hrenyi_t N' hN'

/-- **Unconditional Synthetic `CD((N - 1) / r ^ 2, N)` on General Round Spheres $S^N(c, r)$**:
for every `1 ≤ N`, center `c : Euc (N + 1)`, and radius `0 < r`, `SphereMMS N c r hr` satisfies
Sturm's finite-dimensional curvature-dimension condition `CurvatureDimension ((N - 1) / r ^ 2) N`
without any uninstantiated external geometric typeclasses. -/
theorem sphere_curvatureDimension {N : ℕ} (hN : 1 ≤ N) (c : Euc (N + 1)) {r : ℝ} (hr : 0 < r) :
    (SphereMMS N c r hr).CurvatureDimension (((N : ℝ) - 1) / r ^ 2) (N : ℝ) := by
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [circle_curv_div_sq r]
    have hscaled := sphereMMS_curvatureDimension_of_unitSphere c hr le_rfl
      circle_curvatureDimension
    simpa [zero_div] using hscaled
  · exact sphereMMS_curvatureDimension_of_unitSphere c hr hN_real
      (unitSphere_curvatureDimension hN2)

/-- **Unconditional Synthetic `CD((N - 1) / r ^ 2, ∞)` on General Round Spheres $S^N(c, r)$**:
for every `1 ≤ N`, center `c : Euc (N + 1)`, and radius `0 < r`, `SphereMMS N c r hr` satisfies
the Lott–Sturm–Villani curvature-dimension condition `CurvatureDimensionInfinity ((N - 1) / r ^ 2)`
without any uninstantiated external geometric typeclasses. -/
theorem sphere_curvatureDimensionInfinity {N : ℕ} (hN : 1 ≤ N) (c : Euc (N + 1)) {r : ℝ}
    (hr : 0 < r) :
    (SphereMMS N c r hr).CurvatureDimensionInfinity (((N : ℝ) - 1) / r ^ 2) := by
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact curvatureDimensionInfinity_of_curvatureDimension (SphereMMS N c r hr)
    (SphereMMS_support_eq_univ N c r hr) hN_real (sphere_curvatureDimension hN c hr)

end UnitSphereAndGeneralSphereCD

end RoughRicciPolytopes

end



